-- Prove2me | solution 1 for GraphTensorCP.Supplement.theorem_6_14
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-19T03:52:49.15003+00:00
-- url     : https://prove2.me/submissions/4c6c791b-9d84-48f5-89f5-2d612c3e8f94

import Definitions.hex_2b.hex_a0.Def_mme_tensor
import Definitions.hex_c9.hex_ba.Def_mme_degeneration
import Definitions.hex_30.hex_20.Def_mme_tensor_rank
import Definitions.hex_8f.hex_c5.Def_mme_tensor_quotient
import Definitions.hex_10.hex_e6.Def_mme_rank_bridge
import Definitions.hex_13.hex_e3.Def_mme_duality
import Definitions.hex_95.hex_78.Def_mme_flattening
import Definitions.hex_25.hex_5a.Def_mme_permutation
import Definitions.hex_00.hex_f1.Def_GraphTensorCP_polyMulTensor
import Definitions.hex_e5.hex_3d.Def_GraphTensorCP_specWeight
import Definitions.hex_46.hex_37.Def_GraphTensorCP_IsAlignedPartialSum
import Definitions.hex_8a.hex_f8.Def_GraphTensorCP_wt
import Definitions.hex_46.hex_59.Def_GraphTensorCP_profile

import Definitions.hex_70.hex_e3.Def_GraphTensorCP_IsDimMatrix
import Definitions.hex_06.hex_92.Def_GraphTensorCP_maxCut
import Definitions.hex_52.hex_19.Def_GraphTensorCP_uCPDelta

import Definitions.hex_d8.hex_d7.Def_GraphTensorCP_Supplement_uCP
import Definitions.hex_e3.hex_59.Def_GraphTensorCP_Supplement_uSDPDelta
import Definitions.hex_10.hex_2e.Def_SparseDisc_wheel

universe u

open PiTensorProduct TensorProduct BigOperators Filter Finset.HasAntidiagonal

private lemma lm_sum {K : Type u} [Semiring K] {M N : Type*} [AddCommMonoid M] [Module K M]
    [AddCommMonoid N] [Module K N] (f : M →ₗ[K] N) {ι : Type*} (s : Finset ι) (g : ι → M) :
    f (∑ i ∈ s, g i) = ∑ i ∈ s, f (g i) :=
  _root_.map_sum f g s

private lemma le_sum {K : Type u} [Semiring K] {M N : Type*} [AddCommMonoid M] [Module K M]
    [AddCommMonoid N] [Module K N] (f : M ≃ₗ[K] N) {ι : Type*} (s : Finset ι) (g : ι → M) :
    f (∑ i ∈ s, g i) = ∑ i ∈ s, f (g i) :=
  _root_.map_sum f g s

private lemma le_smul {K : Type u} [CommSemiring K] {M N : Type*} [AddCommMonoid M] [Module K M]
    [AddCommMonoid N] [Module K N] (f : M ≃ₗ[K] N) (c : K) (x : M) :
    f (c • x) = c • f x :=
  f.map_smul c x

private lemma le_add {K : Type u} [Semiring K] {M N : Type*} [AddCommMonoid M] [Module K M]
    [AddCommMonoid N] [Module K N] (f : M ≃ₗ[K] N) (x y : M) :
    f (x + y) = f x + f y :=
  f.map_add x y

private lemma interchange_tprod' {K : Type u} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V W : ι → Type u} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)]
    (v : ∀ i, V i) (w : ∀ i, W i) :
    MME.interchange (tprod K v) (tprod K w) = tprod K (fun i => v i ⊗ₜ[K] w i) := by
  show (MME.interchange (tprod K v)) (tprod K w) = _
  unfold MME.interchange
  rw [PiTensorProduct.lift.tprod]
  show (PiTensorProduct.lift (MME.interchangeInner v)) (tprod K w) = _
  rw [PiTensorProduct.lift.tprod]
  rfl

private lemma map_interchange' {K : Type u} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V₁ W₁ V₂ W₂ : ι → Type u}
    [∀ i, AddCommGroup (V₁ i)] [∀ i, Module K (V₁ i)]
    [∀ i, AddCommGroup (W₁ i)] [∀ i, Module K (W₁ i)]
    [∀ i, AddCommGroup (V₂ i)] [∀ i, Module K (V₂ i)]
    [∀ i, AddCommGroup (W₂ i)] [∀ i, Module K (W₂ i)]
    (f : ∀ i, V₁ i →ₗ[K] W₁ i) (g : ∀ i, V₂ i →ₗ[K] W₂ i)
    (t₁ : PiTensorProduct K V₁) (t₂ : PiTensorProduct K V₂) :
    PiTensorProduct.map (fun i => TensorProduct.map (f i) (g i)) (MME.interchange t₁ t₂) =
      MME.interchange (PiTensorProduct.map f t₁) (PiTensorProduct.map g t₂) := by
  let F₁ : PiTensorProduct K V₁ →ₗ[K] PiTensorProduct K V₂ →ₗ[K]
      PiTensorProduct K (fun i => W₁ i ⊗[K] W₂ i) :=
    { toFun := fun x => (PiTensorProduct.map (fun i => TensorProduct.map (f i) (g i))).comp
        (MME.interchange x)
      map_add' := fun x y => by apply LinearMap.ext; intro z; simp only [LinearMap.comp_apply, map_add, LinearMap.add_apply]
      map_smul' := fun c x => by apply LinearMap.ext; intro z; simp only [LinearMap.comp_apply, map_smul, LinearMap.smul_apply]; rfl }
  let F₂ : PiTensorProduct K V₁ →ₗ[K] PiTensorProduct K V₂ →ₗ[K]
      PiTensorProduct K (fun i => W₁ i ⊗[K] W₂ i) :=
    { toFun := fun x => (MME.interchange (PiTensorProduct.map f x)).comp (PiTensorProduct.map g)
      map_add' := fun x y => by apply LinearMap.ext; intro z; simp only [LinearMap.comp_apply, map_add, LinearMap.add_apply]
      map_smul' := fun c x => by apply LinearMap.ext; intro z; simp only [LinearMap.comp_apply, map_smul, LinearMap.smul_apply]; rfl }
  have hF : F₁ = F₂ := by
    apply PiTensorProduct.ext; apply MultilinearMap.ext; intro v₁
    apply PiTensorProduct.ext; apply MultilinearMap.ext; intro v₂
    simp only [F₁, F₂, LinearMap.compMultilinearMap_apply, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.comp_apply, interchange_tprod', PiTensorProduct.map_tprod, TensorProduct.map_tmul]
  exact LinearMap.congr_fun (LinearMap.congr_fun hF t₁) t₂

private lemma piSingle_precomp_cast {K : Type u} [Field K] {a b : ℕ}
    (h : b = a) (p : Fin a) :
    (fun col : Fin b => (Pi.single p (1 : K) : Fin a → K) (Fin.cast h col)) =
      Pi.single (Fin.cast h.symm p) (1 : K) := by
  funext col; rw [Pi.single_apply, Pi.single_apply]
  refine if_congr ⟨fun e => ?_, fun e => ?_⟩ rfl rfl
  · ext; simpa only [Fin.val_cast] using congrArg Fin.val e
  · ext; simpa only [Fin.val_cast] using congrArg Fin.val e

private lemma piSingle_slice_lo {K : Type u} [Field K] {a b : ℕ}
    (h : a ≤ b) (p : Fin a) :
    (fun col : Fin b => if hc : col.1 < a then (Pi.single p (1 : K) : Fin a → K) ⟨col.1, hc⟩ else 0) =
      Pi.single (⟨p.1, Nat.lt_of_lt_of_le p.2 h⟩ : Fin b) (1 : K) := by
  funext col; by_cases hc : col.1 < a
  · rw [dif_pos hc, Pi.single_apply, Pi.single_apply]
    refine if_congr ⟨fun e => ?_, fun e => ?_⟩ rfl rfl
    · ext; simpa only [Fin.val_mk] using congrArg Fin.val e
    · ext; simpa only [Fin.val_mk] using congrArg Fin.val e
  · rw [dif_neg hc, Pi.single_eq_of_ne]
    intro e; exact hc (lt_of_eq_of_lt (congrArg Fin.val e) p.2)

private lemma piSingle_slice_shift {K : Type u} [Field K] {a b off : ℕ}
    (h : off + a ≤ b) (p : Fin a) :
    (fun col : Fin b => if hc : off ≤ col.1 ∧ col.1 < off + a then
        (Pi.single p (1 : K) : Fin a → K) ⟨col.1 - off, by omega⟩ else 0) =
      Pi.single (⟨off + p.1, by have := p.2; omega⟩ : Fin b) (1 : K) := by
  funext col; by_cases hc : off ≤ col.1 ∧ col.1 < off + a
  · rw [dif_pos hc, Pi.single_apply, Pi.single_apply]
    refine if_congr ⟨fun e => ?_, fun e => ?_⟩ rfl rfl
    · ext; have hv := congrArg Fin.val e; change col.1 - off = p.1 at hv; change col.1 = off + p.1; omega
    · ext; have hv := congrArg Fin.val e; change col.1 = off + p.1 at hv; change col.1 - off = p.1; omega
  · rw [dif_neg hc, Pi.single_eq_of_ne]
    intro e; have hv := congrArg Fin.val e; change col.1 = off + p.1 at hv; have := p.2; apply hc; omega

private lemma piSingle_slice_ge {K : Type u} [Field K] {a b off : ℕ}
    (h : off + a = b) (p : Fin a) :
    (fun col : Fin b => if hc : off ≤ col.1 then
        (Pi.single p (1 : K) : Fin a → K) ⟨col.1 - off, by have := col.2; omega⟩ else 0) =
      Pi.single (⟨off + p.1, by have := p.2; omega⟩ : Fin b) (1 : K) := by
  funext col; by_cases hc : off ≤ col.1
  · rw [dif_pos hc, Pi.single_apply, Pi.single_apply]
    refine if_congr ⟨fun e => ?_, fun e => ?_⟩ rfl rfl
    · ext; have hv := congrArg Fin.val e; change col.1 - off = p.1 at hv; change col.1 = off + p.1; omega
    · ext; have hv := congrArg Fin.val e; change col.1 = off + p.1 at hv; change col.1 - off = p.1; omega
  · rw [dif_neg hc, Pi.single_eq_of_ne]
    intro e; have hv := congrArg Fin.val e; change col.1 = off + p.1 at hv; apply hc; omega

namespace GTCP34Sol


open MME GraphTensorCP

/-! ### 1. PolyFamily Combinators & Bini Extraction -/

lemma sum_antidiagonalTuple_zero {M : Type*} [AddCommMonoid M] {d : ℕ} (f : (Fin d → ℕ) → M) :
    (Finset.Nat.antidiagonalTuple d 0).sum f = f (fun _ => 0) := by
  have heq : Finset.Nat.antidiagonalTuple d 0 = {fun _ => 0} := by
    ext x
    simp only [Finset.Nat.mem_antidiagonalTuple, Finset.mem_singleton, funext_iff]
    constructor
    · intro hx i
      have hle := Finset.single_le_sum (fun j _ => Nat.zero_le (x j)) (Finset.mem_univ i)
      omega
    · intro hx
      simp [hx]
  rw [heq, Finset.sum_singleton]

lemma card_antidiagonalTuple (d n : ℕ) (hd : 1 ≤ d) :
    (Finset.Nat.antidiagonalTuple d n).card = (n + d - 1).choose (d - 1) := by
  induction d generalizing n with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m
    · have h1 : Finset.Nat.antidiagonalTuple 1 n = {fun _ => n} := by
        ext x
        simp [funext_iff]
      rw [h1, Finset.card_singleton]
      simp
    · let S₁ := {x : Fin (m + 2) → ℕ // x ∈ Finset.Nat.antidiagonalTuple (m + 2) n}
      let S₂ := Σ ni : {ni : ℕ × ℕ // ni ∈ antidiagonal n},
        {y : Fin (m + 1) → ℕ // y ∈ Finset.Nat.antidiagonalTuple (m + 1) ni.1.2}
      let e : S₁ ≃ S₂ :=
        { toFun := fun ⟨x, hx⟩ =>
            ⟨⟨(x 0, ∑ i : Fin (m + 1), x i.succ), mem_antidiagonal.mpr <| by
              have hs := Finset.Nat.mem_antidiagonalTuple.mp hx
              rwa [Fin.sum_univ_succ] at hs⟩,
             ⟨fun i => x i.succ, Finset.Nat.mem_antidiagonalTuple.mpr rfl⟩⟩
          invFun := fun ⟨ni, y⟩ =>
            ⟨Fin.cons ni.1.1 y.1, Finset.Nat.mem_antidiagonalTuple.mpr <| by
              rw [Fin.sum_univ_succ]
              simp only [Fin.cons_zero, Fin.cons_succ]
              rw [Finset.Nat.mem_antidiagonalTuple.mp y.2]
              exact mem_antidiagonal.mp ni.2⟩
          left_inv := fun ⟨x, _⟩ => by
            ext i
            refine Fin.cases rfl (fun j => rfl) i
          right_inv := fun ⟨⟨⟨a, b⟩, hab⟩, ⟨y, hy⟩⟩ => by
            have hy_sum : ∑ i : Fin (m + 1), y i = b := Finset.Nat.mem_antidiagonalTuple.mp hy
            have hfn : (fun i : Fin (m + 1) => @Fin.cons (m + 1) (fun _ => ℕ) a y i.succ) = y :=
              funext (Fin.cons_succ (α := fun _ => ℕ) a y)
            have h1 : (@Fin.cons (m + 1) (fun _ => ℕ) a y 0,
                ∑ i : Fin (m + 1), @Fin.cons (m + 1) (fun _ => ℕ) a y i.succ) = (a, b) := by
              simp [hy_sum]
            refine Sigma.ext (Subtype.ext h1) ?_
            refine (Subtype.heq_iff_coe_eq (fun _ => by
              dsimp; simp [hy_sum])).mpr hfn }
      have hc := Fintype.card_congr e
      rw [Fintype.card_coe, Fintype.card_sigma] at hc
      rw [hc]
      have hsum : ∑ ni : {ni : ℕ × ℕ // ni ∈ antidiagonal n},
          Fintype.card {y : Fin (m + 1) → ℕ // y ∈ Finset.Nat.antidiagonalTuple (m + 1) ni.1.2} =
          ∑ ni ∈ antidiagonal n, (ni.2 + m).choose m := by
        rw [← Finset.sum_attach (antidiagonal n)
          (fun ni : ℕ × ℕ => (ni.2 + m).choose m)]
        refine Finset.sum_congr rfl fun ni _ => ?_
        rw [Fintype.card_coe, ih ni.1.2 (by omega)]
        congr 1
      rw [hsum, Finset.Nat.antidiagonal_eq_map', Finset.sum_map]
      exact (Nat.sum_range_add_choose n m).trans (by congr 1)

lemma degenerates_of_restrict {K : Type u} [Field K] {d : ℕ} {X Y : TensorObj K d}
    (h : TensorObj.Restrict X Y) : DegeneratesOfOrder X Y 0 := by
  obtain ⟨f, hf⟩ := h
  refine ⟨PolyFamily.ofRestrict f, fun k hk => absurd hk (Nat.not_lt_zero k), ?_⟩
  dsimp [PolyFamily.coeff, PolyFamily.ofRestrict]
  rw [sum_antidiagonalTuple_zero]
  simpa using hf

noncomputable def finsuppConv {A B C : Type*} [AddCommMonoid A] [AddCommMonoid B] [AddCommMonoid C]
    (mul : A →+ B →+ C) (f : ℕ →₀ A) (g : ℕ →₀ B) : ℕ →₀ C :=
  f.sum fun a x => g.sum fun b y => Finsupp.single (a + b) (mul x y)

lemma finsuppConv_apply {A B C : Type*} [AddCommMonoid A] [AddCommMonoid B] [AddCommMonoid C]
    (mul : A →+ B →+ C) (f : ℕ →₀ A) (g : ℕ →₀ B) (n : ℕ) :
    finsuppConv mul f g n = ∑ ab ∈ antidiagonal n, mul (f ab.1) (g ab.2) := by
  dsimp [finsuppConv]
  simp only [Finsupp.sum_apply, Finsupp.single_apply]
  have hf : ∀ a ∉ f.support, (∑ b ∈ g.support, if a + b = n then mul (f a) (g b) else 0) = 0 :=
    fun a ha => Finset.sum_eq_zero fun b _ => by
      rw [Finsupp.notMem_support_iff.mp ha, map_zero, AddMonoidHom.zero_apply, ite_self]
  have hg : ∀ a, ∀ b ∉ g.support, (if a + b = n then mul (f a) (g b) else 0) = 0 :=
    fun a b hb => by rw [Finsupp.notMem_support_iff.mp hb, map_zero, ite_self]
  calc ∑ a ∈ f.support, ∑ b ∈ g.support, (if a + b = n then mul (f a) (g b) else 0)
      = ∑ a ∈ Finset.range (n + 1), ∑ b ∈ g.support, (if a + b = n then mul (f a) (g b) else 0) := by
        refine (Finset.sum_subset_zero_on_sdiff (s₁ := f.support) (s₂ := f.support ∪ Finset.range (n + 1))
          Finset.subset_union_left (fun a ha => hf a (Finset.mem_sdiff.mp ha).2) fun _ _ => rfl).trans ?_
        refine (Finset.sum_subset_zero_on_sdiff (s₁ := Finset.range (n + 1)) (s₂ := f.support ∪ Finset.range (n + 1))
          Finset.subset_union_right (fun a ha => ?_) fun _ _ => rfl).symm
        have ha' : n + 1 ≤ a := by
          have := (Finset.mem_sdiff.mp ha).2
          rw [Finset.mem_range, not_lt] at this
          exact this
        exact Finset.sum_eq_zero fun b _ => if_neg (by omega)
    _ = ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1),
          (if a + b = n then mul (f a) (g b) else 0) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        refine (Finset.sum_subset_zero_on_sdiff (s₁ := g.support) (s₂ := g.support ∪ Finset.range (n + 1))
          Finset.subset_union_left (fun b hb => hg a b (Finset.mem_sdiff.mp hb).2) fun _ _ => rfl).trans ?_
        refine (Finset.sum_subset_zero_on_sdiff (s₁ := Finset.range (n + 1)) (s₂ := g.support ∪ Finset.range (n + 1))
          Finset.subset_union_right (fun b hb => ?_) fun _ _ => rfl).symm
        have hb' : n + 1 ≤ b := by
          have := (Finset.mem_sdiff.mp hb).2
          rw [Finset.mem_range, not_lt] at this
          exact this
        exact if_neg (by omega)
    _ = ∑ ab ∈ antidiagonal n, mul (f ab.1) (g ab.2) := by
        rw [← Finset.sum_product']
        rw [← Finset.sum_filter (p := fun ab : ℕ × ℕ => ab.1 + ab.2 = n)]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, mem_antidiagonal]
        omega

lemma sum_antidiagonalTuple_pi_antidiagonal {M : Type*} [AddCommMonoid M]
    (d k : ℕ) (g : (Fin d → ℕ) → (Fin d → ℕ) → M) :
    (∑ j ∈ Finset.Nat.antidiagonalTuple d k,
      ∑ ab : (i : Fin d) → {x : ℕ × ℕ // x ∈ antidiagonal (j i)},
        g (fun i => (ab i).1.1) (fun i => (ab i).1.2)) =
    ∑ kk ∈ antidiagonal k,
      ∑ u ∈ Finset.Nat.antidiagonalTuple d kk.1,
        ∑ v ∈ Finset.Nat.antidiagonalTuple d kk.2, g u v := by
  let S₁ := Σ j : {j : Fin d → ℕ // j ∈ Finset.Nat.antidiagonalTuple d k},
    ((i : Fin d) → {x : ℕ × ℕ // x ∈ antidiagonal (j.1 i)})
  let S₂ := Σ kk : {kk : ℕ × ℕ // kk ∈ antidiagonal k},
    {u : Fin d → ℕ // u ∈ Finset.Nat.antidiagonalTuple d kk.1.1} ×
    {v : Fin d → ℕ // v ∈ Finset.Nat.antidiagonalTuple d kk.1.2}
  let e : S₁ ≃ S₂ :=
    { toFun := fun ⟨j, ab⟩ =>
        ⟨⟨(∑ i, (ab i).1.1, ∑ i, (ab i).1.2), mem_antidiagonal.mpr <| by
          have hj := Finset.Nat.mem_antidiagonalTuple.mp j.2
          have hab : ∀ i, (ab i).1.1 + (ab i).1.2 = j.1 i := fun i =>
            mem_antidiagonal.mp (ab i).2
          rw [← Finset.sum_add_distrib]
          simpa [hab] using hj⟩,
         (⟨fun i => (ab i).1.1, Finset.Nat.mem_antidiagonalTuple.mpr rfl⟩,
          ⟨fun i => (ab i).1.2, Finset.Nat.mem_antidiagonalTuple.mpr rfl⟩)⟩
      invFun := fun ⟨kk, u, v⟩ =>
        ⟨⟨fun i => u.1 i + v.1 i, Finset.Nat.mem_antidiagonalTuple.mpr <| by
          rw [Finset.sum_add_distrib, Finset.Nat.mem_antidiagonalTuple.mp u.2,
            Finset.Nat.mem_antidiagonalTuple.mp v.2]
          exact mem_antidiagonal.mp kk.2⟩,
         fun i => ⟨(u.1 i, v.1 i), mem_antidiagonal.mpr rfl⟩⟩
      left_inv := fun ⟨⟨j, hj⟩, ab⟩ => by
        have hab : ∀ i, (ab i).1.1 + (ab i).1.2 = j i := fun i =>
          mem_antidiagonal.mp (ab i).2
        have hfun : (fun i => (ab i).1.1 + (ab i).1.2) = j := funext hab
        refine Sigma.ext (Subtype.ext hfun) ?_
        refine Function.hfunext rfl fun i₁ i₂ hi => ?_
        subst hi
        exact (Subtype.heq_iff_coe_eq (fun _ => by dsimp only; rw [hab i₁])).mpr rfl
      right_inv := fun ⟨⟨⟨k₁, k₂⟩, hkk⟩, ⟨u, hu⟩, ⟨v, hv⟩⟩ => by
        have h1 : ∑ i, u i = k₁ := Finset.Nat.mem_antidiagonalTuple.mp hu
        have h2 : ∑ i, v i = k₂ := Finset.Nat.mem_antidiagonalTuple.mp hv
        refine Sigma.ext (Subtype.ext (Prod.ext h1 h2)) ?_
        refine heq_of_eqRec_eq (by subst h1 h2; rfl) ?_
        subst h1 h2; rfl }
  have lhs_eq : (∑ j ∈ Finset.Nat.antidiagonalTuple d k,
      ∑ ab : (i : Fin d) → {x : ℕ × ℕ // x ∈ antidiagonal (j i)},
        g (fun i => (ab i).1.1) (fun i => (ab i).1.2)) =
      ∑ x : S₁, g (fun i => (x.2 i).1.1) (fun i => (x.2 i).1.2) := by
    rw [Fintype.sum_sigma]
    refine (Finset.sum_attach (Finset.Nat.antidiagonalTuple d k) (fun j =>
      ∑ ab : (i : Fin d) → {x : ℕ × ℕ // x ∈ antidiagonal (j i)},
        g (fun i => (ab i).1.1) (fun i => (ab i).1.2))).symm
  have rhs_eq : (∑ kk ∈ antidiagonal k,
      ∑ u ∈ Finset.Nat.antidiagonalTuple d kk.1,
        ∑ v ∈ Finset.Nat.antidiagonalTuple d kk.2, g u v) =
      ∑ y : S₂, g y.2.1.1 y.2.2.1 := by
    rw [Fintype.sum_sigma, ← Finset.sum_attach (antidiagonal k)]
    refine Finset.sum_congr rfl fun kk _ => ?_
    rw [Fintype.sum_prod_type, ← Finset.sum_attach (Finset.Nat.antidiagonalTuple d kk.1.1)]
    refine Finset.sum_congr rfl fun u _ => ?_
    exact (Finset.sum_attach (Finset.Nat.antidiagonalTuple d kk.1.2) (fun v => g u.1 v)).symm
  rw [lhs_eq, rhs_eq]
  exact Fintype.sum_equiv e _ _ fun _ => rfl

lemma piTensorProduct_map_sum {K : Type u} [Field K] {d : ℕ}
    {V W : Fin d → Type u} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)]
    {ι : Fin d → Type*} [∀ i, Fintype (ι i)]
    (f : ∀ i, ι i → (V i →ₗ[K] W i)) (t : PiTensorProduct K V) :
    PiTensorProduct.map (fun i => ∑ j : ι i, f i j) t =
      ∑ g : (i : Fin d) → ι i, PiTensorProduct.map (fun i => f i (g i)) t := by
  induction t using PiTensorProduct.induction_on with
  | smul_tprod c v =>
    simp only [LinearMap.map_smul, PiTensorProduct.map_tprod, LinearMap.sum_apply, ← Finset.smul_sum]
    congr 1
    exact MultilinearMap.map_sum (PiTensorProduct.tprod K) (fun i j => f i j (v i))
  | add x y ihx ihy =>
    simp only [LinearMap.map_add, ihx, ihy, Finset.sum_add_distrib]

private lemma piTensorProduct_map_eq_zero_of_eq_zero {K : Type u} [Field K] {d : ℕ}
    {V W : Fin d → Type u} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)]
    (f : ∀ i, V i →ₗ[K] W i) {i₀ : Fin d} (h0 : f i₀ = 0) (t : PiTensorProduct K V) :
    PiTensorProduct.map f t = 0 := by
  induction t using PiTensorProduct.induction_on with
  | smul_tprod c v =>
    rw [LinearMap.map_smul, PiTensorProduct.map_tprod]
    have hzero : (PiTensorProduct.tprod K) (fun i => f i (v i)) = 0 :=
      MultilinearMap.map_coord_zero (PiTensorProduct.tprod K) i₀ (by simp [h0])
    rw [hzero, smul_zero]
  | add x y ihx ihy => rw [LinearMap.map_add, ihx, ihy, add_zero]

noncomputable def polyFamilyStretch {K : Type u} [Field K] {d : ℕ} {X Y : TensorObj K d}
    (Φ : PolyFamily X Y) (M : ℕ) (_hM : 0 < M) : PolyFamily X Y where
  A i := (Φ.A i).mapDomain (fun b => M * b)

lemma polyFamilyStretch_coeff {K : Type u} [Field K] {d : ℕ} {X Y : TensorObj K d}
    (Φ : PolyFamily X Y) (M : ℕ) (hM : 0 < M) (k : ℕ) :
    (polyFamilyStretch Φ M hM).coeff k =
      if M ∣ k then Φ.coeff (k / M) else 0 := by
  dsimp [PolyFamily.coeff, polyFamilyStretch]
  have hinj : Function.Injective (fun b : ℕ => M * b) := fun a b h =>
    Nat.eq_of_mul_eq_mul_left hM h
  have hmap : ∀ i n, (Φ.A i).mapDomain (fun b => M * b) n =
      if M ∣ n then Φ.A i (n / M) else 0 := fun i n => by
    by_cases hdiv : M ∣ n
    · obtain ⟨q, rfl⟩ := hdiv
      rw [if_pos (dvd_mul_right M q), Nat.mul_div_cancel_left q hM]
      exact Finsupp.mapDomain_apply hinj _ _
    · rw [if_neg hdiv]
      rw [Finsupp.mapDomain_of_notMem_range]
      rintro ⟨q, rfl⟩
      exact hdiv (dvd_mul_right M q)
  split_ifs with hdiv
  · obtain ⟨q, rfl⟩ := hdiv
    rw [Nat.mul_div_cancel_left q hM]
    let e : {v : Fin d → ℕ // v ∈ Finset.Nat.antidiagonalTuple d q} →
        {j : Fin d → ℕ // j ∈ Finset.Nat.antidiagonalTuple d (M * q)} := fun v =>
      ⟨fun i => M * v.1 i, Finset.Nat.mem_antidiagonalTuple.mpr <| by
        rw [← Finset.mul_sum, Finset.Nat.mem_antidiagonalTuple.mp v.2]⟩
    have he_inj : Function.Injective e := fun v₁ v₂ h => by
      ext i
      have := congrFun (congrArg Subtype.val h) i
      exact hinj this
    have hzero : ∀ j ∈ Finset.Nat.antidiagonalTuple d (M * q),
        j ∉ Set.range (fun v : {v : Fin d → ℕ // v ∈ Finset.Nat.antidiagonalTuple d q} => (e v).1) →
        PiTensorProduct.map (fun i => (Φ.A i).mapDomain (fun b => M * b) (j i)) Y.t = 0 := by
      intro j hj hnot
      have hnd : ∃ i, ¬ M ∣ j i := by
        by_contra hall
        push Not at hall
        let v : Fin d → ℕ := fun i => j i / M
        have hv : v ∈ Finset.Nat.antidiagonalTuple d q := by
          rw [Finset.Nat.mem_antidiagonalTuple]
          have hsum : ∑ i, M * v i = M * q := by
            have heq : ∀ i, M * v i = j i := fun i => Nat.mul_div_cancel' (hall i)
            simp_rw [heq]
            exact Finset.Nat.mem_antidiagonalTuple.mp hj
          rw [← Finset.mul_sum] at hsum
          exact hinj hsum
        exact hnot ⟨⟨v, hv⟩, funext fun i => Nat.mul_div_cancel' (hall i)⟩
      obtain ⟨i₀, hi₀⟩ := hnd
      exact piTensorProduct_map_eq_zero_of_eq_zero _ (by rw [hmap, if_neg hi₀]) Y.t
    have hsub : Finset.univ.image (fun v : {v : Fin d → ℕ // v ∈ Finset.Nat.antidiagonalTuple d q} => (e v).1) ⊆
        Finset.Nat.antidiagonalTuple d (M * q) := by
      intro j hj
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hj
      exact (e v).2
    rw [← Finset.sum_subset hsub (fun j hj hnot => hzero j hj (by simpa using hnot))]
    rw [Finset.sum_image (fun v₁ _ v₂ _ h => he_inj (Subtype.ext h))]
    rw [← Finset.sum_attach (Finset.Nat.antidiagonalTuple d q)]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hfn : (fun i => (Φ.A i).mapDomain (fun b => M * b) ((e v).1 i)) = fun i => Φ.A i (v.1 i) := by
      funext i
      simp [e, hmap, Nat.mul_div_cancel_left _ hM]
    rw [hfn]
  · refine Finset.sum_eq_zero fun j hj => ?_
    have hnd : ∃ i, ¬ M ∣ j i := by
      by_contra hall
      push Not at hall
      exact hdiv (by
        rw [← Finset.Nat.mem_antidiagonalTuple.mp hj]
        exact Finset.dvd_sum fun i _ => hall i)
    obtain ⟨i₀, hi₀⟩ := hnd
    exact piTensorProduct_map_eq_zero_of_eq_zero _ (by rw [hmap, if_neg hi₀]) Y.t

lemma degeneratesOfOrder_trans {K : Type u} [Field K] {d : ℕ} {X Y Z : TensorObj K d}
    {h₁ h₂ : ℕ} (hXY : DegeneratesOfOrder X Y h₁) (hYZ : DegeneratesOfOrder Y Z h₂) :
    DegeneratesOfOrder X Z ((h₁ + 1) * h₂ + h₁) := by
  obtain ⟨Φ₁, h1lt, h1eq⟩ := hXY
  obtain ⟨Φ₂, h2lt, h2eq⟩ := hYZ
  let M := h₁ + 1
  have hM : 0 < M := Nat.succ_pos h₁
  let Φ₂' := polyFamilyStretch Φ₂ M hM
  let compHom (i : Fin d) : (Y.V i →ₗ[K] X.V i) →+ (Z.V i →ₗ[K] Y.V i) →+ (Z.V i →ₗ[K] X.V i) :=
    { toFun := fun L₁ =>
        { toFun := fun L₂ => L₁ ∘ₗ L₂
          map_zero' := LinearMap.comp_zero _
          map_add' := fun x y => by ext z; simp }
      map_zero' := by ext; simp
      map_add' := by intros; ext; simp }
  let Φ : PolyFamily X Z :=
    { A := fun i => finsuppConv (compHom i) (Φ₁.A i) (Φ₂'.A i) }
  have hcoeff : ∀ k : ℕ, Φ.coeff k =
      ∑ kk ∈ antidiagonal k,
        (Finset.Nat.antidiagonalTuple d kk.1).sum fun u =>
          PiTensorProduct.map (fun i => Φ₁.A i (u i)) (Φ₂'.coeff kk.2) := by
    intro k
    dsimp [PolyFamily.coeff, Φ]
    have h1 : ∀ j ∈ Finset.Nat.antidiagonalTuple d k,
        PiTensorProduct.map (fun i => finsuppConv (compHom i) (Φ₁.A i) (Φ₂'.A i) (j i)) Z.t =
        ∑ ab : (i : Fin d) → {x : ℕ × ℕ // x ∈ antidiagonal (j i)},
          PiTensorProduct.map (fun i => Φ₁.A i (ab i).1.1 ∘ₗ Φ₂'.A i (ab i).1.2) Z.t := by
      intro j _
      have hsum : (fun i => finsuppConv (compHom i) (Φ₁.A i) (Φ₂'.A i) (j i)) =
          fun i => ∑ ab : {x : ℕ × ℕ // x ∈ antidiagonal (j i)},
            Φ₁.A i ab.1.1 ∘ₗ Φ₂'.A i ab.1.2 := by
        ext i x
        rw [finsuppConv_apply, ← Finset.sum_attach (antidiagonal (j i))]
        simp [compHom]
      rw [hsum]
      exact piTensorProduct_map_sum _ Z.t
    rw [Finset.sum_congr rfl h1]
    have hsplit := sum_antidiagonalTuple_pi_antidiagonal d k (fun u v =>
      PiTensorProduct.map (fun i => Φ₁.A i (u i) ∘ₗ Φ₂'.A i (v i)) Z.t)
    rw [hsplit]
    refine Finset.sum_congr rfl fun kk _ => ?_
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [lm_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← LinearMap.comp_apply, ← PiTensorProduct.map_comp]
  refine ⟨Φ, fun k hk => ?_, ?_⟩
  · rw [hcoeff k]
    refine Finset.sum_eq_zero fun kk hkk => ?_
    have hkk_eq := mem_antidiagonal.mp hkk
    rw [polyFamilyStretch_coeff]
    split_ifs with hdiv
    · obtain ⟨q, hq⟩ := hdiv
      by_cases hqh : q < h₂
      · rw [hq, Nat.mul_div_cancel_left q hM, h2lt q hqh]
        exact Finset.sum_eq_zero fun _ _ => LinearMap.map_zero _
      · have hq_ge : h₂ ≤ q := Nat.le_of_not_lt hqh
        rcases eq_or_lt_of_le hq_ge with rfl | hq_gt
        · have hk1 : kk.1 < h₁ := by
            have hMeq : M * h₂ = (h₁ + 1) * h₂ := rfl
            rw [hq, hMeq] at hkk_eq
            omega
          rw [hq, Nat.mul_div_cancel_left h₂ hM, h2eq]
          exact h1lt kk.1 hk1
        · exfalso
          have h1le : M * (h₂ + 1) ≤ M * q := Nat.mul_le_mul_left M hq_gt
          have hM_ge : (h₁ + 1) * h₂ + (h₁ + 1) ≤ kk.2 := by
            rw [hq]
            calc (h₁ + 1) * h₂ + (h₁ + 1) = M * (h₂ + 1) := by dsimp only [M]; ring
              _ ≤ M * q := h1le
          omega
    · exact Finset.sum_eq_zero fun _ _ => LinearMap.map_zero _
  · rw [hcoeff (M * h₂ + h₁)]
    rw [← Finset.sum_subset (s₁ := {(h₁, M * h₂)}) (Finset.singleton_subset_iff.mpr
      (mem_antidiagonal.mpr (by omega)))]
    · rw [Finset.sum_singleton, polyFamilyStretch_coeff, if_pos (dvd_mul_right M h₂),
        Nat.mul_div_cancel_left h₂ hM, h2eq]
      exact h1eq
    · intro kk hkk hne
      have hkk_eq := mem_antidiagonal.mp hkk
      rw [Finset.mem_singleton] at hne
      rw [polyFamilyStretch_coeff]
      split_ifs with hdiv
      · obtain ⟨q, hq⟩ := hdiv
        by_cases hqh : q < h₂
        · rw [hq, Nat.mul_div_cancel_left q hM, h2lt q hqh]
          exact Finset.sum_eq_zero fun _ _ => LinearMap.map_zero _
        · have hq_ge : h₂ ≤ q := Nat.le_of_not_lt hqh
          rcases eq_or_lt_of_le hq_ge with rfl | hq_gt
          · have hk1 : kk.1 < h₁ := by
              by_contra hge
              have : kk = (h₁, M * h₂) := Prod.ext (by omega) hq
              exact hne this
            rw [hq, Nat.mul_div_cancel_left h₂ hM, h2eq]
            exact h1lt kk.1 hk1
          · exfalso
            have h1le : M * (h₂ + 1) ≤ M * q := Nat.mul_le_mul_left M hq_gt
            have hM_ge : (h₁ + 1) * h₂ + (h₁ + 1) ≤ kk.2 := by
              rw [hq]
              calc (h₁ + 1) * h₂ + (h₁ + 1) = M * (h₂ + 1) := by dsimp only [M]; ring
                _ ≤ M * q := h1le
            dsimp only [M] at hkk_eq
            omega
      · exact Finset.sum_eq_zero fun _ _ => LinearMap.map_zero _

lemma degenerates_trans {K : Type u} [Field K] {d : ℕ} {X Y Z : TensorObj K d}
    (hXY : Degenerates X Y) (hYZ : Degenerates Y Z) : Degenerates X Z := by
  obtain ⟨h₁, h1⟩ := hXY
  obtain ⟨h₂, h2⟩ := hYZ
  exact ⟨_, degeneratesOfOrder_trans h1 h2⟩

lemma degeneratesOfOrder_kron {K : Type u} [Field K] {d : ℕ}
    {X₁ Y₁ X₂ Y₂ : TensorObj K d} {h₁ h₂ : ℕ}
    (hX₁ : DegeneratesOfOrder X₁ Y₁ h₁) (hX₂ : DegeneratesOfOrder X₂ Y₂ h₂) :
    DegeneratesOfOrder (X₁.kron X₂) (Y₁.kron Y₂) (h₁ + h₂) := by
  obtain ⟨Φ₁, h1lt, h1eq⟩ := hX₁
  obtain ⟨Φ₂, h2lt, h2eq⟩ := hX₂
  let tmulHom (i : Fin d) : (Y₁.V i →ₗ[K] X₁.V i) →+ (Y₂.V i →ₗ[K] X₂.V i) →+
      (Y₁.V i ⊗[K] Y₂.V i →ₗ[K] X₁.V i ⊗[K] X₂.V i) :=
    { toFun := fun L₁ =>
        { toFun := fun L₂ => TensorProduct.map L₁ L₂
          map_zero' := TensorProduct.map_zero_right _
          map_add' := TensorProduct.map_add_right _ }
      map_zero' := by ext L₂ y; simp only [AddMonoidHom.zero_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk, TensorProduct.map_zero_left]
      map_add' := by intros; ext L₂ y; simp only [AddMonoidHom.add_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk, TensorProduct.map_add_left] }
  let Φ : PolyFamily (X₁.kron X₂) (Y₁.kron Y₂) :=
    { A := fun i => finsuppConv (tmulHom i) (Φ₁.A i) (Φ₂.A i) }
  have hinter : ∀ (f₁ : ∀ i, Y₁.V i →ₗ[K] X₁.V i) (f₂ : ∀ i, Y₂.V i →ₗ[K] X₂.V i)
      (t₁ : PiTensorProduct K Y₁.V) (t₂ : PiTensorProduct K Y₂.V),
      PiTensorProduct.map (fun i => TensorProduct.map (f₁ i) (f₂ i)) (interchange t₁ t₂) =
        interchange (PiTensorProduct.map f₁ t₁) (PiTensorProduct.map f₂ t₂) :=
    _root_.map_interchange' 
  have hcoeff : ∀ k : ℕ, Φ.coeff k =
      ∑ kk ∈ antidiagonal k, interchange (Φ₁.coeff kk.1) (Φ₂.coeff kk.2) := by
    intro k
    change (∑ j ∈ Finset.Nat.antidiagonalTuple d k,
        (PiTensorProduct.map fun i => (finsuppConv (tmulHom i) (Φ₁.A i) (Φ₂.A i)) (j i))
          (interchange Y₁.t Y₂.t)) =
      ∑ kk ∈ antidiagonal k, interchange (Φ₁.coeff kk.1) (Φ₂.coeff kk.2)
    have h1 : ∀ j ∈ Finset.Nat.antidiagonalTuple d k,
        PiTensorProduct.map (fun i => finsuppConv (tmulHom i) (Φ₁.A i) (Φ₂.A i) (j i))
          (interchange Y₁.t Y₂.t) =
        ∑ ab : (i : Fin d) → {x : ℕ × ℕ // x ∈ antidiagonal (j i)},
          interchange (PiTensorProduct.map (fun i => Φ₁.A i (ab i).1.1) Y₁.t)
            (PiTensorProduct.map (fun i => Φ₂.A i (ab i).1.2) Y₂.t) := by
      intro j _
      have hsum : (fun i => finsuppConv (tmulHom i) (Φ₁.A i) (Φ₂.A i) (j i)) =
          fun i => ∑ ab : {x : ℕ × ℕ // x ∈ antidiagonal (j i)},
            TensorProduct.map (Φ₁.A i ab.1.1) (Φ₂.A i ab.1.2) := by
        ext i x
        rw [finsuppConv_apply, ← Finset.sum_attach (antidiagonal (j i))]
        simp only [tmulHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]; rfl
      rw [hsum, piTensorProduct_map_sum]
      refine Finset.sum_congr rfl fun ab _ => hinter _ _ _ _
    rw [Finset.sum_congr rfl h1]
    have hsplit := sum_antidiagonalTuple_pi_antidiagonal d k (fun u v =>
      interchange (PiTensorProduct.map (fun i => Φ₁.A i (u i)) Y₁.t)
        (PiTensorProduct.map (fun i => Φ₂.A i (v i)) Y₂.t))
    rw [hsplit]
    refine Finset.sum_congr rfl fun kk _ => ?_
    dsimp [PolyFamily.coeff]
    rw [lm_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    symm
    rw [lm_sum, LinearMap.sum_apply]
  refine ⟨Φ, fun k hk => ?_, ?_⟩
  · rw [hcoeff k]
    refine Finset.sum_eq_zero fun kk hkk => ?_
    have hkk_eq := mem_antidiagonal.mp hkk
    by_cases hk1 : kk.1 < h₁
    · rw [h1lt kk.1 hk1, LinearMap.map_zero, LinearMap.zero_apply]; rfl
    · have hk2 : kk.2 < h₂ := by omega
      rw [h2lt kk.2 hk2, LinearMap.map_zero]; rfl
  · rw [hcoeff (h₁ + h₂)]
    rw [← Finset.sum_subset (s₁ := {(h₁, h₂)}) (Finset.singleton_subset_iff.mpr
      (mem_antidiagonal.mpr rfl))]
    · rw [Finset.sum_singleton, h1eq, h2eq]; rfl
    · intro kk hkk hne
      have hkk_eq := mem_antidiagonal.mp hkk
      rw [Finset.mem_singleton] at hne
      by_cases hk1 : kk.1 < h₁
      · rw [h1lt kk.1 hk1, LinearMap.map_zero, LinearMap.zero_apply]
      · have hk2 : kk.2 < h₂ := by
          by_contra hge
          exact hne (Prod.ext (by omega) (by omega))
        rw [h2lt kk.2 hk2, LinearMap.map_zero]

lemma degeneratesOfOrder_kronPow {K : Type u} [Field K] {d : ℕ}
    {X Y : TensorObj K d} {h : ℕ} (hXY : DegeneratesOfOrder X Y h) (N : ℕ) :
    DegeneratesOfOrder (X.kronPow N) (Y.kronPow N) (h * N) := by
  induction N with
  | zero =>
    rw [Nat.mul_zero]
    exact degenerates_of_restrict ⟨fun _ => LinearMap.id, by
      show PiTensorProduct.map (fun _ => LinearMap.id) TensorObj.oneObj.t = TensorObj.oneObj.t
      rw [PiTensorProduct.map_id]; rfl⟩
  | succ n ih =>
    rw [TensorObj.kronPow, TensorObj.kronPow, Nat.mul_succ]
    exact (add_comm h (h * n)) ▸ degeneratesOfOrder_kron hXY ih

lemma degeneratesOfOrder_le_choose_mul {K : Type u} [Field K] {d : ℕ} (hd : 1 ≤ d)
    {X Y : TensorObj K d} {b : ℕ} (hXY : DegeneratesOfOrder X Y b) :
    TensorObj.Restrict X ((TensorObj.diagObj K d ((b + d - 1).choose (d - 1))).kron Y) := by
  obtain ⟨Φ, _, hbeq⟩ := hXY
  set q := (b + d - 1).choose (d - 1)
  have hcard : (Finset.Nat.antidiagonalTuple d b).card = q := card_antidiagonalTuple d b hd
  let xEquiv : Fin q ≃ {x : Fin d → ℕ // x ∈ Finset.Nat.antidiagonalTuple d b} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard])).symm
  let f : ∀ i : Fin d, ((Fin q → K) ⊗[K] Y.V i) →ₗ[K] X.V i := fun i =>
    TensorProduct.lift
      { toFun := fun v => (∑ a : Fin q, v a • Φ.A i ((xEquiv a).1 i))
        map_add' := fun v₁ v₂ => by
          change ∑ a : Fin q, (v₁ a + v₂ a) • Φ.A i ((xEquiv a).1 i) =
            (∑ a : Fin q, v₁ a • Φ.A i ((xEquiv a).1 i)) + ∑ a : Fin q, v₂ a • Φ.A i ((xEquiv a).1 i)
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun a _ => add_smul (v₁ a) (v₂ a) (Φ.A i ((xEquiv a).1 i))
        map_smul' := fun c v => by
          change ∑ a : Fin q, (c * v a) • Φ.A i ((xEquiv a).1 i) =
            c • ∑ a : Fin q, v a • Φ.A i ((xEquiv a).1 i)
          rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun a _ => mul_smul c (v a) (Φ.A i ((xEquiv a).1 i)) }
  refine ⟨f, ?_⟩
  have hf_single : ∀ (a : Fin q) (i : Fin d),
      (f i).comp (TensorProduct.mk K (Fin q → K) (Y.V i) (Pi.single a (1 : K))) =
        Φ.A i ((xEquiv a).1 i) := fun a i => by
    ext y
    dsimp only [f]
    rw [LinearMap.comp_apply, TensorProduct.mk_apply, TensorProduct.lift.tmul]
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [LinearMap.coe_sum, Finset.sum_apply, Finset.sum_eq_single a]
    · rw [LinearMap.smul_apply, Pi.single_eq_same, one_smul]
    · intro a' _ ha'; rw [LinearMap.smul_apply, Pi.single_eq_of_ne ha', zero_smul]
    · intro h; exact absurd (Finset.mem_univ a) h
  have hdiag : (TensorObj.diagObj K d q).t =
      ∑ a : Fin q, tprod K (fun _ => (Pi.single a (1 : K) : Fin q → K)) := rfl
  have hinter_sum : ∀ (a : Fin q) (t : PiTensorProduct K Y.V),
      PiTensorProduct.map f (interchange (tprod K (fun _ => (Pi.single a (1 : K) : Fin q → K))) t) =
        PiTensorProduct.map (fun i => Φ.A i ((xEquiv a).1 i)) t := fun a t => by
    let F₁ : PiTensorProduct K Y.V →ₗ[K] PiTensorProduct K X.V :=
      (PiTensorProduct.map f).comp (interchange (tprod K (fun _ => (Pi.single a (1 : K) : Fin q → K))))
    let F₂ : PiTensorProduct K Y.V →ₗ[K] PiTensorProduct K X.V :=
      PiTensorProduct.map (fun i => Φ.A i ((xEquiv a).1 i))
    have hF : F₁ = F₂ := by
      apply PiTensorProduct.ext; apply MultilinearMap.ext; intro v
      simp only [F₁, F₂, LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
        _root_.interchange_tprod', PiTensorProduct.map_tprod]
      congr 1; funext i
      exact LinearMap.congr_fun (hf_single a i) (v i)
    exact LinearMap.congr_fun hF t
  show PiTensorProduct.map f (interchange (TensorObj.diagObj K d q).t Y.t) = X.t
  have hsum_inter : interchange (∑ a : Fin q, tprod K (fun _ : Fin d => (Pi.single a (1 : K) : Fin q → K))) Y.t =
      ∑ a : Fin q, interchange (tprod K (fun _ : Fin d => (Pi.single a (1 : K) : Fin q → K))) Y.t := by
    rw [lm_sum, LinearMap.sum_apply]
  change PiTensorProduct.map f (interchange
      (∑ a : Fin q, tprod K (fun _ : Fin d => (Pi.single a (1 : K) : Fin q → K))) Y.t) = X.t
  rw [hsum_inter, lm_sum]
  rw [Finset.sum_congr rfl fun a _ => hinter_sum a Y.t]
  rw [← hbeq, PolyFamily.coeff, ← Finset.sum_attach (Finset.Nat.antidiagonalTuple d b)]
  exact Fintype.sum_equiv xEquiv _ _ fun _ => rfl

lemma degenerates_spec_le {K : Type u} [Field K] {d : ℕ} (hd : 1 < d)
    {X Y : TensorObj K d} (hXY : Degenerates X Y) (φ : Spec K d hd) :
    φ (TensorQ.toQ X) ≤ φ (TensorQ.toQ Y) := by
  obtain ⟨b, hb⟩ := hXY
  have h1 : 1 ≤ d := by omega
  have hle_N : ∀ N : ℕ, 1 ≤ N →
      (φ (TensorQ.toQ X)) ^ N ≤
        (((b * N + d - 1).choose (d - 1) : ℕ) : ℝ) * (φ (TensorQ.toQ Y)) ^ N := by
    intro N _
    have hpow := degeneratesOfOrder_le_choose_mul h1 (degeneratesOfOrder_kronPow hb N)
    set q := (b * N + d - 1).choose (d - 1)
    have hq_le : (TensorQ.tensorStrassen K d hd).le (TensorQ.toQ (X.kronPow N))
        ((q : TensorQ K d) * TensorQ.toQ (Y.kronPow N)) := by
      show TensorQ.le (TensorQ.toQ (X.kronPow N))
        (TensorQ.toQ ((TensorObj.diagObj K d q).kron (Y.kronPow N)))
      rw [TensorQ.le_toQ]
      exact hpow
    have hφ : φ (TensorQ.toQ (X.kronPow N)) ≤
        φ ((q : TensorQ K d) * TensorQ.toQ (Y.kronPow N)) := φ.monotone' hq_le
    rw [TensorQ.toQ_kronPow, TensorQ.toQ_kronPow, map_mul, map_pow, map_pow, map_natCast] at hφ
    exact hφ
  have hX_nn : 0 ≤ φ (TensorQ.toQ X) := MME.AsymptoticSpectrumPoint.nonneg φ _
  have hY_nn : 0 ≤ φ (TensorQ.toQ Y) := MME.AsymptoticSpectrumPoint.nonneg φ _
  have hchoose_le : ∀ N : ℕ, 1 ≤ N →
      ((b * N + d - 1).choose (d - 1) : ℝ) ≤ (b * (N : ℝ) + d) ^ (d - 1) := by
    intro N _
    have h1' : (b * N + d - 1).choose (d - 1) ≤ (b * N + d - 1) ^ (d - 1) := by
      have hfac := Nat.descFactorial_le_pow (b * N + d - 1) (d - 1)
      have hch := Nat.choose_eq_descFactorial_div_factorial (b * N + d - 1) (d - 1)
      calc (b * N + d - 1).choose (d - 1)
          = (b * N + d - 1).descFactorial (d - 1) / (d - 1).factorial := hch
        _ ≤ (b * N + d - 1).descFactorial (d - 1) := Nat.div_le_self _ _
        _ ≤ (b * N + d - 1) ^ (d - 1) := hfac
    have h2' : ((b * N + d - 1 : ℕ) : ℝ) ≤ b * (N : ℝ) + d := by
      have : b * N + d - 1 ≤ b * N + d := Nat.sub_le _ _
      exact_mod_cast this
    exact (Nat.cast_le.mpr h1').trans (by push_cast; gcongr)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hbd_pos : (0 : ℝ) < (b : ℝ) + (d : ℝ) := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) hd_pos
  have hpow_rpow : ∀ N : ℕ, 1 ≤ N →
      φ (TensorQ.toQ X) ≤ ((b * (N : ℝ) + d) ^ ((1 : ℝ) / N)) ^ (d - 1) * φ (TensorQ.toQ Y) := by
    intro N hN
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have h1N_nn : (0 : ℝ) ≤ (1 : ℝ) / N := one_div_nonneg.mpr hNpos.le
    have hbase_nn : (0 : ℝ) ≤ b * (N : ℝ) + d :=
      add_nonneg (mul_nonneg (Nat.cast_nonneg _) hNpos.le) hd_pos.le
    have h1'' := (hle_N N hN).trans (mul_le_mul_of_nonneg_right (hchoose_le N hN) (pow_nonneg hY_nn N))
    have hr := Real.rpow_le_rpow (pow_nonneg hX_nn N) h1'' h1N_nn
    rw [← Real.rpow_natCast (φ (TensorQ.toQ X)) N, ← Real.rpow_mul hX_nn,
      mul_one_div_cancel hNpos.ne', Real.rpow_one] at hr
    rw [Real.mul_rpow (pow_nonneg hbase_nn _) (pow_nonneg hY_nn N),
      ← Real.rpow_natCast (φ (TensorQ.toQ Y)) N, ← Real.rpow_mul hY_nn,
      mul_one_div_cancel hNpos.ne', Real.rpow_one] at hr
    rw [← Real.rpow_natCast (b * (N : ℝ) + d) (d - 1), ← Real.rpow_mul hbase_nn,
      mul_comm ((d - 1 : ℕ) : ℝ) ((1 : ℝ) / N), Real.rpow_mul hbase_nn,
      Real.rpow_natCast] at hr
    exact hr
  have hlim : Tendsto (fun N : ℕ => ((b * (N : ℝ) + d) ^ ((1 : ℝ) / N)) ^ (d - 1) * φ (TensorQ.toQ Y))
      atTop (nhds (1 ^ (d - 1) * φ (TensorQ.toQ Y))) := by
    have hbase : Tendsto (fun N : ℕ => (b * (N : ℝ) + d) ^ ((1 : ℝ) / N)) atTop (nhds 1) := by
      have hle1 : ∀ᶠ N : ℕ in atTop, 1 ≤ (b * (N : ℝ) + d) ^ ((1 : ℝ) / N) := by
        filter_upwards [eventually_ge_atTop 1] with N hN
        have hbd : (1 : ℝ) ≤ b * (N : ℝ) + d := by
          have : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
          have hbn : (0 : ℝ) ≤ b * (N : ℝ) := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
          linarith only [this, hbn]
        exact Real.one_le_rpow hbd (one_div_nonneg.mpr (Nat.cast_nonneg N))
      have hle2 : ∀ᶠ N : ℕ in atTop,
          (b * (N : ℝ) + d) ^ ((1 : ℝ) / N) ≤ ((b + d : ℝ) * (N : ℝ)) ^ ((1 : ℝ) / N) := by
        filter_upwards [eventually_ge_atTop 1] with N hN
        have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
        have hdn : (d : ℝ) ≤ (d : ℝ) * (N : ℝ) := le_mul_of_one_le_right hd_pos.le hN1
        have hbd : b * (N : ℝ) + d ≤ (b + d : ℝ) * (N : ℝ) := by linarith only [hdn]
        exact Real.rpow_le_rpow (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hd_pos.le)
          hbd (one_div_nonneg.mpr (Nat.cast_nonneg N))
      have hlim_top : Tendsto (fun N : ℕ => ((b + d : ℝ) * (N : ℝ)) ^ ((1 : ℝ) / N)) atTop (nhds 1) := by
        have hprod : (fun N : ℕ => ((b + d : ℝ) * (N : ℝ)) ^ ((1 : ℝ) / N)) =ᶠ[atTop]
            fun N => (b + d : ℝ) ^ ((1 : ℝ) / N) * (N : ℝ) ^ ((1 : ℝ) / N) := by
          filter_upwards [eventually_ge_atTop 1] with N hN
          rw [Real.mul_rpow hbd_pos.le (Nat.cast_nonneg N)]
        refine Tendsto.congr' hprod.symm ?_
        have h1' : Tendsto (fun N : ℕ => (b + d : ℝ) ^ ((1 : ℝ) / N)) atTop (nhds ((b + d : ℝ) ^ (0 : ℝ))) :=
          Tendsto.rpow tendsto_const_nhds
            (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop) (Or.inl hbd_pos.ne')
        rw [Real.rpow_zero] at h1'
        have h2' : Tendsto (fun N : ℕ => (N : ℝ) ^ ((1 : ℝ) / N)) atTop (nhds 1) :=
          (tendsto_rpow_div.comp tendsto_natCast_atTop_atTop).congr (fun N => by simp [one_div])
        simpa using h1'.mul h2'
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_top hle1 hle2
    exact ((hbase.pow (d - 1)).mul tendsto_const_nhds)
  rw [one_pow, one_mul] at hlim
  exact ge_of_tendsto hlim (by filter_upwards [eventually_ge_atTop 1] with N hN; exact hpow_rpow N hN)

/-! ### Part 2: `flatteningRank_kron`, `flatteningRank_polyMulTensor`, and `lemma_3_2` -/

noncomputable def interchangeLinearEquiv {K : Type u} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V W : ι → Type u) [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] [∀ i, Module.Finite K (V i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)] [∀ i, Module.Finite K (W i)] :
    (PiTensorProduct K V ⊗[K] PiTensorProduct K W) ≃ₗ[K]
      PiTensorProduct K (fun i => V i ⊗[K] W i) := by
  let bV := fun i => Module.Free.chooseBasis K (V i)
  let bW := fun i => Module.Free.chooseBasis K (W i)
  let bL := (Basis.piTensorProduct bV).tensorProduct (Basis.piTensorProduct bW)
  let bR := Basis.piTensorProduct (fun i => (bV i).tensorProduct (bW i))
  let eIdx : ((i : ι) → Module.Free.ChooseBasisIndex K (V i)) ×
      ((i : ι) → Module.Free.ChooseBasisIndex K (W i)) ≃
      ((i : ι) → Module.Free.ChooseBasisIndex K (V i) × Module.Free.ChooseBasisIndex K (W i)) :=
    { toFun := fun p i => (p.1 i, p.2 i)
      invFun := fun f => (fun i => (f i).1, fun i => (f i).2)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun _ => rfl }
  refine LinearEquiv.ofLinearMap
    (TensorProduct.lift (interchange : PiTensorProduct K V →ₗ[K] PiTensorProduct K W →ₗ[K] _))
    (bR.constr K fun f => bL (eIdx.symm f)) ?_ ?_
  · apply bR.ext
    intro f
    simp only [LinearMap.comp_apply, LinearMap.id_apply, Module.Basis.constr_basis]
    have hbL : bL (eIdx.symm f) =
        (Basis.piTensorProduct bV (fun i => (f i).1)) ⊗ₜ[K]
          (Basis.piTensorProduct bW (fun i => (f i).2)) := by
      dsimp only [bL]; rw [Module.Basis.tensorProduct_apply]; rfl
    rw [hbL, TensorProduct.lift.tmul]
    have h1 : Basis.piTensorProduct bV (fun i => (f i).1) = tprod K fun i => bV i (f i).1 := by
      rw [Basis.piTensorProduct_apply]
    have h2 : Basis.piTensorProduct bW (fun i => (f i).2) = tprod K fun i => bW i (f i).2 := by
      rw [Basis.piTensorProduct_apply]
    rw [h1, h2]
    have hinc : interchange (tprod K fun i => bV i (f i).1) (tprod K fun i => bW i (f i).2) =
        tprod K fun i => bV i (f i).1 ⊗ₜ[K] bW i (f i).2 :=
      _root_.interchange_tprod' _ _
    rw [hinc]
    dsimp only [bR]
    rw [Basis.piTensorProduct_apply]
    congr 1; funext i; exact (Module.Basis.tensorProduct_apply (bV i) (bW i) (f i).1 (f i).2).symm
  · apply bL.ext
    intro ⟨f₁, f₂⟩
    simp only [LinearMap.comp_apply, LinearMap.id_apply]
    have hbL : bL (f₁, f₂) =
        (Basis.piTensorProduct bV f₁) ⊗ₜ[K] (Basis.piTensorProduct bW f₂) := by
      dsimp only [bL]; rw [Module.Basis.tensorProduct_apply]
    have h1 : Basis.piTensorProduct bV f₁ = tprod K fun i => bV i (f₁ i) := by
      rw [Basis.piTensorProduct_apply]
    have h2 : Basis.piTensorProduct bW f₂ = tprod K fun i => bW i (f₂ i) := by
      rw [Basis.piTensorProduct_apply]
    have hinc : interchange (tprod K fun i => bV i (f₁ i)) (tprod K fun i => bW i (f₂ i)) =
        bR (eIdx (f₁, f₂)) := by
      dsimp only [bR]
      rw [Basis.piTensorProduct_apply]
      simp [interchange, interchangeOuter, interchangeInner, eIdx, Module.Basis.tensorProduct_apply]
    conv_lhs =>
      rw [hbL, TensorProduct.lift.tmul, h1, h2, hinc, Module.Basis.constr_basis,
        Equiv.symm_apply_apply]

lemma finrank_range_tensorProduct_map {K : Type u} [Field K]
    {U₁ V₁ U₂ V₂ : Type u}
    [AddCommGroup U₁] [Module K U₁] [AddCommGroup V₁] [Module K V₁]
    [AddCommGroup U₂] [Module K U₂] [AddCommGroup V₂] [Module K V₂]
    [Module.Finite K V₁] [Module.Finite K V₂]
    (T₁ : U₁ →ₗ[K] V₁) (T₂ : U₂ →ₗ[K] V₂) :
    Module.finrank K (LinearMap.range (TensorProduct.map T₁ T₂)) =
      Module.finrank K (LinearMap.range T₁) * Module.finrank K (LinearMap.range T₂) := by
  have hdecomp : TensorProduct.map T₁ T₂ =
      (TensorProduct.map (LinearMap.range T₁).subtype (LinearMap.range T₂).subtype).comp
        (TensorProduct.map T₁.rangeRestrict T₂.rangeRestrict) := by
    rw [← TensorProduct.map_comp]
    congr 1
  rw [hdecomp]
  have hsurj : Function.Surjective (TensorProduct.map T₁.rangeRestrict T₂.rangeRestrict) :=
    TensorProduct.map_surjective T₁.surjective_rangeRestrict T₂.surjective_rangeRestrict
  have hrange : LinearMap.range
      ((TensorProduct.map (LinearMap.range T₁).subtype (LinearMap.range T₂).subtype).comp
        (TensorProduct.map T₁.rangeRestrict T₂.rangeRestrict)) =
      LinearMap.range (TensorProduct.map (LinearMap.range T₁).subtype (LinearMap.range T₂).subtype) :=
    LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hsurj)
  rw [hrange]
  obtain ⟨r₁, hr₁⟩ := LinearMap.exists_leftInverse_of_injective (LinearMap.range T₁).subtype
    (LinearMap.ker_eq_bot.mpr Subtype.coe_injective)
  obtain ⟨r₂, hr₂⟩ := LinearMap.exists_leftInverse_of_injective (LinearMap.range T₂).subtype
    (LinearMap.ker_eq_bot.mpr Subtype.coe_injective)
  have hinj : Function.Injective (TensorProduct.map (LinearMap.range T₁).subtype (LinearMap.range T₂).subtype) := by
    refine Function.HasLeftInverse.injective ⟨TensorProduct.map r₁ r₂, fun x => ?_⟩
    change ((TensorProduct.map r₁ r₂).comp
      (TensorProduct.map (LinearMap.range T₁).subtype (LinearMap.range T₂).subtype)) x = x
    rw [← TensorProduct.map_comp, hr₁, hr₂, TensorProduct.map_id, LinearMap.id_apply]
  have heq_range := LinearEquiv.ofInjective _ hinj
  rw [← heq_range.finrank_eq]
  exact Module.finrank_tensorProduct

private lemma interchangeLinearEquiv_tprod {K : Type u} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V W : ι → Type u) [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] [∀ i, Module.Finite K (V i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)] [∀ i, Module.Finite K (W i)]
    (v : ∀ i, V i) (w : ∀ i, W i) :
    interchangeLinearEquiv V W (tprod K v ⊗ₜ[K] tprod K w) =
      tprod K (fun i => v i ⊗ₜ[K] w i) := by
  change (TensorProduct.lift (interchange : PiTensorProduct K V →ₗ[K] PiTensorProduct K W →ₗ[K] _))
      (tprod K v ⊗ₜ[K] tprod K w) = _
  rw [TensorProduct.lift.tmul, _root_.interchange_tprod']

private lemma finite_piTensorProduct {K : Type u} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : ι → Type u) [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] [∀ i, Module.Finite K (V i)] :
    Module.Finite K (PiTensorProduct K V) :=
  Module.Finite.of_basis (Basis.piTensorProduct fun i => Module.Free.chooseBasis K (V i))

private lemma flatteningRank_hsplit {K : Type u} [Field K] {d : ℕ}
    (σ : Split (Fin d)) (X Y : TensorObj K d)
    (eS : (PiTensorProduct K (fun i : σ.S => X.V i) ⊗[K]
      PiTensorProduct K (fun i : σ.S => Y.V i)) ≃ₗ[K]
      PiTensorProduct K (fun i : σ.S => X.V i ⊗[K] Y.V i))
    (heS_eq : eS = interchangeLinearEquiv (K := K) (fun i : σ.S => X.V i) (fun i : σ.S => Y.V i))
    (eSc : (PiTensorProduct K (fun i : Sc σ => X.V i) ⊗[K]
      PiTensorProduct K (fun i : Sc σ => Y.V i)) ≃ₗ[K]
      PiTensorProduct K (fun i : Sc σ => X.V i ⊗[K] Y.V i))
    (heSc_eq : eSc = interchangeLinearEquiv (K := K) (fun i : Sc σ => X.V i) (fun i : Sc σ => Y.V i))
    (t₁ : PiTensorProduct K X.V) (t₂ : PiTensorProduct K Y.V) :
    splitTensorEquiv σ (interchange t₁ t₂) =
      TensorProduct.map eS.toLinearMap eSc.toLinearMap
        (TensorProduct.tensorTensorTensorComm K
          (PiTensorProduct K (fun i : σ.S => X.V i))
          (PiTensorProduct K (fun i : Sc σ => X.V i))
          (PiTensorProduct K (fun i : σ.S => Y.V i))
          (PiTensorProduct K (fun i : Sc σ => Y.V i))
          ((splitTensorEquiv σ t₁) ⊗ₜ[K] (splitTensorEquiv σ t₂))) := by
  subst heS_eq; subst heSc_eq
  let eS' := interchangeLinearEquiv (K := K) (fun i : σ.S => X.V i) (fun i : σ.S => Y.V i)
  let eSc' := interchangeLinearEquiv (K := K) (fun i : Sc σ => X.V i) (fun i : Sc σ => Y.V i)
  let comm := TensorProduct.tensorTensorTensorComm K
    (PiTensorProduct K (fun i : σ.S => X.V i))
    (PiTensorProduct K (fun i : Sc σ => X.V i))
    (PiTensorProduct K (fun i : σ.S => Y.V i))
    (PiTensorProduct K (fun i : Sc σ => Y.V i))
  let F₁ : PiTensorProduct K X.V →ₗ[K] PiTensorProduct K Y.V →ₗ[K]
      PiTensorProduct K (fun i : σ.S => X.V i ⊗[K] Y.V i) ⊗[K]
      PiTensorProduct K (fun i : Sc σ => X.V i ⊗[K] Y.V i) :=
    { toFun := fun x => (splitTensorEquiv σ).toLinearMap.comp (interchange x)
      map_add' := fun x y => by apply LinearMap.ext; intro z; simp only [LinearMap.comp_apply, map_add, LinearMap.add_apply]
      map_smul' := fun c x => by apply LinearMap.ext; intro z; simp only [LinearMap.comp_apply, map_smul, LinearMap.smul_apply]; rfl }
  let F₂ : PiTensorProduct K X.V →ₗ[K] PiTensorProduct K Y.V →ₗ[K]
      PiTensorProduct K (fun i : σ.S => X.V i ⊗[K] Y.V i) ⊗[K]
      PiTensorProduct K (fun i : Sc σ => X.V i ⊗[K] Y.V i) :=
    { toFun := fun x =>
        ((TensorProduct.map eS'.toLinearMap eSc'.toLinearMap).comp comm.toLinearMap).comp
          ((TensorProduct.mk K _ _ (splitTensorEquiv σ x)).comp (splitTensorEquiv σ).toLinearMap)
      map_add' := fun x y => by
        apply LinearMap.ext; intro z
        simp only [LinearMap.comp_apply, map_add, LinearMap.add_apply]
      map_smul' := fun c x => by
        apply LinearMap.ext; intro z
        simp only [LinearMap.comp_apply, map_smul, LinearMap.smul_apply]; rfl }
  have hF : F₁ = F₂ := by
    apply PiTensorProduct.ext; apply MultilinearMap.ext; intro v₁
    apply PiTensorProduct.ext; apply MultilinearMap.ext; intro v₂
    simp only [F₁, F₂, LinearMap.compMultilinearMap_apply, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.mk_apply]
    rw [_root_.interchange_tprod', splitTensorEquiv_tprod, splitTensorEquiv_tprod, splitTensorEquiv_tprod]
    have hcomm_t := TensorProduct.tensorTensorTensorComm_tmul K
      (tprod K (fun i : σ.S => v₁ i)) (tprod K (fun i : Sc σ => v₁ i))
      (tprod K (fun i : σ.S => v₂ i)) (tprod K (fun i : Sc σ => v₂ i))
    change _ = (TensorProduct.map eS'.toLinearMap eSc'.toLinearMap) (comm _)
    rw [hcomm_t, TensorProduct.map_tmul]
    congr 1
    · exact (interchangeLinearEquiv_tprod _ _ _ _).symm
    · exact (interchangeLinearEquiv_tprod _ _ _ _).symm
  exact LinearMap.congr_fun (LinearMap.congr_fun hF t₁) t₂

private lemma flatteningRank_hcomm {K : Type u} [Field K] {d : ℕ}
    (σ : Split (Fin d)) (X Y : TensorObj K d)
    [Module.Finite K (PiTensorProduct K (fun i : σ.S => X.V i))]
    [Module.Finite K (PiTensorProduct K (fun i : σ.S => Y.V i))]
    (eS : (PiTensorProduct K (fun i : σ.S => X.V i) ⊗[K]
      PiTensorProduct K (fun i : σ.S => Y.V i)) ≃ₗ[K]
      PiTensorProduct K (fun i : σ.S => X.V i ⊗[K] Y.V i))
    (eSc : (PiTensorProduct K (fun i : Sc σ => X.V i) ⊗[K]
      PiTensorProduct K (fun i : Sc σ => Y.V i)) ≃ₗ[K]
      PiTensorProduct K (fun i : Sc σ => X.V i ⊗[K] Y.V i))
    (eDual : (Module.Dual K (PiTensorProduct K (fun i : σ.S => X.V i)) ⊗[K]
      Module.Dual K (PiTensorProduct K (fun i : σ.S => Y.V i))) ≃ₗ[K]
      Module.Dual K (PiTensorProduct K (fun i : σ.S => X.V i ⊗[K] Y.V i)))
    (heDual_eq : eDual = (TensorProduct.dualDistribEquiv K
      (PiTensorProduct K (fun i : σ.S => X.V i))
      (PiTensorProduct K (fun i : σ.S => Y.V i))).trans eS.symm.dualMap)
    (z₁ : PiTensorProduct K (fun i : σ.S => X.V i) ⊗[K] PiTensorProduct K (fun i : Sc σ => X.V i))
    (z₂ : PiTensorProduct K (fun i : σ.S => Y.V i) ⊗[K] PiTensorProduct K (fun i : Sc σ => Y.V i)) :
    (tensorToDualHom K _ _
      (TensorProduct.map eS.toLinearMap eSc.toLinearMap
        (TensorProduct.tensorTensorTensorComm K
          (PiTensorProduct K (fun i : σ.S => X.V i))
          (PiTensorProduct K (fun i : Sc σ => X.V i))
          (PiTensorProduct K (fun i : σ.S => Y.V i))
          (PiTensorProduct K (fun i : Sc σ => Y.V i)) (z₁ ⊗ₜ[K] z₂)))).comp
        eDual.toLinearMap =
    eSc.toLinearMap.comp (TensorProduct.map (tensorToDualHom K _ _ z₁) (tensorToDualHom K _ _ z₂)) := by
  subst heDual_eq
  let eDual' := (TensorProduct.dualDistribEquiv K
    (PiTensorProduct K (fun i : σ.S => X.V i))
    (PiTensorProduct K (fun i : σ.S => Y.V i))).trans eS.symm.dualMap
  change (tensorToDualHom K _ _ _).comp eDual'.toLinearMap = _
  induction z₁ using TensorProduct.induction_on with
  | zero => simp only [TensorProduct.zero_tmul, map_zero, LinearMap.zero_comp, TensorProduct.map_zero_left, LinearMap.comp_zero]
  | add u₁ u₂ ih₁ ih₂ =>
    simp only [TensorProduct.add_tmul, map_add, LinearMap.add_comp, ih₁, ih₂,
      TensorProduct.map_add_left, LinearMap.comp_add]
  | tmul a₁ b₁ =>
    induction z₂ using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.tmul_zero, map_zero, LinearMap.zero_comp, TensorProduct.map_zero_right, LinearMap.comp_zero]
    | add v₁ v₂ ih₁ ih₂ =>
      simp only [TensorProduct.tmul_add, map_add, LinearMap.add_comp, ih₁, ih₂,
        TensorProduct.map_add_right, LinearMap.comp_add]
    | tmul a₂ b₂ =>
      apply TensorProduct.ext'
      intro f₁ f₂
      have hcomm_t := TensorProduct.tensorTensorTensorComm_tmul K a₁ b₁ a₂ b₂
      simp only [hcomm_t, TensorProduct.map_tmul, LinearMap.comp_apply, tensorToDualHom_tmul]
      have heval : eDual' (f₁ ⊗ₜ[K] f₂) (eS (a₁ ⊗ₜ[K] a₂)) = f₁ a₁ * f₂ a₂ := by
        simp only [eDual', LinearEquiv.trans_apply, LinearEquiv.dualMap_apply,
          LinearEquiv.symm_apply_apply, TensorProduct.dualDistribEquiv,
          TensorProduct.dualDistribEquivOfBasis_apply_apply,
          TensorProduct.homTensorHomMap_apply, TensorProduct.map_tmul,
          TensorProduct.lid_tmul, smul_eq_mul]
      change (eDual' (f₁ ⊗ₜ[K] f₂)) (eS (a₁ ⊗ₜ[K] a₂)) • eSc (b₁ ⊗ₜ[K] b₂) =
        eSc ((f₁ a₁ • b₁) ⊗ₜ[K] (f₂ a₂ • b₂))
      rw [heval]
      simp only [TensorProduct.smul_tmul, TensorProduct.tmul_smul, map_smul, smul_smul,
        mul_comm (f₁ a₁) (f₂ a₂)]

lemma flatteningRank_kron {K : Type u} [Field K] {d : ℕ}
    (σ : Split (Fin d)) (X Y : TensorObj K d) :
    flatteningRank σ (TensorObj.kron X Y) = flatteningRank σ X * flatteningRank σ Y := by
  let A₁ := PiTensorProduct K (fun i : σ.S => X.V i)
  let A₂ := PiTensorProduct K (fun i : σ.S => Y.V i)
  let B₁ := PiTensorProduct K (fun i : Sc σ => X.V i)
  let B₂ := PiTensorProduct K (fun i : Sc σ => Y.V i)
  have : Module.Finite K A₁ := finite_piTensorProduct _
  have : Module.Finite K A₂ := finite_piTensorProduct _
  have : Module.Finite K B₁ := finite_piTensorProduct _
  have : Module.Finite K B₂ := finite_piTensorProduct _
  let eS := interchangeLinearEquiv (K := K) (fun i : σ.S => X.V i) (fun i : σ.S => Y.V i)
  let eSc := interchangeLinearEquiv (K := K) (fun i : Sc σ => X.V i) (fun i : Sc σ => Y.V i)
  let eDual : (Module.Dual K A₁ ⊗[K] Module.Dual K A₂) ≃ₗ[K]
      Module.Dual K (PiTensorProduct K (fun i : σ.S => X.V i ⊗[K] Y.V i)) :=
    (TensorProduct.dualDistribEquiv K A₁ A₂).trans eS.symm.dualMap
  have hmap : flatteningMap σ (TensorObj.kron X Y) =
      (eSc.toLinearMap.comp (TensorProduct.map (flatteningMap σ X) (flatteningMap σ Y))).comp
        eDual.symm.toLinearMap := by
    unfold flatteningMap
    have h1 := flatteningRank_hcomm σ X Y eS eSc eDual rfl (splitTensorEquiv σ X.t) (splitTensorEquiv σ Y.t)
    have hsp := flatteningRank_hsplit σ X Y eS rfl eSc rfl X.t Y.t
    change (tensorToDualHom K _ _ (splitTensorEquiv σ (interchange X.t Y.t))) = _
    rw [hsp, ← h1]
    ext g
    simp
  unfold flatteningRank
  change Module.finrank K ↥(LinearMap.range (flatteningMap σ (TensorObj.kron X Y))) = _
  rw [hmap]
  have hrange : LinearMap.range
      ((eSc.toLinearMap.comp (TensorProduct.map (flatteningMap σ X) (flatteningMap σ Y))).comp
        eDual.symm.toLinearMap) =
      Submodule.map eSc.toLinearMap
        (LinearMap.range (TensorProduct.map (flatteningMap σ X) (flatteningMap σ Y))) := by
    rw [LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr eDual.symm.surjective)]
    rw [LinearMap.range_comp]
  change Module.finrank K ↥(LinearMap.range
      ((eSc.toLinearMap.comp (TensorProduct.map (flatteningMap σ X) (flatteningMap σ Y))).comp
        eDual.symm.toLinearMap)) = _
  rw [hrange]
  have hinj_eSc : Function.Injective eSc.toLinearMap := eSc.injective
  rw [← (Submodule.equivMapOfInjective eSc.toLinearMap hinj_eSc
    (LinearMap.range (TensorProduct.map (flatteningMap σ X) (flatteningMap σ Y)))).finrank_eq]
  exact finrank_range_tensorProduct_map (flatteningMap σ X) (flatteningMap σ Y)

/-! ### Part 3: `lemma_3_2` -/

private def tupleOfSum : ∀ (m : ℕ) (a : Fin m → ℕ) (_ha : ∀ j, 0 < a j) (s : ℕ),
    s ≤ ∑ j : Fin m, (a j - 1) → ((j : Fin m) → Fin (a j))
  | 0, _, _, _, _ => fun j => Fin.elim0 j
  | m + 1, a, ha, s, hs =>
    let cap := a 0 - 1
    let first := min s cap
    let rest := s - first
    have hsum : ∑ j : Fin (m + 1), (a j - 1) = cap + ∑ j : Fin m, (a j.succ - 1) :=
      Fin.sum_univ_succ _
    have hrest : rest ≤ ∑ j : Fin m, (a j.succ - 1) := by omega
    Fin.cons ⟨first, by have := ha 0; omega⟩
      (tupleOfSum m (fun j => a j.succ) (fun j => ha j.succ) rest hrest)

private noncomputable def lagrangeBasis {K : Type u} [Field K] {D : ℕ}
    (ξ : Fin D ↪ K) (r : Fin D) : Polynomial K :=
  ∏ s ∈ Finset.univ.erase r, Polynomial.C (ξ r - ξ s)⁻¹ * (Polynomial.X - Polynomial.C (ξ s))

private lemma lagrangeBasis_eval_self {K : Type u} [Field K] {D : ℕ}
    (ξ : Fin D ↪ K) (r : Fin D) :
    (lagrangeBasis ξ r).eval (ξ r) = 1 := by
  dsimp [lagrangeBasis]
  rw [Polynomial.eval_prod]
  refine Finset.prod_eq_one fun s hs => ?_
  have hne : ξ r - ξ s ≠ 0 := sub_ne_zero.mpr (ξ.injective.ne (Finset.ne_of_mem_erase hs).symm)
  simp [hne]

private lemma lagrangeBasis_eval_ne {K : Type u} [Field K] {D : ℕ}
    (ξ : Fin D ↪ K) {r t : Fin D} (hrt : r ≠ t) :
    (lagrangeBasis ξ r).eval (ξ t) = 0 := by
  dsimp [lagrangeBasis]
  rw [Polynomial.eval_prod]
  refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hrt.symm, Finset.mem_univ t⟩) ?_
  simp

private lemma lagrangeBasis_natDegree_lt {K : Type u} [Field K] {D : ℕ} (hD : 0 < D)
    (ξ : Fin D ↪ K) (r : Fin D) :
    (lagrangeBasis ξ r).natDegree < D := by
  dsimp [lagrangeBasis]
  refine (Polynomial.natDegree_prod_le _ _).trans_lt ?_
  have hterm : ∀ s ∈ Finset.univ.erase r,
      (Polynomial.C (ξ r - ξ s)⁻¹ * (Polynomial.X - Polynomial.C (ξ s))).natDegree ≤ 1 := fun s _ =>
    (Polynomial.natDegree_mul_le).trans (by
      rw [Polynomial.natDegree_C, zero_add]
      exact (Polynomial.natDegree_sub_le _ _).trans (by simp))
  refine (Finset.sum_le_sum hterm).trans_lt ?_
  rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem (Finset.mem_univ r),
    Finset.card_univ, Fintype.card_fin]
  omega

private lemma sum_lagrangeBasis_mul_pow {K : Type u} [Field K] {D : ℕ} (hD : 0 < D)
    (ξ : Fin D ↪ K) (k : ℕ) (hk : k < D) :
    ∑ r : Fin D, (ξ r) ^ k • lagrangeBasis ξ r = Polynomial.X ^ k := by
  classical
  let P : Polynomial K := ∑ r : Fin D, Polynomial.C ((ξ r) ^ k) * lagrangeBasis ξ r
  have hP_eq : P = ∑ r : Fin D, (ξ r) ^ k • lagrangeBasis ξ r := by
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Polynomial.smul_eq_C_mul]
  rw [← hP_eq]
  have hdeg : (P - Polynomial.X ^ k).natDegree < D := by
    refine (Polynomial.natDegree_sub_le _ _).trans_lt (max_lt ?_ ?_)
    · have hlt_list : ∀ r ∈ (Finset.univ : Finset (Fin D)),
          (Polynomial.C (ξ r ^ k) * lagrangeBasis ξ r).natDegree ≤ D - 1 := fun r _ =>
        Nat.le_sub_one_of_lt ((Polynomial.natDegree_C_mul_le _ _).trans_lt
          (lagrangeBasis_natDegree_lt hD ξ r))
      exact (Polynomial.natDegree_sum_le_of_forall_le _ _ hlt_list).trans_lt (by omega)
    · simpa using hk
  by_contra hne
  have hsub_ne : P - Polynomial.X ^ k ≠ 0 := sub_ne_zero.mpr hne
  have hroots : ∀ r : Fin D, (P - Polynomial.X ^ k).IsRoot (ξ r) := fun r => by
    rw [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
    dsimp [P]
    rw [Polynomial.eval_finsetSum]
    have hsum : ∑ s : Fin D, (Polynomial.C (ξ s ^ k) * lagrangeBasis ξ s).eval (ξ r) =
        ξ r ^ k := by
      rw [← Finset.sum_subset (s₁ := {r}) (Finset.singleton_subset_iff.mpr (Finset.mem_univ r))]
      · simp [lagrangeBasis_eval_self]
      · intro s _ hs
        rw [Finset.mem_singleton] at hs
        simp [lagrangeBasis_eval_ne ξ hs]
    rw [hsum, sub_self]
  have hcard : D ≤ (P - Polynomial.X ^ k).roots.card := by
    have hsub : (Finset.univ.image ξ).val ≤ (P - Polynomial.X ^ k).roots := by
      rw [Multiset.le_iff_subset (Finset.univ.image ξ).nodup]
      intro x hx
      rw [Finset.mem_val, Finset.mem_image] at hx
      obtain ⟨r, _, rfl⟩ := hx
      exact (Polynomial.mem_roots hsub_ne).mpr (hroots r)
    have h1 := Multiset.card_le_card hsub
    rwa [Finset.card_val, Finset.card_image_of_injective _ ξ.injective, Finset.card_univ,
      Fintype.card_fin] at h1
  have hle := Polynomial.card_roots' (P - Polynomial.X ^ k)
  omega

private lemma basisFun_piTensorProduct_map_tprod_repr {K : Type u} [Field K] {n D : ℕ}
    {dims : Fin n → ℕ} (L : ∀ d : Fin n, (Fin D → K) →ₗ[K] (Fin (dims d) → K))
    (r : Fin D) (j : ∀ d : Fin n, Fin (dims d)) :
    (Basis.piTensorProduct (fun d => Pi.basisFun K (Fin (dims d)))).repr
      (PiTensorProduct.map L (PiTensorProduct.tprod K (fun _ => (Pi.single r (1 : K) : Fin D → K)))) j =
      ∏ d : Fin n, L d (Pi.single r 1) (j d) := by
  rw [PiTensorProduct.map_tprod, Basis.piTensorProduct_repr_tprod_apply]
  refine Finset.prod_congr rfl fun d _ => ?_
  rw [Pi.basisFun_repr]

private lemma polyTensor_basis_coord {K : Type u} [Field K] {n : ℕ} (hn : 1 < n)
    (a : Fin (n - 1) → ℕ) (j : (d : Fin n) → Fin (polyDims a d)) :
    (Basis.piTensorProduct (fun d => Pi.basisFun K (Fin (polyDims a d)))).repr
      (∑ idx : ((j : Fin (n - 1)) → Fin (a j)),
        PiTensorProduct.tprod K (fun d => (Pi.single (polyIdx a idx d) (1 : K) : Fin (polyDims a d) → K))) j =
      if (j ⟨n - 1, by omega⟩).1 = ∑ m : Fin (n - 1), (j ⟨m.1, by omega⟩).1
      then (1 : K) else 0 := by
  let b (d : Fin n) := Pi.basisFun K (Fin (polyDims a d))
  let B := Basis.piTensorProduct b
  change B.repr (∑ idx : ((j : Fin (n - 1)) → Fin (a j)),
    PiTensorProduct.tprod K (fun d => (Pi.single (polyIdx a idx d) (1 : K) : Fin (polyDims a d) → K))) j = _
  have hsingle : ∀ idx : (m : Fin (n - 1)) → Fin (a m),
      PiTensorProduct.tprod K (fun d => (Pi.single (polyIdx a idx d) (1 : K) :
        Fin (polyDims a d) → K)) = B (polyIdx a idx) := fun idx => by
    dsimp only [B]
    rw [Basis.piTensorProduct_apply]
    congr 1; funext d; exact (Pi.basisFun_apply K _ _).symm
  rw [Finset.sum_congr rfl fun idx _ => hsingle idx]
  simp only [map_sum, Module.Basis.repr_self, Finsupp.coe_finsetSum, Finset.sum_apply,
    Finsupp.single_apply]
  by_cases heq : (j ⟨n - 1, by omega⟩).1 = ∑ m : Fin (n - 1), (j ⟨m.1, by omega⟩).1
  · rw [if_pos heq]
    let idx0 : (m : Fin (n - 1)) → Fin (a m) := fun m =>
      Fin.cast (by rw [polyDims, dif_pos m.2]) (j ⟨m.1, by omega⟩)
    have huniq : ∀ idx, polyIdx a idx = j ↔ idx = idx0 := fun idx => by
      constructor
      · intro h; funext m
        have hval := congrArg Fin.val (congrFun h ⟨m.1, by omega⟩)
        change (if h : m.1 < n - 1 then (idx ⟨m.1, h⟩ : ℕ) else _) = _ at hval
        rw [dif_pos m.2] at hval; exact Fin.ext hval
      · rintro rfl; funext d; ext; dsimp [polyIdx, idx0]; split_ifs with hd
        · rfl
        · have hd_val : d.1 = n - 1 := by have := d.2; omega
          have hd_eq : d = ⟨n - 1, by omega⟩ := Fin.ext hd_val
          rw [hd_eq, heq]
    rw [← Finset.sum_subset (s₁ := {idx0}) (Finset.singleton_subset_iff.mpr (Finset.mem_univ idx0))]
    · rw [Finset.sum_singleton, if_pos ((huniq idx0).mpr rfl)]
    · intro idx _ hne
      rw [Finset.mem_singleton] at hne
      exact if_neg (mt (huniq idx).mp hne)
  · rw [if_neg heq]
    refine Finset.sum_eq_zero fun idx _ => if_neg ?_
    intro h
    apply heq
    have hlast : (polyIdx a idx ⟨n - 1, by omega⟩).1 = (j ⟨n - 1, by omega⟩).1 :=
      congrArg Fin.val (congrFun h ⟨n - 1, by omega⟩)
    have hsum : ∑ m : Fin (n - 1), (polyIdx a idx ⟨m.1, by omega⟩).1 =
        ∑ m : Fin (n - 1), (j ⟨m.1, by omega⟩).1 :=
      Finset.sum_congr rfl fun m _ => congrArg Fin.val (congrFun h ⟨m.1, by omega⟩)
    rw [← hlast, ← hsum]
    change (if h : n - 1 < n - 1 then _ else ∑ m : Fin (n - 1), (idx m : ℕ)) = _
    rw [dif_neg (Nat.lt_irrefl _)]
    refine Finset.sum_congr rfl fun m _ => ?_
    change (idx m : ℕ) = if h : m.1 < n - 1 then (idx ⟨m.1, h⟩ : ℕ) else _
    rw [dif_pos m.2]

private lemma polyMulTensor_restrict_of_inj {K : Type u} [Field K] {n : ℕ} (hn : 1 < n)
    (a : Fin (n - 1) → ℕ) (_ha : ∀ j, 0 < a j)
    (ξ : Fin (1 + ∑ j, (a j - 1)) ↪ K) :
    TensorObj.Restrict (polyMulTensor K n a)
      (TensorObj.diagObj K n (1 + ∑ j, (a j - 1))) := by
  set D := 1 + ∑ j, (a j - 1)
  have hD : 0 < D := by dsimp only [D]; omega
  let f : ∀ d : Fin n, (Fin D → K) →ₗ[K] (Fin (polyDims a d) → K) := fun d =>
    if hd : d.1 < n - 1 then
      { toFun := fun v j => ∑ r : Fin D, v r * (ξ r) ^ j.1
        map_add' := fun v₁ v₂ => by
          funext j; change ∑ r : Fin D, (v₁ r + v₂ r) * (ξ r) ^ j.1 =
            (∑ r : Fin D, v₁ r * (ξ r) ^ j.1) + ∑ r : Fin D, v₂ r * (ξ r) ^ j.1
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun r _ => add_mul _ _ _
        map_smul' := fun c v => by
          funext j; change ∑ r : Fin D, (c * v r) * (ξ r) ^ j.1 = c * ∑ r : Fin D, v r * (ξ r) ^ j.1
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => mul_assoc _ _ _ }
    else
      { toFun := fun v s => ∑ r : Fin D, v r * (lagrangeBasis ξ r).coeff s.1
        map_add' := fun v₁ v₂ => by
          funext s; change ∑ r : Fin D, (v₁ r + v₂ r) * (lagrangeBasis ξ r).coeff s.1 =
            (∑ r : Fin D, v₁ r * (lagrangeBasis ξ r).coeff s.1) + ∑ r : Fin D, v₂ r * (lagrangeBasis ξ r).coeff s.1
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun r _ => add_mul _ _ _
        map_smul' := fun c v => by
          funext s; change ∑ r : Fin D, (c * v r) * (lagrangeBasis ξ r).coeff s.1 =
            c * ∑ r : Fin D, v r * (lagrangeBasis ξ r).coeff s.1
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => mul_assoc _ _ _ }
  refine ⟨f, ?_⟩
  have hf_single : ∀ (r : Fin D) (d : Fin n),
      f d (Pi.single r (1 : K)) =
        if hd : d.1 < n - 1 then (fun j : Fin (polyDims a d) => (ξ r) ^ j.1)
        else (fun s : Fin (polyDims a d) => (lagrangeBasis ξ r).coeff s.1) := fun r d => by
    dsimp only [f]
    split_ifs with hd
    · ext j; simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    · ext s; simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  let B := Basis.piTensorProduct (fun d : Fin n => Pi.basisFun K (Fin (polyDims a d)))
  let tDiag : PiTensorProduct K (fun _ : Fin n => Fin D → K) :=
    ∑ r : Fin D, PiTensorProduct.tprod K (fun _ => (Pi.single r (1 : K) : Fin D → K))
  let tPoly : PiTensorProduct K (fun d : Fin n => Fin (polyDims a d) → K) :=
    ∑ idx : ((j : Fin (n - 1)) → Fin (a j)),
      PiTensorProduct.tprod K (fun d => (Pi.single (polyIdx a idx d) (1 : K) : Fin (polyDims a d) → K))
  change PiTensorProduct.map f tDiag = tPoly
  apply B.repr.injective
  ext j
  dsimp only [tDiag]
  rw [lm_sum, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  have hterm : ∀ r : Fin D,
      B.repr (PiTensorProduct.map f (PiTensorProduct.tprod K (fun _ => (Pi.single r (1 : K) : Fin D → K)))) j =
      ∏ d : Fin n, if hd : d.1 < n - 1 then (ξ r) ^ (j d).1
        else (lagrangeBasis ξ r).coeff (j d).1 := fun r => by
    rw [basisFun_piTensorProduct_map_tprod_repr f r j]
    refine Finset.prod_congr rfl fun d _ => ?_
    rw [hf_single r d]
    split_ifs <;> rfl
  rw [Finset.sum_congr rfl fun r _ => hterm r]
  dsimp only [tPoly, B]
  rw [polyTensor_basis_coord hn a j]
  let dLast : Fin n := ⟨n - 1, by omega⟩
  have hdLast_not : ¬ dLast.1 < n - 1 := Nat.lt_irrefl _
  let emb : Fin (n - 1) ↪ Fin n := ⟨fun m => ⟨m.1, by omega⟩,
    fun m₁ m₂ h => Fin.ext (congrArg (Fin.val : Fin n → ℕ) h)⟩
  have huniv : (Finset.univ : Finset (Fin n)) = insert dLast (Finset.univ.map emb) := by
    ext d
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_map, true_and, true_iff]
    by_cases hd : d.1 < n - 1
    · exact .inr ⟨⟨d.1, hd⟩, Fin.ext rfl⟩
    · exact .inl (Fin.ext (by have := d.2; dsimp only [dLast]; omega))
  have hdLast_not_mem : dLast ∉ Finset.univ.map emb := by
    simp only [Finset.mem_map, Finset.mem_univ, true_and]
    rintro ⟨m, hm⟩
    have : m.1 = n - 1 := congrArg (Fin.val : Fin n → ℕ) hm
    omega
  have hprod : ∀ r : Fin D,
      (∏ d : Fin n, if hd : d.1 < n - 1 then (ξ r) ^ (j d).1
        else (lagrangeBasis ξ r).coeff (j d).1) =
      (ξ r) ^ (∑ m : Fin (n - 1), (j ⟨m.1, by omega⟩).1) *
        (lagrangeBasis ξ r).coeff (j dLast).1 := fun r => by
    rw [huniv, Finset.prod_insert hdLast_not_mem, Finset.prod_map, dif_neg hdLast_not]
    have hpow : ∏ m : Fin (n - 1), (if hd : (emb m).1 < n - 1 then (ξ r) ^ (j (emb m)).1
        else (lagrangeBasis ξ r).coeff (j (emb m)).1) =
        (ξ r) ^ (∑ m : Fin (n - 1), (j ⟨m.1, by omega⟩).1) := by
      have h1 : ∀ m : Fin (n - 1), (if hd : (emb m).1 < n - 1 then (ξ r) ^ (j (emb m)).1
          else (lagrangeBasis ξ r).coeff (j (emb m)).1) = (ξ r) ^ (j ⟨m.1, by omega⟩).1 := fun m =>
        dif_pos m.2
      rw [Finset.prod_congr rfl fun m _ => h1 m, Finset.prod_pow_eq_pow_sum]
    rw [hpow, mul_comm]
  rw [Finset.sum_congr rfl fun r _ => hprod r]
  set k := ∑ m : Fin (n - 1), (j ⟨m.1, by omega⟩).1
  have hk_lt : k < D := by
    have hle : ∑ m : Fin (n - 1), (j ⟨m.1, by omega⟩).1 ≤ ∑ m : Fin (n - 1), (a m - 1) := by
      refine Finset.sum_le_sum fun m _ => ?_
      have hm : (j ⟨m.1, by omega⟩).1 < a m := by
        convert (j ⟨m.1, by omega⟩).2
        simp only [polyDims, dif_pos m.2]
      omega
    dsimp only [D] at *; omega
  have hcoeff := congrArg (fun p : Polynomial K => p.coeff (j dLast).1)
    (sum_lagrangeBasis_mul_pow hD ξ k hk_lt)
  rw [Polynomial.finsetSum_coeff] at hcoeff
  simp only [Polynomial.coeff_smul, smul_eq_mul, Polynomial.coeff_X_pow] at hcoeff
  exact hcoeff.trans (by simp only [dLast])

private lemma prod_polynomial_coeff {K : Type u} [Field K] :
    ∀ (m : ℕ) (p : Fin m → Polynomial K) (s : ℕ),
      (∏ d : Fin m, p d).coeff s =
        ∑ u ∈ Finset.Nat.antidiagonalTuple m s, ∏ d : Fin m, (p d).coeff (u d)
  | 0, p, 0 => by simp
  | 0, p, s + 1 => by
    simp only [Finset.univ_eq_empty, Finset.prod_empty, Polynomial.coeff_one]
    rw [if_neg (Nat.succ_ne_zero s)]
    symm
    refine Finset.sum_eq_zero fun u hu => ?_
    have := Finset.Nat.mem_antidiagonalTuple.mp hu
    simp at this
  | m + 1, p, s => by
    rw [Fin.prod_univ_succ, Polynomial.coeff_mul]
    let S₁ := {x : ℕ × ℕ // x ∈ antidiagonal s}
    let S₂ := Σ ni : S₁, {y : Fin m → ℕ // y ∈ Finset.Nat.antidiagonalTuple m ni.1.2}
    let S₃ := {u : Fin (m + 1) → ℕ // u ∈ Finset.Nat.antidiagonalTuple (m + 1) s}
    let e : S₂ ≃ S₃ :=
      { toFun := fun ⟨ni, y⟩ => ⟨Fin.cons ni.1.1 y.1, Finset.Nat.mem_antidiagonalTuple.mpr <| by
          rw [Fin.sum_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ]
          rw [Finset.Nat.mem_antidiagonalTuple.mp y.2]
          exact mem_antidiagonal.mp ni.2⟩
        invFun := fun ⟨u, hu⟩ =>
          ⟨⟨(u 0, ∑ i : Fin m, u i.succ), mem_antidiagonal.mpr <| by
            have := Finset.Nat.mem_antidiagonalTuple.mp hu
            rwa [Fin.sum_univ_succ] at this⟩,
           ⟨fun i => u i.succ, Finset.Nat.mem_antidiagonalTuple.mpr rfl⟩⟩
        left_inv := fun ⟨⟨⟨a, b⟩, hab⟩, ⟨y, hy⟩⟩ => by
          have hy_sum := Finset.Nat.mem_antidiagonalTuple.mp hy
          have hfn : (fun i : Fin m => @Fin.cons m (fun _ => ℕ) a y i.succ) = y :=
            funext (Fin.cons_succ (α := fun _ => ℕ) a y)
          have h1 : (@Fin.cons m (fun _ => ℕ) a y 0,
              ∑ i : Fin m, @Fin.cons m (fun _ => ℕ) a y i.succ) = (a, b) := by
            simp [hy_sum]
          refine Sigma.ext (Subtype.ext h1) ?_
          refine (Subtype.heq_iff_coe_eq (fun _ => by dsimp; simp [hy_sum])).mpr hfn
        right_inv := fun ⟨u, _⟩ => by ext i; refine Fin.cases rfl (fun _ => rfl) i }
    rw [← Finset.sum_attach (antidiagonal s), ← Finset.univ_eq_attach]
    have hrhs : ∑ ni : S₁, (p 0).coeff ni.1.1 * (∏ i : Fin m, p i.succ).coeff ni.1.2 =
        ∑ x : S₂, (p 0).coeff x.1.1.1 * ∏ i : Fin m, (p i.succ).coeff (x.2.1 i) := by
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun ni _ => ?_
      rw [prod_polynomial_coeff m (fun i => p i.succ) ni.1.2, Finset.mul_sum]
      exact (Finset.sum_attach (Finset.Nat.antidiagonalTuple m ni.1.2)
        (fun y => (p 0).coeff ni.1.1 * ∏ i : Fin m, (p i.succ).coeff (y i))).symm
    change (∑ ni : S₁, (p 0).coeff ni.1.1 * (∏ i : Fin m, p i.succ).coeff ni.1.2) = _
    rw [hrhs, Fintype.sum_equiv e _ (fun u => ∏ d : Fin (m + 1), (p d).coeff (u.1 d))
      (fun ⟨ni, y⟩ => by rw [Fin.prod_univ_succ]; rfl)]
    exact (Finset.sum_attach (Finset.Nat.antidiagonalTuple (m + 1) s)
      (fun u => ∏ d : Fin (m + 1), (p d).coeff (u d)))

private lemma degenerates_of_polyMatrix {K : Type u} [Field K] {n : ℕ} (hn : 1 < n)
    (a : Fin (n - 1) → ℕ) (D : ℕ)
    (B : ∀ d : Fin n, Matrix (Fin (polyDims a d)) (Fin D) (Polynomial K))
    (f : Polynomial K) (hf_ne : f ≠ 0)
    (hpoly_id : ∀ j : (d : Fin n) → Fin (polyDims a d),
      (∑ r : Fin D, ∏ d : Fin n, B d (j d) r) =
        f * Polynomial.C (if (j ⟨n - 1, by omega⟩).1 = ∑ m : Fin (n - 1), (j ⟨m.1, by omega⟩).1
          then (1 : K) else 0)) :
    Degenerates (polyMulTensor K n a) (TensorObj.diagObj K n D) := by
  let deg0 : ℕ := f.natTrailingDegree
  let c0 : K := f.coeff deg0
  have hc0_ne : c0 ≠ 0 := Polynomial.coeff_natTrailingDegree_ne_zero.mpr hf_ne
  let d0 : Fin n := ⟨0, by omega⟩
  let B' : ∀ d : Fin n, Matrix (Fin (polyDims a d)) (Fin D) (Polynomial K) := fun d =>
    Matrix.of fun j r => (if d = d0 then Polynomial.C c0⁻¹ else 1) * B d j r
  obtain ⟨degBound, hdegBound'⟩ :=
    (Set.toFinite (Set.range fun x : (Σ d : Fin n, Fin (polyDims a d) × Fin D) =>
      (B' x.1 x.2.1 x.2.2).natDegree)).bddAbove
  have hdegBound : ∀ d j r, (B' d j r).natDegree ≤ degBound := fun d j r =>
    hdegBound' ⟨⟨d, j, r⟩, rfl⟩
  let BK := Basis.piTensorProduct (fun d : Fin n => Pi.basisFun K (Fin (polyDims a d)))
  let mapAt (d : Fin n) (k : ℕ) : (Fin D → K) →ₗ[K] (Fin (polyDims a d) → K) :=
    { toFun := fun v j => ∑ r : Fin D, v r * (B' d j r).coeff k
      map_add' := fun v₁ v₂ => by
        funext j; change ∑ r : Fin D, (v₁ r + v₂ r) * (B' d j r).coeff k =
          (∑ r : Fin D, v₁ r * (B' d j r).coeff k) + ∑ r : Fin D, v₂ r * (B' d j r).coeff k
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun r _ => add_mul _ _ _
      map_smul' := fun c v => by
        funext j; change ∑ r : Fin D, (c * v r) * (B' d j r).coeff k = c * ∑ r : Fin D, v r * (B' d j r).coeff k
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => mul_assoc _ _ _ }
  let tDiagK : PiTensorProduct K (fun _ : Fin n => Fin D → K) :=
    ∑ r : Fin D, PiTensorProduct.tprod K (fun _ => (Pi.single r (1 : K) : Fin D → K))
  let Φ : PolyFamily (polyMulTensor K n a) (TensorObj.diagObj K n D) :=
    { A := fun d => ∑ k ∈ Finset.range (degBound + 1), Finsupp.single k (mapAt d k) }
  have hΦ_eq : ∀ (d : Fin n) (k : ℕ),
      (Φ.A d k : (Fin D → K) →ₗ[K] (Fin (polyDims a d) → K)) =
        if k ≤ degBound then mapAt d k else 0 := fun d k => by
    have hsum : Φ.A d k = ∑ i ∈ Finset.range (degBound + 1),
        (Finsupp.single i (mapAt d i : (TensorObj.diagObj K n D).V d →ₗ[K] (polyMulTensor K n a).V d)) k := by
      dsimp only [Φ]; exact Finsupp.finsetSum_apply _ _ k
    change (Φ.A d k : (TensorObj.diagObj K n D).V d →ₗ[K] (polyMulTensor K n a).V d) = _
    rw [hsum]
    by_cases hk : k ∈ Finset.range (degBound + 1)
    · have hk_le : k ≤ degBound := by rw [Finset.mem_range] at hk; omega
      rw [if_pos hk_le, ← Finset.sum_subset (s₁ := {k}) (Finset.singleton_subset_iff.mpr hk)]
      · rw [Finset.sum_singleton, Finsupp.single_eq_same]
      · intro k' _ hk'; rw [Finset.mem_singleton] at hk'
        exact Finsupp.single_eq_of_ne (Ne.symm hk')
    · have hk_gt : ¬ k ≤ degBound := by rw [Finset.mem_range] at hk; omega
      rw [if_neg hk_gt]
      refine Finset.sum_eq_zero fun k' hk' => ?_
      have hne : k' ≠ k := fun h => hk (h ▸ hk')
      exact Finsupp.single_eq_of_ne (Ne.symm hne)
  have hΦ_apply : ∀ (d : Fin n) (k : ℕ) (v : Fin D → K) (j : Fin (polyDims a d)),
      (if k ≤ degBound then mapAt d k else 0) v j = ∑ r : Fin D, v r * (B' d j r).coeff k := fun d k v j => by
    split_ifs with hk
    · rfl
    · have hk_gt : degBound < k := by omega
      have h0 : ∀ r : Fin D, (B' d j r).coeff k = 0 := fun r =>
        Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hdegBound d j r) hk_gt)
      simp only [h0, mul_zero, Finset.sum_const_zero]; rfl
  have hcoeff_repr : ∀ (k : ℕ) (j : (d : Fin n) → Fin (polyDims a d)),
      BK.repr (Φ.coeff k) j = (∑ r : Fin D, ∏ d : Fin n, B' d (j d) r).coeff k := by
    intro k j
    let g_u : (Fin n → ℕ) → ∀ d : Fin n, (Fin D → K) →ₗ[K] (Fin (polyDims a d) → K) := fun u d =>
      if u d ≤ degBound then mapAt d (u d) else 0
    have hcoeff_g : Φ.coeff k =
        (Finset.Nat.antidiagonalTuple n k).sum (fun u => PiTensorProduct.map (g_u u) tDiagK) := by
      dsimp only [PolyFamily.coeff]
      refine Finset.sum_congr rfl fun u _ => ?_
      have hfun_eq : (fun d => Φ.A d (u d)) = g_u u := funext fun d => hΦ_eq d (u d)
      change PiTensorProduct.map (fun d => Φ.A d (u d)) tDiagK = PiTensorProduct.map (g_u u) tDiagK
      rw [hfun_eq]; rfl
    rw [hcoeff_g, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
    dsimp only [tDiagK]
    rw [Finset.sum_congr rfl fun u _ => by rw [lm_sum, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]]
    rw [Finset.sum_comm]
    have hterm : ∀ r : Fin D,
        (∑ u ∈ Finset.Nat.antidiagonalTuple n k,
          BK.repr (PiTensorProduct.map (g_u u) (PiTensorProduct.tprod K (fun _ => Pi.single r 1))) j) =
        (∏ d : Fin n, B' d (j d) r).coeff k := fun r => by
      have h1 : ∀ u ∈ Finset.Nat.antidiagonalTuple n k,
          BK.repr (PiTensorProduct.map (g_u u) (PiTensorProduct.tprod K (fun _ => Pi.single r 1))) j =
          ∏ d : Fin n, (B' d (j d) r).coeff (u d) := fun u _ => by
        dsimp only [BK]
        rw [basisFun_piTensorProduct_map_tprod_repr (g_u u) r j]
        refine Finset.prod_congr rfl fun d _ => ?_
        dsimp only [g_u]
        rw [hΦ_apply]
        simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [Finset.sum_congr rfl h1]
      exact (prod_polynomial_coeff n (fun d => B' d (j d) r) k).symm
    rw [Finset.sum_congr rfl fun r _ => hterm r, Polynomial.finsetSum_coeff]
  have hP_eq : ∀ j : (d : Fin n) → Fin (polyDims a d),
      (∑ r : Fin D, ∏ d : Fin n, B' d (j d) r) =
      Polynomial.C (c0⁻¹ * (if (j ⟨n - 1, by omega⟩).1 = ∑ m : Fin (n - 1), (j ⟨m.1, by omega⟩).1
        then (1 : K) else 0)) * f := fun j => by
    have hprod : ∀ r : Fin D, ∏ d : Fin n, B' d (j d) r =
        Polynomial.C c0⁻¹ * ∏ d : Fin n, B d (j d) r := fun r => by
      rw [← Finset.mul_prod_erase Finset.univ (fun d => B' d (j d) r) (Finset.mem_univ d0),
        ← Finset.mul_prod_erase Finset.univ (fun d => B d (j d) r) (Finset.mem_univ d0)]
      have h0 : B' d0 (j d0) r = Polynomial.C c0⁻¹ * B d0 (j d0) r := by simp only [B', Matrix.of_apply, ↓reduceIte]
      have hrest : ∏ d ∈ Finset.univ.erase d0, B' d (j d) r =
          ∏ d ∈ Finset.univ.erase d0, B d (j d) r :=
        Finset.prod_congr rfl fun d hd => by simp only [B', Matrix.of_apply, if_neg (Finset.ne_of_mem_erase hd), one_mul]
      rw [h0, hrest]; ring
    rw [Finset.sum_congr rfl fun r _ => hprod r, ← Finset.mul_sum, hpoly_id j, Polynomial.C_mul]
    ring
  refine ⟨deg0, Φ, fun k hk => ?_, ?_⟩
  · apply BK.repr.injective
    change BK.repr (Φ.coeff k) = 0
    ext j
    rw [Finsupp.zero_apply, hcoeff_repr k j, hP_eq j, Polynomial.coeff_C_mul]
    have hft0 : f.coeff k = 0 := by
      apply Polynomial.coeff_eq_zero_of_lt_trailingDegree
      rw [Polynomial.trailingDegree_eq_natTrailingDegree hf_ne]
      exact_mod_cast hk
    rw [hft0, mul_zero]
  · apply BK.repr.injective
    ext j
    rw [hcoeff_repr deg0 j, hP_eq j, Polynomial.coeff_C_mul]
    have h1 : c0⁻¹ * (if (j ⟨n - 1, by omega⟩).1 = ∑ m : Fin (n - 1), (j ⟨m.1, by omega⟩).1
        then (1 : K) else 0) * f.coeff deg0 =
        if (j ⟨n - 1, by omega⟩).1 = ∑ m : Fin (n - 1), (j ⟨m.1, by omega⟩).1
        then (1 : K) else 0 := by
      change c0⁻¹ * _ * c0 = _
      split_ifs <;> simp only [mul_zero, zero_mul, mul_one, inv_mul_cancel₀ hc0_ne]
    rw [h1]
    dsimp only [BK]
    exact (polyTensor_basis_coord hn a j).symm

private lemma polyMulTensor_ratFunc_coord {K : Type u} [Field K] {n : ℕ} (hn : 1 < n)
    (a : Fin (n - 1) → ℕ)
    (L : ∀ d : Fin n, (TensorObj.diagObj (RatFunc K) n (1 + ∑ j, (a j - 1))).V d →ₗ[RatFunc K]
      (polyMulTensor (RatFunc K) n a).V d)
    (hL : PiTensorProduct.map L (TensorObj.diagObj (RatFunc K) n (1 + ∑ j, (a j - 1))).t =
      (polyMulTensor (RatFunc K) n a).t)
    (j : (d : Fin n) → Fin (polyDims a d)) :
    ∑ r : Fin (1 + ∑ j, (a j - 1)), (∏ d : Fin n, L d (Pi.single r 1) (j d)) =
      if (j ⟨n - 1, by omega⟩).1 = ∑ m : Fin (n - 1), (j ⟨m.1, by omega⟩).1
      then (1 : RatFunc K) else 0 := by
  let D : ℕ := 1 + ∑ j, (a j - 1)
  let BRF := Basis.piTensorProduct (fun d : Fin n => Pi.basisFun (RatFunc K) (Fin (polyDims a d)))
  let tDiagRF : PiTensorProduct (RatFunc K) (fun _ : Fin n => Fin D → RatFunc K) :=
    ∑ r : Fin D, PiTensorProduct.tprod (RatFunc K) (fun _ => (Pi.single r (1 : RatFunc K) : Fin D → RatFunc K))
  let tPolyRF : PiTensorProduct (RatFunc K) (fun d : Fin n => Fin (polyDims a d) → RatFunc K) :=
    ∑ idx : ((j : Fin (n - 1)) → Fin (a j)),
      PiTensorProduct.tprod (RatFunc K)
        (fun d => (Pi.single (polyIdx a idx d) (1 : RatFunc K) : Fin (polyDims a d) → RatFunc K))
  let L' : ∀ d : Fin n, (Fin D → RatFunc K) →ₗ[RatFunc K] (Fin (polyDims a d) → RatFunc K) := L
  have hL' : PiTensorProduct.map L' tDiagRF = tPolyRF := hL
  have hLHS_j := congrArg (fun x => BRF.repr x j) hL'
  have hR : BRF.repr tPolyRF j =
      if (j ⟨n - 1, by omega⟩).1 = ∑ m : Fin (n - 1), (j ⟨m.1, by omega⟩).1
      then (1 : RatFunc K) else 0 := by
    dsimp only [tPolyRF, BRF]
    exact polyTensor_basis_coord hn a j
  have hL_eval : BRF.repr (PiTensorProduct.map L' tDiagRF) j = ∑ r : Fin D, ∏ d : Fin n, L d (Pi.single r 1) (j d) := by
    dsimp only [tDiagRF]
    rw [lm_sum, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun r _ => ?_
    dsimp only [BRF]
    exact basisFun_piTensorProduct_map_tprod_repr L' r j
  rw [← hL_eval, hLHS_j, hR]

lemma degenerates_polyMulTensor {K : Type u} [Field K] {n : ℕ} (hn : 1 < n)
    (a : Fin (n - 1) → ℕ) (ha : ∀ j, 0 < a j) :
    Degenerates (polyMulTensor K n a) (TensorObj.diagObj K n (1 + ∑ j, (a j - 1))) := by
  set D := 1 + ∑ j, (a j - 1)
  have hD : 0 < D := by dsimp [D]; omega
  let ξ_RF : Fin D ↪ RatFunc K :=
    ⟨fun r => algebraMap (Polynomial K) (RatFunc K) (Polynomial.X ^ r.1), fun r₁ r₂ h => by
      have hp := RatFunc.algebraMap_injective K h
      have hd := congrArg Polynomial.natDegree hp
      simp only [Polynomial.natDegree_X_pow] at hd
      exact Fin.ext hd⟩
  obtain ⟨L, hL⟩ := polyMulTensor_restrict_of_inj (K := RatFunc K) hn a ha ξ_RF
  let M : ∀ d : Fin n, Matrix (Fin (polyDims a d)) (Fin D) (RatFunc K) := fun d =>
    Matrix.of fun j r => L d (Pi.single r 1) j
  let f_leg : Fin n → Polynomial K := fun d =>
    ∏ p : Fin (polyDims a d) × Fin D, (M d p.1 p.2).denom
  have hf_leg_ne : ∀ d, f_leg d ≠ 0 := fun d =>
    Finset.prod_ne_zero_iff.mpr fun p _ => RatFunc.denom_ne_zero _
  let B : ∀ d : Fin n, Matrix (Fin (polyDims a d)) (Fin D) (Polynomial K) := fun d =>
    Matrix.of fun j r => (M d j r).num * ∏ p ∈ Finset.univ.erase (j, r), (M d p.1 p.2).denom
  have hB_eq : ∀ (d : Fin n) (j : Fin (polyDims a d)) (r : Fin D),
      algebraMap (Polynomial K) (RatFunc K) (B d j r) =
        algebraMap (Polynomial K) (RatFunc K) (f_leg d) * M d j r := fun d j r => by
    have hf_split : f_leg d =
        (M d j r).denom * ∏ p ∈ Finset.univ.erase (j, r), (M d p.1 p.2).denom :=
      (Finset.mul_prod_erase Finset.univ
        (fun p : Fin (polyDims a d) × Fin D => (M d p.1 p.2).denom) (Finset.mem_univ (j, r))).symm
    have hden_ne : algebraMap (Polynomial K) (RatFunc K) (M d j r).denom ≠ 0 :=
      (map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).mpr (RatFunc.denom_ne_zero _)
    have hnum : algebraMap (Polynomial K) (RatFunc K) (M d j r).num =
        algebraMap (Polynomial K) (RatFunc K) (M d j r).denom * M d j r := by
      have := RatFunc.num_div_denom (M d j r)
      rwa [div_eq_iff hden_ne, mul_comm] at this
    dsimp [B]
    rw [hf_split, map_mul, map_mul, hnum]
    ring
  set f : Polynomial K := ∏ d : Fin n, f_leg d
  have hf_ne : f ≠ 0 := Finset.prod_ne_zero_iff.mpr fun d _ => hf_leg_ne d
  have hL_coord : ∀ j : (d : Fin n) → Fin (polyDims a d),
      ∑ r : Fin D, (∏ d : Fin n, M d (j d) r) =
        if (j ⟨n - 1, by omega⟩).1 = ∑ m : Fin (n - 1), (j ⟨m.1, by omega⟩).1
        then (1 : RatFunc K) else 0 := fun j =>
    polyMulTensor_ratFunc_coord hn a L hL j
  have hpoly_id : ∀ j : (d : Fin n) → Fin (polyDims a d),
      (∑ r : Fin D, ∏ d : Fin n, B d (j d) r) =
        f * Polynomial.C (if (j ⟨n - 1, by omega⟩).1 = ∑ m : Fin (n - 1), (j ⟨m.1, by omega⟩).1
          then (1 : K) else 0) := by
    intro j
    apply RatFunc.algebraMap_injective K
    have halg_C : ∀ x : K,
        algebraMap (Polynomial K) (RatFunc K) (Polynomial.C x) = algebraMap K (RatFunc K) x :=
      fun x => (IsScalarTower.algebraMap_apply K (Polynomial K) (RatFunc K) x).symm
    rw [map_sum, map_mul, halg_C]
    have hite : algebraMap K (RatFunc K) (if (j ⟨n - 1, by omega⟩).1 =
        ∑ m : Fin (n - 1), (j ⟨m.1, by omega⟩).1 then (1 : K) else 0) =
        if (j ⟨n - 1, by omega⟩).1 = ∑ m : Fin (n - 1), (j ⟨m.1, by omega⟩).1
        then (1 : RatFunc K) else 0 := by
      split_ifs <;> simp only [map_one, map_zero]
    rw [hite, ← hL_coord j]
    have hf_map : algebraMap (Polynomial K) (RatFunc K) f =
        ∏ d : Fin n, algebraMap (Polynomial K) (RatFunc K) (f_leg d) := map_prod _ _ _
    rw [hf_map, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_prod]
    rw [Finset.prod_congr rfl fun d _ => hB_eq d (j d) r, Finset.prod_mul_distrib]
  exact degenerates_of_polyMatrix hn a D B f hf_ne hpoly_id

lemma tensorRankObj_ge_flatteningRank {K : Type u} [Field K] {d : ℕ}
    (σ : Split (Fin d)) (X : TensorObj K d) :
    flatteningRank σ X ≤ tensorRankObj X := by
  have hne : {r : ℕ | TensorObj.Restrict X (TensorObj.diagObj K d r)}.Nonempty := by
    have hd1 : 1 < d := by
      have hs1 := σ.hS.choose_spec
      have hs2 := σ.hSc.choose_spec
      have hne_pt : σ.hS.choose ≠ σ.hSc.choose := fun h => by
        rw [← h] at hs2
        simp only [Finset.mem_compl] at hs2
        exact hs2 hs1
      have h1 : σ.hS.choose.1 < d := σ.hS.choose.2
      have h2 : σ.hSc.choose.1 < d := σ.hSc.choose.2
      omega
    obtain ⟨r, hr⟩ := MME.StrassenPreorder.rank_set_nonempty (TensorQ.tensorStrassen K d hd1) (TensorQ.toQ X)
    refine ⟨r, ?_⟩
    show TensorObj.Restrict X (TensorObj.diagObj K d r)
    rw [← TensorQ.le_toQ, ← TensorQ.natCast_eq]
    exact hr
  refine le_csInf hne fun r hr => ?_
  calc flatteningRank σ X ≤ flatteningRank σ (TensorObj.diagObj K d r) := flatteningRank_mono σ hr
    _ = r := flatteningRank_diag σ r


/-! ### 1. `bigAdd` inclusions, projections, and tensor decomposition -/

noncomputable def bigAddIncl {K : Type u} [Field K] {d : ℕ} :
    ∀ {m : ℕ} (F : Fin m → TensorObj K d) (r : Fin m) (i : Fin d),
      (F r).V i →ₗ[K] (TensorObj.bigAdd F).V i
  | 0, _, r, _ => Fin.elim0 r
  | 1, F, r, i =>
    { toFun := fun v => cast (congrArg (fun j => (F j).V i) (Fin.eq_zero r)) v
      map_add' := fun x y => by obtain rfl := Fin.eq_zero r; rfl
      map_smul' := fun c x => by obtain rfl := Fin.eq_zero r; rfl }
  | m + 2, F, r, i =>
    Fin.cases (LinearMap.inl K ((F 0).V i) ((TensorObj.bigAdd fun j : Fin (m + 1) => F j.succ).V i))
      (fun r' => (LinearMap.inr K ((F 0).V i)
        ((TensorObj.bigAdd fun j : Fin (m + 1) => F j.succ).V i)).comp
        (bigAddIncl (fun j : Fin (m + 1) => F j.succ) r' i)) r

noncomputable def bigAddProj {K : Type u} [Field K] {d : ℕ} :
    ∀ {m : ℕ} (F : Fin m → TensorObj K d) (r : Fin m) (i : Fin d),
      (TensorObj.bigAdd F).V i →ₗ[K] (F r).V i
  | 0, _, r, _ => Fin.elim0 r
  | 1, F, r, i =>
    { toFun := fun v => cast (congrArg (fun j => (F j).V i) (Fin.eq_zero r).symm) v
      map_add' := fun x y => by obtain rfl := Fin.eq_zero r; rfl
      map_smul' := fun c x => by obtain rfl := Fin.eq_zero r; rfl }
  | m + 2, F, r, i =>
    Fin.cases (LinearMap.fst K ((F 0).V i) ((TensorObj.bigAdd fun j : Fin (m + 1) => F j.succ).V i))
      (fun r' => (bigAddProj (fun j : Fin (m + 1) => F j.succ) r' i).comp
        (LinearMap.snd K ((F 0).V i) ((TensorObj.bigAdd fun j : Fin (m + 1) => F j.succ).V i))) r

lemma bigAddProj_incl {K : Type u} [Field K] {d : ℕ} :
    ∀ {m : ℕ} (F : Fin m → TensorObj K d) (r₁ r₂ : Fin m) (i : Fin d) (v : (F r₁).V i),
      bigAddProj F r₂ i (bigAddIncl F r₁ i v) = if h : r₁ = r₂ then h ▸ v else 0
  | 0, _, r₁, _, _, _ => Fin.elim0 r₁
  | 1, F, r₁, r₂, i, v => by
    obtain rfl := Fin.eq_zero r₁
    obtain rfl := Fin.eq_zero r₂
    rfl
  | m + 2, F, r₁, r₂, i, v => by
    induction r₁ using Fin.cases with
    | zero =>
      induction r₂ using Fin.cases with
      | zero =>
        change (LinearMap.fst K ((F 0).V i) _) ((LinearMap.inl K ((F 0).V i) _) v) = v
        rfl
      | succ r₂' =>
        have hne : (0 : Fin (m + 2)) ≠ r₂'.succ := (Fin.succ_ne_zero r₂').symm
        rw [dif_neg hne]
        change (bigAddProj (fun j => F j.succ) r₂' i)
          ((LinearMap.snd K ((F 0).V i) _) ((LinearMap.inl K ((F 0).V i) _) v)) = 0
        simp
    | succ r₁' =>
      induction r₂ using Fin.cases with
      | zero =>
        have hne : r₁'.succ ≠ 0 := Fin.succ_ne_zero r₁'
        rw [dif_neg hne]
        change (LinearMap.fst K ((F 0).V i) _)
          ((LinearMap.inr K ((F 0).V i) _) (bigAddIncl (fun j => F j.succ) r₁' i v)) = 0
        rfl
      | succ r₂' =>
        have hrec := bigAddProj_incl (fun j : Fin (m + 1) => F j.succ) r₁' r₂' i v
        change (bigAddProj (fun j => F j.succ) r₂' i)
          ((LinearMap.snd K ((F 0).V i) _)
            ((LinearMap.inr K ((F 0).V i) _) (bigAddIncl (fun j => F j.succ) r₁' i v))) = _
        have hsnd : (LinearMap.snd K ((F 0).V i)
            ((TensorObj.bigAdd fun j : Fin (m + 1) => F j.succ).V i))
            ((LinearMap.inr K ((F 0).V i)
              ((TensorObj.bigAdd fun j : Fin (m + 1) => F j.succ).V i))
              (bigAddIncl (fun j => F j.succ) r₁' i v)) =
            bigAddIncl (fun j => F j.succ) r₁' i v := rfl
        rw [hsnd, hrec]
        by_cases h : r₁' = r₂'
        · subst h; simp
        · have hne : r₁'.succ ≠ r₂'.succ := fun h' => h (Fin.succ_injective _ h')
          simp [h, hne]

lemma bigAdd_t_eq {K : Type u} [Field K] {d : ℕ} :
    ∀ {m : ℕ} (F : Fin m → TensorObj K d),
      (TensorObj.bigAdd F).t = ∑ r : Fin m, PiTensorProduct.map (bigAddIncl F r) (F r).t
  | 0, F => by simp; rfl
  | 1, F => by
    rw [Fin.sum_univ_one]
    let idMap : ∀ i, (F 0).V i →ₗ[K] (F 0).V i := fun _ => LinearMap.id
    have hfn : bigAddIncl F 0 = idMap := by
      funext i; ext v; rfl
    change (F 0).t = PiTensorProduct.map (bigAddIncl F 0) (F 0).t
    have hid : PiTensorProduct.map (bigAddIncl F 0) (F 0).t = PiTensorProduct.map idMap (F 0).t := by
      congr 1
    rw [hid, PiTensorProduct.map_id, LinearMap.id_apply]
  | m + 2, F => by
    rw [Fin.sum_univ_succ]
    let t0 : PiTensorProduct K (fun i => (F 0).V i × (TensorObj.bigAdd fun j : Fin (m + 1) => F j.succ).V i) :=
      PiTensorProduct.map (fun i => LinearMap.inl K ((F 0).V i)
        ((TensorObj.bigAdd fun j : Fin (m + 1) => F j.succ).V i)) (F 0).t +
      PiTensorProduct.map (fun i => LinearMap.inr K ((F 0).V i)
        ((TensorObj.bigAdd fun j : Fin (m + 1) => F j.succ).V i))
        (TensorObj.bigAdd fun j : Fin (m + 1) => F j.succ).t
    change t0 = _
    dsimp only [t0]
    congr 1
    rw [bigAdd_t_eq (fun j : Fin (m + 1) => F j.succ), lm_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    change (PiTensorProduct.map (fun i => LinearMap.inr K ((F 0).V i)
        ((TensorObj.bigAdd fun j : Fin (m + 1) => F j.succ).V i))).comp
        (PiTensorProduct.map (bigAddIncl (fun j : Fin (m + 1) => F j.succ) r)) (F r.succ).t = _
    rw [← PiTensorProduct.map_comp]
    rfl

/-! ### 2. `kron A (diagObj K k D) ≤ bigAdd (fun _ : Fin D => A)` -/

lemma restrict_kron_diagObj_bigAdd {K : Type u} [Field K] {k : ℕ} (D : ℕ)
    (A : TensorObj K k) :
    TensorObj.Restrict (TensorObj.kron A (TensorObj.diagObj K k D))
      (TensorObj.bigAdd fun _ : Fin D => A) := by
  let F : Fin D → TensorObj K k := fun _ => A
  let L : ∀ i : Fin k, (TensorObj.bigAdd F).V i →ₗ[K] (A.V i ⊗[K] (Fin D → K)) :=
    fun i =>
      { toFun := fun x => ∑ r : Fin D, ((bigAddProj F r i x : A.V i)) ⊗ₜ[K] (Pi.single r (1 : K) : Fin D → K)
        map_add' := fun x y => by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [LinearMap.map_add, TensorProduct.add_tmul]
        map_smul' := fun c x => by
          change (∑ r : Fin D, ((bigAddProj (fun _ : Fin D => A) r i (c • x))) ⊗ₜ[K] (Pi.single r (1 : K) : Fin D → K)) =
            c • ∑ r : Fin D, ((bigAddProj (fun _ : Fin D => A) r i x)) ⊗ₜ[K] (Pi.single r (1 : K) : Fin D → K)
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [LinearMap.map_smul, TensorProduct.smul_tmul'] }
  refine ⟨L, ?_⟩
  let tDiag : PiTensorProduct K (fun _ : Fin k => Fin D → K) :=
    ∑ r : Fin D, tprod K (fun _ : Fin k => (Pi.single r (1 : K) : Fin D → K))
  change PiTensorProduct.map L (TensorObj.bigAdd F).t = interchange A.t tDiag
  rw [bigAdd_t_eq F, lm_sum]
  dsimp only [tDiag]
  rw [lm_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hcomp : ∀ i : Fin k,
      (L i).comp (bigAddIncl F r i) =
        { toFun := fun v => v ⊗ₜ[K] (Pi.single r (1 : K) : Fin D → K)
          map_add' := fun _ _ => TensorProduct.add_tmul _ _ _
          map_smul' := fun _ _ => (TensorProduct.smul_tmul' _ _ _).symm } := fun i => by
    ext v
    simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, L]
    rw [Finset.sum_eq_single r]
    · rw [bigAddProj_incl F r r i v, dif_pos rfl]
    · intro r' _ hr'
      rw [bigAddProj_incl F r r' i v, dif_neg (Ne.symm hr'), TensorProduct.zero_tmul]
    · intro hr; exact absurd (Finset.mem_univ r) hr
  have hinter : ∀ t : PiTensorProduct K A.V,
      PiTensorProduct.map L (PiTensorProduct.map (bigAddIncl F r) t) =
        interchange t (tprod K (fun _ : Fin k => (Pi.single r (1 : K) : Fin D → K))) := fun t => by
    rw [← LinearMap.comp_apply, ← PiTensorProduct.map_comp]
    induction t using PiTensorProduct.induction_on with
    | smul_tprod c v =>
      have hinc : interchange (tprod K v) (tprod K (fun _ : Fin k => (Pi.single r (1 : K) : Fin D → K))) =
          tprod K (fun i => v i ⊗ₜ[K] (Pi.single r (1 : K) : Fin D → K)) :=
        _root_.interchange_tprod' _ _
      rw [LinearMap.map_smul, LinearMap.map_smul, LinearMap.smul_apply, hinc, PiTensorProduct.map_tprod]
      congr 1; congr 1; funext i
      exact LinearMap.congr_fun (hcomp i) (v i)
    | add x y ihx ihy =>
      simp only [LinearMap.map_add, LinearMap.add_apply, ihx, ihy]
  exact hinter A.t

/-! ### 3. Independent subspace projections from `IsAlignedPartialSum` -/

lemma exists_proj_of_iSupIndep {K : Type u} [Field K] {M : ℕ}
    {V : Type u} [AddCommGroup V] [Module K V]
    {W : Fin M → Type u} [∀ h, AddCommGroup (W h)] [∀ h, Module K (W h)]
    (f : ∀ h : Fin M, W h →ₗ[K] V)
    (hinj : ∀ h, Function.Injective (f h))
    (hind : iSupIndep (fun h => LinearMap.range (f h))) :
    ∃ π : ∀ h : Fin M, V →ₗ[K] W h,
      ∀ h₁ h₂ (w : W h₁), π h₂ (f h₁ w) = if h : h₁ = h₂ then h ▸ w else 0 := by
  classical
  let R : Fin M → Submodule K V := fun h => LinearMap.range (f h)
  let S : Submodule K V := ⨆ h, R h
  obtain ⟨T, hST⟩ := Submodule.exists_isCompl S
  let pS : V →ₗ[K] S := S.projectionOnto T hST
  have hpS : ∀ x : S, pS x.1 = x := fun x => S.projectionOnto_apply_left hST x
  have hex_h : ∀ h₀ : Fin M, ∃ π₀ : V →ₗ[K] W h₀,
      ∀ h₁ (w : W h₁), π₀ (f h₁ w) = if h : h₁ = h₀ then h ▸ w else 0 := fun h₀ => by
    let R₀ : Submodule K S := (R h₀).comap S.subtype
    let U₀ : Submodule K V := ⨆ (h : Fin M) (_ : h ≠ h₀), R h
    let U₀S : Submodule K S := U₀.comap S.subtype
    have hdisj : Disjoint R₀ U₀S := by
      rw [disjoint_iff]
      ext ⟨x, hxS⟩
      simp only [Submodule.mem_inf, Submodule.mem_comap, Submodule.coe_subtype, Submodule.mem_bot,
        R₀, U₀S]
      constructor
      · rintro ⟨hxR, hxU⟩
        have hdisj_V : Disjoint (R h₀) U₀ := by
          simpa [U₀] using (hind.disjoint_biSup (y := {h₀}ᶜ) (by simp : h₀ ∉ ({h₀}ᶜ : Set (Fin M))))
        have hmem := hdisj_V.le_bot ⟨hxR, hxU⟩
        simpa using hmem
      · rintro h0
        have hx0 : x = 0 := congrArg Subtype.val h0
        subst hx0
        exact ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩
    have hcodisj : Codisjoint R₀ U₀S := by
      rw [codisjoint_iff]
      ext ⟨x, hxS⟩
      simp only [Submodule.mem_top, iff_true]
      have hx_sup : x ∈ R h₀ ⊔ U₀ := by
        have hS_eq : S = R h₀ ⊔ U₀ := by
          dsimp [S, U₀]
          refine le_antisymm ?_ ?_
          · refine iSup_le fun h => ?_
            by_cases hh : h = h₀
            · subst hh; exact le_sup_left
            · exact le_sup_of_le_right (le_iSup₂ (f := fun h _ => R h) h hh)
          · refine sup_le (le_iSup R h₀) (iSup₂_le fun h _ => le_iSup R h)
        rwa [← hS_eq]
      obtain ⟨r, hr, u, hu, hru⟩ := Submodule.mem_sup.mp hx_sup
      have hrS : r ∈ S := (le_iSup R h₀) hr
      have huS : u ∈ S := (iSup₂_le fun h _ => le_iSup R h : U₀ ≤ S) hu
      rw [Submodule.mem_sup]
      refine ⟨⟨r, hrS⟩, hr, ⟨u, huS⟩, hu, Subtype.ext hru⟩
    have hcompl : IsCompl R₀ U₀S := ⟨hdisj, hcodisj⟩
    let q₀ : S →ₗ[K] R₀ := R₀.projectionOnto U₀S hcompl
    let eR : W h₀ ≃ₗ[K] R h₀ := LinearEquiv.ofInjective (f h₀) (hinj h₀)
    let toWh : R₀ →ₗ[K] W h₀ :=
      { toFun := fun ⟨⟨x, _⟩, hx⟩ => eR.symm ⟨x, hx⟩
        map_add' := fun ⟨⟨x, _⟩, hx⟩ ⟨⟨y, _⟩, hy⟩ => eR.symm.map_add ⟨x, hx⟩ ⟨y, hy⟩
        map_smul' := fun c ⟨⟨x, _⟩, hx⟩ => eR.symm.map_smul c ⟨x, hx⟩ }
    refine ⟨toWh.comp (q₀.comp pS), fun h₁ w => ?_⟩
    by_cases h : h₁ = h₀
    · subst h
      have hxS : f h₁ w ∈ S := (le_iSup R h₁) ⟨w, rfl⟩
      have hxR : f h₁ w ∈ R h₁ := ⟨w, rfl⟩
      have hp : pS (f h₁ w) = ⟨f h₁ w, hxS⟩ := hpS ⟨f h₁ w, hxS⟩
      have hq : q₀ ⟨f h₁ w, hxS⟩ = ⟨⟨f h₁ w, hxS⟩, hxR⟩ :=
        R₀.projectionOnto_apply_left hcompl ⟨⟨f h₁ w, hxS⟩, hxR⟩
      simp only [LinearMap.comp_apply, hp, hq, toWh, LinearMap.coe_mk, AddHom.coe_mk]
      have heq : (⟨f h₁ w, hxR⟩ : R h₁) = eR w := rfl
      rw [heq, eR.symm_apply_apply]
      simp
    · have hxS : f h₁ w ∈ S := (le_iSup R h₁) ⟨w, rfl⟩
      have hxU : f h₁ w ∈ U₀ := (le_iSup₂ (f := fun h' _ => R h') h₁ h) ⟨w, rfl⟩
      have hp : pS (f h₁ w) = ⟨f h₁ w, hxS⟩ := hpS ⟨f h₁ w, hxS⟩
      have hq : q₀ ⟨f h₁ w, hxS⟩ = 0 :=
        R₀.projectionOnto_apply_right hcompl ⟨⟨f h₁ w, hxS⟩, hxU⟩
      simp [LinearMap.comp_apply, hp, hq, toWh, h]
  choose π hπ using hex_h
  exact ⟨π, fun h₁ h₂ w => hπ h₂ h₁ w⟩

/-! ### 4. Opaque basis vectors for `edgeTensor` and `polyMulTensor` -/

private def edgeLab {k M : ℕ} (u v : Fin k) (c : Fin M)
    (i j : Fin k) : Fin (edgeDim u v M i j) :=
  if h1 : i = u ∧ j = v then Fin.cast (by simp [edgeDim, h1]) c
  else if h2 : i = v ∧ j = u then Fin.cast (by simp [edgeDim, h2]) c
  else ⟨0, by simp [edgeDim, h1, h2]⟩

private lemma edgeLab_isSymm {k M : ℕ} (u v : Fin k) (c : Fin M) :
    IsSymmLabel (edgeLab u v c) := by
  intro i j
  dsimp [edgeLab]
  by_cases h1 : i = u ∧ j = v
  · rcases h1 with ⟨rfl, rfl⟩
    by_cases huv : i = j <;> simp [huv]
  · by_cases h2 : i = v ∧ j = u
    · rcases h2 with ⟨rfl, rfl⟩
      by_cases huv : j = i <;> simp [huv]
    · have h1' : ¬ (j = u ∧ i = v) := fun h => h2 ⟨h.2, h.1⟩
      have h2' : ¬ (j = v ∧ i = u) := fun h => h1 ⟨h.2, h.1⟩
      simp [h1, h2, h1', h2']

private noncomputable def eEdge {K : Type u} [Field K] {k M : ℕ} (u v : Fin k) (c : Fin M)
    (d : Fin k) : (edgeTensor K u v M).V d :=
  Pi.single (edgeLab u v c d) (1 : K)

private lemma edgeLab_eq_of_ne {k M : ℕ} {u v d : Fin k} (hdu : d ≠ u) (hdv : d ≠ v)
    (c₁ c₂ : Fin M) : edgeLab u v c₁ d = edgeLab u v c₂ d := by
  funext j; ext; dsimp [edgeLab]
  split_ifs with h1 h2
  · exact absurd h1.1 hdu
  · exact absurd h2.1 hdv
  · rfl

private lemma eEdge_eq_of_ne {K : Type u} [Field K] {k M : ℕ} {u v d : Fin k}
    (hdu : d ≠ u) (hdv : d ≠ v) (c₁ c₂ : Fin M) :
    eEdge (K := K) u v c₁ d = eEdge (K := K) u v c₂ d := by
  dsimp only [eEdge]
  rw [edgeLab_eq_of_ne hdu hdv c₁ c₂]

lemma edgeTensor_t_eq {K : Type u} [Field K] {k M : ℕ} (u v : Fin k) (huv : u ≠ v) :
    (edgeTensor K u v M).t = ∑ c : Fin M, tprod K (eEdge (K := K) u v c) := by
  classical
  dsimp only [edgeTensor, wt]
  let emb : Fin M ↪ ((i : Fin k) → (j : Fin k) → Fin (edgeDim u v M i j)) :=
    ⟨edgeLab u v, fun c₁ c₂ h => by
      have hval := congrArg Fin.val (congrFun (congrFun h u) v)
      dsimp [edgeLab] at hval
      rw [dif_pos ⟨rfl, rfl⟩, dif_pos ⟨rfl, rfl⟩] at hval
      exact Fin.ext hval⟩
  have hfilt : Finset.univ.filter
      (fun lab : (i : Fin k) → (j : Fin k) → Fin (edgeDim u v M i j) => IsSymmLabel lab) =
      Finset.univ.map emb := by
    ext lab
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro hsymm
      let c : Fin M := Fin.cast (by simp [edgeDim, huv]) (lab u v)
      refine ⟨c, ?_⟩
      funext i j
      ext
      by_cases h1 : i = u ∧ j = v
      · have hlhs : (emb c i j).1 = c.1 := by
          change (edgeLab u v c i j).1 = c.1; dsimp only [edgeLab]; rw [dif_pos h1]; rfl
        have hrhs : (lab i j).1 = (lab u v).1 := by cases h1.1; cases h1.2; rfl
        rw [hlhs, hrhs]; rfl
      · by_cases h2 : i = v ∧ j = u
        · have hlhs : (emb c i j).1 = c.1 := by
            change (edgeLab u v c i j).1 = c.1; dsimp only [edgeLab]; rw [dif_neg h1, dif_pos h2]; rfl
          have hrhs : (lab i j).1 = (lab v u).1 := by cases h2.1; cases h2.2; rfl
          rw [hlhs, hrhs, ← hsymm u v]; rfl
        · have hdim : edgeDim u v M i j = 1 := by simp [edgeDim, h1, h2]
          have hA := (emb c i j).2
          have hB := (lab i j).2
          omega
    · rintro ⟨c, rfl⟩
      exact edgeLab_isSymm u v c
  rw [hfilt, Finset.sum_map]
  rfl

private noncomputable def ePoly {K : Type u} [Field K] {k M : ℕ}
    (idx : Fin (k - 1) → Fin M) (d : Fin k) :
    (polyMulTensor K k (fun _ : Fin (k - 1) => M)).V d :=
  Pi.single (polyIdx (fun _ : Fin (k - 1) => M) idx d) (1 : K)

private lemma ePoly_apply {K : Type u} [Field K] {k M : ℕ}
    (idx : Fin (k - 1) → Fin M) (d : Fin k)
    (j : Fin (polyDims (fun _ : Fin (k - 1) => M) d)) :
    ePoly (K := K) idx d j =
      if j = polyIdx (fun _ : Fin (k - 1) => M) idx d then 1 else 0 := by
  dsimp only [ePoly]
  rw [Pi.single_apply, eq_comm]

/-! ### 5. Weight degeneration helper `coeff` for sums of `Finsupp.single` -/

private lemma piTensorProduct_map_antidiagonal_sum_single {K : Type u} [Field K]
    {k : ℕ} {V W : Fin k → Type u}
    [∀ d, AddCommGroup (V d)] [∀ d, Module K (V d)]
    [∀ d, AddCommGroup (W d)] [∀ d, Module K (W d)]
    (I : Fin k → Type*) [∀ d, Fintype (I d)] [∀ d, DecidableEq (I d)]
    (w : ∀ d, I d → ℕ) (L : ∀ d, I d → (V d →ₗ[K] W d))
    (deg : ℕ) (v : ∀ d, V d) :
    (Finset.Nat.antidiagonalTuple k deg).sum (fun j =>
      PiTensorProduct.map (fun d => (∑ s : I d, Finsupp.single (w d s) (L d s)) (j d))
        (tprod K v)) =
    ∑ s : (∀ d : Fin k, I d),
      if ∑ d, w d (s d) = deg then tprod K (fun d => L d (s d) (v d)) else 0 := by
  have hexp : ∀ j : Fin k → ℕ,
      (fun d => (∑ s : I d, Finsupp.single (w d s) (L d s)) (j d)) =
      fun d => ∑ s : I d, if w d s = j d then L d s else 0 := fun j => by
    funext d
    rw [Finsupp.finsetSum_apply]
    simp only [Finsupp.single_apply]
  have hterm : ∀ j ∈ Finset.Nat.antidiagonalTuple k deg,
      PiTensorProduct.map (fun d => (∑ s : I d, Finsupp.single (w d s) (L d s)) (j d)) (tprod K v) =
      ∑ s : (∀ d : Fin k, I d),
        if (∀ d, w d (s d) = j d) then tprod K (fun d => L d (s d) (v d)) else 0 := fun j _ => by
    rw [hexp j, PiTensorProduct.map_tprod]
    have harg : (fun d => (∑ s : I d, if w d s = j d then L d s else 0) (v d)) =
        fun d => ∑ s : I d, if w d s = j d then L d s (v d) else 0 := by
      funext d
      rw [LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun s _ => ?_
      split_ifs <;> simp
    rw [harg, MultilinearMap.map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hall : ∀ d, w d (s d) = j d
    · rw [if_pos hall]
      congr 1; funext d; exact if_pos (hall d)
    · rw [if_neg hall]
      push Not at hall
      obtain ⟨d₀, hd₀⟩ := hall
      exact (PiTensorProduct.tprod K).map_coord_zero d₀ (if_neg hd₀)
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hsum : ∑ d, w d (s d) = deg
  · rw [if_pos hsum]
    have hmem : (fun d => w d (s d)) ∈ Finset.Nat.antidiagonalTuple k deg :=
      Finset.Nat.mem_antidiagonalTuple.mpr hsum
    rw [← Finset.sum_subset (s₁ := {fun d => w d (s d)}) (Finset.singleton_subset_iff.mpr hmem)]
    · rw [Finset.sum_singleton, if_pos (fun _ => rfl)]
    · intro j _ hj
      rw [Finset.mem_singleton] at hj
      rw [if_neg (fun h => hj (funext fun d => (h d).symm))]
  · rw [if_neg hsum]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [if_neg]
    intro h
    apply hsum
    have heq : (fun d => w d (s d)) = j := funext h
    rw [heq]
    exact Finset.Nat.mem_antidiagonalTuple.mp hj

/-! ### 6. Simultaneous Separation (`Supplement.theorem_3_4`) -/

private lemma degeneratesOfOrder_refl {K : Type u} [Field K] {d : ℕ} (X : TensorObj K d) :
    DegeneratesOfOrder X X 0 := by
  refine ⟨PolyFamily.ofRestrict (fun _ => LinearMap.id), fun k hk => by omega, ?_⟩
  change (Finset.Nat.antidiagonalTuple d 0).sum
    (fun j => PiTensorProduct.map (fun i => (Finsupp.single 0 (LinearMap.id : X.V i →ₗ[K] X.V i)) (j i)) X.t) = X.t
  have h0 : Finset.Nat.antidiagonalTuple d 0 = {fun _ => 0} := by
    ext j
    simp only [Finset.Nat.mem_antidiagonalTuple, Finset.mem_singleton, funext_iff]
    constructor
    · intro hj i
      have := Finset.single_le_sum (fun m _ => Nat.zero_le (j m)) (Finset.mem_univ i)
      omega
    · intro hj; simp [hj]
  rw [h0, Finset.sum_singleton]
  simp only [Finsupp.single_eq_same]
  rw [PiTensorProduct.map_id, LinearMap.id_apply]

private def sepW {k M : ℕ} (hk : 2 ≤ k) (_M_pos : 1 ≤ M) :
    Fin k → Fin M × Fin M → ℕ :=
  let u : Fin k := ⟨k - 2, by omega⟩
  let D : ℕ := 1 + (k - 1) * (M - 1)
  let K_v : ℕ := 2 * (M - 1) * (D - 1)
  fun d p =>
    if _ : d.1 < k - 2 then p.1.1 ^ 2
    else if _ : d = u then 2 * p.1.1 * p.2.1 + (k - 2) * p.1.1 ^ 2
    else K_v - 2 * p.1.1 * ((k - 2) * p.1.1 + p.2.1)

private def sepEvalProj (K : Type u) [Field K] {k : ℕ} (auxDims : Fin (k - 1) → ℕ)
    (d : Fin k) (j : Fin (polyDims auxDims d)) : (polyMulTensor K k auxDims).V d →ₗ[K] K :=
  { toFun := fun vC => vC j
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

private noncomputable def sepModeMap {K : Type u} [Field K] {k M : ℕ}
    (u v : Fin k) (A : TensorObj K k) (B : Fin M → TensorObj K k)
    (auxDims : Fin (k - 1) → ℕ) (h : Fin M) (d : Fin k) (j : Fin (polyDims auxDims d))
    (π : A.V d →ₗ[K] (B h).V d) (e : (edgeTensor K u v M).V d) :
    (A.V d ⊗[K] (polyMulTensor K k auxDims).V d) →ₗ[K]
      (TensorObj.bigAdd (fun h' : Fin M => TensorObj.kron (B h') (edgeTensor K u v M))).V d :=
  let F_Y : Fin M → TensorObj K k := fun h' => TensorObj.kron (B h') (edgeTensor K u v M)
  let toF : (B h).V d →ₗ[K] (TensorObj.bigAdd F_Y).V d :=
    (bigAddIncl F_Y h d).comp
      ((TensorProduct.mk K ((B h).V d) ((edgeTensor K u v M).V d)).flip e)
  toF.comp ((TensorProduct.rid K ((B h).V d)).toLinearMap.comp
    (TensorProduct.map π (sepEvalProj K auxDims d j)))

private lemma sepModeMap_tmul {K : Type u} [Field K] {k M : ℕ}
    (u v : Fin k) (A : TensorObj K k) (B : Fin M → TensorObj K k)
    (auxDims : Fin (k - 1) → ℕ) (h : Fin M) (d : Fin k) (j : Fin (polyDims auxDims d))
    (π : A.V d →ₗ[K] (B h).V d) (e : (edgeTensor K u v M).V d)
    (a : A.V d) (vC : (polyMulTensor K k auxDims).V d) :
    sepModeMap u v A B auxDims h d j π e (a ⊗ₜ[K] vC) =
      vC j • bigAddIncl (fun h' : Fin M => TensorObj.kron (B h') (edgeTensor K u v M)) h d
        ((π a) ⊗ₜ[K] e) := by
  dsimp only [sepModeMap, LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.map_tmul,
    TensorProduct.rid_tmul, LinearMap.flip_apply, TensorProduct.mk_apply]
  rw [LinearMap.map_smul]; rfl

private noncomputable def sepL {K : Type u} [Field K] {k M : ℕ} (hk : 2 ≤ k) (hM : 1 ≤ M)
    (A : TensorObj K k) (B : Fin M → TensorObj K k)
    (f : ∀ (h : Fin M) (d : Fin k), (B h).V d →ₗ[K] A.V d)
    (hbij : ∀ (h : Fin M) (d : Fin k), d.1 < k - 2 → Function.Bijective (f h d))
    (π_u : ∀ h : Fin M, A.V ⟨k - 2, by omega⟩ →ₗ[K] (B h).V ⟨k - 2, by omega⟩)
    (π_v : ∀ h : Fin M, A.V ⟨k - 1, by omega⟩ →ₗ[K] (B h).V ⟨k - 1, by omega⟩)
    (d : Fin k) (p : Fin M × Fin M) :
    ((TensorObj.kron A (polyMulTensor K k (fun _ : Fin (k - 1) => M))).V d →ₗ[K]
      (TensorObj.bigAdd (fun h : Fin M => TensorObj.kron (B h) (edgeTensor K ⟨k - 2, by omega⟩ ⟨k - 1, by omega⟩ M))).V d) :=
  let u : Fin k := ⟨k - 2, by omega⟩
  let v : Fin k := ⟨k - 1, by omega⟩
  let auxDims : Fin (k - 1) → ℕ := fun _ => M
  let D : ℕ := 1 + (k - 1) * (M - 1)
  let z0 : Fin M := ⟨0, hM⟩
  let π_sh : ∀ (h : Fin M) (d : Fin k), d.1 < k - 2 → (A.V d →ₗ[K] (B h).V d) := fun h d hd =>
    (LinearEquiv.ofBijective (f h d) (hbij h d hd)).symm.toLinearMap
  if hd : d.1 < k - 2 then
    if _ : p.2 = z0 then
      sepModeMap u v A B auxDims p.1 d
        (Fin.cast (by simp only [polyDims, auxDims, dif_pos (by omega : d.1 < k - 1)] : polyDims auxDims d = M).symm p.1)
        (π_sh p.1 d hd) (eEdge u v z0 d)
    else 0
  else if hdu : d = u then
    hdu ▸ sepModeMap u v A B auxDims p.1 u
      (Fin.cast (by
          have hu_lt : (⟨k - 2, by omega⟩ : Fin k).1 < k - 1 := by simp only; omega
          dsimp only [polyDims, auxDims, u]; rw [dif_pos hu_lt] : polyDims auxDims u = M).symm p.2)
      (π_u p.1) (eEdge u v p.2 u)
  else
    have hdv : d = v := by
      ext; have := d.2; have h1 : d.1 ≠ k - 2 := fun h' => hdu (Fin.ext h'); dsimp [v]; omega
    have hbd : (k - 2) * p.1.1 + p.2.1 < D := by
      have h1 : p.1.1 ≤ M - 1 := Nat.le_sub_one_of_lt p.1.2
      have h2 : p.2.1 ≤ M - 1 := Nat.le_sub_one_of_lt p.2.2
      have hmul : (k - 2) * p.1.1 ≤ (k - 2) * (M - 1) := Nat.mul_le_mul_left _ h1
      have hk1 : (k - 1) * (M - 1) = (k - 2) * (M - 1) + (M - 1) := by
        rw [show k - 1 = (k - 2) + 1 by omega, add_mul, one_mul]
      dsimp [D]; omega
    hdv ▸ sepModeMap u v A B auxDims p.1 v
      (Fin.cast (by
          have hnot : ¬ (⟨k - 1, by omega⟩ : Fin k).1 < k - 1 := by simp only; omega
          dsimp only [polyDims, auxDims, D, v]; rw [dif_neg hnot]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] :
            polyDims auxDims v = D).symm ⟨(k - 2) * p.1.1 + p.2.1, hbd⟩)
      (π_v p.1) (eEdge u v p.2 v)

private lemma sep_hw_calc {k M : ℕ} (hk : 2 ≤ k) (hM : 1 ≤ M)
    (h₀ : Fin M) (idx : Fin (k - 1) → Fin M) (s : Fin k → Fin M × Fin M)
    (hs_sh : ∀ (d : Fin k) (hd : d.1 < k - 2), s d = (idx ⟨d.1, by omega⟩, ⟨0, hM⟩))
    (hs_u : s ⟨k - 2, by omega⟩ = (h₀, idx ⟨k - 2, by omega⟩))
    (hs_v : (s ⟨k - 1, by omega⟩).1 = h₀ ∧
      (k - 2) * h₀.1 + (s ⟨k - 1, by omega⟩).2.1 = ∑ m : Fin (k - 1), (idx m).1) :
    (∑ d : Fin k, sepW hk hM d (s d) : ℤ) =
      ((2 * (M - 1) * (1 + (k - 1) * (M - 1) - 1) : ℕ) : ℤ) +
        ∑ m : Fin (k - 2), (((idx ⟨m.1, by omega⟩).1 : ℤ) - (h₀.1 : ℤ)) ^ 2 := by
  let u : Fin k := ⟨k - 2, by omega⟩
  let v : Fin k := ⟨k - 1, by omega⟩
  let D : ℕ := 1 + (k - 1) * (M - 1)
  let K_v : ℕ := 2 * (M - 1) * (D - 1)
  change (∑ d : Fin k, sepW hk hM d (s d) : ℤ) =
    (K_v : ℤ) + ∑ m : Fin (k - 2), (((idx ⟨m.1, by omega⟩).1 : ℤ) - (h₀.1 : ℤ)) ^ 2
  have huv : u ≠ v := fun h => by have := congrArg Fin.val h; dsimp only [u, v] at this; omega
  let shEmb : Fin (k - 2) ↪ Fin k := ⟨fun m => ⟨m.1, by omega⟩,
    fun m₁ m₂ h => Fin.ext (congrArg (Fin.val : Fin k → ℕ) h)⟩
  have huniv_split : (Finset.univ : Finset (Fin k)) =
      insert u (insert v (Finset.univ.map shEmb)) := by
    ext d
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_map, true_and, true_iff]
    by_cases hlt : d.1 < k - 2
    · exact .inr (.inr ⟨⟨d.1, hlt⟩, Fin.ext rfl⟩)
    · rcases eq_or_lt_of_le (Nat.not_lt.mp hlt) with heq | hgt
      · exact .inl (Fin.ext (by dsimp only [u]; omega))
      · exact .inr (.inl (Fin.ext (by have := d.2; dsimp only [v]; omega)))
  have hu_not : u ∉ insert v (Finset.univ.map shEmb) := by
    simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_univ, true_and, not_or]
    refine ⟨huv, ?_⟩
    rintro ⟨m, hm⟩
    have : m.1 = k - 2 := congrArg (Fin.val : Fin k → ℕ) hm
    omega
  have hv_not : v ∉ Finset.univ.map shEmb := by
    simp only [Finset.mem_map, Finset.mem_univ, true_and]
    rintro ⟨m, hm⟩
    have : m.1 = k - 1 := congrArg (Fin.val : Fin k → ℕ) hm
    omega
  rw [huniv_split, Finset.sum_insert hu_not, Finset.sum_insert hv_not, Finset.sum_map]
  have hwu : sepW hk hM u (s u) = 2 * h₀.1 * (idx ⟨k - 2, by omega⟩).1 + (k - 2) * h₀.1 ^ 2 := by
    have hnot : ¬ u.1 < k - 2 := by dsimp only [u]; omega
    dsimp only [sepW]; rw [dif_neg hnot, dif_pos rfl, hs_u]
  have hwv : sepW hk hM v (s v) = K_v - 2 * h₀.1 * ((k - 2) * h₀.1 + (s v).2.1) := by
    have hnot : ¬ v.1 < k - 2 := by dsimp only [v]; omega
    have hvu : v ≠ u := huv.symm
    dsimp only [sepW]; rw [dif_neg hnot, dif_neg hvu, hs_v.1]
  have hwsh : ∀ m : Fin (k - 2), (sepW hk hM (shEmb m) (s (shEmb m)) : ℤ) = ((idx ⟨m.1, by omega⟩).1 : ℤ) ^ 2 := fun m => by
    dsimp only [sepW]; rw [dif_pos (show (shEmb m).1 < k - 2 from m.2), hs_sh (shEmb m) m.2]; rfl
  have hle_Kv : 2 * h₀.1 * ((k - 2) * h₀.1 + (s v).2.1) ≤ K_v := by
    have h1 : h₀.1 ≤ M - 1 := Nat.le_sub_one_of_lt h₀.2
    have h2 : (s v).2.1 ≤ M - 1 := Nat.le_sub_one_of_lt (s v).2.2
    have hmul1 : (k - 2) * h₀.1 + (s v).2.1 ≤ D - 1 := by
      have hmul : (k - 2) * h₀.1 ≤ (k - 2) * (M - 1) := Nat.mul_le_mul_left _ h1
      have hk1 : (k - 1) * (M - 1) = (k - 2) * (M - 1) + (M - 1) := by
        rw [show k - 1 = (k - 2) + 1 by omega, add_mul, one_mul]
      dsimp only [D]; omega
    dsimp only [K_v, D]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 h1) hmul1
  have hsum_k1 : ∑ m : Fin (k - 1), (idx m).1 =
      (∑ m : Fin (k - 2), (idx ⟨m.1, by omega⟩).1) + (idx ⟨k - 2, by omega⟩).1 := by
    have hk1 : (k - 2) + 1 = k - 1 := by omega
    let e : Fin ((k - 2) + 1) ≃ Fin (k - 1) := finCongr hk1
    rw [← e.sum_comp, Fin.sum_univ_castSucc]
    rfl
  rw [Finset.sum_congr rfl fun m _ => hwsh m, hwu, hwv]
  push_cast [Nat.cast_sub hle_Kv]
  have hsv2Z : ((k - 2 : ℕ) : ℤ) * (h₀.1 : ℤ) + ((s v).2.1 : ℤ) =
      (∑ m : Fin (k - 2), ((idx ⟨m.1, by omega⟩).1 : ℤ)) + ((idx ⟨k - 2, by omega⟩).1 : ℤ) := by
    have := congrArg (Nat.cast (R := ℤ)) (hs_v.2.trans hsum_k1)
    push_cast at this
    exact this
  rw [hsv2Z]
  have hsq : ∑ m : Fin (k - 2), (((idx ⟨m.1, by omega⟩).1 : ℤ) - (h₀.1 : ℤ)) ^ 2 =
      (∑ m : Fin (k - 2), ((idx ⟨m.1, by omega⟩).1 : ℤ) ^ 2) -
        2 * (h₀.1 : ℤ) * (∑ m : Fin (k - 2), ((idx ⟨m.1, by omega⟩).1 : ℤ)) +
        ((k - 2 : ℕ) : ℤ) * (h₀.1 : ℤ) ^ 2 := by
    have hexp : ∀ m : Fin (k - 2), (((idx ⟨m.1, by omega⟩).1 : ℤ) - (h₀.1 : ℤ)) ^ 2 =
        ((idx ⟨m.1, by omega⟩).1 : ℤ) ^ 2 -
          2 * (h₀.1 : ℤ) * ((idx ⟨m.1, by omega⟩).1 : ℤ) + (h₀.1 : ℤ) ^ 2 :=
      fun _ => by ring
    rw [Finset.sum_congr rfl fun m _ => hexp m, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    ring
  rw [hsq]
  ring

private lemma sep_term_calc {K : Type u} [Field K] {k M : ℕ} (hk : 2 ≤ k) (hM : 1 ≤ M)
    (A : TensorObj K k) (B : Fin M → TensorObj K k)
    (f : ∀ (h : Fin M) (d : Fin k), (B h).V d →ₗ[K] A.V d)
    (hbij : ∀ (h : Fin M) (d : Fin k), d.1 < k - 2 → Function.Bijective (f h d))
    (π_u : ∀ h : Fin M, A.V ⟨k - 2, by omega⟩ →ₗ[K] (B h).V ⟨k - 2, by omega⟩)
    (hπ_u : ∀ h₁ h₂ (w : (B h₁).V ⟨k - 2, by omega⟩),
      π_u h₂ (f h₁ ⟨k - 2, by omega⟩ w) = if h : h₁ = h₂ then h ▸ w else 0)
    (π_v : ∀ h : Fin M, A.V ⟨k - 1, by omega⟩ →ₗ[K] (B h).V ⟨k - 1, by omega⟩)
    (hπ_v : ∀ h₁ h₂ (w : (B h₁).V ⟨k - 1, by omega⟩),
      π_v h₂ (f h₁ ⟨k - 1, by omega⟩ w) = if h : h₁ = h₂ then h ▸ w else 0) :
    let u : Fin k := ⟨k - 2, by omega⟩
    let v : Fin k := ⟨k - 1, by omega⟩
    let D : ℕ := 1 + (k - 1) * (M - 1)
    let F_Y : Fin M → TensorObj K k := fun h => TensorObj.kron (B h) (edgeTensor K u v M)
    let K_v : ℕ := 2 * (M - 1) * (D - 1)
    let w := sepW hk hM
    let L := sepL hk hM A B f hbij π_u π_v
    ∀ (deg : ℕ) (_hdeg_le : deg ≤ K_v) (h₀ : Fin M) (b : ∀ d : Fin k, (B h₀).V d)
        (idx : Fin (k - 1) → Fin M),
        (Finset.Nat.antidiagonalTuple k deg).sum (fun j =>
          PiTensorProduct.map (fun d => (∑ p : Fin M × Fin M, Finsupp.single (w d p) (L d p)) (j d))
            (tprod K (fun d => (f h₀ d (b d)) ⊗ₜ[K] (ePoly (K := K) idx d)))) =
        if deg = K_v ∧ (∀ d : Fin (k - 2), idx ⟨d.1, by omega⟩ = h₀) then
          tprod K (fun d => bigAddIncl F_Y h₀ d
            (b d ⊗ₜ[K] eEdge u v (idx ⟨k - 2, by omega⟩) d))
        else 0 := by
  intro u v D F_Y K_v w L
  let auxDims : Fin (k - 1) → ℕ := fun _ => M
  let z0 : Fin M := ⟨0, hM⟩
  have huv : u ≠ v := fun h => by have := congrArg Fin.val h; dsimp [u, v] at this; omega
  have hπ_sh : ∀ (h : Fin M) (d : Fin k) (hd : d.1 < k - 2) (b : (B h).V d),
      (LinearEquiv.ofBijective (f h d) (hbij h d hd)).symm.toLinearMap (f h d b) = b := fun h d hd b =>
    (LinearEquiv.ofBijective (f h d) (hbij h d hd)).symm_apply_apply b
  have hC_dim_lt : ∀ {d : Fin k}, d.1 < k - 1 → polyDims auxDims d = M := fun {d} hd => by
    simp only [polyDims, auxDims, dif_pos hd]
  have hC_dim_v : polyDims auxDims v = D := by
    have hnot : ¬ v.1 < k - 1 := by dsimp [v]; exact Nat.lt_irrefl _
    simp only [polyDims, auxDims, D, dif_neg hnot, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  intro deg hdeg_le h₀ b idx
  have hsum_single := piTensorProduct_map_antidiagonal_sum_single (K := K)
    (fun _ => Fin M × Fin M) w L deg
    (fun d => (f h₀ d (b d)) ⊗ₜ[K] (ePoly (K := K) idx d))
  rw [hsum_single]
  have hL_sh_zero : ∀ (d : Fin k) (hd : d.1 < k - 2) (p : Fin M × Fin M),
      p ≠ (idx ⟨d.1, by omega⟩, z0) →
      L d p ((f h₀ d (b d)) ⊗ₜ[K] (ePoly (K := K) idx d)) = 0 := fun d hd p hp => by
    dsimp only [L, sepL]
    rw [dif_pos hd]
    by_cases hp2 : p.2 = z0
    · dsimp only [z0] at hp2; simp only [hp2, ↓reduceDIte]
      change sepModeMap u v A B auxDims p.1 d _ _ _ ((f h₀ d (b d)) ⊗ₜ[K] (ePoly (K := K) idx d)) = 0
      rw [sepModeMap_tmul]
      have hp1 : p.1 ≠ idx ⟨d.1, by omega⟩ := fun h => hp (Prod.ext h hp2)
      have hne_cast : Fin.cast (hC_dim_lt (by omega)).symm p.1 ≠ polyIdx auxDims idx d := by
        intro h; apply hp1; ext
        have := congrArg Fin.val h
        dsimp [polyIdx] at this
        rw [dif_pos (by omega : d.1 < k - 1)] at this
        exact this
      rw [ePoly_apply, if_neg hne_cast, zero_smul]
    · dsimp only [z0] at hp2; simp only [hp2, ↓reduceDIte]; rfl
  have hL_u_zero : ∀ (p : Fin M × Fin M),
      p ≠ (h₀, idx ⟨k - 2, by omega⟩) →
      L u p ((f h₀ u (b u)) ⊗ₜ[K] (ePoly (K := K) idx u)) = 0 := fun p hp => by
    have hnot : ¬ u.1 < k - 2 := by dsimp [u]; omega
    dsimp only [L, sepL]
    rw [dif_neg hnot, dif_pos rfl]
    change sepModeMap u v A B auxDims p.1 u _ (π_u p.1) _ ((f h₀ u (b u)) ⊗ₜ[K] (ePoly (K := K) idx u)) = 0
    rw [sepModeMap_tmul]
    by_cases hp1 : p.1 = h₀
    · have hp2 : p.2 ≠ idx ⟨k - 2, by omega⟩ := fun h => hp (Prod.ext hp1 h)
      have hne_cast : Fin.cast (hC_dim_lt (by dsimp [u]; omega)).symm p.2 ≠ polyIdx auxDims idx u := by
        intro h; apply hp2; ext
        have := congrArg Fin.val h
        dsimp [polyIdx, u] at this
        rw [dif_pos (by omega : k - 2 < k - 1)] at this
        exact this
      rw [ePoly_apply, if_neg hne_cast, zero_smul]
    · rw [hπ_u h₀ p.1 (b u), dif_neg (Ne.symm hp1), TensorProduct.zero_tmul]
      erw [LinearMap.map_zero]; rw [smul_zero]
  have hL_v_zero : ∀ (p : Fin M × Fin M),
      ¬ (p.1 = h₀ ∧ (k - 2) * h₀.1 + p.2.1 = ∑ m : Fin (k - 1), (idx m).1) →
      L v p ((f h₀ v (b v)) ⊗ₜ[K] (ePoly (K := K) idx v)) = 0 := fun p hp => by
    have hnot : ¬ v.1 < k - 2 := by dsimp [v]; omega
    have hvu : v ≠ u := huv.symm
    dsimp only [L, sepL]
    rw [dif_neg hnot, dif_neg hvu]
    change sepModeMap u v A B auxDims p.1 v _ (π_v p.1) _ ((f h₀ v (b v)) ⊗ₜ[K] (ePoly (K := K) idx v)) = 0
    rw [sepModeMap_tmul]
    by_cases hp1 : p.1 = h₀
    · have hp2 : (k - 2) * h₀.1 + p.2.1 ≠ ∑ m : Fin (k - 1), (idx m).1 := fun h => hp ⟨hp1, h⟩
      have hbd : (k - 2) * p.1.1 + p.2.1 < D := by
        have h1 : p.1.1 ≤ M - 1 := Nat.le_sub_one_of_lt p.1.2
        have h2 : p.2.1 ≤ M - 1 := Nat.le_sub_one_of_lt p.2.2
        have hmul : (k - 2) * p.1.1 ≤ (k - 2) * (M - 1) := Nat.mul_le_mul_left _ h1
        have hk1 : (k - 1) * (M - 1) = (k - 2) * (M - 1) + (M - 1) := by
          rw [show k - 1 = (k - 2) + 1 by omega, add_mul, one_mul]
        dsimp [D]; omega
      have hne_cast : Fin.cast hC_dim_v.symm ⟨(k - 2) * p.1.1 + p.2.1, hbd⟩ ≠ polyIdx auxDims idx v := by
        intro h; apply hp2
        have := congrArg Fin.val h
        dsimp [polyIdx, v] at this
        rw [dif_neg (Nat.lt_irrefl _)] at this
        rw [← hp1]; exact this
      rw [ePoly_apply, if_neg hne_cast, zero_smul]
    · rw [hπ_v h₀ p.1 (b v), dif_neg (Ne.symm hp1), TensorProduct.zero_tmul]
      erw [LinearMap.map_zero]; rw [smul_zero]
  have hs_zero : ∀ s : (Fin k → Fin M × Fin M),
      (¬ (∀ (d : Fin k) (hd : d.1 < k - 2), s d = (idx ⟨d.1, by omega⟩, z0)) ∨
       s u ≠ (h₀, idx ⟨k - 2, by omega⟩) ∨
       ¬ ((s v).1 = h₀ ∧ (k - 2) * h₀.1 + (s v).2.1 = ∑ m : Fin (k - 1), (idx m).1)) →
      tprod K (fun d => L d (s d) ((f h₀ d (b d)) ⊗ₜ[K] (ePoly (K := K) idx d))) = 0 := by
    intro s hs
    rcases hs with h1 | h2 | h3
    · push Not at h1
      obtain ⟨d, hd, hne⟩ := h1
      exact (PiTensorProduct.tprod K).map_coord_zero d (hL_sh_zero d hd (s d) hne)
    · exact (PiTensorProduct.tprod K).map_coord_zero u (hL_u_zero (s u) h2)
    · exact (PiTensorProduct.tprod K).map_coord_zero v (hL_v_zero (s v) h3)
  have hw_calc : ∀ s : (Fin k → Fin M × Fin M),
      (∀ (d : Fin k) (hd : d.1 < k - 2), s d = (idx ⟨d.1, by omega⟩, z0)) →
      s u = (h₀, idx ⟨k - 2, by omega⟩) →
      ((s v).1 = h₀ ∧ (k - 2) * h₀.1 + (s v).2.1 = ∑ m : Fin (k - 1), (idx m).1) →
      (∑ d : Fin k, w d (s d) : ℤ) =
        (K_v : ℤ) + ∑ m : Fin (k - 2), (((idx ⟨m.1, by omega⟩).1 : ℤ) - (h₀.1 : ℤ)) ^ 2 :=
    fun s hs_sh hs_u hs_v => sep_hw_calc hk hM h₀ idx s hs_sh hs_u hs_v
  by_cases hcond : deg = K_v ∧ ∀ d : Fin (k - 2), idx ⟨d.1, by omega⟩ = h₀
  · rw [if_pos hcond]
    rcases hcond with ⟨rfl, hidx⟩
    let sStar : Fin k → Fin M × Fin M := fun d =>
      if _ : d.1 < k - 2 then (h₀, z0) else (h₀, idx ⟨k - 2, by omega⟩)
    have hsStar_valid :
        (∀ (d : Fin k) (hd : d.1 < k - 2), sStar d = (idx ⟨d.1, by omega⟩, z0)) ∧
        sStar u = (h₀, idx ⟨k - 2, by omega⟩) ∧
        ((sStar v).1 = h₀ ∧ (k - 2) * h₀.1 + (sStar v).2.1 = ∑ m : Fin (k - 1), (idx m).1) := by
      refine ⟨fun d hd => by simp only [sStar, dif_pos hd, hidx ⟨d.1, hd⟩],
        by simp only [sStar, dif_neg (show ¬ u.1 < k - 2 by dsimp [u]; omega)], ?_⟩
      have hnotv : ¬ v.1 < k - 2 := by dsimp [v]; omega
      simp only [sStar, dif_neg hnotv, true_and]
      have hk1 : (k - 2) + 1 = k - 1 := by omega
      let e : Fin ((k - 2) + 1) ≃ Fin (k - 1) := finCongr hk1
      rw [← e.sum_comp, Fin.sum_univ_castSucc]
      have hsh_sum : ∑ x : Fin (k - 2), (idx (e x.castSucc)).1 = (k - 2) * h₀.1 := by
        have : ∀ x : Fin (k - 2), (idx (e x.castSucc)).1 = h₀.1 := fun x =>
          congrArg Fin.val (hidx x)
        rw [Finset.sum_congr rfl fun x _ => this x, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      rw [hsh_sum]
      rfl
    have hsStar_w : ∑ d : Fin k, w d (sStar d) = K_v := by
      have hZ := hw_calc sStar hsStar_valid.1 hsStar_valid.2.1 hsStar_valid.2.2
      have h0 : ∑ m : Fin (k - 2), (((idx ⟨m.1, by omega⟩).1 : ℤ) - (h₀.1 : ℤ)) ^ 2 = 0 :=
        Finset.sum_eq_zero fun m _ => by rw [hidx m, sub_self, sq]; ring
      rw [h0, add_zero] at hZ
      exact_mod_cast hZ
    rw [← Finset.sum_subset (s₁ := {sStar}) (Finset.singleton_subset_iff.mpr (Finset.mem_univ sStar))]
    · rw [Finset.sum_singleton, if_pos hsStar_w]
      congr 1; funext d
      by_cases hd : d.1 < k - 2
      · have hs_eq : sStar d = (h₀, z0) := dif_pos hd
        dsimp only [L, sepL]; rw [dif_pos hd, hs_eq]; dsimp only [z0]; simp only [↓reduceDIte]
        change sepModeMap u v A B auxDims h₀ d _ _ _ ((f h₀ d (b d)) ⊗ₜ[K] (ePoly (K := K) idx d)) = _
        rw [sepModeMap_tmul]
        have hidx_d : polyIdx auxDims idx d = Fin.cast (hC_dim_lt (by omega)).symm h₀ := by
          ext; dsimp [polyIdx]; rw [dif_pos (by omega : d.1 < k - 1)]
          exact congrArg Fin.val (hidx ⟨d.1, hd⟩)
        rw [ePoly_apply, if_pos hidx_d.symm, one_smul, hπ_sh h₀ d hd (b d)]
        have hdu : d ≠ u := fun h => by
          have := congrArg (Fin.val : Fin k → ℕ) h; dsimp [u] at this; omega
        have hdv : d ≠ v := fun h => by
          have := congrArg (Fin.val : Fin k → ℕ) h; dsimp [v] at this; omega
        rw [eEdge_eq_of_ne hdu hdv z0 (idx ⟨k - 2, by omega⟩)]
      · rcases eq_or_lt_of_le (Nat.not_lt.mp hd) with hdu_val | hdv_val
        · have hdu : d = u := Fin.ext (by dsimp [u]; omega)
          subst hdu
          have hs_eq : sStar u = (h₀, idx ⟨k - 2, by omega⟩) := dif_neg hd
          dsimp only [L, sepL]; rw [dif_neg hd, dif_pos rfl, hs_eq]
          change sepModeMap u v A B auxDims h₀ u _ (π_u h₀) _ ((f h₀ u (b u)) ⊗ₜ[K] (ePoly (K := K) idx u)) = _
          rw [sepModeMap_tmul]
          have hidx_u : polyIdx auxDims idx u =
              Fin.cast (hC_dim_lt (by dsimp [u]; omega)).symm (idx ⟨k - 2, by omega⟩) := by
            ext; dsimp [polyIdx, u]; rw [dif_pos (by omega : k - 2 < k - 1)]
          rw [ePoly_apply, if_pos hidx_u.symm, one_smul, hπ_u h₀ h₀ (b u), dif_pos rfl]
        · have hdv : d = v := Fin.ext (by have := d.2; dsimp [v]; omega)
          subst hdv
          have hs_eq : sStar v = (h₀, idx ⟨k - 2, by omega⟩) := dif_neg hd
          have hvu : v ≠ u := huv.symm
          dsimp only [L, sepL]; rw [dif_neg hd, dif_neg hvu, hs_eq]
          change sepModeMap u v A B auxDims h₀ v _ (π_v h₀) _ ((f h₀ v (b v)) ⊗ₜ[K] (ePoly (K := K) idx v)) = _
          rw [sepModeMap_tmul]
          have hbd_v : (k - 2) * h₀.1 + (idx ⟨k - 2, by omega⟩).1 < D := by
            have h1 : h₀.1 ≤ M - 1 := Nat.le_sub_one_of_lt h₀.2
            have h2 : (idx ⟨k - 2, by omega⟩).1 ≤ M - 1 :=
              Nat.le_sub_one_of_lt (idx ⟨k - 2, by omega⟩).2
            have hmul : (k - 2) * h₀.1 ≤ (k - 2) * (M - 1) := Nat.mul_le_mul_left _ h1
            have hk1 : (k - 1) * (M - 1) = (k - 2) * (M - 1) + (M - 1) := by
              rw [show k - 1 = (k - 2) + 1 by omega, add_mul, one_mul]
            dsimp [D]; omega
          have hidx_v : polyIdx auxDims idx v =
              Fin.cast hC_dim_v.symm ⟨(k - 2) * h₀.1 + (idx ⟨k - 2, by omega⟩).1, hbd_v⟩ := by
            ext
            dsimp [polyIdx, v]
            rw [dif_neg (Nat.lt_irrefl _)]
            exact hsStar_valid.2.2.2.symm.trans (by simp only [hs_eq])
          rw [ePoly_apply, if_pos hidx_v.symm, one_smul, hπ_v h₀ h₀ (b v), dif_pos rfl]
    · intro s _ hs_ne
      rw [Finset.mem_singleton] at hs_ne
      by_cases hs_valid :
          (∀ (d : Fin k) (hd : d.1 < k - 2), s d = (idx ⟨d.1, by omega⟩, z0)) ∧
          s u = (h₀, idx ⟨k - 2, by omega⟩) ∧
          ((s v).1 = h₀ ∧ (k - 2) * h₀.1 + (s v).2.1 = ∑ m : Fin (k - 1), (idx m).1)
      · exfalso; apply hs_ne; funext d
        by_cases hd : d.1 < k - 2
        · rw [hs_valid.1 d hd, hidx ⟨d.1, hd⟩]; simp only [sStar, dif_pos hd]
        · rcases eq_or_lt_of_le (Nat.not_lt.mp hd) with hdu_val | hdv_val
          · have hdu : d = u := Fin.ext (by dsimp [u]; omega)
            subst hdu; rw [hs_valid.2.1]; simp only [sStar, dif_neg hd]
          · have hdv : d = v := Fin.ext (by have := d.2; dsimp [v]; omega)
            subst hdv
            have hsv2 : (s v).2 = idx ⟨k - 2, by omega⟩ := by
              ext
              have h1 := hs_valid.2.2.2.trans hsStar_valid.2.2.2.symm
              have h2 : (sStar v).2.1 = (idx ⟨k - 2, by omega⟩).1 := by simp only [sStar, dif_neg hd]
              omega
            have hsv_eq : s v = (h₀, idx ⟨k - 2, by omega⟩) := Prod.ext hs_valid.2.2.1 hsv2
            rw [hsv_eq]; simp only [sStar, dif_neg hd]
      · by_cases hsum : ∑ d, w d (s d) = K_v
        · rw [if_pos hsum]
          exact hs_zero s (by
            by_cases h1 : ∀ (d : Fin k) (hd : d.1 < k - 2), s d = (idx ⟨d.1, by omega⟩, z0)
            · by_cases h2 : s u = (h₀, idx ⟨k - 2, by omega⟩)
              · exact .inr (.inr fun h3 => hs_valid ⟨h1, h2, h3⟩)
              · exact .inr (.inl h2)
            · exact .inl h1)
        · rw [if_neg hsum]
  · rw [if_neg hcond]
    refine Finset.sum_eq_zero fun s _ => ?_
    by_cases hsum : ∑ d, w d (s d) = deg
    · rw [if_pos hsum]
      by_cases hs_valid :
          (∀ (d : Fin k) (hd : d.1 < k - 2), s d = (idx ⟨d.1, by omega⟩, z0)) ∧
          s u = (h₀, idx ⟨k - 2, by omega⟩) ∧
          ((s v).1 = h₀ ∧ (k - 2) * h₀.1 + (s v).2.1 = ∑ m : Fin (k - 1), (idx m).1)
      · have hZ := hw_calc s hs_valid.1 hs_valid.2.1 hs_valid.2.2
        have hsum_ge : K_v ≤ deg := by
          have hsumZ : (∑ d : Fin k, (w d (s d) : ℤ)) = (deg : ℤ) := by exact_mod_cast hsum
          have hnn : (0 : ℤ) ≤ ∑ m : Fin (k - 2), (((idx ⟨m.1, by omega⟩).1 : ℤ) - (h₀.1 : ℤ)) ^ 2 :=
            Finset.sum_nonneg fun _ _ => sq_nonneg _
          have : (K_v : ℤ) ≤ (deg : ℤ) := by omega
          exact_mod_cast this
        have hdeg_eq : deg = K_v := le_antisymm hdeg_le hsum_ge
        have hnot_idx : ¬ ∀ d : Fin (k - 2), idx ⟨d.1, by omega⟩ = h₀ := fun h => hcond ⟨hdeg_eq, h⟩
        exfalso; apply hnot_idx; intro m
        have hsq0 : ∑ x : Fin (k - 2), (((idx ⟨x.1, by omega⟩).1 : ℤ) - (h₀.1 : ℤ)) ^ 2 = 0 := by
          have : (∑ d : Fin k, (w d (s d) : ℤ)) = (K_v : ℤ) := by exact_mod_cast hsum.trans hdeg_eq
          omega
        have hm0 : (((idx ⟨m.1, by omega⟩).1 : ℤ) - (h₀.1 : ℤ)) ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hsq0 m (Finset.mem_univ m)
        have hval : (idx ⟨m.1, by omega⟩).1 = h₀.1 := by
          have := sq_eq_zero_iff.mp hm0; omega
        exact Fin.ext hval
      · exact hs_zero s (by
          by_cases h1 : ∀ (d : Fin k) (hd : d.1 < k - 2), s d = (idx ⟨d.1, by omega⟩, z0)
          · by_cases h2 : s u = (h₀, idx ⟨k - 2, by omega⟩)
            · exact .inr (.inr fun h3 => hs_valid ⟨h1, h2, h3⟩)
            · exact .inr (.inl h2)
          · exact .inl h1)
    · rw [if_neg hsum]

private lemma sep_ind_gen {K : Type u} [Field K] {k M : ℕ} (hk : 2 ≤ k) (hM : 1 ≤ M)
    (A : TensorObj K k) (B : Fin M → TensorObj K k)
    (f : ∀ (h : Fin M) (d : Fin k), (B h).V d →ₗ[K] A.V d)
    (hbij : ∀ (h : Fin M) (d : Fin k), d.1 < k - 2 → Function.Bijective (f h d))
    (π_u : ∀ h : Fin M, A.V ⟨k - 2, by omega⟩ →ₗ[K] (B h).V ⟨k - 2, by omega⟩)
    (hπ_u : ∀ h₁ h₂ (w : (B h₁).V ⟨k - 2, by omega⟩),
      π_u h₂ (f h₁ ⟨k - 2, by omega⟩ w) = if h : h₁ = h₂ then h ▸ w else 0)
    (π_v : ∀ h : Fin M, A.V ⟨k - 1, by omega⟩ →ₗ[K] (B h).V ⟨k - 1, by omega⟩)
    (hπ_v : ∀ h₁ h₂ (w : (B h₁).V ⟨k - 1, by omega⟩),
      π_v h₂ (f h₁ ⟨k - 1, by omega⟩ w) = if h : h₁ = h₂ then h ▸ w else 0) :
    let u : Fin k := ⟨k - 2, by omega⟩
    let v : Fin k := ⟨k - 1, by omega⟩
    let D : ℕ := 1 + (k - 1) * (M - 1)
    let F_Y : Fin M → TensorObj K k := fun h => TensorObj.kron (B h) (edgeTensor K u v M)
    let K_v : ℕ := 2 * (M - 1) * (D - 1)
    let w := sepW hk hM
    let L := sepL hk hM A B f hbij π_u π_v
    ∀ (deg : ℕ) (_hdeg_le : deg ≤ K_v) (h₀ : Fin M) (idx : Fin (k - 1) → Fin M)
      (t : PiTensorProduct K (B h₀).V),
      (Finset.Nat.antidiagonalTuple k deg).sum (fun j =>
        PiTensorProduct.map (fun d => (∑ p : Fin M × Fin M, Finsupp.single (w d p) (L d p)) (j d))
          (interchange (PiTensorProduct.map (f h₀) t) (tprod K (ePoly (K := K) idx)))) =
      if deg = K_v ∧ (∀ d : Fin (k - 2), idx ⟨d.1, by omega⟩ = h₀) then
        PiTensorProduct.map (bigAddIncl F_Y h₀)
          (interchange t (tprod K (eEdge u v (idx ⟨k - 2, by omega⟩))))
      else 0 := by
  intro u v D F_Y K_v w L deg hdeg_le h₀ idx t
  have hterm_calc := sep_term_calc hk hM A B f hbij π_u hπ_u π_v hπ_v
  induction t using PiTensorProduct.induction_on with
  | smul_tprod α b =>
    have hinc1 : interchange (PiTensorProduct.map (f h₀) (α • tprod K b))
        (tprod K (ePoly (K := K) idx)) =
        α • tprod K (fun d => (f h₀ d (b d)) ⊗ₜ[K] (ePoly (K := K) idx d)) := by
      rw [LinearMap.map_smul, PiTensorProduct.map_tprod, LinearMap.map_smul, LinearMap.smul_apply]
      congr 1; exact _root_.interchange_tprod' _ _
    rw [hinc1]
    have hsm : ∀ j : Fin k → ℕ,
        PiTensorProduct.map (fun d => (∑ p : Fin M × Fin M, Finsupp.single (w d p) (L d p)) (j d))
          (α • tprod K (fun d => (f h₀ d (b d)) ⊗ₜ[K] (ePoly (K := K) idx d))) =
        α • PiTensorProduct.map (fun d => (∑ p : Fin M × Fin M, Finsupp.single (w d p) (L d p)) (j d))
          (tprod K (fun d => (f h₀ d (b d)) ⊗ₜ[K] (ePoly (K := K) idx d))) :=
      fun j => LinearMap.map_smul _ α _
    rw [Finset.sum_congr rfl fun j _ => hsm j, ← Finset.smul_sum]
    erw [hterm_calc deg hdeg_le h₀ b idx]
    split_ifs with hcond
    · conv_rhs => rw [LinearMap.map_smul, LinearMap.smul_apply]; erw [LinearMap.map_smul]
      congr 1
      have hinc' : interchange (tprod K b) (tprod K (eEdge (K := K) u v (idx ⟨k - 2, by omega⟩))) =
          tprod K (fun d => b d ⊗ₜ[K] eEdge (K := K) u v (idx ⟨k - 2, by omega⟩) d) :=
        _root_.interchange_tprod' _ _
      rw [hinc']
      exact (PiTensorProduct.map_tprod (bigAddIncl F_Y h₀) _).symm
    · exact smul_zero α
  | add x y ihx ihy =>
    have h1 : interchange (PiTensorProduct.map (f h₀) (x + y)) (tprod K (ePoly (K := K) idx)) =
        interchange (PiTensorProduct.map (f h₀) x) (tprod K (ePoly (K := K) idx)) +
        interchange (PiTensorProduct.map (f h₀) y) (tprod K (ePoly (K := K) idx)) := by
      rw [LinearMap.map_add, LinearMap.map_add, LinearMap.add_apply]
    rw [h1, Finset.sum_congr rfl fun j _ =>
      (PiTensorProduct.map (fun d => (∑ p : Fin M × Fin M, Finsupp.single (w d p) (L d p)) (j d))).map_add _ _,
      Finset.sum_add_distrib, ihx, ihy]
    split_ifs
    · conv_rhs => rw [LinearMap.map_add, LinearMap.add_apply]; erw [LinearMap.map_add]
    · exact add_zero 0

private lemma separation_polyMul {K : Type u} [Field K] {k M : ℕ} (hk : 2 ≤ k) (hM : 1 ≤ M)
    (A : TensorObj K k) (B : Fin M → TensorObj K k) (hAB : IsAlignedPartialSum A B) :
    Degenerates
      (TensorObj.bigAdd fun h : Fin M =>
        TensorObj.kron (B h) (edgeTensor K ⟨k - 2, by omega⟩ ⟨k - 1, by omega⟩ M))
      (TensorObj.kron A (polyMulTensor K k (fun _ : Fin (k - 1) => M))) := by
  let u : Fin k := ⟨k - 2, by omega⟩
  let v : Fin k := ⟨k - 1, by omega⟩
  have huv : u ≠ v := fun h => by
    have := congrArg Fin.val h; dsimp [u, v] at this; omega
  let auxDims : Fin (k - 1) → ℕ := fun _ => M
  let C := polyMulTensor K k auxDims
  let D : ℕ := 1 + (k - 1) * (M - 1)
  let F_Y : Fin M → TensorObj K k := fun h => TensorObj.kron (B h) (edgeTensor K u v M)
  let Y : TensorObj K k := TensorObj.bigAdd F_Y
  obtain ⟨f, hbij, hinj_ind, hAt⟩ := hAB
  obtain ⟨π_u, hπ_u⟩ := exists_proj_of_iSupIndep (fun h => f h u)
    (hinj_ind u (by dsimp [u]; omega)).1 (hinj_ind u (by dsimp [u]; omega)).2
  obtain ⟨π_v, hπ_v⟩ := exists_proj_of_iSupIndep (fun h => f h v)
    (hinj_ind v (by dsimp [v]; omega)).1 (hinj_ind v (by dsimp [v]; omega)).2
  let K_v : ℕ := 2 * (M - 1) * (D - 1)
  let w := sepW hk hM
  let L := sepL hk hM A B f hbij π_u π_v
  let Φ : PolyFamily Y (TensorObj.kron A C) :=
    { A := fun d => ∑ p : Fin M × Fin M, Finsupp.single (w d p) (L d p) }
  let φ_A (d : Fin k) (m : ℕ) : (A.V d ⊗[K] C.V d) →ₗ[K] Y.V d := Φ.A d m
  have hC_t : C.t = ∑ idx : (Fin (k - 1) → Fin M), tprod K (ePoly (K := K) idx) := rfl
  have hcoeff_eq : ∀ deg : ℕ, Φ.coeff deg = ∑ h₀ : Fin M, ∑ idx : (Fin (k - 1) → Fin M),
      (Finset.Nat.antidiagonalTuple k deg).sum (fun j =>
        PiTensorProduct.map (fun d => φ_A d (j d))
          (interchange (PiTensorProduct.map (f h₀) (B h₀).t) (tprod K (ePoly (K := K) idx)))) := by
    intro deg
    dsimp only [PolyFamily.coeff]
    change (Finset.Nat.antidiagonalTuple k deg).sum (fun j =>
      PiTensorProduct.map (fun d => φ_A d (j d)) (interchange A.t C.t)) = _
    rw [hAt, hC_t, lm_sum]
    have hsplit_inner : ∀ idx : Fin (k - 1) → Fin M,
        (interchange (∑ h, PiTensorProduct.map (f h) (B h).t)) (tprod K (ePoly (K := K) idx)) =
        ∑ h, interchange (PiTensorProduct.map (f h) (B h).t) (tprod K (ePoly (K := K) idx)) :=
      fun idx => by rw [lm_sum, LinearMap.sum_apply]
    have hsum1 : ∀ idx : Fin (k - 1) → Fin M,
        (Finset.Nat.antidiagonalTuple k deg).sum (fun j =>
          PiTensorProduct.map (fun d => φ_A d (j d))
            ((interchange (∑ h, PiTensorProduct.map (f h) (B h).t)) (tprod K (ePoly (K := K) idx)))) =
        (Finset.Nat.antidiagonalTuple k deg).sum (fun j => ∑ h₀ : Fin M,
          PiTensorProduct.map (fun d => φ_A d (j d))
            (interchange (PiTensorProduct.map (f h₀) (B h₀).t) (tprod K (ePoly (K := K) idx)))) :=
      fun idx => Finset.sum_congr rfl fun j _ => by rw [hsplit_inner idx, lm_sum]
    rw [Finset.sum_congr rfl fun j _ => lm_sum _ _ _, Finset.sum_comm]
    rw [Finset.sum_congr rfl fun idx _ => hsum1 idx]
    calc (∑ idx : Fin (k - 1) → Fin M, ∑ j ∈ Finset.Nat.antidiagonalTuple k deg, ∑ h₀ : Fin M,
            PiTensorProduct.map (fun d => φ_A d (j d))
              (interchange (PiTensorProduct.map (f h₀) (B h₀).t) (tprod K (ePoly (K := K) idx))))
        = ∑ idx : Fin (k - 1) → Fin M, ∑ h₀ : Fin M, ∑ j ∈ Finset.Nat.antidiagonalTuple k deg,
            PiTensorProduct.map (fun d => φ_A d (j d))
              (interchange (PiTensorProduct.map (f h₀) (B h₀).t) (tprod K (ePoly (K := K) idx))) :=
          Finset.sum_congr rfl fun idx _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  let incl_h (h₀ : Fin M) (d : Fin k) :
      ((B h₀).V d ⊗[K] (edgeTensor K u v M).V d) →ₗ[K] Y.V d := bigAddIncl F_Y h₀ d
  have hind_gen : ∀ (deg : ℕ) (hdeg_le : deg ≤ K_v) (h₀ : Fin M) (idx : Fin (k - 1) → Fin M)
      (t : PiTensorProduct K (B h₀).V),
      (Finset.Nat.antidiagonalTuple k deg).sum (fun j =>
        PiTensorProduct.map (fun d => φ_A d (j d))
          (interchange (PiTensorProduct.map (f h₀) t) (tprod K (ePoly (K := K) idx)))) =
      if deg = K_v ∧ (∀ d : Fin (k - 2), idx ⟨d.1, by omega⟩ = h₀) then
        PiTensorProduct.map (incl_h h₀)
          (interchange t (tprod K (eEdge u v (idx ⟨k - 2, by omega⟩))))
      else 0 := sep_ind_gen hk hM A B f hbij π_u hπ_u π_v hπ_v
  refine ⟨K_v, Φ, fun deg hdeg => ?_, ?_⟩
  · rw [hcoeff_eq deg]
    refine Finset.sum_eq_zero fun h₀ _ => Finset.sum_eq_zero fun idx _ => ?_
    rw [hind_gen deg (le_of_lt hdeg) h₀ idx (B h₀).t, if_neg (by omega)]
  · rw [hcoeff_eq K_v]
    change _ = Y.t
    have hYt : Y.t = ∑ h₀ : Fin M,
        PiTensorProduct.map (incl_h h₀) (interchange (B h₀).t (edgeTensor K u v M).t) :=
      bigAdd_t_eq F_Y
    rw [hYt]
    refine Finset.sum_congr rfl fun h₀ _ => ?_
    rw [edgeTensor_t_eq u v huv, lm_sum, lm_sum]
    let idxOf : Fin M → (Fin (k - 1) → Fin M) := fun c m => if m.1 < k - 2 then h₀ else c
    have hidxOf_inj : Function.Injective idxOf := fun c₁ c₂ h => by
      have := congrFun h ⟨k - 2, by omega⟩
      dsimp [idxOf] at this
      rwa [if_neg (Nat.lt_irrefl _), if_neg (Nat.lt_irrefl _)] at this
    rw [← Finset.sum_subset (s₁ := Finset.univ.image idxOf) (Finset.subset_univ _)]
    · rw [Finset.sum_image (fun c₁ _ c₂ _ h => hidxOf_inj h)]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [hind_gen K_v le_rfl h₀ (idxOf c) (B h₀).t]
      have hcond : K_v = K_v ∧ ∀ d : Fin (k - 2), idxOf c ⟨d.1, by omega⟩ = h₀ :=
        ⟨rfl, fun d => dif_pos d.2⟩
      rw [if_pos hcond, show idxOf c ⟨k - 2, by omega⟩ = c from dif_neg (Nat.lt_irrefl _)]
    · intro idx _ hnot
      have hnot_eq : ¬ ∀ d : Fin (k - 2), idx ⟨d.1, by omega⟩ = h₀ := by
        intro hall; apply hnot; rw [Finset.mem_image]
        refine ⟨idx ⟨k - 2, by omega⟩, Finset.mem_univ _, funext fun m => ?_⟩
        dsimp [idxOf]
        split_ifs with hm
        · exact (hall ⟨m.1, hm⟩).symm
        · have hm_eq : m = ⟨k - 2, by omega⟩ := Fin.ext (show m.1 = k - 2 by have := m.2; omega)
          rw [hm_eq]
      rw [hind_gen K_v le_rfl h₀ idx (B h₀).t, if_neg (fun h => hnot_eq h.2)]

theorem theorem_3_4 {K : Type u} [Field K] {k M : ℕ} (hk : 2 ≤ k) (hM : 1 ≤ M)
    (A : TensorObj K k) (B : Fin M → TensorObj K k)
    (hAB : IsAlignedPartialSum A B) :
    Degenerates
      (TensorObj.bigAdd fun h : Fin M =>
        TensorObj.kron (B h)
          (edgeTensor K ⟨k - 2, by omega⟩ ⟨k - 1, by omega⟩ M))
      (TensorObj.bigAdd fun _ : Fin (1 + (k - 1) * (M - 1)) => A) := by
  let auxDims : Fin (k - 1) → ℕ := fun _ => M
  have haux_pos : ∀ j : Fin (k - 1), 0 < auxDims j := fun _ => hM
  let D : ℕ := 1 + (k - 1) * (M - 1)
  have hD_eq : 1 + ∑ _ : Fin (k - 1), (M - 1) = D := by
    simp only [D, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hC_deg : Degenerates (polyMulTensor K k auxDims) (TensorObj.diagObj K k D) := by
    have hlem := GTCP34Sol.degenerates_polyMulTensor (K := K) (by omega : 1 < k) auxDims haux_pos
    rw [hD_eq] at hlem; exact hlem
  obtain ⟨hC, hhC⟩ := hC_deg
  have hdeg_AC_AD : Degenerates (TensorObj.kron A (polyMulTensor K k auxDims))
      (TensorObj.kron A (TensorObj.diagObj K k D)) :=
    ⟨0 + hC, GTCP34Sol.degeneratesOfOrder_kron (degeneratesOfOrder_refl A) hhC⟩
  have hdeg_AD_big : Degenerates (TensorObj.kron A (TensorObj.diagObj K k D))
      (TensorObj.bigAdd fun _ : Fin D => A) :=
    ⟨0, GTCP34Sol.degenerates_of_restrict (restrict_kron_diagObj_bigAdd D A)⟩
  exact GTCP34Sol.degenerates_trans (separation_polyMul hk hM A B hAB)
    (GTCP34Sol.degenerates_trans hdeg_AC_AD hdeg_AD_big)



end GTCP34Sol

namespace GTCP35

open MME GraphTensorCP

/-! ### 1. Combinatorial Multinomial Word-Count Bound -/

private theorem inv_add_one_le_choose_mul_pow {N c : ℕ} (hc : c ≤ N) :
    ((N + 1 : ℕ) : ℝ)⁻¹ ≤
      (N.choose c : ℝ) *
        (if N = 0 then 1 else ((c : ℝ) / (N : ℝ)) ^ c * (((N - c : ℕ) : ℝ) / (N : ℝ)) ^ (N -
          c)) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · have hc0 : c = 0 := by omega
    subst hc0; simp only [zero_add, Nat.cast_one, inv_one, Nat.choose_self, ↓reduceIte, mul_one, le_refl]
  · rw [if_neg hN_pos.ne']
    have hNR_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
    rcases Nat.eq_zero_or_pos c with rfl | hc_pos
    · simp only [Nat.choose_zero_right, Nat.cast_one, Nat.cast_zero, zero_div, pow_zero,
        Nat.sub_zero, div_self hNR_pos.ne', one_pow, mul_one]
      rw [inv_le_one₀ (Nat.cast_pos.mpr (Nat.succ_pos N))]
      exact_mod_cast Nat.le_add_left 1 N
    · rcases eq_or_lt_of_le hc with rfl | hc_lt
      · simp only [Nat.choose_self, Nat.cast_one, div_self hNR_pos.ne', one_pow, Nat.sub_self,
          pow_zero, mul_one]
        rw [inv_le_one₀ (Nat.cast_pos.mpr (Nat.succ_pos c))]
        exact_mod_cast Nat.le_add_left 1 c
      · set p : ℝ := (c : ℝ) / (N : ℝ)
        set q : ℝ := ((N - c : ℕ) : ℝ) / (N : ℝ)
        have hp_pos : 0 < p := div_pos (by exact_mod_cast hc_pos) hNR_pos
        have hq_pos : 0 < q := div_pos (by exact_mod_cast (Nat.sub_pos_of_lt hc_lt)) hNR_pos
        let T : ℕ → ℝ := fun k => p ^ k * q ^ (N - k) * (N.choose k : ℝ)
        have hstep : ∀ {k : ℕ}, k < N →
            ((k + 1 : ℕ) : ℝ) * q * T (k + 1) = ((N - k : ℕ) : ℝ) * p * T k := by
          intro k hk
          have hch : (k + 1) * N.choose (k + 1) = (N - k) * N.choose k := by
            rw [mul_comm, Nat.choose_succ_right_eq N k, mul_comm]
          have hchR : ((k + 1 : ℕ) : ℝ) * (N.choose (k + 1) : ℝ) =
              ((N - k : ℕ) : ℝ) * (N.choose k : ℝ) := by exact_mod_cast hch
          have hsub : N - k = (N - (k + 1)) + 1 := by omega
          have hq_pow : q ^ (N - k) = q ^ (N - (k + 1)) * q := by rw [hsub, pow_succ]
          dsimp [T]
          rw [pow_succ p k, hq_pow]
          calc ((k + 1 : ℕ) : ℝ) * q * (p ^ k * p * q ^ (N - (k + 1)) * (N.choose (k + 1) : ℝ))
              = p ^ k * p * q ^ (N - (k + 1)) * q * (((k + 1 : ℕ) : ℝ) * (N.choose (k + 1) : ℝ)) :=
                by ring
            _ = p ^ k * p * q ^ (N - (k + 1)) * q * (((N - k : ℕ) : ℝ) * (N.choose k : ℝ)) :=
                by rw [hchR]
            _ = ((N - k : ℕ) : ℝ) * p * (p ^ k * (q ^ (N - (k + 1)) * q) * (N.choose k : ℝ)) :=
                by ring
        have hinc : ∀ k ≤ c, T k ≤ T c := by
          have hup : ∀ (k m : ℕ), k + m ≤ c → T k ≤ T (k + m) := by
            intro k m
            induction m with
            | zero => intro _; simp only [add_zero, le_refl]
            | succ m ih =>
              intro hkm
              have hlt_N : k + m < N := by omega
              have hrel := hstep hlt_N
              have hineq_nat : (k + m + 1) * (N - c) ≤ c * (N - (k + m)) :=
                Nat.mul_le_mul (by omega) (by omega)
              have hineq_R : ((k + m + 1 : ℕ) : ℝ) * q ≤ ((N - (k + m) : ℕ) : ℝ) * p := by
                dsimp [p, q]
                rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff_of_pos_right hNR_pos]
                have : ((k + m + 1) * (N - c) : ℕ) ≤ (N - (k + m)) * c := by
                  rw [mul_comm (N - _)]; exact hineq_nat
                exact_mod_cast this
              have hT_nn : 0 ≤ T (k + m) :=
                mul_nonneg (mul_nonneg (pow_nonneg hp_pos.le _) (pow_nonneg hq_pos.le _)) (Nat.cast_nonneg _)
              have hpos_lhs : 0 < ((k + m + 1 : ℕ) : ℝ) * q :=
                mul_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) hq_pos
              have hle_step : T (k + m) ≤ T (k + m + 1) := by
                have hm := mul_le_mul_of_nonneg_right hineq_R hT_nn
                rw [← hrel] at hm
                exact le_of_mul_le_mul_left hm hpos_lhs
              exact (ih (by omega)).trans hle_step
          intro k hkc
          have h1 := hup k (c - k) (by omega); rwa [Nat.add_sub_of_le hkc] at h1
        have hdec : ∀ k, c ≤ k → k ≤ N → T k ≤ T c := by
          intro k hck hkN
          obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hck
          clear hck
          induction m with
          | zero => simp only [add_zero, le_refl]
          | succ m ih =>
            have hcm_lt : c + m < N := by omega
            have hrel := hstep hcm_lt
            have hineq_nat : c * (N - (c + m)) ≤ (c + m + 1) * (N - c) :=
              Nat.mul_le_mul (by omega) (by omega)
            have hineq_R : ((N - (c + m) : ℕ) : ℝ) * p ≤ ((c + m + 1 : ℕ) : ℝ) * q := by
              dsimp [p, q]
              rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff_of_pos_right hNR_pos]
              have : ((N - (c + m)) * c : ℕ) ≤ (c + m + 1) * (N - c) := by
                rw [mul_comm]; exact hineq_nat
              exact_mod_cast this
            have hT_nn : 0 ≤ T (c + m) :=
              mul_nonneg (mul_nonneg (pow_nonneg hp_pos.le _) (pow_nonneg hq_pos.le _)) (Nat.cast_nonneg _)
            have hpos_lhs : 0 < ((c + m + 1 : ℕ) : ℝ) * q :=
              mul_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) hq_pos
            have hle1 : T (c + m + 1) ≤ T (c + m) := by
              have hm := mul_le_mul_of_nonneg_right hineq_R hT_nn
              rw [← hrel] at hm
              exact le_of_mul_le_mul_left hm hpos_lhs
            exact hle1.trans (ih (by omega))
        have hall : ∀ k ∈ Finset.range (N + 1), T k ≤ T c := by
          intro k hk
          have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          rcases le_or_gt k c with hkc | hck
          · exact hinc k hkc
          · exact hdec k (by omega) hkN
        have hpq1 : p + q = 1 := by
          dsimp [p, q]; rw [← add_div, div_eq_one_iff_eq hNR_pos.ne']
          exact_mod_cast Nat.add_sub_of_le hc
        have hsum1 : ∑ k ∈ Finset.range (N + 1), T k = 1 := by
          have := add_pow p q N
          rw [hpq1, one_pow] at this
          exact this.symm
        have hsum_le : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) * T c := by
          rw [← hsum1]
          have hns := Finset.sum_le_card_nsmul (Finset.range (N + 1)) T (T c) hall
          rwa [Finset.card_range, nsmul_eq_mul] at hns
        have hTc_eq : (N.choose c : ℝ) * (p ^ c * q ^ (N - c)) = T c := by dsimp [T]; ring
        rw [hTc_eq, ← one_div, div_le_iff₀ (Nat.cast_pos.mpr (Nat.succ_pos N))]
        linarith only [hsum_le]

private theorem sectorWords_card_ge :
    ∀ {s : ℕ} (_hs : 0 < s) (N : ℕ) (c : Fin s → ℕ) (_hsum : ∑ i : Fin s, c i = N),
      let W : Finset (Fin N → Fin s) :=
        Finset.univ.filter fun w => ∀ i : Fin s, (Finset.univ.filter fun r => w r = i).card = c i
      1 ≤ W.card ∧
      (((N + 1 : ℕ) : ℝ) ^ s)⁻¹ *
          (∏ i : Fin s, if c i = 0 then (1 : ℝ) else ((N : ℝ) / (c i : ℝ)) ^ (c i)) ≤
        (W.card : ℝ)
  | 0, _hs, _, _, _ => by omega
  | 1, _, N, c, hsum => by
    have hc0 : c 0 = N := by rw [Fin.sum_univ_one] at hsum; exact hsum
    intro W
    have hW_eq : W = {fun _ => 0} := by
      ext w
      simp only [W, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro _
        funext r; exact Subsingleton.elim (w r) 0
      · rintro rfl i
        rw [Subsingleton.elim i 0, hc0]
        simp only [Finset.filter_true_of_mem (fun _ _ => trivial), Finset.card_univ, Fintype.card_fin]
    rw [hW_eq, Finset.card_singleton, Nat.cast_one, pow_one, Fin.prod_univ_one, hc0]
    refine ⟨le_rfl, ?_⟩
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp only [zero_add, Nat.cast_one, inv_one, ↓reduceIte, mul_one, le_refl]
    · have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      rw [if_neg hN.ne', div_self hNR, one_pow, mul_one, inv_le_one₀ (Nat.cast_pos.mpr (Nat.succ_pos N))]
      exact_mod_cast Nat.le_add_left 1 N
  | s + 2, _, N, c, hsum => by
    intro W
    have hc0_le : c 0 ≤ N := by
      rw [← hsum, Fin.sum_univ_succ]; omega
    set N' : ℕ := N - c 0
    let c' : Fin (s + 1) → ℕ := fun j => c j.succ
    have hsum' : ∑ j : Fin (s + 1), c' j = N' := by
      have := Fin.sum_univ_succ c
      rw [hsum] at this
      dsimp [c', N']; omega
    obtain ⟨hcard_pos', hbound'⟩ := sectorWords_card_ge (Nat.succ_pos s) N' c' hsum'
    set W' : Finset (Fin N' → Fin (s + 1)) :=
      Finset.univ.filter fun w' =>
        ∀ j : Fin (s + 1), (Finset.univ.filter fun r => w' r = j).card = c' j
    have hcompl_card : ∀ S ∈ Finset.powersetCard (c 0) (Finset.univ : Finset (Fin N)),
        Sᶜ.card = N' := by
      intro S hS
      have hSc := (Finset.mem_powersetCard.mp hS).2
      rw [Finset.card_compl, Fintype.card_fin, hSc]
    let buildWord : ∀ (S : Finset (Fin N)),
        S ∈ Finset.powersetCard (c 0) Finset.univ → (Fin N' → Fin (s + 1)) → (Fin N →
          Fin (s + 2)) :=
      fun S hS w' r =>
        if hr : r ∈ S then 0
        else (w' ((Sᶜ.orderIsoOfFin (hcompl_card S hS)).symm ⟨r, Finset.mem_compl.mpr hr⟩)).succ
    have hcard_mul : (Finset.powersetCard (c 0) (Finset.univ : Finset (Fin N))).card * W'.card ≤
        W.card := by
      rw [← Finset.card_product]
      refine Finset.card_le_card_of_injOn
        (fun p => if hp : p.1 ∈ Finset.powersetCard (c 0) Finset.univ then buildWord p.1 hp p.2
          else fun _ => 0)
        (fun p hp => ?_) (fun p₁ hp₁ p₂ hp₂ heq => ?_)
      · obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
        dsimp only
        rw [dif_pos hp1]
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩
        refine Fin.cases ?_ (fun j => ?_) i
        · have hfilt0 : (Finset.univ.filter fun r => buildWord p.1 hp1 p.2 r = 0) = p.1 := by
            ext r
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, buildWord]
            by_cases hr : r ∈ p.1
            · simp only [hr, ↓reduceDIte]
            · simp only [hr, ↓reduceDIte, Fin.succ_ne_zero]
          rw [hfilt0]
          exact (Finset.mem_powersetCard.mp hp1).2
        · set e := p.1ᶜ.orderIsoOfFin (hcompl_card p.1 hp1)
          have hfiltj : (Finset.univ.filter fun r => buildWord p.1 hp1 p.2 r = j.succ) =
              (Finset.univ.filter fun u : Fin N' => p.2 u = j).map
                ⟨fun u => (e u).1, fun u₁ u₂ h' => e.injective (Subtype.ext h')⟩ := by
            ext r
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, buildWord]
            by_cases hr : r ∈ p.1
            · simp only [dif_pos hr, (Fin.succ_ne_zero j).symm, false_iff]
              rintro ⟨u, _, rfl⟩
              exact Finset.mem_compl.mp (e u).2 hr
            · simp only [dif_neg hr, Fin.succ_inj]
              constructor
              · intro hw
                exact ⟨e.symm ⟨r, Finset.mem_compl.mpr hr⟩, hw,
                  congrArg Subtype.val (e.apply_symm_apply ⟨r, Finset.mem_compl.mpr hr⟩)⟩
              · rintro ⟨u, hu, hr_eq⟩
                have heq_sub : (⟨r, Finset.mem_compl.mpr hr⟩ : {x // x ∈ p.1ᶜ}) = e u :=
                  Subtype.ext hr_eq.symm
                have hsymm : (p.1ᶜ.orderIsoOfFin (hcompl_card p.1 hp1)).symm (e u) = u :=
                  e.symm_apply_apply u
                rw [heq_sub, hsymm, hu]
          rw [hfiltj, Finset.card_map]
          exact (Finset.mem_filter.mp hp2).2 j
      · obtain ⟨hp1₁, _⟩ := Finset.mem_product.mp hp₁
        obtain ⟨hp1₂, _⟩ := Finset.mem_product.mp hp₂
        dsimp only at heq
        rw [dif_pos hp1₁, dif_pos hp1₂] at heq
        have hS_eq : p₁.1 = p₂.1 := by
          ext r
          have hr := congrFun heq r
          dsimp [buildWord] at hr
          by_cases h1 : r ∈ p₁.1 <;> by_cases h2 : r ∈ p₂.1
          · simp only [h1, h2]
          · simp only [h1, h2, ↓reduceDIte] at hr; exact False.elim (Fin.succ_ne_zero _ hr.symm)
          · simp only [h1, h2, ↓reduceDIte] at hr; exact False.elim (Fin.succ_ne_zero _ hr)
          · simp only [h1, h2]
        cases p₁ with | mk S₁ w₁ =>
        cases p₂ with | mk S₂ w₂ =>
        dsimp at hS_eq hp1₁ hp1₂ heq
        subst hS_eq
        refine Prod.ext rfl (funext fun u => ?_)
        set e := S₁ᶜ.orderIsoOfFin (hcompl_card S₁ hp1₁)
        have hr := congrFun heq (e u).1
        have hnot : (e u).1 ∉ S₁ := Finset.mem_compl.mp (e u).2
        dsimp [buildWord] at hr
        rw [if_neg hnot, if_neg hnot] at hr
        have h1 := Fin.succ_injective _ hr
        have hsymm : (S₁ᶜ.orderIsoOfFin (hcompl_card S₁ hp1₁)).symm (e u) = u :=
          e.symm_apply_apply u
        rwa [hsymm] at h1
    have hpow_card : (Finset.powersetCard (c 0) (Finset.univ : Finset (Fin N))).card =
        N.choose (c 0) := by simp only [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    rw [hpow_card] at hcard_mul
    have h1_le : 1 ≤ W.card :=
      (Nat.mul_pos (Nat.choose_pos hc0_le) hcard_pos').trans_le hcard_mul
    refine ⟨h1_le, ?_⟩
    have hbin := inv_add_one_le_choose_mul_pow hc0_le
    have hN1_nn : (0 : ℝ) ≤ ((N' + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hN1_pos : (0 : ℝ) < ((N' + 1 : ℕ) : ℝ) ^ (s + 1) := pow_pos (Nat.cast_pos.mpr (Nat.succ_pos N')) _
    have hN'_le_N : (((N + 1 : ℕ) : ℝ) ^ (s + 1))⁻¹ ≤ (((N' + 1 : ℕ) : ℝ) ^ (s + 1))⁻¹ :=
      inv_anti₀ hN1_pos
        (pow_le_pow_left₀ hN1_nn (Nat.cast_le.mpr (by omega : N' + 1 ≤ N + 1)) _)
    rw [pow_succ', mul_inv, Fin.prod_univ_succ]
    have hcard_R : (N.choose (c 0) : ℝ) * (W'.card : ℝ) ≤ (W.card : ℝ) := by
      rw [← Nat.cast_mul]; exact Nat.cast_le.mpr hcard_mul
    refine le_trans ?_ hcard_R
    rcases Nat.eq_zero_or_pos N with rfl | hN_pos
    · have hc0_0 : c 0 = 0 := by omega
      have hN'0 : N' = 0 := by dsimp [N']; omega
      have hc'0 : ∀ j, c' j = 0 := fun j => by
        have := Finset.sum_eq_zero_iff.mp (hsum'.trans hN'0) j (Finset.mem_univ j)
        exact this
      have hcs0 : ∀ j : Fin (s + 1), c j.succ = 0 := hc'0
      simp only [hc0_0, hcs0, ↓reduceIte, Finset.prod_const_one, zero_add, Nat.cast_one,
        one_pow, inv_one, mul_one, Nat.choose_self, one_mul]
      exact_mod_cast hcard_pos'
    · rw [if_neg hN_pos.ne'] at hbin
      have hNR_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
      rcases Nat.eq_zero_or_pos N' with hN'0 | hN'_pos
      · have hc0_N : c 0 = N := by dsimp [N'] at hN'0; omega
        have hc'0 : ∀ j : Fin (s + 1), c j.succ = 0 := fun j =>
          Finset.sum_eq_zero_iff.mp (hsum'.trans hN'0) j (Finset.mem_univ j)
        simp only [hc0_N, if_neg hN_pos.ne', div_self hNR_pos.ne', one_pow, hc'0, ↓reduceIte,
          Finset.prod_const_one, mul_one, Nat.choose_self, Nat.cast_one, one_mul]
        have hNp1_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos N)
        have hNp1_pow_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) ^ (s + 1) := pow_pos hNp1_pos _
        calc (((N + 1 : ℕ) : ℝ))⁻¹ * (((N + 1 : ℕ) : ℝ) ^ (s + 1))⁻¹
            ≤ 1 * 1 := mul_le_mul
              ((inv_le_one₀ hNp1_pos).mpr (by exact_mod_cast Nat.le_add_left 1 N))
              ((inv_le_one₀ hNp1_pow_pos).mpr
                (one_le_pow₀ (by exact_mod_cast Nat.le_add_left 1 N)))
              (inv_nonneg.mpr hNp1_pow_pos.le) zero_le_one
          _ ≤ (W'.card : ℝ) := by rw [mul_one]; exact_mod_cast hcard_pos'
      · have hN'R_pos : (0 : ℝ) < (N' : ℝ) := by exact_mod_cast hN'_pos
        have hprod_scale :
            (∏ j : Fin (s + 1),
              if c j.succ = 0 then (1 : ℝ) else ((N : ℝ) / (c j.succ : ℝ)) ^ (c j.succ)) =
            ((N : ℝ) / (N' : ℝ)) ^ N' *
              ∏ j : Fin (s + 1),
                if c' j = 0 then (1 : ℝ) else ((N' : ℝ) / (c' j : ℝ)) ^ (c' j) := by
          have h1 : ((N : ℝ) / (N' : ℝ)) ^ N' =
              ∏ j : Fin (s + 1), ((N : ℝ) / (N' : ℝ)) ^ (c' j) := by
            rw [← hsum', ← Finset.prod_pow_eq_pow_sum]
          rw [h1, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun j _ => ?_
          dsimp [c']
          by_cases hcj : c j.succ = 0
          · simp only [hcj, ↓reduceIte, pow_zero, mul_one]
          · rw [if_neg hcj, if_neg hcj, ← mul_pow, div_mul_div_cancel₀ hN'R_pos.ne']
        rw [hprod_scale]
        rcases Nat.eq_zero_or_pos (c 0) with hc0_0 | hc0_pos
        · have hN'_eq : N' = N := by dsimp [N']; omega
          simp only [hc0_0, ↓reduceIte, hN'_eq, div_self hNR_pos.ne', one_pow, one_mul,
            Nat.choose_zero_right, Nat.cast_one]
          have h1 : (((N + 1 : ℕ) : ℝ))⁻¹ ≤ 1 :=
            (inv_le_one₀ (Nat.cast_pos.mpr (Nat.succ_pos N))).mpr (by exact_mod_cast Nat.le_add_left 1 N)
          calc (((N + 1 : ℕ) : ℝ))⁻¹ * (((N + 1 : ℕ) : ℝ) ^ (s + 1))⁻¹ *
                (∏ j : Fin (s + 1),
                  if c' j = 0 then (1 : ℝ) else ((N : ℝ) / (c' j : ℝ)) ^ c' j)
              ≤ 1 * (((N + 1 : ℕ) : ℝ) ^ (s + 1))⁻¹ *
                  (∏ j : Fin (s + 1),
                    if c' j = 0 then (1 : ℝ) else ((N : ℝ) / (c' j : ℝ)) ^ c' j) := by gcongr
            _ = (((N' + 1 : ℕ) : ℝ) ^ (s + 1))⁻¹ *
                  (∏ j : Fin (s + 1),
                    if c' j = 0 then (1 : ℝ) else ((N' : ℝ) / (c' j : ℝ)) ^ c' j) := by
                rw [one_mul, hN'_eq]
            _ ≤ (W'.card : ℝ) := hbound'
        · rw [if_neg hc0_pos.ne']
          have hbin_mul : (((N + 1 : ℕ) : ℝ))⁻¹ *
              (((N : ℝ) / (c 0 : ℝ)) ^ (c 0) * ((N : ℝ) / (N' : ℝ)) ^ N') ≤
              (N.choose (c 0) : ℝ) := by
            have hc0R_ne : (c 0 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc0_pos.ne'
            have hcancel : (((c 0 : ℝ) / (N : ℝ)) ^ (c 0) * ((N' : ℝ) / (N : ℝ)) ^ N') *
                (((N : ℝ) / (c 0 : ℝ)) ^ (c 0) * ((N : ℝ) / (N' : ℝ)) ^ N') = 1 := by
              calc (((c 0 : ℝ) / (N : ℝ)) ^ (c 0) * ((N' : ℝ) / (N : ℝ)) ^ N') *
                    (((N : ℝ) / (c 0 : ℝ)) ^ (c 0) * ((N : ℝ) / (N' : ℝ)) ^ N')
                  = (((c 0 : ℝ) / (N : ℝ)) * ((N : ℝ) / (c 0 : ℝ))) ^ (c 0) *
                      (((N' : ℝ) / (N : ℝ)) * ((N : ℝ) / (N' : ℝ))) ^ N' := by
                      rw [mul_pow, mul_pow]; ring
                _ = 1 := by
                    rw [div_mul_div_cancel₀ hNR_pos.ne', div_self hc0R_ne, one_pow,
                      div_mul_div_cancel₀ hNR_pos.ne', div_self hN'R_pos.ne', one_pow, mul_one]
            have hfac_nn : 0 ≤ ((N : ℝ) / (c 0 : ℝ)) ^ (c 0) * ((N : ℝ) / (N' : ℝ)) ^ N' :=
              mul_nonneg (pow_nonneg (div_nonneg hNR_pos.le (Nat.cast_nonneg _)) _)
                (pow_nonneg (div_nonneg hNR_pos.le hN'R_pos.le) _)
            have hm := mul_le_mul_of_nonneg_right hbin hfac_nn
            rwa [mul_assoc (N.choose (c 0) : ℝ), hcancel, mul_one] at hm
          set P' : ℝ := ∏ j : Fin (s + 1),
            if c' j = 0 then (1 : ℝ) else ((N' : ℝ) / (c' j : ℝ)) ^ c' j
          have hP'_nn : 0 ≤ P' :=
            Finset.prod_nonneg fun j _ => by
              dsimp [c']; split_ifs
              · exact zero_le_one
              · exact pow_nonneg (div_nonneg hN'R_pos.le (Nat.cast_nonneg _)) _
          have h2 : (((N + 1 : ℕ) : ℝ) ^ (s + 1))⁻¹ * P' ≤ (W'.card : ℝ) :=
            (mul_le_mul_of_nonneg_right hN'_le_N hP'_nn).trans hbound'
          have hrhs_nn : 0 ≤ (((N + 1 : ℕ) : ℝ) ^ (s + 1))⁻¹ * P' :=
            mul_nonneg (inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg _) _)) hP'_nn
          calc (((N + 1 : ℕ) : ℝ))⁻¹ * (((N + 1 : ℕ) : ℝ) ^ (s + 1))⁻¹ *
                (((N : ℝ) / (c 0 : ℝ)) ^ (c 0) * (((N : ℝ) / (N' : ℝ)) ^ N' * P'))
              = ((((N + 1 : ℕ) : ℝ))⁻¹ *
                  (((N : ℝ) / (c 0 : ℝ)) ^ (c 0) * ((N : ℝ) / (N' : ℝ)) ^ N')) *
                ((((N + 1 : ℕ) : ℝ) ^ (s + 1))⁻¹ * P') := by ring
            _ ≤ (N.choose (c 0) : ℝ) * (W'.card : ℝ) :=
                mul_le_mul hbin_mul h2 hrhs_nn (Nat.cast_nonneg _)

/-! ### 2. Spectral Properties of `edgeTensor` and `TensorObj` -/

lemma spec_apply_ge_one_of_t_ne_zero {K : Type u} [Field K] {k : ℕ} (hk : 1 < k)
    (φ : Spec K k hk) (X : TensorObj K k) (hX : X.t ≠ 0) :
    1 ≤ φ (TensorQ.toQ X) := by
  have hne : TensorQ.toQ X ≠ (0 : TensorQ K k) := by
    intro h0
    have hle : TensorQ.le (TensorQ.toQ X) (TensorQ.toQ (TensorObj.zeroObj : TensorObj K k)) := by
      change TensorQ.le (TensorQ.toQ X) 0
      rw [h0]
      exact (TensorQ.tensorStrassen K k hk).le_refl 0
    have hrest : TensorObj.Restrict X TensorObj.zeroObj :=
      (TensorQ.le_toQ X TensorObj.zeroObj).mp hle
    obtain ⟨f, hf⟩ := hrest
    apply hX
    rw [← hf]
    have hzt : (TensorObj.zeroObj : TensorObj K k).t = 0 := rfl
    rw [hzt, map_zero]
  have harch := (TensorQ.tensorStrassen K k hk).lower_archimedean (TensorQ.toQ X)
  have h1 : TensorQ.le (1 : TensorQ K k) (TensorQ.toQ X) := by
    rcases harch with h0 | h1
    · exact absurd h0 hne
    · exact h1
  have hm := φ.monotone' h1
  change φ (1 : TensorQ K k) ≤ φ (TensorQ.toQ X) at hm
  rwa [map_one] at hm

def edgeLab' {k M : ℕ} (u v : Fin k) (c : Fin M)
    (i j : Fin k) : Fin (edgeDim u v M i j) :=
  if h1 : i = u ∧ j = v then Fin.cast (by simp [edgeDim, h1]) c
  else if h2 : i = v ∧ j = u then Fin.cast (by simp [edgeDim, h2]) c
  else ⟨0, by simp [edgeDim, h1, h2]⟩

lemma edgeLab'_isSymm {k M : ℕ} (u v : Fin k) (c : Fin M) :
    IsSymmLabel (edgeLab' u v c) := by
  intro i j
  dsimp [edgeLab']
  by_cases h1 : i = u ∧ j = v
  · rcases h1 with ⟨rfl, rfl⟩
    by_cases huv : i = j <;> simp [huv]
  · by_cases h2 : i = v ∧ j = u
    · rcases h2 with ⟨rfl, rfl⟩
      by_cases huv : j = i <;> simp [huv]
    · have h1' : ¬ (j = u ∧ i = v) := fun h => h2 ⟨h.2, h.1⟩
      have h2' : ¬ (j = v ∧ i = u) := fun h => h1 ⟨h.2, h.1⟩
      simp [h1, h2, h1', h2']

noncomputable def eEdge' {K : Type u} [Field K] {k M : ℕ} (u v : Fin k) (c : Fin M)
    (d : Fin k) : (edgeTensor K u v M).V d :=
  Pi.single (edgeLab' u v c d) (1 : K)

lemma edgeTensor_t_eq' {K : Type u} [Field K] {k M : ℕ} (u v : Fin k) (huv : u ≠ v) :
    (edgeTensor K u v M).t = ∑ c : Fin M, tprod K (eEdge' (K := K) u v c) := by
  classical
  dsimp only [edgeTensor, wt]
  let emb : Fin M ↪ ((i : Fin k) → (j : Fin k) → Fin (edgeDim u v M i j)) :=
    ⟨edgeLab' u v, fun c₁ c₂ h => by
      have hval := congrArg Fin.val (congrFun (congrFun h u) v)
      dsimp [edgeLab'] at hval
      rw [dif_pos ⟨rfl, rfl⟩, dif_pos ⟨rfl, rfl⟩] at hval
      exact Fin.ext hval⟩
  have hfilt : Finset.univ.filter
      (fun lab : (i : Fin k) → (j : Fin k) → Fin (edgeDim u v M i j) => IsSymmLabel lab) =
      Finset.univ.map emb := by
    ext lab
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro hsymm
      let c : Fin M := Fin.cast (by simp [edgeDim, huv]) (lab u v)
      refine ⟨c, ?_⟩
      funext i j
      ext
      by_cases h1 : i = u ∧ j = v
      · have hlhs : (emb c i j).1 = c.1 := by
          change (edgeLab' u v c i j).1 = c.1; dsimp only [edgeLab']; rw [dif_pos h1]; rfl
        have hrhs : (lab i j).1 = (lab u v).1 := by cases h1.1; cases h1.2; rfl
        rw [hlhs, hrhs]; rfl
      · by_cases h2 : i = v ∧ j = u
        · have hlhs : (emb c i j).1 = c.1 := by
            change (edgeLab' u v c i j).1 = c.1; dsimp only [edgeLab']; rw [dif_neg h1, dif_pos h2]; rfl
          have hrhs : (lab i j).1 = (lab v u).1 := by cases h2.1; cases h2.2; rfl
          rw [hlhs, hrhs, ← hsymm u v]; rfl
        · have hdim : edgeDim u v M i j = 1 := by simp [edgeDim, h1, h2]
          have hA := (emb c i j).2
          have hB := (lab i j).2
          omega
    · rintro ⟨c, rfl⟩
      exact edgeLab'_isSymm u v c
  rw [hfilt, Finset.sum_map]
  rfl

lemma edgeTensor_le_diagObj {K : Type u} [Field K] {k M : ℕ}
    (u v : Fin k) (huv : u ≠ v) :
    TensorObj.Restrict (edgeTensor K u v M) (TensorObj.diagObj K k M) := by
  let f : ∀ d : Fin k, (TensorObj.diagObj K k M).V d →ₗ[K] (edgeTensor K u v M).V d := fun d =>
    { toFun := fun vD => ∑ c : Fin M, vD c • eEdge' u v c d
      map_add' := fun x y => by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun c _ => ?_
        change (x c + y c) • eEdge' u v c d = _
        rw [add_smul]
      map_smul' := fun α x => by
        change (∑ c : Fin M, (α * x c) • eEdge' u v c d) = α • ∑ c : Fin M, x c • eEdge' u v c d
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [smul_smul] }
  refine ⟨f, ?_⟩
  have htDiag : (TensorObj.diagObj K k M).t =
      ∑ c : Fin M, tprod K (s := (TensorObj.diagObj K k M).V) (fun _ => Pi.single c (1 : K)) := rfl
  change PiTensorProduct.map f (TensorObj.diagObj K k M).t = (edgeTensor K u v M).t
  rw [htDiag, edgeTensor_t_eq' u v huv, lm_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  erw [PiTensorProduct.map_tprod]
  congr 1; funext d
  dsimp only [f, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single c]
  · rw [Pi.single_eq_same, one_smul]
  · intro c' _ hc'; rw [Pi.single_eq_of_ne hc', zero_smul]
  · intro hc; exact absurd (Finset.mem_univ c) hc

lemma edgeTensor_one_equiv {K : Type u} [Field K] {k : ℕ}
    (u v : Fin k) (huv : u ≠ v) :
    TensorQ.toQ (edgeTensor K u v 1) = (1 : TensorQ K k) := by
  apply Quotient.sound
  constructor
  · let f₁ : ∀ d : Fin k, TensorObj.oneObj.V d →ₗ[K] (edgeTensor K u v 1).V d := fun d =>
      { toFun := fun (α : K) => α • eEdge' u v 0 d
        map_add' := fun (x y : K) => add_smul x y _
        map_smul' := fun (c x : K) => by
          change (c * x) • eEdge' u v 0 d = c • (x • eEdge' u v 0 d)
          rw [smul_smul] }
    refine ⟨f₁, ?_⟩
    have htOne : (TensorObj.oneObj : TensorObj K k).t =
        tprod K (s := TensorObj.oneObj.V) (fun _ => (1 : K)) := rfl
    change PiTensorProduct.map f₁ (TensorObj.oneObj : TensorObj K k).t = (edgeTensor K u v 1).t
    rw [htOne, edgeTensor_t_eq' u v huv, Fin.sum_univ_one]
    erw [PiTensorProduct.map_tprod]
    congr 1; funext d
    change (1 : K) • eEdge' (K := K) (M := 1) u v (0 : Fin 1) d =
      eEdge' (K := K) (M := 1) u v (0 : Fin 1) d
    rw [one_smul]
  · let f₂ : ∀ d : Fin k, (edgeTensor K u v 1).V d →ₗ[K] TensorObj.oneObj.V d := fun d =>
      { toFun := fun x => (x (edgeLab' u v 0 d) : K)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    refine ⟨f₂, ?_⟩
    change PiTensorProduct.map f₂ (edgeTensor K u v 1).t = tprod K (fun _ => (1 : K))
    rw [edgeTensor_t_eq' u v huv, Fin.sum_univ_one, PiTensorProduct.map_tprod]
    congr 1; funext d
    change (Pi.single (edgeLab' u v 0 d) (1 : K) :
        ((j : Fin k) → Fin (edgeDim u v 1 d j)) → K) (edgeLab' u v 0 d) = 1
    rw [Pi.single_eq_same]

def edgeCoordEquivJ {k a b : ℕ} (u v d j : Fin k) :
    (Fin (edgeDim u v a d j) × Fin (edgeDim u v b d j)) ≃ Fin (edgeDim u v (a * b) d j) :=
  if h : (d = u ∧ j = v) ∨ (d = v ∧ j = u) then
    have ha : edgeDim u v a d j = a := by dsimp [edgeDim]; rw [if_pos h]
    have hb : edgeDim u v b d j = b := by dsimp [edgeDim]; rw [if_pos h]
    have hab : edgeDim u v (a * b) d j = a * b := by dsimp [edgeDim]; rw [if_pos h]
    (Equiv.prodCongr (finCongr ha) (finCongr hb)).trans
      ((finProdFinEquiv (m := a) (n := b)).trans (finCongr hab).symm)
  else
    have ha : edgeDim u v a d j = 1 := by dsimp [edgeDim]; rw [if_neg h]
    have hb : edgeDim u v b d j = 1 := by dsimp [edgeDim]; rw [if_neg h]
    have hab : edgeDim u v (a * b) d j = 1 := by dsimp [edgeDim]; rw [if_neg h]
    { toFun := fun _ => Fin.cast hab.symm 0
      invFun := fun _ => (Fin.cast ha.symm 0, Fin.cast hb.symm 0)
      left_inv := fun ⟨x, y⟩ => by
        have hx := x.2; have hy := y.2
        ext <;> simp <;> omega
      right_inv := fun z => by
        have hz := z.2
        ext; simp; omega }

def edgeCoordEquiv {k a b : ℕ} (u v d : Fin k) :
    (((j : Fin k) → Fin (edgeDim u v a d j)) × ((j : Fin k) → Fin (edgeDim u v b d j))) ≃
      ((j : Fin k) → Fin (edgeDim u v (a * b) d j)) where
  toFun p j := edgeCoordEquivJ u v d j (p.1 j, p.2 j)
  invFun q :=
    (fun j => ((edgeCoordEquivJ u v d j).symm (q j)).1,
     fun j => ((edgeCoordEquivJ u v d j).symm (q j)).2)
  left_inv p := by ext j <;> simp
  right_inv q := by funext j; simp

lemma edgeCoordEquiv_edgeLab {k a b : ℕ} (u v d : Fin k)
    (c₁ : Fin a) (c₂ : Fin b) :
    edgeCoordEquiv u v d (edgeLab' u v c₁ d, edgeLab' u v c₂ d) =
      edgeLab' u v (finProdFinEquiv (c₁, c₂)) d := by
  funext j; ext
  change (edgeCoordEquivJ u v d j (edgeLab' u v c₁ d j, edgeLab' u v c₂ d j)).1 =
    (edgeLab' u v (finProdFinEquiv (c₁, c₂)) d j).1
  dsimp only [edgeCoordEquivJ]
  split_ifs with h
  · have hval : ∀ {m : ℕ} (c : Fin m), (edgeLab' u v c d j).1 = c.1 := fun {m} c => by
      dsimp only [edgeLab']
      rcases h with h1 | h2
      · rw [dif_pos h1]; rfl
      · by_cases h1 : d = u ∧ j = v
        · rw [dif_pos h1]; rfl
        · rw [dif_neg h1, dif_pos h2]; rfl
    have hlhs :
        (((Equiv.prodCongr (finCongr (by dsimp [edgeDim]; rw [if_pos h] : edgeDim u v a d j = a))
            (finCongr (by dsimp [edgeDim]; rw [if_pos h] : edgeDim u v b d j = b))).trans
          ((finProdFinEquiv (m := a) (n := b)).trans
            (finCongr (by dsimp [edgeDim]; rw [if_pos h] : edgeDim u v (a * b) d j = a * b)).symm))
          (edgeLab' u v c₁ d j, edgeLab' u v c₂ d j)).1 =
        (finProdFinEquiv (c₁, c₂)).1 := by
      simp only [Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply, finCongr_symm,
        finCongr_apply, Fin.val_cast]
      refine congrArg (fun p => (finProdFinEquiv (m := a) (n := b) p).1) ?_
      ext <;> simp [hval]
    rw [hlhs, hval]
  · have hdim : edgeDim u v (a * b) d j = 1 := by dsimp [edgeDim]; rw [if_neg h]
    have hR := (edgeLab' u v (finProdFinEquiv (c₁, c₂)) d j).2
    simp only [Equiv.coe_fn_mk, Fin.val_cast, Fin.val_zero]
    omega

lemma interchange_tprod' {K : Type u} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V W : ι → Type u} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)]
    (v : ∀ i, V i) (w : ∀ i, W i) :
    interchange (tprod K v) (tprod K w) = tprod K (fun i => v i ⊗ₜ[K] w i) :=
  _root_.interchange_tprod' v w

noncomputable def edgeBasisVec {K : Type u} [Field K] {k M : ℕ}
    (u v d : Fin k) (x : (j : Fin k) → Fin (edgeDim u v M d j)) :
    (edgeTensor K u v M).V d :=
  Pi.single x (1 : K)

lemma edgeTensor_mul_equiv {K : Type u} [Field K] {k a b : ℕ}
    (u v : Fin k) (huv : u ≠ v) :
    TensorQ.toQ (edgeTensor K u v (a * b)) =
      TensorQ.toQ (edgeTensor K u v a) * TensorQ.toQ (edgeTensor K u v b) := by
  rw [← TensorQ.toQ_kron]
  apply Quotient.sound
  have heEdge_apply : ∀ {M : ℕ} (c : Fin M) (d : Fin k)
      (x : (j : Fin k) → Fin (edgeDim u v M d j)),
      eEdge' (K := K) u v c d x = if x = edgeLab' u v c d then 1 else 0 := fun {M} c d x => by
    change (Pi.single (edgeLab' u v c d) (1 : K) :
        ((j : Fin k) → Fin (edgeDim u v M d j)) → K) x = _
    rw [Pi.single_apply]
  have hsum_inter :
      interchange (∑ c₁ : Fin a, tprod K (eEdge' (K := K) u v c₁))
          (∑ c₂ : Fin b, tprod K (eEdge' (K := K) u v c₂)) =
        ∑ p : Fin a × Fin b,
          interchange (tprod K (eEdge' (K := K) u v p.1)) (tprod K (eEdge' (K := K) u v p.2)) := by
    conv_lhs => arg 1; rw [lm_sum]
    rw [LinearMap.sum_apply]
    simp_rw [lm_sum]
    exact (Fintype.sum_prod_type' _).symm
  constructor
  · let f : ∀ d : Fin k,
        ((edgeTensor K u v a).V d ⊗[K] (edgeTensor K u v b).V d) →ₗ[K]
          (edgeTensor K u v (a * b)).V d := fun d =>
      TensorProduct.lift
        { toFun := fun (g₁ : ((j : Fin k) → Fin (edgeDim u v a d j)) → K) =>
            { toFun := fun (g₂ : ((j : Fin k) → Fin (edgeDim u v b d j)) → K) y =>
                let p := (edgeCoordEquiv u v d).symm y
                g₁ p.1 * g₂ p.2
              map_add' := fun x y => by
                funext z; dsimp only; exact mul_add _ _ _
              map_smul' := fun c x => by
                funext z; dsimp only; exact (mul_left_comm c _ _).symm }
          map_add' := fun x y => by
            apply LinearMap.ext; intro g₂; funext z; dsimp only; exact add_mul _ _ _
          map_smul' := fun c x => by
            apply LinearMap.ext; intro g₂; funext z; dsimp only; exact mul_assoc _ _ _ }
    refine ⟨f, ?_⟩
    have hf_tmul : ∀ (d : Fin k) (c₁ : Fin a) (c₂ : Fin b),
        f d (eEdge' u v c₁ d ⊗ₜ[K] eEdge' u v c₂ d) =
          eEdge' u v (finProdFinEquiv (c₁, c₂)) d := fun d c₁ c₂ => by
      funext y
      change (eEdge' (K := K) u v c₁ d ((edgeCoordEquiv u v d).symm y).1) *
          (eEdge' (K := K) u v c₂ d ((edgeCoordEquiv u v d).symm y).2) =
        eEdge' (K := K) u v (finProdFinEquiv (c₁, c₂)) d y
      rw [heEdge_apply, heEdge_apply, heEdge_apply, ← edgeCoordEquiv_edgeLab u v d c₁ c₂]
      by_cases hy : y = edgeCoordEquiv u v d (edgeLab' u v c₁ d, edgeLab' u v c₂ d)
      · subst hy; rw [Equiv.symm_apply_apply]; simp
      · have hne : (edgeCoordEquiv u v d).symm y ≠ (edgeLab' u v c₁ d, edgeLab' u v c₂ d) :=
          fun h => hy ((Equiv.symm_apply_eq _).mp h)
        rw [if_neg hy]
        by_cases h1 : ((edgeCoordEquiv u v d).symm y).1 = edgeLab' u v c₁ d
        · have h2 : ((edgeCoordEquiv u v d).symm y).2 ≠ edgeLab' u v c₂ d :=
            fun h => hne (Prod.ext h1 h)
          simp [h2]
        · simp [h1]
    change PiTensorProduct.map f (interchange (edgeTensor K u v a).t (edgeTensor K u v b).t) =
      (edgeTensor K u v (a * b)).t
    rw [edgeTensor_t_eq' u v huv, edgeTensor_t_eq' u v huv, edgeTensor_t_eq' u v huv]
    rw [hsum_inter, lm_sum]
    refine Fintype.sum_equiv finProdFinEquiv _ _ fun p => ?_
    rw [interchange_tprod', PiTensorProduct.map_tprod]
    congr 1; funext d; exact hf_tmul d p.1 p.2
  · let g : ∀ d : Fin k,
        (edgeTensor K u v (a * b)).V d →ₗ[K]
          ((edgeTensor K u v a).V d ⊗[K] (edgeTensor K u v b).V d) := fun d =>
      { toFun := fun (h : ((j : Fin k) → Fin (edgeDim u v (a * b) d j)) → K) =>
          ∑ y : ((j : Fin k) → Fin (edgeDim u v (a * b) d j)),
            h y • (edgeBasisVec (K := K) u v d ((edgeCoordEquiv u v d).symm y).1 ⊗ₜ[K]
                   edgeBasisVec (K := K) u v d ((edgeCoordEquiv u v d).symm y).2)
        map_add' := fun (x₁ x₂ : ((j : Fin k) → Fin (edgeDim u v (a * b) d j)) → K) => by
          change (∑ y, (x₁ y + x₂ y) • _) = (∑ y, x₁ y • _) + ∑ y, x₂ y • _
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [add_smul]
        map_smul' := fun c (h : ((j : Fin k) → Fin (edgeDim u v (a * b) d j)) → K) => by
          change (∑ y, (c * h y) • _) = c • ∑ y, h y • _
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [smul_smul] }
    refine ⟨g, ?_⟩
    have hg_single : ∀ (d : Fin k) (c₁ : Fin a) (c₂ : Fin b),
        g d (eEdge' u v (finProdFinEquiv (c₁, c₂)) d) =
          eEdge' u v c₁ d ⊗ₜ[K] eEdge' u v c₂ d := fun d c₁ c₂ => by
      change ∑ y : ((j : Fin k) → Fin (edgeDim u v (a * b) d j)),
        eEdge' (K := K) u v (finProdFinEquiv (c₁, c₂)) d y •
          (edgeBasisVec (K := K) u v d ((edgeCoordEquiv u v d).symm y).1 ⊗ₜ[K]
           edgeBasisVec (K := K) u v d ((edgeCoordEquiv u v d).symm y).2) =
        eEdge' u v c₁ d ⊗ₜ[K] eEdge' u v c₂ d
      have hlab := edgeCoordEquiv_edgeLab u v d c₁ c₂
      rw [Finset.sum_eq_single (edgeCoordEquiv u v d (edgeLab' u v c₁ d, edgeLab' u v c₂ d))]
      · rw [heEdge_apply, ← hlab, if_pos rfl, one_smul, Equiv.symm_apply_apply]
        rfl
      · intro y _ hy
        rw [heEdge_apply, ← hlab, if_neg hy, zero_smul]
      · intro hy; exact absurd (Finset.mem_univ _) hy
    change PiTensorProduct.map g (edgeTensor K u v (a * b)).t =
      interchange (edgeTensor K u v a).t (edgeTensor K u v b).t
    rw [edgeTensor_t_eq' u v huv, edgeTensor_t_eq' u v huv, edgeTensor_t_eq' u v huv]
    rw [lm_sum, hsum_inter]
    refine (Fintype.sum_equiv finProdFinEquiv _ _ fun p => ?_).symm
    rw [interchange_tprod', PiTensorProduct.map_tprod]
    congr 1; funext d; exact (hg_single d p.1 p.2).symm

lemma edgeTensor_mono {K : Type u} [Field K] {k a b : ℕ}
    (u v : Fin k) (huv : u ≠ v) (hab : a ≤ b) :
    TensorObj.Restrict (edgeTensor K u v a) (edgeTensor K u v b) := by
  let emb : ∀ d : Fin k,
      ((j : Fin k) → Fin (edgeDim u v a d j)) →
        ((j : Fin k) → Fin (edgeDim u v b d j)) := fun d p j =>
    if h1 : d = u ∧ j = v then ⟨(p j).1, by
      have ha : edgeDim u v a d j = a := by dsimp [edgeDim]; rw [if_pos (.inl h1)]
      have hb : edgeDim u v b d j = b := by dsimp [edgeDim]; rw [if_pos (.inl h1)]
      have hp : (p j).1 < a := Nat.lt_of_lt_of_eq (p j).2 ha
      omega⟩
    else if h2 : d = v ∧ j = u then ⟨(p j).1, by
      have ha : edgeDim u v a d j = a := by dsimp [edgeDim]; rw [if_pos (.inr h2)]
      have hb : edgeDim u v b d j = b := by dsimp [edgeDim]; rw [if_pos (.inr h2)]
      have hp : (p j).1 < a := Nat.lt_of_lt_of_eq (p j).2 ha
      omega⟩
    else ⟨0, by dsimp only [edgeDim]; rw [if_neg (not_or.mpr ⟨h1, h2⟩)]; exact Nat.one_pos⟩
  have hemb_inj : ∀ d, Function.Injective (emb d) := fun d p₁ p₂ h => by
    funext j; ext
    have hj := congrArg Fin.val (congrFun h j)
    dsimp only [emb] at hj
    by_cases h1 : d = u ∧ j = v
    · rw [dif_pos h1, dif_pos h1] at hj; exact hj
    · by_cases h2 : d = v ∧ j = u
      · rw [dif_neg h1, dif_pos h2, dif_neg h1, dif_pos h2] at hj; exact hj
      · have hdim : edgeDim u v a d j = 1 := by dsimp only [edgeDim]; rw [if_neg (not_or.mpr ⟨h1, h2⟩)]
        have ha1 := (p₁ j).2; have ha2 := (p₂ j).2; omega
  have hemb_lab : ∀ (d : Fin k) (c : Fin a),
      emb d (edgeLab' u v c d) = edgeLab' u v ⟨c.1, lt_of_lt_of_le c.2 hab⟩ d := fun d c => by
    funext j; ext
    dsimp [emb, edgeLab']
    split_ifs <;> rfl
  let f : ∀ d : Fin k, (edgeTensor K u v b).V d →ₗ[K] (edgeTensor K u v a).V d := fun d =>
    { toFun := fun g p => g (emb d p)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨f, ?_⟩
  rw [edgeTensor_t_eq' u v huv, edgeTensor_t_eq' u v huv, lm_sum]
  let incl : Fin a ↪ Fin b := ⟨fun c => ⟨c.1, lt_of_lt_of_le c.2 hab⟩,
    fun c₁ c₂ h => Fin.ext (congrArg (Fin.val : Fin b → ℕ) h)⟩
  rw [← Finset.sum_subset (s₁ := Finset.univ.map incl) (Finset.subset_univ _)]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [PiTensorProduct.map_tprod]
    congr 1; funext d; funext p
    change (Pi.single (edgeLab' u v ⟨c.1, lt_of_lt_of_le c.2 hab⟩ d) (1 : K) :
        ((j : Fin k) → Fin (edgeDim u v b d j)) → K) (emb d p) =
      (Pi.single (edgeLab' u v c d) (1 : K) :
        ((j : Fin k) → Fin (edgeDim u v a d j)) → K) p
    rw [← hemb_lab d c, Pi.single_apply, Pi.single_apply]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (hemb_inj d h1) h2
    · exact absurd (congrArg (emb d) h2) h1
    · rfl
  · intro c _ hnot
    have hc_not : ∀ c' : Fin a, c'.1 ≠ c.1 := fun c' h => hnot <|
      Finset.mem_map.mpr ⟨c', Finset.mem_univ _, Fin.ext h⟩
    have hkill : f u (eEdge' u v c u) = 0 := by
      funext p
      change (Pi.single (edgeLab' u v c u) (1 : K) :
          ((j : Fin k) → Fin (edgeDim u v b u j)) → K) (emb u p) = 0
      rw [Pi.single_eq_of_ne]
      intro h
      have hv := congrArg Fin.val (congrFun h v)
      dsimp [emb, edgeLab'] at hv
      rw [dif_pos ⟨rfl, rfl⟩, dif_pos ⟨rfl, rfl⟩] at hv
      exact hc_not ⟨(p v).1, by
        have ha : edgeDim u v a u v = a := by dsimp [edgeDim]; rw [if_pos (.inl ⟨rfl, rfl⟩)]
        exact Nat.lt_of_lt_of_eq (p v).2 ha⟩ hv
    rw [PiTensorProduct.map_tprod]
    exact (PiTensorProduct.tprod K).map_coord_zero u hkill

lemma specWeight_bounds {K : Type u} [Field K] {k : ℕ} (hk : 1 < k)
    (φ : Spec K k hk) {u v : Fin k} (huv : u ≠ v) :
    0 ≤ specWeight φ u v ∧ specWeight φ u v ≤ 1 := by
  dsimp only [specWeight]
  rw [if_neg huv]
  have h1 : TensorQ.le (1 : TensorQ K k) (TensorQ.toQ (edgeTensor K u v 2)) := by
    rw [← edgeTensor_one_equiv (K := K) u v huv, TensorQ.le_toQ]
    exact edgeTensor_mono u v huv (by omega)
  have h2 : TensorQ.le (TensorQ.toQ (edgeTensor K u v 2)) (2 : TensorQ K k) := by
    change TensorQ.le (TensorQ.toQ (edgeTensor K u v 2)) ((2 : ℕ) : TensorQ K k)
    rw [TensorQ.natCast_eq, TensorQ.le_toQ]
    exact edgeTensor_le_diagObj u v huv
  have hφ1 : (1 : ℝ) ≤ φ (TensorQ.toQ (edgeTensor K u v 2)) := by
    have hm := φ.monotone' h1
    change φ (1 : TensorQ K k) ≤ φ (TensorQ.toQ (edgeTensor K u v 2)) at hm
    rwa [map_one] at hm
  have hφ2 : φ (TensorQ.toQ (edgeTensor K u v 2)) ≤ 2 := by
    have hm := φ.monotone' h2
    change φ (TensorQ.toQ (edgeTensor K u v 2)) ≤ φ ((2 : ℕ) : TensorQ K k) at hm
    rwa [map_natCast] at hm
  constructor
  · exact Real.logb_nonneg (by norm_num) hφ1
  · rw [Real.logb_le_iff_le_rpow (by norm_num) (by linarith)]
    simpa using hφ2

lemma spec_edgeTensor_pow {K : Type u} [Field K] {k : ℕ} (hk : 1 < k)
    (φ : Spec K k hk) {u v : Fin k} (huv : u ≠ v) {q : ℕ} (hq : 0 < q) :
    φ (TensorQ.toQ (edgeTensor K u v q)) = (q : ℝ) ^ specWeight φ u v := by
  set p_wt := specWeight φ u v
  have hp_def : (2 : ℝ) ^ p_wt = φ (TensorQ.toQ (edgeTensor K u v 2)) := by
    dsimp [p_wt, specWeight]
    rw [if_neg huv]
    have h1 : TensorQ.le (1 : TensorQ K k) (TensorQ.toQ (edgeTensor K u v 2)) := by
      rw [← edgeTensor_one_equiv (K := K) u v huv, TensorQ.le_toQ]
      exact edgeTensor_mono u v huv (by omega)
    have hφ1 : (0 : ℝ) < φ (TensorQ.toQ (edgeTensor K u v 2)) := by
      have hm := φ.monotone' h1
      change φ (1 : TensorQ K k) ≤ φ (TensorQ.toQ (edgeTensor K u v 2)) at hm
      rw [map_one] at hm
      linarith
    exact Real.rpow_logb (by norm_num) (by norm_num) hφ1
  have h_pow_edge : ∀ (a r : ℕ),
      TensorQ.toQ (edgeTensor K u v (a ^ r)) = (TensorQ.toQ (edgeTensor K u v a)) ^ r := by
    intro a r
    induction r with
    | zero => rw [pow_zero, pow_zero, edgeTensor_one_equiv u v huv]
    | succ r ih => rw [pow_succ, edgeTensor_mul_equiv u v huv, ih, pow_succ]
  have hp_pow : ∀ n : ℕ, ((2 : ℝ) ^ p_wt) ^ n = ((2 : ℝ) ^ n) ^ p_wt := fun n => by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ p_wt) n, ← Real.rpow_mul zero_le_two,
      mul_comm p_wt (n : ℝ), Real.rpow_mul zero_le_two, Real.rpow_natCast]
  have hφ_pow_lo : ∀ r : ℕ, 1 ≤ r →
      ((q : ℝ) ^ r / 2) ^ p_wt ≤ (φ (TensorQ.toQ (edgeTensor K u v q))) ^ r := by
    intro r _
    set m := Nat.log 2 (q ^ r)
    have hqr_pos : 0 < q ^ r := Nat.pow_pos hq
    have hm_le : 2 ^ m ≤ q ^ r := Nat.pow_log_le_self 2 hqr_pos.ne'
    have hlt_m : q ^ r < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by omega) (q ^ r)
    have h2m_le : TensorQ.le (TensorQ.toQ (edgeTensor K u v (2 ^ m)))
        (TensorQ.toQ (edgeTensor K u v (q ^ r))) := by
      rw [TensorQ.le_toQ]; exact edgeTensor_mono u v huv hm_le
    have hφm := φ.monotone' h2m_le
    change φ (TensorQ.toQ (edgeTensor K u v (2 ^ m))) ≤ φ (TensorQ.toQ (edgeTensor K u v (q ^ r))) at hφm
    rw [h_pow_edge 2 m, h_pow_edge q r, map_pow, map_pow, ← hp_def, hp_pow] at hφm
    have hp_nn : 0 ≤ p_wt := (specWeight_bounds hk φ huv).1
    have hdiv_le : (q : ℝ) ^ r / 2 ≤ (2 : ℝ) ^ m := by
      have h1 : ((q ^ r : ℕ) : ℝ) ≤ (2 ^ (m + 1) : ℕ) := by exact_mod_cast hlt_m.le
      push_cast at h1
      rw [pow_succ] at h1
      linarith only [h1]
    have hqr_nn : (0 : ℝ) ≤ (q : ℝ) ^ r := pow_nonneg (Nat.cast_nonneg _) _
    exact (Real.rpow_le_rpow (div_nonneg hqr_nn zero_le_two) hdiv_le hp_nn).trans hφm
  have hφ_pow_hi : ∀ r : ℕ, 1 ≤ r →
      (φ (TensorQ.toQ (edgeTensor K u v q))) ^ r ≤ (2 * (q : ℝ) ^ r) ^ p_wt := by
    intro r _
    set m := Nat.log 2 (q ^ r)
    have hqr_pos : 0 < q ^ r := Nat.pow_pos hq
    have hm_le : 2 ^ m ≤ q ^ r := Nat.pow_log_le_self 2 hqr_pos.ne'
    have hlt_m : q ^ r < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by omega) (q ^ r)
    have h2m_ge : TensorQ.le (TensorQ.toQ (edgeTensor K u v (q ^ r)))
        (TensorQ.toQ (edgeTensor K u v (2 ^ (m + 1)))) := by
      rw [TensorQ.le_toQ]; exact edgeTensor_mono u v huv hlt_m.le
    have hφm := φ.monotone' h2m_ge
    change φ (TensorQ.toQ (edgeTensor K u v (q ^ r))) ≤ φ (TensorQ.toQ (edgeTensor K u v (2 ^ (m + 1)))) at hφm
    rw [h_pow_edge q r, h_pow_edge 2 (m + 1), map_pow, map_pow, ← hp_def, hp_pow] at hφm
    have hp_nn : 0 ≤ p_wt := (specWeight_bounds hk φ huv).1
    have hle_mul : ((2 : ℝ) ^ (m + 1)) ≤ 2 * (q : ℝ) ^ r := by
      have h1 : ((2 ^ m : ℕ) : ℝ) ≤ ((q ^ r : ℕ) : ℝ) := by exact_mod_cast hm_le
      push_cast at h1
      rw [pow_succ]
      linarith only [h1]
    exact hφm.trans (Real.rpow_le_rpow (pow_nonneg zero_le_two _) hle_mul hp_nn)
  have hφ_nn : 0 ≤ φ (TensorQ.toQ (edgeTensor K u v q)) := MME.AsymptoticSpectrumPoint.nonneg φ _
  have hqR_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hp_nn : 0 ≤ p_wt := (specWeight_bounds hk φ huv).1
  have hr_lo : ∀ r : ℕ, 1 ≤ r →
      ((2 : ℝ)⁻¹) ^ (p_wt / (r : ℝ)) * (q : ℝ) ^ p_wt ≤ φ (TensorQ.toQ (edgeTensor K u v q)) := by
    intro r hr
    have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
    have hqr_nn : (0 : ℝ) ≤ (q : ℝ) ^ r := pow_nonneg hqR_pos.le _
    have h2inv_nn : (0 : ℝ) ≤ (2 : ℝ)⁻¹ := inv_nonneg.mpr zero_le_two
    have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg (div_nonneg hqr_nn zero_le_two) _)
      (hφ_pow_lo r hr) (inv_nonneg.mpr hrpos.le)
    rw [← Real.rpow_natCast (φ _), ← Real.rpow_mul hφ_nn, mul_inv_cancel₀ hrpos.ne',
      Real.rpow_one] at hrpow
    have h1 : (((q : ℝ) ^ r / 2) ^ p_wt) ^ (r : ℝ)⁻¹ =
        ((2 : ℝ)⁻¹) ^ (p_wt / (r : ℝ)) * (q : ℝ) ^ p_wt := by
      rw [div_eq_mul_inv ((q : ℝ) ^ r) 2, mul_comm ((q : ℝ) ^ r) (2 : ℝ)⁻¹,
        Real.mul_rpow h2inv_nn hqr_nn,
        Real.mul_rpow (Real.rpow_nonneg h2inv_nn _) (Real.rpow_nonneg hqr_nn _),
        ← Real.rpow_mul h2inv_nn, ← Real.rpow_mul hqr_nn,
        ← Real.rpow_natCast (q : ℝ) r, ← Real.rpow_mul hqR_pos.le]
      congr 1; field_simp
    rw [h1] at hrpow
    exact hrpow
  have hr_hi : ∀ r : ℕ, 1 ≤ r →
      φ (TensorQ.toQ (edgeTensor K u v q)) ≤ (2 : ℝ) ^ (p_wt / (r : ℝ)) * (q : ℝ) ^ p_wt := by
    intro r hr
    have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
    have hrpow := Real.rpow_le_rpow (pow_nonneg hφ_nn r) (hφ_pow_hi r hr) (inv_nonneg.mpr hrpos.le)
    rw [← Real.rpow_natCast (φ _), ← Real.rpow_mul hφ_nn, mul_inv_cancel₀ hrpos.ne',
      Real.rpow_one] at hrpow
    have hqr_nn : (0 : ℝ) ≤ (q : ℝ) ^ r := pow_nonneg hqR_pos.le _
    have h1 : ((2 * (q : ℝ) ^ r) ^ p_wt) ^ (r : ℝ)⁻¹ =
        (2 : ℝ) ^ (p_wt / (r : ℝ)) * (q : ℝ) ^ p_wt := by
      rw [Real.mul_rpow zero_le_two hqr_nn,
        Real.mul_rpow (Real.rpow_nonneg zero_le_two _) (Real.rpow_nonneg hqr_nn _),
        ← Real.rpow_mul zero_le_two, ← Real.rpow_mul hqr_nn,
        ← Real.rpow_natCast (q : ℝ) r, ← Real.rpow_mul hqR_pos.le]
      congr 1
      congr 1; field_simp
    rw [h1] at hrpow
    exact hrpow
  have ht_lo : Tendsto (fun r : ℕ => ((2 : ℝ)⁻¹) ^ (p_wt / (r : ℝ)) * (q : ℝ) ^ p_wt)
      atTop (nhds ((q : ℝ) ^ p_wt)) := by
    have h0 : Tendsto (fun r : ℕ => p_wt / (r : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h1 := ((Real.continuousAt_const_rpow (by norm_num : (2 : ℝ)⁻¹ ≠ 0)).tendsto.comp h0).mul
      (tendsto_const_nhds (x := (q : ℝ) ^ p_wt))
    rwa [Real.rpow_zero, one_mul] at h1
  have ht_hi : Tendsto (fun r : ℕ => (2 : ℝ) ^ (p_wt / (r : ℝ)) * (q : ℝ) ^ p_wt)
      atTop (nhds ((q : ℝ) ^ p_wt)) := by
    have h0 : Tendsto (fun r : ℕ => p_wt / (r : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h1 := ((Real.continuousAt_const_rpow (by norm_num : (2 : ℝ) ≠ 0)).tendsto.comp h0).mul
      (tendsto_const_nhds (x := (q : ℝ) ^ p_wt))
    rwa [Real.rpow_zero, one_mul] at h1
  exact le_antisymm
    (ge_of_tendsto ht_hi (eventually_atTop.mpr ⟨1, hr_hi⟩))
    (le_of_tendsto ht_lo (eventually_atTop.mpr ⟨1, hr_lo⟩))

/-! ### 3. `kronList`, `kronListT`, `kronMap`, and `IsAlignedPartialSum` on Word Powers -/

noncomputable def kronList {K : Type u} [Field K] {k : ℕ} :
    ∀ {N : ℕ} (_T : Fin N → TensorObj K k), TensorObj K k
  | 0, _ => TensorObj.oneObj
  | 1, T => T 0
  | _ + 2, T => TensorObj.kron (T 0) (kronList (fun r => T r.succ))

lemma toQ_kronList {K : Type u} [Field K] {k : ℕ} :
    ∀ {N : ℕ} (T : Fin N → TensorObj K k),
      TensorQ.toQ (kronList T) = ∏ r : Fin N, TensorQ.toQ (T r)
  | 0, _ => by simp [kronList]
  | 1, T => by simp [kronList]
  | _ + 2, T => by
    dsimp only [kronList]
    rw [TensorQ.toQ_kron, toQ_kronList (fun r => T r.succ)]
    exact (Fin.prod_univ_succ (fun r => TensorQ.toQ (T r))).symm

noncomputable def kronListT {K : Type u} [Field K] {k : ℕ} :
    ∀ {N : ℕ} (T : Fin N → TensorObj K k),
      (∀ r : Fin N, PiTensorProduct K (T r).V) → PiTensorProduct K (kronList T).V
  | 0, _, _ => TensorObj.oneObj.t
  | 1, _, ts => ts 0
  | _ + 2, T, ts => interchange (ts 0) (kronListT (fun r => T r.succ) (fun r => ts r.succ))

lemma kronList_t_eq {K : Type u} [Field K] {k : ℕ} :
    ∀ {N : ℕ} (T : Fin N → TensorObj K k),
      (kronList T).t = kronListT T (fun r => (T r).t)
  | 0, _ => rfl
  | 1, _ => rfl
  | _ + 2, T => by
    dsimp only [kronList, TensorObj.kron, kronListT]
    rw [kronList_t_eq (fun r => T r.succ)]

lemma kronListT_sum {K : Type u} [Field K] {k : ℕ} :
    ∀ {N : ℕ} (T : Fin N → TensorObj K k) {ι : Fin N → Type*} [∀ r, Fintype (ι r)]
      (ts : ∀ r : Fin N, ι r → PiTensorProduct K (T r).V),
      kronListT T (fun r => ∑ i : ι r, ts r i) =
        ∑ f : (∀ r : Fin N, ι r), kronListT T (fun r => ts r (f r))
  | 0, _, _, _, _ => by
    simp only [kronListT]
    symm; exact Finset.sum_singleton _ _
  | 1, _, ι, _, ts => by
    simp only [kronListT]
    let e : (∀ r : Fin 1, ι r) ≃ ι 0 := ⟨fun f => f 0, fun x r => by obtain rfl := Fin.eq_zero r; exact x,
      fun f => funext fun r => by obtain rfl := Fin.eq_zero r; rfl, fun _ => rfl⟩
    exact (Fintype.sum_equiv e _ _ fun _ => rfl).symm
  | N + 2, T, ι, _, ts => by
    dsimp only [kronListT]
    rw [lm_sum, LinearMap.sum_apply]
    simp_rw [kronListT_sum (fun r => T r.succ), lm_sum]
    let e : (ι 0 × (∀ r : Fin (N + 1), ι r.succ)) ≃ (∀ r : Fin (N + 2), ι r) :=
      ⟨fun p => Fin.cons p.1 p.2, fun f => (f 0, fun r => f r.succ),
       fun ⟨a, b⟩ => Prod.ext rfl (funext fun r => by simp),
       fun f => funext fun r => Fin.cases rfl (fun _ => rfl) r⟩
    rw [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv e _ _ fun ⟨a, b⟩ => rfl

noncomputable def kronMap {K : Type u} [Field K] {k : ℕ} :
    ∀ {N : ℕ} {T₁ T₂ : Fin N → TensorObj K k}
      (_f : ∀ r : Fin N, ∀ d : Fin k, (T₁ r).V d →ₗ[K] (T₂ r).V d) (d : Fin k),
      (kronList T₁).V d →ₗ[K] (kronList T₂).V d
  | 0, _, _, _, _ => LinearMap.id
  | 1, _, _, f, d => f 0 d
  | _ + 2, _, _, f, d =>
    TensorProduct.map (f 0 d) (kronMap (fun r => f r.succ) d)

lemma kronMap_kronListT {K : Type u} [Field K] {k : ℕ} :
    ∀ {N : ℕ} {T₁ T₂ : Fin N → TensorObj K k}
      (f : ∀ r : Fin N, ∀ d : Fin k, (T₁ r).V d →ₗ[K] (T₂ r).V d)
      (ts : ∀ r : Fin N, PiTensorProduct K (T₁ r).V),
      PiTensorProduct.map (kronMap f) (kronListT T₁ ts) =
        kronListT T₂ (fun r => PiTensorProduct.map (f r) (ts r))
  | 0, _, _, _, _ => by
    change PiTensorProduct.map (fun _ => LinearMap.id) TensorObj.oneObj.t = TensorObj.oneObj.t
    rw [PiTensorProduct.map_id, LinearMap.id_apply]
  | 1, _, _, _, _ => rfl
  | _ + 2, T₁, T₂, f, ts => by
    dsimp only [kronListT]
    rw [show PiTensorProduct.map (kronMap f)
        (interchange (ts 0) (kronListT (fun r => T₁ r.succ) (fun r => ts r.succ))) =
      interchange (PiTensorProduct.map (f 0) (ts 0))
        (PiTensorProduct.map (kronMap (fun r => f r.succ))
          (kronListT (fun r => T₁ r.succ) (fun r => ts r.succ))) from
      _root_.map_interchange' (f 0) (kronMap (fun r => f r.succ)) (ts 0)
        (kronListT (fun r => T₁ r.succ) (fun r => ts r.succ)),
      kronMap_kronListT (fun r => f r.succ) (fun r => ts r.succ)]

lemma kronMap_bijective {K : Type u} [Field K] {k : ℕ} :
    ∀ {N : ℕ} {T₁ T₂ : Fin N → TensorObj K k}
      (f : ∀ r : Fin N, ∀ d : Fin k, (T₁ r).V d →ₗ[K] (T₂ r).V d)
      (d : Fin k) (_hf : ∀ r, Function.Bijective (f r d)),
      Function.Bijective (kronMap f d)
  | 0, _, _, _, _, _ => Function.bijective_id
  | 1, _, _, f, d, hf => hf 0
  | _ + 2, T₁, T₂, f, d, hf => by
    let e₁ : (T₁ 0).V d ≃ₗ[K] (T₂ 0).V d := LinearEquiv.ofBijective (f 0 d) (hf 0)
    let e₂ : (kronList (fun r => T₁ r.succ)).V d ≃ₗ[K] (kronList (fun r => T₂ r.succ)).V d :=
      LinearEquiv.ofBijective (kronMap (fun r => f r.succ) d)
        (kronMap_bijective (fun r => f r.succ) d (fun r => hf r.succ))
    have heq : kronMap f d = (TensorProduct.congr e₁ e₂).toLinearMap := by
      ext x; rfl
    rw [heq]
    exact (TensorProduct.congr e₁ e₂).bijective

lemma kronMap_comp {K : Type u} [Field K] {k : ℕ} :
    ∀ {N : ℕ} {T₁ T₂ T₃ : Fin N → TensorObj K k}
      (g : ∀ r, ∀ d, (T₂ r).V d →ₗ[K] (T₃ r).V d)
      (f : ∀ r, ∀ d, (T₁ r).V d →ₗ[K] (T₂ r).V d) (d : Fin k),
      (kronMap g d).comp (kronMap f d) = kronMap (fun r d' => (g r d').comp (f r d')) d
  | 0, _, _, _, _, _, _ => rfl
  | 1, _, _, _, _, _, _ => rfl
  | _ + 2, _, _, _, g, f, d => by
    dsimp only [kronMap]
    erw [← TensorProduct.map_comp, kronMap_comp (fun r => g r.succ) (fun r => f r.succ) d]

lemma kronMap_id {K : Type u} [Field K] {k : ℕ} :
    ∀ {N : ℕ} (T : Fin N → TensorObj K k) (d : Fin k),
      kronMap (fun r d' => (LinearMap.id : (T r).V d' →ₗ[K] (T r).V d')) d = LinearMap.id
  | 0, _, _ => rfl
  | 1, _, _ => rfl
  | _ + 2, T, d => by
    dsimp only [kronMap]
    erw [kronMap_id (fun r => T r.succ) d, TensorProduct.map_id]; rfl

lemma kronMap_zero_of_exists {K : Type u} [Field K] {k : ℕ} :
    ∀ {N : ℕ} {T₁ T₂ : Fin N → TensorObj K k}
      (f : ∀ r : Fin N, ∀ d : Fin k, (T₁ r).V d →ₗ[K] (T₂ r).V d) (d : Fin k)
      (_hz : ∃ r : Fin N, f r d = 0),
      kronMap f d = 0
  | 0, _, _, _, _, ⟨r, _⟩ => Fin.elim0 r
  | 1, _, _, f, d, ⟨r, hr⟩ => by
    obtain rfl := Fin.eq_zero r
    exact hr
  | _ + 2, _, _, f, d, ⟨r, hr⟩ => by
    induction r using Fin.cases with
    | zero =>
      dsimp only [kronMap]
      rw [hr, TensorProduct.map_zero_left]; rfl
    | succ r' =>
      dsimp only [kronMap]
      rw [kronMap_zero_of_exists (fun r => f r.succ) d ⟨r', hr⟩, TensorProduct.map_zero_right]; rfl

lemma kronMap_congr {K : Type u} [Field K] {k : ℕ} :
    ∀ {N : ℕ} {T₁ T₂ : Fin N → TensorObj K k}
      {f₁ f₂ : ∀ r : Fin N, ∀ d : Fin k, (T₁ r).V d →ₗ[K] (T₂ r).V d} (d : Fin k)
      (_h : ∀ r, f₁ r d = f₂ r d),
      kronMap f₁ d = kronMap f₂ d
  | 0, _, _, _, _, _, _ => rfl
  | 1, _, _, _, _, _, h => h 0
  | _ + 2, _, _, _, _, d, h => by
    dsimp only [kronMap]
    rw [h 0, kronMap_congr d (fun r => h r.succ)]

lemma kronMap_id_at {K : Type u} [Field K] {k : ℕ} {N : ℕ} (T : Fin N → TensorObj K k)
    (f : ∀ r : Fin N, ∀ d : Fin k, (T r).V d →ₗ[K] (T r).V d) (d : Fin k)
    (h : ∀ r, f r d = LinearMap.id) :
    kronMap f d = LinearMap.id :=
  (kronMap_congr d h).trans (kronMap_id T d)

lemma iSupIndep_of_proj {K : Type u} [Field K] {M : ℕ}
    {V : Type u} [AddCommGroup V] [Module K V]
    {W : Fin M → Type u} [∀ h, AddCommGroup (W h)] [∀ h, Module K (W h)]
    (g : ∀ h : Fin M, W h →ₗ[K] V) (q : ∀ h : Fin M, V →ₗ[K] W h)
    (hqg : ∀ h₁ h₂ (w : W h₁), q h₂ (g h₁ w) = if h : h₁ = h₂ then h ▸ w else 0) :
    (∀ h, Function.Injective (g h)) ∧ iSupIndep (fun h => LinearMap.range (g h)) := by
  have hinj : ∀ h, Function.Injective (g h) := fun h w₁ w₂ heq => by
    have h1 := congrArg (q h) heq
    rw [hqg h h w₁, hqg h h w₂, dif_pos rfl, dif_pos rfl] at h1
    exact h1
  refine ⟨hinj, iSupIndep_def.mpr fun i => ?_⟩
  rw [disjoint_iff]
  ext x
  simp only [Submodule.mem_inf, Submodule.mem_bot]
  constructor
  · rintro ⟨⟨w, rfl⟩, hxU⟩
    have hker : (⨆ j ≠ i, LinearMap.range (g j)) ≤ LinearMap.ker (q i) := by
      refine iSup₂_le fun j hji => ?_
      rintro _ ⟨w', rfl⟩
      rw [LinearMap.mem_ker, hqg j i w', dif_neg hji]
    have hq0 : q i (g i w) = 0 := LinearMap.mem_ker.mp (hker hxU)
    rw [hqg i i w, dif_pos rfl] at hq0
    change w = 0 at hq0
    rw [hq0, map_zero]
  · rintro rfl
    exact ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩

/-! ### 4. Main Entropy Inequality (`corollary_3_5`) -/

open scoped Classical in
private lemma corollary_3_5_counts_aligned {K : Type u} [Field K] {k s : ℕ} (hk : 1 < k)
    (A : TensorObj K k) (B : Fin s → TensorObj K k)
    (f : ∀ h : Fin s, ∀ d : Fin k, (B h).V d →ₗ[K] A.V d)
    (hbij : ∀ h d, d.1 < k - 2 → Function.Bijective (f h d))
    (hAt : A.t = ∑ h : Fin s, PiTensorProduct.map (f h) (B h).t)
    (u v : Fin k) (hu : u = ⟨k - 2, by omega⟩) (hv : v = ⟨k - 1, by omega⟩)
    (π_u : ∀ h : Fin s, A.V u →ₗ[K] (B h).V u)
    (hπ_u : ∀ h₁ h₂ x, π_u h₂ (f h₁ u x) = if h : h₁ = h₂ then h ▸ x else 0)
    (π_v : ∀ h : Fin s, A.V v →ₗ[K] (B h).V v)
    (hπ_v : ∀ h₁ h₂ x, π_v h₂ (f h₁ v x) = if h : h₁ = h₂ then h ▸ x else 0)
    {N : ℕ} (W_N : Finset (Fin N → Fin s))
    (wOf : Fin W_N.card ≃ {w : Fin N → Fin s // w ∈ W_N}) :
    let T_block : Fin W_N.card → TensorObj K k := fun h => kronList (fun r => B ((wOf h).1 r))
    let P_N : TensorObj K k := kronList (fun _ : Fin N => A)
    let g : ∀ h : Fin W_N.card, ∀ d : Fin k, (T_block h).V d →ₗ[K] P_N.V d :=
      fun h d => kronMap (fun r d' => f ((wOf h).1 r) d') d
    let π_u_leg : ∀ i : Fin s, ∀ d : Fin k, A.V d →ₗ[K] (B i).V d :=
      fun i d => if hd : d = u then hd ▸ π_u i else 0
    let P_W : P_N.V u →ₗ[K] P_N.V u :=
      ∑ h : Fin W_N.card, (g h u).comp (kronMap (fun r d' => π_u_leg ((wOf h).1 r) d') u)
    let projU : ∀ d : Fin k, P_N.V d →ₗ[K] P_N.V d :=
      fun d => if hd : d = u then hd ▸ P_W else LinearMap.id
    let A_N : TensorObj K k :=
      { V := P_N.V
        acg := P_N.acg
        mod := P_N.mod
        fin := P_N.fin
        t := PiTensorProduct.map projU P_N.t }
    IsAlignedPartialSum A_N T_block := by
  intro T_block P_N g π_u_leg P_W projU A_N
  let π_v_leg : ∀ i : Fin s, ∀ d : Fin k, A.V d →ₗ[K] (B i).V d :=
    fun i d => if hd : d = v then hd ▸ π_v i else 0
  refine ⟨g, ?_, ?_, ?_⟩
  · intro h d hd
    exact kronMap_bijective _ d fun r => hbij ((wOf h).1 r) d hd
  · intro d hd
    rcases eq_or_lt_of_le hd with hdu_val | hdv_val
    · have hdu : d = u := Fin.ext (by rw [hu]; dsimp only; omega)
      subst d
      let q : ∀ h : Fin W_N.card, P_N.V u →ₗ[K] (T_block h).V u :=
        fun h => kronMap (fun r d' => π_u_leg ((wOf h).1 r) d') u
      refine iSupIndep_of_proj (fun h => g h u) q fun h₁ h₂ w => ?_
      dsimp only [q, g]
      change ((kronMap (fun r d' => π_u_leg ((wOf h₂).1 r) d') u).comp
        (kronMap (fun r d' => f ((wOf h₁).1 r) d') u)) w = _
      rw [kronMap_comp]
      by_cases heq : h₁ = h₂
      · subst heq
        have hcomp_id : kronMap (fun r d' => (π_u_leg ((wOf h₁).1 r) d').comp (f ((wOf h₁).1 r) d')) u =
            LinearMap.id := by
          refine kronMap_id_at (fun r => B ((wOf h₁).1 r)) _ u fun r => ?_
          ext x
          simp only [π_u_leg, dif_pos rfl, LinearMap.comp_apply, LinearMap.id_apply, hπ_u, ↓reduceDIte]
        rw [hcomp_id, LinearMap.id_apply, dif_pos rfl]
      · have hne_w : (wOf h₁).1 ≠ (wOf h₂).1 := fun h => heq (wOf.injective (Subtype.ext h))
        have hex_r : ∃ r : Fin N, (wOf h₁).1 r ≠ (wOf h₂).1 r := by
          by_contra hall; push Not at hall; exact hne_w (funext hall)
        obtain ⟨r₀, hr₀⟩ := hex_r
        have hzero : kronMap (fun r (d' : Fin k) =>
            (π_u_leg ((wOf h₂).1 r) d').comp (f ((wOf h₁).1 r) d')) u = 0 := by
          refine kronMap_zero_of_exists _ u ⟨r₀, ?_⟩
          ext x; dsimp only [π_u_leg, LinearMap.comp_apply, LinearMap.zero_apply]; rw [dif_pos rfl, hπ_u, dif_neg hr₀]
        rw [hzero, LinearMap.zero_apply, dif_neg heq]
    · have hdv : d = v := Fin.ext (by have := d.2; rw [hv]; dsimp only; omega)
      subst d
      let q : ∀ h : Fin W_N.card, P_N.V v →ₗ[K] (T_block h).V v :=
        fun h => kronMap (fun r d' => π_v_leg ((wOf h).1 r) d') v
      refine iSupIndep_of_proj (fun h => g h v) q fun h₁ h₂ w => ?_
      dsimp only [q, g]
      change ((kronMap (fun r d' => π_v_leg ((wOf h₂).1 r) d') v).comp
        (kronMap (fun r d' => f ((wOf h₁).1 r) d') v)) w = _
      rw [kronMap_comp]
      by_cases heq : h₁ = h₂
      · subst heq
        have hcomp_id : kronMap (fun r d' => (π_v_leg ((wOf h₁).1 r) d').comp (f ((wOf h₁).1 r) d')) v =
            LinearMap.id := by
          refine kronMap_id_at (fun r => B ((wOf h₁).1 r)) _ v fun r => ?_
          ext x
          simp only [π_v_leg, dif_pos rfl, LinearMap.comp_apply, LinearMap.id_apply, hπ_v, ↓reduceDIte]
        rw [hcomp_id, LinearMap.id_apply, dif_pos rfl]
      · have hne_w : (wOf h₁).1 ≠ (wOf h₂).1 := fun h => heq (wOf.injective (Subtype.ext h))
        have hex_r : ∃ r : Fin N, (wOf h₁).1 r ≠ (wOf h₂).1 r := by
          by_contra hall; push Not at hall; exact hne_w (funext hall)
        obtain ⟨r₀, hr₀⟩ := hex_r
        have hzero : kronMap (fun r (d' : Fin k) =>
            (π_v_leg ((wOf h₂).1 r) d').comp (f ((wOf h₁).1 r) d')) v = 0 := by
          refine kronMap_zero_of_exists _ v ⟨r₀, ?_⟩
          ext x; dsimp only [π_v_leg, LinearMap.comp_apply, LinearMap.zero_apply]; rw [dif_pos rfl, hπ_v, dif_neg hr₀]
        rw [hzero, LinearMap.zero_apply, dif_neg heq]
  · dsimp only [A_N]
    have hPN_t : P_N.t = ∑ w : Fin N → Fin s,
        PiTensorProduct.map (kronMap (fun r d' => f (w r) d')) (kronList (fun r => B (w r))).t := by
      dsimp only [P_N]
      rw [kronList_t_eq]
      conv_lhs =>
        arg 2; ext r; rw [hAt]
      rw [kronListT_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [kronList_t_eq, kronMap_kronListT]
    rw [hPN_t, lm_sum]
    have hterm_w : ∀ w : Fin N → Fin s,
        PiTensorProduct.map projU
          (PiTensorProduct.map (kronMap (fun r d' => f (w r) d')) (kronList (fun r => B (w r))).t) =
        if hw : w ∈ W_N then
          PiTensorProduct.map (g (wOf.symm ⟨w, hw⟩)) (T_block (wOf.symm ⟨w, hw⟩)).t
        else 0 := fun w => by
      rw [← LinearMap.comp_apply, ← PiTensorProduct.map_comp]
      have hcomp_d : ∀ d : Fin k,
          (projU d).comp (kronMap (fun r d' => f (w r) d') d) =
          if w ∈ W_N then kronMap (fun r d' => f (w r) d') d
          else if d = u then 0 else kronMap (fun r d' => f (w r) d') d := fun d => by
        by_cases hdu : d = u
        · subst d
          dsimp only [projU]
          rw [dif_pos rfl]
          dsimp only [P_W]
          have hsum_comp :
              (∑ h : Fin W_N.card, (g h u).comp (kronMap (fun r d' => π_u_leg ((wOf h).1 r) d') u)).comp
                (kronMap (fun r d' => f (w r) d') u) =
              ∑ h : Fin W_N.card,
                ((g h u).comp (kronMap (fun r d' => π_u_leg ((wOf h).1 r) d') u)).comp
                  (kronMap (fun r d' => f (w r) d') u) := by
            ext x; simp only [LinearMap.comp_apply, LinearMap.sum_apply]
          rw [hsum_comp]
          have hterm_h : ∀ h : Fin W_N.card,
              ((g h u).comp (kronMap (fun r d' => π_u_leg ((wOf h).1 r) d') u)).comp
                (kronMap (fun r d' => f (w r) d') u) =
              if (wOf h).1 = w then kronMap (fun r d' => f (w r) d') u else 0 := fun h => by
            rw [LinearMap.comp_assoc, kronMap_comp]
            by_cases hw : (wOf h).1 = w
            · subst hw
              rw [if_pos rfl]
              have hcomp_id : kronMap (fun r d' => (π_u_leg ((wOf h).1 r) d').comp (f ((wOf h).1 r) d')) u =
                  LinearMap.id := by
                refine kronMap_id_at (fun r => B ((wOf h).1 r)) _ u fun r => ?_
                ext x
                simp only [π_u_leg, dif_pos rfl, LinearMap.comp_apply, LinearMap.id_apply, hπ_u, ↓reduceDIte]
              rw [hcomp_id, LinearMap.comp_id]
            · rw [if_neg hw]
              have hex_r : ∃ r : Fin N, w r ≠ (wOf h).1 r := by
                by_contra hall; push Not at hall; exact hw (funext hall).symm
              obtain ⟨r₀, hr₀⟩ := hex_r
              have hzero : kronMap (fun r (d' : Fin k) => (π_u_leg ((wOf h).1 r) d').comp (f (w r) d')) u = 0 := by
                refine kronMap_zero_of_exists _ u ⟨r₀, ?_⟩
                ext x; dsimp only [π_u_leg, LinearMap.comp_apply, LinearMap.zero_apply]; rw [dif_pos rfl, hπ_u, dif_neg hr₀]
              rw [hzero, LinearMap.comp_zero]
          rw [Finset.sum_congr rfl fun h _ => hterm_h h]
          by_cases hw : w ∈ W_N
          · rw [if_pos hw]
            let hStar : Fin W_N.card := wOf.symm ⟨w, hw⟩
            rw [← Finset.sum_subset (s₁ := {hStar}) (Finset.singleton_subset_iff.mpr (Finset.mem_univ hStar))]
            · rw [Finset.sum_singleton, if_pos (congrArg Subtype.val (wOf.apply_symm_apply ⟨w, hw⟩))]
            · intro h _ hne
              rw [Finset.mem_singleton] at hne
              rw [if_neg]
              intro heq
              apply hne
              exact wOf.injective (Subtype.ext (heq.trans (congrArg Subtype.val (wOf.apply_symm_apply ⟨w, hw⟩)).symm))
          · rw [if_neg hw, if_pos rfl]
            refine Finset.sum_eq_zero fun h _ => if_neg (fun heq : (wOf h).1 = w => hw (heq ▸ (wOf h).2))
        · dsimp only [projU]
          rw [dif_neg hdu, LinearMap.id_comp]
          split_ifs <;> rfl
      by_cases hw : w ∈ W_N
      · rw [dif_pos hw]
        have hleft :
            (PiTensorProduct.map fun d => (projU d).comp (kronMap (fun r d' => f (w r) d') d))
              (kronList (fun r => B (w r))).t =
            PiTensorProduct.map (kronMap (fun r d' => f (w r) d')) (kronList (fun r => B (w r))).t := by
          congr 1; congr 1; funext d
          rw [hcomp_d d, if_pos hw]
        rw [hleft]
        have hw_fun : ∀ (w₁ w₂ : Fin N → Fin s), w₁ = w₂ →
            PiTensorProduct.map (kronMap (fun r d' => f (w₁ r) d')) (kronList (fun r => B (w₁ r))).t =
            PiTensorProduct.map (kronMap (fun r d' => f (w₂ r) d')) (kronList (fun r => B (w₂ r))).t := by
          rintro w₁ _ rfl; rfl
        exact hw_fun w (wOf (wOf.symm ⟨w, hw⟩)).1
          (congrArg Subtype.val (wOf.apply_symm_apply ⟨w, hw⟩)).symm
      · rw [dif_neg hw]
        let F_kill := fun d => (projU d).comp (kronMap (fun r d' => f (w r) d') d)
        have hkill : F_kill u = 0 := by
          dsimp only [F_kill]
          rw [hcomp_d u, if_neg hw, if_pos rfl]
        clear hcomp_d
        change PiTensorProduct.map F_kill (kronList fun r => B (w r)).t = 0
        induction (kronList fun r => B (w r)).t using PiTensorProduct.induction_on with
        | smul_tprod α v =>
          rw [LinearMap.map_smul, PiTensorProduct.map_tprod, (PiTensorProduct.tprod K).map_coord_zero u (by
            show F_kill u (v u) = 0; rw [hkill, LinearMap.zero_apply]), smul_zero]
        | add x y ihx ihy => rw [LinearMap.map_add, ihx, ihy, add_zero]
    rw [Finset.sum_congr rfl fun w _ => hterm_w w]
    rw [← Finset.sum_sdiff (Finset.subset_univ W_N)]
    have hcomp0 : ∑ w ∈ Finset.univ \ W_N,
        (if hw : w ∈ W_N then
          PiTensorProduct.map (g (wOf.symm ⟨w, hw⟩)) (T_block (wOf.symm ⟨w, hw⟩)).t
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun w hw => ?_
      rw [dif_neg (Finset.mem_sdiff.mp hw).2]
    rw [hcomp0, zero_add]
    refine Finset.sum_bij (fun w hw => wOf.symm ⟨w, hw⟩) (fun _ _ => Finset.mem_univ _)
      (fun w₁ hw₁ w₂ hw₂ h => by
        have h1 := congrArg (fun x => (wOf x).1) h
        simp only [Equiv.apply_symm_apply] at h1
        exact h1)
      (fun h _ => ⟨(wOf h).1, (wOf h).2, Equiv.symm_apply_apply wOf _⟩)
      (fun w hw => by rw [dif_pos hw])

private lemma corollary_3_5_counts {K : Type u} [Field K] {k s : ℕ} (hk : 1 < k) (hs : 1 ≤ s)
    (A : TensorObj K k) (B : Fin s → TensorObj K k)
    (f : ∀ h : Fin s, ∀ d : Fin k, (B h).V d →ₗ[K] A.V d)
    (hbij : ∀ h d, d.1 < k - 2 → Function.Bijective (f h d))
    (hAt : A.t = ∑ h : Fin s, PiTensorProduct.map (f h) (B h).t)
    (u v : Fin k) (hu : u = ⟨k - 2, by omega⟩) (hv : v = ⟨k - 1, by omega⟩)
    (π_u : ∀ h : Fin s, A.V u →ₗ[K] (B h).V u)
    (hπ_u : ∀ h₁ h₂ x, π_u h₂ (f h₁ u x) = if h : h₁ = h₂ then h ▸ x else 0)
    (π_v : ∀ h : Fin s, A.V v →ₗ[K] (B h).V v)
    (hπ_v : ∀ h₁ h₂ x, π_v h₂ (f h₁ v x) = if h : h₁ = h₂ then h ▸ x else 0)
    (hB : ∀ h, (B h).t ≠ 0) (φ : Spec K k hk)
    {N : ℕ} (hN : 1 ≤ N) (c : Fin s → ℕ) (hc_sum : ∑ i : Fin s, c i = N) :
    let p_wt := specWeight φ u v
    let θ_c : Fin s → ℝ := fun i => (c i : ℝ) / (N : ℝ)
    (((k - 1 : ℕ) : ℝ)) ^ (-(1 / (N : ℝ))) *
        ((((N + 1 : ℕ) : ℝ) ^ s) ^ (-(p_wt / (N : ℝ)))) *
        Real.exp (p_wt * ∑ i, Real.negMulLog (θ_c i)) *
        (∏ i : Fin s, (φ (TensorQ.toQ (B i))) ^ (θ_c i)) ≤
      φ (TensorQ.toQ A) := by
  intro p_wt θ_c
  have huv : u ≠ v := fun h => by
    have := congrArg Fin.val (hu.symm.trans (h.trans hv)); dsimp at this; omega
  have hdu_lt : ¬ u.1 < k - 2 := by rw [hu]; dsimp; omega
  have hdv_lt : ¬ v.1 < k - 2 := by rw [hv]; dsimp; omega
  have hdu_eq : ∀ d : Fin k, d.1 ≤ k - 2 → ¬ d.1 < k - 2 → d = u := fun d hle hlt =>
    Fin.ext (by rw [hu]; dsimp; omega)
  have hdv_eq : ∀ d : Fin k, ¬ d.1 ≤ k - 2 → d = v := fun d hle =>
    Fin.ext (by have := d.2; rw [hv]; dsimp; omega)
  have hp_nn : 0 ≤ p_wt := (specWeight_bounds hk φ huv).1
  have hφB_ge1 : ∀ i : Fin s, 1 ≤ φ (TensorQ.toQ (B i)) := fun i =>
    spec_apply_ge_one_of_t_ne_zero hk φ (B i) (hB i)
  have hφB_pos : ∀ i : Fin s, 0 < φ (TensorQ.toQ (B i)) := fun i => lt_of_lt_of_le zero_lt_one (hφB_ge1 i)
  set W_N : Finset (Fin N → Fin s) :=
    Finset.univ.filter fun w => ∀ i : Fin s, (Finset.univ.filter fun r => w r = i).card = c i
  obtain ⟨hM_pos, hM_bound⟩ := sectorWords_card_ge hs N c hc_sum
  change 1 ≤ W_N.card at hM_pos
  set M_N := W_N.card
  let wOf : Fin M_N ≃ {w : Fin N → Fin s // w ∈ W_N} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe W_N)).symm
  let T_block : Fin M_N → TensorObj K k := fun h => kronList (fun r => B ((wOf h).1 r))
  let P_N : TensorObj K k := kronList (fun _ : Fin N => A)
  let g : ∀ h : Fin M_N, ∀ d : Fin k, (T_block h).V d →ₗ[K] P_N.V d :=
    fun h d => kronMap (fun r d' => f ((wOf h).1 r) d') d
  let π_u_leg : ∀ i : Fin s, ∀ d : Fin k, A.V d →ₗ[K] (B i).V d :=
    fun i d => if hd : d = u then hd ▸ π_u i else 0
  let P_W : P_N.V u →ₗ[K] P_N.V u :=
    ∑ h : Fin M_N, (g h u).comp (kronMap (fun r d' => π_u_leg ((wOf h).1 r) d') u)
  let projU : ∀ d : Fin k, P_N.V d →ₗ[K] P_N.V d :=
    fun d => if hd : d = u then hd ▸ P_W else LinearMap.id
  let A_N : TensorObj K k :=
    { V := P_N.V
      acg := P_N.acg
      mod := P_N.mod
      fin := P_N.fin
      t := PiTensorProduct.map projU P_N.t }
  have hAN_le_PN : TensorObj.Restrict A_N P_N := ⟨projU, rfl⟩
  have hAN_aligned : IsAlignedPartialSum A_N T_block :=
    corollary_3_5_counts_aligned hk A B f hbij hAt u v hu hv π_u hπ_u π_v hπ_v W_N wOf
  have hsep := GTCP34Sol.theorem_3_4 (by omega : 2 ≤ k) hM_pos A_N T_block hAN_aligned
  have hφ_sep := GTCP34Sol.degenerates_spec_le hk hsep φ
  rw [TensorQ.toQ_bigAdd, TensorQ.toQ_bigAdd, map_sum, map_sum] at hφ_sep
  have hblock_val : ∀ h : Fin M_N,
      φ (TensorQ.toQ (TensorObj.kron (T_block h) (edgeTensor K u v M_N))) =
        (∏ i : Fin s, (φ (TensorQ.toQ (B i))) ^ (c i)) * (M_N : ℝ) ^ p_wt := by
    intro h
    rw [TensorQ.toQ_kron, map_mul, spec_edgeTensor_pow hk φ huv hM_pos]
    congr 1
    dsimp [T_block]
    rw [toQ_kronList, map_prod]
    rw [← Finset.prod_fiberwise_of_maps_to (g := (wOf h).1) (fun r _ => Finset.mem_univ ((wOf h).1 r))]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hcard_i : (Finset.univ.filter fun r => (wOf h).1 r = i).card = c i :=
      (Finset.mem_filter.mp (wOf h).2).2 i
    have hconst : ∏ r ∈ Finset.univ.filter (fun r => (wOf h).1 r = i),
        φ (TensorQ.toQ (B ((wOf h).1 r))) =
        (φ (TensorQ.toQ (B i))) ^ (Finset.univ.filter fun r => (wOf h).1 r = i).card := by
      rw [← Finset.prod_const]
      exact Finset.prod_congr rfl fun r hr => by rw [(Finset.mem_filter.mp hr).2]
    rw [hconst, hcard_i]
  rw [hu, hv] at hblock_val
  rw [Finset.sum_congr rfl fun h _ => hblock_val h] at hφ_sep
  rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Finset.card_univ,
    Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul] at hφ_sep
  have hD_le : ((1 + (k - 1) * (M_N - 1) : ℕ) : ℝ) ≤ ((k - 1 : ℕ) : ℝ) * (M_N : ℝ) := by
    have : 1 + (k - 1) * (M_N - 1) ≤ (k - 1) * M_N := by
      have hk1 : 1 ≤ k - 1 := by omega
      have hmul : (k - 1) * M_N = (k - 1) * (M_N - 1) + (k - 1) := by
        conv_lhs => rw [show M_N = (M_N - 1) + 1 by omega]
        rw [mul_add, mul_one]
      omega
    exact_mod_cast this
  have hφ_AN_le : φ (TensorQ.toQ A_N) ≤ (φ (TensorQ.toQ A)) ^ N := by
    have hPN_eq : TensorQ.toQ P_N = (TensorQ.toQ A) ^ N := by
      dsimp [P_N]
      rw [toQ_kronList, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← map_pow, ← hPN_eq]
    exact φ.monotone' ((TensorQ.le_toQ A_N P_N).mpr hAN_le_PN)
  have hineq_N : (M_N : ℝ) ^ p_wt * ∏ i : Fin s, (φ (TensorQ.toQ (B i))) ^ (c i) ≤
      ((k - 1 : ℕ) : ℝ) * (φ (TensorQ.toQ A)) ^ N := by
    have hMR_pos : (0 : ℝ) < (M_N : ℝ) := by exact_mod_cast hM_pos
    have hk1_nn : (0 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have h1 : (M_N : ℝ) * ((M_N : ℝ) ^ p_wt * ∏ i : Fin s, (φ (TensorQ.toQ (B i))) ^ (c i)) ≤
        (M_N : ℝ) * (((k - 1 : ℕ) : ℝ) * (φ (TensorQ.toQ A)) ^ N) := by
      calc (M_N : ℝ) * ((M_N : ℝ) ^ p_wt * ∏ i : Fin s, (φ (TensorQ.toQ (B i))) ^ (c i))
          = (M_N : ℝ) * ((∏ i : Fin s, (φ (TensorQ.toQ (B i))) ^ (c i)) * (M_N : ℝ) ^ p_wt) := by ring
        _ ≤ ((1 + (k - 1) * (M_N - 1) : ℕ) : ℝ) * φ (TensorQ.toQ A_N) := hφ_sep
        _ ≤ (((k - 1 : ℕ) : ℝ) * (M_N : ℝ)) * (φ (TensorQ.toQ A)) ^ N :=
            mul_le_mul hD_le hφ_AN_le (MME.AsymptoticSpectrumPoint.nonneg φ _) (mul_nonneg hk1_nn hMR_pos.le)
        _ = (M_N : ℝ) * (((k - 1 : ℕ) : ℝ) * (φ (TensorQ.toQ A)) ^ N) := by ring
    exact le_of_mul_le_mul_left h1 hMR_pos
  have hexp_H : Real.exp ((N : ℝ) * ∑ i, Real.negMulLog (θ_c i)) =
      ∏ i : Fin s, if c i = 0 then (1 : ℝ) else ((N : ℝ) / (c i : ℝ)) ^ (c i) := by
    have hNR_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    simp only [Real.negMulLog, Finset.mul_sum, Real.exp_sum, θ_c]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hci : c i = 0
    · simp only [hci, Nat.cast_zero, zero_div, neg_zero, mul_zero, zero_mul, Real.exp_zero, ↓reduceIte]
    · rw [if_neg hci]
      have hci_pos : (0 : ℝ) < (c i : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hci
      have harg : (N : ℝ) * (-((c i : ℝ) / (N : ℝ)) * Real.log ((c i : ℝ) / (N : ℝ))) =
          (c i : ℝ) * Real.log ((N : ℝ) / (c i : ℝ)) := by
        rw [Real.log_div hci_pos.ne' hNR_pos.ne', Real.log_div hNR_pos.ne' hci_pos.ne']
        field_simp [hNR_pos.ne']
        ring
      rw [harg, mul_comm, ← Real.rpow_def_of_pos (div_pos hNR_pos hci_pos), Real.rpow_natCast]
  rw [← hexp_H] at hM_bound
  have hinner_nn : 0 ≤ (((N + 1 : ℕ) : ℝ) ^ s)⁻¹ * Real.exp ((N : ℝ) * ∑ i, Real.negMulLog (θ_c i)) :=
    mul_nonneg (inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg _) _)) (Real.exp_pos _).le
  have hMp_ge : ((((N + 1 : ℕ) : ℝ) ^ s)⁻¹ * Real.exp ((N : ℝ) * ∑ i, Real.negMulLog (θ_c i))) ^ p_wt ≤
      (M_N : ℝ) ^ p_wt :=
    Real.rpow_le_rpow hinner_nn hM_bound hp_nn
  have hNR_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
  have hk1_inv_nn : (0 : ℝ) ≤ (((k - 1 : ℕ) : ℝ))⁻¹ := inv_nonneg.mpr hk1_pos.le
  have hprod_nn : 0 ≤ ∏ i : Fin s, (φ (TensorQ.toQ (B i))) ^ (c i) :=
    Finset.prod_nonneg fun i _ => pow_nonneg (hφB_pos i).le _
  have hbase_nn :
      0 ≤ ((((N + 1 : ℕ) : ℝ) ^ s)⁻¹ * Real.exp ((N : ℝ) * ∑ i, Real.negMulLog (θ_c i))) ^ p_wt :=
    Real.rpow_nonneg hinner_nn _
  have hdiv : (((k - 1 : ℕ) : ℝ))⁻¹ *
      (((((N + 1 : ℕ) : ℝ) ^ s)⁻¹ * Real.exp ((N : ℝ) * ∑ i, Real.negMulLog (θ_c i))) ^ p_wt *
        ∏ i : Fin s, (φ (TensorQ.toQ (B i))) ^ (c i)) ≤ (φ (TensorQ.toQ A)) ^ N := by
    have h2 := mul_le_mul_of_nonneg_right hMp_ge hprod_nn
    have h3 := h2.trans hineq_N
    rw [inv_mul_le_iff₀ hk1_pos]
    exact h3
  have hrpow := Real.rpow_le_rpow
    (mul_nonneg hk1_inv_nn (mul_nonneg hbase_nn hprod_nn))
    hdiv (inv_nonneg.mpr hNR_pos.le)
  have hRHS : ((φ (TensorQ.toQ A)) ^ N) ^ (N : ℝ)⁻¹ = φ (TensorQ.toQ A) :=
    Real.pow_rpow_inv_natCast (MME.AsymptoticSpectrumPoint.nonneg φ _) (by omega)
  rw [hRHS] at hrpow
  refine le_trans ?_ hrpow
  rw [Real.mul_rpow hk1_inv_nn (mul_nonneg hbase_nn hprod_nn),
    Real.mul_rpow hbase_nn hprod_nn]
  have ht1 : (((k - 1 : ℕ) : ℝ)) ^ (-(1 / (N : ℝ))) =
      ((((k - 1 : ℕ) : ℝ))⁻¹) ^ (N : ℝ)⁻¹ := by
    rw [Real.inv_rpow hk1_pos.le, ← Real.rpow_neg hk1_pos.le, one_div]
  have ht2 : ((((N + 1 : ℕ) : ℝ) ^ s) ^ (-(p_wt / (N : ℝ)))) *
      Real.exp (p_wt * ∑ i, Real.negMulLog (θ_c i)) =
      (((((N + 1 : ℕ) : ℝ) ^ s)⁻¹ * Real.exp ((N : ℝ) * ∑ i, Real.negMulLog (θ_c i))) ^ p_wt) ^
        (N : ℝ)⁻¹ := by
    have hNs_nn : (0 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) ^ s := pow_nonneg (Nat.cast_nonneg _) _
    rw [← Real.rpow_mul hinner_nn,
      Real.mul_rpow (inv_nonneg.mpr hNs_nn) (Real.exp_pos _).le,
      Real.inv_rpow hNs_nn, ← Real.rpow_neg hNs_nn, ← div_eq_mul_inv,
      ← Real.exp_mul]
    congr 2
    field_simp [hNR_pos.ne']
  have ht3 : (∏ i : Fin s, (φ (TensorQ.toQ (B i))) ^ (θ_c i)) =
      (∏ i : Fin s, (φ (TensorQ.toQ (B i))) ^ (c i)) ^ (N : ℝ)⁻¹ := by
    have hprpow : ∀ w : Finset (Fin s),
        (∏ i ∈ w, (φ (TensorQ.toQ (B i))) ^ (c i)) ^ (N : ℝ)⁻¹ =
          ∏ i ∈ w, ((φ (TensorQ.toQ (B i))) ^ (c i)) ^ (N : ℝ)⁻¹ := by
      intro w
      induction w using Finset.induction_on with
      | empty => simp only [Finset.prod_empty, Real.one_rpow]
      | insert a w ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha,
          Real.mul_rpow (pow_nonneg (hφB_pos a).le _)
            (Finset.prod_nonneg fun i _ => pow_nonneg (hφB_pos i).le _), ih]
    rw [hprpow Finset.univ]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hφB_pos i).le, ← div_eq_mul_inv]
  rw [ht1, ← mul_assoc, mul_assoc (((k - 1 : ℕ) : ℝ)⁻¹ ^ (N : ℝ)⁻¹), ht2, ht3]

theorem corollary_3_5 {K : Type u} [Field K] {k s : ℕ} (hk : 1 < k) (hs : 1 ≤ s)
    (A : TensorObj K k) (B : Fin s → TensorObj K k) (hAB : IsAlignedPartialSum A B)
    (hB : ∀ h, (B h).t ≠ 0) (φ : Spec K k hk) (θ : Fin s → ℝ) (hθ0 : ∀ h, 0 ≤ θ h)
    (hθ1 : ∑ h, θ h = 1) :
    Real.exp (specWeight φ ⟨k - 2, by omega⟩ ⟨k - 1, by omega⟩ * ∑ h, Real.negMulLog (θ h)) *
        ∏ h, φ (TensorQ.toQ (B h)) ^ θ h ≤ φ (TensorQ.toQ A) := by
  let u : Fin k := ⟨k - 2, by omega⟩
  let v : Fin k := ⟨k - 1, by omega⟩
  have huv : u ≠ v := fun h => by
    have := congrArg Fin.val h; dsimp [u, v] at this; omega
  set p_wt := specWeight φ u v
  have hp_nn : 0 ≤ p_wt := (specWeight_bounds hk φ huv).1
  have hφB_ge1 : ∀ i : Fin s, 1 ≤ φ (TensorQ.toQ (B i)) := fun i =>
    spec_apply_ge_one_of_t_ne_zero hk φ (B i) (hB i)
  have hφB_pos : ∀ i : Fin s, 0 < φ (TensorQ.toQ (B i)) := fun i => lt_of_lt_of_le zero_lt_one (hφB_ge1 i)
  obtain ⟨f, hbij, hinj_ind, hAt⟩ := hAB
  obtain ⟨π_u, hπ_u⟩ := GTCP34Sol.exists_proj_of_iSupIndep (fun h => f h u)
    (hinj_ind u (by dsimp [u]; omega)).1 (hinj_ind u (by dsimp [u]; omega)).2
  obtain ⟨π_v, hπ_v⟩ := GTCP34Sol.exists_proj_of_iSupIndep (fun h => f h v)
    (hinj_ind v (by dsimp [v]; omega)).1 (hinj_ind v (by dsimp [v]; omega)).2
  have hfinite_counts : ∀ {N : ℕ} (hN : 1 ≤ N) (c : Fin s → ℕ) (_hc_sum : ∑ i : Fin s, c i = N),
      let θ_c : Fin s → ℝ := fun i => (c i : ℝ) / (N : ℝ)
      (((k - 1 : ℕ) : ℝ)) ^ (-(1 / (N : ℝ))) *
          ((((N + 1 : ℕ) : ℝ) ^ s) ^ (-(p_wt / (N : ℝ)))) *
          Real.exp (p_wt * ∑ i, Real.negMulLog (θ_c i)) *
          (∏ i : Fin s, (φ (TensorQ.toQ (B i))) ^ (θ_c i)) ≤
        φ (TensorQ.toQ A) := fun hN c hc_sum =>
    corollary_3_5_counts hk hs A B f hbij hAt u v rfl rfl π_u hπ_u π_v hπ_v hB φ hN c hc_sum
  have hex_pos : ∃ i₀ : Fin s, 0 < θ i₀ := by
    by_contra hall
    push Not at hall
    have h0 : ∑ i : Fin s, θ i = 0 :=
      Finset.sum_eq_zero fun i _ => le_antisymm (hall i) (hθ0 i)
    linarith only [h0, hθ1]
  obtain ⟨i₀, hi₀_pos⟩ := hex_pos
  let c_seq : ℕ → Fin s → ℕ := fun N i =>
    if i = i₀ then N - ∑ j ∈ Finset.univ.erase i₀, Nat.floor ((N : ℝ) * θ j)
    else Nat.floor ((N : ℝ) * θ i)
  have hc_sum_seq : ∀ N : ℕ, ∑ i : Fin s, c_seq N i = N := by
    intro N
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
    have hi₀_eq : c_seq N i₀ = N - ∑ j ∈ Finset.univ.erase i₀, Nat.floor ((N : ℝ) * θ j) := by
      simp only [c_seq, ↓reduceIte]
    have hrest : ∑ j ∈ Finset.univ.erase i₀, c_seq N j =
        ∑ j ∈ Finset.univ.erase i₀, Nat.floor ((N : ℝ) * θ j) :=
      Finset.sum_congr rfl fun j hj => by simp only [c_seq, if_neg (Finset.ne_of_mem_erase hj)]
    rw [hi₀_eq, hrest]
    have hle_N : ∑ j ∈ Finset.univ.erase i₀, Nat.floor ((N : ℝ) * θ j) ≤ N := by
      have hR : ((∑ j ∈ Finset.univ.erase i₀, Nat.floor ((N : ℝ) * θ j) : ℕ) : ℝ) ≤ (N : ℝ) := by
        rw [Nat.cast_sum]
        calc ∑ j ∈ Finset.univ.erase i₀, (Nat.floor ((N : ℝ) * θ j) : ℝ)
            ≤ ∑ j ∈ Finset.univ.erase i₀, ((N : ℝ) * θ j) :=
              Finset.sum_le_sum fun j _ =>
                Nat.floor_le (mul_nonneg (Nat.cast_nonneg N) (hθ0 j))
          _ = (N : ℝ) * ∑ j ∈ Finset.univ.erase i₀, θ j := (Finset.mul_sum _ _ _).symm
          _ ≤ (N : ℝ) * 1 := by
              refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg N)
              have h1 := Finset.add_sum_erase Finset.univ θ (Finset.mem_univ i₀)
              linarith only [h1, hθ1, hθ0 i₀]
          _ = (N : ℝ) := mul_one _
      exact_mod_cast hR
    omega
  let θ_seq : ℕ → Fin s → ℝ := fun N i => (c_seq N i : ℝ) / (N : ℝ)
  have hθ_tend : ∀ i : Fin s, Filter.Tendsto (fun N : ℕ => θ_seq N i) Filter.atTop (nhds (θ i)) := by
    have hother : ∀ j ∈ Finset.univ.erase i₀,
        Filter.Tendsto (fun N : ℕ => θ_seq N j) Filter.atTop (nhds (θ j)) := by
      intro j hj
      have hj_ne : j ≠ i₀ := Finset.ne_of_mem_erase hj
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨M₀, hM₀⟩ := exists_nat_gt (1 / ε + 1)
      refine ⟨M₀, fun N hN => ?_⟩
      have h1ε_pos : (0 : ℝ) < 1 / ε := one_div_pos.mpr hε
      have hNR_pos : (0 : ℝ) < (N : ℝ) := by
        have hM1 : (1 : ℝ) < (M₀ : ℝ) := by linarith only [hM₀, h1ε_pos]
        have hMN : (M₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        linarith only [hM1, hMN]
      dsimp [θ_seq, c_seq]
      rw [if_neg hj_ne, Real.dist_eq, abs_lt]
      have hfl1 : (Nat.floor ((N : ℝ) * θ j) : ℝ) ≤ (N : ℝ) * θ j :=
        Nat.floor_le (mul_nonneg hNR_pos.le (hθ0 j))
      have hfl2 : (N : ℝ) * θ j - 1 < (Nat.floor ((N : ℝ) * θ j) : ℝ) := by
        have hlt := Nat.lt_floor_add_one ((N : ℝ) * θ j); linarith only [hlt]
      have h1N : 1 / (N : ℝ) < ε := by
        have hM_le : (M₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        have hmul := mul_lt_mul_of_pos_right (show 1 / ε < (N : ℝ) by linarith only [hM₀, hM_le]) hε
        field_simp at hmul
        rw [div_lt_iff₀ hNR_pos]
        linarith
      constructor
      · have hlt : θ j - 1 / (N : ℝ) < (Nat.floor ((N : ℝ) * θ j) : ℝ) / (N : ℝ) := by
          rw [lt_div_iff₀ hNR_pos, sub_mul, div_mul_cancel₀ _ hNR_pos.ne']
          linarith only [hfl2]
        linarith only [hlt, h1N]
      · have hle : (Nat.floor ((N : ℝ) * θ j) : ℝ) / (N : ℝ) ≤ θ j := by
          rw [div_le_iff₀ hNR_pos]
          linarith only [hfl1]
        linarith only [hle, hε]
    intro i
    by_cases hi : i = i₀
    · subst hi
      have hsum_tend : Filter.Tendsto
          (fun N : ℕ => 1 - ∑ j ∈ Finset.univ.erase i, θ_seq N j)
          Filter.atTop (nhds (1 - ∑ j ∈ Finset.univ.erase i, θ j)) :=
        tendsto_const_nhds.sub (tendsto_finsetSum _ hother)
      have hlim_eq : 1 - ∑ j ∈ Finset.univ.erase i, θ j = θ i := by
        have h1 := Finset.add_sum_erase Finset.univ θ (Finset.mem_univ i)
        linarith only [h1, hθ1]
      rw [hlim_eq] at hsum_tend
      refine hsum_tend.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN1
      have hNR_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hcN := congrArg (fun x : ℕ => (x : ℝ) / (N : ℝ)) (hc_sum_seq N)
      rw [Nat.cast_sum, Finset.sum_div, div_self hNR_ne,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)] at hcN
      change 1 - ∑ j ∈ Finset.univ.erase i, θ_seq N j = θ_seq N i
      dsimp [θ_seq] at hcN ⊢
      linarith only [hcN]
    · exact hother i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
  have hk1_tend : Filter.Tendsto
      (fun N : ℕ => (((k - 1 : ℕ) : ℝ)) ^ (-(1 / (N : ℝ))))
      Filter.atTop (nhds 1) := by
    have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
    have h0 : Filter.Tendsto (fun N : ℕ => -(1 / (N : ℝ))) Filter.atTop (nhds (-0)) := by
      refine Filter.Tendsto.neg ?_
      simpa [one_div] using tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)
    simpa [Function.comp_def] using (Real.continuousAt_const_rpow hk1_pos.ne').tendsto.comp h0
  have hpoly_tend : Filter.Tendsto
      (fun N : ℕ => ((((N + 1 : ℕ) : ℝ) ^ s) ^ (-(p_wt / (N : ℝ)))))
      Filter.atTop (nhds 1) := by
    have hexp_tend : Filter.Tendsto
        (fun N : ℕ => Real.exp (- (s : ℝ) * p_wt * (Real.log ((N + 1 : ℕ) : ℝ) / (N : ℝ))))
        Filter.atTop (nhds (Real.exp (- (s : ℝ) * p_wt * 0))) := by
      refine Real.continuous_exp.continuousAt.tendsto.comp
        (Filter.Tendsto.const_mul _ ?_)
      have hsq_tend : Filter.Tendsto (fun N : ℕ => 4 * (Real.sqrt (N : ℝ))⁻¹)
          Filter.atTop (nhds (4 * 0)) := by
        refine Filter.Tendsto.const_mul 4 (tendsto_inv_atTop_zero.comp ?_)
        exact Filter.tendsto_atTop_atTop.mpr fun b =>
          ⟨Nat.ceil (max 0 b ^ 2), fun N hN' => by
            by_cases hb : b ≤ 0
            · exact hb.trans (Real.sqrt_nonneg _)
            · push Not at hb
              have hle : b ^ 2 ≤ (N : ℝ) := by
                calc b ^ 2 = (max 0 b) ^ 2 := by rw [max_eq_right hb.le]
                  _ ≤ (Nat.ceil ((max 0 b) ^ 2) : ℝ) := Nat.le_ceil _
                  _ ≤ (N : ℝ) := by exact_mod_cast hN'
              simpa [Real.sqrt_sq hb.le] using Real.sqrt_le_sqrt hle⟩
      simp only [mul_zero] at hsq_tend
      refine squeeze_zero'
        ((Filter.eventually_ge_atTop 1).mono fun N _ =>
          div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N + 1)))
            (Nat.cast_nonneg N))
        ?_ hsq_tend
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN1
      have h1R : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
      have hNR_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le zero_lt_one h1R
      have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := mul_pos zero_lt_two hNR_pos
      have hN1_le : ((N + 1 : ℕ) : ℝ) ≤ (2 * (N : ℝ)) := by push_cast; linarith only [h1R]
      have hsq2N : (Real.sqrt (2 * (N : ℝ))) ^ 2 = 2 * (N : ℝ) := Real.sq_sqrt h2N_pos.le
      have hlog_le : Real.log ((N + 1 : ℕ) : ℝ) ≤ 4 * Real.sqrt (N : ℝ) := by
        calc Real.log ((N + 1 : ℕ) : ℝ)
            ≤ Real.log (2 * (N : ℝ)) := Real.log_le_log (Nat.cast_pos.mpr (Nat.succ_pos N)) hN1_le
          _ = Real.log ((Real.sqrt (2 * (N : ℝ))) ^ 2) := by rw [hsq2N]
          _ = 2 * Real.log (Real.sqrt (2 * (N : ℝ))) := by rw [Real.log_pow]; push_cast; ring
          _ ≤ 2 * (Real.sqrt (2 * (N : ℝ)) - 1) :=
              mul_le_mul_of_nonneg_left
                (Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr h2N_pos)) zero_le_two
          _ ≤ 2 * (2 * Real.sqrt (N : ℝ)) := by
              have h2le4 : Real.sqrt (2 * (N : ℝ)) ≤ 2 * Real.sqrt (N : ℝ) := by
                rw [Real.sqrt_mul zero_le_two]
                gcongr
                rw [← Real.sqrt_sq zero_le_two]
                exact Real.sqrt_le_sqrt (by norm_num)
              linarith only [h2le4]
          _ = 4 * Real.sqrt (N : ℝ) := by ring
      calc Real.log ((N + 1 : ℕ) : ℝ) / (N : ℝ)
          ≤ (4 * Real.sqrt (N : ℝ)) / (N : ℝ) := div_le_div_of_nonneg_right hlog_le hNR_pos.le
        _ = 4 * (Real.sqrt (N : ℝ))⁻¹ := by
            have hsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) :=
              Real.mul_self_sqrt hNR_pos.le
            have hsq_ne : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hNR_pos).ne'
            field_simp [hNR_pos.ne', hsq_ne]
            linarith
    simp only [mul_zero, Real.exp_zero] at hexp_tend
    refine hexp_tend.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN1
    have hN1_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos N)
    rw [Real.rpow_def_of_pos (pow_pos hN1_pos s), Real.log_pow]
    congr 1; ring
  have hH_tend : Filter.Tendsto (fun N : ℕ => ∑ i, Real.negMulLog (θ_seq N i))
      Filter.atTop (nhds (∑ i, Real.negMulLog (θ i))) := by
    refine tendsto_finsetSum _ fun i _ => ?_
    exact Real.continuous_negMulLog.continuousAt.tendsto.comp (hθ_tend i)
  have hprod_tend : Filter.Tendsto
      (fun N : ℕ => ∏ i : Fin s, (φ (TensorQ.toQ (B i))) ^ (θ_seq N i))
      Filter.atTop (nhds (∏ i : Fin s, (φ (TensorQ.toQ (B i))) ^ (θ i))) :=
    tendsto_finsetProd _ fun i _ =>
      (Real.continuousAt_const_rpow (hφB_pos i).ne').tendsto.comp (hθ_tend i)
  have hLHS_tend := ((hk1_tend.mul hpoly_tend).mul
    (Real.continuous_exp.continuousAt.tendsto.comp (Filter.Tendsto.const_mul p_wt hH_tend))).mul
    hprod_tend
  simp only [one_mul] at hLHS_tend
  exact le_of_tendsto hLHS_tend
    ((Filter.eventually_ge_atTop 1).mono fun N hN => hfinite_counts hN (c_seq N) (hc_sum_seq N))

end GTCP35

namespace GTCP4Base

open MME GraphTensorCP

export GTCP35 (edgeLab' edgeLab'_isSymm eEdge' edgeTensor_t_eq' interchange_tprod')

/-! ### 1. Permuted Spectral Points and `sum_perm_specWeight` -/

noncomputable def permuteSpectralPoint {K : Type u} [Field K] {n : ℕ} {hn : 1 < n}
    (φ : Spec K n hn) (π : Equiv.Perm (Fin n)) : Spec K n hn where
  toRingHom := φ.toRingHom.comp (TensorQ.permAut π)
  monotone' := fun h => φ.monotone' (TensorQ.permAut_le π h)

@[simp]
lemma permuteSpectralPoint_toQ {K : Type u} [Field K] {n : ℕ} {hn : 1 < n}
    (φ : Spec K n hn) (π : Equiv.Perm (Fin n)) (X : TensorObj K n) :
    permuteSpectralPoint φ π (TensorQ.toQ X) = φ (TensorQ.toQ (TensorObj.permObj π X)) := by
  dsimp [permuteSpectralPoint]
  exact congrArg φ (TensorQ.permAut_toQ π X)

lemma permObj_comp_iso {K : Type u} [Field K] {n : ℕ}
    (π τ : Equiv.Perm (Fin n)) (X : TensorObj K n) :
    TensorObj.Isomorphic (TensorObj.permObj π (TensorObj.permObj τ X))
      (TensorObj.permObj (π * τ) X) := by
  have heq : ∀ d : Fin n, (TensorObj.permObj π (TensorObj.permObj τ X)).V d =
      (TensorObj.permObj (π * τ) X).V d := fun d => by
    dsimp [TensorObj.permObj]
    rw [Equiv.Perm.mul_def, Equiv.symm_trans_apply]
  let fwd : ∀ d, (TensorObj.permObj π (TensorObj.permObj τ X)).V d →ₗ[K]
      (TensorObj.permObj (π * τ) X).V d := fun d =>
    { toFun := fun x => (heq d) ▸ x
      map_add' := fun x y => by cases heq d; rfl
      map_smul' := fun c x => by cases heq d; rfl }
  let bwd : ∀ d, (TensorObj.permObj (π * τ) X).V d →ₗ[K]
      (TensorObj.permObj π (TensorObj.permObj τ X)).V d := fun d =>
    { toFun := fun x => (heq d).symm ▸ x
      map_add' := fun x y => by cases heq d; rfl
      map_smul' := fun c x => by cases heq d; rfl }
  have hcheck : ∀ {t : PiTensorProduct K X.V},
      PiTensorProduct.map bwd (PiTensorProduct.reindex K X.V (π * τ) t) =
        PiTensorProduct.reindex K (fun i => X.V (τ.symm i)) π
          (PiTensorProduct.reindex K X.V τ t) := by
    intro t
    induction t using PiTensorProduct.induction_on with
    | smul_tprod c v =>
      simp only [map_smul, PiTensorProduct.reindex_tprod, PiTensorProduct.map_tprod]
      congr 2
    | add x y ihx ihy => simp only [map_add, ihx, ihy]
  refine ⟨⟨bwd, hcheck⟩, ⟨fwd, ?_⟩⟩
  change PiTensorProduct.map fwd (PiTensorProduct.reindex K (fun i => X.V (τ.symm i)) π
      (PiTensorProduct.reindex K X.V τ X.t)) = PiTensorProduct.reindex K X.V (π * τ) X.t
  rw [← hcheck (t := X.t), ← LinearMap.comp_apply, ← PiTensorProduct.map_comp]
  have hid : (fun d => (fwd d).comp (bwd d)) =
      fun d => (LinearMap.id : (TensorObj.permObj (π * τ) X).V d →ₗ[K] _) := by
    funext d; ext x; dsimp [fwd, bwd]; cases heq d; rfl
  rw [hid, PiTensorProduct.map_id, LinearMap.id_apply]

lemma edgeTensor_permObj_iso {K : Type u} [Field K] {n : ℕ}
    (π : Equiv.Perm (Fin n)) (u v : Fin n) (huv : u ≠ v) (q : ℕ) :
    TensorObj.Isomorphic (TensorObj.permObj π (edgeTensor K u v q))
      (edgeTensor K (π u) (π v) q) := by
  have hpuv : π u ≠ π v := π.injective.ne huv
  have hdim : ∀ d : Fin n,
      (fun j : Fin n => edgeDim u v q (π.symm d) (π.symm j)) =
      (fun j : Fin n => edgeDim (π u) (π v) q d j) := fun d => by
    funext j; dsimp only [edgeDim]
    have hiff : (π.symm d = u ∧ π.symm j = v) ∨ (π.symm d = v ∧ π.symm j = u) ↔
        (d = π u ∧ j = π v) ∨ (d = π v ∧ j = π u) := by
      simp [Equiv.symm_apply_eq]
    rw [if_congr hiff rfl rfl]
  let eqJ : ∀ d : Fin n,
      ((j : Fin n) → Fin (edgeDim (π u) (π v) q d j)) ≃
        ((j : Fin n) → Fin (edgeDim u v q (π.symm d) j)) := fun d =>
    { toFun := fun p j => Fin.cast (by
        have := congrFun (hdim d) (π j)
        simpa using this.symm) (p (π j))
      invFun := fun r j => Fin.cast (by
        have := congrFun (hdim d) j
        exact this) (r (π.symm j))
      left_inv := fun p => by
        funext j; ext; simp only [Fin.val_cast]
        exact congrArg (fun x => (p x).1) (π.apply_symm_apply j)
      right_inv := fun r => by
        funext j; ext; simp only [Fin.val_cast]
        exact congrArg (fun x => (r x).1) (π.symm_apply_apply j) }
  let fwd : ∀ d : Fin n,
      (TensorObj.permObj π (edgeTensor K u v q)).V d →ₗ[K] (edgeTensor K (π u) (π v) q).V d :=
    fun d =>
      { toFun := fun g y => g (eqJ d y)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  let bwd : ∀ d : Fin n,
      (edgeTensor K (π u) (π v) q).V d →ₗ[K] (TensorObj.permObj π (edgeTensor K u v q)).V d :=
    fun d =>
      { toFun := fun g x => g ((eqJ d).symm x)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  have heq_lab : ∀ (c : Fin q) (d : Fin n),
      (eqJ d).symm (edgeLab' u v c (π.symm d)) =
        edgeLab' (π u) (π v) c d := fun c d => by
    funext j; ext
    dsimp [eqJ, edgeLab']
    by_cases h1 : π.symm d = u ∧ π.symm j = v
    · have h1' : d = π u ∧ j = π v := ⟨(Equiv.symm_apply_eq π).mp h1.1, (Equiv.symm_apply_eq π).mp h1.2⟩
      rw [dif_pos h1, dif_pos h1']; rfl
    · have h1' : ¬ (d = π u ∧ j = π v) := fun h => h1 ⟨(Equiv.symm_apply_eq π).mpr h.1, (Equiv.symm_apply_eq π).mpr h.2⟩
      by_cases h2 : π.symm d = v ∧ π.symm j = u
      · have h2' : d = π v ∧ j = π u := ⟨(Equiv.symm_apply_eq π).mp h2.1, (Equiv.symm_apply_eq π).mp h2.2⟩
        rw [dif_neg h1, dif_pos h2, dif_neg h1', dif_pos h2']; rfl
      · have h2' : ¬ (d = π v ∧ j = π u) := fun h => h2 ⟨(Equiv.symm_apply_eq π).mpr h.1, (Equiv.symm_apply_eq π).mpr h.2⟩
        rw [dif_neg h1, dif_neg h2, dif_neg h1', dif_neg h2']
  have hbwd_t : PiTensorProduct.map bwd (edgeTensor K (π u) (π v) q).t =
      (TensorObj.permObj π (edgeTensor K u v q)).t := by
    change PiTensorProduct.map bwd (edgeTensor K (π u) (π v) q).t =
      PiTensorProduct.reindex K (edgeTensor K u v q).V π (edgeTensor K u v q).t
    rw [edgeTensor_t_eq' (π u) (π v) hpuv, edgeTensor_t_eq' u v huv,
      lm_sum, le_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [PiTensorProduct.map_tprod, PiTensorProduct.reindex_tprod]
    congr 1; funext d; funext x
    change (Pi.single (edgeLab' (π u) (π v) c d) (1 : K) :
        ((j : Fin n) → Fin (edgeDim (π u) (π v) q d j)) → K) ((eqJ d).symm x) =
      (Pi.single (edgeLab' u v c (π.symm d)) (1 : K) :
        ((j : Fin n) → Fin (edgeDim u v q (π.symm d) j)) → K) x
    rw [← heq_lab c d, Pi.single_apply, Pi.single_apply]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd ((eqJ d).symm.injective h1) h2
    · exact absurd (congrArg (eqJ d).symm h2) h1
    · rfl
  refine ⟨⟨bwd, hbwd_t⟩, ⟨fwd, ?_⟩⟩
  rw [← hbwd_t, ← LinearMap.comp_apply, ← PiTensorProduct.map_comp]
  have hid : (fun d => (fwd d).comp (bwd d)) =
      fun d => (LinearMap.id : (edgeTensor K (π u) (π v) q).V d →ₗ[K] _) := by
    funext d; ext g; funext y; change g ((eqJ d).symm (eqJ d y)) = g y; simp
  rw [hid, PiTensorProduct.map_id, LinearMap.id_apply]

lemma specWeight_permuteSpectralPoint {K : Type u} [Field K] {n : ℕ} {hn : 1 < n}
    (φ : Spec K n hn) (π : Equiv.Perm (Fin n)) (u v : Fin n) :
    specWeight (permuteSpectralPoint φ π) u v = specWeight φ (π u) (π v) := by
  dsimp only [specWeight]
  by_cases huv : u = v
  · subst huv; simp
  · have hpuv : π u ≠ π v := π.injective.ne huv
    rw [if_neg huv, if_neg hpuv, permuteSpectralPoint_toQ]
    congr 1
    exact congrArg φ (Quotient.sound (edgeTensor_permObj_iso π u v huv 2))

lemma specWeight_symm {K : Type u} [Field K] {n : ℕ} {hn : 1 < n}
    (φ : Spec K n hn) (u v : Fin n) :
    specWeight φ u v = specWeight φ v u := by
  dsimp only [specWeight]
  by_cases huv : u = v
  · subst huv; simp
  · rw [if_neg huv, if_neg (Ne.symm huv)]
    have hed : edgeDim u v 2 = edgeDim v u 2 := by
      funext a b; simp only [edgeDim, or_comm]
    congr 2
    rw [edgeTensor, edgeTensor, hed]

lemma sum_perm_specWeight {K : Type u} [Field K] {n : ℕ} (hn : 1 < n) (hn3 : 3 ≤ n)
    (φ : Spec K n hn) {u v : Fin n} (huv : u ≠ v) :
    ∑ π : Equiv.Perm (Fin n), specWeight (permuteSpectralPoint φ π) u v =
      (n.factorial : ℝ) * tPhi φ := by
  simp_rw [specWeight_permuteSpectralPoint]
  let S : Fin n → Fin n → ℝ := fun a b => ∑ π : Equiv.Perm (Fin n), specWeight φ (π a) (π b)
  have hS_const : ∀ {a b : Fin n}, a ≠ b → S a b = S u v := by
    intro a b hab
    let τ₁ := Equiv.swap a u
    have hb₁_ne : τ₁ b ≠ u := fun h => hab (τ₁.injective ((Equiv.swap_apply_left a u).trans h.symm))
    let τ₂ := Equiv.swap (τ₁ b) v
    let τ : Equiv.Perm (Fin n) := τ₂ * τ₁
    have hτa : τ a = u := by
      dsimp [τ, τ₁, τ₂]; rw [Equiv.swap_apply_left]
      exact Equiv.swap_apply_of_ne_of_ne hb₁_ne.symm huv
    have hτb : τ b = v := by
      dsimp [τ, τ₂]; exact Equiv.swap_apply_left _ _
    dsimp [S]
    exact (Fintype.sum_equiv (Equiv.mulRight τ)
      (fun π => specWeight φ (π u) (π v))
      (fun π => specWeight φ (π a) (π b))
      fun π => by simp [Equiv.Perm.mul_apply, hτa, hτb]).symm
  let distPairs : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.1 ≠ p.2
  let upperPairs : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.1 < p.2
  let swapEmb : Fin n × Fin n ↪ Fin n × Fin n := ⟨Prod.swap, Prod.swap_injective⟩
  have hunion : distPairs = upperPairs ∪ upperPairs.map swapEmb := by
    ext ⟨a, b⟩
    simp only [distPairs, upperPairs, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, Finset.mem_map, swapEmb, Function.Embedding.coeFn_mk, Prod.exists,
      Prod.swap_prod_mk, Prod.mk.injEq]
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · simp [hlt.ne, hlt]
    · simp
    · exact ⟨fun _ => .inr ⟨b, a, hgt, rfl, rfl⟩, fun _ => hgt.ne'⟩
  have hdisj : Disjoint upperPairs (upperPairs.map swapEmb) := by
    rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    obtain ⟨⟨c, d⟩, hcd, hswap⟩ := Finset.mem_map.mp h2
    dsimp [swapEmb] at hswap
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hswap
    exact lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp hcd).2
  have hup_card : upperPairs.card = Nat.choose n 2 := by
    have hord_pair : ∀ {a b : Fin n} (hlt : a < b) (hs2 : ({a, b} : Finset (Fin n)).card = 2),
        ((({a, b} : Finset (Fin n)).orderIsoOfFin hs2 0).1 = a) ∧
        ((({a, b} : Finset (Fin n)).orderIsoOfFin hs2 1).1 = b) := by
      intro a b hlt hs2
      set e := ({a, b} : Finset (Fin n)).orderIsoOfFin hs2
      have he0 : (e 0).1 ∈ ({a, b} : Finset (Fin n)) := (e 0).2
      have he1 : (e 1).1 ∈ ({a, b} : Finset (Fin n)) := (e 1).2
      have h01 : (e 0).1 < (e 1).1 := e.strictMono (by decide)
      rcases Finset.mem_insert.mp he0 with h0 | h0 <;>
        rcases Finset.mem_insert.mp he1 with h1 | h1
      · rw [h0, h1] at h01; exact absurd h01 (lt_irrefl _)
      · exact ⟨h0, Finset.mem_singleton.mp h1⟩
      · rw [Finset.mem_singleton.mp h0, h1] at h01; exact absurd h01 (lt_asymm hlt)
      · rw [Finset.mem_singleton.mp h0, Finset.mem_singleton.mp h1] at h01
        exact absurd h01 (lt_irrefl _)
    let pairToSet : {p : Fin n × Fin n // p ∈ upperPairs} ≃
        {s : Finset (Fin n) // s ∈ Finset.powersetCard 2 Finset.univ} :=
      { toFun := fun p => ⟨{p.1.1, p.1.2}, Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _, Finset.card_pair (Finset.mem_filter.mp p.2).2.ne⟩⟩
        invFun := fun s =>
          have hs2 : s.1.card = 2 := (Finset.mem_powersetCard.mp s.2).2
          let e := s.1.orderIsoOfFin hs2
          ⟨((e 0).1, (e 1).1), Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, e.strictMono (by decide : (0 : Fin 2) < 1)⟩⟩
        left_inv := fun ⟨⟨a, b⟩, hab⟩ => by
          have hlt := (Finset.mem_filter.mp hab).2
          have hs2 : ({a, b} : Finset (Fin n)).card = 2 := Finset.card_pair hlt.ne
          exact Subtype.ext (Prod.ext (hord_pair hlt hs2).1 (hord_pair hlt hs2).2)
        right_inv := fun ⟨s, hs⟩ => by
          have hs2 : s.card = 2 := (Finset.mem_powersetCard.mp hs).2
          let e := s.orderIsoOfFin hs2
          apply Subtype.ext; dsimp
          refine Finset.eq_of_subset_of_card_le ?_ ?_
          · intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact (e 0).2
            · rw [Finset.mem_singleton.mp hx']; exact (e 1).2
          · refine le_trans (le_of_eq hs2) (le_of_eq ?_)
            exact (Finset.card_pair (Subtype.val_injective.ne
              ((s.orderIsoOfFin hs2).strictMono (by decide : (0 : Fin 2) < 1)).ne)).symm }
    have hcard := Fintype.card_congr pairToSet
    rwa [Fintype.card_coe, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin] at hcard
  have hcard_dist : distPairs.card = 2 * Nat.choose n 2 := by
    rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_map, hup_card, two_mul]
  have hsum_dist_eq : ∑ p ∈ distPairs, S p.1 p.2 =
      ((2 * Nat.choose n 2 : ℕ) : ℝ) * S u v := by
    have : ∑ p ∈ distPairs, S p.1 p.2 = ∑ _p ∈ distPairs, S u v :=
      Finset.sum_congr rfl fun p hp => hS_const (Finset.mem_filter.mp hp).2
    rw [this, Finset.sum_const, hcard_dist, nsmul_eq_mul]
  have hsum_dist_swap : ∑ p ∈ distPairs, S p.1 p.2 =
      (Nat.factorial n : ℝ) * (2 * ∑ p ∈ upperPairs, specWeight φ p.1 p.2) := by
    dsimp [S]
    rw [Finset.sum_comm]
    have hper_π : ∀ π : Equiv.Perm (Fin n),
        ∑ p ∈ distPairs, specWeight φ (π p.1) (π p.2) =
          2 * ∑ p ∈ upperPairs, specWeight φ p.1 p.2 := by
      intro π
      let permPair : Fin n × Fin n ≃ Fin n × Fin n := Equiv.prodCongr π π
      have hmap_dist : distPairs.map permPair.toEmbedding = distPairs := by
        ext ⟨a, b⟩
        simp only [distPairs, Finset.mem_map, Equiv.toEmbedding_apply, permPair,
          Equiv.prodCongr_apply, Prod.map_apply, Finset.mem_filter, Finset.mem_univ, true_and,
          Prod.exists, Prod.mk.injEq]
        exact ⟨by rintro ⟨x, y, hxy, rfl, rfl⟩; exact π.injective.ne hxy,
          fun hab => ⟨π.symm a, π.symm b, π.symm.injective.ne hab, by simp, by simp⟩⟩
      have h1 : ∑ p ∈ distPairs, specWeight φ (π p.1) (π p.2) =
          ∑ q ∈ distPairs, specWeight φ q.1 q.2 := by
        conv_rhs => rw [← hmap_dist, Finset.sum_map]
        rfl
      rw [h1, hunion, Finset.sum_union hdisj, Finset.sum_map]
      have hsym_sum : ∑ p ∈ upperPairs, specWeight φ (swapEmb p).1 (swapEmb p).2 =
          ∑ p ∈ upperPairs, specWeight φ p.1 p.2 :=
        Finset.sum_congr rfl fun p _ => specWeight_symm φ p.2 p.1
      rw [hsym_sum, two_mul]
    simp_rw [hper_π, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul]
  have hm_pos : (0 : ℝ) < (Nat.choose n 2 : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : 2 ≤ n)
  have ht_eq : tPhi φ = (1 / (n.choose 2 : ℝ)) * ∑ p ∈ upperPairs, specWeight φ p.1 p.2 := by
    dsimp [tPhi, upperPairs]
    congr 1
    rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
  have heq := hsum_dist_eq.symm.trans hsum_dist_swap
  rw [ht_eq]
  push_cast at heq
  field_simp [hm_pos.ne']
  linarith

/-! ### 2. Star Inequality and Positivity of `tPhi` -/

noncomputable def kronListV {K : Type u} [Field K] {d : ℕ} :
    ∀ {N : ℕ} (T : Fin N → TensorObj K d) (i : Fin d),
      (∀ r : Fin N, (T r).V i) → (GTCP35.kronList T).V i
  | 0, _, _, _ => (1 : K)
  | 1, _, _, v => v 0
  | _ + 2, T, i, v => v 0 ⊗ₜ[K] kronListV (fun r => T r.succ) i (fun r => v r.succ)

lemma kronListT_tprod {K : Type u} [Field K] {d : ℕ} :
    ∀ {N : ℕ} (T : Fin N → TensorObj K d) (v : ∀ r : Fin N, ∀ i : Fin d, (T r).V i),
      GTCP35.kronListT T (fun r => tprod K (v r)) =
        tprod K (fun i => kronListV T i (fun r => v r i))
  | 0, _, _ => rfl
  | 1, _, _ => rfl
  | _ + 2, T, v => by
    dsimp only [GTCP35.kronListT, kronListV]
    rw [kronListT_tprod (fun r => T r.succ) (fun r => v r.succ)]
    exact interchange_tprod' (v 0) (fun i => kronListV (fun r => T r.succ) i (fun r => v r.succ i))

noncomputable def kronProdEval {K : Type u} [Field K] {d : ℕ} :
    ∀ {N : ℕ} (T : Fin N → TensorObj K d) (i : Fin d)
      (_ψ : ∀ r : Fin N, (T r).V i →ₗ[K] K),
      (GTCP35.kronList T).V i →ₗ[K] K
  | 0, _, _, _ => LinearMap.id
  | 1, _, _, ψ => ψ 0
  | _ + 2, T, i, ψ =>
    TensorProduct.lift
      { toFun := fun v₀ => (ψ 0 v₀) • kronProdEval (fun r => T r.succ) i (fun r => ψ r.succ)
        map_add' := fun x y => by simp [add_smul]
        map_smul' := fun c x => by simp [smul_smul] }

lemma kronProdEval_kronListV {K : Type u} [Field K] {d : ℕ} :
    ∀ {N : ℕ} (T : Fin N → TensorObj K d) (i : Fin d)
      (ψ : ∀ r : Fin N, (T r).V i →ₗ[K] K)
      (v : ∀ r : Fin N, (T r).V i),
      kronProdEval T i ψ (kronListV T i v) = ∏ r : Fin N, ψ r (v r)
  | 0, _, _, _, _ => by dsimp only [kronProdEval, kronListV]; erw [LinearMap.id_coe]; simp; exact rfl
  | 1, _, _, ψ, v => by dsimp only [kronProdEval, kronListV]; rw [Fin.prod_univ_one]; exact rfl
  | _ + 2, T, i, ψ, v => by
    dsimp only [kronProdEval, kronListV]
    erw [TensorProduct.lift.tmul]
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul]
    rw [kronProdEval_kronListV (fun r => T r.succ) i (fun r => ψ r.succ) (fun r => v r.succ)]
    exact (Fin.prod_univ_succ (fun r => ψ r (v r))).symm

lemma spec_apply_ge_one_of_t_ne_zero {K : Type u} [Field K] {k : ℕ} (hk : 1 < k)
    (φ : Spec K k hk) (X : TensorObj K k) (hX : X.t ≠ 0) :
    1 ≤ φ (TensorQ.toQ X) :=
  GTCP35.spec_apply_ge_one_of_t_ne_zero hk φ X hX

lemma edgeTensor_le_diagObj {K : Type u} [Field K] {k M : ℕ}
    (u v : Fin k) (huv : u ≠ v) :
    TensorObj.Restrict (edgeTensor K u v M) (TensorObj.diagObj K k M) :=
  GTCP35.edgeTensor_le_diagObj u v huv

lemma edgeTensor_mono {K : Type u} [Field K] {k a b : ℕ}
    (u v : Fin k) (huv : u ≠ v) (hab : a ≤ b) :
    TensorObj.Restrict (edgeTensor K u v a) (edgeTensor K u v b) :=
  GTCP35.edgeTensor_mono u v huv hab

lemma specWeight_bounds {K : Type u} [Field K] {k : ℕ} (hk : 1 < k)
    (φ : Spec K k hk) {i j : Fin k} (hij : i ≠ j) :
    0 ≤ specWeight φ i j ∧ specWeight φ i j ≤ 1 :=
  GTCP35.specWeight_bounds hk φ hij

lemma spec_edgeTensor_pow {K : Type u} [Field K] {k : ℕ} (hk : 1 < k)
    (φ : Spec K k hk) {i j : Fin k} (hij : i ≠ j) {M : ℕ} (hM : 1 ≤ M) :
    φ (TensorQ.toQ (edgeTensor K i j M)) = (M : ℝ) ^ specWeight φ i j :=
  GTCP35.spec_edgeTensor_pow hk φ hij hM

lemma specWeight_star_ge_one {K : Type u} [Field K] {n : ℕ} (hn : 1 < n)
    (φ : Spec K n hn) (i : Fin n) :
    1 ≤ ∑ j ∈ Finset.univ.erase i, specWeight φ i j := by
  classical
  let m := n - 1
  have hm : 1 ≤ m := by omega
  let eOther : Fin m ≃ {j : Fin n // j ≠ i} :=
    (Fintype.equivFinOfCardEq (by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique])).symm
  let other : Fin m → Fin n := fun r => (eOther r).1
  have hother_ne : ∀ r, other r ≠ i := fun r => (eOther r).2
  let T_blk : Fin m → TensorObj K n := fun r => edgeTensor K i (other r) 2
  let T_star : TensorObj K n := GTCP35.kronList T_blk
  have h_le_star : TensorObj.Restrict (TensorObj.diagObj K n 2) T_star := by
    let f : ∀ d : Fin n, T_star.V d →ₗ[K] (TensorObj.diagObj K n 2).V d := fun d =>
      { toFun := fun x c =>
          kronProdEval T_blk d (fun r => LinearMap.proj (edgeLab' i (other r) c d)) x
        map_add' := fun x y => by funext c; exact map_add _ x y
        map_smul' := fun α x => by funext c; exact map_smul _ α x }
    refine ⟨f, ?_⟩
    have hT_t : T_star.t = ∑ f_vec : (Fin m → Fin 2),
        tprod K (fun d => kronListV T_blk d (fun r => eEdge' i (other r) (f_vec r) d)) := by
      dsimp only [T_star]
      rw [GTCP35.kronList_t_eq]
      have hblk_t : (fun r => (T_blk r).t) =
          fun r => ∑ c : Fin 2, tprod K (eEdge' (K := K) i (other r) c) := by
        funext r
        exact edgeTensor_t_eq' i (other r) (hother_ne r).symm
      rw [hblk_t, GTCP35.kronListT_sum]
      refine Finset.sum_congr rfl fun f_vec _ => ?_
      exact kronListT_tprod T_blk (fun r d => eEdge' i (other r) (f_vec r) d)
    have htDiag : (TensorObj.diagObj K n 2).t =
        ∑ c₀ : Fin 2, tprod K (s := (TensorObj.diagObj K n 2).V)
          (fun _ => Pi.single c₀ (1 : K)) := rfl
    rw [hT_t, lm_sum, htDiag]
    let constVec : Fin 2 → (Fin m → Fin 2) := fun c₀ _ => c₀
    have hconst_inj : Function.Injective constVec := fun c₁ c₂ h =>
      congrFun h ⟨0, hm⟩
    let embConst : Fin 2 ↪ (Fin m → Fin 2) := ⟨constVec, hconst_inj⟩
    rw [← Finset.sum_subset (s₁ := Finset.univ.map embConst) (Finset.subset_univ _)]
    · rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun c₀ _ => ?_
      dsimp only [T_star]
      rw [PiTensorProduct.map_tprod]
      congr 1; funext d; funext c
      change kronProdEval T_blk d (fun r => LinearMap.proj (edgeLab' i (other r) c d))
          (kronListV T_blk d fun r => eEdge' i (other r) c₀ d) = (Pi.single c₀ (1 : K) : Fin 2 → K) c
      erw [kronProdEval_kronListV]
      change (∏ r : Fin m,
        (Pi.single (edgeLab' i (other r) c₀ d) (1 : K) :
            ((j : Fin n) → Fin (edgeDim i (other r) 2 d j)) → K)
          (edgeLab' i (other r) c d)) = (Pi.single c₀ (1 : K) : Fin 2 → K) c
      rw [Pi.single_apply]
      by_cases hc : c = c₀
      · subst hc
        rw [if_pos rfl]
        exact Finset.prod_eq_one fun r _ => Pi.single_eq_same _ _
      · rw [if_neg hc]
        by_cases hdi : d = i
        · subst hdi
          refine Finset.prod_eq_zero (Finset.mem_univ ⟨0, hm⟩) ?_
          rw [Pi.single_eq_of_ne]
          intro heq
          have hv := congrArg Fin.val (congrFun heq (other ⟨0, hm⟩))
          dsimp [edgeLab'] at hv
          rw [dif_pos ⟨rfl, rfl⟩, dif_pos ⟨rfl, rfl⟩] at hv
          exact hc (Fin.ext hv)
        · let r_d : Fin m := eOther.symm ⟨d, hdi⟩
          have hr_d : other r_d = d := congrArg Subtype.val (eOther.apply_symm_apply ⟨d, hdi⟩)
          refine Finset.prod_eq_zero (Finset.mem_univ r_d) ?_
          rw [Pi.single_eq_of_ne]
          intro heq
          have hv := congrArg Fin.val (congrFun heq i)
          dsimp [edgeLab'] at hv
          have hni : ¬ (d = i ∧ i = other r_d) := fun h => hdi h.1
          rw [dif_neg hni, dif_pos ⟨hr_d.symm, rfl⟩, dif_neg hni, dif_pos ⟨hr_d.symm, rfl⟩] at hv
          exact hc (Fin.ext hv)
    · intro f_vec _ hnot
      have hex_ne : ∀ c : Fin 2, ∃ r : Fin m, f_vec r ≠ c := by
        intro c; by_contra hall; push Not at hall
        exact hnot (Finset.mem_map.mpr ⟨c, Finset.mem_univ _, funext fun r => (hall r).symm⟩)
      have hkill : f i (kronListV T_blk i (fun r => eEdge' i (other r) (f_vec r) i)) = 0 := by
        funext c
        change kronProdEval T_blk i (fun r => LinearMap.proj (edgeLab' i (other r) c i))
            (kronListV T_blk i fun r => eEdge' i (other r) (f_vec r) i) = 0
        erw [kronProdEval_kronListV]
        obtain ⟨r, hr⟩ := hex_ne c
        refine Finset.prod_eq_zero (Finset.mem_univ r) ?_
        change (Pi.single (edgeLab' i (other r) (f_vec r) i) (1 : K) :
            ((j : Fin n) → Fin (edgeDim i (other r) 2 i j)) → K)
          (edgeLab' i (other r) c i) = 0
        rw [Pi.single_eq_of_ne]
        intro heq
        have hv := congrArg Fin.val (congrFun heq (other r))
        dsimp [edgeLab'] at hv
        rw [dif_pos ⟨rfl, rfl⟩, dif_pos ⟨rfl, rfl⟩] at hv
        exact hr (Fin.ext hv.symm)
      dsimp only [T_star]
      rw [PiTensorProduct.map_tprod]
      exact (PiTensorProduct.tprod K).map_coord_zero i hkill
  have hleQ : TensorQ.le ((2 : ℕ) : TensorQ K n) (TensorQ.toQ T_star) := by
    rw [TensorQ.natCast_eq, TensorQ.le_toQ]
    exact h_le_star
  have hφ_le := φ.monotone' hleQ
  change φ ((2 : ℕ) : TensorQ K n) ≤ φ (TensorQ.toQ T_star) at hφ_le
  rw [map_natCast, show T_star = GTCP35.kronList T_blk from rfl, GTCP35.toQ_kronList, map_prod] at hφ_le
  have hprod_eq : (∏ r : Fin m, φ (TensorQ.toQ (T_blk r))) =
      (2 : ℝ) ^ (∑ r : Fin m, specWeight φ i (other r)) := by
    have hterm : ∀ r : Fin m, φ (TensorQ.toQ (T_blk r)) = (2 : ℝ) ^ specWeight φ i (other r) :=
      fun r => spec_edgeTensor_pow hn φ (hother_ne r).symm (by norm_num)
    rw [Finset.prod_congr rfl fun r _ => hterm r]
    rw [Real.rpow_sum_of_pos zero_lt_two]
  rw [hprod_eq] at hφ_le
  have h2_eq : ((2 : ℕ) : ℝ) = (2 : ℝ) ^ (1 : ℝ) := by norm_num
  rw [h2_eq] at hφ_le
  have hsum_ge : 1 ≤ ∑ r : Fin m, specWeight φ i (other r) := by
    by_contra hlt
    push Not at hlt
    have := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hlt
    linarith
  have hsum_eq : ∑ r : Fin m, specWeight φ i (other r) =
      ∑ j ∈ Finset.univ.erase i, specWeight φ i j := by
    symm
    refine Finset.sum_bij (fun j hj => eOther.symm ⟨j, Finset.ne_of_mem_erase hj⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun j₁ hj₁ j₂ hj₂ h => by
        have h1 := congrArg (fun r => (eOther r).1) h
        simp only [Equiv.apply_symm_apply] at h1
        exact h1)
      (fun r _ => ⟨other r, Finset.mem_erase.mpr ⟨hother_ne r, Finset.mem_univ _⟩,
        by dsimp only [other]; exact eOther.symm_apply_apply r⟩)
      (fun j hj => by dsimp only [other]; exact congrArg (specWeight φ i) (congrArg Subtype.val (eOther.apply_symm_apply ⟨j, Finset.ne_of_mem_erase hj⟩)).symm)
  rwa [hsum_eq] at hsum_ge

lemma tPhi_pos {K : Type u} [Field K] {n : ℕ} (hn : 1 < n) (hn3 : 3 ≤ n)
    (φ : Spec K n hn) : 0 < tPhi φ := by
  have hm_pos : (0 : ℝ) < (Nat.choose n 2 : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : 2 ≤ n)
  let upperPairs : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.1 < p.2
  have ht_eq : tPhi φ = (1 / (n.choose 2 : ℝ)) * ∑ p ∈ upperPairs, specWeight φ p.1 p.2 := by
    dsimp [tPhi, upperPairs]
    congr 1
    rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
  rw [ht_eq]
  refine mul_pos (one_div_pos.mpr hm_pos) ?_
  let i0 : Fin n := ⟨0, by omega⟩
  have hstar := specWeight_star_ge_one hn φ i0
  let emb0 : Fin n ↪ Fin n × Fin n := ⟨fun j => (i0, j), fun _ _ h => (Prod.mk.inj h).2⟩
  have hsub : (Finset.univ.erase i0).map emb0 ⊆ upperPairs := by
    intro p hp
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hp
    have hj_ne : j ≠ i0 := Finset.ne_of_mem_erase hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Nat.pos_of_ne_zero fun h0 => hj_ne (Fin.ext h0)⟩
  have hle_sum : ∑ j ∈ Finset.univ.erase i0, specWeight φ i0 j ≤
      ∑ p ∈ upperPairs, specWeight φ p.1 p.2 := by
    calc ∑ j ∈ Finset.univ.erase i0, specWeight φ i0 j
        = ∑ p ∈ (Finset.univ.erase i0).map emb0, specWeight φ p.1 p.2 := by
          rw [Finset.sum_map]; rfl
      _ ≤ ∑ p ∈ upperPairs, specWeight φ p.1 p.2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ =>
            (specWeight_bounds hn φ (Finset.mem_filter.mp hp).2.ne).1
  linarith

/-! ### 3. Weight-Induced Degeneration on `MME.TensorObj` -/

lemma degenerates_of_weights {K : Type u} [Field K] {d : ℕ}
    {κ : Fin d → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    (coeff : (∀ i, κ i) → K)
    (w : ∀ i : Fin d, κ i → ℤ)
    (hmin : ∀ idx : (∀ i, κ i), coeff idx ≠ 0 → (0 : ℤ) ≤ ∑ i : Fin d, w i (idx i)) :
    let V : Fin d → Type u := fun i => κ i → K
    let X₀ : TensorObj K d :=
      { V := V
        t := ∑ idx : (∀ i, κ i),
          if ∑ i : Fin d, w i (idx i) = 0 then
            coeff idx • tprod K (fun i => (Pi.single (idx i) (1 : K) : V i))
          else 0 }
    let Y : TensorObj K d :=
      { V := V
        t := ∑ idx : (∀ i, κ i),
          coeff idx • tprod K (fun i => (Pi.single (idx i) (1 : K) : V i)) }
    Degenerates X₀ Y := by
  intro V X₀ Y
  let M : Fin d → ℕ := fun i => ∑ x : κ i, (w i x).natAbs
  have hM_ge : ∀ (i : Fin d) (x : κ i), (0 : ℤ) ≤ (M i : ℤ) + w i x := fun i x => by
    have h1 : (w i x).natAbs ≤ M i :=
      Finset.single_le_sum (f := fun y => (w i y).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)
    have h2 : -(w i x).natAbs ≤ w i x := by omega
    omega
  let w' : ∀ i : Fin d, κ i → ℕ := fun i x => ((M i : ℤ) + w i x).toNat
  have hw'_coe : ∀ (i : Fin d) (x : κ i), (w' i x : ℤ) = (M i : ℤ) + w i x := fun i x =>
    Int.toNat_of_nonneg (hM_ge i x)
  let h₀ : ℕ := ∑ i : Fin d, M i
  have hsum_coe : ∀ idx : (∀ i, κ i),
      (∑ i : Fin d, w' i (idx i) : ℤ) = (h₀ : ℤ) + ∑ i : Fin d, w i (idx i) := fun idx => by
    push_cast [h₀]
    simp_rw [hw'_coe, Finset.sum_add_distrib]
  let E : ∀ (i : Fin d), κ i → V i →ₗ[K] V i := fun i x =>
    (LinearMap.proj x).smulRight (Pi.single x (1 : K))
  have hE_single : ∀ (i : Fin d) (x y : κ i),
      E i x (Pi.single y (1 : K) : V i) = if y = x then Pi.single x (1 : K) else 0 :=
    fun i x y => by
      change ((Pi.single y (1 : K) : κ i → K) x : K) • (Pi.single x (1 : K) : V i) = _
      rw [Pi.single_apply]
      split_ifs with h1 h2 h2
      · subst h1; simp
      · exact absurd h1.symm h2
      · exact absurd h2.symm h1
      · simp
  let Φ : PolyFamily X₀ Y :=
    { A := fun i => ∑ x : κ i, Finsupp.single (w' i x) (E i x) }
  have hΦ_single : ∀ (i : Fin d) (n : ℕ) (y : κ i),
      Φ.A i n (Pi.single y (1 : K) : V i) =
        if w' i y = n then (Pi.single y (1 : K) : V i) else 0 := fun i n y => by
    dsimp only [Φ]
    rw [Finsupp.coe_finsetSum, Finset.sum_apply, LinearMap.sum_apply]
    rw [Finset.sum_eq_single y]
    · rw [Finsupp.single_apply]
      split_ifs with hn
      · rw [hE_single, if_pos rfl]
      · simp
    · intro x _ hxy
      rw [Finsupp.single_apply]
      split_ifs with hn
      · rw [hE_single, if_neg hxy.symm]
      · simp
    · intro hy; exact absurd (Finset.mem_univ y) hy
  have hcoeff_eq : ∀ k : ℕ,
      Φ.coeff k = ∑ idx : (∀ i, κ i),
        if ∑ i : Fin d, w' i (idx i) = k then
          coeff idx • tprod K (fun i => (Pi.single (idx i) (1 : K) : V i))
        else 0 := fun k => by
    dsimp only [PolyFamily.coeff]
    have hY : Y.t = ∑ idx : (∀ i, κ i),
        coeff idx • tprod K (fun i => (Pi.single (idx i) (1 : K) : V i)) := rfl
    rw [hY]
    simp_rw [lm_sum, LinearMap.map_smul, PiTensorProduct.map_tprod, hΦ_single]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun idx _ => ?_
    let j_idx : Fin d → ℕ := fun i => w' i (idx i)
    by_cases hk : ∑ i : Fin d, w' i (idx i) = k
    · rw [if_pos hk]
      have hmem : j_idx ∈ Finset.Nat.antidiagonalTuple d k :=
        Finset.Nat.mem_antidiagonalTuple.mpr hk
      rw [Finset.sum_eq_single j_idx]
      · congr 1
        refine congrArg (PiTensorProduct.tprod K) (funext fun i => if_pos rfl)
      · intro j _ hj
        have hex : ∃ i : Fin d, j_idx i ≠ j i := by
          by_contra hall; push Not at hall; exact hj (funext hall).symm
        obtain ⟨i₀, hi₀⟩ := hex
        rw [(PiTensorProduct.tprod K).map_coord_zero i₀ (if_neg hi₀), smul_zero]
      · intro hnot; exact absurd hmem hnot
    · rw [if_neg hk]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hj_sum : ∑ i : Fin d, j i = k := Finset.Nat.mem_antidiagonalTuple.mp hj
      have hj_ne : j_idx ≠ j := fun h => hk (by simpa [j_idx, h] using hj_sum)
      have hex : ∃ i : Fin d, j_idx i ≠ j i := by
        by_contra hall; push Not at hall; exact hj_ne (funext hall)
      obtain ⟨i₀, hi₀⟩ := hex
      rw [(PiTensorProduct.tprod K).map_coord_zero i₀ (if_neg hi₀), smul_zero]
  refine ⟨h₀, Φ, fun k hk => ?_, ?_⟩
  · rw [hcoeff_eq k]
    refine Finset.sum_eq_zero fun idx _ => ?_
    split_ifs with hsum
    · by_cases hc : coeff idx = 0
      · simp [hc]
      · have hge := hmin idx hc
        have hcoe := hsum_coe idx
        have hsumZ : (∑ i : Fin d, w' i (idx i) : ℤ) = (k : ℤ) := by exact_mod_cast hsum
        omega
    · rfl
  · rw [hcoeff_eq h₀]
    change (∑ idx : (∀ i, κ i), if ∑ i : Fin d, w' i (idx i) = h₀ then _ else 0) =
      ∑ idx : (∀ i, κ i), if ∑ i : Fin d, w i (idx i) = 0 then _ else 0
    refine Finset.sum_congr rfl fun idx _ => ?_
    have hiff : (∑ i : Fin d, w' i (idx i) = h₀) ↔ (∑ i : Fin d, w i (idx i) = 0) := by
      have hcoe := hsum_coe idx
      constructor <;> intro h
      · have hZ : (∑ i : Fin d, w' i (idx i) : ℤ) = (h₀ : ℤ) := by exact_mod_cast h
        omega
      · have hZ : (∑ i : Fin d, w' i (idx i) : ℤ) = (h₀ : ℤ) := by omega
        exact_mod_cast hZ
    exact if_congr hiff rfl rfl

/-! ### 4. `polyMulTensor` Properties and `lemma_4_2` -/

lemma polyMulTensor_ne_zero {K : Type u} [Field K] {n : ℕ} (hn : 1 < n)
    (a : Fin (n - 1) → ℕ) (ha : ∀ j, 0 < a j) :
    (polyMulTensor K n a).t ≠ 0 := by
  let b : ∀ d : Fin n, Module.Basis (Fin (polyDims a d)) K ((polyMulTensor K n a).V d) :=
    fun d => Pi.basisFun K (Fin (polyDims a d))
  let B := Basis.piTensorProduct b
  let i₀ : (j : Fin (n - 1)) → Fin (a j) := fun j => ⟨0, ha j⟩
  let p₀ : ∀ d : Fin n, Fin (polyDims a d) := polyIdx a i₀
  intro h0
  have hrep : B.repr (polyMulTensor K n a).t p₀ = 0 := by rw [h0, map_zero, Finsupp.zero_apply]
  have hsum : B.repr (polyMulTensor K n a).t p₀ = 1 := by
    change B.repr (∑ i : ((j : Fin (n - 1)) → Fin (a j)),
        tprod K (fun d => (Pi.single (polyIdx a i d) (1 : K) : Fin (polyDims a d) → K))) p₀ = 1
    rw [map_sum, Finsupp.finsetSum_apply]
    have hterm : ∀ i : ((j : Fin (n - 1)) → Fin (a j)),
        B.repr (tprod K (fun d => (Pi.single (polyIdx a i d) (1 : K) : Fin (polyDims a d) → K))) p₀ =
          if i = i₀ then 1 else 0 := fun i => by
      erw [Basis.piTensorProduct_repr_tprod_apply]
      have hfac : ∀ d : Fin n,
          (b d).repr (Pi.single (polyIdx a i d) (1 : K) : Fin (polyDims a d) → K) (p₀ d) =
            if polyIdx a i d = p₀ d then 1 else 0 := fun d => by
        dsimp [b]
        erw [Pi.basisFun_repr, Pi.single_apply]
        exact if_congr eq_comm rfl rfl
      simp_rw [hfac]
      by_cases h : i = i₀
      · subst h; simp [p₀]
      · rw [if_neg h]
        have hex : ∃ j : Fin (n - 1), i j ≠ i₀ j := by
          by_contra hall; push Not at hall; exact h (funext hall)
        obtain ⟨j, hj⟩ := hex
        refine Finset.prod_eq_zero (Finset.mem_univ ⟨j.1, by omega⟩) ?_
        have hne : polyIdx a i ⟨j.1, by omega⟩ ≠ p₀ ⟨j.1, by omega⟩ := by
          intro heq
          have hv := congrArg Fin.val heq
          dsimp only [p₀, polyIdx] at hv
          simp only [j.2, ↓reduceDIte] at hv
          exact hj (Fin.ext hv)
        rw [if_neg hne]
    simp_rw [hterm]
    simp
  rw [hrep] at hsum
  exact zero_ne_one hsum

lemma polyMulTensor_perm_iso {K : Type u} [Field K] {n : ℕ} (hn3 : 3 ≤ n)
    (σ : Equiv.Perm (Fin (n - 1))) (a : Fin (n - 1) → ℕ) :
    let τ : Equiv.Perm (Fin n) :=
      { toFun := fun d => if hd : d.1 < n - 1 then ⟨(σ.symm ⟨d.1, hd⟩).1, by omega⟩ else d
        invFun := fun d => if hd : d.1 < n - 1 then ⟨(σ ⟨d.1, hd⟩).1, by omega⟩ else d
        left_inv := fun d => by
          by_cases hd : d.1 < n - 1
          · simp [hd, (σ.symm ⟨d.1, hd⟩).2]
          · simp [hd]
        right_inv := fun d => by
          by_cases hd : d.1 < n - 1
          · simp [hd, (σ ⟨d.1, hd⟩).2]
          · simp [hd] }
    TensorObj.Isomorphic (TensorObj.permObj τ (polyMulTensor K n a))
      (polyMulTensor K n (a ∘ σ)) := by
  intro τ
  have hdim_eq : ∀ d : Fin n, polyDims (a ∘ σ) d = polyDims a (τ.symm d) := fun d => by
    dsimp only [polyDims, τ]
    by_cases hd : d.1 < n - 1
    · have hτd : (τ.symm d).1 = (σ ⟨d.1, hd⟩).1 := by dsimp [τ]; rw [dif_pos hd]
      have hτd_lt : (τ.symm d).1 < n - 1 := hτd ▸ (σ ⟨d.1, hd⟩).2
      rw [dif_pos hd, dif_pos hτd_lt]
      exact congrArg a (Fin.ext hτd.symm)
    · have hτd : τ.symm d = d := by dsimp [τ]; rw [dif_neg hd]
      rw [dif_neg hd, hτd, dif_neg hd]
      congr 1
      exact (Fintype.sum_equiv σ (fun j => a (σ j) - 1) (fun j => a j - 1) fun _ => rfl)
  let fwd : ∀ d : Fin n,
      (TensorObj.permObj τ (polyMulTensor K n a)).V d →ₗ[K] (polyMulTensor K n (a ∘ σ)).V d :=
    fun d =>
      { toFun := fun g x => g (Fin.cast (hdim_eq d) x)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  let bwd : ∀ d : Fin n,
      (polyMulTensor K n (a ∘ σ)).V d →ₗ[K] (TensorObj.permObj τ (polyMulTensor K n a)).V d :=
    fun d =>
      { toFun := fun g x => g (Fin.cast (hdim_eq d).symm x)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  let idxEquiv : ((j : Fin (n - 1)) → Fin ((a ∘ σ) j)) ≃ ((j : Fin (n - 1)) → Fin (a j)) :=
    { toFun := fun i j => Fin.cast (by simp) (i (σ.symm j))
      invFun := fun i j => i (σ j)
      left_inv := fun i => funext fun j => by
        ext; simp only [Fin.val_cast]; exact congrArg (fun x => (i x).1) (σ.symm_apply_apply j)
      right_inv := fun i => funext fun j => by
        ext; simp only [Fin.val_cast]; exact congrArg (fun x => (i x).1) (σ.apply_symm_apply j) }
  have hbwd_t : PiTensorProduct.map bwd (polyMulTensor K n (a ∘ σ)).t =
      (TensorObj.permObj τ (polyMulTensor K n a)).t := by
    change PiTensorProduct.map bwd
        (∑ i : ((j : Fin (n - 1)) → Fin ((a ∘ σ) j)),
          tprod K (fun d => (Pi.single (polyIdx (a ∘ σ) i d) (1 : K) : Fin (polyDims (a ∘ σ) d) → K))) =
      PiTensorProduct.reindex K (polyMulTensor K n a).V τ
        (∑ i : ((j : Fin (n - 1)) → Fin (a j)),
          tprod K (fun d => (Pi.single (polyIdx a i d) (1 : K) : Fin (polyDims a d) → K)))
    rw [lm_sum, le_sum]
    refine Fintype.sum_equiv idxEquiv _ _ fun i => ?_
    erw [PiTensorProduct.map_tprod, PiTensorProduct.reindex_tprod]
    congr 1; funext d; funext x
    change (Pi.single (polyIdx (a ∘ σ) i d) (1 : K) : Fin (polyDims (a ∘ σ) d) → K)
        (Fin.cast (hdim_eq d).symm x) =
      (Pi.single (polyIdx a (idxEquiv i) (τ.symm d)) (1 : K) :
          Fin (polyDims a (τ.symm d)) → K) x
    have hidx_eq : Fin.cast (hdim_eq d) (polyIdx (a ∘ σ) i d) =
        polyIdx a (idxEquiv i) (τ.symm d) := by
      ext
      have hτ_symm : τ.symm d = if hd : d.1 < n - 1 then ⟨(σ ⟨d.1, hd⟩).1, by omega⟩ else d := rfl
      dsimp only [Fin.val_cast, polyIdx, idxEquiv]
      by_cases hd : d.1 < n - 1
      · have hτd : (τ.symm d).1 = (σ ⟨d.1, hd⟩).1 := by rw [hτ_symm, dif_pos hd]
        have hlt : (τ.symm d).1 < n - 1 := hτd ▸ (σ ⟨d.1, hd⟩).2
        rw [dif_pos hd, dif_pos hlt]
        have hsub : (⟨(τ.symm d).1, hlt⟩ : Fin (n - 1)) = σ ⟨d.1, hd⟩ := Fin.ext hτd
        rw [hsub]
        exact congrArg (fun x => (i x).1) (σ.symm_apply_apply ⟨d.1, hd⟩).symm
      · have hτd : τ.symm d = d := by rw [hτ_symm, dif_neg hd]
        rw [dif_neg hd, hτd, dif_neg hd]
        exact Fintype.sum_equiv σ (fun j => (i j : ℕ)) (fun j => (i (σ.symm j) : ℕ))
          fun j => congrArg (fun x => (i x).1) (σ.symm_apply_apply j).symm
    rw [← hidx_eq, Pi.single_apply, Pi.single_apply]
    have hiff : Fin.cast (hdim_eq d).symm x = polyIdx (a ∘ σ) i d ↔
        x = Fin.cast (hdim_eq d) (polyIdx (a ∘ σ) i d) := by
      constructor <;> intro h <;> ext <;> simpa using congrArg Fin.val h
    exact if_congr hiff rfl rfl
  refine ⟨⟨bwd, hbwd_t⟩, ⟨fwd, ?_⟩⟩
  rw [← hbwd_t, ← LinearMap.comp_apply, ← PiTensorProduct.map_comp]
  have hid : (fun d => (fwd d).comp (bwd d)) =
      fun d => (LinearMap.id : (polyMulTensor K n (a ∘ σ)).V d →ₗ[K] _) := by
    funext d; ext g; funext x; change g (Fin.cast (hdim_eq d).symm (Fin.cast (hdim_eq d) x)) = g x
    simp
  rw [hid, PiTensorProduct.map_id, LinearMap.id_apply]

private def polyMulLastEdgeEquiv {n : ℕ} (hn3 : 3 ≤ n) {b : ℕ} (hb : 0 < b) (d : Fin n) :
    ((j : Fin n) → Fin (edgeDim ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩ b d j)) ≃
      Fin (polyDims (Function.update (fun _ : Fin (n - 1) => 1) ⟨n - 2, by omega⟩ b) d) :=
  let u : Fin n := ⟨n - 2, by omega⟩
  let v : Fin n := ⟨n - 1, by omega⟩
  let a_b : Fin (n - 1) → ℕ := Function.update (fun _ => 1) ⟨n - 2, by omega⟩ b
  have huv : u ≠ v := fun h => by
    have := congrArg Fin.val h; dsimp [u, v] at this; omega
  have ha_b : ∀ j : Fin (n - 1), a_b j = if j.1 = n - 2 then b else 1 := fun j => by
    dsimp [a_b]
    by_cases hj : j = ⟨n - 2, by omega⟩
    · subst hj; simp
    · have hjv : j.1 ≠ n - 2 := fun h => hj (Fin.ext h)
      rw [Function.update_of_ne hj, if_neg hjv]
  have hout : 1 + ∑ j : Fin (n - 1), (a_b j - 1) = b := by
    rw [Finset.sum_eq_single ⟨n - 2, by omega⟩]
    · simp [ha_b]; omega
    · intro j _ hj
      have hjv : j.1 ≠ n - 2 := fun h => hj (Fin.ext h)
      simp [ha_b, hjv]
    · intro h; exact absurd (Finset.mem_univ _) h
  if hdu : d = u then
    have h1 : d.1 < n - 1 := by subst hdu; dsimp [u]; omega
    have hP : polyDims a_b d = b := by
      dsimp [polyDims]; rw [dif_pos h1, ha_b, if_pos (by subst hdu; rfl)]
    have hE : ∀ j : Fin n, edgeDim u v b d j = if j = v then b else 1 := fun j => by
      dsimp [edgeDim]; subst hdu
      by_cases hjv : j = v
      · simp only [hjv, true_and, true_or, ↓reduceIte]
      · have hne2 : ¬ (u = v ∧ j = u) := fun h => huv h.1
        simp only [hjv, and_false, hne2, or_self, ↓reduceIte]
    { toFun := fun p => Fin.cast hP.symm (Fin.cast (by rw [hE v, if_pos rfl]) (p v))
      invFun := fun x j =>
        if hjv : j = v then Fin.cast (by rw [hjv, hE v, if_pos rfl]) (Fin.cast hP x)
        else ⟨0, by rw [hE j, if_neg hjv]; omega⟩
      left_inv := fun p => by
        funext j; ext
        by_cases hjv : j = v
        · subst hjv; simp
        · have hdim1 : edgeDim u v b d j = 1 := by rw [hE j, if_neg hjv]
          have hp := Nat.lt_of_lt_of_eq (p j).2 hdim1
          simp [hjv]; omega
      right_inv := fun x => by ext; simp }
  else if hdv : d = v then
    have h1 : ¬ d.1 < n - 1 := by subst hdv; dsimp [v]; omega
    have hP : polyDims a_b d = b := by dsimp [polyDims]; rw [dif_neg h1, hout]
    have hE : ∀ j : Fin n, edgeDim u v b d j = if j = u then b else 1 := fun j => by
      dsimp [edgeDim]; subst hdv
      by_cases hju : j = u
      · simp only [hju, true_and, or_true, ↓reduceIte]
      · have hne1 : ¬ (v = u ∧ j = v) := fun h => huv h.1.symm
        simp only [hne1, hju, and_false, or_self, ↓reduceIte]
    { toFun := fun p => Fin.cast hP.symm (Fin.cast (by rw [hE u, if_pos rfl]) (p u))
      invFun := fun x j =>
        if hju : j = u then Fin.cast (by rw [hju, hE u, if_pos rfl]) (Fin.cast hP x)
        else ⟨0, by rw [hE j, if_neg hju]; omega⟩
      left_inv := fun p => by
        funext j; ext
        by_cases hju : j = u
        · subst hju; simp
        · have hdim1 : edgeDim u v b d j = 1 := by rw [hE j, if_neg hju]
          have hp := Nat.lt_of_lt_of_eq (p j).2 hdim1
          simp [hju]; omega
      right_inv := fun x => by ext; simp }
  else
    have h1 : d.1 < n - 1 := by
      have := d.2; have hnv : d.1 ≠ n - 1 := fun h => hdv (Fin.ext h); omega
    have hnu : d.1 ≠ n - 2 := fun h => hdu (Fin.ext h)
    have hP : polyDims a_b d = 1 := by dsimp [polyDims]; rw [dif_pos h1, ha_b, if_neg hnu]
    have hE : ∀ j : Fin n, edgeDim u v b d j = 1 := fun j => by
      simp only [edgeDim, hdu, hdv, false_and, or_self, ↓reduceIte]
    { toFun := fun _ => Fin.cast hP.symm 0
      invFun := fun _ _ => Fin.cast (hE _).symm 0
      left_inv := fun p => by
        funext j; ext
        have hp := Nat.lt_of_lt_of_eq (p j).2 (hE j)
        simp only [Fin.val_cast, Fin.val_zero]; omega
      right_inv := fun x => by
        ext
        have hx := Nat.lt_of_lt_of_eq x.2 hP
        simp only [Fin.val_cast, Fin.val_zero]; omega }

lemma polyMulTensor_last_edge_iso {K : Type u} [Field K] {n : ℕ} (hn3 : 3 ≤ n)
    {b : ℕ} (hb : 0 < b) :
    TensorObj.Isomorphic
      (polyMulTensor K n (Function.update (fun _ => 1) ⟨n - 2, by omega⟩ b))
      (edgeTensor K ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩ b) := by
  let u : Fin n := ⟨n - 2, by omega⟩
  let v : Fin n := ⟨n - 1, by omega⟩
  let a_b : Fin (n - 1) → ℕ := Function.update (fun _ => 1) ⟨n - 2, by omega⟩ b
  have huv : u ≠ v := fun h => by
    have := congrArg Fin.val h; dsimp [u, v] at this; omega
  have ha_b : ∀ j : Fin (n - 1), a_b j = if j.1 = n - 2 then b else 1 := fun j => by
    dsimp [a_b]
    by_cases hj : j = ⟨n - 2, by omega⟩
    · subst hj; simp only [Function.update_self, ↓reduceIte]
    · have hjv : j.1 ≠ n - 2 := fun h => hj (Fin.ext h)
      rw [Function.update_of_ne hj, if_neg hjv]
  let hdim_eq : ∀ d : Fin n,
      ((j : Fin n) → Fin (edgeDim u v b d j)) ≃ Fin (polyDims a_b d) :=
    polyMulLastEdgeEquiv hn3 hb
  let fwd : ∀ d : Fin n, (edgeTensor K u v b).V d →ₗ[K] (polyMulTensor K n a_b).V d := fun d =>
    { toFun := fun g x => g ((hdim_eq d).symm x)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let bwd : ∀ d : Fin n, (polyMulTensor K n a_b).V d →ₗ[K] (edgeTensor K u v b).V d := fun d =>
    { toFun := fun g p => g (hdim_eq d p)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let iEquiv : Fin b ≃ ((j : Fin (n - 1)) → Fin (a_b j)) :=
    { toFun := fun c j =>
        if hj : j.1 = n - 2 then Fin.cast (by rw [ha_b j, if_pos hj]) c
        else ⟨0, by rw [ha_b j, if_neg hj]; omega⟩
      invFun := fun i => Fin.cast (by rw [ha_b ⟨n - 2, by omega⟩, if_pos rfl]) (i ⟨n - 2, by omega⟩)
      left_inv := fun c => by ext; simp only [Fin.val_cast, ↓reduceDIte]
      right_inv := fun i => by
        funext j; ext
        by_cases hj : j.1 = n - 2
        · have hj_eq : j = ⟨n - 2, by omega⟩ := Fin.ext hj
          simp only [hj, ↓reduceDIte, Fin.val_cast]
          exact congrArg (fun x => (i x).1) hj_eq.symm
        · have hdim1 : a_b j = 1 := by rw [ha_b j, if_neg hj]
          have hi := Nat.lt_of_lt_of_eq (i j).2 hdim1
          simp only [hj, ↓reduceDIte]; omega }
  have hlab_eq : ∀ (c : Fin b) (d : Fin n),
      hdim_eq d (edgeLab' u v c d) = polyIdx a_b (iEquiv c) d := fun c d => by
    ext
    by_cases hdu : d = u
    · have hlhs : (hdim_eq d (edgeLab' u v c d)).1 = c.1 := by
        dsimp only [hdim_eq, polyMulLastEdgeEquiv]
        rw [dif_pos hdu]
        change (edgeLab' u v c d v).1 = c.1
        dsimp only [edgeLab']
        rw [dif_pos (⟨hdu, rfl⟩ : d = u ∧ v = v)]
        rfl
      have h1 : d.1 < n - 1 := by subst hdu; dsimp [u]; omega
      have hd_eq : d.1 = n - 2 := by subst hdu; rfl
      rw [hlhs]
      dsimp only [polyIdx]
      rw [dif_pos h1]
      simp only [iEquiv, Equiv.coe_fn_mk, hd_eq, ↓reduceDIte, Fin.val_cast]
    · by_cases hdv : d = v
      · have hlhs : (hdim_eq d (edgeLab' u v c d)).1 = c.1 := by
          dsimp only [hdim_eq, polyMulLastEdgeEquiv]
          rw [dif_neg hdu, dif_pos hdv]
          change (edgeLab' u v c d u).1 = c.1
          have hni : ¬ (d = u ∧ u = v) := fun h => hdu h.1
          dsimp only [edgeLab']
          rw [dif_neg hni, dif_pos (⟨hdv, rfl⟩ : d = v ∧ u = u)]
          rfl
        have h1 : ¬ d.1 < n - 1 := by subst hdv; dsimp [v]; omega
        rw [hlhs]
        simp only [polyIdx, dif_neg h1]
        rw [Finset.sum_eq_single ⟨n - 2, by omega⟩]
        · simp only [iEquiv, Equiv.coe_fn_mk, ↓reduceDIte, Fin.val_cast]
        · intro j _ hj
          have hjv : j.1 ≠ n - 2 := fun h => hj (Fin.ext h)
          simp only [iEquiv, Equiv.coe_fn_mk, dif_neg hjv]
        · intro h; exact absurd (Finset.mem_univ _) h
      · dsimp only [hdim_eq, polyMulLastEdgeEquiv]
        rw [dif_neg hdu, dif_neg hdv]
        have h1 : d.1 < n - 1 := by
          have := d.2; have hnv : d.1 ≠ n - 1 := fun h => hdv (Fin.ext h); omega
        have hnu : d.1 ≠ n - 2 := fun h => hdu (Fin.ext h)
        dsimp only [polyIdx]; rw [dif_pos h1]; dsimp only [iEquiv, Equiv.coe_fn_mk]; rw [dif_neg hnu]
        simp only [Fin.val_cast, Fin.val_zero]
  have hfwd_t : PiTensorProduct.map fwd (edgeTensor K u v b).t = (polyMulTensor K n a_b).t := by
    rw [edgeTensor_t_eq' u v huv]
    change PiTensorProduct.map fwd (∑ c : Fin b, tprod K (eEdge' (K := K) u v c)) =
      ∑ i : ((j : Fin (n - 1)) → Fin (a_b j)),
        tprod K (fun d => (Pi.single (polyIdx a_b i d) (1 : K) : Fin (polyDims a_b d) → K))
    rw [lm_sum]
    refine Fintype.sum_equiv iEquiv _ _ fun c => ?_
    rw [PiTensorProduct.map_tprod]
    congr 1; funext d; funext x
    change (Pi.single (edgeLab' u v c d) (1 : K) :
        ((j : Fin n) → Fin (edgeDim u v b d j)) → K) ((hdim_eq d).symm x) =
      (Pi.single (polyIdx a_b (iEquiv c) d) (1 : K) : Fin (polyDims a_b d) → K) x
    rw [← hlab_eq c d, Pi.single_apply, Pi.single_apply]
    exact if_congr (Equiv.symm_apply_eq (hdim_eq d)) rfl rfl
  refine ⟨⟨fwd, hfwd_t⟩, ⟨bwd, ?_⟩⟩
  rw [← hfwd_t, ← LinearMap.comp_apply, ← PiTensorProduct.map_comp]
  have hid : (fun d => (bwd d).comp (fwd d)) =
      fun d => (LinearMap.id : (edgeTensor K u v b).V d →ₗ[K] _) := by
    funext d; ext g; funext p; change g ((hdim_eq d).symm (hdim_eq d p)) = g p; rw [Equiv.symm_apply_apply]
  rw [hid, PiTensorProduct.map_id, LinearMap.id_apply]

theorem lem_profile_basic {K : Type u} [Field K] {n : ℕ} (hn : 1 < n) (hn3 : 3 ≤ n)
    (φ : Spec K n hn) :
    (∀ a : Fin (n - 1) → ℕ, (∀ j, 0 < a j) → 0 < profile φ a) ∧
    (∀ (σ : Equiv.Perm (Fin (n - 1))) (a : Fin (n - 1) → ℕ), (∀ j, 0 < a j) →
      profile φ (a ∘ σ) = profile φ a) ∧
    (∀ b : ℕ, 0 < b →
      profile φ (Function.update (fun _ => 1) ⟨n - 2, by omega⟩ b) = (b : ℝ)) ∧
    (∀ a : Fin (n - 1) → ℕ, (∀ j, 0 < a j) →
      profile φ a ≤ ((1 + ∑ j, (a j - 1) : ℕ) : ℝ) ^ (1 / tPhi φ)) := by
  have ht_pos : 0 < tPhi φ := tPhi_pos hn hn3 φ
  have hnf_pos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hfac_ge1 : ∀ (a : Fin (n - 1) → ℕ) (ha : ∀ j, 0 < a j) (π : Equiv.Perm (Fin n)),
      1 ≤ permuteSpectralPoint φ π (TensorQ.toQ (polyMulTensor K n a)) := fun a ha π => by
    rw [permuteSpectralPoint_toQ]
    refine spec_apply_ge_one_of_t_ne_zero (K := K) hn φ _ ?_
    intro h0
    apply polyMulTensor_ne_zero (K := K) hn a ha
    have hre := congrArg (PiTensorProduct.reindex K (polyMulTensor K n a).V π).symm h0
    simpa using hre
  refine ⟨fun a ha => ?_, fun σ a ha => ?_, fun b hb => ?_, fun a ha => ?_⟩
  · dsimp [profile]
    refine Real.rpow_pos_of_pos (Finset.prod_pos fun π _ => ?_) _
    have := hfac_ge1 a ha π
    rw [permuteSpectralPoint_toQ] at this
    exact lt_of_lt_of_le zero_lt_one this
  · dsimp only [profile]
    congr 1
    let τ : Equiv.Perm (Fin n) :=
      { toFun := fun d => if hd : d.1 < n - 1 then ⟨(σ.symm ⟨d.1, hd⟩).1, by omega⟩ else d
        invFun := fun d => if hd : d.1 < n - 1 then ⟨(σ ⟨d.1, hd⟩).1, by omega⟩ else d
        left_inv := fun d => by
          by_cases hd : d.1 < n - 1
          · simp [hd, (σ.symm ⟨d.1, hd⟩).2]
          · simp [hd]
        right_inv := fun d => by
          by_cases hd : d.1 < n - 1
          · simp [hd, (σ ⟨d.1, hd⟩).2]
          · simp [hd] }
    have hperm_iso := polyMulTensor_perm_iso (K := K) hn3 σ a
    have hterm : ∀ π : Equiv.Perm (Fin n),
        φ (TensorQ.toQ (TensorObj.permObj π (polyMulTensor K n (a ∘ σ)))) =
          φ (TensorQ.toQ (TensorObj.permObj (π * τ) (polyMulTensor K n a))) := fun π => by
      congr 1
      have h1 : TensorObj.Isomorphic (TensorObj.permObj π (polyMulTensor K n (a ∘ σ)))
          (TensorObj.permObj π (TensorObj.permObj τ (polyMulTensor K n a))) :=
        TensorObj.permObj_isomorphic π hperm_iso.symm
      exact Quotient.sound (h1.trans (permObj_comp_iso π τ (polyMulTensor K n a)))
    simp_rw [hterm]
    exact Fintype.prod_equiv (Equiv.mulRight τ)
      (fun π => φ (TensorQ.toQ (TensorObj.permObj (π * τ) (polyMulTensor K n a))))
      (fun π => φ (TensorQ.toQ (TensorObj.permObj π (polyMulTensor K n a))))
      fun _ => rfl
  · set a_b := Function.update (fun _ : Fin (n - 1) => 1) ⟨n - 2, by omega⟩ b
    let u₀ : Fin n := ⟨n - 2, by omega⟩
    let v₀ : Fin n := ⟨n - 1, by omega⟩
    have huv₀ : u₀ ≠ v₀ := fun h => by
      have := congrArg Fin.val h; dsimp [u₀, v₀] at this; omega
    have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
    have hprod_eq : (∏ π : Equiv.Perm (Fin n),
        φ (TensorQ.toQ (TensorObj.permObj π (polyMulTensor K n a_b)))) =
        (b : ℝ) ^ ((n.factorial : ℝ) * tPhi φ) := by
      have h1 : ∀ π : Equiv.Perm (Fin n),
          φ (TensorQ.toQ (TensorObj.permObj π (polyMulTensor K n a_b))) =
            (b : ℝ) ^ specWeight (permuteSpectralPoint φ π) u₀ v₀ := fun π => by
        rw [← permuteSpectralPoint_toQ]
        have hisoQ : TensorQ.toQ (polyMulTensor K n a_b) = TensorQ.toQ (edgeTensor K u₀ v₀ b) :=
          Quotient.sound (polyMulTensor_last_edge_iso (K := K) hn3 hb)
        rw [hisoQ]
        exact spec_edgeTensor_pow hn (permuteSpectralPoint φ π) huv₀ hb
      simp_rw [h1, ← Real.rpow_sum_of_pos hb_pos, sum_perm_specWeight hn hn3 φ huv₀]
    dsimp only [profile]
    rw [hprod_eq, ← Real.rpow_mul hb_pos.le,
      mul_one_div_cancel (mul_pos hnf_pos ht_pos).ne', Real.rpow_one]
  · set D := 1 + ∑ j, (a j - 1)
    have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
    have hdeg : Degenerates (polyMulTensor K n a) (TensorObj.diagObj K n D) :=
      GTCP34Sol.degenerates_polyMulTensor hn a ha
    have hle_D : ∀ π : Equiv.Perm (Fin n),
        φ (TensorQ.toQ (TensorObj.permObj π (polyMulTensor K n a))) ≤ (D : ℝ) := fun π => by
      have hφ := GTCP34Sol.degenerates_spec_le hn hdeg (permuteSpectralPoint φ π)
      rw [permuteSpectralPoint_toQ, ← TensorQ.natCast_eq, map_natCast] at hφ
      exact hφ
    have hprod_le : (∏ π : Equiv.Perm (Fin n),
        φ (TensorQ.toQ (TensorObj.permObj π (polyMulTensor K n a)))) ≤ (D : ℝ) ^ n.factorial := by
      have hs_le : ∀ s : Finset (Equiv.Perm (Fin n)),
          (∏ π ∈ s, φ (TensorQ.toQ (TensorObj.permObj π (polyMulTensor K n a)))) ≤ (D : ℝ) ^ s.card := by
        intro s
        classical
        induction s using Finset.induction_on with
        | empty => simp only [Finset.prod_empty, Finset.card_empty, pow_zero, le_refl]
        | insert π s hπ ih =>
          rw [Finset.prod_insert hπ, Finset.card_insert_of_notMem hπ, pow_succ']
          exact mul_le_mul (hle_D π) ih
            (Finset.prod_nonneg fun q _ => MME.AsymptoticSpectrumPoint.nonneg φ _) hD_pos.le
      simpa [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] using hs_le Finset.univ
    dsimp [profile]
    calc (∏ π : Equiv.Perm (Fin n),
          φ (TensorQ.toQ (TensorObj.permObj π (polyMulTensor K n a)))) ^
            (1 / ((n.factorial : ℝ) * tPhi φ))
        ≤ ((D : ℝ) ^ n.factorial) ^ (1 / ((n.factorial : ℝ) * tPhi φ)) :=
          Real.rpow_le_rpow
            (Finset.prod_nonneg fun π _ => MME.AsymptoticSpectrumPoint.nonneg φ _)
            hprod_le (one_div_nonneg.mpr (mul_pos hnf_pos ht_pos).le)
      _ = (D : ℝ) ^ (1 / tPhi φ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hD_pos.le]
          congr 1
          field_simp [hnf_pos.ne', ht_pos.ne']

private lemma polyMul_map_embed {K : Type u} [Field K] {n : ℕ}
    (a : Fin (n - 1) → ℕ) (tgtDims : Fin n → ℕ)
    (g : ∀ d : Fin n, (polyMulTensor K n a).V d →ₗ[K] (Fin (tgtDims d) → K))
    (emb : ((j : Fin (n - 1)) → Fin (a j)) ↪ (∀ d : Fin n, Fin (tgtDims d)))
    (hg_single : ∀ i d, g d (Pi.single (polyIdx a i d) (1 : K)) = Pi.single (emb i d) (1 : K))
    (f : (∀ d : Fin n, Fin (tgtDims d)) → PiTensorProduct K (fun d => Fin (tgtDims d) → K))
    (hf_mem : ∀ i, tprod K (fun d => (Pi.single (emb i d) (1 : K) : Fin (tgtDims d) → K)) = f (emb i))
    (hf_not : ∀ idx, idx ∉ Finset.univ.map emb → f idx = 0) :
    PiTensorProduct.map g (polyMulTensor K n a).t =
      ∑ idx : (∀ d : Fin n, Fin (tgtDims d)), f idx := by
  change PiTensorProduct.map g (∑ i : ((j : Fin (n - 1)) → Fin (a j)),
      tprod K (fun d => (Pi.single (polyIdx a i d) (1 : K) : (polyMulTensor K n a).V d))) = _
  rw [lm_sum]
  have heach : ∀ i, PiTensorProduct.map g
      (PiTensorProduct.tprod K (fun d => (Pi.single (polyIdx a i d) (1 : K) : (polyMulTensor K n a).V d))) = f (emb i) := fun i => by
    erw [PiTensorProduct.map_tprod]
    exact (congrArg (PiTensorProduct.tprod K) (funext (hg_single i))).trans (hf_mem i)
  rw [Finset.sum_congr rfl fun i _ => heach i, ← Finset.sum_map Finset.univ emb f]
  exact Finset.sum_subset (Finset.subset_univ _) (fun idx _ h => hf_not idx h)

end GTCP4Base

namespace GTCP45

open MME GraphTensorCP GTCP4Base

/-! ### 5. Binary Splitting Matrices and Concavity Degeneration (`lemma_4_4`, `lemma_4_5`) -/

def bsMat (K : Type u) [CommRing K] (d : ℕ) :
    Matrix (Fin ((d + 1) * 2)) (Fin ((d + 2) + d)) K :=
  Matrix.of fun row col =>
    let p := finProdFinEquiv.symm row
    match finSumFinEquiv.symm col with
    | .inl r =>
      if r.1 ≤ d then
        if p.2.1 = 0 ∧ p.1.1 = r.1 then 1 else 0
      else
        if p.2.1 = 1 ∧ p.1.1 = d then 1 else 0
    | .inr j =>
      if p.2.1 = 1 ∧ p.1.1 = j.1 then 1
      else if p.2.1 = 0 ∧ p.1.1 = j.1 + 1 then -1
      else 0

def bsInvMat (K : Type u) [CommRing K] (d : ℕ) :
    Matrix (Fin ((d + 2) + d)) (Fin ((d + 1) * 2)) K :=
  Matrix.of fun row col =>
    let p := finProdFinEquiv.symm col
    match finSumFinEquiv.symm row with
    | .inl r =>
      if p.2.1 = 0 then
        if r.1 = p.1.1 then 1 else 0
      else
        if r.1 = p.1.1 + 1 then 1 else 0
    | .inr j =>
      if p.2.1 = 1 ∧ j.1 = p.1.1 then 1 else 0

lemma bsMat_inl (K : Type u) [CommRing K] (d : ℕ)
    (row : Fin ((d + 1) * 2)) (r : Fin (d + 2)) :
    bsMat K d row (finSumFinEquiv (.inl r)) =
      let p := finProdFinEquiv.symm row
      if r.1 ≤ d then (if p.2.1 = 0 ∧ p.1.1 = r.1 then 1 else 0)
      else (if p.2.1 = 1 ∧ p.1.1 = d then 1 else 0) := by
  rw [bsMat, Matrix.of_apply, Equiv.symm_apply_apply]

lemma bsMat_inr (K : Type u) [CommRing K] (d : ℕ)
    (row : Fin ((d + 1) * 2)) (j : Fin d) :
    bsMat K d row (finSumFinEquiv (.inr j)) =
      let p := finProdFinEquiv.symm row
      if p.2.1 = 1 ∧ p.1.1 = j.1 then 1
      else if p.2.1 = 0 ∧ p.1.1 = j.1 + 1 then -1
      else 0 := by
  rw [bsMat, Matrix.of_apply, Equiv.symm_apply_apply]

lemma bsInvMat_inl (K : Type u) [CommRing K] (d : ℕ)
    (r : Fin (d + 2)) (col : Fin ((d + 1) * 2)) :
    bsInvMat K d (finSumFinEquiv (.inl r)) col =
      let p := finProdFinEquiv.symm col
      if p.2.1 = 0 then (if r.1 = p.1.1 then 1 else 0)
      else (if r.1 = p.1.1 + 1 then 1 else 0) := by
  rw [bsInvMat, Matrix.of_apply, Equiv.symm_apply_apply]

lemma bsInvMat_inr (K : Type u) [CommRing K] (d : ℕ)
    (j : Fin d) (col : Fin ((d + 1) * 2)) :
    bsInvMat K d (finSumFinEquiv (.inr j)) col =
      let p := finProdFinEquiv.symm col
      if p.2.1 = 1 ∧ j.1 = p.1.1 then 1 else 0 := by
  rw [bsInvMat, Matrix.of_apply, Equiv.symm_apply_apply]

lemma bs_4case_eval (K : Type u) [CommRing K] {d_in d_out t_sh : ℕ}
    (ht_le : d_in + t_sh ≤ d_out)
    (u_sum : Fin (d_in + 2) ⊕ Fin d_in) (v_sum : Fin (d_out + 2) ⊕ Fin d_out) :
    (∑ i' : Fin (d_in + 1), ∑ α : Fin 2,
      bsMat K d_in (finProdFinEquiv (i', α)) (finSumFinEquiv u_sum) *
        bsInvMat K d_out (finSumFinEquiv v_sum)
          (finProdFinEquiv (⟨i'.1 + t_sh, by have := i'.2; omega⟩, α))) =
      match u_sum, v_sum with
      | .inl i, .inl r => if r.1 = i.1 + t_sh then 1 else 0
      | .inr _, .inl _ => 0
      | .inr j, .inr r => if r.1 = j.1 + t_sh then 1 else 0
      | .inl i, .inr r =>
        if i.1 = d_in + 1 ∧ d_in + t_sh < d_out ∧ r.1 = d_in + t_sh then 1 else 0 := by
  rcases u_sum with i | j <;> rcases v_sum with r | r <;> dsimp only
  · by_cases hi_le : i.1 ≤ d_in
    · rw [Finset.sum_eq_single ⟨i.1, by omega⟩]
      · rw [Fin.sum_univ_two, bsMat_inl, bsInvMat_inl, bsMat_inl, bsInvMat_inl]
        simp only [Equiv.symm_apply_apply, if_pos hi_le, Fin.val_zero, Fin.val_one,
          true_and, and_self, ↓reduceIte, one_ne_zero, false_and, one_mul, zero_mul, add_zero]
      · intro i' _ hi_ne
        rw [Fin.sum_univ_two, bsMat_inl, bsMat_inl]
        have hne : i'.1 ≠ i.1 := Fin.val_ne_of_ne hi_ne
        simp only [Equiv.symm_apply_apply, if_pos hi_le, Fin.val_zero, Fin.val_one,
          hne, and_false, ↓reduceIte, zero_mul, add_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hi_eq : i.1 = d_in + 1 := by have := i.2; omega
      rw [Finset.sum_eq_single ⟨d_in, by omega⟩]
      · rw [Fin.sum_univ_two, bsMat_inl, bsInvMat_inl, bsMat_inl, bsInvMat_inl]
        simp only [Equiv.symm_apply_apply, if_neg hi_le, Fin.val_zero, Fin.val_one,
          zero_ne_one, one_ne_zero, false_and, ↓reduceIte, and_self, zero_mul, one_mul, zero_add]
        have h1 : (r.1 = d_in + t_sh + 1) ↔ (r.1 = i.1 + t_sh) := by omega
        by_cases hc : r.1 = d_in + t_sh + 1
        · rw [if_pos hc, if_pos (h1.mp hc)]
        · rw [if_neg hc, if_neg (mt h1.mpr hc)]
      · intro i' _ hi_ne
        rw [Fin.sum_univ_two, bsMat_inl, bsMat_inl]
        have hne : i'.1 ≠ d_in := Fin.val_ne_of_ne hi_ne
        simp only [Equiv.symm_apply_apply, if_neg hi_le, Fin.val_zero, Fin.val_one,
          zero_ne_one, hne, and_false, ↓reduceIte, zero_mul, add_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
  · by_cases hi_le : i.1 ≤ d_in
    · have hnot : ¬ (i.1 = d_in + 1 ∧ d_in + t_sh < d_out ∧ r.1 = d_in + t_sh) := by omega
      rw [if_neg hnot]
      refine Finset.sum_eq_zero fun i' _ => ?_
      rw [Fin.sum_univ_two, bsMat_inl, bsInvMat_inr, bsMat_inl, bsInvMat_inr]
      simp only [Equiv.symm_apply_apply, if_pos hi_le, Fin.val_zero, Fin.val_one,
        zero_ne_one, one_ne_zero, false_and, ↓reduceIte, mul_zero, zero_mul, add_zero]
    · have hi_eq : i.1 = d_in + 1 := by have := i.2; omega
      rw [Finset.sum_eq_single ⟨d_in, by omega⟩]
      · rw [Fin.sum_univ_two, bsMat_inl, bsInvMat_inr, bsMat_inl, bsInvMat_inr]
        simp only [Equiv.symm_apply_apply, if_neg hi_le, Fin.val_zero, Fin.val_one,
          zero_ne_one, false_and, ↓reduceIte, and_self, zero_mul, one_mul, zero_add, true_and]
        have hr_lt : r.1 < d_out := r.2
        have hiff : (r.1 = d_in + t_sh) ↔
            (i.1 = d_in + 1 ∧ d_in + t_sh < d_out ∧ r.1 = d_in + t_sh) := by
          constructor <;> intro h <;> omega
        by_cases hc : r.1 = d_in + t_sh
        · rw [if_pos hc, if_pos (hiff.mp hc)]
        · rw [if_neg hc, if_neg (mt hiff.mpr hc)]
      · intro i' _ hi_ne
        rw [Fin.sum_univ_two, bsMat_inl, bsMat_inl]
        have hne : i'.1 ≠ d_in := Fin.val_ne_of_ne hi_ne
        simp only [Equiv.symm_apply_apply, if_neg hi_le, Fin.val_zero, Fin.val_one,
          zero_ne_one, hne, and_false, ↓reduceIte, zero_mul, add_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
  · have hsplit : ∀ i' : Fin (d_in + 1),
        ∑ α : Fin 2,
          bsMat K d_in (finProdFinEquiv (i', α)) (finSumFinEquiv (.inr j)) *
            bsInvMat K d_out (finSumFinEquiv (.inl r))
              (finProdFinEquiv (⟨i'.1 + t_sh, by have := i'.2; omega⟩, α)) =
          (if i'.1 = j.1 + 1 ∧ r.1 = j.1 + 1 + t_sh then (-1 : K) else 0) +
          (if i'.1 = j.1 ∧ r.1 = j.1 + 1 + t_sh then (1 : K) else 0) := by
      intro i'
      rw [Fin.sum_univ_two, bsMat_inr, bsInvMat_inl, bsMat_inr, bsInvMat_inl]
      dsimp only
      simp only [Equiv.symm_apply_apply, Fin.val_zero, Fin.val_one, zero_ne_one,
        false_and, ↓reduceIte, true_and, one_ne_zero]
      by_cases h1 : i'.1 = j.1 + 1 <;> by_cases h2 : i'.1 = j.1 <;>
        by_cases h3 : r.1 = j.1 + 1 + t_sh
      · exfalso; omega
      · exfalso; omega
      · rw [if_pos (show r.1 = i'.1 + t_sh by omega)]
        simp only [h1, h3, ↓reduceIte, and_self, neg_one_mul,
          show (j.1 + 1 ≠ j.1) from by omega, zero_mul, add_zero, false_and]
      · rw [if_neg (show r.1 ≠ i'.1 + t_sh by omega)]
        simp only [h1, h3, ↓reduceIte, and_false, mul_zero,
          show (j.1 + 1 ≠ j.1) from by omega, zero_mul, add_zero]
      · rw [if_pos (show r.1 = i'.1 + t_sh + 1 by omega)]
        simp only [h2, h3, ↓reduceIte, and_self, one_mul,
          show (j.1 ≠ j.1 + 1) from by omega, zero_mul, zero_add, false_and]
      · rw [if_neg (show r.1 ≠ i'.1 + t_sh + 1 by omega)]
        simp only [h2, h3, ↓reduceIte, and_false, mul_zero,
          show (j.1 ≠ j.1 + 1) from by omega, zero_mul, add_zero]
      · simp only [h1, h2, ↓reduceIte, false_and, zero_mul, add_zero]
      · simp only [h1, h2, ↓reduceIte, false_and, zero_mul, add_zero]
    rw [Finset.sum_congr rfl fun i' _ => hsplit i', Finset.sum_add_distrib]
    have hs1 : ∑ i' : Fin (d_in + 1),
        (if i'.1 = j.1 + 1 ∧ r.1 = j.1 + 1 + t_sh then (-1 : K) else 0) =
        if r.1 = j.1 + 1 + t_sh then -1 else 0 := by
      rw [Finset.sum_eq_single ⟨j.1 + 1, by have := j.2; omega⟩]
      · simp only [true_and]
      · intro i' _ hi
        have hne : i'.1 ≠ j.1 + 1 := Fin.val_ne_of_ne hi
        rw [if_neg (fun h => hne h.1)]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hs2 : ∑ i' : Fin (d_in + 1),
        (if i'.1 = j.1 ∧ r.1 = j.1 + 1 + t_sh then (1 : K) else 0) =
        if r.1 = j.1 + 1 + t_sh then 1 else 0 := by
      rw [Finset.sum_eq_single ⟨j.1, by have := j.2; omega⟩]
      · simp only [true_and]
      · intro i' _ hi
        have hne : i'.1 ≠ j.1 := Fin.val_ne_of_ne hi
        rw [if_neg (fun h => hne h.1)]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hs1, hs2]
    by_cases h3 : r.1 = j.1 + 1 + t_sh
    · rw [if_pos h3, if_pos h3, neg_add_cancel]
    · rw [if_neg h3, if_neg h3, add_zero]
  · rw [Finset.sum_eq_single ⟨j.1, by have := j.2; omega⟩]
    · rw [Fin.sum_univ_two, bsMat_inr, bsInvMat_inr, bsMat_inr, bsInvMat_inr]
      simp only [Equiv.symm_apply_apply, Fin.val_zero, Fin.val_one, zero_ne_one,
        false_and, ↓reduceIte, mul_zero, one_mul, true_and,
        show (j.1 ≠ j.1 + 1) from by omega, zero_add]
    · intro i' _ hi_ne
      rw [Fin.sum_univ_two, bsMat_inr, bsInvMat_inr, bsMat_inr, bsInvMat_inr]
      have hne : i'.1 ≠ j.1 := Fin.val_ne_of_ne hi_ne
      simp only [Equiv.symm_apply_apply, Fin.val_zero, Fin.val_one, zero_ne_one,
        one_ne_zero, false_and, ↓reduceIte, mul_zero, zero_mul, true_and, hne,
        and_false, add_zero]
    · intro h; exact absurd (Finset.mem_univ _) h

private def concExtendLast {n : ℕ} (a_sh : Fin (n - 2) → ℕ) (x : ℕ) : Fin (n - 1) → ℕ :=
  fun j => if hj : j.1 < n - 2 then a_sh ⟨j.1, hj⟩ else x

private def concTgtDims {n : ℕ} (hn3 : 3 ≤ n) (a_sh : Fin (n - 2) → ℕ) (b : ℕ) : Fin n → ℕ :=
  let u : Fin n := ⟨n - 2, by omega⟩
  let S_deg : ℕ := ∑ j : Fin (n - 2), (a_sh j - 1)
  let d_in : ℕ := b - 1
  let d_out : ℕ := S_deg + b - 1
  fun d =>
    if hd : d.1 < n - 2 then a_sh ⟨d.1, hd⟩
    else if d = u then (d_in + 2) + d_in
    else (d_out + 2) + d_out

private lemma concTgtDims_u {n : ℕ} (hn3 : 3 ≤ n) (a_sh : Fin (n - 2) → ℕ) (b : ℕ) :
    concTgtDims hn3 a_sh b ⟨n - 2, by omega⟩ = ((b - 1) + 2) + (b - 1) := by
  dsimp [concTgtDims]; rw [dif_neg (by omega), if_pos rfl]

private lemma concTgtDims_v {n : ℕ} (hn3 : 3 ≤ n) (a_sh : Fin (n - 2) → ℕ) (b : ℕ) :
    concTgtDims hn3 a_sh b ⟨n - 1, by omega⟩ =
      (((∑ j : Fin (n - 2), (a_sh j - 1)) + b - 1) + 2) +
      ((∑ j : Fin (n - 2), (a_sh j - 1)) + b - 1) := by
  have huv : (⟨n - 2, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := fun h => by
    simp only [Fin.mk.injEq] at h; omega
  have hnot : ¬ (⟨n - 1, by omega⟩ : Fin n).1 < n - 2 := by dsimp; omega
  dsimp [concTgtDims]; rw [dif_neg hnot, if_neg huv.symm]

private def concW {n : ℕ} (hn3 : 3 ≤ n) (a_sh : Fin (n - 2) → ℕ) (b : ℕ) :
    ∀ d : Fin n, Fin (concTgtDims hn3 a_sh b d) → ℤ :=
  let u : Fin n := ⟨n - 2, by omega⟩
  let v : Fin n := ⟨n - 1, by omega⟩
  let S_deg : ℕ := ∑ j : Fin (n - 2), (a_sh j - 1)
  let d_in : ℕ := b - 1
  let d_out : ℕ := S_deg + b - 1
  fun d x =>
    if hdu : d = u then
      match (finSumFinEquiv (m := d_in + 2) (n := d_in)).symm
          (Fin.cast (hdu ▸ concTgtDims_u hn3 a_sh b) x) with
      | .inl _ => 0
      | .inr _ => -1
    else if hdv : d = v then
      match (finSumFinEquiv (m := d_out + 2) (n := d_out)).symm
          (Fin.cast (hdv ▸ concTgtDims_v hn3 a_sh b) x) with
      | .inl _ => 0
      | .inr _ => 1
    else 0

private lemma concW_ne {n : ℕ} (hn3 : 3 ≤ n) (a_sh : Fin (n - 2) → ℕ) (b : ℕ)
    {d : Fin n} (hdu : d ≠ ⟨n - 2, by omega⟩) (hdv : d ≠ ⟨n - 1, by omega⟩)
    (x : Fin (concTgtDims hn3 a_sh b d)) :
    concW hn3 a_sh b d x = 0 := by
  dsimp only [concW]; rw [dif_neg hdu, dif_neg hdv]

private lemma concW_u {n : ℕ} (hn3 : 3 ≤ n) (a_sh : Fin (n - 2) → ℕ) (b : ℕ)
    (x : Fin (concTgtDims hn3 a_sh b ⟨n - 2, by omega⟩)) :
    concW hn3 a_sh b ⟨n - 2, by omega⟩ x =
      match (finSumFinEquiv (m := (b - 1) + 2) (n := b - 1)).symm
          (Fin.cast (concTgtDims_u hn3 a_sh b) x) with
      | .inl _ => 0
      | .inr _ => -1 := by
  dsimp only [concW]; rw [dif_pos rfl]
  have hcast : ∀ (h1 h2 : concTgtDims hn3 a_sh b ⟨n - 2, by omega⟩ = ((b - 1) + 2) + (b - 1)),
      Fin.cast h1 x = Fin.cast h2 x := fun _ _ => rfl
  rw [hcast _ (concTgtDims_u hn3 a_sh b)]
  cases (finSumFinEquiv (m := (b - 1) + 2) (n := b - 1)).symm
    (Fin.cast (concTgtDims_u hn3 a_sh b) x) <;> rfl

private lemma concW_v {n : ℕ} (hn3 : 3 ≤ n) (a_sh : Fin (n - 2) → ℕ) (b : ℕ)
    (x : Fin (concTgtDims hn3 a_sh b ⟨n - 1, by omega⟩)) :
    concW hn3 a_sh b ⟨n - 1, by omega⟩ x =
      match (finSumFinEquiv (m := ((∑ j : Fin (n - 2), (a_sh j - 1)) + b - 1) + 2)
          (n := (∑ j : Fin (n - 2), (a_sh j - 1)) + b - 1)).symm
          (Fin.cast (concTgtDims_v hn3 a_sh b) x) with
      | .inl _ => 0
      | .inr _ => 1 := by
  have huv : (⟨n - 2, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := fun h => by
    simp only [Fin.mk.injEq] at h; omega
  dsimp only [concW]; rw [dif_neg huv.symm, dif_pos rfl]
  have hcast : ∀ (h1 h2 : concTgtDims hn3 a_sh b ⟨n - 1, by omega⟩ =
      (((∑ j : Fin (n - 2), (a_sh j - 1)) + b - 1) + 2) +
      ((∑ j : Fin (n - 2), (a_sh j - 1)) + b - 1)),
      Fin.cast h1 x = Fin.cast h2 x := fun _ _ => rfl
  rw [hcast _ (concTgtDims_v hn3 a_sh b)]
  cases (finSumFinEquiv (m := ((∑ j : Fin (n - 2), (a_sh j - 1)) + b - 1) + 2)
      (n := (∑ j : Fin (n - 2), (a_sh j - 1)) + b - 1)).symm
    (Fin.cast (concTgtDims_v hn3 a_sh b) x) <;> rfl

private def concCoeffIso (K : Type u) [Field K] {n : ℕ} (hn3 : 3 ≤ n)
    (a_sh : Fin (n - 2) → ℕ) (b : ℕ) :
    (∀ d : Fin n, Fin (concTgtDims hn3 a_sh b d)) → K :=
  let u : Fin n := ⟨n - 2, by omega⟩
  let v : Fin n := ⟨n - 1, by omega⟩
  let S_deg : ℕ := ∑ j : Fin (n - 2), (a_sh j - 1)
  let d_in : ℕ := b - 1
  let d_out : ℕ := S_deg + b - 1
  fun idx =>
    let t_sh : ℕ := ∑ j : Fin (n - 2), (idx ⟨j.1, by omega⟩).1
    let u_sum := (finSumFinEquiv (m := d_in + 2) (n := d_in)).symm
      (Fin.cast (concTgtDims_u hn3 a_sh b) (idx u))
    let v_sum := (finSumFinEquiv (m := d_out + 2) (n := d_out)).symm
      (Fin.cast (concTgtDims_v hn3 a_sh b) (idx v))
    match u_sum, v_sum with
    | .inl i, .inl r => if r.1 = i.1 + t_sh then 1 else 0
    | .inr _, .inl _ => 0
    | .inr j, .inr r => if r.1 = j.1 + t_sh then 1 else 0
    | .inl i, .inr r =>
      if i.1 = d_in + 1 ∧ d_in + t_sh < d_out ∧ r.1 = d_in + t_sh then 1 else 0

private def concATgt (K : Type u) [Field K] {n : ℕ} (hn3 : 3 ≤ n)
    (a_sh : Fin (n - 2) → ℕ) (b : ℕ) : TensorObj K n :=
  { V := fun d => Fin (concTgtDims hn3 a_sh b d) → K
    t := ∑ idx : (∀ d : Fin n, Fin (concTgtDims hn3 a_sh b d)),
      if ∑ d : Fin n, concW hn3 a_sh b d (idx d) = 0 then
        concCoeffIso K hn3 a_sh b idx •
          tprod K (fun d => (Pi.single (idx d) (1 : K) : Fin (concTgtDims hn3 a_sh b d) → K))
      else 0 }

private def concTIso (K : Type u) [Field K] {n : ℕ} (hn3 : 3 ≤ n)
    (a_sh : Fin (n - 2) → ℕ) (b : ℕ) : TensorObj K n :=
  { V := fun d => Fin (concTgtDims hn3 a_sh b d) → K
    t := ∑ idx : (∀ d : Fin n, Fin (concTgtDims hn3 a_sh b d)),
      concCoeffIso K hn3 a_sh b idx •
        tprod K (fun d => (Pi.single (idx d) (1 : K) : Fin (concTgtDims hn3 a_sh b d) → K)) }

private lemma conc_deg_tgt_iso (K : Type u) [Field K] {n : ℕ} (hn3 : 3 ≤ n)
    (a_sh : Fin (n - 2) → ℕ) (b : ℕ) :
    Degenerates (concATgt K hn3 a_sh b) (concTIso K hn3 a_sh b) := by
  let u : Fin n := ⟨n - 2, by omega⟩
  let v : Fin n := ⟨n - 1, by omega⟩
  have huv : u ≠ v := fun h => by have := congrArg Fin.val h; dsimp [u, v] at this; omega
  have hmin : ∀ idx : (∀ d : Fin n, Fin (concTgtDims hn3 a_sh b d)),
      concCoeffIso K hn3 a_sh b idx ≠ 0 → (0 : ℤ) ≤ ∑ d : Fin n, concW hn3 a_sh b d (idx d) := by
    intro idx hnz
    have hsum_w : ∑ d : Fin n, concW hn3 a_sh b d (idx d) =
        concW hn3 a_sh b u (idx u) + concW hn3 a_sh b v (idx v) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u),
        ← Finset.add_sum_erase (Finset.univ.erase u) _
          (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩)]
      have hrest : ∑ d ∈ (Finset.univ.erase u).erase v, concW hn3 a_sh b d (idx d) = 0 :=
        Finset.sum_eq_zero fun d hd => by
          have hdv' : d ≠ v := Finset.ne_of_mem_erase hd
          have hdu' : d ≠ u := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hd)
          exact concW_ne hn3 a_sh b hdu' hdv' (idx d)
      rw [hrest, add_zero]
    rw [hsum_w, concW_u, concW_v]
    dsimp only [concCoeffIso] at hnz
    rcases hu_s : (finSumFinEquiv (m := (b - 1) + 2) (n := b - 1)).symm
        (Fin.cast (concTgtDims_u hn3 a_sh b) (idx ⟨n - 2, by omega⟩)) with i | j <;>
      rcases hv_s : (finSumFinEquiv (m := ((∑ j : Fin (n - 2), (a_sh j - 1)) + b - 1) + 2)
          (n := (∑ j : Fin (n - 2), (a_sh j - 1)) + b - 1)).symm
          (Fin.cast (concTgtDims_v hn3 a_sh b) (idx ⟨n - 1, by omega⟩)) with r | r
    · simp
    · simp
    · simp only [hu_s, hv_s] at hnz; exact absurd rfl hnz
    · simp
  exact degenerates_of_weights (concCoeffIso K hn3 a_sh b) (concW hn3 a_sh b) hmin

private noncomputable def concLTerm (K : Type u) [Field K] {n : ℕ} (hn3 : 3 ≤ n)
    (a_sh : Fin (n - 2) → ℕ) (b : ℕ) (hb : 2 ≤ b)
    (i_sh : (j : Fin (n - 2)) → Fin (a_sh j))
    (i_u : Fin ((b - 1) + 1)) (α : Fin 2) :
    PiTensorProduct K (fun d => Fin (concTgtDims hn3 a_sh b d) → K) :=
  let u : Fin n := ⟨n - 2, by omega⟩
  let v : Fin n := ⟨n - 1, by omega⟩
  let S_deg : ℕ := ∑ j : Fin (n - 2), (a_sh j - 1)
  let d_in : ℕ := b - 1
  let d_out : ℕ := S_deg + b - 1
  let tgtDims := concTgtDims hn3 a_sh b
  let hdim_u_tgt : tgtDims u = (d_in + 2) + d_in := concTgtDims_u hn3 a_sh b
  let hdim_v_tgt : tgtDims v = (d_out + 2) + d_out := concTgtDims_v hn3 a_sh b
  let t_sh : ℕ := ∑ j : Fin (n - 2), (i_sh j).1
  have ht_sh_le : t_sh ≤ S_deg :=
    Finset.sum_le_sum fun j _ => Nat.le_sub_one_of_lt (i_sh j).2
  let f_base : ∀ d : Fin n, Fin (tgtDims d) → K := fun d =>
    if hd : d.1 < n - 2 then Pi.single (Fin.cast (by dsimp [tgtDims, concTgtDims]; rw [dif_pos hd]) (i_sh ⟨d.1, hd⟩)) (1 : K)
    else if hdu : d = u then
      fun col => bsMat K d_in (finProdFinEquiv (i_u, α)) (Fin.cast (hdu ▸ hdim_u_tgt) col)
    else
      fun col => bsInvMat K d_out (Fin.cast (by
        have hdv : d = v := Fin.ext (by have := d.2; have h1 : d.1 ≠ n - 2 := fun h => hdu (Fin.ext h); dsimp [v]; omega)
        exact hdv ▸ hdim_v_tgt) col) (finProdFinEquiv (⟨i_u.1 + t_sh, by
          have hle := ht_sh_le; have := i_u.2; dsimp [d_out, d_in] at hle this ⊢; omega⟩, α))
  tprod K f_base

private lemma conc_hL_exp (K : Type u) [Field K] {n : ℕ} (hn3 : 3 ≤ n)
    (a_sh : Fin (n - 2) → ℕ) (b : ℕ) (hb : 2 ≤ b)
    (i_sh : (j : Fin (n - 2)) → Fin (a_sh j))
    (i_u : Fin ((b - 1) + 1)) (α : Fin 2) :
    let u : Fin n := ⟨n - 2, by omega⟩
    let v : Fin n := ⟨n - 1, by omega⟩
    let S_deg : ℕ := ∑ j : Fin (n - 2), (a_sh j - 1)
    let d_in : ℕ := b - 1
    let d_out : ℕ := S_deg + b - 1
    let tgtDims := concTgtDims hn3 a_sh b
    let hdim_u_tgt : tgtDims u = (d_in + 2) + d_in := concTgtDims_u hn3 a_sh b
    let hdim_v_tgt : tgtDims v = (d_out + 2) + d_out := concTgtDims_v hn3 a_sh b
    let V : Fin n → Type u := fun d => Fin (tgtDims d) → K
    let expandUV : ((j : Fin (n - 2)) → Fin (a_sh j)) → Fin (tgtDims u) →
        Fin (tgtDims v) → (∀ d : Fin n, Fin (tgtDims d)) := fun i_sh col_u col_v d =>
      if hd : d.1 < n - 2 then Fin.cast (by dsimp [tgtDims, concTgtDims]; rw [dif_pos hd]) (i_sh ⟨d.1, hd⟩)
      else if hdu : d = u then Fin.cast (by subst hdu; rfl) col_u
      else Fin.cast (by
        have hdv : d = v := Fin.ext (by have := d.2; have h1 : d.1 ≠ n - 2 := fun h => hdu (Fin.ext h); dsimp [v]; omega)
        subst hdv; exact rfl) col_v
    have ht_sh_le' : ∑ j : Fin (n - 2), (i_sh j).1 ≤ S_deg :=
      Finset.sum_le_sum fun j _ => Nat.le_sub_one_of_lt (i_sh j).2
    concLTerm K hn3 a_sh b hb i_sh i_u α = ∑ col_u : Fin (tgtDims u), ∑ col_v : Fin (tgtDims v),
      (bsMat K d_in (finProdFinEquiv (i_u, α)) (Fin.cast hdim_u_tgt col_u) *
       bsInvMat K d_out (Fin.cast hdim_v_tgt col_v)
        (finProdFinEquiv (⟨i_u.1 + ∑ j : Fin (n - 2), (i_sh j).1, by
          have := i_u.2; dsimp [d_out, d_in] at ht_sh_le' this ⊢; omega⟩, α))) •
        tprod K (fun d => (Pi.single (expandUV i_sh col_u col_v d) (1 : K) : V d)) := by
  intro u v S_deg d_in d_out tgtDims hdim_u_tgt hdim_v_tgt V expandUV ht_sh_le'
  have huv : u ≠ v := fun h => by have := congrArg Fin.val h; dsimp [u, v] at this; omega
  let t_sh := ∑ j : Fin (n - 2), (i_sh j).1
  have ht_le := ht_sh_le'
  let cU : Fin (tgtDims u) → K := fun col_u =>
    bsMat K d_in (finProdFinEquiv (i_u, α)) (Fin.cast hdim_u_tgt col_u)
  let cV : Fin (tgtDims v) → K := fun col_v =>
    bsInvMat K d_out (Fin.cast hdim_v_tgt col_v)
      (finProdFinEquiv (⟨i_u.1 + t_sh, by have := i_u.2; dsimp [d_out, d_in] at ht_le this ⊢; omega⟩, α))
  let f_base : ∀ d : Fin n, V d := fun d =>
    if hd : d.1 < n - 2 then Pi.single (Fin.cast (by dsimp [tgtDims, concTgtDims]; rw [dif_pos hd]) (i_sh ⟨d.1, hd⟩)) (1 : K)
    else if hdu : d = u then fun col => cU (Fin.cast (by subst hdu; rfl) col)
    else fun col => cV (Fin.cast (by
      have hdv : d = v := Fin.ext (by have := d.2; have h1 : d.1 ≠ n - 2 := fun h => hdu (Fin.ext h); dsimp [v]; omega)
      subst hdv; rfl) col)
  have hL_eq : concLTerm K hn3 a_sh b hb i_sh i_u α = tprod K f_base := rfl
  have hU_sum : f_base u = ∑ col_u : Fin (tgtDims u), cU col_u • (Pi.single col_u (1 : K) : V u) := by
    funext col
    dsimp only [f_base]
    rw [dif_neg (by dsimp [u]; omega), dif_pos rfl, Finset.sum_apply, Finset.sum_eq_single col]
    · simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]; rfl
    · intro x _ hx; simp only [Pi.smul_apply, Pi.single_eq_of_ne hx.symm, smul_eq_mul, mul_zero]
    · intro h; exact absurd (Finset.mem_univ col) h
  have hV_sum : f_base v = ∑ col_v : Fin (tgtDims v), cV col_v • (Pi.single col_v (1 : K) : V v) := by
    funext col
    dsimp only [f_base]
    rw [dif_neg (by dsimp [v]; omega), dif_neg huv.symm, Finset.sum_apply, Finset.sum_eq_single col]
    · simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]; rfl
    · intro x _ hx; simp only [Pi.smul_apply, Pi.single_eq_of_ne hx.symm, smul_eq_mul, mul_zero]
    · intro h; exact absurd (Finset.mem_univ col) h
  rw [hL_eq]
  conv_lhs => rw [← Function.update_eq_self u f_base, hU_sum]
  rw [(PiTensorProduct.tprod K).map_update_sum]
  refine Finset.sum_congr rfl fun col_u _ => ?_
  rw [(PiTensorProduct.tprod K).map_update_smul]
  have hV_upd : Function.update f_base u (Pi.single col_u (1 : K) : V u) v =
      ∑ col_v : Fin (tgtDims v), cV col_v • (Pi.single col_v (1 : K) : V v) := by
    rw [Function.update_of_ne huv.symm, hV_sum]
  conv_lhs =>
    arg 2
    rw [← Function.update_eq_self v (Function.update f_base u (Pi.single col_u (1 : K) : V u)),
      hV_upd]
  rw [(PiTensorProduct.tprod K).map_update_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun col_v _ => ?_
  rw [(PiTensorProduct.tprod K).map_update_smul, smul_smul]
  have hf_eq : Function.update (Function.update f_base u (Pi.single col_u (1 : K) : V u))
      v (Pi.single col_v (1 : K) : V v) =
      fun d => (Pi.single (expandUV i_sh col_u col_v d) (1 : K) : V d) := by
    funext d
    by_cases hdv : d = v
    · subst hdv; dsimp only [expandUV]
      rw [Function.update_self, dif_neg (by dsimp [v]; omega), dif_neg huv.symm]; rfl
    · rw [Function.update_of_ne hdv]
      by_cases hdu : d = u
      · subst hdu; dsimp only [expandUV]
        rw [Function.update_self, dif_neg (by dsimp [u]; omega), dif_pos rfl]; rfl
      · rw [Function.update_of_ne hdu]
        have hd2 : d.1 < n - 2 := by
          have := d.2; have h1 : d.1 ≠ n - 2 := fun h => hdu (Fin.ext h)
          have h2 : d.1 ≠ n - 1 := fun h => hdv (Fin.ext h); omega
        dsimp only [f_base, expandUV]
        simp only [dif_pos hd2]
  rw [hf_eq]

private noncomputable def concEdgeBilin {K : Type u} [Field K] {n : ℕ}
    (u v d : Fin n) {dC dTgt mC : ℕ} (hC : dC = mC)
    (M : (Fin mC × Fin 2) → Fin dTgt → K) :
    ((Fin dC → K) ⊗[K] (edgeTensor K u v 2).V d) →ₗ[K] (Fin dTgt → K) :=
  TensorProduct.lift
    { toFun := fun g₁ =>
        { toFun := fun g₂ col =>
            ∑ p : Fin mC × Fin 2, g₁ (Fin.cast hC.symm p.1) * g₂ (edgeLab' u v p.2 d) * M p col
          map_add' := fun x y => by
            funext col
            change ∑ p : Fin mC × Fin 2, g₁ (Fin.cast hC.symm p.1) * (x _ + y _) * M p col =
              (∑ p, g₁ (Fin.cast hC.symm p.1) * x _ * M p col) + ∑ p, g₁ (Fin.cast hC.symm p.1) * y _ * M p col
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun p _ => by ring
          map_smul' := fun c x => by
            funext col
            change ∑ p : Fin mC × Fin 2, g₁ (Fin.cast hC.symm p.1) * (c * x _) * M p col =
              c * ∑ p, g₁ (Fin.cast hC.symm p.1) * x _ * M p col
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun p _ => by ring }
      map_add' := fun x y => by
        apply LinearMap.ext; intro g₂; funext col
        change ∑ p : Fin mC × Fin 2, (x _ + y _) * g₂ _ * M p col =
          (∑ p, x _ * g₂ _ * M p col) + ∑ p, y _ * g₂ _ * M p col
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun p _ => by ring
      map_smul' := fun c x => by
        apply LinearMap.ext; intro g₂; funext col
        change ∑ p : Fin mC × Fin 2, (c * x _) * g₂ _ * M p col =
          c * ∑ p, x _ * g₂ _ * M p col
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun p _ => by ring }

private lemma concEdgeBilin_tmul_u {K : Type u} [Field K] {n : ℕ}
    {u v : Fin n} (_huv : u ≠ v) {dC dTgt mC : ℕ} (hC : dC = mC)
    (M : (Fin mC × Fin 2) → Fin dTgt → K) (i : Fin dC) (α : Fin 2) :
    concEdgeBilin u v u hC M ((Pi.single i (1 : K)) ⊗ₜ[K] (eEdge' (K := K) u v α u)) =
      M (Fin.cast hC i, α) := by
  funext col
  change ∑ p : Fin mC × Fin 2,
    (Pi.single i (1 : K) : Fin dC → K) (Fin.cast hC.symm p.1) *
      eEdge' (K := K) u v α u (edgeLab' u v p.2 u) * M p col = M (Fin.cast hC i, α) col
  rw [Finset.sum_eq_single (Fin.cast hC i, α)]
  · have h1 : (Pi.single i (1 : K) : Fin dC → K) (Fin.cast hC.symm (Fin.cast hC i)) = 1 := by
      rw [Fin.cast_cast, Fin.cast_eq_self, Pi.single_eq_same]
    have h2 : eEdge' (K := K) u v α u (edgeLab' u v α u) = 1 := by
      change (Pi.single (edgeLab' u v α u) (1 : K) :
          ((j : Fin n) → Fin (edgeDim u v 2 u j)) → K) (edgeLab' u v α u) = 1
      rw [Pi.single_eq_same]
    rw [h1, h2, mul_one, one_mul]
  · intro p _ hpne
    by_cases hp1 : p.1 = Fin.cast hC i
    · have hp2 : p.2 ≠ α := fun h => hpne (Prod.ext hp1 h)
      have h2 : eEdge' (K := K) u v α u (edgeLab' u v p.2 u) = 0 := by
        change (Pi.single (edgeLab' u v α u) (1 : K) :
            ((j : Fin n) → Fin (edgeDim u v 2 u j)) → K) (edgeLab' u v p.2 u) = 0
        rw [Pi.single_eq_of_ne]
        intro h
        have hv := congrArg Fin.val (congrFun h v)
        dsimp [edgeLab'] at hv; rw [dif_pos ⟨rfl, rfl⟩, dif_pos ⟨rfl, rfl⟩] at hv
        exact hp2 (Fin.ext hv)
      rw [h2, mul_zero, zero_mul]
    · have h1 : (Pi.single i (1 : K) : Fin dC → K) (Fin.cast hC.symm p.1) = 0 := by
        rw [Pi.single_eq_of_ne]
        intro h; apply hp1; ext
        have hv := congrArg Fin.val h
        simp only [Fin.val_cast] at hv ⊢
        exact hv
      rw [h1, zero_mul, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma concEdgeBilin_tmul_v {K : Type u} [Field K] {n : ℕ}
    {u v : Fin n} (huv : u ≠ v) {dC dTgt mC : ℕ} (hC : dC = mC)
    (M : (Fin mC × Fin 2) → Fin dTgt → K) (i : Fin dC) (α : Fin 2) :
    concEdgeBilin u v v hC M ((Pi.single i (1 : K)) ⊗ₜ[K] (eEdge' (K := K) u v α v)) =
      M (Fin.cast hC i, α) := by
  funext col
  change ∑ p : Fin mC × Fin 2,
    (Pi.single i (1 : K) : Fin dC → K) (Fin.cast hC.symm p.1) *
      eEdge' (K := K) u v α v (edgeLab' u v p.2 v) * M p col = M (Fin.cast hC i, α) col
  rw [Finset.sum_eq_single (Fin.cast hC i, α)]
  · have h1 : (Pi.single i (1 : K) : Fin dC → K) (Fin.cast hC.symm (Fin.cast hC i)) = 1 := by
      rw [Fin.cast_cast, Fin.cast_eq_self, Pi.single_eq_same]
    have h2 : eEdge' (K := K) u v α v (edgeLab' u v α v) = 1 := by
      change (Pi.single (edgeLab' u v α v) (1 : K) :
          ((j : Fin n) → Fin (edgeDim u v 2 v j)) → K) (edgeLab' u v α v) = 1
      rw [Pi.single_eq_same]
    rw [h1, h2, mul_one, one_mul]
  · intro p _ hpne
    by_cases hp1 : p.1 = Fin.cast hC i
    · have hp2 : p.2 ≠ α := fun h => hpne (Prod.ext hp1 h)
      have h2 : eEdge' (K := K) u v α v (edgeLab' u v p.2 v) = 0 := by
        change (Pi.single (edgeLab' u v α v) (1 : K) :
            ((j : Fin n) → Fin (edgeDim u v 2 v j)) → K) (edgeLab' u v p.2 v) = 0
        rw [Pi.single_eq_of_ne]
        intro h
        have hv := congrArg Fin.val (congrFun h u)
        simp only [edgeLab', huv.symm, false_and, ↓reduceDIte, and_self, Fin.val_cast] at hv
        exact hp2 (Fin.ext hv)
      rw [h2, mul_zero, zero_mul]
    · have h1 : (Pi.single i (1 : K) : Fin dC → K) (Fin.cast hC.symm p.1) = 0 := by
        rw [Pi.single_eq_of_ne]
        intro h; apply hp1; ext
        have hv := congrArg Fin.val h
        simp only [Fin.val_cast] at hv ⊢
        exact hv
      rw [h1, zero_mul, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

private noncomputable def concShLift {K : Type u} [Field K] {n : ℕ}
    (u v d : Fin n) {dC dTgt : ℕ} (hdim : dTgt = dC) :
    ((Fin dC → K) ⊗[K] (edgeTensor K u v 2).V d) →ₗ[K] (Fin dTgt → K) :=
  TensorProduct.lift
    { toFun := fun g₁ =>
        { toFun := fun g₂ col => g₁ (Fin.cast hdim col) * g₂ (edgeLab' u v 0 d)
          map_add' := fun x y => by
            funext col; change g₁ (Fin.cast hdim col) * (x _ + y _) = _ + _; ring
          map_smul' := fun c x => by
            funext col; change g₁ (Fin.cast hdim col) * (c * x _) = c * (_ * _); ring }
      map_add' := fun x y => by
        apply LinearMap.ext; intro g₂; funext col
        change (x _ + y _) * g₂ _ = x _ * g₂ _ + y _ * g₂ _; ring
      map_smul' := fun c x => by
        apply LinearMap.ext; intro g₂; funext col
        change (c * x _) * g₂ _ = c * (x _ * g₂ _); ring }

private lemma concShLift_tmul {K : Type u} [Field K] {n : ℕ}
    {u v d : Fin n} (hdu : d ≠ u) (hdv : d ≠ v) {dC dTgt : ℕ} (hdim : dTgt = dC)
    (i : Fin dC) (α : Fin 2) :
    concShLift u v d hdim ((Pi.single i (1 : K)) ⊗ₜ[K] (eEdge' (K := K) u v α d)) =
      Pi.single (Fin.cast hdim.symm i) (1 : K) := by
  funext col
  change (Pi.single i (1 : K) : Fin dC → K) (Fin.cast hdim col) *
      eEdge' (K := K) u v α d (edgeLab' u v 0 d) =
    (Pi.single (Fin.cast hdim.symm i) (1 : K) : Fin dTgt → K) col
  have hE1 : eEdge' (K := K) u v α d (edgeLab' u v 0 d) = 1 := by
    change (Pi.single (edgeLab' u v α d) (1 : K) :
        ((j : Fin n) → Fin (edgeDim u v 2 d j)) → K) (edgeLab' u v 0 d) = 1
    have hlab_eq : edgeLab' u v 0 d = edgeLab' u v α d := by
      funext j; ext
      have hdim1 : edgeDim u v 2 d j = 1 := by simp only [edgeDim, hdu, hdv, false_and, or_self, ↓reduceIte]
      have hA := (edgeLab' u v (0 : Fin 2) d j).2; have hB := (edgeLab' u v α d j).2; omega
    rw [hlab_eq, Pi.single_eq_same]
  rw [hE1, mul_one, Pi.single_apply, Pi.single_apply]
  refine if_congr ⟨fun e => ?_, fun e => ?_⟩ rfl rfl
  · ext; simpa only [Fin.val_cast] using congrArg Fin.val e
  · ext; simpa only [Fin.val_cast] using congrArg Fin.val e

private lemma conc_deg_iso_src (K : Type u) [Field K] {n : ℕ} (hn3 : 3 ≤ n)
    (a_sh : Fin (n - 2) → ℕ) {b : ℕ} (hb : 2 ≤ b) :
    let u : Fin n := ⟨n - 2, by omega⟩
    let v : Fin n := ⟨n - 1, by omega⟩
    Degenerates (concTIso K hn3 a_sh b)
      (TensorObj.kron (polyMulTensor K n (concExtendLast a_sh b)) (edgeTensor K u v 2)) := by
  intro u v
  let extendLast := concExtendLast a_sh
  have huv : u ≠ v := fun h => by
    have := congrArg Fin.val h; dsimp [u, v] at this; omega
  set S_deg : ℕ := ∑ j : Fin (n - 2), (a_sh j - 1)
  have hout_x : ∀ x : ℕ, 0 < x → 1 + ∑ j : Fin (n - 1), (extendLast x j - 1) = S_deg + x := by
    intro x hx
    dsimp [extendLast, concExtendLast, S_deg]
    have hn1 : (n - 2) + 1 = n - 1 := by omega
    let e : Fin ((n - 2) + 1) ≃ Fin (n - 1) := finCongr hn1
    rw [← e.sum_comp, Fin.sum_univ_castSucc]
    have h1 : ∑ j : Fin (n - 2),
        ((if hj : (e j.castSucc).1 < n - 2 then a_sh ⟨(e j.castSucc).1, hj⟩ else x) - 1) =
        ∑ j : Fin (n - 2), (a_sh j - 1) :=
      Finset.sum_congr rfl fun j _ => by simp only [e, finCongr_apply, Fin.val_cast, Fin.val_castSucc, j.2, ↓reduceDIte]
    have h2 : (if hj : (e (Fin.last (n - 2))).1 < n - 2 then
        a_sh ⟨(e (Fin.last (n - 2))).1, hj⟩ else x) - 1 = x - 1 := by
      simp only [e, finCongr_apply, Fin.val_cast, Fin.val_last, lt_self_iff_false, ↓reduceDIte]
    rw [h1, h2]; omega
  set d_in : ℕ := b - 1
  set d_out : ℕ := S_deg + b - 1
  have hdim_u_C : polyDims (extendLast b) u = d_in + 1 := by
    have hu1 : u.1 < n - 1 := by dsimp [u]; omega
    have hu2 : ¬ u.1 < n - 2 := by dsimp [u]; omega
    dsimp [polyDims, extendLast, concExtendLast]; rw [dif_pos hu1, dif_neg hu2]; dsimp [d_in]; omega
  have hdim_v_C : polyDims (extendLast b) v = d_out + 1 := by
    have hv1 : ¬ v.1 < n - 1 := by dsimp [v]; omega
    dsimp [polyDims]; rw [dif_neg hv1, hout_x b (by omega)]; dsimp [d_out]; omega
  have hdim_sh_C : ∀ (d : Fin n) (hdu : d ≠ u) (hdv : d ≠ v),
      polyDims (extendLast b) d = a_sh ⟨d.1, by
        have := d.2; have h1 : d.1 ≠ n - 2 := fun h => hdu (Fin.ext h)
        have h2 : d.1 ≠ n - 1 := fun h => hdv (Fin.ext h); omega⟩ := by
    intro d hdu hdv
    have hlt2 : d.1 < n - 2 := by
      have := d.2; have h1 : d.1 ≠ n - 2 := fun h => hdu (Fin.ext h)
      have h2 : d.1 ≠ n - 1 := fun h => hdv (Fin.ext h); omega
    have hlt1 : d.1 < n - 1 := by omega
    dsimp [polyDims, extendLast, concExtendLast]; rw [dif_pos hlt1, dif_pos hlt2]
  let tgtDims := concTgtDims hn3 a_sh b
  have hdim_u_tgt : tgtDims u = (d_in + 2) + d_in := concTgtDims_u hn3 a_sh b
  have hdim_v_tgt : tgtDims v = (d_out + 2) + d_out := concTgtDims_v hn3 a_sh b
  let coeffIso := concCoeffIso K hn3 a_sh b
  let V : Fin n → Type u := fun d => Fin (tgtDims d) → K
  let T_iso := concTIso K hn3 a_sh b
  let T_src := TensorObj.kron (polyMulTensor K n (extendLast b)) (edgeTensor K u v 2)
  let M_u : (Fin (d_in + 1) × Fin 2) → Fin (tgtDims u) → K :=
    fun p col => bsMat K d_in (finProdFinEquiv p) (Fin.cast hdim_u_tgt col)
  let M_v : (Fin (d_out + 1) × Fin 2) → Fin (tgtDims v) → K :=
    fun p col => bsInvMat K d_out (Fin.cast hdim_v_tgt col) (finProdFinEquiv p)
  let L_u : T_src.V u →ₗ[K] T_iso.V u := concEdgeBilin u v u hdim_u_C M_u
  let L_v : T_src.V v →ₗ[K] T_iso.V v := concEdgeBilin u v v hdim_v_C M_v
  let L_sh : ∀ d : Fin n, d ≠ u → d ≠ v → T_src.V d →ₗ[K] T_iso.V d := fun d hdu hdv =>
    have hlt2 : d.1 < n - 2 := by
      have := d.2; have h1 : d.1 ≠ n - 2 := fun h => hdu (Fin.ext h)
      have h2 : d.1 ≠ n - 1 := fun h => hdv (Fin.ext h); omega
    have hdim_d : tgtDims d = polyDims (extendLast b) d := by
      dsimp only [tgtDims, concTgtDims]; rw [dif_pos hlt2, hdim_sh_C d hdu hdv]
    concShLift u v d hdim_d
  let L : ∀ d : Fin n, T_src.V d →ₗ[K] T_iso.V d := fun d =>
    if hdu : d = u then hdu ▸ L_u
    else if hdv : d = v then hdv ▸ L_v
    else L_sh d hdu hdv
  have hT_iso_eq : PiTensorProduct.map L T_src.t = T_iso.t := by
    change PiTensorProduct.map L T_src.t = ∑ idx : (∀ d : Fin n, Fin (tgtDims d)),
      coeffIso idx • tprod K (fun d => (Pi.single (idx d) (1 : K) : V d))
    let C_b := polyMulTensor K n (extendLast b)
    have hE_t : (edgeTensor K u v 2).t = ∑ α : Fin 2, tprod K (eEdge' (K := K) u v α) :=
      edgeTensor_t_eq' u v huv
    have hinter : ∀ (i : (j : Fin (n - 1)) → Fin (extendLast b j)) (α : Fin 2),
        interchange (tprod K (s := C_b.V) fun d => (Pi.single (polyIdx (extendLast b) i d) (1 : K) : C_b.V d))
          (tprod K (eEdge' (K := K) u v α)) =
        tprod K (s := T_src.V) fun d => (Pi.single (polyIdx (extendLast b) i d) (1 : K) : C_b.V d) ⊗ₜ[K]
          eEdge' (K := K) u v α d := fun i α => _root_.interchange_tprod' _ _
    have hsrc_t : T_src.t = ∑ i : ((j : Fin (n - 1)) → Fin (extendLast b j)), ∑ α : Fin 2,
        tprod K (s := T_src.V) (fun d => (Pi.single (polyIdx (extendLast b) i d) (1 : K) : C_b.V d) ⊗ₜ[K]
          eEdge' (K := K) u v α d) := by
      change interchange
          (∑ i : ((j : Fin (n - 1)) → Fin (extendLast b j)),
            tprod K (s := C_b.V) (fun d => (Pi.single (polyIdx (extendLast b) i d) (1 : K) : C_b.V d)))
          (edgeTensor K u v 2).t = _
      conv_lhs => arg 1; rw [lm_sum]
      rw [hE_t, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [lm_sum]
      refine Finset.sum_congr rfl fun α _ => hinter i α
    have hmap_sum : ∀ i, PiTensorProduct.map L (∑ α : Fin 2,
          tprod K (s := T_src.V) (fun d => (Pi.single (polyIdx (extendLast b) i d) (1 : K) : C_b.V d) ⊗ₜ[K]
            eEdge' (K := K) u v α d)) =
        ∑ α : Fin 2, tprod K (fun d => L d ((Pi.single (polyIdx (extendLast b) i d) (1 : K) : C_b.V d) ⊗ₜ[K]
          eEdge' (K := K) u v α d)) := fun i => by
      rw [lm_sum]; exact Finset.sum_congr rfl fun α _ => PiTensorProduct.map_tprod _ _
    rw [hsrc_t, lm_sum, Finset.sum_congr rfl fun i _ => hmap_sum i]
    let eIdx : (((j : Fin (n - 2)) → Fin (a_sh j)) × Fin (d_in + 1)) ≃
        ((j : Fin (n - 1)) → Fin (extendLast b j)) :=
      { toFun := fun ⟨i_sh, i_u⟩ j =>
          if hj : j.1 < n - 2 then Fin.cast (by dsimp [extendLast, concExtendLast]; rw [dif_pos hj]) (i_sh ⟨j.1, hj⟩)
          else Fin.cast (by dsimp [extendLast, concExtendLast]; rw [dif_neg hj]; dsimp [d_in]; omega) i_u
        invFun := fun i =>
          (fun j => Fin.cast (by simp only [extendLast, concExtendLast, dif_pos j.2]) (i ⟨j.1, by omega⟩),
           Fin.cast (by
             have hnot : ¬ (n - 2) < n - 2 := lt_irrefl _
             dsimp [extendLast, concExtendLast]; rw [dif_neg hnot]; dsimp [d_in]; omega) (i ⟨n - 2, by omega⟩))
        left_inv := fun ⟨i_sh, i_u⟩ =>
          Prod.ext (funext fun j => Fin.ext (by simp only [dif_pos j.2, Fin.val_cast]))
            (Fin.ext (by simp only [lt_self_iff_false, ↓reduceDIte, Fin.val_cast]))
        right_inv := fun i => by
          funext j; ext
          by_cases hj : j.1 < n - 2
          · simp only [dif_pos hj, Fin.val_cast]
          · have hval_j : j.1 = n - 2 := by have := j.2; omega
            have hj_eq : j = ⟨n - 2, by omega⟩ := Fin.ext hval_j
            simp only [dif_neg hj, Fin.val_cast]
            exact congrArg (fun k => (i k).1) hj_eq.symm }
    rw [← eIdx.sum_comp, Fintype.sum_prod_type]
    let L_term := fun i_sh i_u α => concLTerm K hn3 a_sh b hb i_sh i_u α
    have hL_match : ∀ (i_sh : (j : Fin (n - 2)) → Fin (a_sh j)) (i_u : Fin (d_in + 1)) (α : Fin 2),
        tprod K (fun d => L d ((Pi.single (polyIdx (extendLast b) (eIdx (i_sh, i_u)) d) (1 : K) : C_b.V d) ⊗ₜ[K]
          eEdge' (K := K) u v α d)) = L_term i_sh i_u α := fun i_sh i_u α => by
      dsimp only [L_term]
      congr 1; funext d
      have ht_sh_eq : ∑ j : Fin (n - 1), (eIdx (i_sh, i_u) j).1 =
          i_u.1 + ∑ j : Fin (n - 2), (i_sh j).1 := by
        have hn1 : (n - 2) + 1 = n - 1 := by omega
        let e : Fin ((n - 2) + 1) ≃ Fin (n - 1) := finCongr hn1
        rw [← e.sum_comp, Fin.sum_univ_castSucc, add_comm]
        congr 1
        · simp only [e, eIdx, Equiv.coe_fn_mk, finCongr_apply, Fin.val_cast, Fin.val_last,
            lt_self_iff_false, ↓reduceDIte]
        · refine Finset.sum_congr rfl fun j _ => ?_
          simp only [e, eIdx, Equiv.coe_fn_mk, finCongr_apply, Fin.val_cast, Fin.val_castSucc,
            j.2, ↓reduceDIte]
          exact congrArg (fun k => (i_sh k).1) (Fin.ext (by simp only [finCongr_apply, Fin.val_cast, Fin.val_castSucc]))
      have ht_sh_le : ∑ j : Fin (n - 2), (i_sh j).1 ≤ S_deg :=
        Finset.sum_le_sum fun j _ => Nat.le_sub_one_of_lt (i_sh j).2
      by_cases hd2 : d.1 < n - 2
      · have hdu : d ≠ u := fun h => by have := congrArg Fin.val h; dsimp [u] at this; omega
        have hdv : d ≠ v := fun h => by have := congrArg Fin.val h; dsimp [v] at this; omega
        have hLd : L d = L_sh d hdu hdv := by dsimp only [L]; rw [dif_neg hdu, dif_neg hdv]
        rw [hLd]
        change concShLift u v d _ ((Pi.single (polyIdx (extendLast b) (eIdx (i_sh, i_u)) d) (1 : K) : Fin _ → K) ⊗ₜ[K]
          eEdge' (K := K) u v α d) = _
        rw [concShLift_tmul hdu hdv]
        simp only [dif_pos hd2]
        congr 1; ext
        simp only [Fin.val_cast, polyIdx, dif_pos (by omega : d.1 < n - 1), eIdx, Equiv.coe_fn_mk, dif_pos hd2]
      · by_cases hdu : d = u
        · subst hdu
          dsimp only [L]
          rw [dif_pos rfl]
          change concEdgeBilin u v u hdim_u_C M_u ((Pi.single (polyIdx (extendLast b) (eIdx (i_sh, i_u)) u) (1 : K) : Fin _ → K) ⊗ₜ[K]
            eEdge' (K := K) u v α u) = _
          rw [concEdgeBilin_tmul_u huv]
          have hiu : Fin.cast hdim_u_C (polyIdx (extendLast b) (eIdx (i_sh, i_u)) u) = i_u := by
            ext; dsimp [polyIdx, eIdx]; rw [dif_pos (by dsimp [u]; omega), dif_neg (by dsimp [u]; omega)]; rfl
          rw [hiu]; change M_u (i_u, α) = _; dsimp only [M_u]; rw [dif_neg hd2, dif_pos rfl]
        · have hdv : d = v := Fin.ext (by have := d.2; have h1 : d.1 ≠ n - 2 := fun h => hdu (Fin.ext h); dsimp [v]; omega)
          subst hdv
          have hLv : L v = L_v := by dsimp only [L]; rw [dif_neg huv.symm, dif_pos rfl]
          rw [hLv]
          change concEdgeBilin u v v hdim_v_C M_v ((Pi.single (polyIdx (extendLast b) (eIdx (i_sh, i_u)) v) (1 : K) : Fin _ → K) ⊗ₜ[K]
            eEdge' (K := K) u v α v) = _
          rw [concEdgeBilin_tmul_v huv]
          have hiv : Fin.cast hdim_v_C (polyIdx (extendLast b) (eIdx (i_sh, i_u)) v) =
              ⟨i_u.1 + ∑ j : Fin (n - 2), (i_sh j).1, by
                have hle := ht_sh_le; have := i_u.2; dsimp [d_out, d_in] at hle this ⊢; omega⟩ := by
            ext; dsimp [polyIdx]; rw [dif_neg (by dsimp [v]; omega), ht_sh_eq]
          rw [hiv]; change M_v _ = _; dsimp only [M_v]; rw [dif_neg hd2, dif_neg huv.symm]
    rw [Finset.sum_congr rfl fun i_sh _ => Finset.sum_congr rfl fun i_u _ => Finset.sum_congr rfl fun α _ => hL_match i_sh i_u α]
    have ht_sh_le' : ∀ i_sh : (j : Fin (n - 2)) → Fin (a_sh j),
        ∑ j : Fin (n - 2), (i_sh j).1 ≤ S_deg := fun i_sh =>
      Finset.sum_le_sum fun j _ => Nat.le_sub_one_of_lt (i_sh j).2
    let expandUV : ∀ (i_sh : (j : Fin (n - 2)) → Fin (a_sh j)) (col_u : Fin (tgtDims u))
        (col_v : Fin (tgtDims v)), (∀ d : Fin n, Fin (tgtDims d)) := fun i_sh col_u col_v d =>
      if hd : d.1 < n - 2 then Fin.cast (by dsimp [tgtDims, concTgtDims]; rw [dif_pos hd]) (i_sh ⟨d.1, hd⟩)
      else if hdu : d = u then Fin.cast (by subst hdu; rfl) col_u
      else Fin.cast (by
        have hdv : d = v := Fin.ext (by have := d.2; have h1 : d.1 ≠ n - 2 := fun h => hdu (Fin.ext h); dsimp [v]; omega)
        subst hdv; exact rfl) col_v
    let wCoeff (i_sh : (j : Fin (n - 2)) → Fin (a_sh j)) (i_u : Fin (d_in + 1)) (α : Fin 2)
        (col_u : Fin (tgtDims u)) (col_v : Fin (tgtDims v)) : K :=
      bsMat K d_in (finProdFinEquiv (i_u, α)) (Fin.cast hdim_u_tgt col_u) *
      bsInvMat K d_out (Fin.cast hdim_v_tgt col_v)
        (finProdFinEquiv (⟨i_u.1 + ∑ j : Fin (n - 2), (i_sh j).1, by
          have hle := ht_sh_le' i_sh; have := i_u.2; dsimp [d_out, d_in] at hle this ⊢; omega⟩, α))
    let baseVec (i_sh : (j : Fin (n - 2)) → Fin (a_sh j))
        (col_u : Fin (tgtDims u)) (col_v : Fin (tgtDims v)) :
        PiTensorProduct K (fun d => Fin (tgtDims d) → K) :=
      tprod K (fun d => (Pi.single (expandUV i_sh col_u col_v d) (1 : K) : V d))
    have hL_exp : ∀ (i_sh : (j : Fin (n - 2)) → Fin (a_sh j)) (i_u : Fin (d_in + 1)) (α : Fin 2),
        L_term i_sh i_u α = ∑ col_u : Fin (tgtDims u), ∑ col_v : Fin (tgtDims v),
          wCoeff i_sh i_u α col_u col_v • baseVec i_sh col_u col_v :=
      fun i_sh i_u α => conc_hL_exp K hn3 a_sh b hb i_sh i_u α
    refine (Finset.sum_congr rfl fun i_sh _ => Finset.sum_congr rfl fun i_u _ =>
      Finset.sum_congr rfl fun α _ => hL_exp i_sh i_u α).trans ?_
    have hswap_all :
        (∑ i_sh : (j : Fin (n - 2)) → Fin (a_sh j), ∑ i_u : Fin (d_in + 1), ∑ α : Fin 2,
          ∑ col_u : Fin (tgtDims u), ∑ col_v : Fin (tgtDims v),
            wCoeff i_sh i_u α col_u col_v • baseVec i_sh col_u col_v) =
        ∑ i_sh : (j : Fin (n - 2)) → Fin (a_sh j), ∑ col_u : Fin (tgtDims u), ∑ col_v : Fin (tgtDims v),
          (∑ i_u : Fin (d_in + 1), ∑ α : Fin 2, wCoeff i_sh i_u α col_u col_v) • baseVec i_sh col_u col_v := by
      refine Finset.sum_congr rfl fun i_sh _ => ?_
      rw [Finset.sum_congr rfl fun i_u _ =>
        Finset.sum_comm (s := Finset.univ (α := Fin 2)) (t := Finset.univ (α := Fin (tgtDims u)))]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun col_u _ => ?_
      rw [Finset.sum_congr rfl fun i_u _ =>
        Finset.sum_comm (s := Finset.univ (α := Fin 2)) (t := Finset.univ (α := Fin (tgtDims v)))]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun col_v _ => ?_
      have hs1 : ∀ i_u, (∑ α : Fin 2, wCoeff i_sh i_u α col_u col_v • baseVec i_sh col_u col_v) =
          (∑ α : Fin 2, wCoeff i_sh i_u α col_u col_v) • baseVec i_sh col_u col_v :=
        fun _ => Finset.sum_smul.symm
      rw [Finset.sum_congr rfl fun i_u _ => hs1 i_u, ← Finset.sum_smul]
    let eAll : (((j : Fin (n - 2)) → Fin (a_sh j)) × Fin (tgtDims u) × Fin (tgtDims v)) ≃
        (∀ d : Fin n, Fin (tgtDims d)) :=
      { toFun := fun ⟨i_sh, col_u, col_v⟩ => expandUV i_sh col_u col_v
        invFun := fun idx =>
          (fun j => Fin.cast (by simp only [tgtDims, concTgtDims, dif_pos j.2]) (idx ⟨j.1, by omega⟩),
           idx u, idx v)
        left_inv := fun ⟨i_sh, col_u, col_v⟩ =>
          Prod.ext
            (funext fun j => Fin.ext (by simp only [expandUV, dif_pos j.2, Fin.val_cast]))
            (Prod.ext
              (Fin.ext (by
                dsimp only [expandUV]
                rw [dif_neg (show ¬ u.1 < n - 2 by dsimp [u]; omega), dif_pos rfl]; rfl))
              (Fin.ext (by
                dsimp only [expandUV]
                rw [dif_neg (show ¬ v.1 < n - 2 by dsimp [v]; omega), dif_neg huv.symm]; rfl)))
        right_inv := fun idx => by
          funext d; ext
          dsimp only [expandUV]
          by_cases hd : d.1 < n - 2
          · rw [dif_pos hd]; rfl
          · rw [dif_neg hd]
            by_cases hdu : d = u
            · subst hdu; rw [dif_pos rfl]; rfl
            · have hdv : d = v := Fin.ext (by have := d.2; have h1 : d.1 ≠ n - 2 := fun h => hdu (Fin.ext h); dsimp [v]; omega)
              subst hdv; rw [dif_neg huv.symm]; rfl }
    have hsum_flat :
        (∑ i_sh : (j : Fin (n - 2)) → Fin (a_sh j), ∑ col_u : Fin (tgtDims u), ∑ col_v : Fin (tgtDims v),
          (∑ i_u : Fin (d_in + 1), ∑ α : Fin 2, wCoeff i_sh i_u α col_u col_v) • baseVec i_sh col_u col_v) =
        ∑ p : (((j : Fin (n - 2)) → Fin (a_sh j)) × Fin (tgtDims u) × Fin (tgtDims v)),
          (∑ i_u : Fin (d_in + 1), ∑ α : Fin 2, wCoeff p.1 i_u α p.2.1 p.2.2) • baseVec p.1 p.2.1 p.2.2 := by
      symm
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i_sh _ => ?_
      rw [Fintype.sum_prod_type]
    refine hswap_all.trans (hsum_flat.trans ?_)
    refine Fintype.sum_equiv eAll _ _ fun ⟨i_sh, col_u, col_v⟩ => ?_
    congr 1
    have h4 := bs_4case_eval K (d_in := d_in) (d_out := d_out)
      (t_sh := ∑ j : Fin (n - 2), (i_sh j).1) (by have := ht_sh_le' i_sh; dsimp [d_out]; omega)
      (finSumFinEquiv.symm (Fin.cast hdim_u_tgt col_u))
      (finSumFinEquiv.symm (Fin.cast hdim_v_tgt col_v))
    simp only [Equiv.apply_symm_apply] at h4
    dsimp only [wCoeff]
    rw [h4]
    have hsh_eq : ∑ j : Fin (n - 2), (eAll (i_sh, col_u, col_v) ⟨j.1, by omega⟩).1 =
        ∑ j : Fin (n - 2), (i_sh j).1 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp [eAll, expandUV]; rw [dif_pos j.2]; rfl
    have hu_eq : eAll (i_sh, col_u, col_v) u = col_u := by
      dsimp [eAll, expandUV]; rw [dif_neg (by dsimp [u]; omega), dif_pos rfl]
    have hv_eq : eAll (i_sh, col_u, col_v) v = col_v := by
      dsimp [eAll, expandUV]; rw [dif_neg (by dsimp [v]; omega), dif_neg huv.symm]
    dsimp only [coeffIso, concCoeffIso]
    rw [hsh_eq, hu_eq, hv_eq]
  exact ⟨0, GTCP34Sol.degenerates_of_restrict ⟨L, hT_iso_eq⟩⟩

private noncomputable def concIncU0 (K : Type u) [Field K] {n : ℕ} (hn3 : 3 ≤ n)
    (a_sh : Fin (n - 2) → ℕ) (b : ℕ)
    (hdim_blk0_u : polyDims (concExtendLast a_sh (b + 1)) ⟨n - 2, by omega⟩ = (b - 1) + 2) :
    (polyMulTensor K n (concExtendLast a_sh (b + 1))).V ⟨n - 2, by omega⟩ →ₗ[K]
      (Fin (concTgtDims hn3 a_sh b ⟨n - 2, by omega⟩) → K) :=
  { toFun := fun g col =>
      match (finSumFinEquiv (m := (b - 1) + 2) (n := b - 1)).symm
          (Fin.cast (concTgtDims_u hn3 a_sh b) col) with
      | .inl r => g (Fin.cast hdim_blk0_u.symm r)
      | .inr _ => 0
    map_add' := fun x y => by
      funext col; simp only [Pi.add_apply]
      split <;> first | rfl | exact (add_zero (0 : K)).symm
    map_smul' := fun c x => by
      funext col; simp only [Pi.smul_apply, smul_eq_mul]
      split <;> first | rfl | exact (mul_zero c).symm }

private lemma concIncU0_apply (K : Type u) [Field K] {n : ℕ} (hn3 : 3 ≤ n)
    (a_sh : Fin (n - 2) → ℕ) (b : ℕ)
    (hdim_blk0_u : polyDims (concExtendLast a_sh (b + 1)) ⟨n - 2, by omega⟩ = (b - 1) + 2)
    (g : (polyMulTensor K n (concExtendLast a_sh (b + 1))).V ⟨n - 2, by omega⟩)
    (col : Fin (concTgtDims hn3 a_sh b ⟨n - 2, by omega⟩)) :
    concIncU0 K hn3 a_sh b hdim_blk0_u g col =
      match (finSumFinEquiv (m := (b - 1) + 2) (n := b - 1)).symm
          (Fin.cast (concTgtDims_u hn3 a_sh b) col) with
      | .inl r => g (Fin.cast hdim_blk0_u.symm r)
      | .inr _ => 0 := rfl

private noncomputable def concIncU1 (K : Type u) [Field K] {n : ℕ} (hn3 : 3 ≤ n)
    (a_sh : Fin (n - 2) → ℕ) (b : ℕ)
    (hdim_blk1_u : polyDims (concExtendLast a_sh (b - 1)) ⟨n - 2, by omega⟩ = b - 1) :
    (polyMulTensor K n (concExtendLast a_sh (b - 1))).V ⟨n - 2, by omega⟩ →ₗ[K]
      (Fin (concTgtDims hn3 a_sh b ⟨n - 2, by omega⟩) → K) :=
  { toFun := fun g col =>
      match (finSumFinEquiv (m := (b - 1) + 2) (n := b - 1)).symm
          (Fin.cast (concTgtDims_u hn3 a_sh b) col) with
      | .inl _ => 0
      | .inr j => g (Fin.cast hdim_blk1_u.symm j)
    map_add' := fun x y => by
      funext col; simp only [Pi.add_apply]
      split <;> first | rfl | exact (add_zero (0 : K)).symm
    map_smul' := fun c x => by
      funext col; simp only [Pi.smul_apply, smul_eq_mul]
      split <;> first | rfl | exact (mul_zero c).symm }

private lemma concIncU1_apply (K : Type u) [Field K] {n : ℕ} (hn3 : 3 ≤ n)
    (a_sh : Fin (n - 2) → ℕ) (b : ℕ)
    (hdim_blk1_u : polyDims (concExtendLast a_sh (b - 1)) ⟨n - 2, by omega⟩ = b - 1)
    (g : (polyMulTensor K n (concExtendLast a_sh (b - 1))).V ⟨n - 2, by omega⟩)
    (col : Fin (concTgtDims hn3 a_sh b ⟨n - 2, by omega⟩)) :
    concIncU1 K hn3 a_sh b hdim_blk1_u g col =
      match (finSumFinEquiv (m := (b - 1) + 2) (n := b - 1)).symm
          (Fin.cast (concTgtDims_u hn3 a_sh b) col) with
      | .inl _ => 0
      | .inr j => g (Fin.cast hdim_blk1_u.symm j) := rfl

private noncomputable def concIncV0 (K : Type u) [Field K] {n : ℕ} (hn3 : 3 ≤ n)
    (a_sh : Fin (n - 2) → ℕ) (b : ℕ)
    (hdim_blk0_v : polyDims (concExtendLast a_sh (b + 1)) ⟨n - 1, by omega⟩ =
      ((∑ j : Fin (n - 2), (a_sh j - 1)) + b - 1) + 2) :
    (polyMulTensor K n (concExtendLast a_sh (b + 1))).V ⟨n - 1, by omega⟩ →ₗ[K]
      (Fin (concTgtDims hn3 a_sh b ⟨n - 1, by omega⟩) → K) :=
  { toFun := fun g col =>
      match (finSumFinEquiv (m := ((∑ j : Fin (n - 2), (a_sh j - 1)) + b - 1) + 2)
          (n := (∑ j : Fin (n - 2), (a_sh j - 1)) + b - 1)).symm
          (Fin.cast (concTgtDims_v hn3 a_sh b) col) with
      | .inl r => g (Fin.cast hdim_blk0_v.symm r)
      | .inr _ => 0
    map_add' := fun x y => by
      funext col; simp only [Pi.add_apply]
      split <;> first | rfl | exact (add_zero (0 : K)).symm
    map_smul' := fun c x => by
      funext col; simp only [Pi.smul_apply, smul_eq_mul]
      split <;> first | rfl | exact (mul_zero c).symm }

private lemma concIncV0_apply (K : Type u) [Field K] {n : ℕ} (hn3 : 3 ≤ n)
    (a_sh : Fin (n - 2) → ℕ) (b : ℕ)
    (hdim_blk0_v : polyDims (concExtendLast a_sh (b + 1)) ⟨n - 1, by omega⟩ =
      ((∑ j : Fin (n - 2), (a_sh j - 1)) + b - 1) + 2)
    (g : (polyMulTensor K n (concExtendLast a_sh (b + 1))).V ⟨n - 1, by omega⟩)
    (col : Fin (concTgtDims hn3 a_sh b ⟨n - 1, by omega⟩)) :
    concIncV0 K hn3 a_sh b hdim_blk0_v g col =
      match (finSumFinEquiv (m := ((∑ j : Fin (n - 2), (a_sh j - 1)) + b - 1) + 2)
          (n := (∑ j : Fin (n - 2), (a_sh j - 1)) + b - 1)).symm
          (Fin.cast (concTgtDims_v hn3 a_sh b) col) with
      | .inl r => g (Fin.cast hdim_blk0_v.symm r)
      | .inr _ => 0 := rfl

private noncomputable def concIncV1 (K : Type u) [Field K] {n : ℕ} (hn3 : 3 ≤ n)
    (a_sh : Fin (n - 2) → ℕ) (b : ℕ)
    (hdim_blk1_v : polyDims (concExtendLast a_sh (b - 1)) ⟨n - 1, by omega⟩ =
      (∑ j : Fin (n - 2), (a_sh j - 1)) + b - 1) :
    (polyMulTensor K n (concExtendLast a_sh (b - 1))).V ⟨n - 1, by omega⟩ →ₗ[K]
      (Fin (concTgtDims hn3 a_sh b ⟨n - 1, by omega⟩) → K) :=
  { toFun := fun g col =>
      match (finSumFinEquiv (m := ((∑ j : Fin (n - 2), (a_sh j - 1)) + b - 1) + 2)
          (n := (∑ j : Fin (n - 2), (a_sh j - 1)) + b - 1)).symm
          (Fin.cast (concTgtDims_v hn3 a_sh b) col) with
      | .inl _ => 0
      | .inr j => g (Fin.cast hdim_blk1_v.symm j)
    map_add' := fun x y => by
      funext col; simp only [Pi.add_apply]
      split <;> first | rfl | exact (add_zero (0 : K)).symm
    map_smul' := fun c x => by
      funext col; simp only [Pi.smul_apply, smul_eq_mul]
      split <;> first | rfl | exact (mul_zero c).symm }

private lemma concIncV1_apply (K : Type u) [Field K] {n : ℕ} (hn3 : 3 ≤ n)
    (a_sh : Fin (n - 2) → ℕ) (b : ℕ)
    (hdim_blk1_v : polyDims (concExtendLast a_sh (b - 1)) ⟨n - 1, by omega⟩ =
      (∑ j : Fin (n - 2), (a_sh j - 1)) + b - 1)
    (g : (polyMulTensor K n (concExtendLast a_sh (b - 1))).V ⟨n - 1, by omega⟩)
    (col : Fin (concTgtDims hn3 a_sh b ⟨n - 1, by omega⟩)) :
    concIncV1 K hn3 a_sh b hdim_blk1_v g col =
      match (finSumFinEquiv (m := ((∑ j : Fin (n - 2), (a_sh j - 1)) + b - 1) + 2)
          (n := (∑ j : Fin (n - 2), (a_sh j - 1)) + b - 1)).symm
          (Fin.cast (concTgtDims_v hn3 a_sh b) col) with
      | .inl _ => 0
      | .inr j => g (Fin.cast hdim_blk1_v.symm j) := rfl

private lemma piSingle_finSum_inl {K : Type u} [Field K] {m n d_src d_tgt : ℕ}
    (hsrc : d_src = m) (htgt : d_tgt = m + n) (p : Fin d_src) :
    (fun col : Fin d_tgt =>
      match (finSumFinEquiv (m := m) (n := n)).symm (Fin.cast htgt col) with
      | .inl r => (Pi.single p (1 : K) : Fin d_src → K) (Fin.cast hsrc.symm r)
      | .inr _ => 0) =
    Pi.single (Fin.cast htgt.symm (finSumFinEquiv (.inl (Fin.cast hsrc p)))) (1 : K) := by
  funext col
  rcases hcol : (finSumFinEquiv (m := m) (n := n)).symm (Fin.cast htgt col) with r | j
  · dsimp only; rw [Pi.single_apply, Pi.single_apply]
    have hc_eq : col = Fin.cast htgt.symm (finSumFinEquiv (.inl r)) := by
      have h1 := congrArg (Fin.cast htgt.symm ∘ finSumFinEquiv) hcol
      simp only [Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self, Equiv.apply_symm_apply] at h1
      exact h1
    refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
    · rw [hc_eq]; congr 1; apply congrArg finSumFinEquiv; apply congrArg Sum.inl
      have h1 := congrArg (Fin.cast hsrc) h; simp only [Fin.cast_cast, Fin.cast_eq_self] at h1; exact h1
    · have h1 := congrArg (finSumFinEquiv.symm ∘ Fin.cast htgt) h
      simp only [Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self, Equiv.symm_apply_apply] at h1
      rw [hcol] at h1
      have h2 := Sum.inl.inj h1
      ext; simpa only [Fin.val_cast] using congrArg Fin.val h2
  · rw [Pi.single_eq_of_ne]
    intro h
    have h1 := congrArg (finSumFinEquiv.symm ∘ Fin.cast htgt) h
    simp only [Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self, Equiv.symm_apply_apply] at h1
    rw [h1] at hcol; cases hcol

private lemma piSingle_finSum_inr {K : Type u} [Field K] {m n d_src d_tgt : ℕ}
    (hsrc : d_src = n) (htgt : d_tgt = m + n) (p : Fin d_src) :
    (fun col : Fin d_tgt =>
      match (finSumFinEquiv (m := m) (n := n)).symm (Fin.cast htgt col) with
      | .inl _ => 0
      | .inr j => (Pi.single p (1 : K) : Fin d_src → K) (Fin.cast hsrc.symm j)) =
    Pi.single (Fin.cast htgt.symm (finSumFinEquiv (.inr (Fin.cast hsrc p)))) (1 : K) := by
  funext col
  rcases hcol : (finSumFinEquiv (m := m) (n := n)).symm (Fin.cast htgt col) with r | j
  · rw [Pi.single_eq_of_ne]
    intro h
    have h1 := congrArg (finSumFinEquiv.symm ∘ Fin.cast htgt) h
    simp only [Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self, Equiv.symm_apply_apply] at h1
    rw [h1] at hcol; cases hcol
  · dsimp only; rw [Pi.single_apply, Pi.single_apply]
    have hc_eq : col = Fin.cast htgt.symm (finSumFinEquiv (.inr j)) := by
      have h1 := congrArg (Fin.cast htgt.symm ∘ finSumFinEquiv) hcol
      simp only [Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self, Equiv.apply_symm_apply] at h1
      exact h1
    refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
    · rw [hc_eq]; congr 1; apply congrArg finSumFinEquiv; apply congrArg Sum.inr
      have h1 := congrArg (Fin.cast hsrc) h; simp only [Fin.cast_cast, Fin.cast_eq_self] at h1; exact h1
    · have h1 := congrArg (finSumFinEquiv.symm ∘ Fin.cast htgt) h
      simp only [Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self, Equiv.symm_apply_apply] at h1
      rw [hcol] at h1
      have h2 := Sum.inr.inj h1
      ext; simpa only [Fin.val_cast] using congrArg Fin.val h2

private lemma concIncU0_single (K : Type u) [Field K] {n : ℕ} (hn3 : 3 ≤ n)
    (a_sh : Fin (n - 2) → ℕ) (b : ℕ)
    (hdim_blk0_u : polyDims (concExtendLast a_sh (b + 1)) ⟨n - 2, by omega⟩ = (b - 1) + 2)
    (p : Fin (polyDims (concExtendLast a_sh (b + 1)) ⟨n - 2, by omega⟩)) :
    concIncU0 K hn3 a_sh b hdim_blk0_u (Pi.single p (1 : K)) =
      Pi.single (Fin.cast (concTgtDims_u hn3 a_sh b).symm
        (finSumFinEquiv (.inl (Fin.cast hdim_blk0_u p)))) (1 : K) := by
  funext col
  erw [concIncU0_apply K hn3 a_sh b hdim_blk0_u]
  convert congrFun (piSingle_finSum_inl (K := K) hdim_blk0_u (concTgtDims_u hn3 a_sh b) p) col
  cases (finSumFinEquiv (m := (b - 1) + 2) (n := b - 1)).symm (Fin.cast (concTgtDims_u hn3 a_sh b) col) <;>
    simp only [Pi.single_apply]

private lemma concIncV0_single (K : Type u) [Field K] {n : ℕ} (hn3 : 3 ≤ n)
    (a_sh : Fin (n - 2) → ℕ) (b : ℕ)
    (hdim_blk0_v : polyDims (concExtendLast a_sh (b + 1)) ⟨n - 1, by omega⟩ =
      ((∑ j : Fin (n - 2), (a_sh j - 1)) + b - 1) + 2)
    (p : Fin (polyDims (concExtendLast a_sh (b + 1)) ⟨n - 1, by omega⟩)) :
    concIncV0 K hn3 a_sh b hdim_blk0_v (Pi.single p (1 : K)) =
      Pi.single (Fin.cast (concTgtDims_v hn3 a_sh b).symm
        (finSumFinEquiv (.inl (Fin.cast hdim_blk0_v p)))) (1 : K) := by
  funext col
  erw [concIncV0_apply K hn3 a_sh b hdim_blk0_v]
  convert congrFun (piSingle_finSum_inl (K := K) hdim_blk0_v (concTgtDims_v hn3 a_sh b) p) col
  cases (finSumFinEquiv (m := ((∑ j : Fin (n - 2), (a_sh j - 1)) + b - 1) + 2)
    (n := (∑ j : Fin (n - 2), (a_sh j - 1)) + b - 1)).symm (Fin.cast (concTgtDims_v hn3 a_sh b) col) <;>
    simp only [Pi.single_apply]

private lemma concIncU1_single (K : Type u) [Field K] {n : ℕ} (hn3 : 3 ≤ n)
    (a_sh : Fin (n - 2) → ℕ) (b : ℕ)
    (hdim_blk1_u : polyDims (concExtendLast a_sh (b - 1)) ⟨n - 2, by omega⟩ = b - 1)
    (p : Fin (polyDims (concExtendLast a_sh (b - 1)) ⟨n - 2, by omega⟩)) :
    concIncU1 K hn3 a_sh b hdim_blk1_u (Pi.single p (1 : K)) =
      Pi.single (Fin.cast (concTgtDims_u hn3 a_sh b).symm
        (finSumFinEquiv (.inr (Fin.cast hdim_blk1_u p)))) (1 : K) := by
  funext col
  erw [concIncU1_apply K hn3 a_sh b hdim_blk1_u]
  convert congrFun (piSingle_finSum_inr (K := K) hdim_blk1_u (concTgtDims_u hn3 a_sh b) p) col
  cases (finSumFinEquiv (m := (b - 1) + 2) (n := b - 1)).symm (Fin.cast (concTgtDims_u hn3 a_sh b) col) <;>
    simp only [Pi.single_apply]

private lemma concIncV1_single (K : Type u) [Field K] {n : ℕ} (hn3 : 3 ≤ n)
    (a_sh : Fin (n - 2) → ℕ) (b : ℕ)
    (hdim_blk1_v : polyDims (concExtendLast a_sh (b - 1)) ⟨n - 1, by omega⟩ =
      (∑ j : Fin (n - 2), (a_sh j - 1)) + b - 1)
    (p : Fin (polyDims (concExtendLast a_sh (b - 1)) ⟨n - 1, by omega⟩)) :
    concIncV1 K hn3 a_sh b hdim_blk1_v (Pi.single p (1 : K)) =
      Pi.single (Fin.cast (concTgtDims_v hn3 a_sh b).symm
        (finSumFinEquiv (.inr (Fin.cast hdim_blk1_v p)))) (1 : K) := by
  funext col
  erw [concIncV1_apply K hn3 a_sh b hdim_blk1_v]
  convert congrFun (piSingle_finSum_inr (K := K) hdim_blk1_v (concTgtDims_v hn3 a_sh b) p) col
  cases (finSumFinEquiv (m := ((∑ j : Fin (n - 2), (a_sh j - 1)) + b - 1) + 2)
    (n := (∑ j : Fin (n - 2), (a_sh j - 1)) + b - 1)).symm (Fin.cast (concTgtDims_v hn3 a_sh b) col) <;>
    simp only [Pi.single_apply]

private lemma conc_term0 {K : Type u} [Field K] {n : ℕ} (hn3 : 3 ≤ n)
    (a_sh : Fin (n - 2) → ℕ) {b : ℕ} (_hb : 2 ≤ b)
    (hdim_blk0_u : polyDims (concExtendLast a_sh (b + 1)) ⟨n - 2, by omega⟩ = (b - 1) + 2)
    (hdim_blk0_v : polyDims (concExtendLast a_sh (b + 1)) ⟨n - 1, by omega⟩ = ((∑ j : Fin (n - 2), (a_sh j - 1)) + b - 1) + 2)
    (hdim_blk0_sh : ∀ d : Fin n, d.1 < n - 2 →
      concTgtDims hn3 a_sh b d = polyDims (concExtendLast a_sh (b + 1)) d)
    (g0 : ∀ d : Fin n, (polyMulTensor K n (concExtendLast a_sh (b + 1))).V d →ₗ[K]
      (Fin (concTgtDims hn3 a_sh b d) → K))
    (hg0_sh : ∀ (d : Fin n) (hd : d.1 < n - 2)
      (g : Fin (polyDims (concExtendLast a_sh (b + 1)) d) → K) col,
      g0 d g col = g (Fin.cast (hdim_blk0_sh d hd) col))
    (hg0_u : g0 ⟨n - 2, by omega⟩ = concIncU0 K hn3 a_sh b hdim_blk0_u)
    (hg0_v : g0 ⟨n - 1, by omega⟩ = concIncV0 K hn3 a_sh b hdim_blk0_v) :
    let u : Fin n := ⟨n - 2, by omega⟩
    let v : Fin n := ⟨n - 1, by omega⟩
    let S_deg : ℕ := ∑ j : Fin (n - 2), (a_sh j - 1)
    let d_in : ℕ := b - 1
    let d_out : ℕ := S_deg + b - 1
    let tgtDims := concTgtDims hn3 a_sh b
    let hdim_u_tgt : tgtDims u = (d_in + 2) + d_in := concTgtDims_u hn3 a_sh b
    let hdim_v_tgt : tgtDims v = (d_out + 2) + d_out := concTgtDims_v hn3 a_sh b
    let w := concW hn3 a_sh b
    let coeffIso := concCoeffIso K hn3 a_sh b
    let V : Fin n → Type u := fun d => Fin (tgtDims d) → K
    PiTensorProduct.map g0 (polyMulTensor K n (concExtendLast a_sh (b + 1))).t =
      ∑ idx : (∀ d : Fin n, Fin (tgtDims d)),
        if (finSumFinEquiv.symm (Fin.cast hdim_u_tgt (idx u))).isLeft ∧
           (finSumFinEquiv.symm (Fin.cast hdim_v_tgt (idx v))).isLeft ∧
           (∑ d : Fin n, w d (idx d) = 0) then
          coeffIso idx • tprod K (fun d => (Pi.single (idx d) (1 : K) : V d))
        else 0 := by
  intro u v S_deg d_in d_out tgtDims hdim_u_tgt hdim_v_tgt w coeffIso V
  have huv : u ≠ v := fun h => by have := congrArg Fin.val h; dsimp [u, v] at this; omega
  let extendLast := concExtendLast a_sh
  let emb0_fn : ((j : Fin (n - 1)) → Fin (extendLast (b + 1) j)) →
      (∀ d : Fin n, Fin (tgtDims d)) := fun i d =>
    if hd : d.1 < n - 2 then
      Fin.cast (by simp only [tgtDims, concTgtDims, dif_pos hd] : tgtDims d = a_sh ⟨d.1, hd⟩).symm
        (Fin.cast (by simp only [extendLast, concExtendLast, dif_pos hd]) (i ⟨d.1, by omega⟩))
    else if hdu : d = u then
      Fin.cast (by subst hdu; exact hdim_u_tgt.symm)
        (finSumFinEquiv (.inl (Fin.cast hdim_blk0_u (polyIdx (extendLast (b + 1)) i u))))
    else
      Fin.cast (by
        have hdv : d = v := Fin.ext (by have := d.2; have h1 : d.1 ≠ n - 2 := fun h => hdu (Fin.ext h); dsimp [v]; omega)
        subst hdv; exact hdim_v_tgt.symm)
        (finSumFinEquiv (.inl (Fin.cast hdim_blk0_v (polyIdx (extendLast (b + 1)) i v))))
  let emb0 : ((j : Fin (n - 1)) → Fin (extendLast (b + 1) j)) ↪
      (∀ d : Fin n, Fin (tgtDims d)) :=
    ⟨emb0_fn,
     fun i₁ i₂ h => by
       funext j; ext
       by_cases hj : j.1 < n - 2
       · have hv := congrArg Fin.val (congrFun h ⟨j.1, by omega⟩)
         simp only [emb0_fn, dif_pos hj, Fin.val_cast] at hv
         exact hv
       · have hval_j : j.1 = n - 2 := by have := j.2; omega
         have hj_eq : j = ⟨n - 2, by omega⟩ := Fin.ext hval_j
         rw [hj_eq]
         have hv := congrArg Fin.val (congrFun h u)
         have hnot_u : ¬ u.1 < n - 2 := by dsimp [u]; omega
         simp only [emb0_fn, dif_neg hnot_u, ↓reduceDIte] at hv
         have hfeq : finSumFinEquiv (m := d_in + 2) (n := d_in)
             (.inl (Fin.cast hdim_blk0_u (polyIdx (extendLast (b + 1)) i₁ u))) =
             finSumFinEquiv (.inl (Fin.cast hdim_blk0_u (polyIdx (extendLast (b + 1)) i₂ u))) :=
           Fin.ext hv
         have hsum_eq := finSumFinEquiv.injective hfeq
         have hval := congrArg (fun x => match x with | .inl r => r.1 | .inr _ => 0) hsum_eq
         have hu1 : u.1 < n - 1 := by dsimp [u]; omega
         simp only [Fin.val_cast, polyIdx, dif_pos hu1] at hval
         exact hval⟩
  refine polyMul_map_embed (extendLast (b + 1)) tgtDims g0 emb0 (fun i d => ?_)
    (fun idx => if (finSumFinEquiv.symm (Fin.cast hdim_u_tgt (idx u))).isLeft ∧
         (finSumFinEquiv.symm (Fin.cast hdim_v_tgt (idx v))).isLeft ∧
         (∑ d : Fin n, w d (idx d) = 0) then
        coeffIso idx • tprod K (fun d => (Pi.single (idx d) (1 : K) : V d))
      else 0) ?_ ?_
  · by_cases hd2 : d.1 < n - 2
    · have hg_eq : g0 d (Pi.single (polyIdx (extendLast (b + 1)) i d) (1 : K)) =
          fun col => (Pi.single (polyIdx (extendLast (b + 1)) i d) (1 : K) :
            Fin (polyDims (extendLast (b + 1)) d) → K) (Fin.cast (hdim_blk0_sh d hd2) col) :=
        funext fun col => hg0_sh d hd2 _ col
      rw [hg_eq, piSingle_precomp_cast]
      congr 1; change _ = emb0_fn i d
      dsimp only [emb0_fn]; rw [dif_pos hd2]; ext
      simp only [Fin.val_cast, polyIdx, dif_pos (by omega : d.1 < n - 1)]
    · by_cases hdu : d = u
      · subst hdu; rw [hg0_u, concIncU0_single]
        congr 1; ext; change _ = (emb0_fn i u).1
        dsimp only [emb0_fn]; rw [dif_neg hd2, dif_pos rfl]
      · have hdv : d = v := Fin.ext (by have := d.2; have h1 : d.1 ≠ n - 2 := fun h => hdu (Fin.ext h); dsimp [v]; omega)
        subst hdv; rw [hg0_v, concIncV0_single]
        congr 1; ext; change _ = (emb0_fn i v).1
        dsimp only [emb0_fn]; rw [dif_neg hd2, dif_neg huv.symm]
  · intro i
    have hu_l : finSumFinEquiv.symm (Fin.cast hdim_u_tgt (emb0 i u)) =
        .inl (Fin.cast hdim_blk0_u (polyIdx (extendLast (b + 1)) i u)) := by
      change finSumFinEquiv.symm (Fin.cast hdim_u_tgt (if h : u.1 < n - 2 then _ else if hdu : u = u then _ else _)) = _
      rw [dif_neg (by dsimp [u]; omega), dif_pos rfl, Fin.cast_cast, Fin.cast_eq_self, Equiv.symm_apply_apply]
    have hv_l : finSumFinEquiv.symm (Fin.cast hdim_v_tgt (emb0 i v)) =
        .inl (Fin.cast hdim_blk0_v (polyIdx (extendLast (b + 1)) i v)) := by
      change finSumFinEquiv.symm (Fin.cast hdim_v_tgt (if h : v.1 < n - 2 then _ else if hdu : v = u then _ else _)) = _
      rw [dif_neg (by dsimp [v]; omega), dif_neg huv.symm, Fin.cast_cast, Fin.cast_eq_self, Equiv.symm_apply_apply]
    have hmem_c : (finSumFinEquiv.symm (Fin.cast hdim_u_tgt (emb0 i u))).isLeft ∧
        (finSumFinEquiv.symm (Fin.cast hdim_v_tgt (emb0 i v))).isLeft ∧
        ∑ d : Fin n, w d (emb0 i d) = 0 := by
      refine ⟨by rw [hu_l]; rfl, by rw [hv_l]; rfl, ?_⟩
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u),
        ← Finset.add_sum_erase (Finset.univ.erase u) _ (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩)]
      have hrest : ∑ d ∈ (Finset.univ.erase u).erase v, w d (emb0 i d) = 0 :=
        Finset.sum_eq_zero fun d hd =>
          concW_ne hn3 a_sh b (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hd))
            (Finset.ne_of_mem_erase hd) (emb0 i d)
      rw [hrest, add_zero]
      dsimp only [w]; rw [concW_u, concW_v, hu_l, hv_l]; ring
    have hcoeff1 : coeffIso (emb0 i) = 1 := by
      dsimp only [coeffIso, concCoeffIso]; rw [hu_l, hv_l]; dsimp only
      rw [if_pos]
      have hv1 : ¬ v.1 < n - 1 := by dsimp [v]; omega
      have hu1 : u.1 < n - 1 := by dsimp [u]; omega
      simp only [Fin.val_cast, polyIdx, dif_neg hv1, dif_pos hu1]
      have hemb_sh : ∀ j : Fin (n - 2), (emb0 i ⟨j.1, by omega⟩).1 = (i ⟨j.1, by omega⟩).1 := fun j => by
        change (emb0_fn i ⟨j.1, by omega⟩).1 = (i ⟨j.1, by omega⟩).1
        dsimp only [emb0_fn]; rw [dif_pos j.2]; simp only [Fin.val_cast]
      rw [Finset.sum_congr rfl fun j _ => hemb_sh j]
      have hn1 : (n - 2) + 1 = n - 1 := by omega
      let e : Fin ((n - 2) + 1) ≃ Fin (n - 1) := finCongr hn1
      rw [← e.sum_comp, Fin.sum_univ_castSucc, add_comm]
      congr 1
    rw [if_pos hmem_c, hcoeff1, one_smul]
  · intro idx hnot
    by_cases hcond : (finSumFinEquiv.symm (Fin.cast hdim_u_tgt (idx u))).isLeft ∧
        (finSumFinEquiv.symm (Fin.cast hdim_v_tgt (idx v))).isLeft ∧
        (∑ d : Fin n, w d (idx d) = 0)
    · rcases hcond with ⟨hu_l, hv_l, hw_z⟩
      rcases hu : finSumFinEquiv.symm (Fin.cast hdim_u_tgt (idx u)) with iu | ju
      · rcases hv : finSumFinEquiv.symm (Fin.cast hdim_v_tgt (idx v)) with rv | jv
        · dsimp only [coeffIso, concCoeffIso]; rw [hu, hv]; dsimp only
          by_cases heq : rv.1 = iu.1 + ∑ j : Fin (n - 2), (idx ⟨j.1, by omega⟩).1
          · exfalso; apply hnot
            let i_pre : (j : Fin (n - 1)) → Fin (extendLast (b + 1) j) := fun j =>
              if hj : j.1 < n - 2 then
                Fin.cast (by simp only [extendLast, concExtendLast, dif_pos hj] :
                    extendLast (b + 1) j = a_sh ⟨j.1, hj⟩).symm
                  (Fin.cast (by simp only [tgtDims, concTgtDims, dif_pos hj]) (idx ⟨j.1, by omega⟩))
              else Fin.cast (by simp only [extendLast, concExtendLast, dif_neg hj]; dsimp [d_in]; omega) iu
            have hi_sh : ∀ j : Fin (n - 2), (i_pre ⟨j.1, by omega⟩).1 = (idx ⟨j.1, by omega⟩).1 := fun j => by
              dsimp only [i_pre]; rw [dif_pos j.2]; simp only [Fin.val_cast]
            have hi_last : (i_pre ⟨n - 2, by omega⟩).1 = iu.1 := by
              dsimp only [i_pre]; rw [dif_neg (lt_irrefl _)]; simp only [Fin.val_cast]
            refine Finset.mem_map.mpr ⟨i_pre, Finset.mem_univ _, funext fun d => ?_⟩
            ext
            change (emb0_fn i_pre d).1 = (idx d).1
            dsimp only [emb0_fn]
            by_cases hd2 : d.1 < n - 2
            · rw [dif_pos hd2]; simp only [i_pre, dif_pos hd2, Fin.val_cast]
            · rw [dif_neg hd2]
              by_cases hdu : d = u
              · subst hdu; rw [dif_pos rfl]
                have h1 := congrArg (Fin.cast hdim_u_tgt.symm ∘ finSumFinEquiv) hu
                simp only [Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self, Equiv.apply_symm_apply] at h1
                rw [h1]
                congr 1; congr 1; apply congrArg finSumFinEquiv; apply congrArg Sum.inl; ext
                have hu1 : u.1 < n - 1 := by dsimp [u]; omega
                simp only [Fin.val_cast, polyIdx, dif_pos hu1]
                exact hi_last
              · have hdv : d = v := Fin.ext (by have := d.2; have h1 : d.1 ≠ n - 2 := fun h => hdu (Fin.ext h); dsimp [v]; omega)
                subst hdv; rw [dif_neg huv.symm]
                have h1 := congrArg (Fin.cast hdim_v_tgt.symm ∘ finSumFinEquiv) hv
                simp only [Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self, Equiv.apply_symm_apply] at h1
                rw [h1]
                congr 1; congr 1; apply congrArg finSumFinEquiv; apply congrArg Sum.inl; ext
                have hv1 : ¬ v.1 < n - 1 := by dsimp [v]; omega
                simp only [Fin.val_cast, polyIdx, dif_neg hv1]
                rw [heq]
                have hn1 : (n - 2) + 1 = n - 1 := by omega
                let e : Fin ((n - 2) + 1) ≃ Fin (n - 1) := finCongr hn1
                rw [← e.sum_comp, Fin.sum_univ_castSucc, add_comm]
                rw [show (i_pre (e (Fin.last (n - 2)))).1 = iu.1 from hi_last]
                congr 1
                exact Finset.sum_congr rfl fun j _ => hi_sh j
          · rw [if_neg heq, zero_smul]; split_ifs <;> rfl
        · rw [hv] at hv_l; exact False.elim (Bool.false_ne_true hv_l)
      · rw [hu] at hu_l; exact False.elim (Bool.false_ne_true hu_l)
    · rw [if_neg hcond]

private lemma conc_term1 {K : Type u} [Field K] {n : ℕ} (hn3 : 3 ≤ n)
    (a_sh : Fin (n - 2) → ℕ) {b : ℕ} (_hb : 2 ≤ b)
    (hdim_blk1_u : polyDims (concExtendLast a_sh (b - 1)) ⟨n - 2, by omega⟩ = b - 1)
    (hdim_blk1_v : polyDims (concExtendLast a_sh (b - 1)) ⟨n - 1, by omega⟩ = (∑ j : Fin (n - 2), (a_sh j - 1)) + b - 1)
    (hdim_blk1_sh : ∀ d : Fin n, d.1 < n - 2 →
      concTgtDims hn3 a_sh b d = polyDims (concExtendLast a_sh (b - 1)) d)
    (g1 : ∀ d : Fin n, (polyMulTensor K n (concExtendLast a_sh (b - 1))).V d →ₗ[K]
      (Fin (concTgtDims hn3 a_sh b d) → K))
    (hg1_sh : ∀ (d : Fin n) (hd : d.1 < n - 2)
      (g : Fin (polyDims (concExtendLast a_sh (b - 1)) d) → K) col,
      g1 d g col = g (Fin.cast (hdim_blk1_sh d hd) col))
    (hg1_u : g1 ⟨n - 2, by omega⟩ = concIncU1 K hn3 a_sh b hdim_blk1_u)
    (hg1_v : g1 ⟨n - 1, by omega⟩ = concIncV1 K hn3 a_sh b hdim_blk1_v) :
    let u : Fin n := ⟨n - 2, by omega⟩
    let v : Fin n := ⟨n - 1, by omega⟩
    let S_deg : ℕ := ∑ j : Fin (n - 2), (a_sh j - 1)
    let d_in : ℕ := b - 1
    let d_out : ℕ := S_deg + b - 1
    let tgtDims := concTgtDims hn3 a_sh b
    let hdim_u_tgt : tgtDims u = (d_in + 2) + d_in := concTgtDims_u hn3 a_sh b
    let hdim_v_tgt : tgtDims v = (d_out + 2) + d_out := concTgtDims_v hn3 a_sh b
    let w := concW hn3 a_sh b
    let coeffIso := concCoeffIso K hn3 a_sh b
    let V : Fin n → Type u := fun d => Fin (tgtDims d) → K
    PiTensorProduct.map g1 (polyMulTensor K n (concExtendLast a_sh (b - 1))).t =
      ∑ idx : (∀ d : Fin n, Fin (tgtDims d)),
        if (finSumFinEquiv.symm (Fin.cast hdim_u_tgt (idx u))).isRight ∧
           (finSumFinEquiv.symm (Fin.cast hdim_v_tgt (idx v))).isRight ∧
           (∑ d : Fin n, w d (idx d) = 0) then
          coeffIso idx • tprod K (fun d => (Pi.single (idx d) (1 : K) : V d))
        else 0 := by
  intro u v S_deg d_in d_out tgtDims hdim_u_tgt hdim_v_tgt w coeffIso V
  have huv : u ≠ v := fun h => by have := congrArg Fin.val h; dsimp [u, v] at this; omega
  let extendLast := concExtendLast a_sh
  let emb1_fn : ((j : Fin (n - 1)) → Fin (extendLast (b - 1) j)) →
      (∀ d : Fin n, Fin (tgtDims d)) := fun i d =>
    if hd : d.1 < n - 2 then
      Fin.cast (by simp only [tgtDims, concTgtDims, dif_pos hd] : tgtDims d = a_sh ⟨d.1, hd⟩).symm
        (Fin.cast (by simp only [extendLast, concExtendLast, dif_pos hd]) (i ⟨d.1, by omega⟩))
    else if hdu : d = u then
      Fin.cast (by subst hdu; exact hdim_u_tgt.symm)
        (finSumFinEquiv (.inr (Fin.cast hdim_blk1_u (polyIdx (extendLast (b - 1)) i u))))
    else
      Fin.cast (by
        have hdv : d = v := Fin.ext (by have := d.2; have h1 : d.1 ≠ n - 2 := fun h => hdu (Fin.ext h); dsimp [v]; omega)
        subst hdv; exact hdim_v_tgt.symm)
        (finSumFinEquiv (.inr (Fin.cast hdim_blk1_v (polyIdx (extendLast (b - 1)) i v))))
  let emb1 : ((j : Fin (n - 1)) → Fin (extendLast (b - 1) j)) ↪
      (∀ d : Fin n, Fin (tgtDims d)) :=
    ⟨emb1_fn,
     fun i₁ i₂ h => by
       funext j; ext
       by_cases hj : j.1 < n - 2
       · have hv := congrArg Fin.val (congrFun h ⟨j.1, by omega⟩)
         simp only [emb1_fn, dif_pos hj, Fin.val_cast] at hv
         exact hv
       · have hval_j : j.1 = n - 2 := by have := j.2; omega
         have hj_eq : j = ⟨n - 2, by omega⟩ := Fin.ext hval_j
         rw [hj_eq]
         have hv := congrArg Fin.val (congrFun h u)
         have hnot_u : ¬ u.1 < n - 2 := by dsimp [u]; omega
         simp only [emb1_fn, dif_neg hnot_u, ↓reduceDIte] at hv
         have hfeq : finSumFinEquiv (m := d_in + 2) (n := d_in)
             (.inr (Fin.cast hdim_blk1_u (polyIdx (extendLast (b - 1)) i₁ u))) =
             finSumFinEquiv (.inr (Fin.cast hdim_blk1_u (polyIdx (extendLast (b - 1)) i₂ u))) :=
           Fin.ext hv
         have hsum_eq := finSumFinEquiv.injective hfeq
         have hval := congrArg (fun x => match x with | .inl _ => 0 | .inr r => r.1) hsum_eq
         have hu1 : u.1 < n - 1 := by dsimp [u]; omega
         simp only [Fin.val_cast, polyIdx, dif_pos hu1] at hval
         exact hval⟩
  refine polyMul_map_embed (extendLast (b - 1)) tgtDims g1 emb1 (fun i d => ?_)
    (fun idx => if (finSumFinEquiv.symm (Fin.cast hdim_u_tgt (idx u))).isRight ∧
         (finSumFinEquiv.symm (Fin.cast hdim_v_tgt (idx v))).isRight ∧
         (∑ d : Fin n, w d (idx d) = 0) then
        coeffIso idx • tprod K (fun d => (Pi.single (idx d) (1 : K) : V d))
      else 0) ?_ ?_
  · by_cases hd2 : d.1 < n - 2
    · have hg_eq : g1 d (Pi.single (polyIdx (extendLast (b - 1)) i d) (1 : K)) =
          fun col => (Pi.single (polyIdx (extendLast (b - 1)) i d) (1 : K) :
            Fin (polyDims (extendLast (b - 1)) d) → K) (Fin.cast (hdim_blk1_sh d hd2) col) :=
        funext fun col => hg1_sh d hd2 _ col
      rw [hg_eq, piSingle_precomp_cast]
      congr 1; change _ = emb1_fn i d
      dsimp only [emb1_fn]; rw [dif_pos hd2]; ext
      simp only [Fin.val_cast, polyIdx, dif_pos (by omega : d.1 < n - 1)]
    · by_cases hdu : d = u
      · subst hdu; rw [hg1_u, concIncU1_single]
        congr 1; ext; change _ = (emb1_fn i u).1
        dsimp only [emb1_fn]; rw [dif_neg hd2, dif_pos rfl]
      · have hdv : d = v := Fin.ext (by have := d.2; have h1 : d.1 ≠ n - 2 := fun h => hdu (Fin.ext h); dsimp [v]; omega)
        subst hdv; rw [hg1_v, concIncV1_single]
        congr 1; ext; change _ = (emb1_fn i v).1
        dsimp only [emb1_fn]; rw [dif_neg hd2, dif_neg huv.symm]
  · intro i
    have hu_r : finSumFinEquiv.symm (Fin.cast hdim_u_tgt (emb1 i u)) =
        .inr (Fin.cast hdim_blk1_u (polyIdx (extendLast (b - 1)) i u)) := by
      change finSumFinEquiv.symm (Fin.cast hdim_u_tgt (if h : u.1 < n - 2 then _ else if hdu : u = u then _ else _)) = _
      rw [dif_neg (by dsimp [u]; omega), dif_pos rfl, Fin.cast_cast, Fin.cast_eq_self, Equiv.symm_apply_apply]
    have hv_r : finSumFinEquiv.symm (Fin.cast hdim_v_tgt (emb1 i v)) =
        .inr (Fin.cast hdim_blk1_v (polyIdx (extendLast (b - 1)) i v)) := by
      change finSumFinEquiv.symm (Fin.cast hdim_v_tgt (if h : v.1 < n - 2 then _ else if hdu : v = u then _ else _)) = _
      rw [dif_neg (by dsimp [v]; omega), dif_neg huv.symm, Fin.cast_cast, Fin.cast_eq_self, Equiv.symm_apply_apply]
    have hmem_c : (finSumFinEquiv.symm (Fin.cast hdim_u_tgt (emb1 i u))).isRight ∧
        (finSumFinEquiv.symm (Fin.cast hdim_v_tgt (emb1 i v))).isRight ∧
        ∑ d : Fin n, w d (emb1 i d) = 0 := by
      refine ⟨by rw [hu_r]; rfl, by rw [hv_r]; rfl, ?_⟩
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u),
        ← Finset.add_sum_erase (Finset.univ.erase u) _ (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩)]
      have hrest : ∑ d ∈ (Finset.univ.erase u).erase v, w d (emb1 i d) = 0 :=
        Finset.sum_eq_zero fun d hd =>
          concW_ne hn3 a_sh b (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hd))
            (Finset.ne_of_mem_erase hd) (emb1 i d)
      rw [hrest, add_zero]
      dsimp only [w]; rw [concW_u, concW_v, hu_r, hv_r]; ring
    have hcoeff1 : coeffIso (emb1 i) = 1 := by
      dsimp only [coeffIso, concCoeffIso]; rw [hu_r, hv_r]; dsimp only
      rw [if_pos]
      have hv1 : ¬ v.1 < n - 1 := by dsimp [v]; omega
      have hu1 : u.1 < n - 1 := by dsimp [u]; omega
      simp only [Fin.val_cast, polyIdx, dif_neg hv1, dif_pos hu1]
      have hemb_sh : ∀ j : Fin (n - 2), (emb1 i ⟨j.1, by omega⟩).1 = (i ⟨j.1, by omega⟩).1 := fun j => by
        change (emb1_fn i ⟨j.1, by omega⟩).1 = (i ⟨j.1, by omega⟩).1
        dsimp only [emb1_fn]; rw [dif_pos j.2]; simp only [Fin.val_cast]
      rw [Finset.sum_congr rfl fun j _ => hemb_sh j]
      have hn1 : (n - 2) + 1 = n - 1 := by omega
      let e : Fin ((n - 2) + 1) ≃ Fin (n - 1) := finCongr hn1
      rw [← e.sum_comp, Fin.sum_univ_castSucc, add_comm]
      congr 1
    rw [if_pos hmem_c, hcoeff1, one_smul]
  · intro idx hnot
    by_cases hcond : (finSumFinEquiv.symm (Fin.cast hdim_u_tgt (idx u))).isRight ∧
        (finSumFinEquiv.symm (Fin.cast hdim_v_tgt (idx v))).isRight ∧
        (∑ d : Fin n, w d (idx d) = 0)
    · rcases hcond with ⟨hu_r, hv_r, hw_z⟩
      rcases hu : finSumFinEquiv.symm (Fin.cast hdim_u_tgt (idx u)) with iu | ju
      · rw [hu] at hu_r; exact False.elim (Bool.false_ne_true hu_r)
      · rcases hv : finSumFinEquiv.symm (Fin.cast hdim_v_tgt (idx v)) with rv | jv
        · rw [hv] at hv_r; exact False.elim (Bool.false_ne_true hv_r)
        · dsimp only [coeffIso, concCoeffIso]; rw [hu, hv]; dsimp only
          by_cases heq : jv.1 = ju.1 + ∑ j : Fin (n - 2), (idx ⟨j.1, by omega⟩).1
          · exfalso; apply hnot
            let i_pre : (j : Fin (n - 1)) → Fin (extendLast (b - 1) j) := fun j =>
              if hj : j.1 < n - 2 then
                Fin.cast (by simp only [extendLast, concExtendLast, dif_pos hj] :
                    extendLast (b - 1) j = a_sh ⟨j.1, hj⟩).symm
                  (Fin.cast (by simp only [tgtDims, concTgtDims, dif_pos hj]) (idx ⟨j.1, by omega⟩))
              else Fin.cast (by simp only [extendLast, concExtendLast, dif_neg hj]; rfl) ju
            have hi_sh : ∀ j : Fin (n - 2), (i_pre ⟨j.1, by omega⟩).1 = (idx ⟨j.1, by omega⟩).1 := fun j => by
              dsimp only [i_pre]; rw [dif_pos j.2]; simp only [Fin.val_cast]
            have hi_last : (i_pre ⟨n - 2, by omega⟩).1 = ju.1 := by
              dsimp only [i_pre]; rw [dif_neg (lt_irrefl _)]; simp only [Fin.val_cast]
            refine Finset.mem_map.mpr ⟨i_pre, Finset.mem_univ _, funext fun d => ?_⟩
            ext
            change (emb1_fn i_pre d).1 = (idx d).1
            dsimp only [emb1_fn]
            by_cases hd2 : d.1 < n - 2
            · rw [dif_pos hd2]; simp only [i_pre, dif_pos hd2, Fin.val_cast]
            · rw [dif_neg hd2]
              by_cases hdu : d = u
              · subst hdu; rw [dif_pos rfl]
                have h1 := congrArg (Fin.cast hdim_u_tgt.symm ∘ finSumFinEquiv) hu
                simp only [Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self, Equiv.apply_symm_apply] at h1
                rw [h1]
                congr 1; congr 1; apply congrArg finSumFinEquiv; apply congrArg Sum.inr; ext
                have hu1 : u.1 < n - 1 := by dsimp [u]; omega
                simp only [Fin.val_cast, polyIdx, dif_pos hu1]
                exact hi_last
              · have hdv : d = v := Fin.ext (by have := d.2; have h1 : d.1 ≠ n - 2 := fun h => hdu (Fin.ext h); dsimp [v]; omega)
                subst hdv; rw [dif_neg huv.symm]
                have h1 := congrArg (Fin.cast hdim_v_tgt.symm ∘ finSumFinEquiv) hv
                simp only [Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self, Equiv.apply_symm_apply] at h1
                rw [h1]
                congr 1; congr 1; apply congrArg finSumFinEquiv; apply congrArg Sum.inr; ext
                have hv1 : ¬ v.1 < n - 1 := by dsimp [v]; omega
                simp only [Fin.val_cast, polyIdx, dif_neg hv1]
                rw [heq]
                have hn1 : (n - 2) + 1 = n - 1 := by omega
                let e : Fin ((n - 2) + 1) ≃ Fin (n - 1) := finCongr hn1
                rw [← e.sum_comp, Fin.sum_univ_castSucc, add_comm]
                rw [show (i_pre (e (Fin.last (n - 2)))).1 = ju.1 from hi_last]
                congr 1
                refine Finset.sum_congr rfl fun j _ => ?_
                dsimp only [i_pre]
                rw [dif_pos (by simp only [e, finCongr_apply, Fin.val_cast, Fin.val_castSucc, j.2])]
                rfl
          · rw [if_neg heq, zero_smul, ite_self]
    · rw [if_neg hcond]

lemma lem_concavity_degeneration {K : Type u} [Field K] {n : ℕ} (hn3 : 3 ≤ n)
    (a_sh : Fin (n - 2) → ℕ) (_ha_sh : ∀ j, 0 < a_sh j) {b : ℕ} (hb : 2 ≤ b) :
    let u : Fin n := ⟨n - 2, by omega⟩
    let v : Fin n := ⟨n - 1, by omega⟩
    let extendLast (x : ℕ) : Fin (n - 1) → ℕ :=
      fun j => if hj : j.1 < n - 2 then a_sh ⟨j.1, hj⟩ else x
    let blocks : Fin 2 → TensorObj K n :=
      ![polyMulTensor K n (extendLast (b + 1)), polyMulTensor K n (extendLast (b - 1))]
    ∃ A_tgt : TensorObj K n,
      IsAlignedPartialSum A_tgt blocks ∧
      Degenerates A_tgt (TensorObj.kron (polyMulTensor K n (extendLast b)) (edgeTensor K u v 2)) := by
  intro u v extendLast blocks
  have huv : u ≠ v := fun h => by
    have := congrArg Fin.val h; dsimp [u, v] at this; omega
  set S_deg : ℕ := ∑ j : Fin (n - 2), (a_sh j - 1)
  have hout_x : ∀ x : ℕ, 0 < x → 1 + ∑ j : Fin (n - 1), (extendLast x j - 1) = S_deg + x := by
    intro x hx
    dsimp [extendLast, S_deg]
    have hn1 : (n - 2) + 1 = n - 1 := by omega
    let e : Fin ((n - 2) + 1) ≃ Fin (n - 1) := finCongr hn1
    rw [← e.sum_comp, Fin.sum_univ_castSucc]
    have h1 : ∑ j : Fin (n - 2),
        ((if hj : (e j.castSucc).1 < n - 2 then a_sh ⟨(e j.castSucc).1, hj⟩ else x) - 1) =
        ∑ j : Fin (n - 2), (a_sh j - 1) :=
      Finset.sum_congr rfl fun j _ => by simp only [e, finCongr_apply, Fin.val_cast, Fin.val_castSucc, j.2, ↓reduceDIte]
    have h2 : (if hj : (e (Fin.last (n - 2))).1 < n - 2 then
        a_sh ⟨(e (Fin.last (n - 2))).1, hj⟩ else x) - 1 = x - 1 := by
      simp only [e, finCongr_apply, Fin.val_cast, Fin.val_last, lt_self_iff_false, ↓reduceDIte]
    rw [h1, h2]; omega
  set d_in : ℕ := b - 1
  set d_out : ℕ := S_deg + b - 1
  let tgtDims := concTgtDims hn3 a_sh b
  have hdim_u_tgt : tgtDims u = (d_in + 2) + d_in := concTgtDims_u hn3 a_sh b
  have hdim_v_tgt : tgtDims v = (d_out + 2) + d_out := concTgtDims_v hn3 a_sh b
  let w := concW hn3 a_sh b
  let coeffIso := concCoeffIso K hn3 a_sh b
  let V : Fin n → Type u := fun d => Fin (tgtDims d) → K
  let A_tgt : TensorObj K n :=
    { V := V
      t := ∑ idx : (∀ d : Fin n, Fin (tgtDims d)),
        if ∑ d : Fin n, w d (idx d) = 0 then
          coeffIso idx • tprod K (fun d => (Pi.single (idx d) (1 : K) : V d))
        else 0 }
  have hdeg_tgt_src : Degenerates A_tgt
      (TensorObj.kron (polyMulTensor K n (extendLast b)) (edgeTensor K u v 2)) := by
    change Degenerates (concATgt K hn3 a_sh b)
      (TensorObj.kron (polyMulTensor K n (concExtendLast a_sh b)) (edgeTensor K u v 2))
    exact GTCP34Sol.degenerates_trans (conc_deg_tgt_iso K hn3 a_sh b)
      (conc_deg_iso_src K hn3 a_sh hb)
  have hdim_blk0_u : polyDims (extendLast (b + 1)) u = d_in + 2 := by
    have hu1 : u.1 < n - 1 := by dsimp [u]; omega
    have hu2 : ¬ u.1 < n - 2 := by dsimp [u]; omega
    dsimp [polyDims, extendLast]; rw [dif_pos hu1, dif_neg hu2]; dsimp [d_in]; omega
  have hdim_blk1_u : polyDims (extendLast (b - 1)) u = d_in := by
    have hu1 : u.1 < n - 1 := by dsimp [u]; omega
    have hu2 : ¬ u.1 < n - 2 := by dsimp [u]; omega
    dsimp [polyDims, extendLast]; rw [dif_pos hu1, dif_neg hu2]
  have hdim_blk0_v : polyDims (extendLast (b + 1)) v = d_out + 2 := by
    have hv1 : ¬ v.1 < n - 1 := by dsimp [v]; omega
    dsimp [polyDims]; rw [dif_neg hv1, hout_x (b + 1) (by omega)]; dsimp [d_out]; omega
  have hdim_blk1_v : polyDims (extendLast (b - 1)) v = d_out := by
    have hv1 : ¬ v.1 < n - 1 := by dsimp [v]; omega
    dsimp [polyDims]; rw [dif_neg hv1, hout_x (b - 1) (by omega)]; dsimp [d_out]; omega
  have hdim_blk0_sh : ∀ d : Fin n, d.1 < n - 2 →
      tgtDims d = polyDims (extendLast (b + 1)) d := fun d hd => by
    have hd1 : d.1 < n - 1 := by omega
    dsimp [tgtDims, concTgtDims, polyDims, extendLast]; rw [dif_pos hd, dif_pos hd1, dif_pos hd]
  have hdim_blk1_sh : ∀ d : Fin n, d.1 < n - 2 →
      tgtDims d = polyDims (extendLast (b - 1)) d := fun d hd => by
    have hd1 : d.1 < n - 1 := by omega
    dsimp [tgtDims, concTgtDims, polyDims, extendLast]; rw [dif_pos hd, dif_pos hd1, dif_pos hd]
  let incU : ∀ h : Fin 2, (blocks h).V u →ₗ[K] A_tgt.V u := fun h =>
    match h with
    | ⟨0, _⟩ => concIncU0 K hn3 a_sh b hdim_blk0_u
    | ⟨1, _⟩ => concIncU1 K hn3 a_sh b hdim_blk1_u
  let projU_blk0 : A_tgt.V u →ₗ[K] (blocks 0).V u :=
    { toFun := fun g r => g (Fin.cast hdim_u_tgt.symm (finSumFinEquiv (.inl (Fin.cast hdim_blk0_u r))))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let projU_blk1 : A_tgt.V u →ₗ[K] (blocks 1).V u :=
    { toFun := fun g j => g (Fin.cast hdim_u_tgt.symm (finSumFinEquiv (.inr (Fin.cast hdim_blk1_u j))))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let projU_blk : ∀ h : Fin 2, A_tgt.V u →ₗ[K] (blocks h).V u := fun h =>
    match h with
    | ⟨0, _⟩ => projU_blk0
    | ⟨1, _⟩ => projU_blk1
  let incV : ∀ h : Fin 2, (blocks h).V v →ₗ[K] A_tgt.V v := fun h =>
    match h with
    | ⟨0, _⟩ => concIncV0 K hn3 a_sh b hdim_blk0_v
    | ⟨1, _⟩ => concIncV1 K hn3 a_sh b hdim_blk1_v
  let projV_blk0 : A_tgt.V v →ₗ[K] (blocks 0).V v :=
    { toFun := fun g r => g (Fin.cast hdim_v_tgt.symm (finSumFinEquiv (.inl (Fin.cast hdim_blk0_v r))))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let projV_blk1 : A_tgt.V v →ₗ[K] (blocks 1).V v :=
    { toFun := fun g j => g (Fin.cast hdim_v_tgt.symm (finSumFinEquiv (.inr (Fin.cast hdim_blk1_v j))))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let projV_blk : ∀ h : Fin 2, A_tgt.V v →ₗ[K] (blocks h).V v := fun h =>
    match h with
    | ⟨0, _⟩ => projV_blk0
    | ⟨1, _⟩ => projV_blk1
  let g_al : ∀ h : Fin 2, ∀ d : Fin n, (blocks h).V d →ₗ[K] A_tgt.V d := fun h d =>
    match h with
    | ⟨0, _⟩ =>
      if hd : d.1 < n - 2 then
        { toFun := fun g col => g (Fin.cast (hdim_blk0_sh d hd) col)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      else if hdu : d = u then hdu ▸ incU 0
      else
        have hdv : d = v := Fin.ext (by have := d.2; have h1 : d.1 ≠ n - 2 := fun h => hdu (Fin.ext h); dsimp [v]; omega)
        hdv ▸ incV 0
    | ⟨1, _⟩ =>
      if hd : d.1 < n - 2 then
        { toFun := fun g col => g (Fin.cast (hdim_blk1_sh d hd) col)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      else if hdu : d = u then hdu ▸ incU 1
      else
        have hdv : d = v := Fin.ext (by have := d.2; have h1 : d.1 ≠ n - 2 := fun h => hdu (Fin.ext h); dsimp [v]; omega)
        hdv ▸ incV 1
  have halign_A : IsAlignedPartialSum A_tgt blocks := by
    refine ⟨g_al, ?_, ?_, ?_⟩
    · intro h d hd
      fin_cases h
      · dsimp only [g_al]; rw [dif_pos hd]
        exact ⟨fun x y heq => by funext p; exact (congrFun heq (Fin.cast (hdim_blk0_sh d hd).symm p)).trans (by change y (Fin.cast _ (Fin.cast _ p)) = y p; rw [Fin.cast_cast, Fin.cast_eq_self]),
               fun y => ⟨fun p => y (Fin.cast (hdim_blk0_sh d hd).symm p), by funext col; change y (Fin.cast _ (Fin.cast _ col)) = y col; rw [Fin.cast_cast, Fin.cast_eq_self]⟩⟩
      · dsimp only [g_al]; rw [dif_pos hd]
        exact ⟨fun x y heq => by funext p; exact (congrFun heq (Fin.cast (hdim_blk1_sh d hd).symm p)).trans (by change y (Fin.cast _ (Fin.cast _ p)) = y p; rw [Fin.cast_cast, Fin.cast_eq_self]),
               fun y => ⟨fun p => y (Fin.cast (hdim_blk1_sh d hd).symm p), by funext col; change y (Fin.cast _ (Fin.cast _ col)) = y col; rw [Fin.cast_cast, Fin.cast_eq_self]⟩⟩
    · intro d hd
      rcases eq_or_lt_of_le hd with hdu_val | hdv_val
      · have hdu : d = u := Fin.ext (by dsimp [u]; omega)
        subst hdu
        refine GTCP35.iSupIndep_of_proj (fun h => g_al h u) projU_blk fun h₁ h₂ x => ?_
        have hg_u : ∀ h : Fin 2, g_al h u = incU h := fun h => by
          match h with
          | ⟨0, _⟩ => dsimp only [g_al]; rw [dif_neg (by dsimp [u]; omega), dif_pos rfl]
          | ⟨1, _⟩ => dsimp only [g_al]; rw [dif_neg (by dsimp [u]; omega), dif_pos rfl]
        rw [hg_u h₁]
        match h₁, h₂ with
        | ⟨0, _⟩, ⟨0, _⟩ =>
          rw [dif_pos rfl]; funext r
          erw [concIncU0_apply K hn3 a_sh b hdim_blk0_u]; rw [Fin.cast_cast, Fin.cast_eq_self, Equiv.symm_apply_apply]; dsimp only
          erw [Fin.cast_cast, Fin.cast_eq_self]
        | ⟨0, _⟩, ⟨1, _⟩ =>
          rw [dif_neg (fun h => by cases h)]; funext r
          erw [concIncU0_apply K hn3 a_sh b hdim_blk0_u]; rw [Fin.cast_cast, Fin.cast_eq_self, Equiv.symm_apply_apply]; rfl
        | ⟨1, _⟩, ⟨0, _⟩ =>
          rw [dif_neg (fun h => by cases h)]; funext r
          erw [concIncU1_apply K hn3 a_sh b hdim_blk1_u]; rw [Fin.cast_cast, Fin.cast_eq_self, Equiv.symm_apply_apply]; rfl
        | ⟨1, _⟩, ⟨1, _⟩ =>
          rw [dif_pos rfl]; funext r
          erw [concIncU1_apply K hn3 a_sh b hdim_blk1_u]; rw [Fin.cast_cast, Fin.cast_eq_self, Equiv.symm_apply_apply]; dsimp only
          erw [Fin.cast_cast, Fin.cast_eq_self]
      · have hdv : d = v := Fin.ext (by have := d.2; dsimp [v]; omega)
        subst hdv
        refine GTCP35.iSupIndep_of_proj (fun h => g_al h v) projV_blk fun h₁ h₂ x => ?_
        have hg_v : ∀ h : Fin 2, g_al h v = incV h := fun h => by
          match h with
          | ⟨0, _⟩ => dsimp only [g_al]; rw [dif_neg (by dsimp [v]; omega), dif_neg huv.symm]
          | ⟨1, _⟩ => dsimp only [g_al]; rw [dif_neg (by dsimp [v]; omega), dif_neg huv.symm]
        rw [hg_v h₁]
        match h₁, h₂ with
        | ⟨0, _⟩, ⟨0, _⟩ =>
          rw [dif_pos rfl]; funext r
          erw [concIncV0_apply K hn3 a_sh b hdim_blk0_v]; rw [Fin.cast_cast, Fin.cast_eq_self, Equiv.symm_apply_apply]; dsimp only
          erw [Fin.cast_cast, Fin.cast_eq_self]
        | ⟨0, _⟩, ⟨1, _⟩ =>
          rw [dif_neg (fun h => by cases h)]; funext r
          erw [concIncV0_apply K hn3 a_sh b hdim_blk0_v]; rw [Fin.cast_cast, Fin.cast_eq_self, Equiv.symm_apply_apply]; rfl
        | ⟨1, _⟩, ⟨0, _⟩ =>
          rw [dif_neg (fun h => by cases h)]; funext r
          erw [concIncV1_apply K hn3 a_sh b hdim_blk1_v]; rw [Fin.cast_cast, Fin.cast_eq_self, Equiv.symm_apply_apply]; rfl
        | ⟨1, _⟩, ⟨1, _⟩ =>
          rw [dif_pos rfl]; funext r
          erw [concIncV1_apply K hn3 a_sh b hdim_blk1_v]; rw [Fin.cast_cast, Fin.cast_eq_self, Equiv.symm_apply_apply]; dsimp only
          erw [Fin.cast_cast, Fin.cast_eq_self]
    · rw [Fin.sum_univ_two]
      have hterm0 : PiTensorProduct.map (g_al 0) (blocks 0).t =
          ∑ idx : (∀ d : Fin n, Fin (tgtDims d)),
            if (finSumFinEquiv.symm (Fin.cast hdim_u_tgt (idx u))).isLeft ∧
               (finSumFinEquiv.symm (Fin.cast hdim_v_tgt (idx v))).isLeft ∧
               (∑ d : Fin n, w d (idx d) = 0) then
              coeffIso idx • tprod K (fun d => (Pi.single (idx d) (1 : K) : V d))
            else 0 :=
        conc_term0 hn3 a_sh hb hdim_blk0_u hdim_blk0_v hdim_blk0_sh (g_al 0)
          (fun d hd g col => by dsimp [g_al]; rw [dif_pos hd]; rfl)
          (by change g_al 0 u = incU 0; dsimp only [g_al]; rw [dif_neg (by dsimp [u]; omega), dif_pos rfl])
          (by change g_al 0 v = incV 0; dsimp only [g_al]; rw [dif_neg (by dsimp [v]; omega), dif_neg huv.symm])
      have hterm1 : PiTensorProduct.map (g_al 1) (blocks 1).t =
          ∑ idx : (∀ d : Fin n, Fin (tgtDims d)),
            if (finSumFinEquiv.symm (Fin.cast hdim_u_tgt (idx u))).isRight ∧
               (finSumFinEquiv.symm (Fin.cast hdim_v_tgt (idx v))).isRight ∧
               (∑ d : Fin n, w d (idx d) = 0) then
              coeffIso idx • tprod K (fun d => (Pi.single (idx d) (1 : K) : V d))
            else 0 :=
        conc_term1 hn3 a_sh hb hdim_blk1_u hdim_blk1_v hdim_blk1_sh (g_al 1)
          (fun d hd g col => by dsimp [g_al]; rw [dif_pos hd]; rfl)
          (by change g_al 1 u = incU 1; dsimp only [g_al]; rw [dif_neg (by dsimp [u]; omega), dif_pos rfl])
          (by change g_al 1 v = incV 1; dsimp only [g_al]; rw [dif_neg (by dsimp [v]; omega), dif_neg huv.symm])
      rw [hterm0, hterm1, ← Finset.sum_add_distrib]
      change (∑ idx : (∀ d : Fin n, Fin (tgtDims d)),
          if ∑ d : Fin n, w d (idx d) = 0 then
            coeffIso idx • tprod K (fun d => (Pi.single (idx d) (1 : K) : V d))
          else 0) = _
      symm
      refine Finset.sum_congr rfl fun idx _ => ?_
      have hsum_w : ∑ d : Fin n, w d (idx d) = w u (idx u) + w v (idx v) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u),
          ← Finset.add_sum_erase (Finset.univ.erase u) _
            (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩)]
        have hrest : ∑ d ∈ (Finset.univ.erase u).erase v, w d (idx d) = 0 :=
          Finset.sum_eq_zero fun d hd => by
            have hdv' : d ≠ v := Finset.ne_of_mem_erase hd
            have hdu' : d ≠ u := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hd)
            exact concW_ne hn3 a_sh b hdu' hdv' (idx d)
        rw [hrest, add_zero]
      by_cases hw0 : ∑ d : Fin n, w d (idx d) = 0
      · have hw_uv : w u (idx u) + w v (idx v) = 0 := hsum_w ▸ hw0
        dsimp only [w] at hw_uv
        rw [concW_u, concW_v] at hw_uv
        rcases hu : finSumFinEquiv.symm (Fin.cast hdim_u_tgt (idx u)) with i | j <;>
          rcases hv : finSumFinEquiv.symm (Fin.cast hdim_v_tgt (idx v)) with r | r
        · simp only [Sum.isLeft_inl, Sum.isRight_inl, Bool.false_eq_true, false_and, ↓reduceIte,
            hw0, and_self, add_zero]
        · simp only [hu, hv] at hw_uv; omega
        · simp only [hu, hv] at hw_uv; omega
        · simp only [Sum.isLeft_inr, Sum.isRight_inr, Bool.false_eq_true, false_and, ↓reduceIte,
            hw0, and_self, zero_add]
      · simp only [hw0, and_false, ↓reduceIte, add_zero]
  exact ⟨A_tgt, halign_A, hdeg_tgt_src⟩

theorem lem_concavity {K : Type u} [Field K] {n : ℕ} (hn : 1 < n) (hn3 : 3 ≤ n)
    (φ : Spec K n hn) :
    ∀ (j : Fin (n - 1)) (a : Fin (n - 1) → ℕ), (∀ i, 0 < a i) → ∀ b : ℕ, 2 ≤ b →
      profile φ (Function.update a j (b + 1)) + profile φ (Function.update a j (b - 1)) ≤
        2 * profile φ (Function.update a j b) := by
  intro j a ha b hb
  obtain ⟨hpos_prof, hsym_prof, _, _⟩ := lem_profile_basic hn hn3 φ
  let j_last : Fin (n - 1) := ⟨n - 2, by omega⟩
  let σ : Equiv.Perm (Fin (n - 1)) := Equiv.swap j j_last
  let a' : Fin (n - 1) → ℕ := (Function.update a j b) ∘ σ
  let a_sh : Fin (n - 2) → ℕ := fun i => a' ⟨i.1, by omega⟩
  have ha_sh : ∀ i, 0 < a_sh i := fun i => by
    dsimp [a_sh, a']
    by_cases h : σ ⟨i.1, by omega⟩ = j
    · rw [h, Function.update_self]; omega
    · rw [Function.update_of_ne h]; exact ha _
  let extendLast (x : ℕ) : Fin (n - 1) → ℕ :=
    fun k => if hk : k.1 < n - 2 then a_sh ⟨k.1, hk⟩ else x
  have hext : ∀ x : ℕ, 0 < x → ∀ k, 0 < extendLast x k := fun x hx k => by
    dsimp [extendLast]; split_ifs with hk
    · exact ha_sh ⟨k.1, hk⟩
    · exact hx
  have hupd_eq : ∀ x : ℕ, extendLast x = (Function.update a j x) ∘ σ := fun x => by
    funext k
    dsimp [extendLast, a_sh, a', Function.comp_apply]
    by_cases hk : k.1 < n - 2
    · rw [if_pos hk]
      have hk_ne : k ≠ j_last := fun h => by
        have hv := congrArg Fin.val h; dsimp [j_last] at hv; omega
      have hσk_ne : σ k ≠ j :=
        fun h => hk_ne (σ.injective (h.trans (Equiv.swap_apply_right j j_last).symm))
      rw [Function.update_of_ne hσk_ne, Function.update_of_ne hσk_ne]
    · rw [if_neg hk]
      have hk_eq : k = j_last := Fin.ext (by have := k.2; dsimp [j_last]; omega)
      subst hk_eq
      dsimp [σ]
      rw [Equiv.swap_apply_right, Function.update_self]
  set A_val := profile φ (extendLast (b + 1))
  set B_val := profile φ (extendLast (b - 1))
  have hA_pos : 0 < A_val := hpos_prof _ (hext (b + 1) (by omega))
  have hB_pos : 0 < B_val := hpos_prof _ (hext (b - 1) (by omega))
  set θ₀ : ℝ := A_val / (A_val + B_val)
  let θ : Fin 2 → ℝ := ![θ₀, 1 - θ₀]
  have hθ_nn : ∀ i : Fin 2, 0 ≤ θ i := fun i => by
    fin_cases i
    · dsimp only [θ, θ₀]; exact div_nonneg hA_pos.le (add_pos hA_pos hB_pos).le
    · dsimp only [θ, θ₀]
      have hAB_pos : 0 < A_val + B_val := add_pos hA_pos hB_pos
      have hle1 : A_val / (A_val + B_val) ≤ 1 := (div_le_one hAB_pos).mpr (le_add_of_nonneg_right hB_pos.le)
      exact sub_nonneg.mpr hle1
  have hθ_sum : ∑ i : Fin 2, θ i = 1 := by simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, θ, add_sub_cancel]
  obtain ⟨A_tgt, halign_A, hdeg⟩ := lem_concavity_degeneration (K := K) hn3 a_sh ha_sh hb
  let u : Fin n := ⟨n - 2, by omega⟩
  let v : Fin n := ⟨n - 1, by omega⟩
  have huv : u ≠ v := fun h => by
    have := congrArg Fin.val h; dsimp [u, v] at this; omega
  let blocks : Fin 2 → TensorObj K n :=
    ![polyMulTensor K n (extendLast (b + 1)), polyMulTensor K n (extendLast (b - 1))]
  have hblocks_nz : ∀ i : Fin 2, (blocks i).t ≠ 0 := fun i => by
    fin_cases i
    · exact polyMulTensor_ne_zero hn _ (hext (b + 1) (by omega))
    · exact polyMulTensor_ne_zero hn _ (hext (b - 1) (by omega))
  have hper_π : ∀ π : Equiv.Perm (Fin n),
      Real.exp (specWeight (permuteSpectralPoint φ π) u v * ∑ i, Real.negMulLog (θ i)) *
        (permuteSpectralPoint φ π (TensorQ.toQ (polyMulTensor K n (extendLast (b + 1))))) ^ θ₀ *
        (permuteSpectralPoint φ π (TensorQ.toQ (polyMulTensor K n (extendLast (b - 1))))) ^ (1 - θ₀) ≤
      (2 : ℝ) ^ specWeight (permuteSpectralPoint φ π) u v *
        permuteSpectralPoint φ π (TensorQ.toQ (polyMulTensor K n (extendLast b))) := fun π => by
    have hent := GTCP35.corollary_3_5 hn (by omega : 1 ≤ 2) A_tgt blocks halign_A hblocks_nz
      (permuteSpectralPoint φ π) θ hθ_nn hθ_sum
    rw [Fin.prod_univ_two] at hent
    have h1 := GTCP34Sol.degenerates_spec_le hn hdeg (permuteSpectralPoint φ π)
    rw [TensorQ.toQ_kron, map_mul,
      spec_edgeTensor_pow hn (permuteSpectralPoint φ π) huv (by norm_num : 0 < 2)] at h1
    push_cast at h1
    rw [mul_comm _ ((2 : ℝ) ^ _)] at h1
    simpa [blocks, θ, mul_assoc] using hent.trans h1
  have ht_pos : 0 < tPhi φ := tPhi_pos hn hn3 φ
  have hnf_pos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  set inv_nt : ℝ := 1 / ((n.factorial : ℝ) * tPhi φ)
  have hinv_pos : 0 < inv_nt := one_div_pos.mpr (mul_pos hnf_pos ht_pos)
  have hprod_le :
      (∏ π : Equiv.Perm (Fin n),
        Real.exp (specWeight (permuteSpectralPoint φ π) u v * ∑ i, Real.negMulLog (θ i)) *
          (permuteSpectralPoint φ π (TensorQ.toQ (polyMulTensor K n (extendLast (b + 1))))) ^ θ₀ *
          (permuteSpectralPoint φ π (TensorQ.toQ (polyMulTensor K n (extendLast (b - 1))))) ^ (1 - θ₀)) ^ inv_nt ≤
      (∏ π : Equiv.Perm (Fin n),
        (2 : ℝ) ^ specWeight (permuteSpectralPoint φ π) u v *
          permuteSpectralPoint φ π (TensorQ.toQ (polyMulTensor K n (extendLast b)))) ^ inv_nt := by
    refine Real.rpow_le_rpow (Finset.prod_nonneg fun π _ => ?_)
      (Finset.prod_le_prod (fun π _ => ?_) (fun π _ => hper_π π)) hinv_pos.le
    · refine mul_nonneg (mul_nonneg (Real.exp_nonneg _)
        (Real.rpow_nonneg (MME.AsymptoticSpectrumPoint.nonneg _ _) _))
        (Real.rpow_nonneg (MME.AsymptoticSpectrumPoint.nonneg _ _) _)
    · refine mul_nonneg (mul_nonneg (Real.exp_nonneg _)
        (Real.rpow_nonneg (MME.AsymptoticSpectrumPoint.nonneg _ _) _))
        (Real.rpow_nonneg (MME.AsymptoticSpectrumPoint.nonneg _ _) _)
  have hRHS_eq :
      (∏ π : Equiv.Perm (Fin n),
        (2 : ℝ) ^ specWeight (permuteSpectralPoint φ π) u v *
          permuteSpectralPoint φ π (TensorQ.toQ (polyMulTensor K n (extendLast b)))) ^ inv_nt =
      2 * profile φ (extendLast b) := by
    rw [Finset.prod_mul_distrib,
      Real.mul_rpow (Finset.prod_nonneg fun _ _ => by positivity)
        (Finset.prod_nonneg fun π _ => MME.AsymptoticSpectrumPoint.nonneg _ _),
      ← Real.rpow_sum_of_pos zero_lt_two, sum_perm_specWeight hn hn3 φ huv,
      ← Real.rpow_mul zero_le_two, mul_one_div_cancel (mul_pos hnf_pos ht_pos).ne', Real.rpow_one]
    rfl
  have hLHS_eq :
      (∏ π : Equiv.Perm (Fin n),
        Real.exp (specWeight (permuteSpectralPoint φ π) u v * ∑ i, Real.negMulLog (θ i)) *
          (permuteSpectralPoint φ π (TensorQ.toQ (polyMulTensor K n (extendLast (b + 1))))) ^ θ₀ *
          (permuteSpectralPoint φ π (TensorQ.toQ (polyMulTensor K n (extendLast (b - 1))))) ^ (1 - θ₀)) ^ inv_nt =
      Real.exp (∑ i, Real.negMulLog (θ i)) * A_val ^ θ₀ * B_val ^ (1 - θ₀) := by
    have hrpow_nn : ∀ t : ℝ, ∀ u_t : TensorQ K n,
        0 ≤ ∏ π : Equiv.Perm (Fin n), (permuteSpectralPoint φ π u_t) ^ t :=
      fun t u_t => Finset.prod_nonneg fun π _ =>
        Real.rpow_nonneg (MME.AsymptoticSpectrumPoint.nonneg _ _) t
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Real.mul_rpow (mul_nonneg (Finset.prod_nonneg fun _ _ => Real.exp_nonneg _) (hrpow_nn _ _))
        (hrpow_nn _ _),
      Real.mul_rpow (Finset.prod_nonneg fun _ _ => Real.exp_nonneg _) (hrpow_nn _ _),
      ← Real.exp_sum, ← Finset.sum_mul, sum_perm_specWeight hn hn3 φ huv, ← Real.exp_mul,
      Real.finsetProd_rpow Finset.univ _
        (fun π _ => MME.AsymptoticSpectrumPoint.nonneg _ _) _,
      Real.finsetProd_rpow Finset.univ _
        (fun π _ => MME.AsymptoticSpectrumPoint.nonneg _ _) _,
      ← Real.rpow_mul (Finset.prod_nonneg fun π _ => MME.AsymptoticSpectrumPoint.nonneg _ _),
      ← Real.rpow_mul (Finset.prod_nonneg fun π _ => MME.AsymptoticSpectrumPoint.nonneg _ _),
      mul_comm θ₀ inv_nt, mul_comm (1 - θ₀) inv_nt,
      Real.rpow_mul (Finset.prod_nonneg fun π _ => MME.AsymptoticSpectrumPoint.nonneg _ _),
      Real.rpow_mul (Finset.prod_nonneg fun π _ => MME.AsymptoticSpectrumPoint.nonneg _ _)]
    have hexp_simp : (n.factorial : ℝ) * tPhi φ * (∑ i, Real.negMulLog (θ i)) * inv_nt =
        ∑ i, Real.negMulLog (θ i) := by
      dsimp [inv_nt]; field_simp [hnf_pos.ne', ht_pos.ne']
    rw [hexp_simp]
    rfl
  have hopt_θ : Real.exp (∑ i, Real.negMulLog (θ i)) * A_val ^ θ₀ * B_val ^ (1 - θ₀) =
      A_val + B_val := by
    have h1mθ : 1 - θ₀ = B_val / (A_val + B_val) := by
      dsimp [θ₀]; field_simp [(add_pos hA_pos hB_pos).ne']; ring
    have hθ_pos : 0 < θ₀ := div_pos hA_pos (add_pos hA_pos hB_pos)
    have h1mθ_pos : 0 < 1 - θ₀ := by rw [h1mθ]; exact div_pos hB_pos (add_pos hA_pos hB_pos)
    rw [Fin.sum_univ_two]
    dsimp [θ, Real.negMulLog]
    rw [Real.rpow_def_of_pos hA_pos, Real.rpow_def_of_pos hB_pos, ← Real.exp_add, ← Real.exp_add]
    have harg : -θ₀ * Real.log θ₀ + -(1 - θ₀) * Real.log (1 - θ₀) +
        Real.log A_val * θ₀ + Real.log B_val * (1 - θ₀) =
        Real.log (A_val + B_val) := by
      have hl1 : Real.log A_val - Real.log θ₀ = Real.log (A_val + B_val) := by
        dsimp [θ₀]; rw [Real.log_div hA_pos.ne' (add_pos hA_pos hB_pos).ne']; ring
      have hl2 : Real.log B_val - Real.log (1 - θ₀) = Real.log (A_val + B_val) := by
        rw [h1mθ, Real.log_div hB_pos.ne' (add_pos hA_pos hB_pos).ne']; ring
      calc -θ₀ * Real.log θ₀ + -(1 - θ₀) * Real.log (1 - θ₀) +
            Real.log A_val * θ₀ + Real.log B_val * (1 - θ₀)
          = θ₀ * (Real.log A_val - Real.log θ₀) +
              (1 - θ₀) * (Real.log B_val - Real.log (1 - θ₀)) := by ring
        _ = θ₀ * Real.log (A_val + B_val) + (1 - θ₀) * Real.log (A_val + B_val) := by
            rw [hl1, hl2]
        _ = Real.log (A_val + B_val) := by ring
    rw [harg, Real.exp_log (add_pos hA_pos hB_pos)]
  rw [hLHS_eq, hopt_θ, hRHS_eq] at hprod_le
  have hsym_x : ∀ x : ℕ, 0 < x →
      profile φ (extendLast x) = profile φ (Function.update a j x) := fun x hx => by
    rw [hupd_eq x]
    exact hsym_prof σ (Function.update a j x) fun k => by
      by_cases hk : k = j
      · subst hk; rw [Function.update_self]; exact hx
      · rw [Function.update_of_ne hk]; exact ha k
  dsimp only [A_val, B_val] at hprod_le
  rw [hsym_x (b + 1) (by omega), hsym_x (b - 1) (by omega), hsym_x b (by omega)] at hprod_le
  exact hprod_le

end GTCP45
namespace GTCP48

open MME GraphTensorCP GTCP4Base

/-! ### 6. Shifted Tripling (`lemma_4_7`, `lemma_4_8`) -/

def triplingExtendLast {n : ℕ} (a_sh : Fin (n - 2) → ℕ) (x : ℕ) (j : Fin (n - 1)) : ℕ :=
  if hj : j.1 < n - 2 then a_sh ⟨j.1, hj⟩ else x

def middlePolyDims {n : ℕ} (_hn3 : 3 ≤ n) (a_sh : Fin (n - 2) → ℕ) (h : ℕ) (d : Fin n) : ℕ :=
  if hd : d.1 < n - 2 then a_sh ⟨d.1, hd⟩
  else if d.1 = n - 2 then h + ∑ j : Fin (n - 2), (a_sh j - 1)
  else h

def middlePolyPred {n : ℕ} (hn3 : 3 ≤ n) (a_sh : Fin (n - 2) → ℕ) {h : ℕ}
    (idx : ∀ d : Fin n, Fin (middlePolyDims hn3 a_sh h d)) : Prop :=
  (idx ⟨n - 2, by omega⟩).1 + (∑ j : Fin (n - 2), (idx ⟨j.1, by omega⟩).1) =
    (∑ j : Fin (n - 2), (a_sh j - 1)) + (idx ⟨n - 1, by omega⟩).1

instance {n : ℕ} (hn3 : 3 ≤ n) (a_sh : Fin (n - 2) → ℕ) {h : ℕ}
    (idx : ∀ d : Fin n, Fin (middlePolyDims hn3 a_sh h d)) :
    Decidable (middlePolyPred hn3 a_sh idx) :=
  Nat.decEq _ _

noncomputable def middlePolyBlockObj (K : Type u) [Field K] {n : ℕ} (hn3 : 3 ≤ n)
    (a_sh : Fin (n - 2) → ℕ) (h : ℕ) : TensorObj K n where
  V d := Fin (middlePolyDims hn3 a_sh h d) → K
  t := ∑ idx : (∀ d : Fin n, Fin (middlePolyDims hn3 a_sh h d)),
    if middlePolyPred hn3 a_sh idx then
      tprod K (fun d => (Pi.single (idx d) (1 : K) : Fin (middlePolyDims hn3 a_sh h d) → K))
    else 0

private lemma middlePolyBlockObj_ne_zero {K : Type u} [Field K] {n : ℕ} (hn3 : 3 ≤ n)
    (a_sh : Fin (n - 2) → ℕ) (ha_sh : ∀ j, 0 < a_sh j) {h : ℕ} (hh : 0 < h) :
    (middlePolyBlockObj K hn3 a_sh h).t ≠ 0 := by
  let S_deg : ℕ := ∑ j : Fin (n - 2), (a_sh j - 1)
  let b : ∀ d : Fin n, Module.Basis (Fin (middlePolyDims hn3 a_sh h d)) K
      ((middlePolyBlockObj K hn3 a_sh h).V d) :=
    fun d => Pi.basisFun K (Fin (middlePolyDims hn3 a_sh h d))
  let B := Basis.piTensorProduct b
  let idx₀ : ∀ d : Fin n, Fin (middlePolyDims hn3 a_sh h d) := fun d =>
    if hd : d.1 < n - 2 then ⟨0, by dsimp [middlePolyDims]; rw [dif_pos hd]; exact ha_sh ⟨d.1, hd⟩⟩
    else if hd2 : d.1 = n - 2 then
      ⟨S_deg, by dsimp [middlePolyDims]; rw [dif_neg hd, if_pos hd2]; dsimp [S_deg]; omega⟩
    else ⟨0, by dsimp [middlePolyDims]; rw [dif_neg hd, if_neg hd2]; exact hh⟩
  have hpred₀ : middlePolyPred hn3 a_sh idx₀ := by
    dsimp only [middlePolyPred]
    have hnot : ¬ (n - 2) < n - 2 := lt_irrefl _
    have hu : (idx₀ ⟨n - 2, by omega⟩).1 = S_deg := by
      dsimp only [idx₀]; rw [dif_neg hnot, dif_pos rfl]
    have hv : (idx₀ ⟨n - 1, by omega⟩).1 = 0 := by
      have h1 : ¬ (n - 1) < n - 2 := by omega
      have h2 : n - 1 ≠ n - 2 := by omega
      dsimp only [idx₀]; rw [dif_neg h1, dif_neg h2]
    have hsh : ∑ j : Fin (n - 2), (idx₀ ⟨j.1, by omega⟩).1 = 0 :=
      Finset.sum_eq_zero fun j _ => by dsimp only [idx₀]; rw [dif_pos j.2]
    rw [hu, hv, hsh, add_zero]
  intro h0
  have hrep : B.repr (middlePolyBlockObj K hn3 a_sh h).t idx₀ = 0 := by
    rw [h0, map_zero, Finsupp.zero_apply]
  have hsum : B.repr (middlePolyBlockObj K hn3 a_sh h).t idx₀ = 1 := by
    change B.repr (∑ idx : (∀ d : Fin n, Fin (middlePolyDims hn3 a_sh h d)),
        if middlePolyPred hn3 a_sh idx then
          tprod K (fun d => (Pi.single (idx d) (1 : K) : Fin (middlePolyDims hn3 a_sh h d) → K))
        else 0) idx₀ = 1
    rw [map_sum, Finsupp.finsetSum_apply]
    have hterm : ∀ idx : (∀ d : Fin n, Fin (middlePolyDims hn3 a_sh h d)),
        B.repr (if middlePolyPred hn3 a_sh idx then
            tprod K (fun d => (Pi.single (idx d) (1 : K) : Fin (middlePolyDims hn3 a_sh h d) → K))
          else 0) idx₀ = if idx = idx₀ then 1 else 0 := fun idx => by
      by_cases hp : middlePolyPred hn3 a_sh idx
      · rw [if_pos hp]
        erw [Basis.piTensorProduct_repr_tprod_apply]
        have hfac : ∀ d : Fin n,
            (b d).repr (Pi.single (idx d) (1 : K) : Fin (middlePolyDims hn3 a_sh h d) → K) (idx₀ d) =
              if idx d = idx₀ d then 1 else 0 := fun d => by
          dsimp [b]
          erw [Pi.basisFun_repr, Pi.single_apply]
          exact if_congr eq_comm rfl rfl
        simp_rw [hfac]
        by_cases h_eq : idx = idx₀
        · subst h_eq; simp
        · rw [if_neg h_eq]
          have hex : ∃ d : Fin n, idx d ≠ idx₀ d := by
            by_contra hall; push Not at hall; exact h_eq (funext hall)
          obtain ⟨d, hd⟩ := hex
          refine Finset.prod_eq_zero (Finset.mem_univ d) ?_
          rw [if_neg hd]
      · rw [if_neg hp, map_zero, Finsupp.zero_apply]
        have hne : idx ≠ idx₀ := fun h_eq => hp (h_eq ▸ hpred₀)
        rw [if_neg hne]
    simp_rw [hterm]
    simp
  rw [hrep] at hsum
  exact zero_ne_one hsum

private lemma tripling_out_dim {n : ℕ} (hn3 : 3 ≤ n) (a_sh : Fin (n - 2) → ℕ)
    {x : ℕ} (hx : 0 < x) :
    1 + ∑ j : Fin (n - 1), (triplingExtendLast a_sh x j - 1) =
      (∑ j : Fin (n - 2), (a_sh j - 1)) + x := by
  dsimp [triplingExtendLast]
  have hn1 : (n - 2) + 1 = n - 1 := by omega
  let e : Fin ((n - 2) + 1) ≃ Fin (n - 1) := finCongr hn1
  rw [← e.sum_comp, Fin.sum_univ_castSucc]
  have h1 : ∑ j : Fin (n - 2),
      ((if hj : (e j.castSucc).1 < n - 2 then a_sh ⟨(e j.castSucc).1, hj⟩ else x) - 1) =
      ∑ j : Fin (n - 2), (a_sh j - 1) :=
    Finset.sum_congr rfl fun j _ => by simp [e, j.2]
  have h2 : (if hj : (e (Fin.last (n - 2))).1 < n - 2 then
      a_sh ⟨(e (Fin.last (n - 2))).1, hj⟩ else x) - 1 = x - 1 := by simp [e]
  rw [h1, h2]; omega

private def middlePolyMapIdxFun {n : ℕ} (hn3 : 3 ≤ n) (a_sh : Fin (n - 2) → ℕ)
    {h : ℕ} (hh : 0 < h) (i : (j : Fin (n - 1)) → Fin (triplingExtendLast a_sh h j))
    (d : Fin n) : Fin (middlePolyDims hn3 a_sh h d) :=
  let v : Fin n := ⟨n - 1, by omega⟩
  let S_deg : ℕ := ∑ j : Fin (n - 2), (a_sh j - 1)
  if hd : d.1 < n - 2 then
    Fin.cast (by dsimp only [middlePolyDims]; rw [dif_pos hd] :
        a_sh ⟨d.1, hd⟩ = middlePolyDims hn3 a_sh h d)
      (Fin.rev (Fin.cast (by dsimp only [triplingExtendLast]; rw [dif_pos hd]) (i ⟨d.1, by omega⟩)))
  else if hd2 : d.1 = n - 2 then
    Fin.cast (by dsimp only [middlePolyDims]; rw [dif_neg hd, if_pos hd2] :
        h + S_deg = middlePolyDims hn3 a_sh h d)
      ⟨∑ j : Fin (n - 1), (i j).1, by
        have hlt := (polyIdx (triplingExtendLast a_sh h) i v).2
        dsimp only [polyIdx] at hlt
        have hv1 : ¬ v.1 < n - 1 := by dsimp only [v]; omega
        rw [dif_neg hv1] at hlt
        have hdv : polyDims (triplingExtendLast a_sh h) v = 1 + ∑ j : Fin (n - 1), (triplingExtendLast a_sh h j - 1) := by
          dsimp only [polyDims]; rw [dif_neg hv1]
        rw [tripling_out_dim hn3 a_sh hh] at hdv
        omega⟩
  else
    Fin.cast (by dsimp only [middlePolyDims]; rw [dif_neg hd, if_neg hd2] :
        h = middlePolyDims hn3 a_sh h d)
      (Fin.cast (by
        have hnot : ¬ (n - 2) < n - 2 := lt_irrefl _
        dsimp only [triplingExtendLast]; rw [dif_neg hnot]) (i ⟨n - 2, by omega⟩))

private def middlePolyMapIdx {n : ℕ} (hn3 : 3 ≤ n) (a_sh : Fin (n - 2) → ℕ)
    {h : ℕ} (hh : 0 < h) :
    ((j : Fin (n - 1)) → Fin (triplingExtendLast a_sh h j)) ↪
      (∀ d : Fin n, Fin (middlePolyDims hn3 a_sh h d)) :=
  ⟨middlePolyMapIdxFun hn3 a_sh hh, fun i₁ i₂ heq => by
    let v : Fin n := ⟨n - 1, by omega⟩
    funext j; ext
    by_cases hj : j.1 < n - 2
    · have hval := congrArg Fin.val (congrFun heq ⟨j.1, by omega⟩)
      dsimp only [middlePolyMapIdxFun] at hval
      simp only [dif_pos hj, Fin.val_cast, Fin.val_rev] at hval
      have hdim_j : triplingExtendLast a_sh h ⟨j.1, by omega⟩ = a_sh ⟨j.1, hj⟩ := by
        dsimp only [triplingExtendLast]; rw [dif_pos hj]
      have hsub : (⟨j.1, by omega⟩ : Fin (n - 1)) = j := Fin.ext rfl
      have hlt1 : (i₁ ⟨j.1, by omega⟩).1 < a_sh ⟨j.1, hj⟩ :=
        Nat.lt_of_lt_of_eq (i₁ ⟨j.1, by omega⟩).2 hdim_j
      have hlt2 : (i₂ ⟨j.1, by omega⟩).1 < a_sh ⟨j.1, hj⟩ :=
        Nat.lt_of_lt_of_eq (i₂ ⟨j.1, by omega⟩).2 hdim_j
      rw [hsub] at hlt1 hlt2 hval
      omega
    · have hjv : j.1 = n - 2 := by have := j.2; omega
      have hj_eq : (⟨n - 2, by omega⟩ : Fin (n - 1)) = j := Fin.ext hjv.symm
      have hval := congrArg Fin.val (congrFun heq v)
      dsimp only [middlePolyMapIdxFun] at hval
      have hv2 : ¬ v.1 < n - 2 := by dsimp only [v]; omega
      have hv3 : v.1 ≠ n - 2 := by dsimp only [v]; omega
      simp only [dif_neg hv2, dif_neg hv3, Fin.val_cast] at hval
      rw [← hj_eq]
      exact hval⟩

private lemma middlePolyBlockObj_t_eq {K : Type u} [Field K] {n : ℕ} (hn3 : 3 ≤ n)
    (a_sh : Fin (n - 2) → ℕ) {h : ℕ} (hh : 0 < h) :
    (middlePolyBlockObj K hn3 a_sh h).t =
      ∑ i : ((j : Fin (n - 1)) → Fin (triplingExtendLast a_sh h j)),
        tprod K (s := (middlePolyBlockObj K hn3 a_sh h).V)
          (fun d => (Pi.single (middlePolyMapIdx hn3 a_sh hh i d) (1 : K) :
            (middlePolyBlockObj K hn3 a_sh h).V d)) := by
  let S_deg : ℕ := ∑ j : Fin (n - 2), (a_sh j - 1)
  let u : Fin n := ⟨n - 2, by omega⟩
  let v : Fin n := ⟨n - 1, by omega⟩
  let B := middlePolyBlockObj K hn3 a_sh h
  let mapIdx := middlePolyMapIdx hn3 a_sh hh
  change (∑ idx : (∀ d : Fin n, Fin (middlePolyDims hn3 a_sh h d)),
      if middlePolyPred hn3 a_sh idx then
        tprod K (s := B.V) (fun d => (Pi.single (idx d) (1 : K) : B.V d))
      else 0) = _
  symm
  rw [← Finset.sum_map Finset.univ mapIdx
    (fun idx => tprod K (s := B.V) (fun d => (Pi.single (idx d) (1 : K) : B.V d)))]
  rw [← Finset.sum_subset (s₁ := Finset.univ.map mapIdx) (Finset.subset_univ _)]
  · refine Finset.sum_congr rfl fun idx hidx => ?_
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hidx
    have hpred : middlePolyPred hn3 a_sh (mapIdx i) := by
      change (middlePolyMapIdxFun hn3 a_sh hh i ⟨n - 2, by omega⟩).1 +
          ∑ j : Fin (n - 2), (middlePolyMapIdxFun hn3 a_sh hh i ⟨j.1, by omega⟩).1 =
        S_deg + (middlePolyMapIdxFun hn3 a_sh hh i ⟨n - 1, by omega⟩).1
      have hmap_u : (middlePolyMapIdxFun hn3 a_sh hh i ⟨n - 2, by omega⟩).1 = ∑ j : Fin (n - 1), (i j).1 := by
        dsimp only [middlePolyMapIdxFun]
        have hnot : ¬ (n - 2) < n - 2 := lt_irrefl _
        rw [dif_neg hnot, dif_pos rfl]; rfl
      have hmap_v : (middlePolyMapIdxFun hn3 a_sh hh i ⟨n - 1, by omega⟩).1 = (i ⟨n - 2, by omega⟩).1 := by
        dsimp only [middlePolyMapIdxFun]
        have hv2 : ¬ (n - 1) < n - 2 := by omega
        have hv3 : n - 1 ≠ n - 2 := by omega
        rw [dif_neg hv2, dif_neg hv3]; rfl
      have hterm : ∀ j : Fin (n - 2),
          (middlePolyMapIdxFun hn3 a_sh hh i ⟨j.1, by omega⟩).1 + (i ⟨j.1, by omega⟩).1 = a_sh j - 1 := fun j => by
        dsimp only [middlePolyMapIdxFun]
        rw [dif_pos j.2]
        simp only [Fin.val_cast, Fin.val_rev]
        have heq_j : (⟨(⟨j.1, by omega⟩ : Fin n).1, j.2⟩ : Fin (n - 2)) = j := Fin.ext rfl
        have hlt : (i ⟨j.1, by omega⟩).1 < a_sh j :=
          Nat.lt_of_lt_of_eq (i ⟨j.1, by omega⟩).2 (by dsimp only [triplingExtendLast]; rw [dif_pos j.2])
        rw [heq_j]
        omega
      have hadd : (∑ j : Fin (n - 2), (middlePolyMapIdxFun hn3 a_sh hh i ⟨j.1, by omega⟩).1) +
          (∑ j : Fin (n - 2), (i ⟨j.1, by omega⟩).1) = S_deg := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => hterm j
      have hsum_sh : ∑ j : Fin (n - 2), (middlePolyMapIdxFun hn3 a_sh hh i ⟨j.1, by omega⟩).1 =
          S_deg - ∑ j : Fin (n - 2), (i ⟨j.1, by omega⟩).1 :=
        Nat.eq_sub_of_add_eq hadd
      have hsum_le : ∑ j : Fin (n - 2), (i ⟨j.1, by omega⟩).1 ≤ S_deg := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hlt : (i ⟨j.1, by omega⟩).1 < a_sh j :=
          Nat.lt_of_lt_of_eq (i ⟨j.1, by omega⟩).2 (by dsimp only [triplingExtendLast]; rw [dif_pos j.2])
        omega
      have hn1 : (n - 2) + 1 = n - 1 := by omega
      let e : Fin ((n - 2) + 1) ≃ Fin (n - 1) := finCongr hn1
      have hsum_i : ∑ j : Fin (n - 1), (i j).1 =
          (i ⟨n - 2, by omega⟩).1 + ∑ j : Fin (n - 2), (i ⟨j.1, by omega⟩).1 := by
        rw [← e.sum_comp, Fin.sum_univ_castSucc, add_comm]
        rfl
      rw [hmap_u, hmap_v, hsum_i, hsum_sh]
      dsimp only [S_deg] at hsum_le ⊢
      omega
    rw [if_pos hpred]
  · intro idx _ hnot
    by_cases hpred : middlePolyPred hn3 a_sh idx
    · exfalso; apply hnot
      let i_pre : (j : Fin (n - 1)) → Fin (triplingExtendLast a_sh h j) := fun j =>
        if hj : j.1 < n - 2 then
          Fin.cast (by simp only [triplingExtendLast, dif_pos hj] :
              triplingExtendLast a_sh h j = a_sh ⟨j.1, hj⟩).symm
            (Fin.rev (Fin.cast (by dsimp only [middlePolyDims]; rw [dif_pos hj]) (idx ⟨j.1, by omega⟩)))
        else
          Fin.cast (by simp only [triplingExtendLast, dif_neg hj] :
              triplingExtendLast a_sh h j = h).symm
            (Fin.cast (by
              have hv2 : ¬ (n - 1) < n - 2 := by omega
              have hv3 : n - 1 ≠ n - 2 := by omega
              dsimp only [middlePolyDims]; rw [dif_neg hv2, if_neg hv3]) (idx ⟨n - 1, by omega⟩))
      refine Finset.mem_map.mpr ⟨i_pre, Finset.mem_univ _, funext fun d => ?_⟩
      ext
      change (middlePolyMapIdxFun hn3 a_sh hh i_pre d).1 = (idx d).1
      dsimp only [middlePolyMapIdxFun]
      by_cases hd2 : d.1 < n - 2
      · rw [dif_pos hd2]
        simp only [Fin.val_cast, Fin.val_rev, i_pre, dif_pos hd2]
        have hsub_d : (⟨d.1, by omega⟩ : Fin n) = d := Fin.ext rfl
        have hlt : (idx d).1 < a_sh ⟨d.1, hd2⟩ :=
          Nat.lt_of_lt_of_eq (idx d).2 (by dsimp only [middlePolyDims]; rw [dif_pos hd2])
        rw [hsub_d]
        omega
      · by_cases hdu : d = u
        · subst hdu
          have hnot' : ¬ u.1 < n - 2 := by dsimp only [u]; omega
          rw [dif_neg hnot', dif_pos rfl]
          simp only [Fin.val_cast]
          have hn1 : (n - 2) + 1 = n - 1 := by omega
          let e : Fin ((n - 2) + 1) ≃ Fin (n - 1) := finCongr hn1
          rw [← e.sum_comp, Fin.sum_univ_castSucc, add_comm]
          have hlast : (i_pre (e (Fin.last (n - 2)))).1 = (idx ⟨n - 1, by omega⟩).1 := by
            dsimp only [i_pre]; rw [dif_neg (by simp only [e, finCongr_apply, Fin.val_cast, Fin.val_last, lt_self_iff_false, not_false_eq_true])]
            simp only [Fin.val_cast]
          have hsh : ∑ j : Fin (n - 2), (i_pre (e j.castSucc)).1 =
              S_deg - ∑ j : Fin (n - 2), (idx ⟨j.1, by omega⟩).1 := by
            have hterm : ∀ j : Fin (n - 2),
                (i_pre (e j.castSucc)).1 + (idx ⟨j.1, by omega⟩).1 = a_sh j - 1 := fun j => by
              dsimp only [i_pre]; rw [dif_pos (by simp only [e, finCongr_apply, Fin.val_cast, Fin.val_castSucc, j.2])]
              simp only [Fin.val_cast, Fin.val_rev]
              have hlt : (idx ⟨j.1, by omega⟩).1 < a_sh j :=
                Nat.lt_of_lt_of_eq (idx ⟨j.1, by omega⟩).2 (by dsimp only [middlePolyDims]; rw [dif_pos j.2])
              have hsub : (⟨(e j.castSucc).1, (by simp only [e, finCongr_apply, Fin.val_cast, Fin.val_castSucc, j.2] : (e j.castSucc).1 < n - 2)⟩ : Fin (n - 2)) = j := by
                ext; simp only [e, finCongr_apply, Fin.val_cast, Fin.val_castSucc]
              rw [hsub]
              have heidx : (⟨(e j.castSucc).1, (by omega : (e j.castSucc).1 < n)⟩ : Fin n) = ⟨j.1, by omega⟩ := by
                ext; simp only [e, finCongr_apply, Fin.val_cast, Fin.val_castSucc]
              rw [heidx]
              omega
            have hadd : (∑ j : Fin (n - 2), (i_pre (e j.castSucc)).1) +
                (∑ j : Fin (n - 2), (idx ⟨j.1, by omega⟩).1) = S_deg := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun j _ => hterm j
            omega
          have hsum_le : ∑ j : Fin (n - 2), (idx ⟨j.1, by omega⟩).1 ≤ S_deg := by
            refine Finset.sum_le_sum fun j _ => ?_
            have hlt : (idx ⟨j.1, by omega⟩).1 < a_sh j :=
              Nat.lt_of_lt_of_eq (idx ⟨j.1, by omega⟩).2 (by dsimp only [middlePolyDims]; rw [dif_pos j.2])
            omega
          rw [hlast, hsh]
          dsimp only [middlePolyPred] at hpred
          dsimp only [u, S_deg] at hpred hsum_le ⊢
          omega
        · have hdv : d = v := Fin.ext (by have := d.2; have h1 : d.1 ≠ n - 2 := fun heq => hdu (Fin.ext heq); dsimp only [v]; omega)
          subst hdv
          have hv2 : ¬ v.1 < n - 2 := by dsimp only [v]; omega
          have hv3 : v.1 ≠ n - 2 := by dsimp only [v]; omega
          rw [dif_neg hv2, dif_neg hv3]
          simp only [Fin.val_cast, i_pre, dif_neg (by omega : ¬ (n - 2) < n - 2), v]
    · rw [if_neg hpred]

private lemma middlePolyBlockObj_isomorphic {K : Type u} [Field K] {n : ℕ} (hn3 : 3 ≤ n)
    (a_sh : Fin (n - 2) → ℕ) {h : ℕ} (hh : 0 < h) :
    let u : Fin n := ⟨n - 2, by omega⟩
    let v : Fin n := ⟨n - 1, by omega⟩
    TensorObj.Isomorphic (middlePolyBlockObj K hn3 a_sh h)
      (TensorObj.permObj (Equiv.swap u v) (polyMulTensor K n (triplingExtendLast a_sh h))) := by
  intro u v
  have huv : u ≠ v := fun heq => by
    have := congrArg Fin.val heq; dsimp [u, v] at this; omega
  let S_deg : ℕ := ∑ j : Fin (n - 2), (a_sh j - 1)
  let B := middlePolyBlockObj K hn3 a_sh h
  let C := polyMulTensor K n (triplingExtendLast a_sh h)
  let P := TensorObj.permObj (Equiv.swap u v) C
  have hdim_eq : ∀ d : Fin n,
      middlePolyDims hn3 a_sh h d = polyDims (triplingExtendLast a_sh h) ((Equiv.swap u v).symm d) :=
    fun d => by
      rw [Equiv.symm_swap]
      by_cases hd : d.1 < n - 2
      · have hdu : d ≠ u := fun heq => by have := congrArg Fin.val heq; dsimp [u] at this; omega
        have hdv : d ≠ v := fun heq => by have := congrArg Fin.val heq; dsimp [v] at this; omega
        rw [Equiv.swap_apply_of_ne_of_ne hdu hdv]
        have hd1 : d.1 < n - 1 := by omega
        dsimp only [middlePolyDims, polyDims, triplingExtendLast]
        rw [dif_pos hd, dif_pos hd1, dif_pos hd]
      · by_cases hdu : d = u
        · subst hdu; rw [Equiv.swap_apply_left]
          have hu2 : ¬ u.1 < n - 2 := by dsimp [u]; omega
          have hv1 : ¬ v.1 < n - 1 := by dsimp [v]; omega
          dsimp only [middlePolyDims, polyDims]
          rw [dif_neg hu2, if_pos (by dsimp [u]), dif_neg hv1, tripling_out_dim hn3 a_sh hh, add_comm]
        · have hdv : d = v := Fin.ext (by have := d.2; have h1 : d.1 ≠ n - 2 := fun heq => hdu (Fin.ext heq); dsimp [v]; omega)
          subst hdv; rw [Equiv.swap_apply_right]
          have hv2 : ¬ v.1 < n - 2 := by dsimp [v]; omega
          have hvu : v.1 ≠ n - 2 := by dsimp [v]; omega
          have hu1 : u.1 < n - 1 := by dsimp [u]; omega
          have hu2 : ¬ u.1 < n - 2 := by dsimp [u]; omega
          dsimp only [middlePolyDims, polyDims, triplingExtendLast]
          rw [dif_neg hv2, if_neg hvu, dif_pos hu1, dif_neg hu2]
  let fwd : ∀ d : Fin n, B.V d →ₗ[K] P.V d := fun d =>
    if hd : d.1 < n - 2 then
      { toFun := fun g x => g (Fin.cast (hdim_eq d).symm (Fin.rev x))
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    else
      { toFun := fun g x => g (Fin.cast (hdim_eq d).symm x)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  let bwd : ∀ d : Fin n, P.V d →ₗ[K] B.V d := fun d =>
    if hd : d.1 < n - 2 then
      { toFun := fun g x => g (Fin.cast (hdim_eq d) (Fin.rev x))
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    else
      { toFun := fun g x => g (Fin.cast (hdim_eq d) x)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  have hcomp_id : ∀ d : Fin n, (bwd d).comp (fwd d) = LinearMap.id := fun d => by
    apply LinearMap.ext; intro g; funext x
    by_cases hd : d.1 < n - 2
    · dsimp only [LinearMap.comp_apply, LinearMap.id_apply, bwd, fwd]
      rw [dif_pos hd, dif_pos hd]
      change g (Fin.cast (hdim_eq d).symm (Fin.rev (Fin.cast (hdim_eq d) (Fin.rev x)))) = g x
      congr 1; ext
      simp only [Fin.val_cast, Fin.val_rev]
      have hx := x.2
      have hdeq : middlePolyDims hn3 a_sh h d = polyDims (triplingExtendLast a_sh h) ((Equiv.swap u v).symm d) :=
        hdim_eq d
      omega
    · dsimp only [LinearMap.comp_apply, LinearMap.id_apply, bwd, fwd]
      rw [dif_neg hd, dif_neg hd]
      change g (Fin.cast (hdim_eq d).symm (Fin.cast (hdim_eq d) x)) = g x
      rw [Fin.cast_cast, Fin.cast_eq_self]
  have hcomp_id' : ∀ d : Fin n, (fwd d).comp (bwd d) = LinearMap.id := fun d => by
    apply LinearMap.ext; intro g; funext x
    by_cases hd : d.1 < n - 2
    · dsimp only [LinearMap.comp_apply, LinearMap.id_apply, fwd, bwd]
      rw [dif_pos hd, dif_pos hd]
      change g (Fin.cast (hdim_eq d) (Fin.rev (Fin.cast (hdim_eq d).symm (Fin.rev x)))) = g x
      congr 1; ext
      simp only [Fin.val_cast, Fin.val_rev]
      have hx := x.2
      have hdeq : middlePolyDims hn3 a_sh h d = polyDims (triplingExtendLast a_sh h) ((Equiv.swap u v).symm d) :=
        hdim_eq d
      omega
    · dsimp only [LinearMap.comp_apply, LinearMap.id_apply, fwd, bwd]
      rw [dif_neg hd, dif_neg hd]
      change g (Fin.cast (hdim_eq d) (Fin.cast (hdim_eq d).symm x)) = g x
      rw [Fin.cast_cast, Fin.cast_eq_self]
  have hfwd_t : PiTensorProduct.map fwd B.t = P.t := by
    let mapIdxFun := middlePolyMapIdxFun hn3 a_sh hh
    let mapIdx := middlePolyMapIdx hn3 a_sh hh
    have hP_eq : P.t = ∑ i : ((j : Fin (n - 1)) → Fin (triplingExtendLast a_sh h j)),
        tprod K (s := P.V) (fun d => (Pi.single (polyIdx (triplingExtendLast a_sh h) i ((Equiv.swap u v).symm d)) (1 : K) : P.V d)) := by
      change PiTensorProduct.reindex K C.V (Equiv.swap u v)
          (∑ i : ((j : Fin (n - 1)) → Fin (triplingExtendLast a_sh h j)),
            tprod K (s := C.V) (fun d => (Pi.single (polyIdx (triplingExtendLast a_sh h) i d) (1 : K) : C.V d))) = _
      rw [le_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      erw [PiTensorProduct.reindex_tprod]
    have hB_eq : B.t = ∑ i : ((j : Fin (n - 1)) → Fin (triplingExtendLast a_sh h j)),
        tprod K (s := B.V) (fun d => (Pi.single (mapIdx i d) (1 : K) : B.V d)) :=
      middlePolyBlockObj_t_eq hn3 a_sh hh
    rw [hB_eq, hP_eq, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    erw [PiTensorProduct.map_tprod]
    congr 1; funext d; funext x
    by_cases hd : d.1 < n - 2
    · have hdu : d ≠ u := fun heq => by have := congrArg Fin.val heq; dsimp [u] at this; omega
      have hdv : d ≠ v := fun heq => by have := congrArg Fin.val heq; dsimp [v] at this; omega
      dsimp only [fwd]
      rw [dif_pos hd]
      change (Pi.single (mapIdx i d) (1 : K) : Fin (middlePolyDims hn3 a_sh h d) → K)
          (Fin.cast (hdim_eq d).symm (Fin.rev x)) =
        (Pi.single (polyIdx (triplingExtendLast a_sh h) i ((Equiv.swap u v).symm d)) (1 : K) :
          Fin (polyDims (triplingExtendLast a_sh h) ((Equiv.swap u v).symm d)) → K) x
      rw [Pi.single_apply, Pi.single_apply]
      have hiff : Fin.cast (hdim_eq d).symm (Fin.rev x) = mapIdx i d ↔
          x = polyIdx (triplingExtendLast a_sh h) i ((Equiv.swap u v).symm d) := by
        have hsw : (Equiv.swap u v).symm d = d := by
          rw [Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne hdu hdv]
        have hpoly : (polyIdx (triplingExtendLast a_sh h) i ((Equiv.swap u v).symm d)).1 =
            (i ⟨d.1, by omega⟩).1 := by
          rw [hsw]; dsimp only [polyIdx]; rw [dif_pos (by omega : d.1 < n - 1)]
        have hmap : (mapIdx i d).1 = a_sh ⟨d.1, hd⟩ - 1 - (i ⟨d.1, by omega⟩).1 := by
          change (mapIdxFun i d).1 = _
          dsimp only [mapIdxFun, middlePolyMapIdxFun]
          rw [dif_pos hd]; simp only [Fin.val_cast, Fin.val_rev]
          have hlt2 : (i ⟨d.1, by omega⟩).1 < a_sh ⟨d.1, hd⟩ :=
            Nat.lt_of_lt_of_eq (i ⟨d.1, by omega⟩).2 (by dsimp only [triplingExtendLast]; rw [dif_pos hd])
          omega
        have hlen : polyDims (triplingExtendLast a_sh h) ((Equiv.swap u v).symm d) = a_sh ⟨d.1, hd⟩ := by
          rw [← hdim_eq d]; dsimp only [middlePolyDims]; rw [dif_pos hd]
        have hlt1 : x.1 < a_sh ⟨d.1, hd⟩ := Nat.lt_of_lt_of_eq x.2 hlen
        have hlt2 : (i ⟨d.1, by omega⟩).1 < a_sh ⟨d.1, hd⟩ :=
          Nat.lt_of_lt_of_eq (i ⟨d.1, by omega⟩).2 (by dsimp only [triplingExtendLast]; rw [dif_pos hd])
        have hrev : (Fin.cast (hdim_eq d).symm (Fin.rev x)).1 = a_sh ⟨d.1, hd⟩ - 1 - x.1 := by
          simp only [Fin.val_cast, Fin.val_rev]
          have hsub_eq : polyDims (triplingExtendLast a_sh h) ((Equiv.swap u v).symm d) - (x.1 + 1) =
              a_sh ⟨d.1, hd⟩ - (x.1 + 1) := congrArg (fun m => m - (x.1 + 1)) hlen
          omega
        constructor <;> intro h_eq <;> ext <;> have hv := congrArg Fin.val h_eq
        · rw [hrev, hmap] at hv; rw [hpoly]; omega
        · rw [hpoly] at hv; rw [hrev, hmap]; omega
      exact if_congr hiff rfl rfl
    · dsimp only [fwd]
      rw [dif_neg hd]
      change (Pi.single (mapIdx i d) (1 : K) : Fin (middlePolyDims hn3 a_sh h d) → K)
          (Fin.cast (hdim_eq d).symm x) =
        (Pi.single (polyIdx (triplingExtendLast a_sh h) i ((Equiv.swap u v).symm d)) (1 : K) :
          Fin (polyDims (triplingExtendLast a_sh h) ((Equiv.swap u v).symm d)) → K) x
      rw [Pi.single_apply, Pi.single_apply]
      have hiff : Fin.cast (hdim_eq d).symm x = mapIdx i d ↔
          x = polyIdx (triplingExtendLast a_sh h) i ((Equiv.swap u v).symm d) := by
        by_cases hdu : d = u
        · subst hdu
          have hsw : (Equiv.swap u v).symm u = v := by rw [Equiv.symm_swap, Equiv.swap_apply_left]
          have hpoly : (polyIdx (triplingExtendLast a_sh h) i ((Equiv.swap u v).symm u)).1 =
              ∑ j : Fin (n - 1), (i j).1 := by
            rw [hsw]; have hv1 : ¬ v.1 < n - 1 := by dsimp [v]; omega
            dsimp only [polyIdx]; rw [dif_neg hv1]
          have hmap : (mapIdx i u).1 = ∑ j : Fin (n - 1), (i j).1 := by
            change (mapIdxFun i u).1 = _
            dsimp only [mapIdxFun, middlePolyMapIdxFun]
            rw [dif_neg hd, dif_pos rfl]; rfl
          constructor <;> intro h_eq <;> ext <;> have hv := congrArg Fin.val h_eq
          · simp only [Fin.val_cast, hmap] at hv; rw [hpoly]; exact hv
          · rw [hpoly] at hv; simp only [Fin.val_cast, hmap]; exact hv
        · have hdv : d = v := Fin.ext (by have := d.2; have h1 : d.1 ≠ n - 2 := fun heq => hdu (Fin.ext heq); dsimp [v]; omega)
          subst hdv
          have hsw : (Equiv.swap u v).symm v = u := by rw [Equiv.symm_swap, Equiv.swap_apply_right]
          have hv3 : v.1 ≠ n - 2 := by dsimp [v]; omega
          have hu1 : u.1 < n - 1 := by dsimp [u]; omega
          have hpoly : (polyIdx (triplingExtendLast a_sh h) i ((Equiv.swap u v).symm v)).1 =
              (i ⟨n - 2, by omega⟩).1 := by
            rw [hsw]; dsimp only [polyIdx]; rw [dif_pos hu1]
          have hmap : (mapIdx i v).1 = (i ⟨n - 2, by omega⟩).1 := by
            change (mapIdxFun i v).1 = _
            dsimp only [mapIdxFun, middlePolyMapIdxFun]
            rw [dif_neg hd, dif_neg hv3]; rfl
          constructor <;> intro h_eq <;> ext <;> have hv := congrArg Fin.val h_eq
          · simp only [Fin.val_cast, hmap] at hv; rw [hpoly]; exact hv
          · rw [hpoly] at hv; simp only [Fin.val_cast, hmap]; exact hv
      exact if_congr hiff rfl rfl
  have hbwd_t : PiTensorProduct.map bwd P.t = B.t := by
    rw [← hfwd_t, ← LinearMap.comp_apply, ← PiTensorProduct.map_comp]
    rw [show (fun d => (bwd d).comp (fwd d)) = (fun _ => LinearMap.id) from funext hcomp_id]
    rw [PiTensorProduct.map_id, LinearMap.id_apply]
  exact ⟨⟨bwd, hbwd_t⟩, ⟨fwd, hfwd_t⟩⟩

private def triplingW {n : ℕ} (hn3 : 3 ≤ n) (a_sh : Fin (n - 2) → ℕ) (h : ℕ) :
    ∀ d : Fin n, Fin (polyDims (triplingExtendLast a_sh (3 * h + ∑ j : Fin (n - 2), (a_sh j - 1))) d) → ℤ :=
  let u : Fin n := ⟨n - 2, by omega⟩
  let v : Fin n := ⟨n - 1, by omega⟩
  let S_deg : ℕ := ∑ j : Fin (n - 2), (a_sh j - 1)
  fun d x =>
    if d = u then (if h ≤ x.1 ∧ x.1 < 2 * h + S_deg then 1 else 0)
    else if d = v then (if h + S_deg ≤ x.1 ∧ x.1 < 2 * h + S_deg then -1 else 0)
    else 0

private lemma triplingW_ne {n : ℕ} (hn3 : 3 ≤ n) (a_sh : Fin (n - 2) → ℕ) (h : ℕ)
    {d : Fin n} (hdu : d ≠ ⟨n - 2, by omega⟩) (hdv : d ≠ ⟨n - 1, by omega⟩)
    (x : Fin (polyDims (triplingExtendLast a_sh (3 * h + ∑ j : Fin (n - 2), (a_sh j - 1))) d)) :
    triplingW hn3 a_sh h d x = 0 := by
  dsimp only [triplingW]; rw [if_neg hdu, if_neg hdv]

private lemma triplingW_u {n : ℕ} (hn3 : 3 ≤ n) (a_sh : Fin (n - 2) → ℕ) (h : ℕ)
    (x : Fin (polyDims (triplingExtendLast a_sh (3 * h + ∑ j : Fin (n - 2), (a_sh j - 1))) ⟨n - 2, by omega⟩)) :
    triplingW hn3 a_sh h ⟨n - 2, by omega⟩ x =
      if h ≤ x.1 ∧ x.1 < 2 * h + ∑ j : Fin (n - 2), (a_sh j - 1) then 1 else 0 := by
  dsimp only [triplingW]; rw [if_pos rfl]

private lemma triplingW_v {n : ℕ} (hn3 : 3 ≤ n) (a_sh : Fin (n - 2) → ℕ) (h : ℕ)
    (x : Fin (polyDims (triplingExtendLast a_sh (3 * h + ∑ j : Fin (n - 2), (a_sh j - 1))) ⟨n - 1, by omega⟩)) :
    triplingW hn3 a_sh h ⟨n - 1, by omega⟩ x =
      if h + ∑ j : Fin (n - 2), (a_sh j - 1) ≤ x.1 ∧ x.1 < 2 * h + ∑ j : Fin (n - 2), (a_sh j - 1) then -1 else 0 := by
  have huv : (⟨n - 2, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := fun heq => by
    simp only [Fin.mk.injEq] at heq; omega
  dsimp only [triplingW]; rw [if_neg huv.symm, if_pos rfl]

private abbrev triplingATgt (K : Type u) [Field K] {n : ℕ} (hn3 : 3 ≤ n)
    (a_sh : Fin (n - 2) → ℕ) (h : ℕ) : TensorObj K n :=
  let a_3h := triplingExtendLast a_sh (3 * h + ∑ j : Fin (n - 2), (a_sh j - 1))
  { V := fun d => Fin (polyDims a_3h d) → K
    t := ∑ idx : (∀ d : Fin n, Fin (polyDims a_3h d)),
      if ∑ d : Fin n, triplingW hn3 a_sh h d (idx d) = 0 then
        (if (idx ⟨n - 1, by omega⟩).1 =
            (idx ⟨n - 2, by omega⟩).1 + ∑ j : Fin (n - 2), (idx ⟨j.1, by omega⟩).1
         then (1 : K) else 0) •
          tprod K (fun d => (Pi.single (idx d) (1 : K) : Fin (polyDims a_3h d) → K))
      else 0 }

private lemma tripling_tgt_degenerates (K : Type u) [Field K] {n : ℕ} (hn3 : 3 ≤ n)
    (a_sh : Fin (n - 2) → ℕ) {h : ℕ} (_hh : 0 < h) :
    let a_3h := triplingExtendLast a_sh (3 * h + ∑ j : Fin (n - 2), (a_sh j - 1))
    Degenerates (triplingATgt K hn3 a_sh h) (polyMulTensor K n a_3h) := by
  intro a_3h
  let u : Fin n := ⟨n - 2, by omega⟩
  let v : Fin n := ⟨n - 1, by omega⟩
  have huv : u ≠ v := fun heq => by simp only [u, v, Fin.mk.injEq] at heq; omega
  set S_deg : ℕ := ∑ j : Fin (n - 2), (a_sh j - 1)
  let coeff : (∀ d : Fin n, Fin (polyDims a_3h d)) → K := fun idx =>
    if (idx v).1 = (idx u).1 + ∑ j : Fin (n - 2), (idx ⟨j.1, by omega⟩).1 then 1 else 0
  have hmin : ∀ idx : (∀ d : Fin n, Fin (polyDims a_3h d)),
      coeff idx ≠ 0 → (0 : ℤ) ≤ ∑ d : Fin n, triplingW hn3 a_sh h d (idx d) := by
    intro idx hnz
    have hsum_w : ∑ d : Fin n, triplingW hn3 a_sh h d (idx d) =
        triplingW hn3 a_sh h u (idx u) + triplingW hn3 a_sh h v (idx v) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u),
        ← Finset.add_sum_erase (Finset.univ.erase u) _
          (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩)]
      have hrest : ∑ d ∈ (Finset.univ.erase u).erase v, triplingW hn3 a_sh h d (idx d) = 0 :=
        Finset.sum_eq_zero fun d hd => by
          have hdv' : d ≠ v := Finset.ne_of_mem_erase hd
          have hdu' : d ≠ u := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hd)
          exact triplingW_ne hn3 a_sh h hdu' hdv' (idx d)
      rw [hrest, add_zero]
    rw [hsum_w, triplingW_u, triplingW_v]
    have hv_eq : (idx v).1 = (idx u).1 + ∑ j : Fin (n - 2), (idx ⟨j.1, by omega⟩).1 := by
      dsimp only [coeff] at hnz
      by_contra hne; rw [if_neg hne] at hnz; exact hnz rfl
    have ht_le : (∑ j : Fin (n - 2), (idx ⟨j.1, by omega⟩).1) ≤ S_deg := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hj1 : j.1 < n - 1 := by omega
      have hdim : polyDims a_3h ⟨j.1, by omega⟩ = a_sh j := by
        dsimp [polyDims, a_3h, triplingExtendLast]; rw [dif_pos hj1, if_pos j.2]
      have hlt : (idx ⟨j.1, by omega⟩).1 < a_sh j := (idx ⟨j.1, by omega⟩).2.trans_eq hdim
      omega
    dsimp [S_deg] at ht_le ⊢
    by_cases hv_mid : h + S_deg ≤ (idx v).1 ∧ (idx v).1 < 2 * h + S_deg
    · have hu_mid : h ≤ (idx u).1 ∧ (idx u).1 < 2 * h + S_deg := ⟨by omega, by omega⟩
      rw [if_pos hu_mid, if_pos hv_mid]; norm_num
    · rw [if_neg hv_mid]; split_ifs <;> norm_num
  have hdeg := degenerates_of_weights coeff (triplingW hn3 a_sh h) hmin
  have hsrc_eq : (polyMulTensor K n a_3h).t = ∑ idx : (∀ d : Fin n, Fin (polyDims a_3h d)),
      coeff idx • tprod K (fun d => (Pi.single (idx d) (1 : K) : Fin (polyDims a_3h d) → K)) := by
    let emb : ((j : Fin (n - 1)) → Fin (a_3h j)) ↪ (∀ d : Fin n, Fin (polyDims a_3h d)) :=
      ⟨polyIdx a_3h, fun i₁ i₂ heq => by
        funext j; ext
        have hval := congrArg Fin.val (congrFun heq ⟨j.1, by omega⟩)
        dsimp only [polyIdx] at hval
        rw [dif_pos j.2, dif_pos j.2] at hval
        exact hval⟩
    change (∑ i : ((j : Fin (n - 1)) → Fin (a_3h j)),
        tprod K (fun d => (Pi.single (emb i d) (1 : K) : Fin (polyDims a_3h d) → K))) = _
    rw [← Finset.sum_map Finset.univ emb
      (fun idx => tprod K (fun d => (Pi.single (idx d) (1 : K) : Fin (polyDims a_3h d) → K)))]
    rw [← Finset.sum_subset (s₁ := Finset.univ.map emb) (Finset.subset_univ _)]
    · refine Finset.sum_congr rfl fun idx hidx => ?_
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hidx
      have hcoeff1 : coeff (emb i) = 1 := by
        change (if (polyIdx a_3h i v).1 = (polyIdx a_3h i u).1 + ∑ j : Fin (n - 2), (polyIdx a_3h i ⟨j.1, by omega⟩).1 then (1 : K) else 0) = 1
        have hv1 : ¬ v.1 < n - 1 := by dsimp [v]; omega
        have hu1 : u.1 < n - 1 := by dsimp [u]; omega
        have hv_val : (polyIdx a_3h i v).1 = ∑ j : Fin (n - 1), (i j).1 := by
          dsimp only [polyIdx]; rw [dif_neg hv1]
        have hu_val : (polyIdx a_3h i u).1 = (i ⟨u.1, hu1⟩).1 := by
          dsimp only [polyIdx]; rw [dif_pos hu1]
        have hj_val : ∀ j : Fin (n - 2), (polyIdx a_3h i ⟨j.1, by omega⟩).1 = (i ⟨j.1, by omega⟩).1 := fun j => by
          dsimp only [polyIdx]; rw [dif_pos (by omega : j.1 < n - 1)]
        rw [if_pos]
        rw [hv_val, hu_val]
        rw [Finset.sum_congr rfl fun j _ => hj_val j]
        have hn1 : (n - 2) + 1 = n - 1 := by omega
        let e : Fin ((n - 2) + 1) ≃ Fin (n - 1) := finCongr hn1
        rw [← e.sum_comp, Fin.sum_univ_castSucc, add_comm]
        rfl
      rw [hcoeff1, one_smul]
    · intro idx _ hnot
      by_cases heq : (idx v).1 = (idx u).1 + ∑ j : Fin (n - 2), (idx ⟨j.1, by omega⟩).1
      · exfalso; apply hnot
        let i_pre : (j : Fin (n - 1)) → Fin (a_3h j) := fun j =>
          Fin.cast (by dsimp only [polyDims]; rw [dif_pos j.2]) (idx ⟨j.1, by omega⟩)
        refine Finset.mem_map.mpr ⟨i_pre, Finset.mem_univ _, funext fun d => ?_⟩
        ext
        change (polyIdx a_3h i_pre d).1 = (idx d).1
        dsimp only [polyIdx]
        by_cases hd1 : d.1 < n - 1
        · rw [dif_pos hd1]; rfl
        · have hdv : d = v := Fin.ext (by have := d.2; dsimp [v]; omega)
          subst hdv; rw [dif_neg hd1, heq]
          have hn1 : (n - 2) + 1 = n - 1 := by omega
          let e : Fin ((n - 2) + 1) ≃ Fin (n - 1) := finCongr hn1
          rw [← e.sum_comp, Fin.sum_univ_castSucc, add_comm]
          congr 1
      · dsimp only [coeff]; rw [if_neg heq, zero_smul]
  change Degenerates { V := fun d => Fin (polyDims a_3h d) → K, t := _ }
      { V := fun d => Fin (polyDims a_3h d) → K, t := ∑ idx, coeff idx • PiTensorProduct.tprod K _ } at hdeg
  rw [← hsrc_eq] at hdeg
  exact hdeg

private lemma tripling_term0 {K : Type u} [Field K] {n : ℕ} (hn3 : 3 ≤ n)
    (a_sh : Fin (n - 2) → ℕ) {h : ℕ} (hh : 0 < h)
    (g0 : ∀ d : Fin n, (polyMulTensor K n (triplingExtendLast a_sh h)).V d →ₗ[K]
      (triplingATgt K hn3 a_sh h).V d)
    (hg0_sh : ∀ (d : Fin n) (hd : d.1 < n - 2) (g : Fin (polyDims (triplingExtendLast a_sh h) d) → K) col,
      g0 d g col = g (Fin.cast (by
        have hd1 : d.1 < n - 1 := by omega
        dsimp [polyDims, triplingExtendLast]; rw [dif_pos hd1, dif_pos hd, dif_pos hd1, dif_pos hd] :
          polyDims (triplingExtendLast a_sh (3 * h + ∑ j : Fin (n - 2), (a_sh j - 1))) d =
          polyDims (triplingExtendLast a_sh h) d) col))
    (hg0_u : ∀ (g : Fin (polyDims (triplingExtendLast a_sh h) ⟨n - 2, by omega⟩) → K)
        (col : Fin (polyDims (triplingExtendLast a_sh (3 * h + ∑ j : Fin (n - 2), (a_sh j - 1))) ⟨n - 2, by omega⟩)),
      g0 ⟨n - 2, by omega⟩ g col =
        if hc : col.1 < h then
          g (Fin.cast (by
            have hu1 : (n - 2 : ℕ) < n - 1 := by omega
            have hu2 : ¬ (n - 2 : ℕ) < n - 2 := lt_irrefl _
            dsimp [polyDims, triplingExtendLast]; rw [dif_pos hu1, dif_neg hu2] :
              h = polyDims (triplingExtendLast a_sh h) ⟨n - 2, _⟩) ⟨col.1, hc⟩)
        else 0)
    (hg0_v : ∀ (g : Fin (polyDims (triplingExtendLast a_sh h) ⟨n - 1, by omega⟩) → K)
        (col : Fin (polyDims (triplingExtendLast a_sh (3 * h + ∑ j : Fin (n - 2), (a_sh j - 1))) ⟨n - 1, by omega⟩)),
      g0 ⟨n - 1, by omega⟩ g col =
        if hc : col.1 < h + ∑ j : Fin (n - 2), (a_sh j - 1) then
          g (Fin.cast (by
            have hv1 : ¬ (n - 1 : ℕ) < n - 1 := by omega
            dsimp [polyDims]; rw [dif_neg hv1, tripling_out_dim hn3 a_sh hh, add_comm] :
              h + ∑ j : Fin (n - 2), (a_sh j - 1) =
                polyDims (triplingExtendLast a_sh h) ⟨n - 1, _⟩) ⟨col.1, hc⟩)
        else 0) :
    let u : Fin n := ⟨n - 2, by omega⟩
    let v : Fin n := ⟨n - 1, by omega⟩
    let S_deg : ℕ := ∑ j : Fin (n - 2), (a_sh j - 1)
    let a_3h := triplingExtendLast a_sh (3 * h + S_deg)
    PiTensorProduct.map g0 (polyMulTensor K n (triplingExtendLast a_sh h)).t =
      ∑ idx : (∀ d : Fin n, Fin (polyDims a_3h d)),
        if (idx u).1 < h ∧ (idx v).1 < h + S_deg then
          (if (idx v).1 = (idx u).1 + ∑ j : Fin (n - 2), (idx ⟨j.1, by omega⟩).1 then (1 : K) else 0) •
            tprod K (fun d => (Pi.single (idx d) (1 : K) : Fin (polyDims a_3h d) → K))
        else 0 := by
  intro u v S_deg a_3h
  have huv : u ≠ v := fun heq => by simp only [u, v, Fin.mk.injEq] at heq; omega
  have hdim_3h_u : polyDims a_3h u = 3 * h + S_deg := by
    have hu1 : u.1 < n - 1 := by dsimp [u]; omega
    have hu2 : ¬ u.1 < n - 2 := by dsimp [u]; omega
    dsimp [polyDims, a_3h, triplingExtendLast]; rw [dif_pos hu1, dif_neg hu2]
  have hdim_3h_v : polyDims a_3h v = 3 * h + 2 * S_deg := by
    have hv1 : ¬ v.1 < n - 1 := by dsimp [v]; omega
    dsimp [polyDims]; rw [dif_neg hv1, tripling_out_dim hn3 a_sh (by omega)]
    dsimp [S_deg]; omega
  have hdim_Ch_u : polyDims (triplingExtendLast a_sh h) u = h := by
    have hu1 : u.1 < n - 1 := by dsimp [u]; omega
    have hu2 : ¬ u.1 < n - 2 := by dsimp [u]; omega
    dsimp [polyDims, triplingExtendLast]; rw [dif_pos hu1, dif_neg hu2]
  have hdim_Ch_v : polyDims (triplingExtendLast a_sh h) v = h + S_deg := by
    have hv1 : ¬ v.1 < n - 1 := by dsimp [v]; omega
    dsimp [polyDims]; rw [dif_neg hv1, tripling_out_dim hn3 a_sh hh, add_comm]
  let emb0_fn : ((j : Fin (n - 1)) → Fin (triplingExtendLast a_sh h j)) →
      (∀ d : Fin n, Fin (polyDims a_3h d)) := fun i d =>
    if hd : d.1 < n - 2 then
      Fin.cast (by
        have hd1 : d.1 < n - 1 := by omega
        dsimp [polyDims, a_3h, triplingExtendLast]; rw [dif_pos hd1, dif_pos hd, dif_pos hd] :
          triplingExtendLast a_sh h ⟨d.1, _⟩ = polyDims a_3h d) (i ⟨d.1, by omega⟩)
    else if hdu : d = u then
      Fin.cast (hdu ▸ hdim_3h_u.symm) ⟨(Fin.cast hdim_Ch_u (polyIdx (triplingExtendLast a_sh h) i u)).1, by
        have := (Fin.cast hdim_Ch_u (polyIdx (triplingExtendLast a_sh h) i u)).2; omega⟩
    else
      Fin.cast (by
        have hdv : d = v := Fin.ext (by have := d.2; have h1 : d.1 ≠ n - 2 := fun h' => hdu (Fin.ext h'); dsimp [v]; omega)
        exact hdv ▸ hdim_3h_v.symm) ⟨(Fin.cast hdim_Ch_v (polyIdx (triplingExtendLast a_sh h) i v)).1, by
        have := (Fin.cast hdim_Ch_v (polyIdx (triplingExtendLast a_sh h) i v)).2; omega⟩
  let emb0 : ((j : Fin (n - 1)) → Fin (triplingExtendLast a_sh h j)) ↪
      (∀ d : Fin n, Fin (polyDims a_3h d)) :=
    ⟨emb0_fn, fun i₁ i₂ heq => by
      funext j; ext
      by_cases hj : j.1 < n - 2
      · have hv := congrArg Fin.val (congrFun heq ⟨j.1, by omega⟩)
        have h1 : (emb0_fn i₁ ⟨j.1, by omega⟩).1 = (i₁ j).1 := by
          dsimp only [emb0_fn]; rw [dif_pos hj]; rfl
        have h2 : (emb0_fn i₂ ⟨j.1, by omega⟩).1 = (i₂ j).1 := by
          dsimp only [emb0_fn]; rw [dif_pos hj]; rfl
        rw [h1, h2] at hv; exact hv
      · have hjv : j.1 = n - 2 := by have := j.2; omega
        have hj_eq : (⟨n - 2, by omega⟩ : Fin (n - 1)) = j := Fin.ext hjv.symm
        have hv := congrArg Fin.val (congrFun heq u)
        have hu2 : ¬ u.1 < n - 2 := by dsimp [u]; omega
        have hu1 : u.1 < n - 1 := by dsimp [u]; omega
        have h1 : (emb0_fn i₁ u).1 = (i₁ ⟨n - 2, by omega⟩).1 := by
          dsimp only [emb0_fn]; rw [dif_neg hu2, dif_pos rfl]
          simp only [Fin.val_cast, polyIdx, dif_pos hu1]; rfl
        have h2 : (emb0_fn i₂ u).1 = (i₂ ⟨n - 2, by omega⟩).1 := by
          dsimp only [emb0_fn]; rw [dif_neg hu2, dif_pos rfl]
          simp only [Fin.val_cast, polyIdx, dif_pos hu1]; rfl
        rw [h1, h2, hj_eq] at hv; exact hv⟩
  refine polyMul_map_embed (triplingExtendLast a_sh h) (polyDims a_3h) g0 emb0 (fun i d => ?_)
    (fun idx => if (idx u).1 < h ∧ (idx v).1 < h + S_deg then
          (if (idx v).1 = (idx u).1 + ∑ j : Fin (n - 2), (idx ⟨j.1, by omega⟩).1 then (1 : K) else 0) •
            tprod K (fun d => (Pi.single (idx d) (1 : K) : Fin (polyDims a_3h d) → K))
        else 0) ?_ ?_
  · by_cases hd2 : d.1 < n - 2
    · have hg_eq : g0 d (Pi.single (polyIdx (triplingExtendLast a_sh h) i d) (1 : K)) =
          fun col => (Pi.single (polyIdx (triplingExtendLast a_sh h) i d) (1 : K) :
            Fin (polyDims (triplingExtendLast a_sh h) d) → K) (Fin.cast _ col) :=
        funext fun col => hg0_sh d hd2 _ col
      rw [hg_eq, piSingle_precomp_cast]
      congr 1; change _ = emb0_fn i d
      dsimp only [emb0_fn]; rw [dif_pos hd2]; ext
      simp only [Fin.val_cast, polyIdx, dif_pos (by omega : d.1 < n - 1)]
    · by_cases hdu : d = u
      · subst hdu
        have hg_eq : g0 u (Pi.single (polyIdx (triplingExtendLast a_sh h) i u) (1 : K)) =
            fun col => if hc : col.1 < h then
              (Pi.single (Fin.cast hdim_Ch_u (polyIdx (triplingExtendLast a_sh h) i u)) (1 : K) :
                Fin h → K) ⟨col.1, hc⟩ else 0 := by
          funext col; rw [hg0_u]
          by_cases hc : col.1 < h
          · rw [dif_pos hc, dif_pos hc, Pi.single_apply, Pi.single_apply]
            refine if_congr ⟨fun e => ?_, fun e => ?_⟩ rfl rfl
            · ext; simpa only [Fin.val_cast] using congrArg Fin.val e
            · ext; simpa only [Fin.val_cast] using congrArg Fin.val e
          · rw [dif_neg hc, dif_neg hc]
        rw [hg_eq, piSingle_slice_lo (by omega : h ≤ polyDims a_3h u)]
        congr 1
        change _ = emb0_fn i u
        dsimp only [emb0_fn]; rw [dif_neg hd2, dif_pos rfl]
        ext; simp only [Fin.val_cast]
      · have hdv : d = v := Fin.ext (by have := d.2; have h1 : d.1 ≠ n - 2 := fun heq => hdu (Fin.ext heq); dsimp [v]; omega)
        subst hdv
        have hg_eq : g0 v (Pi.single (polyIdx (triplingExtendLast a_sh h) i v) (1 : K)) =
            fun col => if hc : col.1 < h + S_deg then
              (Pi.single (Fin.cast hdim_Ch_v (polyIdx (triplingExtendLast a_sh h) i v)) (1 : K) :
                Fin (h + S_deg) → K) ⟨col.1, hc⟩ else 0 := by
          funext col; rw [hg0_v]
          by_cases hc : col.1 < h + S_deg
          · rw [dif_pos hc, dif_pos hc, Pi.single_apply, Pi.single_apply]
            refine if_congr ⟨fun e => ?_, fun e => ?_⟩ rfl rfl
            · ext; simpa only [Fin.val_cast] using congrArg Fin.val e
            · ext; simpa only [Fin.val_cast] using congrArg Fin.val e
          · rw [dif_neg hc, dif_neg hc]
        rw [hg_eq, piSingle_slice_lo (by omega : h + S_deg ≤ polyDims a_3h v)]
        congr 1
        change _ = emb0_fn i v
        dsimp only [emb0_fn]; rw [dif_neg hd2, dif_neg huv.symm]
        ext; simp only [Fin.val_cast]
  · intro i
    have hu_lt : (emb0 i u).1 < h := by
      change (emb0_fn i u).1 < h
      dsimp only [emb0_fn]; rw [dif_neg (by dsimp [u]; omega), dif_pos rfl]
      simp only [Fin.val_cast]; exact (Fin.cast hdim_Ch_u (polyIdx (triplingExtendLast a_sh h) i u)).2
    have hv_lt : (emb0 i v).1 < h + S_deg := by
      change (emb0_fn i v).1 < h + S_deg
      dsimp only [emb0_fn]; rw [dif_neg (by dsimp [v]; omega), dif_neg huv.symm]
      simp only [Fin.val_cast]; exact (Fin.cast hdim_Ch_v (polyIdx (triplingExtendLast a_sh h) i v)).2
    have heq_v : (emb0 i v).1 = (emb0 i u).1 + ∑ j : Fin (n - 2), (emb0 i ⟨j.1, by omega⟩).1 := by
      change (emb0_fn i v).1 = (emb0_fn i u).1 + ∑ j : Fin (n - 2), (emb0_fn i ⟨j.1, by omega⟩).1
      have hemb_sh : ∀ j : Fin (n - 2), (emb0_fn i ⟨j.1, by omega⟩).1 = (i ⟨j.1, by omega⟩).1 := fun j => by
        dsimp only [emb0_fn]; rw [dif_pos j.2]; rfl
      have hemb_u : (emb0_fn i u).1 = (polyIdx (triplingExtendLast a_sh h) i u).1 := by
        dsimp only [emb0_fn]; rw [dif_neg (by dsimp [u]; omega), dif_pos rfl]; rfl
      have hemb_v : (emb0_fn i v).1 = (polyIdx (triplingExtendLast a_sh h) i v).1 := by
        dsimp only [emb0_fn]; rw [dif_neg (by dsimp [v]; omega), dif_neg huv.symm]; rfl
      rw [hemb_u, hemb_v, Finset.sum_congr rfl fun j _ => hemb_sh j]
      have hv_val : (polyIdx (triplingExtendLast a_sh h) i v).1 = ∑ j : Fin (n - 1), (i j).1 := by
        dsimp only [polyIdx]; rw [dif_neg (by dsimp [v]; omega)]
      have hu_val : (polyIdx (triplingExtendLast a_sh h) i u).1 = (i ⟨u.1, by dsimp [u]; omega⟩).1 := by
        dsimp only [polyIdx]; rw [dif_pos (by dsimp [u]; omega)]
      rw [hv_val, hu_val]
      have hn1 : (n - 2) + 1 = n - 1 := by omega
      let e : Fin ((n - 2) + 1) ≃ Fin (n - 1) := finCongr hn1
      rw [← e.sum_comp, Fin.sum_univ_castSucc, add_comm]
      rfl
    rw [if_pos ⟨hu_lt, hv_lt⟩, if_pos heq_v, one_smul]
  · intro idx hnot
    by_cases hcond : (idx u).1 < h ∧ (idx v).1 < h + S_deg
    · by_cases heq : (idx v).1 = (idx u).1 + ∑ j : Fin (n - 2), (idx ⟨j.1, by omega⟩).1
      · exfalso; apply hnot
        let i_pre : (j : Fin (n - 1)) → Fin (triplingExtendLast a_sh h j) := fun j =>
          if hj : j.1 < n - 2 then
            Fin.cast (by
              have hj1 : j.1 < n - 1 := j.2
              dsimp [polyDims, a_3h, triplingExtendLast]; rw [if_pos hj1, dif_pos hj]
              rw [dif_pos hj] :
                polyDims a_3h ⟨j.1, _⟩ = triplingExtendLast a_sh h j) (idx ⟨j.1, by omega⟩)
          else
            Fin.cast (by dsimp [triplingExtendLast]; rw [dif_neg hj] : h = triplingExtendLast a_sh h j)
              ⟨(idx u).1, hcond.1⟩
        refine Finset.mem_map.mpr ⟨i_pre, Finset.mem_univ _, funext fun d => ?_⟩
        ext
        change (emb0_fn i_pre d).1 = (idx d).1
        dsimp only [emb0_fn]
        by_cases hd2 : d.1 < n - 2
        · rw [dif_pos hd2]; simp only [Fin.val_cast, i_pre, dif_pos hd2]
        · rw [dif_neg hd2]
          by_cases hdu : d = u
          · subst hdu; rw [dif_pos rfl]
            simp only [Fin.val_cast]
            dsimp only [polyIdx]; rw [dif_pos (by dsimp [u]; omega)]
            dsimp only [i_pre]; rw [dif_neg (by dsimp [u]; omega)]
            rfl
          · have hdv : d = v := Fin.ext (by have := d.2; have h1 : d.1 ≠ n - 2 := fun h' => hdu (Fin.ext h'); dsimp [v]; omega)
            subst hdv; rw [dif_neg huv.symm]
            simp only [Fin.val_cast]
            dsimp only [polyIdx]; rw [dif_neg (by dsimp [v]; omega), heq]
            have hn1 : (n - 2) + 1 = n - 1 := by omega
            let e : Fin ((n - 2) + 1) ≃ Fin (n - 1) := finCongr hn1
            rw [← e.sum_comp, Fin.sum_univ_castSucc, add_comm]
            have hlast : (i_pre (e (Fin.last (n - 2)))).1 = (idx u).1 := by
              dsimp only [i_pre]; rw [dif_neg (by simp only [e, finCongr_apply, Fin.val_cast, Fin.val_last, lt_self_iff_false, not_false_eq_true])]; rfl
            have hsh : ∀ j : Fin (n - 2), (i_pre (e j.castSucc)).1 = (idx ⟨j.1, by omega⟩).1 := fun j => by
              dsimp only [i_pre]; rw [dif_pos (by simp only [e, finCongr_apply, Fin.val_cast, Fin.val_castSucc, j.2])]; rfl
            rw [hlast]
            congr 1
            exact Finset.sum_congr rfl fun j _ => hsh j
      · rw [if_neg heq, zero_smul, ite_self]
    · rw [if_neg hcond]

private lemma tripling_term1 {K : Type u} [Field K] {n : ℕ} (hn3 : 3 ≤ n)
    (a_sh : Fin (n - 2) → ℕ) {h : ℕ} (hh : 0 < h)
    (g1 : ∀ d : Fin n, (middlePolyBlockObj K hn3 a_sh h).V d →ₗ[K] (triplingATgt K hn3 a_sh h).V d)
    (hg1_sh : ∀ (d : Fin n) (hd : d.1 < n - 2) (g : Fin (middlePolyDims hn3 a_sh h d) → K) col,
      g1 d g col = g (Fin.cast (by
        have hd1 : d.1 < n - 1 := by omega
        dsimp [polyDims, triplingExtendLast, middlePolyDims]; rw [dif_pos hd1, dif_pos hd, dif_pos hd] :
          polyDims (triplingExtendLast a_sh (3 * h + ∑ j : Fin (n - 2), (a_sh j - 1))) d =
          middlePolyDims hn3 a_sh h d) col))
    (hg1_u : ∀ (g : Fin (middlePolyDims hn3 a_sh h ⟨n - 2, by omega⟩) → K)
        (col : Fin (polyDims (triplingExtendLast a_sh (3 * h + ∑ j : Fin (n - 2), (a_sh j - 1))) ⟨n - 2, by omega⟩)),
      g1 ⟨n - 2, by omega⟩ g col =
        if hc : h ≤ col.1 ∧ col.1 < 2 * h + ∑ j : Fin (n - 2), (a_sh j - 1) then
          g (Fin.cast (by
            have hu2 : ¬ (n - 2 : ℕ) < n - 2 := lt_irrefl _
            dsimp [middlePolyDims]; rw [dif_neg hu2, if_pos rfl] :
              h + ∑ j : Fin (n - 2), (a_sh j - 1) =
                middlePolyDims hn3 a_sh h ⟨n - 2, _⟩) ⟨col.1 - h, by omega⟩)
        else 0)
    (hg1_v : ∀ (g : Fin (middlePolyDims hn3 a_sh h ⟨n - 1, by omega⟩) → K)
        (col : Fin (polyDims (triplingExtendLast a_sh (3 * h + ∑ j : Fin (n - 2), (a_sh j - 1))) ⟨n - 1, by omega⟩)),
      g1 ⟨n - 1, by omega⟩ g col =
        if hc : h + ∑ j : Fin (n - 2), (a_sh j - 1) ≤ col.1 ∧ col.1 < 2 * h + ∑ j : Fin (n - 2), (a_sh j - 1) then
          g (Fin.cast (by
            have hv2 : ¬ (n - 1 : ℕ) < n - 2 := by omega
            have hv3 : (n - 1 : ℕ) ≠ n - 2 := by omega
            dsimp [middlePolyDims]; rw [dif_neg hv2, if_neg hv3] :
              h = middlePolyDims hn3 a_sh h ⟨n - 1, _⟩)
            ⟨col.1 - (h + ∑ j : Fin (n - 2), (a_sh j - 1)), by omega⟩)
        else 0) :
    let u : Fin n := ⟨n - 2, by omega⟩
    let v : Fin n := ⟨n - 1, by omega⟩
    let S_deg : ℕ := ∑ j : Fin (n - 2), (a_sh j - 1)
    let a_3h := triplingExtendLast a_sh (3 * h + S_deg)
    PiTensorProduct.map g1 (middlePolyBlockObj K hn3 a_sh h).t =
      ∑ idx : (∀ d : Fin n, Fin (polyDims a_3h d)),
        if (h ≤ (idx u).1 ∧ (idx u).1 < 2 * h + S_deg) ∧
           (h + S_deg ≤ (idx v).1 ∧ (idx v).1 < 2 * h + S_deg) then
          (if (idx v).1 = (idx u).1 + ∑ j : Fin (n - 2), (idx ⟨j.1, by omega⟩).1 then (1 : K) else 0) •
            tprod K (fun d => (Pi.single (idx d) (1 : K) : Fin (polyDims a_3h d) → K))
        else 0 := by
  intro u v S_deg a_3h
  have huv : u ≠ v := fun heq => by simp only [u, v, Fin.mk.injEq] at heq; omega
  have hdim_3h_u : polyDims a_3h u = 3 * h + S_deg := by
    have hu1 : u.1 < n - 1 := by dsimp [u]; omega
    have hu2 : ¬ u.1 < n - 2 := by dsimp [u]; omega
    dsimp [polyDims, a_3h, triplingExtendLast]; rw [dif_pos hu1, dif_neg hu2]
  have hdim_3h_v : polyDims a_3h v = 3 * h + 2 * S_deg := by
    have hv1 : ¬ v.1 < n - 1 := by dsimp [v]; omega
    dsimp [polyDims]; rw [dif_neg hv1, tripling_out_dim hn3 a_sh (by omega)]
    dsimp [S_deg]; omega
  have hdim_Bh_u : middlePolyDims hn3 a_sh h u = h + S_deg := by
    have hu2 : ¬ u.1 < n - 2 := by dsimp [u]; omega
    dsimp [middlePolyDims]; rw [dif_neg hu2, if_pos (by dsimp [u])]
  have hdim_Bh_v : middlePolyDims hn3 a_sh h v = h := by
    have hv2 : ¬ v.1 < n - 2 := by dsimp [v]; omega
    have hv3 : v.1 ≠ n - 2 := by dsimp [v]; omega
    dsimp [middlePolyDims]; rw [dif_neg hv2, if_neg hv3]
  change PiTensorProduct.map g1 (∑ idx₁ : (∀ d : Fin n, Fin (middlePolyDims hn3 a_sh h d)),
      if middlePolyPred hn3 a_sh idx₁ then
        tprod K (fun d => (Pi.single (idx₁ d) (1 : K) : (middlePolyBlockObj K hn3 a_sh h).V d))
      else 0) = _
  rw [lm_sum]
  let emb1_fn : (∀ d : Fin n, Fin (middlePolyDims hn3 a_sh h d)) →
      (∀ d : Fin n, Fin (polyDims a_3h d)) := fun idx₁ d =>
    if hd : d.1 < n - 2 then
      Fin.cast (by
        have hd1 : d.1 < n - 1 := by omega
        dsimp [polyDims, a_3h, triplingExtendLast, middlePolyDims]; rw [dif_pos hd, dif_pos hd1, dif_pos hd] :
          middlePolyDims hn3 a_sh h d = polyDims a_3h d) (idx₁ d)
    else if hdu : d = u then
      Fin.cast (hdu ▸ hdim_3h_u.symm) ⟨h + (Fin.cast hdim_Bh_u (idx₁ u)).1, by
        have := (Fin.cast hdim_Bh_u (idx₁ u)).2; omega⟩
    else
      Fin.cast (by
        have hdv : d = v := Fin.ext (by have := d.2; have h1 : d.1 ≠ n - 2 := fun h' => hdu (Fin.ext h'); dsimp [v]; omega)
        exact hdv ▸ hdim_3h_v.symm) ⟨(h + S_deg) + (Fin.cast hdim_Bh_v (idx₁ v)).1, by
        have := (Fin.cast hdim_Bh_v (idx₁ v)).2; omega⟩
  let emb1 : (∀ d : Fin n, Fin (middlePolyDims hn3 a_sh h d)) ↪
      (∀ d : Fin n, Fin (polyDims a_3h d)) :=
    ⟨emb1_fn, fun i₁ i₂ heq => by
      funext d; ext
      have hv := congrArg Fin.val (congrFun heq d)
      by_cases hd : d.1 < n - 2
      · have h1 : (emb1_fn i₁ d).1 = (i₁ d).1 := by dsimp only [emb1_fn]; rw [dif_pos hd]; rfl
        have h2 : (emb1_fn i₂ d).1 = (i₂ d).1 := by dsimp only [emb1_fn]; rw [dif_pos hd]; rfl
        rw [h1, h2] at hv; exact hv
      · by_cases hdu : d = u
        · subst hdu
          have h1 : (emb1_fn i₁ u).1 = h + (i₁ u).1 := by
            dsimp only [emb1_fn]; rw [dif_neg hd, dif_pos rfl]; rfl
          have h2 : (emb1_fn i₂ u).1 = h + (i₂ u).1 := by
            dsimp only [emb1_fn]; rw [dif_neg hd, dif_pos rfl]; rfl
          rw [h1, h2] at hv; omega
        · have hdv : d = v := Fin.ext (by have := d.2; have h1 : d.1 ≠ n - 2 := fun h' => hdu (Fin.ext h'); dsimp [v]; omega)
          subst hdv
          have h1 : (emb1_fn i₁ v).1 = (h + S_deg) + (i₁ v).1 := by
            dsimp only [emb1_fn]; rw [dif_neg hd, dif_neg huv.symm]; rfl
          have h2 : (emb1_fn i₂ v).1 = (h + S_deg) + (i₂ v).1 := by
            dsimp only [emb1_fn]; rw [dif_neg hd, dif_neg huv.symm]; rfl
          rw [h1, h2] at hv; omega⟩
  have hterm1_each : ∀ idx₁,
      PiTensorProduct.map g1
        (if middlePolyPred hn3 a_sh idx₁ then
          tprod K (fun d => (Pi.single (idx₁ d) (1 : K) : (middlePolyBlockObj K hn3 a_sh h).V d))
        else 0) =
      if middlePolyPred hn3 a_sh idx₁ then
        tprod K (fun d => (Pi.single (emb1 idx₁ d) (1 : K) : Fin (polyDims a_3h d) → K))
      else 0 := fun idx₁ => by
    by_cases hp : middlePolyPred hn3 a_sh idx₁
    · rw [if_pos hp, if_pos hp]
      erw [PiTensorProduct.map_tprod]
      congr 1; funext d
      by_cases hd2 : d.1 < n - 2
      · have hg_eq : g1 d (Pi.single (idx₁ d) (1 : K)) =
            fun col => (Pi.single (idx₁ d) (1 : K) : Fin (middlePolyDims hn3 a_sh h d) → K) (Fin.cast _ col) :=
          funext fun col => hg1_sh d hd2 _ col
        rw [hg_eq, piSingle_precomp_cast]
        congr 1; change _ = emb1_fn idx₁ d
        dsimp only [emb1_fn]; simp only [dif_pos hd2, Fin.val_cast]
      · by_cases hdu : d = u
        · subst hdu
          have hg_eq : g1 u (Pi.single (idx₁ u) (1 : K)) =
              fun col => if hc : h ≤ col.1 ∧ col.1 < h + (h + S_deg) then
                (Pi.single (Fin.cast hdim_Bh_u (idx₁ u)) (1 : K) : Fin (h + S_deg) → K)
                  ⟨col.1 - h, by omega⟩ else 0 := by
            funext col; rw [hg1_u]
            by_cases hc : h ≤ col.1 ∧ col.1 < 2 * h + S_deg
            · rw [dif_pos hc, dif_pos (by omega : h ≤ col.1 ∧ col.1 < h + (h + S_deg)),
                Pi.single_apply, Pi.single_apply]
              refine if_congr ⟨fun e => ?_, fun e => ?_⟩ rfl rfl
              · ext; simpa only [Fin.val_cast] using congrArg Fin.val e
              · ext; simpa only [Fin.val_cast] using congrArg Fin.val e
            · rw [dif_neg hc, dif_neg (by omega : ¬ (h ≤ col.1 ∧ col.1 < h + (h + S_deg)))]
          rw [hg_eq, piSingle_slice_shift (by omega : h + (h + S_deg) ≤ polyDims a_3h u)]
          congr 1; change _ = emb1_fn idx₁ u
          dsimp only [emb1_fn]; rw [dif_neg hd2, dif_pos rfl]; ext; simp only [Fin.val_cast]
        · have hdv : d = v := Fin.ext (by have := d.2; have h1 : d.1 ≠ n - 2 := fun h' => hdu (Fin.ext h'); dsimp [v]; omega)
          subst hdv
          have hg_eq : g1 v (Pi.single (idx₁ v) (1 : K)) =
              fun col => if hc : (h + S_deg) ≤ col.1 ∧ col.1 < (h + S_deg) + h then
                (Pi.single (Fin.cast hdim_Bh_v (idx₁ v)) (1 : K) : Fin h → K)
                  ⟨col.1 - (h + S_deg), by omega⟩ else 0 := by
            funext col; rw [hg1_v]
            by_cases hc : h + S_deg ≤ col.1 ∧ col.1 < 2 * h + S_deg
            · rw [dif_pos hc, dif_pos (by omega : (h + S_deg) ≤ col.1 ∧ col.1 < (h + S_deg) + h),
                Pi.single_apply, Pi.single_apply]
              refine if_congr ⟨fun e => ?_, fun e => ?_⟩ rfl rfl
              · ext; simpa only [Fin.val_cast] using congrArg Fin.val e
              · ext; simpa only [Fin.val_cast] using congrArg Fin.val e
            · rw [dif_neg hc, dif_neg (by omega : ¬ ((h + S_deg) ≤ col.1 ∧ col.1 < (h + S_deg) + h))]
          rw [hg_eq, piSingle_slice_shift (by omega : (h + S_deg) + h ≤ polyDims a_3h v)]
          congr 1; change _ = emb1_fn idx₁ v
          dsimp only [emb1_fn]; rw [dif_neg hd2, dif_neg huv.symm]; ext; simp only [Fin.val_cast]
    · rw [if_neg hp, if_neg hp, map_zero]
  rw [Finset.sum_congr rfl fun i _ => hterm1_each i]
  symm
  rw [← Finset.sum_subset (s₁ := Finset.univ.map emb1) (Finset.subset_univ _)]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun idx₁ _ => ?_
    have hu_rng : h ≤ (emb1 idx₁ u).1 ∧ (emb1 idx₁ u).1 < 2 * h + S_deg := by
      change h ≤ (emb1_fn idx₁ u).1 ∧ (emb1_fn idx₁ u).1 < 2 * h + S_deg
      dsimp only [emb1_fn]; rw [dif_neg (by dsimp [u]; omega), dif_pos rfl]
      simp only [Fin.val_cast]; have := (Fin.cast hdim_Bh_u (idx₁ u)).2; omega
    have hv_rng : h + S_deg ≤ (emb1 idx₁ v).1 ∧ (emb1 idx₁ v).1 < 2 * h + S_deg := by
      change h + S_deg ≤ (emb1_fn idx₁ v).1 ∧ (emb1_fn idx₁ v).1 < 2 * h + S_deg
      dsimp only [emb1_fn]; rw [dif_neg (by dsimp [v]; omega), dif_neg huv.symm]
      simp only [Fin.val_cast]; have := (Fin.cast hdim_Bh_v (idx₁ v)).2; omega
    have hpred_iff : middlePolyPred hn3 a_sh idx₁ ↔
        (emb1 idx₁ v).1 = (emb1 idx₁ u).1 + ∑ j : Fin (n - 2), (emb1 idx₁ ⟨j.1, by omega⟩).1 := by
      change (idx₁ u).1 + ∑ j : Fin (n - 2), (idx₁ ⟨j.1, by omega⟩).1 = S_deg + (idx₁ v).1 ↔
        (emb1_fn idx₁ v).1 = (emb1_fn idx₁ u).1 + ∑ j : Fin (n - 2), (emb1_fn idx₁ ⟨j.1, by omega⟩).1
      have hemb_u : (emb1_fn idx₁ u).1 = h + (idx₁ u).1 := by
        dsimp only [emb1_fn]; rw [dif_neg (by dsimp [u]; omega), dif_pos rfl]; rfl
      have hemb_v : (emb1_fn idx₁ v).1 = (h + S_deg) + (idx₁ v).1 := by
        dsimp only [emb1_fn]; rw [dif_neg (by dsimp [v]; omega), dif_neg huv.symm]; rfl
      have hemb_sh : ∀ j : Fin (n - 2), (emb1_fn idx₁ ⟨j.1, by omega⟩).1 = (idx₁ ⟨j.1, by omega⟩).1 := fun j => by
        dsimp only [emb1_fn]; rw [dif_pos j.2]; rfl
      rw [hemb_u, hemb_v, Finset.sum_congr rfl fun j _ => hemb_sh j]
      omega
    rw [if_pos ⟨hu_rng, hv_rng⟩]
    by_cases hp : middlePolyPred hn3 a_sh idx₁
    · rw [if_pos hp, if_pos (hpred_iff.mp hp), one_smul]
    · rw [if_neg hp, if_neg (mt hpred_iff.mpr hp), zero_smul]
  · intro idx _ hnot
    by_cases hcond : (h ≤ (idx u).1 ∧ (idx u).1 < 2 * h + S_deg) ∧
        (h + S_deg ≤ (idx v).1 ∧ (idx v).1 < 2 * h + S_deg)
    · exfalso; apply hnot
      let idx₁_pre : ∀ d : Fin n, Fin (middlePolyDims hn3 a_sh h d) := fun d =>
        if hd : d.1 < n - 2 then
          Fin.cast (by
            have hd1 : d.1 < n - 1 := by omega
            dsimp [polyDims, a_3h, triplingExtendLast, middlePolyDims]; rw [dif_pos hd1, dif_pos hd, dif_pos hd] :
              polyDims a_3h d = middlePolyDims hn3 a_sh h d) (idx d)
        else if hdu : d = u then
          Fin.cast (hdu ▸ hdim_Bh_u.symm) ⟨(idx u).1 - h, by omega⟩
        else
          Fin.cast (by
            have hdv : d = v := Fin.ext (by have := d.2; have h1 : d.1 ≠ n - 2 := fun h' => hdu (Fin.ext h'); dsimp [v]; omega)
            exact hdv ▸ hdim_Bh_v.symm) ⟨(idx v).1 - (h + S_deg), by omega⟩
      refine Finset.mem_map.mpr ⟨idx₁_pre, Finset.mem_univ _, funext fun d => ?_⟩
      ext
      change (emb1_fn idx₁_pre d).1 = (idx d).1
      by_cases hd2 : d.1 < n - 2
      · dsimp only [emb1_fn]; rw [dif_pos hd2]; simp only [Fin.val_cast, idx₁_pre, dif_pos hd2]
      · by_cases hdu : d = u
        · subst hdu
          have hu_pre : (idx₁_pre u).1 = (idx u).1 - h := by
            dsimp only [idx₁_pre]; rw [dif_neg hd2, dif_pos rfl]; rfl
          have h1 : (emb1_fn idx₁_pre u).1 = h + (idx₁_pre u).1 := by
            dsimp only [emb1_fn]; rw [dif_neg hd2, dif_pos rfl]; rfl
          rw [h1, hu_pre]; omega
        · have hdv : d = v := Fin.ext (by have := d.2; have h1 : d.1 ≠ n - 2 := fun h' => hdu (Fin.ext h'); dsimp [v]; omega)
          subst hdv
          have hv_pre : (idx₁_pre v).1 = (idx v).1 - (h + S_deg) := by
            dsimp only [idx₁_pre]; rw [dif_neg hd2, dif_neg huv.symm]; rfl
          have h1 : (emb1_fn idx₁_pre v).1 = (h + S_deg) + (idx₁_pre v).1 := by
            dsimp only [emb1_fn]; rw [dif_neg hd2, dif_neg huv.symm]; rfl
          rw [h1, hv_pre]; omega
    · rw [if_neg hcond]

private lemma tripling_term2 {K : Type u} [Field K] {n : ℕ} (hn3 : 3 ≤ n)
    (a_sh : Fin (n - 2) → ℕ) {h : ℕ} (hh : 0 < h)
    (g2 : ∀ d : Fin n, (polyMulTensor K n (triplingExtendLast a_sh h)).V d →ₗ[K]
      (triplingATgt K hn3 a_sh h).V d)
    (hg2_sh : ∀ (d : Fin n) (hd : d.1 < n - 2) (g : Fin (polyDims (triplingExtendLast a_sh h) d) → K) col,
      g2 d g col = g (Fin.cast (by
        have hd1 : d.1 < n - 1 := by omega
        dsimp [polyDims, triplingExtendLast]; rw [dif_pos hd1, dif_pos hd, dif_pos hd1, dif_pos hd] :
          polyDims (triplingExtendLast a_sh (3 * h + ∑ j : Fin (n - 2), (a_sh j - 1))) d =
          polyDims (triplingExtendLast a_sh h) d) col))
    (hg2_u : ∀ (g : Fin (polyDims (triplingExtendLast a_sh h) ⟨n - 2, by omega⟩) → K)
        (col : Fin (polyDims (triplingExtendLast a_sh (3 * h + ∑ j : Fin (n - 2), (a_sh j - 1))) ⟨n - 2, by omega⟩)),
      g2 ⟨n - 2, by omega⟩ g col =
        if hc : 2 * h + ∑ j : Fin (n - 2), (a_sh j - 1) ≤ col.1 then
          g (Fin.cast (by
            have hu1 : (n - 2 : ℕ) < n - 1 := by omega
            have hu2 : ¬ (n - 2 : ℕ) < n - 2 := lt_irrefl _
            dsimp [polyDims, triplingExtendLast]; rw [dif_pos hu1, dif_neg hu2] :
              h = polyDims (triplingExtendLast a_sh h) ⟨n - 2, _⟩)
            ⟨col.1 - (2 * h + ∑ j : Fin (n - 2), (a_sh j - 1)), by
              have hu1 : (n - 2 : ℕ) < n - 1 := by omega
              have hu2 : ¬ (n - 2 : ℕ) < n - 2 := lt_irrefl _
              have hlt := Nat.lt_of_lt_of_eq col.2 (by
                dsimp [polyDims, triplingExtendLast]; rw [dif_pos hu1, dif_neg hu2] :
                  polyDims (triplingExtendLast a_sh (3 * h + ∑ j : Fin (n - 2), (a_sh j - 1))) ⟨n - 2, _⟩ =
                  3 * h + ∑ j : Fin (n - 2), (a_sh j - 1))
              omega⟩)
        else 0)
    (hg2_v : ∀ (g : Fin (polyDims (triplingExtendLast a_sh h) ⟨n - 1, by omega⟩) → K)
        (col : Fin (polyDims (triplingExtendLast a_sh (3 * h + ∑ j : Fin (n - 2), (a_sh j - 1))) ⟨n - 1, by omega⟩)),
      g2 ⟨n - 1, by omega⟩ g col =
        if hc : 2 * h + ∑ j : Fin (n - 2), (a_sh j - 1) ≤ col.1 then
          g (Fin.cast (by
            have hv1 : ¬ (n - 1 : ℕ) < n - 1 := by omega
            dsimp [polyDims]; rw [dif_neg hv1, tripling_out_dim hn3 a_sh hh, add_comm] :
              h + ∑ j : Fin (n - 2), (a_sh j - 1) =
                polyDims (triplingExtendLast a_sh h) ⟨n - 1, _⟩)
            ⟨col.1 - (2 * h + ∑ j : Fin (n - 2), (a_sh j - 1)), by
              have hv1 : ¬ (n - 1 : ℕ) < n - 1 := by omega
              have hlt := Nat.lt_of_lt_of_eq col.2 (by
                dsimp [polyDims]; rw [dif_neg hv1, tripling_out_dim hn3 a_sh (by omega)] :
                  polyDims (triplingExtendLast a_sh (3 * h + ∑ j : Fin (n - 2), (a_sh j - 1))) ⟨n - 1, _⟩ =
                  ∑ j : Fin (n - 2), (a_sh j - 1) + (3 * h + ∑ j : Fin (n - 2), (a_sh j - 1)))
              omega⟩)
        else 0) :
    let u : Fin n := ⟨n - 2, by omega⟩
    let v : Fin n := ⟨n - 1, by omega⟩
    let S_deg : ℕ := ∑ j : Fin (n - 2), (a_sh j - 1)
    let a_3h := triplingExtendLast a_sh (3 * h + S_deg)
    PiTensorProduct.map g2 (polyMulTensor K n (triplingExtendLast a_sh h)).t =
      ∑ idx : (∀ d : Fin n, Fin (polyDims a_3h d)),
        if 2 * h + S_deg ≤ (idx u).1 ∧ 2 * h + S_deg ≤ (idx v).1 then
          (if (idx v).1 = (idx u).1 + ∑ j : Fin (n - 2), (idx ⟨j.1, by omega⟩).1 then (1 : K) else 0) •
            tprod K (fun d => (Pi.single (idx d) (1 : K) : Fin (polyDims a_3h d) → K))
        else 0 := by
  intro u v S_deg a_3h
  have huv : u ≠ v := fun heq => by simp only [u, v, Fin.mk.injEq] at heq; omega
  have hdim_3h_u : polyDims a_3h u = 3 * h + S_deg := by
    have hu1 : u.1 < n - 1 := by dsimp [u]; omega
    have hu2 : ¬ u.1 < n - 2 := by dsimp [u]; omega
    dsimp [polyDims, a_3h, triplingExtendLast]; rw [dif_pos hu1, dif_neg hu2]
  have hdim_3h_v : polyDims a_3h v = 3 * h + 2 * S_deg := by
    have hv1 : ¬ v.1 < n - 1 := by dsimp [v]; omega
    dsimp [polyDims]; rw [dif_neg hv1, tripling_out_dim hn3 a_sh (by omega)]
    dsimp [S_deg]; omega
  have hdim_Ch_u : polyDims (triplingExtendLast a_sh h) u = h := by
    have hu1 : u.1 < n - 1 := by dsimp [u]; omega
    have hu2 : ¬ u.1 < n - 2 := by dsimp [u]; omega
    dsimp [polyDims, triplingExtendLast]; rw [dif_pos hu1, dif_neg hu2]
  have hdim_Ch_v : polyDims (triplingExtendLast a_sh h) v = h + S_deg := by
    have hv1 : ¬ v.1 < n - 1 := by dsimp [v]; omega
    dsimp [polyDims]; rw [dif_neg hv1, tripling_out_dim hn3 a_sh hh, add_comm]
  let emb2_fn : ((j : Fin (n - 1)) → Fin (triplingExtendLast a_sh h j)) →
      (∀ d : Fin n, Fin (polyDims a_3h d)) := fun i d =>
    if hd : d.1 < n - 2 then
      Fin.cast (by
        have hd1 : d.1 < n - 1 := by omega
        dsimp [polyDims, a_3h, triplingExtendLast]; rw [dif_pos hd1, dif_pos hd, dif_pos hd] :
          triplingExtendLast a_sh h ⟨d.1, _⟩ = polyDims a_3h d) (i ⟨d.1, by omega⟩)
    else if hdu : d = u then
      Fin.cast (hdu ▸ hdim_3h_u.symm) ⟨(2 * h + S_deg) + (Fin.cast hdim_Ch_u (polyIdx (triplingExtendLast a_sh h) i u)).1, by
        have := (Fin.cast hdim_Ch_u (polyIdx (triplingExtendLast a_sh h) i u)).2; omega⟩
    else
      Fin.cast (by
        have hdv : d = v := Fin.ext (by have := d.2; have h1 : d.1 ≠ n - 2 := fun h' => hdu (Fin.ext h'); dsimp [v]; omega)
        exact hdv ▸ hdim_3h_v.symm) ⟨(2 * h + S_deg) + (Fin.cast hdim_Ch_v (polyIdx (triplingExtendLast a_sh h) i v)).1, by
        have := (Fin.cast hdim_Ch_v (polyIdx (triplingExtendLast a_sh h) i v)).2; omega⟩
  let emb2 : ((j : Fin (n - 1)) → Fin (triplingExtendLast a_sh h j)) ↪
      (∀ d : Fin n, Fin (polyDims a_3h d)) :=
    ⟨emb2_fn, fun i₁ i₂ heq => by
      funext j; ext
      by_cases hj : j.1 < n - 2
      · have hv := congrArg Fin.val (congrFun heq ⟨j.1, by omega⟩)
        have h1 : (emb2_fn i₁ ⟨j.1, by omega⟩).1 = (i₁ j).1 := by
          dsimp only [emb2_fn]; rw [dif_pos hj]; rfl
        have h2 : (emb2_fn i₂ ⟨j.1, by omega⟩).1 = (i₂ j).1 := by
          dsimp only [emb2_fn]; rw [dif_pos hj]; rfl
        rw [h1, h2] at hv; exact hv
      · have hjv : j.1 = n - 2 := by have := j.2; omega
        have hj_eq : (⟨n - 2, by omega⟩ : Fin (n - 1)) = j := Fin.ext hjv.symm
        have hv := congrArg Fin.val (congrFun heq u)
        have hu2 : ¬ u.1 < n - 2 := by dsimp [u]; omega
        have hu1 : u.1 < n - 1 := by dsimp [u]; omega
        have h1 : (emb2_fn i₁ u).1 = (2 * h + S_deg) + (i₁ ⟨n - 2, by omega⟩).1 := by
          dsimp only [emb2_fn]; rw [dif_neg hu2, dif_pos rfl]
          simp only [Fin.val_cast, polyIdx, dif_pos hu1]; rfl
        have h2 : (emb2_fn i₂ u).1 = (2 * h + S_deg) + (i₂ ⟨n - 2, by omega⟩).1 := by
          dsimp only [emb2_fn]; rw [dif_neg hu2, dif_pos rfl]
          simp only [Fin.val_cast, polyIdx, dif_pos hu1]; rfl
        rw [h1, h2, hj_eq] at hv; omega⟩
  refine polyMul_map_embed (triplingExtendLast a_sh h) (polyDims a_3h) g2 emb2 (fun i d => ?_)
    (fun idx => if 2 * h + S_deg ≤ (idx u).1 ∧ 2 * h + S_deg ≤ (idx v).1 then
          (if (idx v).1 = (idx u).1 + ∑ j : Fin (n - 2), (idx ⟨j.1, by omega⟩).1 then (1 : K) else 0) •
            tprod K (fun d => (Pi.single (idx d) (1 : K) : Fin (polyDims a_3h d) → K))
        else 0) ?_ ?_
  · by_cases hd2 : d.1 < n - 2
    · have hg_eq : g2 d (Pi.single (polyIdx (triplingExtendLast a_sh h) i d) (1 : K)) =
          fun col => (Pi.single (polyIdx (triplingExtendLast a_sh h) i d) (1 : K) :
            Fin (polyDims (triplingExtendLast a_sh h) d) → K) (Fin.cast _ col) :=
        funext fun col => hg2_sh d hd2 _ col
      rw [hg_eq, piSingle_precomp_cast]
      congr 1; change _ = emb2_fn i d
      dsimp only [emb2_fn]; rw [dif_pos hd2]; ext
      simp only [Fin.val_cast, polyIdx, dif_pos (by omega : d.1 < n - 1)]
    · by_cases hdu : d = u
      · subst hdu
        have hg_eq : g2 u (Pi.single (polyIdx (triplingExtendLast a_sh h) i u) (1 : K)) =
            fun col => if hc : 2 * h + S_deg ≤ col.1 then
              (Pi.single (Fin.cast hdim_Ch_u (polyIdx (triplingExtendLast a_sh h) i u)) (1 : K) :
                Fin h → K) ⟨col.1 - (2 * h + S_deg), by
                  have hlt := Nat.lt_of_lt_of_eq col.2 hdim_3h_u; omega⟩ else 0 := by
          funext col; rw [hg2_u]
          by_cases hc : 2 * h + S_deg ≤ col.1
          · rw [dif_pos hc, dif_pos hc, Pi.single_apply, Pi.single_apply]
            refine if_congr ⟨fun e => ?_, fun e => ?_⟩ rfl rfl
            · ext; simpa only [Fin.val_cast] using congrArg Fin.val e
            · ext; simpa only [Fin.val_cast] using congrArg Fin.val e
          · rw [dif_neg hc, dif_neg hc]
        rw [hg_eq, piSingle_slice_ge (by omega : (2 * h + S_deg) + h = polyDims a_3h u)]
        congr 1; change _ = emb2_fn i u
        dsimp only [emb2_fn]; rw [dif_neg hd2, dif_pos rfl]; ext; simp only [Fin.val_cast]
      · have hdv : d = v := Fin.ext (by have := d.2; have h1 : d.1 ≠ n - 2 := fun heq => hdu (Fin.ext heq); dsimp [v]; omega)
        subst hdv
        have hg_eq : g2 v (Pi.single (polyIdx (triplingExtendLast a_sh h) i v) (1 : K)) =
            fun col => if hc : 2 * h + S_deg ≤ col.1 then
              (Pi.single (Fin.cast hdim_Ch_v (polyIdx (triplingExtendLast a_sh h) i v)) (1 : K) :
                Fin (h + S_deg) → K) ⟨col.1 - (2 * h + S_deg), by
                  have hlt := Nat.lt_of_lt_of_eq col.2 hdim_3h_v; omega⟩ else 0 := by
          funext col; rw [hg2_v]
          by_cases hc : 2 * h + S_deg ≤ col.1
          · rw [dif_pos hc, dif_pos hc, Pi.single_apply, Pi.single_apply]
            refine if_congr ⟨fun e => ?_, fun e => ?_⟩ rfl rfl
            · ext; simpa only [Fin.val_cast] using congrArg Fin.val e
            · ext; simpa only [Fin.val_cast] using congrArg Fin.val e
          · rw [dif_neg hc, dif_neg hc]
        rw [hg_eq, piSingle_slice_ge (by omega : (2 * h + S_deg) + (h + S_deg) = polyDims a_3h v)]
        congr 1; change _ = emb2_fn i v
        dsimp only [emb2_fn]; rw [dif_neg hd2, dif_neg huv.symm]; ext; simp only [Fin.val_cast]
  · intro i
    have hu_ge : 2 * h + S_deg ≤ (emb2 i u).1 := by
      change 2 * h + S_deg ≤ (emb2_fn i u).1
      dsimp only [emb2_fn]; rw [dif_neg (by dsimp [u]; omega), dif_pos rfl]
      simp only [Fin.val_cast]; omega
    have hv_ge : 2 * h + S_deg ≤ (emb2 i v).1 := by
      change 2 * h + S_deg ≤ (emb2_fn i v).1
      dsimp only [emb2_fn]; rw [dif_neg (by dsimp [v]; omega), dif_neg huv.symm]
      simp only [Fin.val_cast]; omega
    have heq_v : (emb2 i v).1 = (emb2 i u).1 + ∑ j : Fin (n - 2), (emb2 i ⟨j.1, by omega⟩).1 := by
      change (emb2_fn i v).1 = (emb2_fn i u).1 + ∑ j : Fin (n - 2), (emb2_fn i ⟨j.1, by omega⟩).1
      have hemb_sh : ∀ j : Fin (n - 2), (emb2_fn i ⟨j.1, by omega⟩).1 = (i ⟨j.1, by omega⟩).1 := fun j => by
        dsimp only [emb2_fn]; rw [dif_pos j.2]; rfl
      have hemb_u : (emb2_fn i u).1 = (2 * h + S_deg) + (polyIdx (triplingExtendLast a_sh h) i u).1 := by
        dsimp only [emb2_fn]; rw [dif_neg (by dsimp [u]; omega), dif_pos rfl]; rfl
      have hemb_v : (emb2_fn i v).1 = (2 * h + S_deg) + (polyIdx (triplingExtendLast a_sh h) i v).1 := by
        dsimp only [emb2_fn]; rw [dif_neg (by dsimp [v]; omega), dif_neg huv.symm]; rfl
      rw [hemb_u, hemb_v, Finset.sum_congr rfl fun j _ => hemb_sh j]
      have hv_val : (polyIdx (triplingExtendLast a_sh h) i v).1 = ∑ j : Fin (n - 1), (i j).1 := by
        dsimp only [polyIdx]; rw [dif_neg (by dsimp [v]; omega)]
      have hu_val : (polyIdx (triplingExtendLast a_sh h) i u).1 = (i ⟨u.1, by dsimp [u]; omega⟩).1 := by
        dsimp only [polyIdx]; rw [dif_pos (by dsimp [u]; omega)]
      rw [hv_val, hu_val]
      have hn1 : (n - 2) + 1 = n - 1 := by omega
      let e : Fin ((n - 2) + 1) ≃ Fin (n - 1) := finCongr hn1
      have hsum_i : ∑ j : Fin (n - 1), (i j).1 =
          (i ⟨u.1, by dsimp [u]; omega⟩).1 + ∑ j : Fin (n - 2), (i ⟨j.1, by omega⟩).1 := by
        rw [← e.sum_comp, Fin.sum_univ_castSucc, add_comm]
        congr 1
      rw [hsum_i]; omega
    rw [if_pos ⟨hu_ge, hv_ge⟩, if_pos heq_v, one_smul]
  · intro idx hnot
    by_cases hcond : 2 * h + S_deg ≤ (idx u).1 ∧ 2 * h + S_deg ≤ (idx v).1
    · by_cases heq : (idx v).1 = (idx u).1 + ∑ j : Fin (n - 2), (idx ⟨j.1, by omega⟩).1
      · exfalso; apply hnot
        have hu_lt_3h : (idx u).1 < 3 * h + S_deg :=
          Nat.lt_of_lt_of_eq (idx u).2 hdim_3h_u
        let i_pre : (j : Fin (n - 1)) → Fin (triplingExtendLast a_sh h j) := fun j =>
          if hj : j.1 < n - 2 then
            Fin.cast (by
              have hj1 : j.1 < n - 1 := j.2
              dsimp [polyDims, a_3h, triplingExtendLast]; rw [if_pos hj1, dif_pos hj]
              rw [dif_pos hj] :
                polyDims a_3h ⟨j.1, _⟩ = triplingExtendLast a_sh h j) (idx ⟨j.1, by omega⟩)
          else
            Fin.cast (by dsimp [triplingExtendLast]; rw [dif_neg hj] : h = triplingExtendLast a_sh h j)
              ⟨(idx u).1 - (2 * h + S_deg), by omega⟩
        refine Finset.mem_map.mpr ⟨i_pre, Finset.mem_univ _, funext fun d => ?_⟩
        ext
        change (emb2_fn i_pre d).1 = (idx d).1
        dsimp only [emb2_fn]
        by_cases hd2 : d.1 < n - 2
        · rw [dif_pos hd2]; simp only [Fin.val_cast, i_pre, dif_pos hd2]
        · rw [dif_neg hd2]
          by_cases hdu : d = u
          · subst hdu; rw [dif_pos rfl]
            simp only [Fin.val_cast]
            dsimp only [polyIdx]; rw [dif_pos (by dsimp [u]; omega)]
            dsimp only [i_pre]; rw [dif_neg (by dsimp [u]; omega)]
            simp only [Fin.val_cast]; omega
          · have hdv : d = v := Fin.ext (by have := d.2; have h1 : d.1 ≠ n - 2 := fun h' => hdu (Fin.ext h'); dsimp [v]; omega)
            subst hdv; rw [dif_neg huv.symm]
            simp only [Fin.val_cast]
            dsimp only [polyIdx]; rw [dif_neg (by dsimp [v]; omega), heq]
            have hn1 : (n - 2) + 1 = n - 1 := by omega
            let e : Fin ((n - 2) + 1) ≃ Fin (n - 1) := finCongr hn1
            rw [← e.sum_comp, Fin.sum_univ_castSucc, add_comm]
            have hlast : (i_pre (e (Fin.last (n - 2)))).1 = (idx u).1 - (2 * h + S_deg) := by
              dsimp only [i_pre]; rw [dif_neg (by simp only [e, finCongr_apply, Fin.val_cast, Fin.val_last, lt_self_iff_false, not_false_eq_true])]; rfl
            have hsh : ∀ j : Fin (n - 2), (i_pre (e j.castSucc)).1 = (idx ⟨j.1, by omega⟩).1 := fun j => by
              dsimp only [i_pre]; rw [dif_pos (by simp only [e, finCongr_apply, Fin.val_cast, Fin.val_castSucc, j.2])]; rfl
            rw [hlast, Finset.sum_congr rfl fun j _ => hsh j]; omega
      · rw [if_neg heq, zero_smul, ite_self]
    · rw [if_neg hcond]

private lemma tripling_sum_eq {K : Type u} [Field K] {n : ℕ} (hn3 : 3 ≤ n)
    (a_sh : Fin (n - 2) → ℕ) {h : ℕ} (hh : 0 < h) :
    let u : Fin n := ⟨n - 2, by omega⟩
    let v : Fin n := ⟨n - 1, by omega⟩
    let S_deg : ℕ := ∑ j : Fin (n - 2), (a_sh j - 1)
    let a_3h := triplingExtendLast a_sh (3 * h + S_deg)
    ∀ idx : (∀ d : Fin n, Fin (polyDims a_3h d)),
      (if (idx u).1 < h ∧ (idx v).1 < h + S_deg then
          (if (idx v).1 = (idx u).1 + ∑ j : Fin (n - 2), (idx ⟨j.1, by omega⟩).1 then (1 : K) else 0) •
            tprod K (fun d => (Pi.single (idx d) (1 : K) : Fin (polyDims a_3h d) → K))
        else 0) +
      (if (h ≤ (idx u).1 ∧ (idx u).1 < 2 * h + S_deg) ∧
          (h + S_deg ≤ (idx v).1 ∧ (idx v).1 < 2 * h + S_deg) then
          (if (idx v).1 = (idx u).1 + ∑ j : Fin (n - 2), (idx ⟨j.1, by omega⟩).1 then (1 : K) else 0) •
            tprod K (fun d => (Pi.single (idx d) (1 : K) : Fin (polyDims a_3h d) → K))
        else 0) +
      (if 2 * h + S_deg ≤ (idx u).1 ∧ 2 * h + S_deg ≤ (idx v).1 then
          (if (idx v).1 = (idx u).1 + ∑ j : Fin (n - 2), (idx ⟨j.1, by omega⟩).1 then (1 : K) else 0) •
            tprod K (fun d => (Pi.single (idx d) (1 : K) : Fin (polyDims a_3h d) → K))
        else 0) =
      (if ∑ d : Fin n, triplingW hn3 a_sh h d (idx d) = 0 then
          (if (idx v).1 = (idx u).1 + ∑ j : Fin (n - 2), (idx ⟨j.1, by omega⟩).1 then (1 : K) else 0) •
            tprod K (fun d => (Pi.single (idx d) (1 : K) : Fin (polyDims a_3h d) → K))
        else 0) := by
  intro u v S_deg a_3h idx
  have huv : u ≠ v := fun heq => by simp only [u, v, Fin.mk.injEq] at heq; omega
  by_cases heq : (idx v).1 = (idx u).1 + ∑ j : Fin (n - 2), (idx ⟨j.1, by omega⟩).1
  · have hsum_w : ∑ d : Fin n, triplingW hn3 a_sh h d (idx d) =
        triplingW hn3 a_sh h u (idx u) + triplingW hn3 a_sh h v (idx v) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u),
        ← Finset.add_sum_erase (Finset.univ.erase u) _
          (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩)]
      have hrest : ∑ d ∈ (Finset.univ.erase u).erase v, triplingW hn3 a_sh h d (idx d) = 0 :=
        Finset.sum_eq_zero fun d hd => by
          have hdv' : d ≠ v := Finset.ne_of_mem_erase hd
          have hdu' : d ≠ u := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hd)
          exact triplingW_ne hn3 a_sh h hdu' hdv' (idx d)
      rw [hrest, add_zero]
    have ht_le : ∑ j : Fin (n - 2), (idx ⟨j.1, by omega⟩).1 ≤ S_deg := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hj1 : j.1 < n - 1 := by omega
      have hdim : polyDims a_3h ⟨j.1, by omega⟩ = a_sh j := by
        dsimp [polyDims, a_3h, triplingExtendLast]; rw [dif_pos hj1, if_pos j.2]
      have hlt : (idx ⟨j.1, by omega⟩).1 < a_sh j := (idx ⟨j.1, by omega⟩).2.trans_eq hdim
      omega
    rw [hsum_w, triplingW_u, triplingW_v, if_pos heq, one_smul]
    by_cases h1 : (idx u).1 < h
    · have hv1 : (idx v).1 < h + S_deg := by omega
      have hnot2 : ¬ (h ≤ (idx u).1 ∧ (idx u).1 < 2 * h + S_deg) := by omega
      have hnot3 : ¬ (2 * h + S_deg ≤ (idx u).1) := by omega
      have hv_not : ¬ (h + S_deg ≤ (idx v).1 ∧ (idx v).1 < 2 * h + S_deg) := by omega
      rw [if_pos ⟨h1, hv1⟩, if_neg (fun h' => hnot2 h'.1), if_neg (fun h' => hnot3 h'.1),
        if_neg hnot2, if_neg hv_not]
      simp
    · by_cases h2 : (idx u).1 < 2 * h + S_deg
      · have hu2 : h ≤ (idx u).1 ∧ (idx u).1 < 2 * h + S_deg := ⟨by omega, h2⟩
        have hnot1 : ¬ ((idx u).1 < h ∧ (idx v).1 < h + S_deg) := fun h' => h1 h'.1
        have hnot3 : ¬ (2 * h + S_deg ≤ (idx u).1 ∧ 2 * h + S_deg ≤ (idx v).1) := fun h' => by omega
        by_cases hv2 : h + S_deg ≤ (idx v).1 ∧ (idx v).1 < 2 * h + S_deg
        · have ht1 : (h ≤ (idx u).1 ∧ (idx u).1 < 2 * h + S_deg) ∧
              (h + S_deg ≤ (idx v).1 ∧ (idx v).1 < 2 * h + S_deg) := ⟨hu2, hv2⟩
          rw [if_neg hnot1, if_pos ht1, if_neg hnot3, if_pos hu2, if_pos hv2]
          norm_num
        · have ht1_not : ¬ ((h ≤ (idx u).1 ∧ (idx u).1 < 2 * h + S_deg) ∧
              (h + S_deg ≤ (idx v).1 ∧ (idx v).1 < 2 * h + S_deg)) := fun h' => hv2 h'.2
          rw [if_neg hnot1, if_neg ht1_not, if_neg hnot3, if_pos hu2, if_neg hv2]
          norm_num
      · have hu3 : 2 * h + S_deg ≤ (idx u).1 := by omega
        have hv3 : 2 * h + S_deg ≤ (idx v).1 := by omega
        have hnot1 : ¬ ((idx u).1 < h) := h1
        have hnot2 : ¬ (h ≤ (idx u).1 ∧ (idx u).1 < 2 * h + S_deg) := by omega
        have hv_not : ¬ (h + S_deg ≤ (idx v).1 ∧ (idx v).1 < 2 * h + S_deg) := by omega
        rw [if_neg (fun h' => hnot1 h'.1), if_neg (fun h' => hnot2 h'.1), if_pos ⟨hu3, hv3⟩,
          if_neg hnot2, if_neg hv_not]
        simp
  · simp [if_neg heq]

private noncomputable def triplingBlocks (K : Type u) [Field K] {n : ℕ} (hn3 : 3 ≤ n)
    (a_sh : Fin (n - 2) → ℕ) (h : ℕ) : Fin 3 → TensorObj K n :=
  ![polyMulTensor K n (triplingExtendLast a_sh h),
    middlePolyBlockObj K hn3 a_sh h,
    polyMulTensor K n (triplingExtendLast a_sh h)]

private lemma tripling_dim_3h_u {n : ℕ} (hn3 : 3 ≤ n) (a_sh : Fin (n - 2) → ℕ) (h : ℕ) :
    polyDims (triplingExtendLast a_sh (3 * h + ∑ j : Fin (n - 2), (a_sh j - 1))) ⟨n - 2, by omega⟩ =
      3 * h + ∑ j : Fin (n - 2), (a_sh j - 1) := by
  have hu1 : (n - 2 : ℕ) < n - 1 := by omega
  have hu2 : ¬ (n - 2 : ℕ) < n - 2 := lt_irrefl _
  dsimp [polyDims, triplingExtendLast]; rw [dif_pos hu1, dif_neg hu2]

private lemma tripling_dim_3h_v {n : ℕ} (hn3 : 3 ≤ n) (a_sh : Fin (n - 2) → ℕ) {h : ℕ} (hh : 0 < h) :
    polyDims (triplingExtendLast a_sh (3 * h + ∑ j : Fin (n - 2), (a_sh j - 1))) ⟨n - 1, by omega⟩ =
      3 * h + 2 * ∑ j : Fin (n - 2), (a_sh j - 1) := by
  have hv1 : ¬ (n - 1 : ℕ) < n - 1 := by omega
  dsimp [polyDims]; rw [dif_neg hv1, tripling_out_dim hn3 a_sh (by omega)]
  omega

private lemma tripling_dim_Ch_u {n : ℕ} (hn3 : 3 ≤ n) (a_sh : Fin (n - 2) → ℕ) (h : ℕ) :
    polyDims (triplingExtendLast a_sh h) ⟨n - 2, by omega⟩ = h := by
  have hu1 : (n - 2 : ℕ) < n - 1 := by omega
  have hu2 : ¬ (n - 2 : ℕ) < n - 2 := lt_irrefl _
  dsimp [polyDims, triplingExtendLast]; rw [dif_pos hu1, dif_neg hu2]

private lemma tripling_dim_Ch_v {n : ℕ} (hn3 : 3 ≤ n) (a_sh : Fin (n - 2) → ℕ) {h : ℕ} (hh : 0 < h) :
    polyDims (triplingExtendLast a_sh h) ⟨n - 1, by omega⟩ = h + ∑ j : Fin (n - 2), (a_sh j - 1) := by
  have hv1 : ¬ (n - 1 : ℕ) < n - 1 := by omega
  dsimp [polyDims]; rw [dif_neg hv1, tripling_out_dim hn3 a_sh hh, add_comm]

private lemma tripling_dim_Bh_u {n : ℕ} (hn3 : 3 ≤ n) (a_sh : Fin (n - 2) → ℕ) (h : ℕ) :
    middlePolyDims hn3 a_sh h ⟨n - 2, by omega⟩ = h + ∑ j : Fin (n - 2), (a_sh j - 1) := by
  have hu2 : ¬ (n - 2 : ℕ) < n - 2 := lt_irrefl _
  dsimp [middlePolyDims]; rw [dif_neg hu2, if_pos rfl]

private lemma tripling_dim_Bh_v {n : ℕ} (hn3 : 3 ≤ n) (a_sh : Fin (n - 2) → ℕ) (h : ℕ) :
    middlePolyDims hn3 a_sh h ⟨n - 1, by omega⟩ = h := by
  have hv2 : ¬ (n - 1 : ℕ) < n - 2 := by omega
  have hv3 : (n - 1 : ℕ) ≠ n - 2 := by omega
  dsimp [middlePolyDims]; rw [dif_neg hv2, if_neg hv3]

private lemma tripling_dim_sh_nat {n : ℕ} (hn3 : 3 ≤ n) (a_sh : Fin (n - 2) → ℕ) (h : ℕ)
    (r : Fin 3) (d : Fin n) (hd : d.1 < n - 2) :
    polyDims (triplingExtendLast a_sh (3 * h + ∑ j : Fin (n - 2), (a_sh j - 1))) d =
      match r with
      | ⟨0, _⟩ => polyDims (triplingExtendLast a_sh h) d
      | ⟨1, _⟩ => middlePolyDims hn3 a_sh h d
      | ⟨2, _⟩ => polyDims (triplingExtendLast a_sh h) d := by
  have hd1 : d.1 < n - 1 := by omega
  match r with
  | ⟨0, _⟩ => dsimp [polyDims, triplingExtendLast]; rw [dif_pos hd1, dif_pos hd, dif_pos hd1, dif_pos hd]
  | ⟨1, _⟩ => dsimp [polyDims, triplingExtendLast, middlePolyDims]; rw [dif_pos hd1, dif_pos hd, dif_pos hd]
  | ⟨2, _⟩ => dsimp [polyDims, triplingExtendLast]; rw [dif_pos hd1, dif_pos hd, dif_pos hd1, dif_pos hd]

private def triplingIncSh (K : Type u) [Field K] {n : ℕ} (hn3 : 3 ≤ n)
    (a_sh : Fin (n - 2) → ℕ) (h : ℕ) (r : Fin 3) (d : Fin n) (hd : d.1 < n - 2) :
    (triplingBlocks K hn3 a_sh h r).V d →ₗ[K] (triplingATgt K hn3 a_sh h).V d :=
  match r with
  | ⟨0, _⟩ =>
    { toFun := fun g col => g (Fin.cast (tripling_dim_sh_nat hn3 a_sh h 0 d hd) col)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  | ⟨1, _⟩ =>
    { toFun := fun g col => g (Fin.cast (tripling_dim_sh_nat hn3 a_sh h 1 d hd) col)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  | ⟨2, _⟩ =>
    { toFun := fun g col => g (Fin.cast (tripling_dim_sh_nat hn3 a_sh h 2 d hd) col)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

private def triplingIncU (K : Type u) [Field K] {n : ℕ} (hn3 : 3 ≤ n)
    (a_sh : Fin (n - 2) → ℕ) (h : ℕ) (r : Fin 3) :
    (triplingBlocks K hn3 a_sh h r).V ⟨n - 2, by omega⟩ →ₗ[K]
      (triplingATgt K hn3 a_sh h).V ⟨n - 2, by omega⟩ :=
  let S_deg := ∑ j : Fin (n - 2), (a_sh j - 1)
  let h3u := tripling_dim_3h_u hn3 a_sh h
  let hCu := tripling_dim_Ch_u hn3 a_sh h
  let hBu := tripling_dim_Bh_u hn3 a_sh h
  match r with
  | ⟨0, _⟩ =>
    { toFun := fun g x =>
        if hx : (Fin.cast h3u x).1 < h then
          g (Fin.cast hCu.symm ⟨(Fin.cast h3u x).1, hx⟩)
        else 0
      map_add' := fun x y => by
        funext col
        change (if hx : (Fin.cast h3u col).1 < h then
            x (Fin.cast hCu.symm ⟨(Fin.cast h3u col).1, hx⟩) +
            y (Fin.cast hCu.symm ⟨(Fin.cast h3u col).1, hx⟩) else 0) =
          (if hx : (Fin.cast h3u col).1 < h then
            x (Fin.cast hCu.symm ⟨(Fin.cast h3u col).1, hx⟩) else 0) +
          (if hx : (Fin.cast h3u col).1 < h then
            y (Fin.cast hCu.symm ⟨(Fin.cast h3u col).1, hx⟩) else 0)
        split_ifs <;> simp only [add_zero]
      map_smul' := fun c x => by
        funext col
        change (if hx : (Fin.cast h3u col).1 < h then
            c * x (Fin.cast hCu.symm ⟨(Fin.cast h3u col).1, hx⟩) else 0) =
          c * (if hx : (Fin.cast h3u col).1 < h then
            x (Fin.cast hCu.symm ⟨(Fin.cast h3u col).1, hx⟩) else 0)
        split_ifs <;> simp only [mul_zero] }
  | ⟨1, _⟩ =>
    { toFun := fun g x =>
        if hx : h ≤ (Fin.cast h3u x).1 ∧ (Fin.cast h3u x).1 < 2 * h + S_deg then
          g (Fin.cast hBu.symm ⟨(Fin.cast h3u x).1 - h, by omega⟩)
        else 0
      map_add' := fun x y => by
        funext col
        change (if hx : h ≤ (Fin.cast h3u col).1 ∧ (Fin.cast h3u col).1 < 2 * h + S_deg then
            x (Fin.cast hBu.symm ⟨(Fin.cast h3u col).1 - h, by omega⟩) +
            y (Fin.cast hBu.symm ⟨(Fin.cast h3u col).1 - h, by omega⟩) else 0) =
          (if hx : h ≤ (Fin.cast h3u col).1 ∧ (Fin.cast h3u col).1 < 2 * h + S_deg then
            x (Fin.cast hBu.symm ⟨(Fin.cast h3u col).1 - h, by omega⟩) else 0) +
          (if hx : h ≤ (Fin.cast h3u col).1 ∧ (Fin.cast h3u col).1 < 2 * h + S_deg then
            y (Fin.cast hBu.symm ⟨(Fin.cast h3u col).1 - h, by omega⟩) else 0)
        split_ifs <;> simp only [add_zero]
      map_smul' := fun c x => by
        funext col
        change (if hx : h ≤ (Fin.cast h3u col).1 ∧ (Fin.cast h3u col).1 < 2 * h + S_deg then
            c * x (Fin.cast hBu.symm ⟨(Fin.cast h3u col).1 - h, by omega⟩) else 0) =
          c * (if hx : h ≤ (Fin.cast h3u col).1 ∧ (Fin.cast h3u col).1 < 2 * h + S_deg then
            x (Fin.cast hBu.symm ⟨(Fin.cast h3u col).1 - h, by omega⟩) else 0)
        split_ifs <;> simp only [mul_zero] }
  | ⟨2, _⟩ =>
    { toFun := fun g x =>
        if hx : 2 * h + S_deg ≤ (Fin.cast h3u x).1 then
          g (Fin.cast hCu.symm ⟨(Fin.cast h3u x).1 - (2 * h + S_deg), by
            have hlt := (Fin.cast h3u x).2; omega⟩)
        else 0
      map_add' := fun x y => by
        funext col
        change (if hx : 2 * h + S_deg ≤ (Fin.cast h3u col).1 then
            x (Fin.cast hCu.symm ⟨(Fin.cast h3u col).1 - (2 * h + S_deg), by
              have hlt := (Fin.cast h3u col).2; omega⟩) +
            y (Fin.cast hCu.symm ⟨(Fin.cast h3u col).1 - (2 * h + S_deg), by
              have hlt := (Fin.cast h3u col).2; omega⟩) else 0) =
          (if hx : 2 * h + S_deg ≤ (Fin.cast h3u col).1 then
            x (Fin.cast hCu.symm ⟨(Fin.cast h3u col).1 - (2 * h + S_deg), by
              have hlt := (Fin.cast h3u col).2; omega⟩) else 0) +
          (if hx : 2 * h + S_deg ≤ (Fin.cast h3u col).1 then
            y (Fin.cast hCu.symm ⟨(Fin.cast h3u col).1 - (2 * h + S_deg), by
              have hlt := (Fin.cast h3u col).2; omega⟩) else 0)
        split_ifs <;> simp only [add_zero]
      map_smul' := fun c x => by
        funext col
        change (if hx : 2 * h + S_deg ≤ (Fin.cast h3u col).1 then
            c * x (Fin.cast hCu.symm ⟨(Fin.cast h3u col).1 - (2 * h + S_deg), by
              have hlt := (Fin.cast h3u col).2; omega⟩) else 0) =
          c * (if hx : 2 * h + S_deg ≤ (Fin.cast h3u col).1 then
            x (Fin.cast hCu.symm ⟨(Fin.cast h3u col).1 - (2 * h + S_deg), by
              have hlt := (Fin.cast h3u col).2; omega⟩) else 0)
        split_ifs <;> simp only [mul_zero] }

private def triplingProjU (K : Type u) [Field K] {n : ℕ} (hn3 : 3 ≤ n)
    (a_sh : Fin (n - 2) → ℕ) (h : ℕ) (r : Fin 3) :
    (triplingATgt K hn3 a_sh h).V ⟨n - 2, by omega⟩ →ₗ[K]
      (triplingBlocks K hn3 a_sh h r).V ⟨n - 2, by omega⟩ :=
  let S_deg := ∑ j : Fin (n - 2), (a_sh j - 1)
  let h3u := tripling_dim_3h_u hn3 a_sh h
  let hCu := tripling_dim_Ch_u hn3 a_sh h
  let hBu := tripling_dim_Bh_u hn3 a_sh h
  match r with
  | ⟨0, _⟩ =>
    { toFun := fun g j =>
        g (Fin.cast h3u.symm ⟨(Fin.cast hCu j).1, by
          have := (Fin.cast hCu j).2; omega⟩)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  | ⟨1, _⟩ =>
    { toFun := fun g j =>
        g (Fin.cast h3u.symm ⟨h + (Fin.cast hBu j).1, by
          have := (Fin.cast hBu j).2; omega⟩)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  | ⟨2, _⟩ =>
    { toFun := fun g j =>
        g (Fin.cast h3u.symm ⟨(2 * h + S_deg) + (Fin.cast hCu j).1, by
          have := (Fin.cast hCu j).2; omega⟩)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

private def triplingIncV (K : Type u) [Field K] {n : ℕ} (hn3 : 3 ≤ n)
    (a_sh : Fin (n - 2) → ℕ) {h : ℕ} (hh : 0 < h) (r : Fin 3) :
    (triplingBlocks K hn3 a_sh h r).V ⟨n - 1, by omega⟩ →ₗ[K]
      (triplingATgt K hn3 a_sh h).V ⟨n - 1, by omega⟩ :=
  let S_deg := ∑ j : Fin (n - 2), (a_sh j - 1)
  let h3v := tripling_dim_3h_v hn3 a_sh hh
  let hCv := tripling_dim_Ch_v hn3 a_sh hh
  let hBv := tripling_dim_Bh_v hn3 a_sh h
  match r with
  | ⟨0, _⟩ =>
    { toFun := fun g x =>
        if hx : (Fin.cast h3v x).1 < h + S_deg then
          g (Fin.cast hCv.symm ⟨(Fin.cast h3v x).1, hx⟩)
        else 0
      map_add' := fun x y => by
        funext col
        change (if hx : (Fin.cast h3v col).1 < h + S_deg then
            x (Fin.cast hCv.symm ⟨(Fin.cast h3v col).1, hx⟩) +
            y (Fin.cast hCv.symm ⟨(Fin.cast h3v col).1, hx⟩) else 0) =
          (if hx : (Fin.cast h3v col).1 < h + S_deg then
            x (Fin.cast hCv.symm ⟨(Fin.cast h3v col).1, hx⟩) else 0) +
          (if hx : (Fin.cast h3v col).1 < h + S_deg then
            y (Fin.cast hCv.symm ⟨(Fin.cast h3v col).1, hx⟩) else 0)
        split_ifs <;> simp only [add_zero]
      map_smul' := fun c x => by
        funext col
        change (if hx : (Fin.cast h3v col).1 < h + S_deg then
            c * x (Fin.cast hCv.symm ⟨(Fin.cast h3v col).1, hx⟩) else 0) =
          c * (if hx : (Fin.cast h3v col).1 < h + S_deg then
            x (Fin.cast hCv.symm ⟨(Fin.cast h3v col).1, hx⟩) else 0)
        split_ifs <;> simp only [mul_zero] }
  | ⟨1, _⟩ =>
    { toFun := fun g x =>
        if hx : h + S_deg ≤ (Fin.cast h3v x).1 ∧ (Fin.cast h3v x).1 < 2 * h + S_deg then
          g (Fin.cast hBv.symm ⟨(Fin.cast h3v x).1 - (h + S_deg), by omega⟩)
        else 0
      map_add' := fun x y => by
        funext col
        change (if hx : h + S_deg ≤ (Fin.cast h3v col).1 ∧ (Fin.cast h3v col).1 < 2 * h + S_deg then
            x (Fin.cast hBv.symm ⟨(Fin.cast h3v col).1 - (h + S_deg), by omega⟩) +
            y (Fin.cast hBv.symm ⟨(Fin.cast h3v col).1 - (h + S_deg), by omega⟩) else 0) =
          (if hx : h + S_deg ≤ (Fin.cast h3v col).1 ∧ (Fin.cast h3v col).1 < 2 * h + S_deg then
            x (Fin.cast hBv.symm ⟨(Fin.cast h3v col).1 - (h + S_deg), by omega⟩) else 0) +
          (if hx : h + S_deg ≤ (Fin.cast h3v col).1 ∧ (Fin.cast h3v col).1 < 2 * h + S_deg then
            y (Fin.cast hBv.symm ⟨(Fin.cast h3v col).1 - (h + S_deg), by omega⟩) else 0)
        split_ifs <;> simp only [add_zero]
      map_smul' := fun c x => by
        funext col
        change (if hx : h + S_deg ≤ (Fin.cast h3v col).1 ∧ (Fin.cast h3v col).1 < 2 * h + S_deg then
            c * x (Fin.cast hBv.symm ⟨(Fin.cast h3v col).1 - (h + S_deg), by omega⟩) else 0) =
          c * (if hx : h + S_deg ≤ (Fin.cast h3v col).1 ∧ (Fin.cast h3v col).1 < 2 * h + S_deg then
            x (Fin.cast hBv.symm ⟨(Fin.cast h3v col).1 - (h + S_deg), by omega⟩) else 0)
        split_ifs <;> simp only [mul_zero] }
  | ⟨2, _⟩ =>
    { toFun := fun g x =>
        if hx : 2 * h + S_deg ≤ (Fin.cast h3v x).1 then
          g (Fin.cast hCv.symm ⟨(Fin.cast h3v x).1 - (2 * h + S_deg), by
            have hlt := (Fin.cast h3v x).2; omega⟩)
        else 0
      map_add' := fun x y => by
        funext col
        change (if hx : 2 * h + S_deg ≤ (Fin.cast h3v col).1 then
            x (Fin.cast hCv.symm ⟨(Fin.cast h3v col).1 - (2 * h + S_deg), by
              have hlt := (Fin.cast h3v col).2; omega⟩) +
            y (Fin.cast hCv.symm ⟨(Fin.cast h3v col).1 - (2 * h + S_deg), by
              have hlt := (Fin.cast h3v col).2; omega⟩) else 0) =
          (if hx : 2 * h + S_deg ≤ (Fin.cast h3v col).1 then
            x (Fin.cast hCv.symm ⟨(Fin.cast h3v col).1 - (2 * h + S_deg), by
              have hlt := (Fin.cast h3v col).2; omega⟩) else 0) +
          (if hx : 2 * h + S_deg ≤ (Fin.cast h3v col).1 then
            y (Fin.cast hCv.symm ⟨(Fin.cast h3v col).1 - (2 * h + S_deg), by
              have hlt := (Fin.cast h3v col).2; omega⟩) else 0)
        split_ifs <;> simp only [add_zero]
      map_smul' := fun c x => by
        funext col
        change (if hx : 2 * h + S_deg ≤ (Fin.cast h3v col).1 then
            c * x (Fin.cast hCv.symm ⟨(Fin.cast h3v col).1 - (2 * h + S_deg), by
              have hlt := (Fin.cast h3v col).2; omega⟩) else 0) =
          c * (if hx : 2 * h + S_deg ≤ (Fin.cast h3v col).1 then
            x (Fin.cast hCv.symm ⟨(Fin.cast h3v col).1 - (2 * h + S_deg), by
              have hlt := (Fin.cast h3v col).2; omega⟩) else 0)
        split_ifs <;> simp only [mul_zero] }

private def triplingProjV (K : Type u) [Field K] {n : ℕ} (hn3 : 3 ≤ n)
    (a_sh : Fin (n - 2) → ℕ) {h : ℕ} (hh : 0 < h) (r : Fin 3) :
    (triplingATgt K hn3 a_sh h).V ⟨n - 1, by omega⟩ →ₗ[K]
      (triplingBlocks K hn3 a_sh h r).V ⟨n - 1, by omega⟩ :=
  let S_deg := ∑ j : Fin (n - 2), (a_sh j - 1)
  let h3v := tripling_dim_3h_v hn3 a_sh hh
  let hCv := tripling_dim_Ch_v hn3 a_sh hh
  let hBv := tripling_dim_Bh_v hn3 a_sh h
  match r with
  | ⟨0, _⟩ =>
    { toFun := fun g j =>
        g (Fin.cast h3v.symm ⟨(Fin.cast hCv j).1, by
          have := (Fin.cast hCv j).2; omega⟩)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  | ⟨1, _⟩ =>
    { toFun := fun g j =>
        g (Fin.cast h3v.symm ⟨(h + S_deg) + (Fin.cast hBv j).1, by
          have := (Fin.cast hBv j).2; omega⟩)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  | ⟨2, _⟩ =>
    { toFun := fun g j =>
        g (Fin.cast h3v.symm ⟨(2 * h + S_deg) + (Fin.cast hCv j).1, by
          have := (Fin.cast hCv j).2; omega⟩)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

private def triplingGAl (K : Type u) [Field K] {n : ℕ} (hn3 : 3 ≤ n)
    (a_sh : Fin (n - 2) → ℕ) {h : ℕ} (hh : 0 < h) (r : Fin 3) (d : Fin n) :
    (triplingBlocks K hn3 a_sh h r).V d →ₗ[K] (triplingATgt K hn3 a_sh h).V d :=
  let u : Fin n := ⟨n - 2, by omega⟩
  let v : Fin n := ⟨n - 1, by omega⟩
  if hd : d.1 < n - 2 then triplingIncSh K hn3 a_sh h r d hd
  else if hdu : d = u then hdu ▸ triplingIncU K hn3 a_sh h r
  else
    have hdv : d = v := Fin.ext (by have := d.2; have h1 : d.1 ≠ n - 2 := fun heq => hdu (Fin.ext heq); dsimp [v]; omega)
    hdv ▸ triplingIncV K hn3 a_sh hh r

private lemma tripling_sh_bij (K : Type u) [Field K] {n : ℕ} (hn3 : 3 ≤ n)
    (a_sh : Fin (n - 2) → ℕ) {h : ℕ} (hh : 0 < h) (r : Fin 3) (d : Fin n) (hd : d.1 < n - 2) :
    Function.Bijective (triplingGAl K hn3 a_sh hh r d) := by
  dsimp only [triplingGAl]; rw [dif_pos hd]
  match r with
  | ⟨0, _⟩ =>
    constructor
    · intro x y heq; funext j
      have h1 := congrFun heq (Fin.cast (tripling_dim_sh_nat hn3 a_sh h 0 d hd).symm j)
      change x (Fin.cast _ (Fin.cast _ j)) = y (Fin.cast _ (Fin.cast _ j)) at h1
      rwa [Fin.cast_cast, Fin.cast_eq_self] at h1
    · intro y; refine ⟨fun j => y (Fin.cast (tripling_dim_sh_nat hn3 a_sh h 0 d hd).symm j), funext fun j => ?_⟩
      change y (Fin.cast _ (Fin.cast _ j)) = y j
      rw [Fin.cast_cast, Fin.cast_eq_self]
  | ⟨1, _⟩ =>
    constructor
    · intro x y heq; funext j
      have h1 := congrFun heq (Fin.cast (tripling_dim_sh_nat hn3 a_sh h 1 d hd).symm j)
      change x (Fin.cast _ (Fin.cast _ j)) = y (Fin.cast _ (Fin.cast _ j)) at h1
      rwa [Fin.cast_cast, Fin.cast_eq_self] at h1
    · intro y; refine ⟨fun j => y (Fin.cast (tripling_dim_sh_nat hn3 a_sh h 1 d hd).symm j), funext fun j => ?_⟩
      change y (Fin.cast _ (Fin.cast _ j)) = y j
      rw [Fin.cast_cast, Fin.cast_eq_self]
  | ⟨2, _⟩ =>
    constructor
    · intro x y heq; funext j
      have h1 := congrFun heq (Fin.cast (tripling_dim_sh_nat hn3 a_sh h 2 d hd).symm j)
      change x (Fin.cast _ (Fin.cast _ j)) = y (Fin.cast _ (Fin.cast _ j)) at h1
      rwa [Fin.cast_cast, Fin.cast_eq_self] at h1
    · intro y; refine ⟨fun j => y (Fin.cast (tripling_dim_sh_nat hn3 a_sh h 2 d hd).symm j), funext fun j => ?_⟩
      change y (Fin.cast _ (Fin.cast _ j)) = y j
      rw [Fin.cast_cast, Fin.cast_eq_self]

private lemma triplingIncU_0 (K : Type u) [Field K] {n : ℕ} (hn3 : 3 ≤ n)
    (a_sh : Fin (n - 2) → ℕ) (h : ℕ)
    (g : Fin (polyDims (triplingExtendLast a_sh h) ⟨n - 2, by omega⟩) → K)
    (x : Fin (polyDims (triplingExtendLast a_sh (3 * h + ∑ j : Fin (n - 2), (a_sh j - 1))) ⟨n - 2, by omega⟩)) :
    triplingIncU K hn3 a_sh h 0 g x =
      if hx : (Fin.cast (tripling_dim_3h_u hn3 a_sh h) x).1 < h then
        g (Fin.cast (tripling_dim_Ch_u hn3 a_sh h).symm ⟨(Fin.cast (tripling_dim_3h_u hn3 a_sh h) x).1, hx⟩)
      else 0 := rfl

private lemma triplingIncU_1 (K : Type u) [Field K] {n : ℕ} (hn3 : 3 ≤ n)
    (a_sh : Fin (n - 2) → ℕ) (h : ℕ)
    (g : Fin (middlePolyDims hn3 a_sh h ⟨n - 2, by omega⟩) → K)
    (x : Fin (polyDims (triplingExtendLast a_sh (3 * h + ∑ j : Fin (n - 2), (a_sh j - 1))) ⟨n - 2, by omega⟩)) :
    triplingIncU K hn3 a_sh h 1 g x =
      if hx : h ≤ (Fin.cast (tripling_dim_3h_u hn3 a_sh h) x).1 ∧
          (Fin.cast (tripling_dim_3h_u hn3 a_sh h) x).1 < 2 * h + ∑ j : Fin (n - 2), (a_sh j - 1) then
        g (Fin.cast (tripling_dim_Bh_u hn3 a_sh h).symm ⟨(Fin.cast (tripling_dim_3h_u hn3 a_sh h) x).1 - h, by omega⟩)
      else 0 := rfl

private lemma triplingIncU_2 (K : Type u) [Field K] {n : ℕ} (hn3 : 3 ≤ n)
    (a_sh : Fin (n - 2) → ℕ) (h : ℕ)
    (g : Fin (polyDims (triplingExtendLast a_sh h) ⟨n - 2, by omega⟩) → K)
    (x : Fin (polyDims (triplingExtendLast a_sh (3 * h + ∑ j : Fin (n - 2), (a_sh j - 1))) ⟨n - 2, by omega⟩)) :
    triplingIncU K hn3 a_sh h 2 g x =
      if hx : 2 * h + ∑ j : Fin (n - 2), (a_sh j - 1) ≤ (Fin.cast (tripling_dim_3h_u hn3 a_sh h) x).1 then
        g (Fin.cast (tripling_dim_Ch_u hn3 a_sh h).symm ⟨(Fin.cast (tripling_dim_3h_u hn3 a_sh h) x).1 -
          (2 * h + ∑ j : Fin (n - 2), (a_sh j - 1)), by have _hlt := (Fin.cast (tripling_dim_3h_u hn3 a_sh h) x).2; omega⟩)
      else 0 := rfl

private lemma triplingProjU_0 (K : Type u) [Field K] {n : ℕ} (hn3 : 3 ≤ n)
    (a_sh : Fin (n - 2) → ℕ) (h : ℕ)
    (g : (triplingATgt K hn3 a_sh h).V ⟨n - 2, by omega⟩)
    (j : Fin (polyDims (triplingExtendLast a_sh h) ⟨n - 2, by omega⟩)) :
    triplingProjU K hn3 a_sh h 0 g j =
      g (Fin.cast (tripling_dim_3h_u hn3 a_sh h).symm ⟨(Fin.cast (tripling_dim_Ch_u hn3 a_sh h) j).1, by
        have := (Fin.cast (tripling_dim_Ch_u hn3 a_sh h) j).2; omega⟩) := rfl

private lemma triplingProjU_1 (K : Type u) [Field K] {n : ℕ} (hn3 : 3 ≤ n)
    (a_sh : Fin (n - 2) → ℕ) (h : ℕ)
    (g : (triplingATgt K hn3 a_sh h).V ⟨n - 2, by omega⟩)
    (j : Fin (middlePolyDims hn3 a_sh h ⟨n - 2, by omega⟩)) :
    triplingProjU K hn3 a_sh h 1 g j =
      g (Fin.cast (tripling_dim_3h_u hn3 a_sh h).symm ⟨h + (Fin.cast (tripling_dim_Bh_u hn3 a_sh h) j).1, by
        have := (Fin.cast (tripling_dim_Bh_u hn3 a_sh h) j).2; omega⟩) := rfl

private lemma triplingProjU_2 (K : Type u) [Field K] {n : ℕ} (hn3 : 3 ≤ n)
    (a_sh : Fin (n - 2) → ℕ) (h : ℕ)
    (g : (triplingATgt K hn3 a_sh h).V ⟨n - 2, by omega⟩)
    (j : Fin (polyDims (triplingExtendLast a_sh h) ⟨n - 2, by omega⟩)) :
    triplingProjU K hn3 a_sh h 2 g j =
      g (Fin.cast (tripling_dim_3h_u hn3 a_sh h).symm
        ⟨(2 * h + ∑ j : Fin (n - 2), (a_sh j - 1)) + (Fin.cast (tripling_dim_Ch_u hn3 a_sh h) j).1, by
          have := (Fin.cast (tripling_dim_Ch_u hn3 a_sh h) j).2; omega⟩) := rfl

private lemma triplingIncV_0 (K : Type u) [Field K] {n : ℕ} (hn3 : 3 ≤ n)
    (a_sh : Fin (n - 2) → ℕ) {h : ℕ} (hh : 0 < h)
    (g : Fin (polyDims (triplingExtendLast a_sh h) ⟨n - 1, by omega⟩) → K)
    (x : Fin (polyDims (triplingExtendLast a_sh (3 * h + ∑ j : Fin (n - 2), (a_sh j - 1))) ⟨n - 1, by omega⟩)) :
    triplingIncV K hn3 a_sh hh 0 g x =
      if hx : (Fin.cast (tripling_dim_3h_v hn3 a_sh hh) x).1 < h + ∑ j : Fin (n - 2), (a_sh j - 1) then
        g (Fin.cast (tripling_dim_Ch_v hn3 a_sh hh).symm ⟨(Fin.cast (tripling_dim_3h_v hn3 a_sh hh) x).1, hx⟩)
      else 0 := rfl

private lemma triplingIncV_1 (K : Type u) [Field K] {n : ℕ} (hn3 : 3 ≤ n)
    (a_sh : Fin (n - 2) → ℕ) {h : ℕ} (hh : 0 < h)
    (g : Fin (middlePolyDims hn3 a_sh h ⟨n - 1, by omega⟩) → K)
    (x : Fin (polyDims (triplingExtendLast a_sh (3 * h + ∑ j : Fin (n - 2), (a_sh j - 1))) ⟨n - 1, by omega⟩)) :
    triplingIncV K hn3 a_sh hh 1 g x =
      if hx : h + ∑ j : Fin (n - 2), (a_sh j - 1) ≤ (Fin.cast (tripling_dim_3h_v hn3 a_sh hh) x).1 ∧
          (Fin.cast (tripling_dim_3h_v hn3 a_sh hh) x).1 < 2 * h + ∑ j : Fin (n - 2), (a_sh j - 1) then
        g (Fin.cast (tripling_dim_Bh_v hn3 a_sh h).symm
          ⟨(Fin.cast (tripling_dim_3h_v hn3 a_sh hh) x).1 - (h + ∑ j : Fin (n - 2), (a_sh j - 1)), by omega⟩)
      else 0 := rfl

private lemma triplingIncV_2 (K : Type u) [Field K] {n : ℕ} (hn3 : 3 ≤ n)
    (a_sh : Fin (n - 2) → ℕ) {h : ℕ} (hh : 0 < h)
    (g : Fin (polyDims (triplingExtendLast a_sh h) ⟨n - 1, by omega⟩) → K)
    (x : Fin (polyDims (triplingExtendLast a_sh (3 * h + ∑ j : Fin (n - 2), (a_sh j - 1))) ⟨n - 1, by omega⟩)) :
    triplingIncV K hn3 a_sh hh 2 g x =
      if hx : 2 * h + ∑ j : Fin (n - 2), (a_sh j - 1) ≤ (Fin.cast (tripling_dim_3h_v hn3 a_sh hh) x).1 then
        g (Fin.cast (tripling_dim_Ch_v hn3 a_sh hh).symm ⟨(Fin.cast (tripling_dim_3h_v hn3 a_sh hh) x).1 -
          (2 * h + ∑ j : Fin (n - 2), (a_sh j - 1)), by have _hlt := (Fin.cast (tripling_dim_3h_v hn3 a_sh hh) x).2; omega⟩)
      else 0 := rfl

private lemma triplingProjV_0 (K : Type u) [Field K] {n : ℕ} (hn3 : 3 ≤ n)
    (a_sh : Fin (n - 2) → ℕ) {h : ℕ} (hh : 0 < h)
    (g : (triplingATgt K hn3 a_sh h).V ⟨n - 1, by omega⟩)
    (j : Fin (polyDims (triplingExtendLast a_sh h) ⟨n - 1, by omega⟩)) :
    triplingProjV K hn3 a_sh hh 0 g j =
      g (Fin.cast (tripling_dim_3h_v hn3 a_sh hh).symm ⟨(Fin.cast (tripling_dim_Ch_v hn3 a_sh hh) j).1, by
        have := (Fin.cast (tripling_dim_Ch_v hn3 a_sh hh) j).2; omega⟩) := rfl

private lemma triplingProjV_1 (K : Type u) [Field K] {n : ℕ} (hn3 : 3 ≤ n)
    (a_sh : Fin (n - 2) → ℕ) {h : ℕ} (hh : 0 < h)
    (g : (triplingATgt K hn3 a_sh h).V ⟨n - 1, by omega⟩)
    (j : Fin (middlePolyDims hn3 a_sh h ⟨n - 1, by omega⟩)) :
    triplingProjV K hn3 a_sh hh 1 g j =
      g (Fin.cast (tripling_dim_3h_v hn3 a_sh hh).symm
        ⟨(h + ∑ j : Fin (n - 2), (a_sh j - 1)) + (Fin.cast (tripling_dim_Bh_v hn3 a_sh h) j).1, by
          have := (Fin.cast (tripling_dim_Bh_v hn3 a_sh h) j).2; omega⟩) := rfl

private lemma triplingProjV_2 (K : Type u) [Field K] {n : ℕ} (hn3 : 3 ≤ n)
    (a_sh : Fin (n - 2) → ℕ) {h : ℕ} (hh : 0 < h)
    (g : (triplingATgt K hn3 a_sh h).V ⟨n - 1, by omega⟩)
    (j : Fin (polyDims (triplingExtendLast a_sh h) ⟨n - 1, by omega⟩)) :
    triplingProjV K hn3 a_sh hh 2 g j =
      g (Fin.cast (tripling_dim_3h_v hn3 a_sh hh).symm
        ⟨(2 * h + ∑ j : Fin (n - 2), (a_sh j - 1)) + (Fin.cast (tripling_dim_Ch_v hn3 a_sh hh) j).1, by
          have := (Fin.cast (tripling_dim_Ch_v hn3 a_sh hh) j).2; omega⟩) := rfl

private lemma tripling_iSup_u (K : Type u) [Field K] {n : ℕ} (hn3 : 3 ≤ n)
    (a_sh : Fin (n - 2) → ℕ) {h : ℕ} (hh : 0 < h) :
    (∀ r : Fin 3, Function.Injective (triplingGAl K hn3 a_sh hh r ⟨n - 2, by omega⟩)) ∧
    iSupIndep (fun r : Fin 3 =>
      LinearMap.range (triplingGAl K hn3 a_sh hh r ⟨n - 2, by omega⟩)) := by
  let hCu := tripling_dim_Ch_u hn3 a_sh h
  let hBu := tripling_dim_Bh_u hn3 a_sh h
  refine GTCP35.iSupIndep_of_proj (fun r => triplingGAl K hn3 a_sh hh r ⟨n - 2, by omega⟩)
    (triplingProjU K hn3 a_sh h) fun r₁ r₂ x => ?_
  have hg_u : ∀ r : Fin 3, triplingGAl K hn3 a_sh hh r ⟨n - 2, by omega⟩ =
      triplingIncU K hn3 a_sh h r := fun r => by
    dsimp only [triplingGAl]; rw [dif_neg (by omega), dif_pos rfl]
  rw [hg_u r₁]
  fin_cases r₁ <;> fin_cases r₂
  · rw [dif_pos rfl]; funext j; erw [triplingProjU_0, triplingIncU_0]
    rw [dif_pos (by simp only [Fin.val_cast]; exact (Fin.cast hCu j).2)]
    congr 1
  · rw [dif_neg (by decide)]; funext j; erw [triplingProjU_1, triplingIncU_0]
    rw [dif_neg (by simp only [Fin.val_cast]; omega)]; rfl
  · rw [dif_neg (by decide)]; funext j; erw [triplingProjU_2, triplingIncU_0]
    rw [dif_neg (by simp only [Fin.val_cast]; omega)]; rfl
  · rw [dif_neg (by decide)]; funext j; erw [triplingProjU_0, triplingIncU_1]
    rw [dif_neg (by simp only [Fin.val_cast]; have := (Fin.cast hCu j).2; omega)]; rfl
  · rw [dif_pos rfl]; funext j; erw [triplingProjU_1, triplingIncU_1]
    rw [dif_pos (by simp only [Fin.val_cast]; have := (Fin.cast hBu j).2; omega)]
    congr 1; ext; simp only [Fin.val_cast]; omega
  · rw [dif_neg (by decide)]; funext j; erw [triplingProjU_2, triplingIncU_1]
    rw [dif_neg (by simp only [Fin.val_cast]; omega)]; rfl
  · rw [dif_neg (by decide)]; funext j; erw [triplingProjU_0, triplingIncU_2]
    rw [dif_neg (by simp only [Fin.val_cast]; have := (Fin.cast hCu j).2; omega)]; rfl
  · rw [dif_neg (by decide)]; funext j; erw [triplingProjU_1, triplingIncU_2]
    rw [dif_neg (by simp only [Fin.val_cast]; have := (Fin.cast hBu j).2; omega)]; rfl
  · rw [dif_pos rfl]; funext j; erw [triplingProjU_2, triplingIncU_2]
    rw [dif_pos (by simp only [Fin.val_cast]; omega)]
    congr 1; ext; simp only [Fin.val_cast]; omega

private lemma tripling_iSup_v (K : Type u) [Field K] {n : ℕ} (hn3 : 3 ≤ n)
    (a_sh : Fin (n - 2) → ℕ) {h : ℕ} (hh : 0 < h) :
    (∀ r : Fin 3, Function.Injective (triplingGAl K hn3 a_sh hh r ⟨n - 1, by omega⟩)) ∧
    iSupIndep (fun r : Fin 3 =>
      LinearMap.range (triplingGAl K hn3 a_sh hh r ⟨n - 1, by omega⟩)) := by
  let hCv := tripling_dim_Ch_v hn3 a_sh hh
  let hBv := tripling_dim_Bh_v hn3 a_sh h
  have huv : (⟨n - 2, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := fun heq => by
    simp only [Fin.mk.injEq] at heq; omega
  refine GTCP35.iSupIndep_of_proj (fun r => triplingGAl K hn3 a_sh hh r ⟨n - 1, by omega⟩)
    (triplingProjV K hn3 a_sh hh) fun r₁ r₂ x => ?_
  have hg_v : ∀ r : Fin 3, triplingGAl K hn3 a_sh hh r ⟨n - 1, by omega⟩ =
      triplingIncV K hn3 a_sh hh r := fun r => by
    dsimp only [triplingGAl]; rw [dif_neg (by omega), dif_neg huv.symm]
  rw [hg_v r₁]
  fin_cases r₁ <;> fin_cases r₂
  · rw [dif_pos rfl]; funext j; erw [triplingProjV_0, triplingIncV_0]
    rw [dif_pos (by simp only [Fin.val_cast]; exact (Fin.cast hCv j).2)]
    congr 1
  · rw [dif_neg (by decide)]; funext j; erw [triplingProjV_1, triplingIncV_0]
    rw [dif_neg (by simp only [Fin.val_cast]; omega)]; rfl
  · rw [dif_neg (by decide)]; funext j; erw [triplingProjV_2, triplingIncV_0]
    rw [dif_neg (by simp only [Fin.val_cast]; omega)]; rfl
  · rw [dif_neg (by decide)]; funext j; erw [triplingProjV_0, triplingIncV_1]
    rw [dif_neg (by simp only [Fin.val_cast]; have := (Fin.cast hCv j).2; omega)]; rfl
  · rw [dif_pos rfl]; funext j; erw [triplingProjV_1, triplingIncV_1]
    rw [dif_pos (by simp only [Fin.val_cast]; have := (Fin.cast hBv j).2; omega)]
    congr 1; ext; simp only [Fin.val_cast]; omega
  · rw [dif_neg (by decide)]; funext j; erw [triplingProjV_2, triplingIncV_1]
    rw [dif_neg (by simp only [Fin.val_cast]; omega)]; rfl
  · rw [dif_neg (by decide)]; funext j; erw [triplingProjV_0, triplingIncV_2]
    rw [dif_neg (by simp only [Fin.val_cast]; have := (Fin.cast hCv j).2; omega)]; rfl
  · rw [dif_neg (by decide)]; funext j; erw [triplingProjV_1, triplingIncV_2]
    rw [dif_neg (by simp only [Fin.val_cast]; have := (Fin.cast hBv j).2; omega)]; rfl
  · rw [dif_pos rfl]; funext j; erw [triplingProjV_2, triplingIncV_2]
    rw [dif_pos (by simp only [Fin.val_cast]; omega)]
    congr 1; ext; simp only [Fin.val_cast]; omega

private lemma lem_tripling_degeneration {K : Type u} [Field K] {n : ℕ} (hn3 : 3 ≤ n)
    (a_sh : Fin (n - 2) → ℕ) (_ha_sh : ∀ j, 0 < a_sh j) {h : ℕ} (hh : 0 < h) :
    let S_deg : ℕ := ∑ j : Fin (n - 2), (a_sh j - 1)
    let blocks := triplingBlocks K hn3 a_sh h
    ∃ A_tgt : TensorObj K n,
      IsAlignedPartialSum A_tgt blocks ∧
      Degenerates A_tgt (polyMulTensor K n (triplingExtendLast a_sh (3 * h + S_deg))) := by
  intro S_deg blocks
  let u : Fin n := ⟨n - 2, by omega⟩
  let v : Fin n := ⟨n - 1, by omega⟩
  have huv : u ≠ v := fun heq => by simp only [u, v, Fin.mk.injEq] at heq; omega
  let a_3h := triplingExtendLast a_sh (3 * h + S_deg)
  let A_tgt := triplingATgt K hn3 a_sh h
  have hdeg : Degenerates A_tgt (polyMulTensor K n a_3h) :=
    tripling_tgt_degenerates K hn3 a_sh hh
  let g_al := triplingGAl K hn3 a_sh hh
  have halign : IsAlignedPartialSum A_tgt blocks := by
    refine ⟨g_al, tripling_sh_bij K hn3 a_sh hh, ?_, ?_⟩
    · intro d hd
      rcases eq_or_lt_of_le hd with hdu_val | hdv_val
      · have hdu : d = u := Fin.ext (by dsimp [u]; omega)
        subst hdu
        exact tripling_iSup_u K hn3 a_sh hh
      · have hdv : d = v := Fin.ext (by have := d.2; dsimp [v]; omega)
        subst hdv
        exact tripling_iSup_v K hn3 a_sh hh
    · change (triplingATgt K hn3 a_sh h).t = _
      rw [Fin.sum_univ_three]
      have hterm0 : PiTensorProduct.map (g_al 0) (blocks 0).t =
          ∑ idx : (∀ d : Fin n, Fin (polyDims a_3h d)),
            if (idx u).1 < h ∧ (idx v).1 < h + S_deg then
              (if (idx v).1 = (idx u).1 + ∑ j : Fin (n - 2), (idx ⟨j.1, by omega⟩).1 then (1 : K) else 0) •
                tprod K (fun d => (Pi.single (idx d) (1 : K) : Fin (polyDims a_3h d) → K))
            else 0 := by
        refine tripling_term0 hn3 a_sh hh (g_al 0)
          (fun d hd g col => by dsimp only [g_al, triplingGAl]; rw [dif_pos hd]; rfl)
          (fun g col => by
            dsimp only [g_al, triplingGAl]; rw [dif_neg (by omega), dif_pos rfl]
            change (if hx : col.1 < h then g (Fin.cast _ ⟨col.1, hx⟩) else 0) = _
            rfl)
          (fun g col => by
            dsimp only [g_al, triplingGAl]; rw [dif_neg (by omega), dif_neg huv.symm]
            change (if hx : col.1 < h + S_deg then g (Fin.cast _ ⟨col.1, hx⟩) else 0) = _
            rfl)
      have hterm1 : PiTensorProduct.map (g_al 1) (blocks 1).t =
          ∑ idx : (∀ d : Fin n, Fin (polyDims a_3h d)),
            if (h ≤ (idx u).1 ∧ (idx u).1 < 2 * h + S_deg) ∧
               (h + S_deg ≤ (idx v).1 ∧ (idx v).1 < 2 * h + S_deg) then
              (if (idx v).1 = (idx u).1 + ∑ j : Fin (n - 2), (idx ⟨j.1, by omega⟩).1 then (1 : K) else 0) •
                tprod K (fun d => (Pi.single (idx d) (1 : K) : Fin (polyDims a_3h d) → K))
            else 0 := by
        refine tripling_term1 hn3 a_sh hh (g_al 1)
          (fun d hd g col => by dsimp only [g_al, triplingGAl]; rw [dif_pos hd]; rfl)
          (fun g col => by
            dsimp only [g_al, triplingGAl]; rw [dif_neg (by omega), dif_pos rfl]
            change (if hx : h ≤ col.1 ∧ col.1 < 2 * h + S_deg then g (Fin.cast _ ⟨col.1 - h, by omega⟩) else 0) = _
            rfl)
          (fun g col => by
            dsimp only [g_al, triplingGAl]; rw [dif_neg (by omega), dif_neg huv.symm]
            change (if hx : h + S_deg ≤ col.1 ∧ col.1 < 2 * h + S_deg then
              g (Fin.cast _ ⟨col.1 - (h + S_deg), by omega⟩) else 0) = _
            rfl)
      have hterm2 : PiTensorProduct.map (g_al 2) (blocks 2).t =
          ∑ idx : (∀ d : Fin n, Fin (polyDims a_3h d)),
            if 2 * h + S_deg ≤ (idx u).1 ∧ 2 * h + S_deg ≤ (idx v).1 then
              (if (idx v).1 = (idx u).1 + ∑ j : Fin (n - 2), (idx ⟨j.1, by omega⟩).1 then (1 : K) else 0) •
                tprod K (fun d => (Pi.single (idx d) (1 : K) : Fin (polyDims a_3h d) → K))
            else 0 := by
        refine tripling_term2 hn3 a_sh hh (g_al 2)
          (fun d hd g col => by dsimp only [g_al, triplingGAl]; rw [dif_pos hd]; rfl)
          (fun g col => by
            dsimp only [g_al, triplingGAl]; rw [dif_neg (by omega), dif_pos rfl]
            have h3u := tripling_dim_3h_u hn3 a_sh h
            change (if hx : 2 * h + S_deg ≤ col.1 then
              g (Fin.cast _ ⟨col.1 - (2 * h + S_deg), by
                have hlt := Nat.lt_of_lt_of_eq col.2 h3u; omega⟩) else 0) = _
            rfl)
          (fun g col => by
            dsimp only [g_al, triplingGAl]; rw [dif_neg (by omega), dif_neg huv.symm]
            have h3v := tripling_dim_3h_v hn3 a_sh hh
            change (if hx : 2 * h + S_deg ≤ col.1 then
              g (Fin.cast _ ⟨col.1 - (2 * h + S_deg), by
                have hlt := Nat.lt_of_lt_of_eq col.2 h3v; omega⟩) else 0) = _
            rfl)
      change _ = (PiTensorProduct.map (g_al 0) (blocks 0).t : PiTensorProduct K (fun d => Fin (polyDims a_3h d) → K)) +
          PiTensorProduct.map (g_al 1) (blocks 1).t + PiTensorProduct.map (g_al 2) (blocks 2).t
      rw [hterm0, hterm1, hterm2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun idx _ => (tripling_sum_eq hn3 a_sh hh idx).symm
  exact ⟨A_tgt, halign, hdeg⟩

theorem lem_tripling {K : Type u} [Field K] {n : ℕ} (hn : 1 < n) (hn3 : 3 ≤ n)
    (φ : Spec K n hn) :
    ∀ (j : Fin (n - 1)) (a : Fin (n - 1) → ℕ), (∀ i, 0 < a i) → ∀ h : ℕ, 0 < h →
      3 * profile φ (Function.update a j h) ≤
        profile φ (Function.update a j (3 * h + ∑ i ∈ Finset.univ.erase j, (a i - 1))) := by
  intro j a ha h hh
  obtain ⟨hpos_prof, hsym_prof, _, _⟩ := lem_profile_basic hn hn3 φ
  let j_last : Fin (n - 1) := ⟨n - 2, by omega⟩
  let σ : Equiv.Perm (Fin (n - 1)) := Equiv.swap j j_last
  let a_sh : Fin (n - 2) → ℕ := fun i => a (σ ⟨i.1, by omega⟩)
  have ha_sh : ∀ i, 0 < a_sh i := fun i => ha _
  set S_deg : ℕ := ∑ i : Fin (n - 2), (a_sh i - 1)
  have hext : ∀ x : ℕ, 0 < x → ∀ k, 0 < triplingExtendLast a_sh x k := fun x hx k => by
    dsimp [triplingExtendLast]; split_ifs with hk
    · exact ha_sh ⟨k.1, hk⟩
    · exact hx
  have hupd_eq : ∀ x : ℕ, triplingExtendLast a_sh x = (Function.update a j x) ∘ σ := fun x => by
    funext k
    dsimp [triplingExtendLast, a_sh, Function.comp_apply]
    split_ifs with hk
    · have hk_ne : k ≠ j_last := fun h' => by
        have hv := congrArg Fin.val h'; dsimp [j_last] at hv; omega
      have hσk_ne : σ k ≠ j :=
        fun h' => hk_ne (σ.injective (h'.trans (Equiv.swap_apply_right j j_last).symm))
      rw [Function.update_of_ne hσk_ne]
    · have hk_eq : k = j_last := Fin.ext (by have := k.2; dsimp [j_last]; omega)
      subst hk_eq
      dsimp [σ]
      rw [Equiv.swap_apply_right, Function.update_self]
  have hS_eq : S_deg = ∑ i ∈ Finset.univ.erase j, (a i - 1) := by
    dsimp [S_deg, a_sh]
    let shIn : Fin (n - 2) ↪ Fin (n - 1) := ⟨fun i => σ ⟨i.1, by omega⟩,
      fun i₁ i₂ h' => Fin.ext (by simpa using congrArg Fin.val (σ.injective h'))⟩
    have hmap_eq : Finset.univ.map shIn = Finset.univ.erase j := by
      ext x
      simp only [Finset.mem_map, Finset.mem_univ, true_and, shIn, Finset.mem_erase]
      constructor
      · rintro ⟨i, rfl⟩
        refine ⟨fun heq => ?_, trivial⟩
        have h1 := σ.injective (heq.trans (Equiv.swap_apply_right j j_last).symm)
        have hv := congrArg Fin.val h1; dsimp [j_last] at hv; omega
      · rintro ⟨hx_ne, _⟩
        have hσx_ne : σ.symm x ≠ j_last := by
          intro h1
          have h2 := congrArg σ h1
          rw [σ.apply_symm_apply] at h2
          dsimp [σ] at h2
          rw [Equiv.swap_apply_right] at h2
          exact hx_ne h2
        have hlt : (σ.symm x).1 < n - 2 := by
          have := (σ.symm x).2
          have hne_v : (σ.symm x).1 ≠ n - 2 := fun h' => hσx_ne (Fin.ext h')
          omega
        refine ⟨⟨(σ.symm x).1, hlt⟩, ?_⟩
        change σ ⟨(σ.symm x).1, by omega⟩ = x
        have hcast : (⟨(σ.symm x).1, by omega⟩ : Fin (n - 1)) = σ.symm x := Fin.ext rfl
        rw [hcast, σ.apply_symm_apply]
    rw [← hmap_eq, Finset.sum_map]
    rfl
  obtain ⟨A_tgt, halign_A, hdeg⟩ := lem_tripling_degeneration (K := K) hn3 a_sh ha_sh hh
  let u : Fin n := ⟨n - 2, by omega⟩
  let v : Fin n := ⟨n - 1, by omega⟩
  have huv : u ≠ v := fun h' => by
    have := congrArg Fin.val h'; dsimp [u, v] at this; omega
  let C_h := polyMulTensor K n (triplingExtendLast a_sh h)
  let B_h := middlePolyBlockObj K hn3 a_sh h
  let blocks : Fin 3 → TensorObj K n := ![C_h, B_h, C_h]
  have hblocks_nz : ∀ i : Fin 3, (blocks i).t ≠ 0 := fun i => by
    fin_cases i
    · exact polyMulTensor_ne_zero hn _ (hext h hh)
    · exact middlePolyBlockObj_ne_zero hn3 a_sh ha_sh hh
    · exact polyMulTensor_ne_zero hn _ (hext h hh)
  let θ : Fin 3 → ℝ := fun _ => (1 / 3 : ℝ)
  have hθ_nn : ∀ i : Fin 3, 0 ≤ θ i := fun _ => by norm_num
  have hθ_sum : ∑ i : Fin 3, θ i = 1 := by simp only [θ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
  have hB_iso := middlePolyBlockObj_isomorphic (K := K) hn3 a_sh hh
  have hper_π : ∀ π : Equiv.Perm (Fin n),
      (3 : ℝ) ^ specWeight (permuteSpectralPoint φ π) u v *
        (permuteSpectralPoint φ π (TensorQ.toQ C_h)) ^ (2 / 3 : ℝ) *
        (permuteSpectralPoint φ (π * Equiv.swap u v) (TensorQ.toQ C_h)) ^ (1 / 3 : ℝ) ≤
      permuteSpectralPoint φ π (TensorQ.toQ (polyMulTensor K n (triplingExtendLast a_sh (3 * h + S_deg)))) := fun π => by
    have hent := GTCP35.corollary_3_5 hn (by omega : 1 ≤ 3) A_tgt blocks halign_A hblocks_nz
      (permuteSpectralPoint φ π) θ hθ_nn hθ_sum
    have hent_sum : ∑ i : Fin 3, Real.negMulLog (θ i) = Real.log 3 := by
      rw [Fin.sum_univ_three]
      dsimp [θ, Real.negMulLog]
      rw [Real.log_div one_ne_zero (by norm_num : (3 : ℝ) ≠ 0), Real.log_one, zero_sub]
      ring
    have hexp3 : Real.exp (specWeight (permuteSpectralPoint φ π) u v * ∑ i : Fin 3, Real.negMulLog (θ i)) =
        (3 : ℝ) ^ specWeight (permuteSpectralPoint φ π) u v := by
      rw [hent_sum, mul_comm, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3)]
    have hB_val : permuteSpectralPoint φ π (TensorQ.toQ B_h) =
        permuteSpectralPoint φ (π * Equiv.swap u v) (TensorQ.toQ C_h) := by
      have hisoQ : TensorQ.toQ B_h = TensorQ.toQ (TensorObj.permObj (Equiv.swap u v) C_h) :=
        Quotient.sound hB_iso
      rw [hisoQ, permuteSpectralPoint_toQ, permuteSpectralPoint_toQ]
      congr 1
      exact Quotient.sound (permObj_comp_iso π (Equiv.swap u v) C_h)
    have hprod3 : ∏ r : Fin 3, (permuteSpectralPoint φ π (TensorQ.toQ (blocks r))) ^ θ r =
        (permuteSpectralPoint φ π (TensorQ.toQ C_h)) ^ (2 / 3 : ℝ) *
        (permuteSpectralPoint φ (π * Equiv.swap u v) (TensorQ.toQ C_h)) ^ (1 / 3 : ℝ) := by
      rw [Fin.prod_univ_three]
      dsimp [blocks, θ]
      rw [hB_val]
      have hCh_nn : 0 ≤ permuteSpectralPoint φ π (TensorQ.toQ C_h) :=
        MME.AsymptoticSpectrumPoint.nonneg _ _
      by_cases h0 : permuteSpectralPoint φ π (TensorQ.toQ C_h) = 0
      · rw [h0, Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0),
          Real.zero_rpow (by norm_num : (2 / 3 : ℝ) ≠ 0)]
        ring
      · have hCh_pos : 0 < permuteSpectralPoint φ π (TensorQ.toQ C_h) :=
          lt_of_le_of_ne hCh_nn (Ne.symm h0)
        calc (permuteSpectralPoint φ π (TensorQ.toQ C_h)) ^ (1 / 3 : ℝ) *
              (permuteSpectralPoint φ (π * Equiv.swap u v) (TensorQ.toQ C_h)) ^ (1 / 3 : ℝ) *
              (permuteSpectralPoint φ π (TensorQ.toQ C_h)) ^ (1 / 3 : ℝ)
            = ((permuteSpectralPoint φ π (TensorQ.toQ C_h)) ^ (1 / 3 : ℝ) *
                (permuteSpectralPoint φ π (TensorQ.toQ C_h)) ^ (1 / 3 : ℝ)) *
                (permuteSpectralPoint φ (π * Equiv.swap u v) (TensorQ.toQ C_h)) ^ (1 / 3 : ℝ) := by ring
          _ = (permuteSpectralPoint φ π (TensorQ.toQ C_h)) ^ (2 / 3 : ℝ) *
                (permuteSpectralPoint φ (π * Equiv.swap u v) (TensorQ.toQ C_h)) ^ (1 / 3 : ℝ) := by
              rw [← Real.rpow_add hCh_pos]; norm_num
    rw [hexp3, hprod3, ← mul_assoc] at hent
    exact hent.trans (GTCP34Sol.degenerates_spec_le hn hdeg (permuteSpectralPoint φ π))
  have ht_pos : 0 < tPhi φ := tPhi_pos hn hn3 φ
  have hnf_pos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  set inv_nt : ℝ := 1 / ((n.factorial : ℝ) * tPhi φ)
  have hinv_pos : 0 < inv_nt := one_div_pos.mpr (mul_pos hnf_pos ht_pos)
  have hprod_le :
      (∏ π : Equiv.Perm (Fin n),
        (3 : ℝ) ^ specWeight (permuteSpectralPoint φ π) u v *
          (permuteSpectralPoint φ π (TensorQ.toQ C_h)) ^ (2 / 3 : ℝ) *
          (permuteSpectralPoint φ (π * Equiv.swap u v) (TensorQ.toQ C_h)) ^ (1 / 3 : ℝ)) ^ inv_nt ≤
      profile φ (triplingExtendLast a_sh (3 * h + S_deg)) := by
    change _ ≤ (∏ π : Equiv.Perm (Fin n),
        φ (TensorQ.toQ (TensorObj.permObj π (polyMulTensor K n (triplingExtendLast a_sh (3 * h + S_deg)))))) ^ inv_nt
    have hrhs_rew : ∀ π : Equiv.Perm (Fin n),
        φ (TensorQ.toQ (TensorObj.permObj π (polyMulTensor K n (triplingExtendLast a_sh (3 * h + S_deg))))) =
        permuteSpectralPoint φ π (TensorQ.toQ (polyMulTensor K n (triplingExtendLast a_sh (3 * h + S_deg)))) :=
      fun π => (permuteSpectralPoint_toQ φ π _).symm
    simp_rw [hrhs_rew]
    refine Real.rpow_le_rpow (Finset.prod_nonneg fun π _ => ?_)
      (Finset.prod_le_prod (fun π _ => ?_) (fun π _ => hper_π π)) hinv_pos.le
    · exact mul_nonneg (mul_nonneg (by positivity)
        (Real.rpow_nonneg (MME.AsymptoticSpectrumPoint.nonneg _ _) _))
        (Real.rpow_nonneg (MME.AsymptoticSpectrumPoint.nonneg _ _) _)
    · exact mul_nonneg (mul_nonneg (by positivity)
        (Real.rpow_nonneg (MME.AsymptoticSpectrumPoint.nonneg _ _) _))
        (Real.rpow_nonneg (MME.AsymptoticSpectrumPoint.nonneg _ _) _)
  have hprod_swap :
      (∏ π : Equiv.Perm (Fin n),
        permuteSpectralPoint φ (π * Equiv.swap u v) (TensorQ.toQ C_h)) =
      ∏ π : Equiv.Perm (Fin n), permuteSpectralPoint φ π (TensorQ.toQ C_h) :=
    Fintype.prod_equiv (Equiv.mulRight (Equiv.swap u v))
      (fun π => permuteSpectralPoint φ (π * Equiv.swap u v) (TensorQ.toQ C_h))
      (fun π => permuteSpectralPoint φ π (TensorQ.toQ C_h)) fun _ => rfl
  have hLHS_eq :
      (∏ π : Equiv.Perm (Fin n),
        (3 : ℝ) ^ specWeight (permuteSpectralPoint φ π) u v *
          (permuteSpectralPoint φ π (TensorQ.toQ C_h)) ^ (2 / 3 : ℝ) *
          (permuteSpectralPoint φ (π * Equiv.swap u v) (TensorQ.toQ C_h)) ^ (1 / 3 : ℝ)) ^ inv_nt =
      3 * profile φ (triplingExtendLast a_sh h) := by
    set P_prod := ∏ π : Equiv.Perm (Fin n), permuteSpectralPoint φ π (TensorQ.toQ C_h)
    have hP_pos : 0 < P_prod := Finset.prod_pos fun π _ => by
      have hge := spec_apply_ge_one_of_t_ne_zero (K := K) hn φ (TensorObj.permObj π C_h) (fun h0 => by
        apply polyMulTensor_ne_zero (K := K) hn _ (hext h hh)
        have hre := congrArg (PiTensorProduct.reindex K C_h.V π).symm h0
        simpa using hre)
      rw [← permuteSpectralPoint_toQ] at hge
      linarith
    have hrpow_nn : ∀ t : ℝ, ∀ f : Equiv.Perm (Fin n) → ℝ, (∀ π, 0 ≤ f π) →
        0 ≤ ∏ π : Equiv.Perm (Fin n), (f π) ^ t :=
      fun t f hf => Finset.prod_nonneg fun π _ => Real.rpow_nonneg (hf π) t
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Real.finsetProd_rpow Finset.univ _
        (fun π _ => MME.AsymptoticSpectrumPoint.nonneg _ _) _,
      Real.finsetProd_rpow Finset.univ _
        (fun π _ => MME.AsymptoticSpectrumPoint.nonneg _ _) _,
      hprod_swap]
    change ((∏ π : Equiv.Perm (Fin n), (3 : ℝ) ^ specWeight (permuteSpectralPoint φ π) u v) *
        P_prod ^ (2 / 3 : ℝ) * P_prod ^ (1 / 3 : ℝ)) ^ inv_nt = _
    have hcomb : P_prod ^ (2 / 3 : ℝ) * P_prod ^ (1 / 3 : ℝ) = P_prod := by
      rw [← Real.rpow_add hP_pos]; norm_num
    rw [mul_assoc, hcomb, ← Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 3),
      sum_perm_specWeight hn hn3 φ huv,
      Real.mul_rpow (by positivity) hP_pos.le,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3),
      mul_one_div_cancel (mul_pos hnf_pos ht_pos).ne', Real.rpow_one]
    congr 1
  rw [hLHS_eq] at hprod_le
  have hsym_x : ∀ x : ℕ, 0 < x →
      profile φ (triplingExtendLast a_sh x) = profile φ (Function.update a j x) := fun x hx => by
    rw [hupd_eq x]
    exact hsym_prof σ (Function.update a j x) fun k => by
      by_cases hk : k = j
      · subst hk; rw [Function.update_self]; exact hx
      · rw [Function.update_of_ne hk]; exact ha k
  rw [hsym_x h hh, hsym_x (3 * h + S_deg) (by omega), hS_eq] at hprod_le
  exact hprod_le

end GTCP48


namespace GTCP410

open MME GraphTensorCP

/-! ### 1. Diagonal Growth (`lem_diagonal_growth`) -/

lemma choose_two_mul_two (n : ℕ) : n.choose 2 * 2 = n * (n - 1) := by
  rw [Nat.choose_two_right]
  rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
  · have hdvd : 2 ∣ n * (n - 1) := dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h0) _
    exact Nat.div_mul_cancel hdvd
  · have hn1 : (n - 1) % 2 = 0 := by omega
    have hdvd : 2 ∣ n * (n - 1) := dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero hn1) _
    exact Nat.div_mul_cancel hdvd

private lemma lem_diagonal_bern {n a : ℕ} (hn3 : 3 ≤ n) (ha : 1 ≤ a) :
    (((a + 1 : ℕ) : ℝ) / (a : ℝ)) ^ (2 * ((n - 1 : ℕ) : ℝ) / (n : ℝ)) ≤
      (1 + 2 / ((n : ℝ) * (a : ℝ))) ^ (n - 1) := by
  have hnR_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have haR_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  set x : ℝ := 2 / ((n : ℝ) * (a : ℝ))
  have hx_pos : 0 < x := div_pos zero_lt_two (mul_pos hnR_pos haR_pos)
  have hpow_n : (((a + 1 : ℕ) : ℝ) / (a : ℝ)) ^ 2 ≤ (1 + x) ^ n := by
    have hbinom := add_pow x 1 n
    have hsub : ({0, 1, 2} : Finset ℕ) ⊆ Finset.range (n + 1) := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rw [Finset.mem_range]
      rcases hk with rfl | rfl | rfl <;> omega
    have hge3 := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun k => x ^ k * (1 : ℝ) ^ (n - k) * (n.choose k : ℝ))
      hsub fun k _ _ => mul_nonneg (mul_nonneg (pow_nonneg hx_pos.le _) (pow_nonneg zero_le_one _)) (Nat.cast_nonneg _)
    rw [← hbinom, add_comm x 1, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton] at hge3
    simp only [pow_zero, one_pow, Nat.choose_zero_right, Nat.cast_one, mul_one, pow_one,
      Nat.choose_one_right] at hge3
    have hch2 : x ^ 2 * (n.choose 2 : ℝ) = (2 * ((n - 1 : ℕ) : ℝ) / (n : ℝ)) / (a : ℝ) ^ 2 := by
      have hR2 : (n.choose 2 : ℝ) * 2 = (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by
        exact_mod_cast choose_two_mul_two n
      dsimp [x]
      field_simp [hnR_pos.ne', haR_pos.ne']
      linarith only [hR2]
    have hnx : x * (n : ℝ) = 2 / (a : ℝ) := by
      dsimp [x]; field_simp [hnR_pos.ne', haR_pos.ne']
    rw [hnx, hch2] at hge3
    have hge_one : 1 ≤ 2 * ((n - 1 : ℕ) : ℝ) / (n : ℝ) := by
      rw [one_le_div hnR_pos]
      have : n ≤ 2 * (n - 1) := by omega
      exact_mod_cast this
    have h1a2 : 1 / (a : ℝ) ^ 2 ≤ (2 * ((n - 1 : ℕ) : ℝ) / (n : ℝ)) / (a : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right hge_one (sq_nonneg _)
    have hexpand : (((a + 1 : ℕ) : ℝ) / (a : ℝ)) ^ 2 =
        1 + 2 / (a : ℝ) + 1 / (a : ℝ) ^ 2 := by
      push_cast; field_simp [haR_pos.ne']; ring
    linarith only [hge3, h1a2, hexpand]
  have ha1_div_nn : (0 : ℝ) ≤ ((a + 1 : ℕ) : ℝ) / (a : ℝ) := div_nonneg (Nat.cast_nonneg _) haR_pos.le
  have hpow_nm1 : ((((a + 1 : ℕ) : ℝ) / (a : ℝ)) ^ 2) ^ (n - 1) ≤ ((1 + x) ^ n) ^ (n - 1) :=
    pow_le_pow_left₀ (sq_nonneg _) hpow_n (n - 1)
  have hrpow := Real.rpow_le_rpow (pow_nonneg (sq_nonneg _) _) hpow_nm1 (inv_nonneg.mpr hnR_pos.le)
  have hrpow' : ((((a + 1 : ℕ) : ℝ) / (a : ℝ)) ^ (2 * (n - 1))) ^ (n : ℝ)⁻¹ ≤
      (((1 + x) ^ (n - 1)) ^ n) ^ (n : ℝ)⁻¹ := by
    have h1 : ((((a + 1 : ℕ) : ℝ) / (a : ℝ)) ^ 2) ^ (n - 1) =
        (((a + 1 : ℕ) : ℝ) / (a : ℝ)) ^ (2 * (n - 1)) := (pow_mul _ 2 (n - 1)).symm
    have h2 : ((1 + x) ^ n) ^ (n - 1) = ((1 + x) ^ (n - 1)) ^ n := by
      rw [← pow_mul, ← pow_mul, mul_comm]
    rwa [h1, h2] at hrpow
  rw [Real.pow_rpow_inv_natCast (pow_nonneg (add_nonneg zero_le_one hx_pos.le) _) (by omega),
    ← Real.rpow_natCast, ← Real.rpow_mul ha1_div_nn] at hrpow'
  convert hrpow' using 2
  push_cast; ring

lemma lem_diagonal_growth {n : ℕ} (hn3 : 3 ≤ n)
    (F_prof : (Fin (n - 1) → ℕ) → ℝ)
    (hpos : ∀ a : Fin (n - 1) → ℕ, (∀ j, 0 < a j) → 0 < F_prof a)
    (_hsym : ∀ (a : Fin (n - 1) → ℕ) (σ : Equiv.Perm (Fin (n - 1))),
      (∀ j, 0 < a j) → F_prof (a ∘ σ) = F_prof a)
    (hone : F_prof (fun _ => 1) = 1)
    (hconc : ∀ (a : Fin (n - 1) → ℕ) (j : Fin (n - 1)),
      (∀ k, 0 < a k) → 2 ≤ a j →
      F_prof (Function.update a j (a j + 1)) + F_prof (Function.update a j (a j - 1)) ≤
        2 * F_prof a)
    (htrip : ∀ (a : Fin (n - 1) → ℕ) (j : Fin (n - 1)),
      (∀ k, 0 < a k) →
      3 * F_prof a ≤
        F_prof (Function.update a j (3 * a j + ∑ k ∈ Finset.univ.erase j, (a k - 1)))) :
    ∀ {a : ℕ}, 0 < a →
      (a : ℝ) ^ (2 * ((n - 1 : ℕ) : ℝ) / (n : ℝ)) ≤ F_prof (fun _ => a) := by
  have hnR_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdiag_step : ∀ a : ℕ, 1 ≤ a →
      (1 + 2 / ((n : ℝ) * (a : ℝ))) ^ (n - 1) * F_prof (fun _ => a) ≤
        F_prof (fun _ => a + 1) := by
    intro a ha
    let stepVec : ℕ → Fin (n - 1) → ℕ := fun t k => if k.1 < t then a + 1 else a
    have hstep_pos : ∀ t k, 0 < stepVec t k := fun t k => by dsimp [stepVec]; split_ifs <;> omega
    have hstep_0 : stepVec 0 = (fun _ => a) := by funext k; simp only [stepVec, Nat.not_lt_zero, ↓reduceIte]
    have hstep_end : stepVec (n - 1) = (fun _ => a + 1) := by funext k; simp only [stepVec, k.2, ↓reduceIte]
    have hcoord_step : ∀ j : Fin (n - 1),
        (1 + 2 / ((n : ℝ) * (a : ℝ))) * F_prof (stepVec j.1) ≤ F_prof (stepVec (j.1 + 1)) := by
      intro j
      let f : ℕ → ℝ := fun b => F_prof (Function.update (stepVec j.1) j b)
      have hf_a : f a = F_prof (stepVec j.1) := by
        dsimp [f]; congr 1; funext k
        by_cases hk : k = j
        · subst hk; simp only [Function.update_self, stepVec, lt_self_iff_false, ↓reduceIte]
        · simp only [Function.update_of_ne hk]
      have hf_a1 : f (a + 1) = F_prof (stepVec (j.1 + 1)) := by
        dsimp [f]; congr 1; funext k
        by_cases hk : k = j
        · subst hk; simp only [Function.update_self, stepVec, Nat.lt_succ_self, ↓reduceIte]
        · simp only [Function.update_of_ne hk, stepVec]
          have hiff : (k.1 < j.1) ↔ (k.1 < j.1 + 1) := by
            have hne_v : k.1 ≠ j.1 := Fin.val_ne_of_ne hk
            omega
          by_cases hlt : k.1 < j.1
          · rw [if_pos hlt, if_pos (hiff.mp hlt)]
          · rw [if_neg hlt, if_neg (mt hiff.mpr hlt)]
      have hf_diff_anti : ∀ h : ℕ, 2 ≤ h → f (h + 1) - f h ≤ f h - f (h - 1) := by
        intro h hh2
        let base := Function.update (stepVec j.1) j h
        have hbase_pos : ∀ k, 0 < base k := fun k => by
          by_cases hk : k = j
          · subst hk; simp only [base, Function.update_self]; omega
          · simp only [base, Function.update_of_ne hk]; exact hstep_pos _ _
        have hbj : 2 ≤ base j := by simp only [base, Function.update_self, hh2]
        have hc := hconc base j hbase_pos hbj
        have hu1 : Function.update base j (base j + 1) =
            Function.update (stepVec j.1) j (h + 1) := by
          simp only [base, Function.update_self, Function.update_idem]
        have hu2 : Function.update base j (base j - 1) =
            Function.update (stepVec j.1) j (h - 1) := by
          simp only [base, Function.update_self, Function.update_idem]
        rw [hu1, hu2] at hc
        dsimp [f]
        linarith only [hc]
      have hf_step_le : ∀ m : ℕ, f (a + m + 1) - f (a + m) ≤ f (a + 1) - f a := by
        intro m
        induction m with
        | zero => simp only [add_zero, le_refl]
        | succ m ih =>
          have hanti := hf_diff_anti (a + m + 1) (by omega)
          have hsub : a + m + 1 - 1 = a + m := by omega
          rw [hsub] at hanti
          have hadd : a + (m + 1) + 1 = a + m + 1 + 1 := by omega
          have hadd2 : a + (m + 1) = a + m + 1 := by omega
          rw [hadd, hadd2]
          linarith only [hanti, ih]
      have hf_tele : ∀ M : ℕ, f (a + M) - f a ≤ (M : ℝ) * (f (a + 1) - f a) := by
        intro M
        induction M with
        | zero => simp only [add_zero, sub_self, Nat.cast_zero, zero_mul, le_refl]
        | succ M ih =>
          have h1 := hf_step_le M
          rw [← Nat.add_assoc]
          push_cast
          linarith only [h1, ih]
      set S_j : ℕ := ∑ k ∈ Finset.univ.erase j, (stepVec j.1 k - 1)
      have hSj_le : S_j ≤ (n - 2) * a := by
        have hle_each : ∀ k ∈ Finset.univ.erase j, stepVec j.1 k - 1 ≤ a := by
          intro k _; dsimp [stepVec]; split_ifs <;> omega
        calc S_j ≤ ∑ _k ∈ Finset.univ.erase j, a := Finset.sum_le_sum hle_each
          _ = (n - 2) * a := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j),
              Finset.card_univ, Fintype.card_fin, smul_eq_mul]
            have : n - 1 - 1 = n - 2 := by omega
            rw [this]
      have htr := htrip (stepVec j.1) j (hstep_pos j.1)
      have hsj_eq : stepVec j.1 j = a := by simp only [stepVec, lt_self_iff_false, ↓reduceIte]
      rw [hsj_eq] at htr
      change 3 * F_prof (stepVec j.1) ≤ f (3 * a + S_j) at htr
      have h3a_eq : 3 * a + S_j = a + (2 * a + S_j) := by omega
      have htele := hf_tele (2 * a + S_j)
      rw [← h3a_eq, hf_a, hf_a1] at htele
      have h2f_le : 2 * F_prof (stepVec j.1) ≤ ((2 * a + S_j : ℕ) : ℝ) *
          (F_prof (stepVec (j.1 + 1)) - F_prof (stepVec j.1)) := by linarith only [htr, htele]
      have hdiff_nn : 0 ≤ F_prof (stepVec (j.1 + 1)) - F_prof (stepVec j.1) := by
        have hpos_f := hpos (stepVec j.1) (hstep_pos j.1)
        have hpos_M : (0 : ℝ) < ((2 * a + S_j : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 0 < 2 * a + S_j)
        by_contra hneg
        push Not at hneg
        have : ((2 * a + S_j : ℕ) : ℝ) * (F_prof (stepVec (j.1 + 1)) - F_prof (stepVec j.1)) < 0 :=
          mul_neg_of_pos_of_neg hpos_M hneg
        linarith only [h2f_le, this, hpos_f]
      have hlen_le : ((2 * a + S_j : ℕ) : ℝ) ≤ (n : ℝ) * (a : ℝ) := by
        have hnat : 2 * a + S_j ≤ n * a := by
          have : 2 * a + (n - 2) * a = n * a := by
            have hn2 : 2 + (n - 2) = n := by omega
            calc 2 * a + (n - 2) * a = (2 + (n - 2)) * a := (add_mul _ _ _).symm
              _ = n * a := by rw [hn2]
          omega
        exact_mod_cast hnat
      have h2f_na : 2 * F_prof (stepVec j.1) ≤ ((n : ℝ) * (a : ℝ)) *
          (F_prof (stepVec (j.1 + 1)) - F_prof (stepVec j.1)) :=
        h2f_le.trans (mul_le_mul_of_nonneg_right hlen_le hdiff_nn)
      have hna_pos : 0 < (n : ℝ) * (a : ℝ) := mul_pos hnR_pos (by exact_mod_cast ha)
      have hdiv_step : 2 * F_prof (stepVec j.1) / ((n : ℝ) * (a : ℝ)) ≤
          F_prof (stepVec (j.1 + 1)) - F_prof (stepVec j.1) :=
        (div_le_iff₀ hna_pos).mpr (by linarith only [h2f_na])
      rw [add_mul, one_mul, div_mul_eq_mul_div]
      linarith only [hdiv_step]
    have hiter : ∀ t ≤ n - 1,
        (1 + 2 / ((n : ℝ) * (a : ℝ))) ^ t * F_prof (stepVec 0) ≤ F_prof (stepVec t) := by
      intro t ht
      induction t with
      | zero => simp only [pow_zero, one_mul, le_refl]
      | succ t ih =>
        have h1 := ih (by omega)
        have h2 := hcoord_step ⟨t, ht⟩
        rw [pow_succ', mul_assoc]
        exact (mul_le_mul_of_nonneg_left h1 (add_nonneg zero_le_one (div_nonneg zero_le_two (mul_nonneg hnR_pos.le (Nat.cast_nonneg _))))).trans h2
    have hfinal := hiter (n - 1) le_rfl
    rwa [hstep_0, hstep_end] at hfinal
  have hbern : ∀ a : ℕ, 1 ≤ a → (((a + 1 : ℕ) : ℝ) / (a : ℝ)) ^ (2 * ((n - 1 : ℕ) : ℝ) / (n : ℝ)) ≤ (1 + 2 / ((n : ℝ) * (a : ℝ))) ^ (n - 1) := fun a ha => lem_diagonal_bern hn3 ha
  intro A hA
  induction A, hA using Nat.le_induction with
  | base => simp only [Nat.cast_one, Real.one_rpow, hone, le_refl]
  | succ a ha ih =>
    set α : ℝ := 2 * ((n - 1 : ℕ) : ℝ) / (n : ℝ)
    have h1 := hbern a ha
    have h2 := hdiag_step a ha
    have haR_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
    calc ((a + 1 : ℕ) : ℝ) ^ α
        = (((a + 1 : ℕ) : ℝ) / (a : ℝ)) ^ α * (a : ℝ) ^ α := by
          rw [← Real.mul_rpow (div_nonneg (Nat.cast_nonneg _) haR_pos.le) haR_pos.le,
            div_mul_cancel₀ _ haR_pos.ne']
      _ ≤ (1 + 2 / ((n : ℝ) * (a : ℝ))) ^ (n - 1) * F_prof (fun _ => a) :=
          mul_le_mul h1 ih (Real.rpow_nonneg haR_pos.le _)
            (pow_nonneg (add_nonneg zero_le_one (div_nonneg zero_le_two (mul_nonneg hnR_pos.le haR_pos.le))) _)
      _ ≤ F_prof (fun _ => a + 1) := h2

/-! ### 2. Lower Bound on `tensorAsymptoticRank (wt K (graphDim ⊤ 2))` via Flattening -/

end GTCP410

open PiTensorProduct TensorProduct BigOperators Filter

namespace GTCP5Base

open MME GraphTensorCP

/-! ### 1. General Weighted Graph Tensor Flattening Lower Bound -/

private lemma flatteningRank_oneObj' {K : Type u} [Field K] {d : ℕ} (σ : Split (Fin d)) :
    flatteningRank σ (TensorObj.oneObj (K := K) (d := d)) = 1 := by
  have heq : (TensorObj.diagObj K d 1).Restrict TensorObj.oneObj ∧
      (TensorObj.oneObj (K := K) (d := d)).Restrict (TensorObj.diagObj K d 1) := by
    constructor
    · let g₁ : ∀ _ : Fin d, K →ₗ[K] (Fin 1 → K) := fun _ =>
        { toFun := fun c _ => c, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      refine ⟨g₁, ?_⟩
      have ht : PiTensorProduct.map g₁ (tprod K fun _ => (1 : K)) =
          tprod K fun _ => (Pi.single 0 (1 : K) : Fin 1 → K) := by
        rw [PiTensorProduct.map_tprod]
        congr 1; funext _; funext i; simp [g₁, Fin.fin_one_eq_zero i]
      have hdt : (TensorObj.diagObj K d 1).t =
          tprod K fun _ => (Pi.single 0 (1 : K) : Fin 1 → K) :=
        Fin.sum_univ_one (fun j => tprod K fun _ => (Pi.single j (1 : K) : Fin 1 → K))
      rw [hdt]; exact ht
    · let g₂ : ∀ _ : Fin d, (Fin 1 → K) →ₗ[K] K := fun _ =>
        { toFun := fun v => v 0, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      refine ⟨g₂, ?_⟩
      have ht : PiTensorProduct.map g₂ (tprod K fun _ => (Pi.single 0 (1 : K) : Fin 1 → K)) =
          tprod K fun _ => (1 : K) := by
        rw [PiTensorProduct.map_tprod]; rfl
      have hdt : (TensorObj.diagObj K d 1).t =
          tprod K fun _ => (Pi.single 0 (1 : K) : Fin 1 → K) :=
        Fin.sum_univ_one (fun j => tprod K fun _ => (Pi.single j (1 : K) : Fin 1 → K))
      rw [hdt]; exact ht
  exact le_antisymm
    ((flatteningRank_mono σ heq.2).trans_eq (flatteningRank_diag σ 1))
    ((flatteningRank_diag σ 1).symm.trans_le (flatteningRank_mono σ heq.1))

open scoped Classical in
lemma wt_cut_lower_bound {K : Type u} [Field K] {n : ℕ} (_hn : 2 ≤ n)
    {Q : Matrix (Fin n) (Fin n) ℕ} (hQ : IsDimMatrix Q)
    (S : Finset (Fin n)) (hS_ne : S.Nonempty) (hS_univ : S ≠ Finset.univ) :
    (2 : ℝ) ^ cutWeight (logWeight Q) S ≤ MME.tensorAsymptoticRank (wt K Q) ∧
    cutWeight (logWeight Q) S ≤ Real.logb 2 (MME.tensorAsymptoticRank (wt K Q)) := by
  set X := wt K Q
  have hSc_ne : Sᶜ.Nonempty := by
    have hex : ∃ x, x ∉ S := by
      by_contra h; push Not at h
      exact hS_univ (Finset.ext fun x => ⟨fun _ => Finset.mem_univ x, fun _ => h x⟩)
    obtain ⟨x, hx⟩ := hex
    exact ⟨x, Finset.mem_compl.mpr hx⟩
  let σ : Split (Fin n) := ⟨S, hS_ne, hSc_ne⟩
  have hQ_pos : ∀ a b : Fin n, 0 < Q a b := fun a b => hQ.2.1 a b
  let bV : ∀ v : Fin n, Module.Basis ((j : Fin n) → Fin (Q v j)) K (X.V v) :=
    fun v => Pi.basisFun K ((j : Fin n) → Fin (Q v j))
  let bS : Module.Basis (∀ i : σ.S, (j : Fin n) → Fin (Q i.1 j)) K
      (PiTensorProduct K (fun i : σ.S => X.V i)) :=
    Basis.piTensorProduct (fun i : σ.S => bV i.1)
  let bSc : Module.Basis (∀ i : Sc σ, (j : Fin n) → Fin (Q i.1 j)) K
      (PiTensorProduct K (fun i : Sc σ => X.V i)) :=
    Basis.piTensorProduct (fun i : Sc σ => bV i.1)
  let Symm := Finset.univ.filter
    (fun lab : (i : Fin n) → (j : Fin n) → Fin (Q i j) => IsSymmLabel lab)
  have hsplit_X : splitTensorEquiv σ X.t =
      ∑ lab ∈ Symm, (bS (fun i : σ.S => lab i.1)) ⊗ₜ[K] (bSc (fun i : Sc σ => lab i.1)) := by
    have hXt : X.t = ∑ lab ∈ Symm, tprod K (fun v => (Pi.single (lab v) (1 : K) : X.V v)) := rfl
    rw [hXt]
    change splitTensorEquiv σ (∑ lab ∈ Symm, tprod K (fun v => (Pi.single (lab v) (1 : K) : X.V v))) = _
    rw [le_sum]
    refine Finset.sum_congr rfl fun lab _ => ?_
    rw [splitTensorEquiv_tprod]
    congr 1
    · dsimp only [bS]; rw [Basis.piTensorProduct_apply]
      congr 1; funext s; exact (Pi.basisFun_apply K _ (lab s.1)).symm
    · dsimp only [bSc]; rw [Basis.piTensorProduct_apply]
      congr 1; funext s; exact (Pi.basisFun_apply K _ (lab s.1)).symm
  have hflat_apply : ∀ f : Module.Dual K (PiTensorProduct K (fun i : σ.S => X.V i)),
      flatteningMap σ X f =
        ∑ lab ∈ Symm, f (bS (fun i : σ.S => lab i.1)) • bSc (fun i : Sc σ => lab i.1) := by
    intro f
    unfold flatteningMap
    rw [hsplit_X, lm_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun lab _ => ?_
    rw [tensorToDualHom_tmul]
  let Cross := ∀ (i : σ.S) (j : Sc σ), Fin (Q i.1 j.1)
  have hCross_card : Fintype.card Cross = ∏ i : σ.S, ∏ j : Sc σ, Q i.1 j.1 := by
    dsimp [Cross]
    rw [Fintype.card_pi]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Fintype.card_pi]
    refine Finset.prod_congr rfl fun j _ => Fintype.card_fin _
  let labC : Cross → (i : Fin n) → (j : Fin n) → Fin (Q i j) := fun c i j =>
    if hi : i ∈ S then
      if hj : j ∈ S then ⟨0, hQ_pos i j⟩
      else c ⟨i, hi⟩ ⟨j, Finset.mem_compl.mpr hj⟩
    else
      if hj : j ∈ S then
        Fin.cast (by exact hQ.1.apply i j : Q j i = Q i j)
          (c ⟨j, hj⟩ ⟨i, Finset.mem_compl.mpr hi⟩)
      else ⟨0, hQ_pos i j⟩
  have hlabC_symm : ∀ c : Cross, labC c ∈ Symm := by
    intro c
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i j => ?_⟩
    dsimp [labC]
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
    · simp only [hi, hj, ↓reduceDIte]
    · simp only [hi, hj, ↓reduceDIte, Fin.val_cast]
    · simp only [hi, hj, ↓reduceDIte, Fin.val_cast]
    · simp only [hi, hj, ↓reduceDIte]
  let vec : Cross → LinearMap.range (flatteningMap σ X) := fun c =>
    ⟨flatteningMap σ X (bS.coord (fun i : σ.S => labC c i.1)),
      ⟨bS.coord (fun i : σ.S => labC c i.1), rfl⟩⟩
  have hvec_ortho : ∀ c c' : Cross,
      bSc.coord (fun i : Sc σ => labC c' i.1) (vec c).1 = if c = c' then (1 : K) else 0 := by
    intro c c'
    change bSc.coord (fun i : Sc σ => labC c' i.1)
      (flatteningMap σ X (bS.coord (fun i : σ.S => labC c i.1))) = _
    rw [hflat_apply, lm_sum]
    have hterm : ∀ lab : (i : Fin n) → (j : Fin n) → Fin (Q i j),
        bSc.coord (fun i : Sc σ => labC c' i.1)
          (bS.coord (fun i : σ.S => labC c i.1) (bS (fun i : σ.S => lab i.1)) •
            bSc (fun i : Sc σ => lab i.1)) =
        (if (fun i : σ.S => lab i.1) = (fun i : σ.S => labC c i.1) then (1 : K) else 0) *
          (if (fun i : Sc σ => lab i.1) = (fun i : Sc σ => labC c' i.1) then (1 : K) else 0) := by
      intro lab
      rw [map_smul, smul_eq_mul, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply,
        Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
    rw [Finset.sum_congr rfl fun lab _ => hterm lab]
    by_cases hcc' : c = c'
    · subst hcc'
      rw [if_pos rfl, Finset.sum_eq_single (labC c)]
      · simp only [↓reduceIte, mul_one]
      · intro lab hlab hne
        have hij : ∃ i j : Fin n, lab i j ≠ labC c i j := by
          by_contra hall; push Not at hall
          exact hne (funext fun i => funext fun j => hall i j)
        obtain ⟨i, j, hij⟩ := hij
        by_cases hi : i ∈ S
        · have hneS : (fun s : σ.S => lab s.1) ≠ (fun s : σ.S => labC c s.1) := fun h =>
            hij (congrFun (congrFun h ⟨i, hi⟩) j)
          simp only [if_neg hneS, zero_mul]
        · have hneSc : (fun s : Sc σ => lab s.1) ≠ (fun s : Sc σ => labC c s.1) := fun h =>
            hij (congrFun (congrFun h ⟨i, Finset.mem_compl.mpr hi⟩) j)
          simp only [if_neg hneSc, mul_zero]
      · intro hnot; exact absurd (hlabC_symm c) hnot
    · rw [if_neg hcc']
      refine Finset.sum_eq_zero fun lab hlab => ?_
      have hsymm : IsSymmLabel lab := (Finset.mem_filter.mp hlab).2
      by_cases h1 : (fun i : σ.S => lab i.1) = (fun i : σ.S => labC c i.1)
      · by_cases h2 : (fun i : Sc σ => lab i.1) = (fun i : Sc σ => labC c' i.1)
        · exfalso; apply hcc'; funext i j
          have hi : i.1 ∈ S := i.2
          have hj : j.1 ∉ S := Finset.mem_compl.mp j.2
          have hv1 : (lab i.1 j.1 : ℕ) = (c i j : ℕ) := by
            have := congrArg Fin.val (congrFun (congrFun h1 i) j.1)
            dsimp [labC] at this
            rw [dif_pos hi, if_neg hj] at this
            exact this
          have hv2 : (lab j.1 i.1 : ℕ) = (c' i j : ℕ) := by
            have := congrArg Fin.val (congrFun (congrFun h2 j) i.1)
            dsimp [labC] at this
            rw [dif_neg hj, if_pos hi] at this
            simp only [Fin.val_cast] at this; exact this
          exact Fin.ext (hv1.symm.trans ((hsymm i.1 j.1).trans hv2))
        · simp only [if_neg h2, mul_zero]
      · simp only [if_neg h1, zero_mul]
  have hvec_li : LinearIndependent K vec := by
    rw [Fintype.linearIndependent_iff]
    intro g hg c'
    have hval : ∑ c : Cross, g c • (vec c).1 = 0 := by
      have hsub := congrArg Subtype.val hg
      rwa [AddSubmonoidClass.coe_finsetSum] at hsub
    have happ := congrArg (bSc.coord (fun i : Sc σ => labC c' i.1)) hval
    rw [map_sum, map_zero] at happ
    have hterm_g : ∀ c : Cross,
        bSc.coord (fun i : Sc σ => labC c' i.1) (g c • (vec c).1) =
          if c = c' then g c else 0 := fun c => by
      rw [map_smul, hvec_ortho, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_congr rfl fun c _ => hterm_g c, Finset.sum_eq_single c'] at happ
    · simpa only [↓reduceIte] using happ
    · intro x _ hx; exact if_neg hx
    · intro hnot; exact absurd (Finset.mem_univ c') hnot
  have : ∀ i : Sc σ, Module.Finite K (X.V i) := fun i => inferInstance
  have : FiniteDimensional K (PiTensorProduct K (fun i : Sc σ => X.V i)) :=
    Module.Finite.of_basis bSc
  have hflat_ge : ∏ i : σ.S, ∏ j : Sc σ, Q i.1 j.1 ≤ flatteningRank σ X := by
    unfold flatteningRank
    rw [← hCross_card]
    exact hvec_li.fintype_card_le_finrank
  have hprod_eq_rpow :
      ((∏ i : σ.S, ∏ j : Sc σ, Q i.1 j.1 : ℕ) : ℝ) = (2 : ℝ) ^ cutWeight (logWeight Q) S := by
    have hcut_eq : cutWeight (logWeight Q) S = ∑ i : σ.S, ∑ j : Sc σ, logWeight Q i.1 j.1 := by
      dsimp [cutWeight]
      rw [← Fintype.sum_prod_type']
      let crossSet := (Finset.univ : Finset (Fin n × Fin n)).filter
        (fun p => p.1 < p.2 ∧ (p.1 ∈ S ↔ p.2 ∉ S))
      have h1 : (∑ x : Fin n × Fin n,
          if x.1 < x.2 ∧ (x.1 ∈ S ↔ x.2 ∉ S) then logWeight Q x.1 x.2 else 0) =
          ∑ p ∈ crossSet, logWeight Q p.1 p.2 := by
        rw [← Finset.sum_filter]
      have h2 : (∑ i : σ.S, ∑ j : Sc σ, logWeight Q i.1 j.1) =
          ∑ q : σ.S × Sc σ, logWeight Q q.1.1 q.2.1 := (Fintype.sum_prod_type' _).symm
      rw [h1]
      erw [h2]
      let e : crossSet ≃ (σ.S × Sc σ) :=
        { toFun := fun ⟨⟨a, b⟩, hab⟩ =>
            let h := (Finset.mem_filter.mp hab).2.2
            if ha : a ∈ S then (⟨a, ha⟩, ⟨b, Finset.mem_compl.mpr (h.mp ha)⟩)
            else (⟨b, by by_contra hb; exact ha (h.mpr hb)⟩,
                  ⟨a, Finset.mem_compl.mpr ha⟩)
          invFun := fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ =>
            let ha' : a ∈ S := ha
            let hb' : b ∉ S := Finset.mem_compl.mp hb
            if hab : a < b then
              ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab, ⟨fun _ => hb', fun _ => ha'⟩⟩⟩
            else
              ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                lt_of_le_of_ne (not_lt.mp hab) (fun (heq : b = a) => hb' (heq ▸ ha')), ⟨fun h => absurd h hb', fun h => absurd ha' h⟩⟩⟩
          left_inv := fun ⟨⟨a, b⟩, hab⟩ => by
            have h := (Finset.mem_filter.mp hab).2
            by_cases ha : a ∈ S
            · simp only [ha, ↓reduceDIte, h.1]
            · simp only [ha, ↓reduceDIte, not_lt.mpr h.1.le]
          right_inv := fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ => by
            have ha' : a ∈ S := ha
            have hb' : b ∉ S := Finset.mem_compl.mp hb
            dsimp only
            by_cases hab : a < b
            · rw [dif_pos hab]; dsimp only; rw [dif_pos ha']
            · rw [dif_neg hab]; dsimp only; rw [dif_neg hb'] }
      rw [← Finset.sum_coe_sort crossSet]
      refine Fintype.sum_equiv e (fun p => logWeight Q p.1.1 p.1.2)
        (fun q => logWeight Q q.1.1 q.2.1) fun ⟨⟨a, b⟩, hab⟩ => ?_
      dsimp [e]
      by_cases ha : a ∈ S
      · simp [ha]
      · simp [ha]; exact congrArg (Real.logb 2) (by exact_mod_cast (hQ.1.apply a b).symm)
    rw [hcut_eq, Real.rpow_sum_of_pos zero_lt_two]
    push_cast
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Real.rpow_sum_of_pos zero_lt_two]
    refine Finset.prod_congr rfl fun j _ => ?_
    dsimp [logWeight]
    exact (Real.rpow_logb zero_lt_two (by norm_num) (by exact_mod_cast hQ_pos i.1 j.1)).symm
  have hflat_pow : ∀ M : ℕ, 1 ≤ M → flatteningRank σ (X.kronPow M) = (flatteningRank σ X) ^ M := by
    intro M hM
    induction M, hM using Nat.le_induction with
    | base =>
      rw [TensorObj.kronPow, TensorObj.kronPow, GTCP34Sol.flatteningRank_kron,
        flatteningRank_oneObj', mul_one, pow_one]
    | succ k _ ih =>
      rw [TensorObj.kronPow, GTCP34Sol.flatteningRank_kron, ih, pow_succ']
  have hle_inf : (2 : ℝ) ^ cutWeight (logWeight Q) S ≤ MME.tensorAsymptoticRank X := by
    unfold MME.tensorAsymptoticRank
    refine le_ciInf fun M => ?_
    have hM_pos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos M)
    have hrank_ge : ((2 : ℝ) ^ cutWeight (logWeight Q) S) ^ (M + 1) ≤
        (tensorRankObj (X.kronPow (M + 1)) : ℝ) := by
      have hnat : (∏ i : σ.S, ∏ j : Sc σ, Q i.1 j.1) ^ (M + 1) ≤
          tensorRankObj (X.kronPow (M + 1)) := by
        calc (∏ i : σ.S, ∏ j : Sc σ, Q i.1 j.1) ^ (M + 1)
            ≤ (flatteningRank σ X) ^ (M + 1) := Nat.pow_le_pow_left hflat_ge (M + 1)
          _ = flatteningRank σ (X.kronPow (M + 1)) := (hflat_pow (M + 1) (by omega)).symm
          _ ≤ tensorRankObj (X.kronPow (M + 1)) :=
              GTCP34Sol.tensorRankObj_ge_flatteningRank σ (X.kronPow (M + 1))
      have hR : (((∏ i : σ.S, ∏ j : Sc σ, Q i.1 j.1 : ℕ) : ℝ)) ^ (M + 1) ≤
          (tensorRankObj (X.kronPow (M + 1)) : ℝ) := by exact_mod_cast hnat
      rwa [hprod_eq_rpow] at hR
    have h2_nn : (0 : ℝ) ≤ (2 : ℝ) ^ cutWeight (logWeight Q) S := Real.rpow_nonneg zero_le_two _
    have hM_nn : (0 : ℝ) ≤ 1 / ((M + 1 : ℕ) : ℝ) := one_div_nonneg.mpr hM_pos.le
    have hrpow := Real.rpow_le_rpow (pow_nonneg h2_nn (M + 1)) hrank_ge hM_nn
    have hlhs : ((((2 : ℝ) ^ cutWeight (logWeight Q) S) ^ (M + 1)) ^ (1 / ((M + 1 : ℕ) : ℝ))) =
        (2 : ℝ) ^ cutWeight (logWeight Q) S := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ cutWeight (logWeight Q) S) (M + 1),
        ← Real.rpow_mul h2_nn]
      rw [mul_one_div_cancel hM_pos.ne', Real.rpow_one]
    rw [hlhs] at hrpow
    simpa [Nat.cast_add, Nat.cast_one] using hrpow
  refine ⟨hle_inf, ?_⟩
  have haR_pos : 0 < MME.tensorAsymptoticRank X := lt_of_lt_of_le (Real.rpow_pos_of_pos zero_lt_two _) hle_inf
  rwa [Real.le_logb_iff_rpow_le (by norm_num) haR_pos]

lemma maxCut_le_log_aR {K : Type u} [Field K] {n : ℕ} (hn : 2 ≤ n)
    {Q : Matrix (Fin n) (Fin n) ℕ} (hQ : IsDimMatrix Q) :
    maxCut (logWeight Q) ≤ Real.logb 2 (MME.tensorAsymptoticRank (wt K Q)) := by
  unfold maxCut
  have hne : Nonempty {S : Finset (Fin n) // S.Nonempty ∧ S ≠ Finset.univ} := by
    refine ⟨⟨{⟨0, by omega⟩}, Finset.singleton_nonempty _, fun h => ?_⟩⟩
    have h1 : (⟨1, by omega⟩ : Fin n) ∈ ({⟨0, by omega⟩} : Finset (Fin n)) :=
      h ▸ Finset.mem_univ _
    simp at h1
  refine ciSup_le fun S => (wt_cut_lower_bound hn hQ S.1 S.2.1 S.2.2).2

/-! ### 2. Decomposition of `wt K Q` into Edge Tensors (Both Directions) -/

private def partialQGen {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℕ)
    (P : List (Fin n × Fin n)) : Matrix (Fin n) (Fin n) ℕ :=
  fun a b => if (a, b) ∈ P ∨ (b, a) ∈ P then Q a b else 1

private noncomputable def edgeKronGen (K : Type u) [Field K] {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℕ) : List (Fin n × Fin n) → TensorObj K n
  | [] => TensorObj.oneObj
  | (i, j) :: rest => TensorObj.kron (edgeTensor K i j (Q i j)) (edgeKronGen K Q rest)

private lemma toQ_edgeKronGen {K : Type u} [Field K] {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℕ) (P : List (Fin n × Fin n)) :
    TensorQ.toQ (edgeKronGen K Q P) =
      (P.map fun p => TensorQ.toQ (edgeTensor K p.1 p.2 (Q p.1 p.2))).prod := by
  induction P with
  | nil => rfl
  | cons p rest ih =>
    dsimp [edgeKronGen]
    rw [TensorQ.toQ_kron, ih, List.map_cons, List.prod_cons]

private lemma kron_restrict_right' {K : Type u} [Field K] {d : ℕ}
    (A : TensorObj K d) {B C : TensorObj K d} (hBC : TensorObj.Restrict B C) :
    TensorObj.Restrict (A.kron B) (A.kron C) := by
  obtain ⟨g, hg⟩ := hBC
  refine ⟨fun i => TensorProduct.map LinearMap.id (g i), ?_⟩
  show PiTensorProduct.map (fun i => TensorProduct.map LinearMap.id (g i))
      (interchange A.t C.t) = interchange A.t B.t
  have hcomm1 : ∀ (v : ∀ i, A.V i) (t2 : PiTensorProduct K C.V),
      PiTensorProduct.map (fun i => TensorProduct.map LinearMap.id (g i))
          (interchange (tprod K v) t2) =
        interchange (tprod K v) (PiTensorProduct.map g t2) := by
    intro v t2
    induction t2 using PiTensorProduct.induction_on with
    | smul_tprod r' w =>
      simp only [LinearMap.map_smul, GTCP4Base.interchange_tprod', PiTensorProduct.map_tprod,
        TensorProduct.map_tmul, LinearMap.id_apply]
    | add x y ihx ihy =>
      simp only [LinearMap.map_add, ihx, ihy]
  have hcomm : ∀ (t1 : PiTensorProduct K A.V) (t2 : PiTensorProduct K C.V),
      PiTensorProduct.map (fun i => TensorProduct.map LinearMap.id (g i)) (interchange t1 t2) =
        interchange t1 (PiTensorProduct.map g t2) := by
    intro t1 t2
    induction t1 using PiTensorProduct.induction_on with
    | smul_tprod r v => simp only [LinearMap.map_smul, LinearMap.smul_apply, hcomm1]
    | add x y ihx ihy => simp only [LinearMap.map_add, LinearMap.add_apply, ihx, ihy]
  rw [hcomm, hg]

private noncomputable def wtBasisVec' {K : Type u} [Field K] {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℕ) (v : Fin n) (x : (j : Fin n) → Fin (Q v j)) :
    (wt K Q).V v :=
  Pi.single x (1 : K)

private lemma partialQGen_comb_dim {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℕ) (hQ : IsDimMatrix Q)
    (i j : Fin n) (rest : List (Fin n × Fin n)) (v b : Fin n)
    (h : (v = i ∧ b = j) ∨ (v = j ∧ b = i)) :
    edgeDim i j (Q i j) v b = partialQGen Q ((i, j) :: rest) v b := by
  dsimp [edgeDim, partialQGen]
  rw [if_pos h, if_pos (by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp)]
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact hQ.1.apply _ _

private lemma partialQGen_comb_dim' {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℕ)
    (i j : Fin n) (rest : List (Fin n × Fin n)) (v b : Fin n)
    (h : ¬ ((v = i ∧ b = j) ∨ (v = j ∧ b = i))) :
    partialQGen Q rest v b = partialQGen Q ((i, j) :: rest) v b := by
  dsimp [partialQGen]
  have hiff : ((v, b) ∈ (i, j) :: rest ∨ (b, v) ∈ (i, j) :: rest) ↔
      ((v, b) ∈ rest ∨ (b, v) ∈ rest) := by
    simp only [List.mem_cons, Prod.mk.injEq]
    exact ⟨fun hor => hor.elim (fun h1 => h1.elim (fun h' => absurd (.inl h') h) .inl)
      (fun h2 => h2.elim (fun h' => absurd (.inr (And.symm h')) h) .inr),
      fun hor => hor.elim (fun h' => .inl (.inr h')) (fun h' => .inr (.inr h'))⟩
  rw [if_congr hiff rfl rfl]

private def partialQGenCombFn {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℕ) (hQ : IsDimMatrix Q)
    (i j : Fin n) (rest : List (Fin n × Fin n)) (v : Fin n)
    (fe : (b : Fin n) → Fin (edgeDim i j (Q i j) v b))
    (fr : (b : Fin n) → Fin (partialQGen Q rest v b)) (b : Fin n) :
    Fin (partialQGen Q ((i, j) :: rest) v b) :=
  if h : (v = i ∧ b = j) ∨ (v = j ∧ b = i) then
    Fin.cast (partialQGen_comb_dim Q hQ i j rest v b h) (fe b)
  else
    Fin.cast (partialQGen_comb_dim' Q i j rest v b h) (fr b)

private def partialQGenSplitE {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℕ) (hQ : IsDimMatrix Q)
    (i j : Fin n) (rest : List (Fin n × Fin n)) (v : Fin n)
    (p' : (b : Fin n) → Fin (partialQGen Q ((i, j) :: rest) v b)) (b : Fin n) :
    Fin (edgeDim i j (Q i j) v b) :=
  if h : (v = i ∧ b = j) ∨ (v = j ∧ b = i) then
    Fin.cast (partialQGen_comb_dim Q hQ i j rest v b h).symm (p' b)
  else ⟨0, by dsimp [edgeDim]; rw [if_neg h]; omega⟩

private def partialQGenSplitR {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℕ) (hQ : IsDimMatrix Q)
    (i j : Fin n) (rest : List (Fin n × Fin n)) (v : Fin n)
    (p' : (b : Fin n) → Fin (partialQGen Q ((i, j) :: rest) v b)) (b : Fin n) :
    Fin (partialQGen Q rest v b) :=
  if h : (v = i ∧ b = j) ∨ (v = j ∧ b = i) then
    ⟨0, by dsimp [partialQGen]; split_ifs; exact hQ.2.1 v b; exact Nat.one_pos⟩
  else Fin.cast (partialQGen_comb_dim' Q i j rest v b h).symm (p' b)

private lemma partialQGenSplit_iff {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℕ) (hQ : IsDimMatrix Q)
    (i j : Fin n) (hij : i < j) (rest : List (Fin n × Fin n))
    (hrest_lt : ∀ p ∈ rest, p.1 < p.2) (hnot : (i, j) ∉ rest) (v : Fin n)
    (fe : (b : Fin n) → Fin (edgeDim i j (Q i j) v b))
    (fr : (b : Fin n) → Fin (partialQGen Q rest v b))
    (p' : (b : Fin n) → Fin (partialQGen Q ((i, j) :: rest) v b)) :
    (partialQGenSplitE Q hQ i j rest v p' = fe ∧
        partialQGenSplitR Q hQ i j rest v p' = fr) ↔
      p' = partialQGenCombFn Q hQ i j rest v fe fr := by
  have hji_not : (j, i) ∉ rest := fun h => absurd (hrest_lt (j, i) h) (lt_asymm hij)
  constructor
  · rintro ⟨he, hr⟩
    funext b; ext
    dsimp [partialQGenCombFn]
    by_cases h : (v = i ∧ b = j) ∨ (v = j ∧ b = i)
    · rw [dif_pos h]
      have := congrArg Fin.val (congrFun he b)
      dsimp [partialQGenSplitE] at this; rw [dif_pos h] at this
      simpa using this
    · rw [dif_neg h]
      have := congrArg Fin.val (congrFun hr b)
      dsimp [partialQGenSplitR] at this; rw [dif_neg h] at this
      simpa using this
  · rintro rfl
    constructor
    · funext b; ext
      dsimp [partialQGenSplitE, partialQGenCombFn]
      by_cases h : (v = i ∧ b = j) ∨ (v = j ∧ b = i)
      · rw [dif_pos h, dif_pos h]; rfl
      · rw [dif_neg h]
        have hdim : edgeDim i j (Q i j) v b = 1 := by dsimp [edgeDim]; rw [if_neg h]
        have hlt := (fe b).2
        omega
    · funext b; ext
      dsimp [partialQGenSplitR, partialQGenCombFn]
      by_cases h : (v = i ∧ b = j) ∨ (v = j ∧ b = i)
      · rw [dif_pos h]
        have hdim : partialQGen Q rest v b = 1 := by
          dsimp [partialQGen]
          rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [if_neg (not_or.mpr ⟨hnot, hji_not⟩)]
          · rw [if_neg (not_or.mpr ⟨hji_not, hnot⟩)]
        have hlt := (fr b).2
        omega
      · rw [dif_neg h, dif_neg h]; rfl

private noncomputable def partialQGenCombMap (K : Type u) [Field K] {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℕ) (hQ : IsDimMatrix Q)
    (i j : Fin n) (rest : List (Fin n × Fin n)) (v : Fin n) :
    ((edgeTensor K i j (Q i j)).V v ⊗[K] (wt K (partialQGen Q rest)).V v) →ₗ[K]
      (wt K (partialQGen Q ((i, j) :: rest))).V v :=
  TensorProduct.lift
    { toFun := fun (g₁ : (edgeTensor K i j (Q i j)).V v) =>
        { toFun := fun (g₂ : (wt K (partialQGen Q rest)).V v) =>
            (fun p' => (g₁ : ((b : Fin n) → Fin (edgeDim i j (Q i j) v b)) → K)
                (partialQGenSplitE Q hQ i j rest v p') *
              (g₂ : ((b : Fin n) → Fin (partialQGen Q rest v b)) → K)
                (partialQGenSplitR Q hQ i j rest v p') :
              (wt K (partialQGen Q ((i, j) :: rest))).V v)
          map_add' := fun x y => by
            funext p'
            change g₁ (partialQGenSplitE Q hQ i j rest v p') *
                (x (partialQGenSplitR Q hQ i j rest v p') +
                  y (partialQGenSplitR Q hQ i j rest v p')) =
              g₁ (partialQGenSplitE Q hQ i j rest v p') *
                  x (partialQGenSplitR Q hQ i j rest v p') +
                g₁ (partialQGenSplitE Q hQ i j rest v p') *
                  y (partialQGenSplitR Q hQ i j rest v p')
            ring
          map_smul' := fun r x => by
            funext p'
            change g₁ (partialQGenSplitE Q hQ i j rest v p') *
                (r * x (partialQGenSplitR Q hQ i j rest v p')) =
              r * (g₁ (partialQGenSplitE Q hQ i j rest v p') *
                x (partialQGenSplitR Q hQ i j rest v p'))
            ring }
      map_add' := fun x y => by
        ext g₂; funext p'
        change (x (partialQGenSplitE Q hQ i j rest v p') +
            y (partialQGenSplitE Q hQ i j rest v p')) *
            g₂ (partialQGenSplitR Q hQ i j rest v p') =
          x (partialQGenSplitE Q hQ i j rest v p') *
              g₂ (partialQGenSplitR Q hQ i j rest v p') +
            y (partialQGenSplitE Q hQ i j rest v p') *
              g₂ (partialQGenSplitR Q hQ i j rest v p')
        ring
      map_smul' := fun r x => by
        ext g₂; funext p'
        change (r * x (partialQGenSplitE Q hQ i j rest v p')) *
            g₂ (partialQGenSplitR Q hQ i j rest v p') =
          r * (x (partialQGenSplitE Q hQ i j rest v p') *
            g₂ (partialQGenSplitR Q hQ i j rest v p'))
        ring }

private lemma partialQGenCombMap_single (K : Type u) [Field K] {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℕ) (hQ : IsDimMatrix Q)
    (i j : Fin n) (hij : i < j) (rest : List (Fin n × Fin n))
    (hrest_lt : ∀ p ∈ rest, p.1 < p.2) (hnot : (i, j) ∉ rest) (v : Fin n)
    (fe : (b : Fin n) → Fin (edgeDim i j (Q i j) v b))
    (fr : (b : Fin n) → Fin (partialQGen Q rest v b)) :
    partialQGenCombMap K Q hQ i j rest v
        (wtBasisVec' (edgeDim i j (Q i j)) v fe ⊗ₜ[K] wtBasisVec' (partialQGen Q rest) v fr) =
      wtBasisVec' (partialQGen Q ((i, j) :: rest)) v
        (partialQGenCombFn Q hQ i j rest v fe fr) := by
  funext p'
  change (Pi.single fe (1 : K) : ((b : Fin n) → Fin (edgeDim i j (Q i j) v b)) → K)
        (partialQGenSplitE Q hQ i j rest v p') *
      (Pi.single fr (1 : K) : ((b : Fin n) → Fin (partialQGen Q rest v b)) → K)
        (partialQGenSplitR Q hQ i j rest v p') =
    (Pi.single (partialQGenCombFn Q hQ i j rest v fe fr) (1 : K) :
      ((b : Fin n) → Fin (partialQGen Q ((i, j) :: rest) v b)) → K) p'
  by_cases hp : p' = partialQGenCombFn Q hQ i j rest v fe fr
  · subst hp
    have hpair := (partialQGenSplit_iff Q hQ i j hij rest hrest_lt hnot v fe fr _).mpr rfl
    rw [hpair.1, hpair.2, Pi.single_eq_same, Pi.single_eq_same, Pi.single_eq_same, mul_one]
  · have hne : ¬ (partialQGenSplitE Q hQ i j rest v p' = fe ∧
        partialQGenSplitR Q hQ i j rest v p' = fr) :=
      fun h => hp ((partialQGenSplit_iff Q hQ i j hij rest hrest_lt hnot v fe fr p').mp h)
    rw [Pi.single_eq_of_ne hp]
    by_cases he : partialQGenSplitE Q hQ i j rest v p' = fe
    · have hr : partialQGenSplitR Q hQ i j rest v p' ≠ fr := fun h => hne ⟨he, h⟩
      rw [Pi.single_eq_of_ne hr, mul_zero]
    · rw [Pi.single_eq_of_ne he, zero_mul]

open scoped Classical in
private lemma wt_partialQGen_cons_sum_bij {n : ℕ} {M : Type*} [AddCommMonoid M]
    (Q : Matrix (Fin n) (Fin n) ℕ) (hQ : IsDimMatrix Q)
    (i j : Fin n) (hij : i < j) (rest : List (Fin n × Fin n))
    (hrest_lt : ∀ p ∈ rest, p.1 < p.2) (hnot : (i, j) ∉ rest)
    (F : ((a : Fin n) → (b : Fin n) → Fin (partialQGen Q ((i, j) :: rest) a b)) → M) :
    (∑ p ∈ (Finset.univ : Finset (Fin (Q i j))) ×ˢ
        Finset.univ.filter (fun lab : (a : Fin n) → (b : Fin n) → Fin (partialQGen Q rest a b) => IsSymmLabel lab),
      F (fun a => partialQGenCombFn Q hQ i j rest a (GTCP4Base.edgeLab' i j p.1 a) (p.2 a))) =
    ∑ lab' ∈ Finset.univ.filter
        (fun lab : (a : Fin n) → (b : Fin n) → Fin (partialQGen Q ((i, j) :: rest) a b) => IsSymmLabel lab),
      F lab' := by
  have hQr_pos : ∀ a b : Fin n, 0 < partialQGen Q rest a b := fun a b => by
    dsimp [partialQGen]; split_ifs; exact hQ.2.1 a b; exact Nat.one_pos
  have hji_not : (j, i) ∉ rest := fun h => absurd (hrest_lt (j, i) h) (lt_asymm hij)
  let pairToLab : Fin (Q i j) × ((a : Fin n) → (b : Fin n) → Fin (partialQGen Q rest a b)) →
      (a : Fin n) → (b : Fin n) → Fin (partialQGen Q ((i, j) :: rest) a b) := fun ⟨c, lab⟩ a =>
    partialQGenCombFn Q hQ i j rest a (GTCP4Base.edgeLab' i j c a) (lab a)
  refine Finset.sum_bij (fun p _ => pairToLab p) ?_ ?_ ?_ fun p _ => rfl
  · rintro ⟨c, lab⟩ hp
    have hlab : IsSymmLabel lab := (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a b => ?_⟩
    dsimp [pairToLab, partialQGenCombFn]
    by_cases h1 : (a = i ∧ b = j) ∨ (a = j ∧ b = i)
    · have h2 : (b = i ∧ a = j) ∨ (b = j ∧ a = i) := h1.symm.imp And.symm And.symm
      rw [dif_pos h1, dif_pos h2]
      rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · simp only [Fin.val_cast]; rw [ha, hb]; dsimp [GTCP4Base.edgeLab']
        rw [dif_pos ⟨rfl, rfl⟩, dif_neg (fun h => hij.ne h.1.symm), dif_pos ⟨rfl, rfl⟩]; simp
      · simp only [Fin.val_cast]; rw [ha, hb]; dsimp [GTCP4Base.edgeLab']
        rw [dif_neg (fun h => hij.ne h.1.symm), dif_pos ⟨rfl, rfl⟩, dif_pos ⟨rfl, rfl⟩]; simp
    · have h2 : ¬ ((b = i ∧ a = j) ∨ (b = j ∧ a = i)) := fun h => h1 (h.symm.imp And.symm And.symm)
      rw [dif_neg h1, dif_neg h2]
      simpa using hlab a b
  · rintro ⟨c1, lab1⟩ hp1 ⟨c2, lab2⟩ hp2 heq
    have hc : c1 = c2 := by
      have hv := congrArg Fin.val (congrFun (congrFun heq i) j)
      dsimp [pairToLab, partialQGenCombFn] at hv
      rw [dif_pos (.inl ⟨rfl, rfl⟩), dif_pos (.inl ⟨rfl, rfl⟩)] at hv
      dsimp [GTCP4Base.edgeLab'] at hv
      rw [dif_pos ⟨rfl, rfl⟩, dif_pos ⟨rfl, rfl⟩] at hv
      exact Fin.ext hv
    have hl : lab1 = lab2 := by
      funext a b; ext
      by_cases h1 : (a = i ∧ b = j) ∨ (a = j ∧ b = i)
      · rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · rw [ha, hb]
          have hQr_ij : partialQGen Q rest i j = 1 := by dsimp [partialQGen]; rw [if_neg (not_or.mpr ⟨hnot, hji_not⟩)]
          have ha' := (lab1 i j).2; have hb' := (lab2 i j).2; omega
        · rw [ha, hb]
          have hQr_ji : partialQGen Q rest j i = 1 := by dsimp [partialQGen]; rw [if_neg (not_or.mpr ⟨hji_not, hnot⟩)]
          have ha' := (lab1 j i).2; have hb' := (lab2 j i).2; omega
      · have hv := congrArg Fin.val (congrFun (congrFun heq a) b)
        dsimp [pairToLab, partialQGenCombFn] at hv
        rw [dif_neg h1, dif_neg h1] at hv
        simpa using hv
    cases hc; cases hl; rfl
  · intro lab' hlab'
    have hsymm' : IsSymmLabel lab' := (Finset.mem_filter.mp hlab').2
    let c : Fin (Q i j) :=
      Fin.cast (by dsimp [partialQGen]; simp : partialQGen Q ((i, j) :: rest) i j = Q i j)
        (lab' i j)
    let lab : (a : Fin n) → (b : Fin n) → Fin (partialQGen Q rest a b) := fun a b =>
      if h : (a = i ∧ b = j) ∨ (a = j ∧ b = i) then ⟨0, hQr_pos a b⟩
      else Fin.cast (partialQGen_comb_dim' Q i j rest a b h).symm (lab' a b)
    refine ⟨(c, lab), Finset.mem_product.mpr ⟨Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a b => ?_⟩⟩, ?_⟩
    · dsimp [lab]
      by_cases h1 : (a = i ∧ b = j) ∨ (a = j ∧ b = i)
      · have h2 : (b = i ∧ a = j) ∨ (b = j ∧ a = i) := h1.symm.imp And.symm And.symm
        rw [dif_pos h1, dif_pos h2]
      · have h2 : ¬ ((b = i ∧ a = j) ∨ (b = j ∧ a = i)) := fun h => h1 (h.symm.imp And.symm And.symm)
        rw [dif_neg h1, dif_neg h2]
        simpa using hsymm' a b
    · funext a b; ext
      dsimp [pairToLab, partialQGenCombFn]
      by_cases h1 : (a = i ∧ b = j) ∨ (a = j ∧ b = i)
      · rw [dif_pos h1]
        rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · simp only [Fin.val_cast]; rw [ha, hb]; dsimp [GTCP4Base.edgeLab', c]
          rw [dif_pos ⟨rfl, rfl⟩]; rfl
        · simp only [Fin.val_cast]; rw [ha, hb]; dsimp [GTCP4Base.edgeLab', c]
          rw [dif_neg (fun h => hij.ne h.1.symm), dif_pos ⟨rfl, rfl⟩]
          simp only [Fin.val_cast]; exact hsymm' i j
      · rw [dif_neg h1]; dsimp [lab]; rw [dif_neg h1]; rfl

open scoped Classical in
private lemma wt_partialQGen_cons_restrict {K : Type u} [Field K] {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℕ) (hQ : IsDimMatrix Q)
    (i j : Fin n) (hij : i < j) (rest : List (Fin n × Fin n))
    (hrest_lt : ∀ p ∈ rest, p.1 < p.2) (hnot : (i, j) ∉ rest) :
    TensorObj.Restrict (wt K (partialQGen Q ((i, j) :: rest)))
      (TensorObj.kron (edgeTensor K i j (Q i j)) (wt K (partialQGen Q rest))) := by
  have hQr_pos : ∀ a b : Fin n, 0 < partialQGen Q rest a b := fun a b => by
    dsimp [partialQGen]; split_ifs; exact hQ.2.1 a b; exact Nat.one_pos
  have hji_not : (j, i) ∉ rest := fun h => absurd (hrest_lt (j, i) h) (lt_asymm hij)
  refine ⟨partialQGenCombMap K Q hQ i j rest, ?_⟩
  change PiTensorProduct.map (partialQGenCombMap K Q hQ i j rest)
      (interchange (edgeTensor K i j (Q i j)).t (wt K (partialQGen Q rest)).t) =
      (wt K (partialQGen Q ((i, j) :: rest))).t
  rw [GTCP4Base.edgeTensor_t_eq' i j hij.ne]
  let SymmR := Finset.univ.filter
    (fun lab : (a : Fin n) → (b : Fin n) → Fin (partialQGen Q rest a b) => IsSymmLabel lab)
  let Symm' := Finset.univ.filter
    (fun lab : (a : Fin n) → (b : Fin n) → Fin (partialQGen Q ((i, j) :: rest) a b) =>
      IsSymmLabel lab)
  have hwtR : (wt K (partialQGen Q rest)).t =
      ∑ lab ∈ SymmR, tprod K (fun v => wtBasisVec' (K := K) (partialQGen Q rest) v (lab v)) := rfl
  have hwt' : (wt K (partialQGen Q ((i, j) :: rest))).t =
      ∑ lab' ∈ Symm',
        tprod K (fun v => wtBasisVec' (K := K) (partialQGen Q ((i, j) :: rest)) v (lab' v)) := rfl
  rw [hwtR, hwt']
  have hsum_inter :
      interchange (∑ c : Fin (Q i j), tprod K (GTCP4Base.eEdge' (K := K) i j c))
          (∑ lab ∈ SymmR, tprod K (fun v => wtBasisVec' (K := K) (partialQGen Q rest) v (lab v))) =
        ∑ p ∈ (Finset.univ : Finset (Fin (Q i j))) ×ˢ SymmR,
          interchange (tprod K (GTCP4Base.eEdge' (K := K) i j p.1))
            (tprod K (fun v => wtBasisVec' (K := K) (partialQGen Q rest) v (p.2 v))) := by
    conv_lhs => arg 1; rw [lm_sum]
    rw [LinearMap.sum_apply]
    simp_rw [lm_sum]
    exact (Finset.sum_product' _ _ _).symm
  rw [hsum_inter, lm_sum]
  have hterm_eq : ∀ p ∈ (Finset.univ : Finset (Fin (Q i j))) ×ˢ SymmR,
      PiTensorProduct.map (partialQGenCombMap K Q hQ i j rest)
          (interchange (tprod K (GTCP4Base.eEdge' (K := K) i j p.1))
            (tprod K (fun v => wtBasisVec' (K := K) (partialQGen Q rest) v (p.2 v)))) =
        tprod K (fun v =>
          wtBasisVec' (K := K) (partialQGen Q ((i, j) :: rest)) v
            (partialQGenCombFn Q hQ i j rest v (GTCP4Base.edgeLab' i j p.1 v) (p.2 v))) := fun p _ => by
    rw [GTCP4Base.interchange_tprod', PiTensorProduct.map_tprod]
    congr 1; funext v
    exact partialQGenCombMap_single K Q hQ i j hij rest hrest_lt hnot v
      (GTCP4Base.edgeLab' i j p.1 v) (p.2 v)
  rw [Finset.sum_congr rfl hterm_eq]
  exact wt_partialQGen_cons_sum_bij Q hQ i j hij rest hrest_lt hnot
    (fun lab' => tprod K (fun v => wtBasisVec' (K := K) (partialQGen Q ((i, j) :: rest)) v (lab' v)))
open scoped Classical in
lemma wt_partialQGen_restrict_edgeKronGen {K : Type u} [Field K] {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℕ) (hQ : IsDimMatrix Q)
    (P : List (Fin n × Fin n)) (hnd : P.Nodup) (hlt : ∀ p ∈ P, p.1 < p.2) :
    TensorObj.Restrict (wt K (partialQGen Q P)) (edgeKronGen K Q P) := by
  induction P with
  | nil =>
    dsimp [edgeKronGen]
    let lab0 : (a : Fin n) → (b : Fin n) → Fin (partialQGen Q ([] : List (Fin n × Fin n)) a b) :=
      fun _ _ => ⟨0, Nat.one_pos⟩
    let f_nil : ∀ v : Fin n,
        K →ₗ[K] (((b : Fin n) → Fin (partialQGen Q ([] : List (Fin n × Fin n)) v b)) → K) :=
      fun v =>
        { toFun := fun (c : K) => c • (Pi.single (lab0 v) (1 : K) :
            ((b : Fin n) → Fin (partialQGen Q ([] : List (Fin n × Fin n)) v b)) → K)
          map_add' := fun x y => add_smul x y _
          map_smul' := fun r x => smul_assoc r x _ }
    have ht : PiTensorProduct.map f_nil (tprod K (fun _ : Fin n => (1 : K))) =
        (wt K (partialQGen Q ([] : List (Fin n × Fin n)))).t := by
      rw [PiTensorProduct.map_tprod]
      have hfilt : Finset.univ.filter
          (fun lab : (a : Fin n) → (b : Fin n) →
              Fin (partialQGen Q ([] : List (Fin n × Fin n)) a b) =>
            IsSymmLabel lab) = {lab0} := by
        ext lab
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro _; funext a b; ext
          have h1 : partialQGen Q ([] : List (Fin n × Fin n)) a b = 1 := rfl
          have h2 := (lab a b).2
          omega
        · rintro rfl a b; rfl
      change tprod K (fun v => (1 : K) • (Pi.single (lab0 v) (1 : K) :
          ((b : Fin n) → Fin (partialQGen Q ([] : List (Fin n × Fin n)) v b)) → K)) =
        ∑ lab ∈ Finset.univ.filter
          (fun lab : (a : Fin n) → (b : Fin n) →
              Fin (partialQGen Q ([] : List (Fin n × Fin n)) a b) =>
            IsSymmLabel lab),
          tprod K (fun v => (Pi.single (lab v) (1 : K) :
            ((b : Fin n) → Fin (partialQGen Q ([] : List (Fin n × Fin n)) v b)) → K))
      rw [hfilt, Finset.sum_singleton]
      congr 1; funext v; simp
    exact ⟨f_nil, ht⟩
  | cons p rest ih =>
    rcases p with ⟨i, j⟩
    rw [List.nodup_cons] at hnd
    have hij : i < j := hlt (i, j) List.mem_cons_self
    have hrest_lt : ∀ q ∈ rest, q.1 < q.2 := fun q hq => hlt q (List.mem_cons_of_mem _ hq)
    exact TensorObj.Restrict.trans
      (wt_partialQGen_cons_restrict Q hQ i j hij rest hrest_lt hnd.1)
      (kron_restrict_right' (edgeTensor K i j (Q i j)) (ih hnd.2 hrest_lt))

lemma gammaF_bddAbove {K : Type u} [Field K] {n : ℕ} (hn : 1 < n)
    (W : Matrix (Fin n) (Fin n) ℝ) :
    BddAbove (Set.range fun φ : Spec K n hn =>
      ∑ i : Fin n, ∑ j : Fin n, if i < j then W i j * specWeight φ i j else 0) := by
  refine ⟨∑ i : Fin n, ∑ j : Fin n, if i < j then |W i j| else 0, ?_⟩
  rintro _ ⟨φ, rfl⟩
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  split_ifs with hij
  · have hb := GTCP4Base.specWeight_bounds hn φ hij.ne
    calc W i j * specWeight φ i j ≤ |W i j| * specWeight φ i j :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hb.1
      _ ≤ |W i j| * 1 := mul_le_mul_of_nonneg_left hb.2 (abs_nonneg _)
      _ = |W i j| := mul_one _
  · exact le_rfl

private lemma wt_upper_edgeKron_restrict {K : Type u} [Field K] {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℕ) (hQ : IsDimMatrix Q) :
    let upperPairs : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.1 < p.2
    TensorObj.Restrict (wt K Q) (edgeKronGen K Q upperPairs.toList) := by
  intro upperPairs
  let P : List (Fin n × Fin n) := upperPairs.toList
  have hPQ : partialQGen Q P = Q := by
    funext a b
    dsimp [partialQGen, P, upperPairs]
    simp only [Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases lt_trichotomy a b with h | rfl | h
    · rw [if_pos (.inl h)]
    · simp [hQ.2.2 a]
    · rw [if_pos (.inr h)]
  have h1 := wt_partialQGen_restrict_edgeKronGen (K := K) Q hQ P (Finset.nodup_toList upperPairs)
    fun p hp => (Finset.mem_filter.mp (Finset.mem_toList.mp hp)).2
  exact (congrArg (fun M => TensorObj.Restrict (wt K M) (edgeKronGen K Q P)) hPQ).mp h1

private lemma spec_wt_le_pow_gammaF {K : Type u} [Field K] {n : ℕ} (hn1 : 1 < n)
    {Q : Matrix (Fin n) (Fin n) ℕ} (hQ : IsDimMatrix Q) (φ : Spec K n hn1) :
    φ (TensorQ.toQ (wt K Q)) ≤ (2 : ℝ) ^ gammaF K hn1 (logWeight Q) := by
  let upperPairs : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.1 < p.2
  let P : List (Fin n × Fin n) := upperPairs.toList
  have hrest : TensorObj.Restrict (wt K Q) (edgeKronGen K Q P) :=
    wt_upper_edgeKron_restrict Q hQ
  have hleQ : (TensorQ.tensorStrassen K n hn1).le
      (TensorQ.toQ (wt K Q)) (TensorQ.toQ (edgeKronGen K Q P)) :=
    (TensorQ.le_toQ (wt K Q) (edgeKronGen K Q P)).mpr hrest
  have hφ_le : φ (TensorQ.toQ (wt K Q)) ≤ φ (TensorQ.toQ (edgeKronGen K Q P)) :=
    φ.monotone' hleQ
  have hprod_eq : φ (TensorQ.toQ (edgeKronGen K Q P)) =
      ∏ p ∈ upperPairs, φ (TensorQ.toQ (edgeTensor K p.1 p.2 (Q p.1 p.2))) := by
    rw [toQ_edgeKronGen, map_list_prod, List.map_map]
    rw [← Multiset.prod_coe (List.map _ P), ← Multiset.map_coe]
    congr 1
    exact Multiset.map_congr (Finset.coe_toList upperPairs) fun _ _ => rfl
  have hterm_pow : ∀ p ∈ upperPairs,
      φ (TensorQ.toQ (edgeTensor K p.1 p.2 (Q p.1 p.2))) =
        (2 : ℝ) ^ (logWeight Q p.1 p.2 * specWeight φ p.1 p.2) := fun p hp => by
    have hq_pos : 0 < Q p.1 p.2 := hQ.2.1 p.1 p.2
    rw [GTCP4Base.spec_edgeTensor_pow hn1 φ (Finset.mem_filter.mp hp).2.ne hq_pos]
    have hqR : (Q p.1 p.2 : ℝ) = (2 : ℝ) ^ logWeight Q p.1 p.2 :=
      (Real.rpow_logb zero_lt_two (by norm_num) (by exact_mod_cast hq_pos)).symm
    conv_lhs => rw [hqR, ← Real.rpow_mul (by norm_num)]
  have hprod_pow : (∏ p ∈ upperPairs, φ (TensorQ.toQ (edgeTensor K p.1 p.2 (Q p.1 p.2)))) =
      (2 : ℝ) ^ (∑ p ∈ upperPairs, logWeight Q p.1 p.2 * specWeight φ p.1 p.2) := by
    rw [Finset.prod_congr rfl hterm_pow, Real.rpow_sum_of_pos zero_lt_two]
  have hsum_eq : ∑ p ∈ upperPairs, logWeight Q p.1 p.2 * specWeight φ p.1 p.2 =
      ∑ i : Fin n, ∑ j : Fin n, if i < j then logWeight Q i j * specWeight φ i j else 0 := by
    dsimp [upperPairs]
    rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
  have hle_gam : ∑ i : Fin n, ∑ j : Fin n,
        (if i < j then logWeight Q i j * specWeight φ i j else 0) ≤
      gammaF K hn1 (logWeight Q) :=
    le_ciSup (gammaF_bddAbove hn1 (logWeight Q)) φ
  rw [hprod_eq, hprod_pow, hsum_eq] at hφ_le
  exact hφ_le.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hle_gam)

lemma log_aR_wt_le_gammaF {K : Type u} [Field K] {n : ℕ} (hn : 2 ≤ n)
    (hn1 : 1 < n := by omega)
    {Q : Matrix (Fin n) (Fin n) ℕ} (hQ : IsDimMatrix Q) :
    Real.logb 2 (MME.tensorAsymptoticRank (wt K Q)) ≤ gammaF K hn1 (logWeight Q) := by
  have hS₀ : ({⟨0, by omega⟩} : Finset (Fin n)) ≠ Finset.univ := fun h => by
    have h1 : (⟨1, by omega⟩ : Fin n) ∈ ({⟨0, by omega⟩} : Finset (Fin n)) :=
      h ▸ Finset.mem_univ _
    simp at h1
  have hX_pos : 0 < MME.tensorAsymptoticRank (wt K Q) :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos zero_lt_two _)
      (wt_cut_lower_bound hn hQ {⟨0, by omega⟩} (Finset.singleton_nonempty _) hS₀).1
  rw [Real.logb_le_iff_le_rpow (by norm_num) hX_pos]
  rw [MME.TensorQ.tensorAsymptoticRank_eq hn1 (wt K Q), MME.mme_strassen_duality]
  have : Nonempty (Spec K n hn1) :=
    MME.mme_spectrum_nonempty (MME.TensorQ.tensorStrassen K n hn1)
  exact ciSup_le fun φ => spec_wt_le_pow_gammaF hn1 hQ φ

/-! ### 3. Reverse Edge-Tensor Factorization and Spectral Triangle Inequality -/

private noncomputable def eBasisVec' {K : Type u} [Field K] {n : ℕ}
    (i j : Fin n) (M : ℕ) (v : Fin n) (x : (b : Fin n) → Fin (edgeDim i j M v b)) :
    (edgeTensor K i j M).V v :=
  Pi.single x (1 : K)

private noncomputable def partialQGenRevMap (K : Type u) [Field K] {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℕ) (hQ : IsDimMatrix Q)
    (i j : Fin n) (rest : List (Fin n × Fin n)) (v : Fin n) :
    (wt K (partialQGen Q ((i, j) :: rest))).V v →ₗ[K]
      ((edgeTensor K i j (Q i j)).V v ⊗[K] (wt K (partialQGen Q rest)).V v) :=
  { toFun := fun (g' : ((b : Fin n) → Fin (partialQGen Q ((i, j) :: rest) v b)) → K) =>
      ∑ fe : ((b : Fin n) → Fin (edgeDim i j (Q i j) v b)),
        ∑ fr : ((b : Fin n) → Fin (partialQGen Q rest v b)),
          g' (partialQGenCombFn Q hQ i j rest v fe fr) •
            (eBasisVec' i j (Q i j) v fe ⊗ₜ[K]
              wtBasisVec' (partialQGen Q rest) v fr)
    map_add' := fun (x y : ((b : Fin n) → Fin (partialQGen Q ((i, j) :: rest) v b)) → K) => by
      change (∑ fe, ∑ fr, (x _ + y _) • _) = (∑ fe, ∑ fr, x _ • _) + ∑ fe, ∑ fr, y _ • _
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun fe _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun fr _ => ?_
      exact add_smul _ _ _
    map_smul' := fun r (x : ((b : Fin n) → Fin (partialQGen Q ((i, j) :: rest) v b)) → K) => by
      change (∑ fe, ∑ fr, (r * x _) • _) = r • ∑ fe, ∑ fr, x _ • _
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun fe _ => ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun fr _ => ?_
      exact (smul_smul r _ _).symm }

private lemma partialQGenRevMap_single (K : Type u) [Field K] {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℕ) (hQ : IsDimMatrix Q)
    (i j : Fin n) (hij : i < j) (rest : List (Fin n × Fin n))
    (hrest_lt : ∀ p ∈ rest, p.1 < p.2) (hnot : (i, j) ∉ rest) (v : Fin n)
    (fe₀ : (b : Fin n) → Fin (edgeDim i j (Q i j) v b))
    (fr₀ : (b : Fin n) → Fin (partialQGen Q rest v b)) :
    partialQGenRevMap K Q hQ i j rest v
        (wtBasisVec' (K := K) (partialQGen Q ((i, j) :: rest)) v
          (partialQGenCombFn Q hQ i j rest v fe₀ fr₀)) =
      eBasisVec' (K := K) i j (Q i j) v fe₀ ⊗ₜ[K]
        wtBasisVec' (K := K) (partialQGen Q rest) v fr₀ := by
  change (∑ fe : ((b : Fin n) → Fin (edgeDim i j (Q i j) v b)),
      ∑ fr : ((b : Fin n) → Fin (partialQGen Q rest v b)),
        (Pi.single (partialQGenCombFn Q hQ i j rest v fe₀ fr₀) (1 : K) :
          ((b : Fin n) → Fin (partialQGen Q ((i, j) :: rest) v b)) → K)
            (partialQGenCombFn Q hQ i j rest v fe fr) •
          (eBasisVec' (K := K) i j (Q i j) v fe ⊗ₜ[K]
            wtBasisVec' (K := K) (partialQGen Q rest) v fr)) = _
  rw [Finset.sum_eq_single fe₀]
  · rw [Finset.sum_eq_single fr₀]
    · rw [Pi.single_eq_same]; exact one_smul K _
    · intro fr _ hfr
      have hne : partialQGenCombFn Q hQ i j rest v fe₀ fr ≠
          partialQGenCombFn Q hQ i j rest v fe₀ fr₀ := fun heq => by
        have hpair := (partialQGenSplit_iff Q hQ i j hij rest hrest_lt hnot v fe₀ fr₀
          (partialQGenCombFn Q hQ i j rest v fe₀ fr)).mpr heq
        have hself := (partialQGenSplit_iff Q hQ i j hij rest hrest_lt hnot v fe₀ fr
          (partialQGenCombFn Q hQ i j rest v fe₀ fr)).mpr rfl
        exact hfr (hself.2.symm.trans hpair.2)
      rw [Pi.single_eq_of_ne hne]; exact zero_smul K _
    · intro hnot; exact absurd (Finset.mem_univ fr₀) hnot
  · intro fe _ hfe
    refine Finset.sum_eq_zero fun fr _ => ?_
    have hne : partialQGenCombFn Q hQ i j rest v fe fr ≠
        partialQGenCombFn Q hQ i j rest v fe₀ fr₀ := fun heq => by
      have hpair := (partialQGenSplit_iff Q hQ i j hij rest hrest_lt hnot v fe₀ fr₀
        (partialQGenCombFn Q hQ i j rest v fe fr)).mpr heq
      have hself := (partialQGenSplit_iff Q hQ i j hij rest hrest_lt hnot v fe fr
        (partialQGenCombFn Q hQ i j rest v fe fr)).mpr rfl
      exact hfe (hself.1.symm.trans hpair.1)
    rw [Pi.single_eq_of_ne hne]; exact zero_smul K _
  · intro hnot; exact absurd (Finset.mem_univ fe₀) hnot

private lemma kron_restrict_right_rev {K : Type u} [Field K] {d : ℕ}
    (A : TensorObj K d) {B C : TensorObj K d} (hBC : TensorObj.Restrict B C) :
    TensorObj.Restrict (A.kron B) (A.kron C) :=
  kron_restrict_right' A hBC

open scoped Classical in
private lemma edgeKronGen_cons_restrict_wt {K : Type u} [Field K] {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℕ) (hQ : IsDimMatrix Q)
    (i j : Fin n) (hij : i < j) (rest : List (Fin n × Fin n))
    (hrest_lt : ∀ p ∈ rest, p.1 < p.2) (hnot : (i, j) ∉ rest) :
    TensorObj.Restrict
      (TensorObj.kron (edgeTensor K i j (Q i j)) (wt K (partialQGen Q rest)))
      (wt K (partialQGen Q ((i, j) :: rest))) := by
  have hQr_pos : ∀ a b : Fin n, 0 < partialQGen Q rest a b := fun a b => by
    dsimp [partialQGen]; split_ifs; exact hQ.2.1 a b; exact Nat.one_pos
  have hji_not : (j, i) ∉ rest := fun h => absurd (hrest_lt (j, i) h) (lt_asymm hij)
  refine ⟨partialQGenRevMap K Q hQ i j rest, ?_⟩
  change PiTensorProduct.map (partialQGenRevMap K Q hQ i j rest)
      (wt K (partialQGen Q ((i, j) :: rest))).t =
      interchange (edgeTensor K i j (Q i j)).t (wt K (partialQGen Q rest)).t
  rw [GTCP4Base.edgeTensor_t_eq' i j hij.ne]
  let SymmR := Finset.univ.filter
    (fun lab : (a : Fin n) → (b : Fin n) → Fin (partialQGen Q rest a b) => IsSymmLabel lab)
  let Symm' := Finset.univ.filter
    (fun lab : (a : Fin n) → (b : Fin n) → Fin (partialQGen Q ((i, j) :: rest) a b) =>
      IsSymmLabel lab)
  have hwtR : (wt K (partialQGen Q rest)).t =
      ∑ lab ∈ SymmR, tprod K (fun v => wtBasisVec' (K := K) (partialQGen Q rest) v (lab v)) := rfl
  have hwt' : (wt K (partialQGen Q ((i, j) :: rest))).t =
      ∑ lab' ∈ Symm',
        tprod K (fun v => wtBasisVec' (K := K) (partialQGen Q ((i, j) :: rest)) v (lab' v)) := rfl
  rw [hwtR, hwt', lm_sum]
  have hsum_inter :
      interchange (∑ c : Fin (Q i j), tprod K (GTCP4Base.eEdge' (K := K) i j c))
          (∑ lab ∈ SymmR, tprod K (fun v => wtBasisVec' (K := K) (partialQGen Q rest) v (lab v))) =
        ∑ p ∈ (Finset.univ : Finset (Fin (Q i j))) ×ˢ SymmR,
          interchange (tprod K (GTCP4Base.eEdge' (K := K) i j p.1))
            (tprod K (fun v => wtBasisVec' (K := K) (partialQGen Q rest) v (p.2 v))) := by
    conv_lhs => arg 1; rw [lm_sum]
    rw [LinearMap.sum_apply]
    simp_rw [lm_sum]
    exact (Finset.sum_product' _ _ _).symm
  rw [hsum_inter]
  have hterm_eq : ∀ p ∈ (Finset.univ : Finset (Fin (Q i j))) ×ˢ SymmR,
      PiTensorProduct.map (partialQGenRevMap K Q hQ i j rest)
          (tprod K (fun v => wtBasisVec' (K := K) (partialQGen Q ((i, j) :: rest)) v
            (partialQGenCombFn Q hQ i j rest v (GTCP4Base.edgeLab' i j p.1 v) (p.2 v)))) =
        interchange (tprod K (GTCP4Base.eEdge' (K := K) i j p.1))
          (tprod K (fun v => wtBasisVec' (K := K) (partialQGen Q rest) v (p.2 v))) := fun p _ => by
    rw [PiTensorProduct.map_tprod, GTCP4Base.interchange_tprod']
    congr 1; funext v
    exact partialQGenRevMap_single K Q hQ i j hij rest hrest_lt hnot v
      (GTCP4Base.edgeLab' i j p.1 v) (p.2 v)
  rw [← wt_partialQGen_cons_sum_bij Q hQ i j hij rest hrest_lt hnot
    (fun lab' => PiTensorProduct.map (partialQGenRevMap K Q hQ i j rest)
      (tprod K (fun v => wtBasisVec' (K := K) (partialQGen Q ((i, j) :: rest)) v (lab' v))))]
  exact Finset.sum_congr rfl hterm_eq
open scoped Classical in
lemma edgeKronGen_restrict_wt_partialQGen {K : Type u} [Field K] {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℕ) (hQ : IsDimMatrix Q)
    (P : List (Fin n × Fin n)) (hnd : P.Nodup) (hlt : ∀ p ∈ P, p.1 < p.2) :
    TensorObj.Restrict (edgeKronGen K Q P) (wt K (partialQGen Q P)) := by
  induction P with
  | nil =>
    dsimp [edgeKronGen]
    let lab0 : (a : Fin n) → (b : Fin n) → Fin (partialQGen Q ([] : List (Fin n × Fin n)) a b) :=
      fun _ _ => ⟨0, Nat.one_pos⟩
    let f_nil : ∀ v : Fin n,
        (wt K (partialQGen Q ([] : List (Fin n × Fin n)))).V v →ₗ[K]
          (TensorObj.oneObj (K := K) (d := n)).V v :=
      fun v =>
        { toFun := fun (g : ((b : Fin n) → Fin (partialQGen Q ([] : List (Fin n × Fin n)) v b)) → K) =>
            g (lab0 v)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
    have hfilt : Finset.univ.filter
        (fun lab : (a : Fin n) → (b : Fin n) →
            Fin (partialQGen Q ([] : List (Fin n × Fin n)) a b) =>
          IsSymmLabel lab) = {lab0} := by
      ext lab
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro _; funext a b; ext
        have h1 : partialQGen Q ([] : List (Fin n × Fin n)) a b = 1 := rfl
        have h2 := (lab a b).2
        omega
      · rintro rfl a b; rfl
    have hwt0 : (wt K (partialQGen Q ([] : List (Fin n × Fin n)))).t =
        tprod K (fun v => (Pi.single (lab0 v) (1 : K) :
          (wt K (partialQGen Q ([] : List (Fin n × Fin n)))).V v)) := by
      change ∑ lab ∈ Finset.univ.filter
          (fun lab : (a : Fin n) → (b : Fin n) →
              Fin (partialQGen Q ([] : List (Fin n × Fin n)) a b) =>
            IsSymmLabel lab),
          tprod K (fun v => (Pi.single (lab v) (1 : K) :
            (wt K (partialQGen Q ([] : List (Fin n × Fin n)))).V v)) = _
      rw [hfilt, Finset.sum_singleton]
    refine ⟨f_nil, ?_⟩
    rw [hwt0]
    erw [PiTensorProduct.map_tprod]
    have ht1 : (TensorObj.oneObj (K := K) (d := n)).t = tprod K (fun _ => (1 : K)) := rfl
    rw [ht1]
    congr 1; funext v
    change (Pi.single (lab0 v) (1 : K) :
      ((b : Fin n) → Fin (partialQGen Q ([] : List (Fin n × Fin n)) v b)) → K) (lab0 v) = 1
    exact Pi.single_eq_same _ _
  | cons p rest ih =>
    rcases p with ⟨i, j⟩
    rw [List.nodup_cons] at hnd
    have hij : i < j := hlt (i, j) List.mem_cons_self
    have hrest_lt : ∀ q ∈ rest, q.1 < q.2 := fun q hq => hlt q (List.mem_cons_of_mem _ hq)
    exact TensorObj.Restrict.trans
      (kron_restrict_right_rev (edgeTensor K i j (Q i j)) (ih hnd.2 hrest_lt))
      (edgeKronGen_cons_restrict_wt Q hQ i j hij rest hrest_lt hnd.1)

lemma edgeKron_upper_restrict_wt {K : Type u} [Field K] {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℕ) (hQ : IsDimMatrix Q) :
    let upperPairs : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.1 < p.2
    TensorObj.Restrict (edgeKronGen K Q upperPairs.toList) (wt K Q) := by
  intro upperPairs
  let P : List (Fin n × Fin n) := upperPairs.toList
  have hPQ : partialQGen Q P = Q := by
    funext a b
    dsimp [partialQGen, P, upperPairs]
    simp only [Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases lt_trichotomy a b with h | rfl | h
    · rw [if_pos (.inl h)]
    · simp [hQ.2.2 a]
    · rw [if_pos (.inr h)]
  have h1 := edgeKronGen_restrict_wt_partialQGen (K := K) Q hQ P (Finset.nodup_toList upperPairs)
    fun p hp => (Finset.mem_filter.mp (Finset.mem_toList.mp hp)).2
  exact (congrArg (fun M => TensorObj.Restrict (edgeKronGen K Q P) (wt K M)) hPQ).mp h1

private lemma edgeDim_pos {n : ℕ} (i j : Fin n) {q : ℕ} (hq : 0 < q) (v b : Fin n) :
    0 < edgeDim i j q v b := by
  dsimp [edgeDim]; split_ifs <;> omega

private lemma edgeDim_two_eq_one {n : ℕ} {i j v b : Fin n} (hij : i ≠ j)
    (h : (v ≠ i ∧ v ≠ j) ∨ (v = i ∧ b ≠ j) ∨ (v = j ∧ b ≠ i)) :
    edgeDim i j 2 v b = 1 := by
  dsimp [edgeDim]
  rw [if_neg]
  rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
  · rcases h with ⟨hvi, _⟩ | ⟨_, hbj⟩ | ⟨hvj, _⟩
    · exact hvi h1
    · exact hbj h2
    · exact hij (h1.symm.trans hvj)
  · rcases h with ⟨_, hvj⟩ | ⟨hvi, _⟩ | ⟨_, hbi⟩
    · exact hvj h1
    · exact hij (hvi.symm.trans h1)
    · exact hbi h2

private noncomputable def triEdgeMapI (K : Type u) [Field K] {n : ℕ}
    (i j k v : Fin n) (hvi : v = i) :
    (((b : Fin n) → Fin (edgeDim i k 2 v b)) → K) ⊗[K]
      (((b : Fin n) → Fin (edgeDim k j 2 v b)) → K) →ₗ[K]
    (((b : Fin n) → Fin (edgeDim i j 2 v b)) → K) :=
  TensorProduct.lift
    { toFun := fun g₁ =>
        { toFun := fun g₂ p =>
            g₁ (fun b => if hb : b = k then
                Fin.cast (by dsimp only [edgeDim]; rw [if_pos (.inl ⟨hvi, rfl⟩), if_pos (.inl ⟨hvi, hb⟩)] :
                  edgeDim i j 2 v j = edgeDim i k 2 v b) (p j)
              else ⟨0, edgeDim_pos i k (by norm_num) v _⟩) *
            g₂ (fun _ => ⟨0, edgeDim_pos k j (by norm_num) v _⟩)
          map_add' := fun x y => by funext p; dsimp; ring
          map_smul' := fun c x => by funext p; dsimp; ring }
      map_add' := fun x y => by apply LinearMap.ext; intro g₂; funext p; dsimp; ring
      map_smul' := fun c x => by apply LinearMap.ext; intro g₂; funext p; dsimp; ring }

private noncomputable def triEdgeMapJ (K : Type u) [Field K] {n : ℕ}
    (i j k v : Fin n) (hvj : v = j) :
    (((b : Fin n) → Fin (edgeDim i k 2 v b)) → K) ⊗[K]
      (((b : Fin n) → Fin (edgeDim k j 2 v b)) → K) →ₗ[K]
    (((b : Fin n) → Fin (edgeDim i j 2 v b)) → K) :=
  TensorProduct.lift
    { toFun := fun g₁ =>
        { toFun := fun g₂ p =>
            g₁ (fun _ => ⟨0, edgeDim_pos i k (by norm_num) v _⟩) *
            g₂ (fun b => if hb : b = k then
                Fin.cast (by dsimp only [edgeDim]; rw [if_pos (.inr ⟨hvj, rfl⟩), if_pos (.inr ⟨hvj, hb⟩)] :
                  edgeDim i j 2 v i = edgeDim k j 2 v b) (p i)
              else ⟨0, edgeDim_pos k j (by norm_num) v _⟩)
          map_add' := fun x y => by funext p; dsimp; ring
          map_smul' := fun c x => by funext p; dsimp; ring }
      map_add' := fun x y => by apply LinearMap.ext; intro g₂; funext p; dsimp; ring
      map_smul' := fun c x => by apply LinearMap.ext; intro g₂; funext p; dsimp; ring }

private noncomputable def triEdgeMapK (K : Type u) [Field K] {n : ℕ}
    (i j k v : Fin n) :
    (((b : Fin n) → Fin (edgeDim i k 2 v b)) → K) ⊗[K]
      (((b : Fin n) → Fin (edgeDim k j 2 v b)) → K) →ₗ[K]
    (((b : Fin n) → Fin (edgeDim i j 2 v b)) → K) :=
  TensorProduct.lift
    { toFun := fun g₁ =>
        { toFun := fun g₂ _p => ∑ c : Fin 2,
            g₁ (GTCP4Base.edgeLab' i k c v) * g₂ (GTCP4Base.edgeLab' k j c v)
          map_add' := fun x y => by
            funext p; dsimp; rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun c _ => ?_; ring
          map_smul' := fun α x => by
            funext p; dsimp; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun c _ => ?_; ring }
      map_add' := fun x y => by
        apply LinearMap.ext; intro g₂; funext p; dsimp; rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun c _ => ?_; ring
      map_smul' := fun α x => by
        apply LinearMap.ext; intro g₂; funext p; dsimp; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_; ring }

private noncomputable def triEdgeMapOther (K : Type u) [Field K] {n : ℕ}
    (i j k v : Fin n) :
    (((b : Fin n) → Fin (edgeDim i k 2 v b)) → K) ⊗[K]
      (((b : Fin n) → Fin (edgeDim k j 2 v b)) → K) →ₗ[K]
    (((b : Fin n) → Fin (edgeDim i j 2 v b)) → K) :=
  TensorProduct.lift
    { toFun := fun g₁ =>
        { toFun := fun g₂ _p =>
            g₁ (fun _ => ⟨0, edgeDim_pos i k (by norm_num) v _⟩) *
            g₂ (fun _ => ⟨0, edgeDim_pos k j (by norm_num) v _⟩)
          map_add' := fun x y => by funext p; dsimp; ring
          map_smul' := fun c x => by funext p; dsimp; ring }
      map_add' := fun x y => by apply LinearMap.ext; intro g₂; funext p; dsimp; ring
      map_smul' := fun c x => by apply LinearMap.ext; intro g₂; funext p; dsimp; ring }

private noncomputable def triEdgeMap (K : Type u) [Field K] {n : ℕ}
    (i j k : Fin n) (_hij : i ≠ j) (_hik : i ≠ k) (_hjk : j ≠ k) (v : Fin n) :
    (((b : Fin n) → Fin (edgeDim i k 2 v b)) → K) ⊗[K]
      (((b : Fin n) → Fin (edgeDim k j 2 v b)) → K) →ₗ[K]
    (((b : Fin n) → Fin (edgeDim i j 2 v b)) → K) :=
  if hvi : v = i then triEdgeMapI K i j k v hvi
  else if hvj : v = j then triEdgeMapJ K i j k v hvj
  else if _hvk : v = k then triEdgeMapK K i j k v
  else triEdgeMapOther K i j k v

lemma edgeTensor_triangle_restrict {K : Type u} [Field K] {n : ℕ}
    {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    TensorObj.Restrict (edgeTensor K i j 2)
      ((edgeTensor K i k 2).kron (edgeTensor K k j 2)) := by
  let f : ∀ v : Fin n,
      ((edgeTensor K i k 2).V v ⊗[K] (edgeTensor K k j 2).V v) →ₗ[K]
        (edgeTensor K i j 2).V v :=
    fun v => triEdgeMap K i j k hij hik hjk v
  refine ⟨f, ?_⟩
  change PiTensorProduct.map f
      (interchange (edgeTensor K i k 2).t (edgeTensor K k j 2).t) = (edgeTensor K i j 2).t
  rw [GTCP4Base.edgeTensor_t_eq' i k hik, GTCP4Base.edgeTensor_t_eq' k j hjk.symm,
    GTCP4Base.edgeTensor_t_eq' i j hij]
  have hsum_inter :
      interchange (∑ c₁ : Fin 2, tprod K (GTCP4Base.eEdge' (K := K) i k c₁))
          (∑ c₂ : Fin 2, tprod K (GTCP4Base.eEdge' (K := K) k j c₂)) =
        ∑ p : Fin 2 × Fin 2,
          interchange (tprod K (GTCP4Base.eEdge' (K := K) i k p.1))
            (tprod K (GTCP4Base.eEdge' (K := K) k j p.2)) := by
    conv_lhs => arg 1; rw [lm_sum]
    rw [LinearMap.sum_apply]
    simp_rw [lm_sum]
    exact (Fintype.sum_prod_type' _).symm
  rw [hsum_inter, lm_sum, Fintype.sum_prod_type]
  have hne_kill : ∀ c₁ c₂ : Fin 2, c₁ ≠ c₂ →
      PiTensorProduct.map f
        (interchange (tprod K (GTCP4Base.eEdge' (K := K) i k c₁))
          (tprod K (GTCP4Base.eEdge' (K := K) k j c₂))) = 0 := by
    intro c₁ c₂ hne
    rw [GTCP4Base.interchange_tprod', PiTensorProduct.map_tprod]
    refine (PiTensorProduct.tprod K).map_coord_zero k ?_
    funext p
    change triEdgeMap K i j k hij hik hjk k _ p = 0
    dsimp only [triEdgeMap]
    rw [dif_neg hik.symm, dif_neg hjk.symm, dif_pos rfl]
    dsimp only [triEdgeMapK]
    change (∑ c : Fin 2,
      (Pi.single (GTCP4Base.edgeLab' i k c₁ k) (1 : K) :
          ((b : Fin n) → Fin (edgeDim i k 2 k b)) → K) (GTCP4Base.edgeLab' i k c k) *
      (Pi.single (GTCP4Base.edgeLab' k j c₂ k) (1 : K) :
          ((b : Fin n) → Fin (edgeDim k j 2 k b)) → K) (GTCP4Base.edgeLab' k j c k)) = 0
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases hc1 : c = c₁
    · subst hc1
      have hc2 : GTCP4Base.edgeLab' k j c k ≠ GTCP4Base.edgeLab' k j c₂ k := fun heq => by
        have hv := congrArg Fin.val (congrFun heq j)
        dsimp [GTCP4Base.edgeLab'] at hv
        rw [dif_pos ⟨rfl, rfl⟩, dif_pos ⟨rfl, rfl⟩] at hv
        exact hne (Fin.ext hv)
      rw [Pi.single_eq_of_ne hc2, mul_zero]
    · have hc1' : GTCP4Base.edgeLab' i k c k ≠ GTCP4Base.edgeLab' i k c₁ k := fun heq => by
        have hv := congrArg Fin.val (congrFun heq i)
        dsimp [GTCP4Base.edgeLab'] at hv
        rw [dif_neg (fun h => hik h.1.symm), dif_pos ⟨rfl, rfl⟩,
          dif_neg (fun h => hik h.1.symm), dif_pos ⟨rfl, rfl⟩] at hv
        exact hc1 (Fin.ext hv)
      rw [Pi.single_eq_of_ne hc1', zero_mul]
  have heq_hit : ∀ c : Fin 2,
      PiTensorProduct.map f
        (interchange (tprod K (GTCP4Base.eEdge' (K := K) i k c))
          (tprod K (GTCP4Base.eEdge' (K := K) k j c))) =
        tprod K (GTCP4Base.eEdge' (K := K) i j c) := by
    intro c
    rw [GTCP4Base.interchange_tprod', PiTensorProduct.map_tprod]
    congr 1; funext v; funext p
    change triEdgeMap K i j k hij hik hjk v _ p = _
    dsimp only [triEdgeMap]
    by_cases hvi : v = i
    · rw [dif_pos hvi]; dsimp only [triEdgeMapI]
      change (Pi.single (GTCP4Base.edgeLab' i k c v) (1 : K) :
            ((b : Fin n) → Fin (edgeDim i k 2 v b)) → K) _ *
          (Pi.single (GTCP4Base.edgeLab' k j c v) (1 : K) :
            ((b : Fin n) → Fin (edgeDim k j 2 v b)) → K) _ =
        (Pi.single (GTCP4Base.edgeLab' i j c v) (1 : K) :
          ((b : Fin n) → Fin (edgeDim i j 2 v b)) → K) p
      have h2_eq : (fun _ : Fin n => (⟨0, edgeDim_pos k j (by norm_num) v _⟩ :
            Fin (edgeDim k j 2 v _))) = GTCP4Base.edgeLab' k j c v := by
        funext b; ext
        have hdim : edgeDim k j 2 v b = 1 := edgeDim_two_eq_one hjk.symm (.inl ⟨fun h => hik (hvi.symm.trans h), fun h => hij (hvi.symm.trans h)⟩)
        have hlt := (GTCP4Base.edgeLab' k j c v b).2; omega
      rw [h2_eq, Pi.single_eq_same, mul_one]
      have hiff : (fun b => if hb : b = k then
            Fin.cast (by dsimp [edgeDim]; rw [if_pos (.inl ⟨hvi, rfl⟩), if_pos (.inl ⟨hvi, hb⟩)] :
              edgeDim i j 2 v j = edgeDim i k 2 v b) (p j)
          else ⟨0, edgeDim_pos i k (by norm_num) v _⟩) = GTCP4Base.edgeLab' i k c v ↔
          p = GTCP4Base.edgeLab' i j c v := by
        constructor
        · intro h
          funext b; ext
          by_cases hbj : b = j
          · rw [hbj]
            have hv := congrArg Fin.val (congrFun h k)
            rw [dif_pos rfl] at hv
            dsimp [GTCP4Base.edgeLab'] at hv ⊢
            rw [dif_pos ⟨hvi, rfl⟩] at hv ⊢
            simp only [Fin.val_cast] at hv; exact hv
          · have hdim : edgeDim i j 2 v b = 1 := edgeDim_two_eq_one hij (.inr (.inl ⟨hvi, hbj⟩))
            have hlt1 := (p b).2; have hlt2 := (GTCP4Base.edgeLab' i j c v b).2; omega
        · intro h; subst h
          funext b; ext
          by_cases hbk : b = k
          · rw [dif_pos hbk]; simp only [Fin.val_cast]; rw [hbk]
            dsimp [GTCP4Base.edgeLab']
            rw [dif_pos ⟨hvi, rfl⟩, dif_pos ⟨hvi, rfl⟩]; rfl
          · rw [dif_neg hbk]
            have hdim : edgeDim i k 2 v b = 1 := edgeDim_two_eq_one hik (.inr (.inl ⟨hvi, hbk⟩))
            have hlt := (GTCP4Base.edgeLab' i k c v b).2; omega
      rw [Pi.single_apply, Pi.single_apply]
      exact if_congr hiff rfl rfl
    · by_cases hvj : v = j
      · rw [dif_neg hvi, dif_pos hvj]; dsimp only [triEdgeMapJ]
        change (Pi.single (GTCP4Base.edgeLab' i k c v) (1 : K) :
              ((b : Fin n) → Fin (edgeDim i k 2 v b)) → K) _ *
            (Pi.single (GTCP4Base.edgeLab' k j c v) (1 : K) :
              ((b : Fin n) → Fin (edgeDim k j 2 v b)) → K) _ =
          (Pi.single (GTCP4Base.edgeLab' i j c v) (1 : K) :
            ((b : Fin n) → Fin (edgeDim i j 2 v b)) → K) p
        have h1_eq : (fun _ : Fin n => (⟨0, edgeDim_pos i k (by norm_num) v _⟩ :
              Fin (edgeDim i k 2 v _))) = GTCP4Base.edgeLab' i k c v := by
          funext b; ext
          have hdim : edgeDim i k 2 v b = 1 := edgeDim_two_eq_one hik (.inl ⟨fun h => hij (h.symm.trans hvj), fun h => hjk (hvj.symm.trans h)⟩)
          have hlt := (GTCP4Base.edgeLab' i k c v b).2; omega
        rw [h1_eq, Pi.single_eq_same, one_mul]
        have hiff : (fun b => if hb : b = k then
              Fin.cast (by dsimp [edgeDim]; rw [if_pos (.inr ⟨hvj, rfl⟩), if_pos (.inr ⟨hvj, hb⟩)] :
                edgeDim i j 2 v i = edgeDim k j 2 v b) (p i)
            else ⟨0, edgeDim_pos k j (by norm_num) v _⟩) = GTCP4Base.edgeLab' k j c v ↔
            p = GTCP4Base.edgeLab' i j c v := by
          constructor
          · intro h
            funext b; ext
            by_cases hbi : b = i
            · rw [hbi]
              have hv := congrArg Fin.val (congrFun h k)
              rw [dif_pos rfl] at hv
              dsimp [GTCP4Base.edgeLab'] at hv ⊢
              rw [dif_neg (fun h => hjk (hvj.symm.trans h.1)), dif_pos ⟨hvj, rfl⟩] at hv
              rw [dif_neg (fun h => hij h.2), dif_pos ⟨hvj, rfl⟩]
              simp only [Fin.val_cast] at hv; exact hv
            · have hdim : edgeDim i j 2 v b = 1 := edgeDim_two_eq_one hij (.inr (.inr ⟨hvj, hbi⟩))
              have hlt1 := (p b).2; have hlt2 := (GTCP4Base.edgeLab' i j c v b).2; omega
          · intro h; subst h
            funext b; ext
            by_cases hbk : b = k
            · rw [dif_pos hbk]; simp only [Fin.val_cast]; rw [hbk]
              dsimp [GTCP4Base.edgeLab']
              rw [dif_neg (fun h => hvi h.1), dif_pos ⟨hvj, rfl⟩,
                dif_neg (fun h => hjk (hvj.symm.trans h.1)), dif_pos ⟨hvj, rfl⟩]; rfl
            · rw [dif_neg hbk]
              have hdim : edgeDim k j 2 v b = 1 := edgeDim_two_eq_one hjk.symm (.inr (.inr ⟨hvj, hbk⟩))
              have hlt := (GTCP4Base.edgeLab' k j c v b).2; omega
        rw [Pi.single_apply, Pi.single_apply]
        exact if_congr hiff rfl rfl
      · by_cases hvk : v = k
        · rw [dif_neg hvi, dif_neg hvj, dif_pos hvk]; dsimp only [triEdgeMapK]
          change (∑ d : Fin 2,
              (Pi.single (GTCP4Base.edgeLab' i k c v) (1 : K) :
                  ((b : Fin n) → Fin (edgeDim i k 2 v b)) → K) (GTCP4Base.edgeLab' i k d v) *
              (Pi.single (GTCP4Base.edgeLab' k j c v) (1 : K) :
                  ((b : Fin n) → Fin (edgeDim k j 2 v b)) → K) (GTCP4Base.edgeLab' k j d v)) =
            (Pi.single (GTCP4Base.edgeLab' i j c v) (1 : K) :
              ((b : Fin n) → Fin (edgeDim i j 2 v b)) → K) p
          rw [Finset.sum_eq_single c]
          · rw [Pi.single_eq_same, Pi.single_eq_same, mul_one]
            have hp_eq : p = GTCP4Base.edgeLab' i j c v := by
              funext b; ext
              have hdim : edgeDim i j 2 v b = 1 := edgeDim_two_eq_one hij (.inl ⟨hvi, hvj⟩)
              have hlt1 := (p b).2; have hlt2 := (GTCP4Base.edgeLab' i j c v b).2; omega
            rw [hp_eq, Pi.single_eq_same]
          · intro d _ hdc
            have hne : GTCP4Base.edgeLab' i k d v ≠ GTCP4Base.edgeLab' i k c v := fun heq => by
              have hv := congrArg Fin.val (congrFun heq i)
              dsimp [GTCP4Base.edgeLab'] at hv
              rw [dif_neg (fun h => hvi h.1), dif_pos ⟨hvk, rfl⟩,
                dif_neg (fun h => hvi h.1), dif_pos ⟨hvk, rfl⟩] at hv
              exact hdc (Fin.ext hv)
            rw [Pi.single_eq_of_ne hne, zero_mul]
          · intro hnot; exact absurd (Finset.mem_univ c) hnot
        · rw [dif_neg hvi, dif_neg hvj, dif_neg hvk]; dsimp only [triEdgeMapOther]
          change (Pi.single (GTCP4Base.edgeLab' i k c v) (1 : K) :
                ((b : Fin n) → Fin (edgeDim i k 2 v b)) → K) _ *
              (Pi.single (GTCP4Base.edgeLab' k j c v) (1 : K) :
                ((b : Fin n) → Fin (edgeDim k j 2 v b)) → K) _ =
            (Pi.single (GTCP4Base.edgeLab' i j c v) (1 : K) :
              ((b : Fin n) → Fin (edgeDim i j 2 v b)) → K) p
          have h1 : (fun _ : Fin n => (⟨0, edgeDim_pos i k (by norm_num) v _⟩ :
              Fin (edgeDim i k 2 v _))) = GTCP4Base.edgeLab' i k c v := by
            funext b; ext
            have hdim : edgeDim i k 2 v b = 1 := edgeDim_two_eq_one hik (.inl ⟨hvi, hvk⟩)
            have hlt := (GTCP4Base.edgeLab' i k c v b).2; omega
          have h2 : (fun _ : Fin n => (⟨0, edgeDim_pos k j (by norm_num) v _⟩ :
              Fin (edgeDim k j 2 v _))) = GTCP4Base.edgeLab' k j c v := by
            funext b; ext
            have hdim : edgeDim k j 2 v b = 1 := edgeDim_two_eq_one hjk.symm (.inl ⟨hvk, hvj⟩)
            have hlt := (GTCP4Base.edgeLab' k j c v b).2; omega
          have hp_eq : p = GTCP4Base.edgeLab' i j c v := by
            funext b; ext
            have hdim : edgeDim i j 2 v b = 1 := edgeDim_two_eq_one hij (.inl ⟨hvi, hvj⟩)
            have hlt1 := (p b).2; have hlt2 := (GTCP4Base.edgeLab' i j c v b).2; omega
          rw [h1, h2, hp_eq, Pi.single_eq_same, Pi.single_eq_same, Pi.single_eq_same, mul_one]
  refine Finset.sum_congr rfl fun c₁ _ => ?_
  rw [Finset.sum_eq_single c₁]
  · exact heq_hit c₁
  · intro c₂ _ hc2; exact hne_kill c₁ c₂ hc2.symm
  · intro hnot; exact absurd (Finset.mem_univ c₁) hnot

lemma lem_spectral_triangle {K : Type u} [Field K] {n : ℕ} (hn : 1 < n)
    (φ : Spec K n hn) {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    specWeight φ i j ≤ specWeight φ i k + specWeight φ k j := by
  have hle : (TensorQ.tensorStrassen K n hn).le
      (TensorQ.toQ (edgeTensor K i j 2))
      (TensorQ.toQ ((edgeTensor K i k 2).kron (edgeTensor K k j 2))) :=
    (TensorQ.le_toQ _ _).mpr (edgeTensor_triangle_restrict hij hik hjk)
  have hφ := φ.monotone' hle
  change φ (TensorQ.toQ (edgeTensor K i j 2)) ≤
      φ (TensorQ.toQ ((edgeTensor K i k 2).kron (edgeTensor K k j 2))) at hφ
  rw [TensorQ.toQ_kron, map_mul,
    GTCP4Base.spec_edgeTensor_pow hn φ hij (by norm_num),
    GTCP4Base.spec_edgeTensor_pow hn φ hik (by norm_num),
    GTCP4Base.spec_edgeTensor_pow hn φ hjk.symm (by norm_num),
    Nat.cast_ofNat, ← Real.rpow_add zero_lt_two] at hφ
  by_contra hnot
  push Not at hnot
  have hlt := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hnot
  linarith

/-! ### 4. Leg-Grouping, Quadratic Spectral Constraint (`lemma_5_1`), and `maxCut ≤ gammaF ≤ uCPDelta` -/

private abbrev groupLegsV (K : Type u) [Field K] {A n : ℕ}
    (g : Fin A → Fin n) (V : Fin A → Type u)
    [∀ u, AddCommGroup (V u)] [∀ u, Module K (V u)] (i : Fin n) : Type u :=
  PiTensorProduct K (fun u : {u : Fin A // g u = i} => V u.1)

private noncomputable def groupLegsML (K : Type u) [Field K] {A n : ℕ}
    (g : Fin A → Fin n) (V : Fin A → Type u)
    [∀ u, AddCommGroup (V u)] [∀ u, Module K (V u)] :
    MultilinearMap K V (PiTensorProduct K (groupLegsV K g V)) where
  toFun v := tprod K (fun i : Fin n =>
    tprod K (fun u : {u : Fin A // g u = i} => v u.1))
  map_update_add' m u₀ x y := by
    classical
    have hfun : ∀ z : V u₀,
        (fun i : Fin n => tprod K (fun u : {u : Fin A // g u = i} => Function.update m u₀ z u.1)) =
        Function.update
          (fun i : Fin n => tprod K (fun u : {u : Fin A // g u = i} => m u.1))
          (g u₀)
          (tprod K (Function.update (fun u : {u : Fin A // g u = g u₀} => m u.1) ⟨u₀, rfl⟩ z)) := by
      intro z; funext i
      by_cases hi : i = g u₀
      · subst hi; rw [Function.update_self]; congr 1; funext u
        by_cases hu : u = ⟨u₀, rfl⟩
        · subst hu; simp
        · have hu' : u.1 ≠ u₀ := fun h => hu (Subtype.ext h)
          rw [Function.update_of_ne hu', Function.update_of_ne hu]
      · rw [Function.update_of_ne hi]; congr 1; funext u
        have hu' : u.1 ≠ u₀ := fun h => hi (u.2.symm.trans (congrArg g h))
        rw [Function.update_of_ne hu']
    rw [hfun (x + y), hfun x, hfun y, MultilinearMap.map_update_add, MultilinearMap.map_update_add]
  map_update_smul' m u₀ c x := by
    classical
    have hfun : ∀ z : V u₀,
        (fun i : Fin n => tprod K (fun u : {u : Fin A // g u = i} => Function.update m u₀ z u.1)) =
        Function.update
          (fun i : Fin n => tprod K (fun u : {u : Fin A // g u = i} => m u.1))
          (g u₀)
          (tprod K (Function.update (fun u : {u : Fin A // g u = g u₀} => m u.1) ⟨u₀, rfl⟩ z)) := by
      intro z; funext i
      by_cases hi : i = g u₀
      · subst hi; rw [Function.update_self]; congr 1; funext u
        by_cases hu : u = ⟨u₀, rfl⟩
        · subst hu; simp
        · have hu' : u.1 ≠ u₀ := fun h => hu (Subtype.ext h)
          rw [Function.update_of_ne hu', Function.update_of_ne hu]
      · rw [Function.update_of_ne hi]; congr 1; funext u
        have hu' : u.1 ≠ u₀ := fun h => hi (u.2.symm.trans (congrArg g h))
        rw [Function.update_of_ne hu']
    rw [hfun (c • x), hfun x, MultilinearMap.map_update_smul, MultilinearMap.map_update_smul]

private noncomputable def groupLegsMap (K : Type u) [Field K] {A n : ℕ}
    (g : Fin A → Fin n) (V : Fin A → Type u)
    [∀ u, AddCommGroup (V u)] [∀ u, Module K (V u)] :
    PiTensorProduct K V →ₗ[K] PiTensorProduct K (groupLegsV K g V) :=
  PiTensorProduct.lift (groupLegsML K g V)

private lemma groupLegsMap_tprod {K : Type u} [Field K] {A n : ℕ}
    (g : Fin A → Fin n) (V : Fin A → Type u)
    [∀ u, AddCommGroup (V u)] [∀ u, Module K (V u)] (v : ∀ u, V u) :
    groupLegsMap K g V (tprod K v) =
      tprod K (fun i : Fin n => tprod K (fun u : {u : Fin A // g u = i} => v u.1)) := by
  dsimp [groupLegsMap]
  rw [PiTensorProduct.lift.tprod]
  rfl

private noncomputable def groupLegsObj {K : Type u} [Field K] {A n : ℕ}
    (g : Fin A → Fin n) (X : TensorObj K A) : TensorObj K n where
  V i := groupLegsV K g X.V i
  fin i :=
    haveI : ∀ u : {u : Fin A // g u = i}, Module.Finite K (X.V u.1) := fun _ => inferInstance
    Module.Finite.of_basis (Basis.piTensorProduct (fun u => Module.Free.chooseBasis K (X.V u.1)))
  t := groupLegsMap K g X.V X.t

private lemma groupLegsMap_natural {K : Type u} [Field K] {A n : ℕ}
    (g : Fin A → Fin n)
    {V W : Fin A → Type u}
    [∀ u, AddCommGroup (V u)] [∀ u, Module K (V u)]
    [∀ u, AddCommGroup (W u)] [∀ u, Module K (W u)]
    (f : ∀ u, V u →ₗ[K] W u) (t : PiTensorProduct K V) :
    PiTensorProduct.map (fun i : Fin n =>
        PiTensorProduct.map (fun u : {u : Fin A // g u = i} => f u.1))
      (groupLegsMap K g V t) =
    groupLegsMap K g W (PiTensorProduct.map f t) := by
  induction t using PiTensorProduct.induction_on with
  | smul_tprod r v =>
    rw [LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul]
    congr 1
    rw [groupLegsMap_tprod, PiTensorProduct.map_tprod, PiTensorProduct.map_tprod,
      groupLegsMap_tprod]
    congr 1; funext i; exact PiTensorProduct.map_tprod _ _
  | add x y ihx ihy => rw [LinearMap.map_add, LinearMap.map_add, LinearMap.map_add, LinearMap.map_add, ihx, ihy]

private lemma groupLegsObj_restrict {K : Type u} [Field K] {A n : ℕ}
    (g : Fin A → Fin n) {X Y : TensorObj K A} (hXY : TensorObj.Restrict X Y) :
    TensorObj.Restrict (groupLegsObj g X) (groupLegsObj g Y) := by
  obtain ⟨f, hf⟩ := hXY
  refine ⟨fun i => PiTensorProduct.map (fun u : {u : Fin A // g u = i} => f u.1), ?_⟩
  have h := groupLegsMap_natural (K := K) g f Y.t
  rw [hf] at h
  exact h

private lemma groupLegsMap_kron_aux {K : Type u} [Field K] {A n : ℕ}
    (g : Fin A → Fin n)
    (V W : Fin A → Type u)
    [∀ u, AddCommGroup (V u)] [∀ u, Module K (V u)] [∀ u, Module.Finite K (V u)]
    [∀ u, AddCommGroup (W u)] [∀ u, Module K (W u)] [∀ u, Module.Finite K (W u)]
    (t1 : PiTensorProduct K V) (t2 : PiTensorProduct K W) :
    let e : ∀ i : Fin n,
        (groupLegsV K g V i ⊗[K] groupLegsV K g W i) ≃ₗ[K]
          groupLegsV K g (fun u => V u ⊗[K] W u) i := fun i =>
      GTCP34Sol.interchangeLinearEquiv
        (fun u : {u : Fin A // g u = i} => V u.1)
        (fun u : {u : Fin A // g u = i} => W u.1)
    PiTensorProduct.map (fun i => (e i).symm.toLinearMap)
        (groupLegsMap K g (fun u => V u ⊗[K] W u) (interchange t1 t2)) =
      interchange (groupLegsMap K g V t1) (groupLegsMap K g W t2) := by
  intro e
  let F₁ : PiTensorProduct K V →ₗ[K] PiTensorProduct K W →ₗ[K]
      PiTensorProduct K (fun i => groupLegsV K g V i ⊗[K] groupLegsV K g W i) :=
    { toFun := fun x =>
        ((PiTensorProduct.map (fun i => (e i).symm.toLinearMap)).comp
          (groupLegsMap K g (fun u => V u ⊗[K] W u))).comp (interchange x)
      map_add' := fun x y => by apply LinearMap.ext; intro z; simp only [LinearMap.comp_apply, map_add, LinearMap.add_apply]
      map_smul' := fun c x => by apply LinearMap.ext; intro z; simp only [LinearMap.comp_apply, map_smul, LinearMap.smul_apply]; rfl }
  let F₂ : PiTensorProduct K V →ₗ[K] PiTensorProduct K W →ₗ[K]
      PiTensorProduct K (fun i => groupLegsV K g V i ⊗[K] groupLegsV K g W i) :=
    { toFun := fun x => (interchange (groupLegsMap K g V x)).comp (groupLegsMap K g W)
      map_add' := fun x y => by apply LinearMap.ext; intro z; simp only [LinearMap.comp_apply, map_add, LinearMap.add_apply]
      map_smul' := fun c x => by apply LinearMap.ext; intro z; simp only [LinearMap.comp_apply, map_smul, LinearMap.smul_apply]; rfl }
  have hF : F₁ = F₂ := by
    apply PiTensorProduct.ext; apply MultilinearMap.ext; intro v
    apply PiTensorProduct.ext; apply MultilinearMap.ext; intro w
    simp only [F₁, F₂, LinearMap.compMultilinearMap_apply, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.comp_apply, GTCP4Base.interchange_tprod', groupLegsMap_tprod,
      PiTensorProduct.map_tprod]
    congr 1; funext i
    have hinc : tprod K (fun u : {u : Fin A // g u = i} => v u.1 ⊗ₜ[K] w u.1) =
        e i ((tprod K (fun u : {u : Fin A // g u = i} => v u.1)) ⊗ₜ[K]
          (tprod K (fun u : {u : Fin A // g u = i} => w u.1))) := by
      dsimp only [e, GTCP34Sol.interchangeLinearEquiv]
      exact (GTCP4Base.interchange_tprod' _ _).symm
    rw [hinc]
    exact (e i).symm_apply_apply _
  exact LinearMap.congr_fun (LinearMap.congr_fun hF t1) t2

private lemma groupLegsObj_kron_restrict {K : Type u} [Field K] {A n : ℕ}
    (g : Fin A → Fin n) (X Y : TensorObj K A) :
    TensorObj.Restrict ((groupLegsObj g X).kron (groupLegsObj g Y))
      (groupLegsObj g (X.kron Y)) := by
  have : ∀ i : Fin n, ∀ u : {u : Fin A // g u = i}, Module.Finite K (X.V u.1) :=
    fun _ _ => inferInstance
  have : ∀ i : Fin n, ∀ u : {u : Fin A // g u = i}, Module.Finite K (Y.V u.1) :=
    fun _ _ => inferInstance
  let e : ∀ i : Fin n,
      ((groupLegsObj g X).V i ⊗[K] (groupLegsObj g Y).V i) ≃ₗ[K]
        (groupLegsObj g (X.kron Y)).V i :=
    fun i => GTCP34Sol.interchangeLinearEquiv
      (fun u : {u : Fin A // g u = i} => X.V u.1)
      (fun u : {u : Fin A // g u = i} => Y.V u.1)
  refine ⟨fun i => (e i).symm.toLinearMap, ?_⟩
  exact groupLegsMap_kron_aux g X.V Y.V X.t Y.t

private lemma groupLegsObj_one_restrict {K : Type u} [Field K] {A n : ℕ}
    (g : Fin A → Fin n) :
    TensorObj.Restrict (TensorObj.oneObj (K := K) (d := n))
      (groupLegsObj g (TensorObj.oneObj (K := K) (d := A))) := by
  let e_one : ∀ i : Fin n,
      groupLegsV K g (fun _ : Fin A => K) i →ₗ[K] K := fun i =>
    PiTensorProduct.lift
      { toFun := fun (f : {u : Fin A // g u = i} → K) => ∏ u : {u : Fin A // g u = i}, f u
        map_update_add' := fun m u₀ x y => by
          classical
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u₀),
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u₀),
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u₀)]
          simp only [Function.update_self]
          have hrest : ∀ z : K,
              ∏ u ∈ Finset.univ.erase u₀, Function.update m u₀ z u =
                ∏ u ∈ Finset.univ.erase u₀, m u := fun z =>
            Finset.prod_congr rfl fun u hu => Function.update_of_ne (Finset.ne_of_mem_erase hu) _ _
          rw [hrest (x + y), hrest x, hrest y]; ring
        map_update_smul' := fun m u₀ c x => by
          classical
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u₀),
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u₀)]
          simp only [Function.update_self]
          have hrest : ∀ z : K,
              ∏ u ∈ Finset.univ.erase u₀, Function.update m u₀ z u =
                ∏ u ∈ Finset.univ.erase u₀, m u := fun z =>
            Finset.prod_congr rfl fun u hu => Function.update_of_ne (Finset.ne_of_mem_erase hu) _ _
          rw [hrest (c • x), hrest x]; simp [smul_eq_mul]; ring }
  refine ⟨e_one, ?_⟩
  have haux : PiTensorProduct.map e_one (groupLegsMap K g (fun _ => K) (tprod K fun _ => (1 : K))) =
      tprod K (fun _ : Fin n => (1 : K)) := by
    rw [groupLegsMap_tprod, PiTensorProduct.map_tprod]
    congr 1; funext i; dsimp [e_one]; rw [PiTensorProduct.lift.tprod]; simp
  exact haux

private lemma groupLegsObj_kronPow_restrict {K : Type u} [Field K] {A n : ℕ}
    (g : Fin A → Fin n) (X : TensorObj K A) (M : ℕ) (hM : 1 ≤ M) :
    TensorObj.Restrict ((groupLegsObj g X).kronPow M) (groupLegsObj g (X.kronPow M)) := by
  induction M, hM using Nat.le_induction with
  | base =>
    rw [TensorObj.kronPow, TensorObj.kronPow]
    exact TensorObj.Restrict.trans
      (kron_restrict_right' (groupLegsObj g X) (groupLegsObj_one_restrict g))
      (groupLegsObj_kron_restrict g X TensorObj.oneObj)
  | succ k _ ih =>
    rw [TensorObj.kronPow, TensorObj.kronPow]
    exact TensorObj.Restrict.trans
      (kron_restrict_right' (groupLegsObj g X) ih)
      (groupLegsObj_kron_restrict g X (X.kronPow k))

private lemma groupLegsObj_diag_restrict {K : Type u} [Field K] {A n : ℕ}
    (g : Fin A → Fin n) (r : ℕ) :
    TensorObj.Restrict (groupLegsObj g (TensorObj.diagObj K A r)) (TensorObj.diagObj K n r) := by
  let f : ∀ i : Fin n, (Fin r → K) →ₗ[K] groupLegsV K g (fun _ : Fin A => (Fin r → K)) i :=
    fun i => (Pi.basisFun K (Fin r)).constr K fun c =>
      tprod K (fun _ : {u : Fin A // g u = i} => (Pi.single c (1 : K) : Fin r → K))
  refine ⟨f, ?_⟩
  have haux : PiTensorProduct.map f (∑ c : Fin r, tprod K (fun _ : Fin n => (Pi.single c (1 : K) : Fin r → K))) =
      groupLegsMap K g (fun _ : Fin A => (Fin r → K))
        (∑ c : Fin r, tprod K (fun _ : Fin A => (Pi.single c (1 : K) : Fin r → K))) := by
    rw [lm_sum, lm_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [PiTensorProduct.map_tprod, groupLegsMap_tprod]
    congr 1; funext i
    dsimp [f]
    have hb : (Pi.single c (1 : K) : Fin r → K) = Pi.basisFun K (Fin r) c :=
      (Pi.basisFun_apply K (Fin r) c).symm
    rw [hb, Module.Basis.constr_basis]
    congr 1; funext _; exact hb
  exact haux

lemma tensorAsymptoticRank_groupLegsObj_le {K : Type u} [Field K] {A n : ℕ} (hA : 1 < A)
    (g : Fin A → Fin n) (X : TensorObj K A) :
    MME.tensorAsymptoticRank (groupLegsObj g X) ≤ MME.tensorAsymptoticRank X := by
  unfold MME.tensorAsymptoticRank
  refine ciInf_mono ⟨0, by rintro _ ⟨M, rfl⟩; positivity⟩ fun M => ?_
  refine Real.rpow_le_rpow (Nat.cast_nonneg _) ?_ (by positivity)
  have hrank : tensorRankObj ((groupLegsObj g X).kronPow (M + 1)) ≤
      tensorRankObj (X.kronPow (M + 1)) := by
    obtain ⟨r₀, hr₀⟩ := MME.StrassenPreorder.rank_set_nonempty
      (TensorQ.tensorStrassen K A hA) (TensorQ.toQ (X.kronPow (M + 1)))
    have hne : {r : ℕ | TensorObj.Restrict (X.kronPow (M + 1)) (TensorObj.diagObj K A r)}.Nonempty := by
      refine ⟨r₀, ?_⟩
      show TensorObj.Restrict (X.kronPow (M + 1)) (TensorObj.diagObj K A r₀)
      rw [← TensorQ.le_toQ, ← TensorQ.natCast_eq]
      exact hr₀
    unfold tensorRankObj
    refine le_csInf hne fun r hr => Nat.sInf_le ?_
    exact TensorObj.Restrict.trans
      (groupLegsObj_kronPow_restrict g X (M + 1) (by omega))
      (TensorObj.Restrict.trans (groupLegsObj_restrict g hr) (groupLegsObj_diag_restrict g r))
  exact_mod_cast hrank

private lemma prod_eval_update_add {K : Type u} [CommRing K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} (pt : ∀ w, α w) (m : ∀ w, α w → K) (w₀ : ι) (x y : α w₀ → K) :
    ∏ w : ι, Function.update m w₀ (x + y) w (pt w) =
      ∏ w : ι, Function.update m w₀ x w (pt w) +
      ∏ w : ι, Function.update m w₀ y w (pt w) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ w₀),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ w₀),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ w₀)]
  simp only [Function.update_self, Pi.add_apply]
  have hrest : ∀ z : α w₀ → K, ∏ w ∈ Finset.univ.erase w₀, Function.update m w₀ z w (pt w) =
      ∏ w ∈ Finset.univ.erase w₀, m w (pt w) := fun z =>
    Finset.prod_congr rfl fun w hw => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hw)]
  rw [hrest (x + y), hrest x, hrest y]; ring

private lemma prod_eval_update_smul {K : Type u} [CommRing K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} (pt : ∀ w, α w) (m : ∀ w, α w → K) (w₀ : ι) (c : K) (x : α w₀ → K) :
    ∏ w : ι, Function.update m w₀ (c • x) w (pt w) =
      c * ∏ w : ι, Function.update m w₀ x w (pt w) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ w₀),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ w₀)]
  simp only [Function.update_self, Pi.smul_apply, smul_eq_mul]
  have hrest : ∀ z : α w₀ → K, ∏ w ∈ Finset.univ.erase w₀, Function.update m w₀ z w (pt w) =
      ∏ w ∈ Finset.univ.erase w₀, m w (pt w) := fun z =>
    Finset.prod_congr rfl fun w hw => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hw)]
  rw [hrest (c • x), hrest x]; ring

private def edgeZero {A : ℕ} (u v w b : Fin A) : Fin (edgeDim u v 2 w b) :=
  ⟨0, by dsimp [edgeDim]; split_ifs <;> omega⟩

private def edgePtU {A n : ℕ} (g : Fin A → Fin n) (u v : Fin A)
    {i : Fin n} (hiu : i = g u) (p : (b : Fin n) → Fin (edgeDim (g u) (g v) 2 i b))
    (w : {w : Fin A // g w = i}) (b : Fin A) : Fin (edgeDim u v 2 w.1 b) :=
  if hwu : w.1 = u then
    if hbv : b = v then
      Fin.cast (by subst hwu; dsimp [edgeDim]; rw [if_pos (.inl ⟨hiu, rfl⟩), if_pos (.inl ⟨rfl, hbv⟩)])
        (p (g v))
    else edgeZero u v w.1 b
  else edgeZero u v w.1 b

private def edgePtV {A n : ℕ} (g : Fin A → Fin n) (u v : Fin A)
    {i : Fin n} (hiv : i = g v) (p : (b : Fin n) → Fin (edgeDim (g u) (g v) 2 i b))
    (w : {w : Fin A // g w = i}) (b : Fin A) : Fin (edgeDim u v 2 w.1 b) :=
  if hwv : w.1 = v then
    if hbu : b = u then
      Fin.cast (by subst hwv; dsimp [edgeDim]; rw [if_pos (.inr ⟨hiv, rfl⟩), if_pos (.inr ⟨rfl, hbu⟩)])
        (p (g u))
    else edgeZero u v w.1 b
  else edgeZero u v w.1 b

private noncomputable def groupEdgeNeMap (K : Type u) [Field K] {A n : ℕ}
    (g : Fin A → Fin n) (u v : Fin A) (_hguv : g u ≠ g v) (i : Fin n) :
    groupLegsV K g (fun w => ((b : Fin A) → Fin (edgeDim u v 2 w b)) → K) i →ₗ[K]
      (((b : Fin n) → Fin (edgeDim (g u) (g v) 2 i b)) → K) :=
  if hiu : i = g u then
    PiTensorProduct.lift
      { toFun := fun (h : ∀ w : {w : Fin A // g w = i},
            ((b : Fin A) → Fin (edgeDim u v 2 w.1 b)) → K) =>
          fun p => ∏ w : {w : Fin A // g w = i}, h w (edgePtU g u v hiu p w)
        map_update_add' := fun m w₀ x y => by
          funext p; simp only [Pi.add_apply]
          exact prod_eval_update_add (edgePtU g u v hiu p) m w₀ x y
        map_update_smul' := fun m w₀ c x => by
          funext p; simp only [Pi.smul_apply, smul_eq_mul]
          exact prod_eval_update_smul (edgePtU g u v hiu p) m w₀ c x }
  else if hiv : i = g v then
    PiTensorProduct.lift
      { toFun := fun (h : ∀ w : {w : Fin A // g w = i},
            ((b : Fin A) → Fin (edgeDim u v 2 w.1 b)) → K) =>
          fun p => ∏ w : {w : Fin A // g w = i}, h w (edgePtV g u v hiv p w)
        map_update_add' := fun m w₀ x y => by
          funext p; simp only [Pi.add_apply]
          exact prod_eval_update_add (edgePtV g u v hiv p) m w₀ x y
        map_update_smul' := fun m w₀ c x => by
          funext p; simp only [Pi.smul_apply, smul_eq_mul]
          exact prod_eval_update_smul (edgePtV g u v hiv p) m w₀ c x }
  else
    PiTensorProduct.lift
      { toFun := fun (h : ∀ w : {w : Fin A // g w = i},
            ((b : Fin A) → Fin (edgeDim u v 2 w.1 b)) → K) =>
          fun _ => ∏ w : {w : Fin A // g w = i}, h w (edgeZero u v w.1)
        map_update_add' := fun m w₀ x y => by
          funext p; simp only [Pi.add_apply]
          exact prod_eval_update_add (fun w => edgeZero u v w.1) m w₀ x y
        map_update_smul' := fun m w₀ c x => by
          funext p; simp only [Pi.smul_apply, smul_eq_mul]
          exact prod_eval_update_smul (fun w => edgeZero u v w.1) m w₀ c x }

private lemma groupLegsObj_edgeTensor_ne {K : Type u} [Field K] {A n : ℕ}
    (g : Fin A → Fin n) {u v : Fin A} (hguv : g u ≠ g v) :
    TensorObj.Restrict (edgeTensor K (g u) (g v) 2)
      (groupLegsObj g (edgeTensor K u v 2)) := by
  have huv : u ≠ v := fun h => hguv (congrArg g h)
  refine ⟨groupEdgeNeMap K g u v hguv, ?_⟩
  have haux : PiTensorProduct.map (groupEdgeNeMap K g u v hguv)
      (groupLegsMap K g (fun w => ((b : Fin A) → Fin (edgeDim u v 2 w b)) → K)
        (∑ c : Fin 2, tprod K (fun w => (Pi.single (GTCP4Base.edgeLab' u v c w) (1 : K) :
          ((b : Fin A) → Fin (edgeDim u v 2 w b)) → K)))) =
      ∑ c : Fin 2, tprod K (fun i => (Pi.single (GTCP4Base.edgeLab' (g u) (g v) c i) (1 : K) :
        ((b : Fin n) → Fin (edgeDim (g u) (g v) 2 i b)) → K)) := by
    rw [lm_sum, lm_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [groupLegsMap_tprod, PiTensorProduct.map_tprod]
    congr 1; funext i; funext p
    dsimp [groupEdgeNeMap]
    by_cases hiu : i = g u
    · rw [dif_pos hiu, PiTensorProduct.lift.tprod]
      change (∏ w : {w : Fin A // g w = i},
          (Pi.single (GTCP4Base.edgeLab' u v c w.1) (1 : K) :
            ((b : Fin A) → Fin (edgeDim u v 2 w.1 b)) → K) (edgePtU g u v hiu p w)) = _
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨u, hiu.symm⟩ : {w : Fin A // g w = i}))]
      have hrest : ∏ w ∈ Finset.univ.erase (⟨u, hiu.symm⟩ : {w : Fin A // g w = i}),
          (Pi.single (GTCP4Base.edgeLab' u v c w.1) (1 : K) :
            ((b : Fin A) → Fin (edgeDim u v 2 w.1 b)) → K) (edgePtU g u v hiu p w) = 1 := by
        refine Finset.prod_eq_one fun w hw => ?_
        have hwu : w.1 ≠ u := fun h => (Finset.ne_of_mem_erase hw) (Subtype.ext h)
        have hwv : w.1 ≠ v := fun h => hguv (hiu.symm.trans (w.2.symm.trans (congrArg g h)))
        have hlab0 : edgePtU g u v hiu p w = GTCP4Base.edgeLab' u v c w.1 := by
          funext b; ext
          have hdim : edgeDim u v 2 w.1 b = 1 := by
            dsimp [edgeDim]; rw [if_neg (by rintro (⟨h1, _⟩ | ⟨h2, _⟩); exact hwu h1; exact hwv h2)]
          have hlt := (GTCP4Base.edgeLab' u v c w.1 b).2
          have hlt2 := (edgePtU g u v hiu p w b).2; omega
        rw [hlab0, Pi.single_eq_same]
      rw [hrest, mul_one]
      have hiff : edgePtU g u v hiu p ⟨u, hiu.symm⟩ = GTCP4Base.edgeLab' u v c u ↔
          p = GTCP4Base.edgeLab' (g u) (g v) c i := by
        constructor
        · intro h
          funext b; ext
          by_cases hbv : b = g v
          · rw [hbv]
            have hv := congrArg Fin.val (congrFun h v)
            simp only [edgePtU, dite_true, Fin.val_cast] at hv
            dsimp [GTCP4Base.edgeLab'] at hv ⊢
            rw [dif_pos ⟨rfl, rfl⟩] at hv
            rw [dif_pos ⟨hiu, rfl⟩]
            exact hv
          · have hdim : edgeDim (g u) (g v) 2 i b = 1 := by
              dsimp [edgeDim]; rw [if_neg (by rintro (⟨_, h2⟩ | ⟨h1, _⟩); exact hbv h2; exact hguv (hiu.symm.trans h1))]
            have hlt1 := (p b).2; have hlt2 := (GTCP4Base.edgeLab' (g u) (g v) c i b).2; omega
        · intro h; subst h
          funext b; ext
          by_cases hbv : b = v
          · subst hbv
            simp only [edgePtU, dite_true, Fin.val_cast]
            dsimp [GTCP4Base.edgeLab']
            rw [dif_pos ⟨hiu, rfl⟩, dif_pos ⟨rfl, rfl⟩]; rfl
          · simp only [edgePtU, dite_true, dif_neg hbv, edgeZero]
            have hdim : edgeDim u v 2 u b = 1 := by
              dsimp [edgeDim]; rw [if_neg (by rintro (⟨_, h2⟩ | ⟨h1, _⟩); exact hbv h2; exact huv h1)]
            have hlt := (GTCP4Base.edgeLab' u v c u b).2; omega
      rw [Pi.single_apply, Pi.single_apply]
      exact if_congr hiff rfl rfl
    · by_cases hiv : i = g v
      · rw [dif_neg hiu, dif_pos hiv, PiTensorProduct.lift.tprod]
        change (∏ w : {w : Fin A // g w = i},
            (Pi.single (GTCP4Base.edgeLab' u v c w.1) (1 : K) :
              ((b : Fin A) → Fin (edgeDim u v 2 w.1 b)) → K) (edgePtV g u v hiv p w)) = _
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨v, hiv.symm⟩ : {w : Fin A // g w = i}))]
        have hrest : ∏ w ∈ Finset.univ.erase (⟨v, hiv.symm⟩ : {w : Fin A // g w = i}),
            (Pi.single (GTCP4Base.edgeLab' u v c w.1) (1 : K) :
              ((b : Fin A) → Fin (edgeDim u v 2 w.1 b)) → K) (edgePtV g u v hiv p w) = 1 := by
          refine Finset.prod_eq_one fun w hw => ?_
          have hwv : w.1 ≠ v := fun h => (Finset.ne_of_mem_erase hw) (Subtype.ext h)
          have hwu : w.1 ≠ u := fun h => hguv ((congrArg g h).symm.trans (w.2.trans hiv))
          have hlab0 : edgePtV g u v hiv p w = GTCP4Base.edgeLab' u v c w.1 := by
            funext b; ext
            have hdim : edgeDim u v 2 w.1 b = 1 := by
              dsimp [edgeDim]; rw [if_neg (by rintro (⟨h1, _⟩ | ⟨h2, _⟩); exact hwu h1; exact hwv h2)]
            have hlt := (GTCP4Base.edgeLab' u v c w.1 b).2
            have hlt2 := (edgePtV g u v hiv p w b).2; omega
          rw [hlab0, Pi.single_eq_same]
        rw [hrest, mul_one]
        have hiff : edgePtV g u v hiv p ⟨v, hiv.symm⟩ = GTCP4Base.edgeLab' u v c v ↔
            p = GTCP4Base.edgeLab' (g u) (g v) c i := by
          constructor
          · intro h
            funext b; ext
            by_cases hbu : b = g u
            · rw [hbu]
              have hv := congrArg Fin.val (congrFun h u)
              simp only [edgePtV, dite_true, Fin.val_cast] at hv
              dsimp [GTCP4Base.edgeLab'] at hv ⊢
              rw [dif_neg (fun h => huv h.1.symm), dif_pos ⟨rfl, rfl⟩] at hv
              rw [dif_neg (fun h => hiu h.1), dif_pos ⟨hiv, rfl⟩]
              exact hv
            · have hdim : edgeDim (g u) (g v) 2 i b = 1 := by
                dsimp [edgeDim]; rw [if_neg (by rintro (⟨h1, _⟩ | ⟨_, h2⟩); exact hiu h1; exact hbu h2)]
              have hlt1 := (p b).2; have hlt2 := (GTCP4Base.edgeLab' (g u) (g v) c i b).2; omega
          · intro h; subst h
            funext b; ext
            by_cases hbu : b = u
            · subst hbu
              simp only [edgePtV, dite_true, Fin.val_cast]
              dsimp [GTCP4Base.edgeLab']
              rw [dif_neg (fun h => hiu h.1), dif_pos ⟨hiv, rfl⟩,
                dif_neg (fun h => huv h.1.symm), dif_pos ⟨rfl, rfl⟩]; rfl
            · simp only [edgePtV, dite_true, dif_neg hbu, edgeZero]
              have hdim : edgeDim u v 2 v b = 1 := by
                dsimp [edgeDim]; rw [if_neg (by rintro (⟨h1, _⟩ | ⟨_, h2⟩); exact huv h1.symm; exact hbu h2)]
              have hlt := (GTCP4Base.edgeLab' u v c v b).2; omega
        rw [Pi.single_apply, Pi.single_apply]
        exact if_congr hiff rfl rfl
      · rw [dif_neg hiu, dif_neg hiv, PiTensorProduct.lift.tprod]
        have hp0 : p = GTCP4Base.edgeLab' (g u) (g v) c i := by
          funext b; ext
          have hdim : edgeDim (g u) (g v) 2 i b = 1 := by
            dsimp [edgeDim]; rw [if_neg (by rintro (⟨h1, _⟩ | ⟨h2, _⟩); exact hiu h1; exact hiv h2)]
          have hlt1 := (p b).2; have hlt2 := (GTCP4Base.edgeLab' (g u) (g v) c i b).2; omega
        change (∏ w : {w : Fin A // g w = i},
            (Pi.single (GTCP4Base.edgeLab' u v c w.1) (1 : K) :
              ((b : Fin A) → Fin (edgeDim u v 2 w.1 b)) → K) (edgeZero u v w.1)) = _
        rw [hp0, Pi.single_eq_same]
        refine Finset.prod_eq_one fun w _ => ?_
        have hwu : w.1 ≠ u := fun h => hiu (w.2.symm.trans (congrArg g h))
        have hwv : w.1 ≠ v := fun h => hiv (w.2.symm.trans (congrArg g h))
        have hlab0 : edgeZero u v w.1 = GTCP4Base.edgeLab' u v c w.1 := by
          funext b; ext
          have hdim : edgeDim u v 2 w.1 b = 1 := by
            dsimp [edgeDim]; rw [if_neg (by rintro (⟨h1, _⟩ | ⟨h2, _⟩); exact hwu h1; exact hwv h2)]
          have hlt := (GTCP4Base.edgeLab' u v c w.1 b).2; omega
        rw [hlab0, Pi.single_eq_same]
  have he1 : (groupLegsObj g (edgeTensor K u v 2)).t =
      groupLegsMap K g (fun w => ((b : Fin A) → Fin (edgeDim u v 2 w b)) → K)
        (∑ c : Fin 2, tprod K (fun w => (Pi.single (GTCP4Base.edgeLab' u v c w) (1 : K) :
          ((b : Fin A) → Fin (edgeDim u v 2 w b)) → K))) := by
    change groupLegsMap K g (edgeTensor K u v 2).V (edgeTensor K u v 2).t = _
    rw [GTCP4Base.edgeTensor_t_eq' (K := K) u v huv]
    rfl
  have he2 : (edgeTensor K (g u) (g v) 2).t =
      ∑ c : Fin 2, tprod K (fun i => (Pi.single (GTCP4Base.edgeLab' (g u) (g v) c i) (1 : K) :
        ((b : Fin n) → Fin (edgeDim (g u) (g v) 2 i b)) → K)) := by
    rw [GTCP4Base.edgeTensor_t_eq' (K := K) (g u) (g v) hguv]
    rfl
  change PiTensorProduct.map (groupEdgeNeMap K g u v hguv)
      (groupLegsObj g (edgeTensor K u v 2)).t = (edgeTensor K (g u) (g v) 2).t
  rw [he1, he2]
  exact haux

private lemma groupLegsObj_edgeTensor_eq_ge1 {K : Type u} [Field K] {A n : ℕ}
    (g : Fin A → Fin n) {u v : Fin A} (huv : u ≠ v) (_hguv : g u = g v) :
    TensorObj.Restrict (TensorObj.oneObj (K := K) (d := n))
      (groupLegsObj g (edgeTensor K u v 2)) := by
  let f : ∀ i : Fin n,
      groupLegsV K g (fun w => ((b : Fin A) → Fin (edgeDim u v 2 w b)) → K) i →ₗ[K] K :=
    fun i => PiTensorProduct.lift
      { toFun := fun h => ∏ w : {w : Fin A // g w = i}, h w (GTCP4Base.edgeLab' u v 0 w.1)
        map_update_add' := fun m w₀ x y => by
          classical
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ w₀),
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ w₀),
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ w₀)]
          simp only [Function.update_self, Pi.add_apply]
          have hrest : ∀ z : ((b : Fin A) → Fin (edgeDim u v 2 w₀.1 b)) → K,
              ∏ w ∈ Finset.univ.erase w₀, Function.update m w₀ z w
                (GTCP4Base.edgeLab' u v 0 w.1) =
              ∏ w ∈ Finset.univ.erase w₀, m w
                (GTCP4Base.edgeLab' u v 0 w.1) := fun z =>
            Finset.prod_congr rfl fun w hw' => by
              rw [Function.update_of_ne (Finset.ne_of_mem_erase hw')]
          rw [hrest (x + y), hrest x, hrest y]; ring
        map_update_smul' := fun m w₀ c x => by
          classical
          change _ = c * _
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ w₀),
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ w₀)]
          simp only [Function.update_self, Pi.smul_apply, smul_eq_mul]
          have hrest : ∀ z : ((b : Fin A) → Fin (edgeDim u v 2 w₀.1 b)) → K,
              ∏ w ∈ Finset.univ.erase w₀, Function.update m w₀ z w
                (GTCP4Base.edgeLab' u v 0 w.1) =
              ∏ w ∈ Finset.univ.erase w₀, m w
                (GTCP4Base.edgeLab' u v 0 w.1) := fun z =>
            Finset.prod_congr rfl fun w hw' => by
              rw [Function.update_of_ne (Finset.ne_of_mem_erase hw')]
          rw [hrest (c • x), hrest x]; ring }
  refine ⟨f, ?_⟩
  have haux : PiTensorProduct.map f
      (groupLegsMap K g (fun w => ((b : Fin A) → Fin (edgeDim u v 2 w b)) → K)
        (∑ c : Fin 2, tprod K (fun w => (Pi.single (GTCP4Base.edgeLab' u v c w) (1 : K) :
          ((b : Fin A) → Fin (edgeDim u v 2 w b)) → K)))) =
      tprod K (fun _ : Fin n => (1 : K)) := by
    rw [lm_sum, lm_sum, Fin.sum_univ_two]
    have h0 : PiTensorProduct.map f
        (groupLegsMap K g (fun w => ((b : Fin A) → Fin (edgeDim u v 2 w b)) → K)
          (tprod K (fun w => (Pi.single (GTCP4Base.edgeLab' u v 0 w) (1 : K) :
            ((b : Fin A) → Fin (edgeDim u v 2 w b)) → K)))) =
        tprod K (fun _ : Fin n => (1 : K)) := by
      rw [groupLegsMap_tprod, PiTensorProduct.map_tprod]
      congr 1; funext i; dsimp [f]; rw [PiTensorProduct.lift.tprod]
      change (∏ w : {w : Fin A // g w = i},
          (Pi.single (GTCP4Base.edgeLab' u v 0 w.1) (1 : K) :
            ((b : Fin A) → Fin (edgeDim u v 2 w.1 b)) → K)
            (GTCP4Base.edgeLab' u v 0 w.1)) = 1
      refine Finset.prod_eq_one fun w _ => ?_
      simp
    have h1 : PiTensorProduct.map f
        (groupLegsMap K g (fun w => ((b : Fin A) → Fin (edgeDim u v 2 w b)) → K)
          (tprod K (fun w => (Pi.single (GTCP4Base.edgeLab' u v 1 w) (1 : K) :
            ((b : Fin A) → Fin (edgeDim u v 2 w b)) → K)))) = 0 := by
      rw [groupLegsMap_tprod, PiTensorProduct.map_tprod]
      refine (PiTensorProduct.tprod K).map_coord_zero (g u) ?_
      dsimp [f]; rw [PiTensorProduct.lift.tprod]
      refine Finset.prod_eq_zero (Finset.mem_univ (⟨u, rfl⟩ : {w : Fin A // g w = g u})) ?_
      have hne_lab : GTCP4Base.edgeLab' u v (0 : Fin 2) u ≠ GTCP4Base.edgeLab' u v (1 : Fin 2) u := by
        intro heq
        have hv := congrArg Fin.val (congrFun heq v)
        dsimp [GTCP4Base.edgeLab'] at hv
        rw [dif_pos ⟨rfl, rfl⟩, dif_pos ⟨rfl, rfl⟩] at hv
        simp only [Fin.val_cast, Fin.val_zero, Fin.val_one] at hv
        omega
      change (Pi.single (GTCP4Base.edgeLab' u v 1 u) (1 : K) :
          ((b : Fin A) → Fin (edgeDim u v 2 u b)) → K) (GTCP4Base.edgeLab' u v 0 u) = 0
      rw [Pi.single_apply, if_neg hne_lab]
    rw [h0, h1, add_zero]
  have he1 : (groupLegsObj g (edgeTensor K u v 2)).t =
      groupLegsMap K g (fun w => ((b : Fin A) → Fin (edgeDim u v 2 w b)) → K)
        (∑ c : Fin 2, tprod K (fun w => (Pi.single (GTCP4Base.edgeLab' u v c w) (1 : K) :
          ((b : Fin A) → Fin (edgeDim u v 2 w b)) → K))) := by
    change groupLegsMap K g (edgeTensor K u v 2).V (edgeTensor K u v 2).t = _
    rw [GTCP4Base.edgeTensor_t_eq' (K := K) u v huv]
    rfl
  change PiTensorProduct.map f (groupLegsObj g (edgeTensor K u v 2)).t =
    (TensorObj.oneObj (K := K) (d := n)).t
  rw [he1]
  exact haux

private lemma sectorOffset_add_lt_sum' {n : ℕ} (a : Fin n → ℕ) (i : Fin n) {t : ℕ}
    (ht : t < a i) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin n => j < i), a j) + t < ∑ j : Fin n, a j := by
  have h1 : (∑ j ∈ Finset.univ.filter (fun j : Fin n => j < i), a j) + a i ≤ ∑ j : Fin n, a j := by
    rw [← Finset.add_sum_erase Finset.univ a (Finset.mem_univ i), add_comm (a i)]
    refine Nat.add_le_add_right (Finset.sum_le_sum_of_subset fun x hx => ?_) _
    have hx' := (Finset.mem_filter.mp hx).2
    exact Finset.mem_erase.mpr ⟨ne_of_lt hx', Finset.mem_univ _⟩
  omega

private lemma blockPartitionExists' {n : ℕ} (a : Fin n → ℕ) (u : Fin (∑ i : Fin n, a i)) :
    ∃ i : Fin n, (∑ j ∈ Finset.univ.filter (fun j : Fin n => j < i), a j) ≤ u.1 ∧
      u.1 < (∑ j ∈ Finset.univ.filter (fun j : Fin n => j < i), a j) + a i := by
  classical
  let off (i : Fin n) : ℕ := ∑ j ∈ Finset.univ.filter (fun j : Fin n => j < i), a j
  have h0 : 0 < n := by
    by_contra hn0
    have h0' : n = 0 := by omega
    subst h0'
    exact Nat.not_lt_zero u.1 (by simpa using u.2)
  have hne : (Finset.univ.filter fun i : Fin n => off i ≤ u.1).Nonempty := by
    refine ⟨⟨0, h0⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    have h0_off : off ⟨0, h0⟩ = 0 :=
      Finset.sum_eq_zero fun t ht => absurd (Finset.mem_filter.mp ht).2 (by simp [Fin.lt_def])
    rw [h0_off]; exact Nat.zero_le _
  set S := Finset.univ.filter fun i : Fin n => off i ≤ u.1
  set imax := S.max' hne
  have himax_le : off imax ≤ u.1 := (Finset.mem_filter.mp (Finset.max'_mem S hne)).2
  refine ⟨imax, himax_le, ?_⟩
  by_contra hge
  have hge' : off imax + a imax ≤ u.1 := Nat.le_of_not_lt hge
  by_cases hlast : imax.1 + 1 < n
  · let inext : Fin n := ⟨imax.1 + 1, hlast⟩
    have hoff_next : off inext = off imax + a imax := by
      dsimp [off, inext]
      have hsplit : Finset.univ.filter (fun j : Fin n => j < ⟨imax.1 + 1, hlast⟩) =
          insert imax (Finset.univ.filter (fun j : Fin n => j < imax)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.lt_def, Fin.ext_iff]
        omega
      rw [hsplit, Finset.sum_insert (by simp), add_comm]
    have hin_S : inext ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hoff_next ▸ hge'⟩
    have hle_max : inext ≤ imax := Finset.le_max' S inext hin_S
    rw [Fin.le_def] at hle_max; dsimp [inext] at hle_max; omega
  · have hsum_eq : ∑ i : Fin n, a i = off imax + a imax := by
      rw [← Finset.add_sum_erase Finset.univ a (Finset.mem_univ imax), add_comm (a imax)]
      congr 1
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext x
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter, true_and,
        Fin.lt_def]
      refine ⟨fun hne_x => ?_, fun hlt h => lt_irrefl _ (congrArg Fin.val h ▸ hlt)⟩
      exact lt_of_le_of_ne
        (Nat.le_of_lt_succ (lt_of_lt_of_le x.2 (Nat.not_lt.mp hlast)))
        (Fin.val_ne_of_ne hne_x)
    exact absurd (hsum_eq.trans_le hge') (not_le_of_gt u.2)

private lemma off_add_le_of_lt' {n : ℕ} (a : Fin n → ℕ) {j k : Fin n} (hjk : j < k) :
    (∑ t ∈ Finset.univ.filter (fun t : Fin n => t < j), a t) + a j ≤
      ∑ t ∈ Finset.univ.filter (fun t : Fin n => t < k), a t := by
  have hsub : insert j (Finset.univ.filter (fun t : Fin n => t < j)) ⊆
      Finset.univ.filter (fun t : Fin n => t < k) := by
    intro t ht
    rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
    rcases Finset.mem_insert.mp ht with rfl | ht'
    · exact hjk
    · exact lt_trans (Finset.mem_filter.mp ht').2 hjk
  rw [add_comm (∑ _ ∈ _, _), ← Finset.sum_insert (by simp)]
  exact Finset.sum_le_sum_of_subset hsub

private noncomputable def blockMap' {n : ℕ} (a : Fin n → ℕ) (u : Fin (∑ i : Fin n, a i)) : Fin n :=
  Classical.choose (blockPartitionExists' a u)

private lemma blockMap'_spec {n : ℕ} (a : Fin n → ℕ) (u : Fin (∑ i : Fin n, a i)) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin n => j < blockMap' a u), a j) ≤ u.1 ∧
      u.1 < (∑ j ∈ Finset.univ.filter (fun j : Fin n => j < blockMap' a u), a j) +
        a (blockMap' a u) :=
  Classical.choose_spec (blockPartitionExists' a u)

private lemma blockMap'_eq_iff {n : ℕ} (a : Fin n → ℕ) (u : Fin (∑ i : Fin n, a i)) (i : Fin n) :
    blockMap' a u = i ↔
      (∑ j ∈ Finset.univ.filter (fun j : Fin n => j < i), a j) ≤ u.1 ∧
        u.1 < (∑ j ∈ Finset.univ.filter (fun j : Fin n => j < i), a j) + a i := by
  refine ⟨fun h => h ▸ blockMap'_spec a u, fun ⟨h1, h2⟩ => ?_⟩
  obtain ⟨k1, k2⟩ := blockMap'_spec a u
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := off_add_le_of_lt' a hlt; omega
  · have := off_add_le_of_lt' a hgt; omega

private lemma blockMap'_mono {n : ℕ} (a : Fin n → ℕ) : Monotone (blockMap' a) := by
  intro u v huv
  by_contra hnot
  have hlt : blockMap' a v < blockMap' a u := not_le.mp hnot
  obtain ⟨hu1, _⟩ := blockMap'_spec a u
  obtain ⟨_, hv2⟩ := blockMap'_spec a v
  have := off_add_le_of_lt' a hlt
  have : u.1 ≤ v.1 := huv
  omega

private lemma card_blockMap'_fiber {n : ℕ} (a : Fin n → ℕ) (i : Fin n) :
    Fintype.card {u : Fin (∑ j : Fin n, a j) // blockMap' a u = i} = a i := by
  let off := ∑ j ∈ Finset.univ.filter (fun j : Fin n => j < i), a j
  let e : Fin (a i) ≃ {u : Fin (∑ j : Fin n, a j) // blockMap' a u = i} :=
    { toFun := fun t =>
        ⟨⟨off + t.1, sectorOffset_add_lt_sum' a i t.2⟩,
         (blockMap'_eq_iff a _ i).mpr ⟨by dsimp only; omega, by dsimp only; have := t.2; omega⟩⟩
      invFun := fun u =>
        ⟨u.1.1 - off, by obtain ⟨h1, h2⟩ := (blockMap'_eq_iff a u.1 i).mp u.2; omega⟩
      left_inv := fun t => by ext; dsimp; omega
      right_inv := fun u => by
        obtain ⟨h1, _⟩ := (blockMap'_eq_iff a u.1 i).mp u.2
        ext; dsimp; omega }
  simpa using (Fintype.card_congr e).symm

private lemma tensorQ_fin_prod_le {K : Type u} [Field K] {n : ℕ} (hn : 1 < n)
    {ι : Type} [DecidableEq ι] (s : Finset ι) (f₁ f₂ : ι → TensorQ K n)
    (hs : ∀ p ∈ s, (TensorQ.tensorStrassen K n hn).le (f₁ p) (f₂ p)) :
    (TensorQ.tensorStrassen K n hn).le (∏ p ∈ s, f₁ p) (∏ p ∈ s, f₂ p) := by
  have hmul : ∀ {x₁ y₁ x₂ y₂ : TensorQ K n},
      (TensorQ.tensorStrassen K n hn).le x₁ y₁ →
      (TensorQ.tensorStrassen K n hn).le x₂ y₂ →
      (TensorQ.tensorStrassen K n hn).le (x₁ * x₂) (y₁ * y₂) := by
    intro x₁ y₁ x₂ y₂ h1 h2
    refine (TensorQ.tensorStrassen K n hn).le_trans _ _ _
      ((TensorQ.tensorStrassen K n hn).mul_right x₁ y₁ h1 x₂) ?_
    rw [mul_comm y₁ x₂, mul_comm y₁ y₂]
    exact (TensorQ.tensorStrassen K n hn).mul_right x₂ y₂ h2 y₁
  induction s using Finset.induction_on with
  | empty => simp
  | insert p s hp ih =>
    rw [Finset.prod_insert hp, Finset.prod_insert hp]
    exact hmul (hs p (Finset.mem_insert_self p s))
      (ih fun x hx => hs x (Finset.mem_insert_of_mem hx))

private lemma cross_edgeTensor_le {K : Type u} [Field K] {A n : ℕ} (hn : 1 < n)
    (g : Fin A → Fin n) (hg_mono : Monotone g) (b : Fin n → ℕ)
    (hb_card : ∀ i : Fin n, Fintype.card {u : Fin A // g u = i} = b i)
    (upperPairsN : Finset (Fin n × Fin n))
    (hupN : ∀ q : Fin n × Fin n, q ∈ upperPairsN ↔ q.1 < q.2)
    (crossSet : Finset (Fin A × Fin A))
    (hcross : ∀ p : Fin A × Fin A, p ∈ crossSet ↔ p.1 < p.2 ∧ g p.1 ≠ g p.2) :
    (TensorQ.tensorStrassen K n hn).le
      (∏ q ∈ upperPairsN, (TensorQ.toQ (edgeTensor K q.1 q.2 2)) ^ (b q.1 * b q.2))
      (∏ p ∈ crossSet, TensorQ.toQ (groupLegsObj g (edgeTensor K p.1 p.2 2))) := by
  have hmaps : ∀ p ∈ crossSet, (g p.1, g p.2) ∈ upperPairsN := fun p hp => by
    obtain ⟨hlt, hne⟩ := (hcross p).mp hp
    exact (hupN _).mpr (lt_of_le_of_ne (hg_mono hlt.le) hne)
  rw [← Finset.prod_fiberwise_of_maps_to hmaps]
  refine tensorQ_fin_prod_le hn upperPairsN _ _ fun q hq => ?_
  have hq_lt : q.1 < q.2 := (hupN q).mp hq
  have hcard_fib : (crossSet.filter (fun p => (g p.1, g p.2) = q)).card = b q.1 * b q.2 := by
    let fibEquiv :
        {p : Fin A × Fin A // p ∈ crossSet.filter (fun p => (g p.1, g p.2) = q)} ≃
        {u : Fin A // g u = q.1} × {v : Fin A // g v = q.2} :=
      { toFun := fun ⟨p, hp⟩ =>
          have heq := (Finset.mem_filter.mp hp).2
          (⟨p.1, congrArg Prod.fst heq⟩, ⟨p.2, congrArg Prod.snd heq⟩)
        invFun := fun ⟨u, v⟩ =>
          ⟨(u.1, v.1), Finset.mem_filter.mpr ⟨(hcross (u.1, v.1)).mpr ⟨by
            by_contra hnot
            have hle : g v.1 ≤ g u.1 := hg_mono (not_lt.mp hnot)
            rw [u.2, v.2] at hle
            exact not_le_of_gt hq_lt hle, by rw [u.2, v.2]; exact hq_lt.ne⟩,
            Prod.ext u.2 v.2⟩⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
    have hc := Fintype.card_congr fibEquiv
    simp only [Fintype.card_coe, Fintype.card_prod] at hc
    rw [hc, hb_card q.1, hb_card q.2]
  rw [← hcard_fib, ← Finset.prod_const]
  refine tensorQ_fin_prod_le hn _ _ _ fun p hp => ?_
  obtain ⟨hp_c, hp_eq⟩ := Finset.mem_filter.mp hp
  have h1 : g p.1 = q.1 := congrArg Prod.fst hp_eq
  have h2 : g p.2 = q.2 := congrArg Prod.snd hp_eq
  change TensorQ.le _ _
  rw [TensorQ.le_toQ, ← h1, ← h2]
  exact groupLegsObj_edgeTensor_ne g ((hcross p).mp hp_c).2

lemma wt_completeGraph_upper_bound {K : Type u} [Field K] {n : ℕ} (hn : 2 ≤ n)
    (hX_pos : 0 < MME.tensorAsymptoticRank (wt K (graphDim (⊤ : SimpleGraph (Fin n)) 2))) :
    Real.logb 2 (MME.tensorAsymptoticRank (wt K (graphDim (⊤ : SimpleGraph (Fin n)) 2))) ≤
      (n : ℝ) ^ 2 / 4 := by
  have hn1 : 1 < n := by omega
  set X := wt K (graphDim (⊤ : SimpleGraph (Fin n)) 2)
  rw [Real.logb_le_iff_le_rpow (by norm_num) hX_pos]
  rw [MME.TensorQ.tensorAsymptoticRank_eq hn1 X, MME.mme_strassen_duality]
  have : Nonempty (Spec K n hn1) :=
    MME.mme_spectrum_nonempty (MME.TensorQ.tensorStrassen K n hn1)
  refine ciSup_le fun φ => ?_
  let upperPairs : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.1 < p.2
  let Q := graphDim (⊤ : SimpleGraph (Fin n)) 2
  let P : List (Fin n × Fin n) := upperPairs.toList
  have hQ_dim : IsDimMatrix Q :=
    ⟨by ext a b; dsimp [Q, graphDim]; simp only [SimpleGraph.top_adj]
        by_cases hab : a = b
        · subst hab; simp only [ne_eq, not_true_eq_false, ↓reduceIte]
        · rw [if_pos hab, if_pos (Ne.symm hab)],
     fun a b => by dsimp [Q, graphDim]; split_ifs <;> omega,
     fun a => by dsimp [Q, graphDim]; simp only [SimpleGraph.top_adj, ne_eq, not_true_eq_false, ↓reduceIte]⟩
  have hPQ : partialQGen Q P = Q := by
    funext a b
    dsimp [partialQGen, P, upperPairs, Q, graphDim]
    simp only [Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.top_adj]
    by_cases hab : a = b
    · subst hab; simp only [lt_self_iff_false, or_self, ne_eq, not_true_eq_false, ↓reduceIte]
    · rw [if_pos (lt_or_gt_of_ne hab), if_pos hab]
  have hrest : TensorObj.Restrict X (edgeKronGen K Q P) := by
    change TensorObj.Restrict (wt K Q) (edgeKronGen K Q P)
    conv_lhs => rw [← hPQ]
    exact wt_partialQGen_restrict_edgeKronGen (K := K) Q hQ_dim P (Finset.nodup_toList upperPairs)
      fun p hp => (Finset.mem_filter.mp (Finset.mem_toList.mp hp)).2
  have hleQ : (TensorQ.tensorStrassen K n hn1).le (TensorQ.toQ X) (TensorQ.toQ (edgeKronGen K Q P)) :=
    (TensorQ.le_toQ X (edgeKronGen K Q P)).mpr hrest
  have hφ_le : φ (TensorQ.toQ X) ≤ φ (TensorQ.toQ (edgeKronGen K Q P)) := φ.monotone' hleQ
  have hprod_eq : φ (TensorQ.toQ (edgeKronGen K Q P)) =
      ∏ p ∈ upperPairs, φ (TensorQ.toQ (edgeTensor K p.1 p.2 2)) := by
    have hprod_aux : ∀ (L : List (Fin n × Fin n)), (∀ p ∈ L, p.1 < p.2) →
        φ (TensorQ.toQ (edgeKronGen K Q L)) =
          (L.map fun p => φ (TensorQ.toQ (edgeTensor K p.1 p.2 2))).prod := by
      intro L hL
      induction L with
      | nil => dsimp only [edgeKronGen]; exact map_one φ
      | cons p rest ih =>
        have hp_lt := hL p List.mem_cons_self
        have hdim2 : Q p.1 p.2 = 2 := by dsimp [Q, graphDim]; rw [if_pos (by simp only [SimpleGraph.top_adj]; exact hp_lt.ne)]
        dsimp [edgeKronGen]; rw [hdim2, TensorQ.toQ_kron, map_mul,
          ih (fun q hq => hL q (List.mem_cons_of_mem _ hq)), List.map_cons, List.prod_cons]
    rw [hprod_aux P (fun p hp => (Finset.mem_filter.mp (Finset.mem_toList.mp hp)).2)]
    have hms : (P.map (fun p => φ (TensorQ.toQ (edgeTensor K p.1 p.2 2)))).prod =
        (upperPairs.val.map (fun p => φ (TensorQ.toQ (edgeTensor K p.1 p.2 2)))).prod := by
      rw [← Multiset.prod_coe (P.map (fun p => φ (TensorQ.toQ (edgeTensor K p.1 p.2 2)))),
        ← Multiset.map_coe]
      congr 1
      exact Multiset.map_congr (Finset.coe_toList upperPairs) fun _ _ => rfl
    exact hms
  rw [hprod_eq] at hφ_le
  rcases eq_or_lt_of_le hn with rfl | hn3
  · have hup2 : upperPairs = {(0, 1)} := by decide
    rw [hup2, Finset.prod_singleton] at hφ_le
    have hed : (TensorQ.tensorStrassen K 2 hn1).le
        (TensorQ.toQ (edgeTensor K (0 : Fin 2) 1 2)) ((2 : ℕ) : TensorQ K 2) := by
      show TensorQ.le (TensorQ.toQ (edgeTensor K (0 : Fin 2) 1 2)) ((2 : ℕ) : TensorQ K 2)
      rw [TensorQ.natCast_eq, TensorQ.le_toQ]
      exact GTCP4Base.edgeTensor_le_diagObj (0 : Fin 2) 1 (by decide)
    have hφ2 := φ.monotone' hed
    change φ (TensorQ.toQ (edgeTensor K (0 : Fin 2) 1 2)) ≤ φ ((2 : ℕ) : TensorQ K 2) at hφ2
    rw [map_natCast] at hφ2
    calc φ (TensorQ.toQ X) ≤ φ (TensorQ.toQ (edgeTensor K (0 : Fin 2) 1 2)) := hφ_le
      _ ≤ ((2 : ℕ) : ℝ) := hφ2
      _ = (2 : ℝ) ^ ((2 : ℝ) ^ 2 / 4) := by norm_num
  · have hterm_pow : ∀ p ∈ upperPairs,
        φ (TensorQ.toQ (edgeTensor K p.1 p.2 2)) = (2 : ℝ) ^ specWeight φ p.1 p.2 :=
      fun p hp => GTCP4Base.spec_edgeTensor_pow hn1 φ
        (Finset.mem_filter.mp hp).2.ne (by norm_num)
    have hprod_pow : (∏ p ∈ upperPairs, φ (TensorQ.toQ (edgeTensor K p.1 p.2 2))) =
        (2 : ℝ) ^ (∑ p ∈ upperPairs, specWeight φ p.1 p.2) := by
      rw [Finset.prod_congr rfl hterm_pow, Real.rpow_sum_of_pos zero_lt_two]
    rw [hprod_pow] at hφ_le
    have hsum_eq : ∑ p ∈ upperPairs, specWeight φ p.1 p.2 =
        (Nat.choose n 2 : ℝ) * tPhi φ := by
      have hm_ne : (Nat.choose n 2 : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega : 2 ≤ n)).ne'
      dsimp [tPhi, upperPairs]
      rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
      field_simp [hm_ne]
    obtain ⟨hpos_p, hsym_p, hnorm_p, hup_p⟩ := GTCP4Base.lem_profile_basic hn1 hn3 φ
    set t_φ := tPhi φ
    have ht_pos : 0 < t_φ := GTCP4Base.tPhi_pos hn1 hn3 φ
    let F_prof : (Fin (n - 1) → ℕ) → ℝ := fun a =>
      if ∀ j, 0 < a j then profile φ a else 1
    have hF_pos : ∀ a, (∀ j, 0 < a j) → 0 < F_prof a := fun a ha => by
      dsimp [F_prof]; rw [if_pos ha]; exact hpos_p a ha
    have hF_sym : ∀ (a : Fin (n - 1) → ℕ) (σ : Equiv.Perm (Fin (n - 1))),
        (∀ j, 0 < a j) → F_prof (a ∘ σ) = F_prof a := fun a σ ha => by
      dsimp [F_prof]; rw [if_pos (fun j => ha (σ j)), if_pos ha]; exact hsym_p σ a ha
    have hF_one : F_prof (fun _ => 1) = 1 := by
      dsimp [F_prof]; rw [if_pos (fun _ => Nat.one_pos)]
      have h1 := hnorm_p 1 Nat.one_pos
      rw [Nat.cast_one, Function.update_eq_self] at h1; exact h1
    have hF_conc : ∀ (a : Fin (n - 1) → ℕ) (j : Fin (n - 1)),
        (∀ k, 0 < a k) → 2 ≤ a j →
        F_prof (Function.update a j (a j + 1)) + F_prof (Function.update a j (a j - 1)) ≤
          2 * F_prof a := fun a j ha haj => by
      have ha1 : ∀ k, 0 < Function.update a j (a j + 1) k := fun k => by
        by_cases hk : k = j
        · subst hk; rw [Function.update_self]; omega
        · rw [Function.update_of_ne hk]; exact ha k
      have ha2 : ∀ k, 0 < Function.update a j (a j - 1) k := fun k => by
        by_cases hk : k = j
        · subst hk; rw [Function.update_self]; omega
        · rw [Function.update_of_ne hk]; exact ha k
      dsimp [F_prof]; rw [if_pos ha1, if_pos ha2, if_pos ha]
      have h1 := GTCP45.lem_concavity hn1 hn3 φ j a ha (a j) haj; rwa [Function.update_eq_self] at h1
    have hF_trip : ∀ (a : Fin (n - 1) → ℕ) (j : Fin (n - 1)),
        (∀ k, 0 < a k) →
        3 * F_prof a ≤
          F_prof (Function.update a j (3 * a j + ∑ k ∈ Finset.univ.erase j, (a k - 1))) :=
      fun a j ha => by
        have ha3 : ∀ k, 0 < Function.update a j
            (3 * a j + ∑ k' ∈ Finset.univ.erase j, (a k' - 1)) k := fun k => by
          by_cases hk : k = j
          · subst hk; rw [Function.update_self]; have := ha k; omega
          · rw [Function.update_of_ne hk]; exact ha k
        dsimp [F_prof]; rw [if_pos ha, if_pos ha3]
        have h1 := GTCP48.lem_tripling hn1 hn3 φ j a ha (a j) (ha j); rwa [Function.update_eq_self] at h1
    have hgrowth_a : ∀ a : ℕ, 2 ≤ a →
        2 * ((n - 1 : ℕ) : ℝ) / (n : ℝ) ≤
          (1 / t_φ) * (1 + Real.log ((n - 1 : ℕ) : ℝ) / Real.log (a : ℝ)) := by
      intro a ha2
      have ha_pos : 0 < a := by omega
      have hg := GTCP410.lem_diagonal_growth hn3 F_prof hF_pos hF_sym hF_one hF_conc hF_trip ha_pos
      dsimp [F_prof] at hg
      rw [if_pos (fun _ => ha_pos)] at hg
      have hu := hup_p (fun _ => a) (fun _ => ha_pos)
      have hout_le : ((1 + ∑ _j : Fin (n - 1), (a - 1) : ℕ) : ℝ) ≤
          ((n - 1 : ℕ) : ℝ) * (a : ℝ) := by
        have hnat : 1 + ∑ _j : Fin (n - 1), (a - 1) ≤ (n - 1) * a := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          have : (n - 1) * a = (n - 1) * (a - 1) + (n - 1) := by
            conv_lhs => rw [show a = (a - 1) + 1 by omega]
            rw [mul_add, mul_one]
          omega
        exact_mod_cast hnat
      have hsand : (a : ℝ) ^ (2 * ((n - 1 : ℕ) : ℝ) / (n : ℝ)) ≤
          (((n - 1 : ℕ) : ℝ) * (a : ℝ)) ^ (1 / t_φ) :=
        hg.trans (hu.trans (Real.rpow_le_rpow (Nat.cast_nonneg _) hout_le (div_nonneg zero_le_one ht_pos.le)))
      have haR_gt1 : (1 : ℝ) < (a : ℝ) := by exact_mod_cast ha2
      have hloga_pos : 0 < Real.log (a : ℝ) := Real.log_pos haR_gt1
      have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
      have haR_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha_pos
      have hlog := Real.log_le_log (Real.rpow_pos_of_pos haR_pos _) hsand
      rw [Real.log_rpow haR_pos, Real.log_rpow (mul_pos hn1_pos haR_pos),
        Real.log_mul hn1_pos.ne' haR_pos.ne'] at hlog
      have hdiv := (div_le_div_iff_of_pos_right hloga_pos).mpr hlog
      have hrhs : (1 / t_φ * (Real.log ((n - 1 : ℕ) : ℝ) + Real.log (a : ℝ))) / Real.log (a : ℝ) =
          (1 / t_φ) * (1 + Real.log ((n - 1 : ℕ) : ℝ) / Real.log (a : ℝ)) := by
        field_simp [hloga_pos.ne']
        ring
      rw [mul_div_cancel_right₀ _ hloga_pos.ne', hrhs] at hdiv
      exact hdiv
    have hlim_le : 2 * ((n - 1 : ℕ) : ℝ) / (n : ℝ) ≤ 1 / t_φ := by
      have htend : Filter.Tendsto
          (fun m : ℕ => (1 / t_φ) *
            (1 + Real.log ((n - 1 : ℕ) : ℝ) / Real.log (((2 ^ (m + 1) : ℕ) : ℝ))))
          Filter.atTop (nhds ((1 / t_φ) * (1 + 0))) := by
        refine Filter.Tendsto.const_mul _ (tendsto_const_nhds.add ?_)
        have hlog_pow : ∀ m : ℕ, Real.log (((2 ^ (m + 1) : ℕ) : ℝ)) =
            ((m + 1 : ℕ) : ℝ) * Real.log 2 := fun m => by
          rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
        simp_rw [hlog_pow, div_mul_eq_div_div]
        have h1 : Filter.Tendsto
            (fun m : ℕ => (Real.log ((n - 1 : ℕ) : ℝ) / Real.log 2) * (((m + 1 : ℕ) : ℝ))⁻¹)
            Filter.atTop (nhds ((Real.log ((n - 1 : ℕ) : ℝ) / Real.log 2) * 0)) :=
          tendsto_const_nhds.mul
            ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (Filter.tendsto_add_atTop_nat 1))
        simp only [mul_zero] at h1
        refine h1.congr fun m => ?_
        ring
      simp only [add_zero, mul_one] at htend
      exact ge_of_tendsto htend <| Filter.Eventually.of_forall fun m =>
        hgrowth_a (2 ^ (m + 1)) (calc (2 : ℕ) = 2 ^ 1 := rfl
          _ ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right zero_lt_two (by omega))
    have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    rw [div_le_div_iff₀ hn_pos ht_pos] at hlim_le
    have ht_bound : t_φ ≤ (n : ℝ) / (2 * ((n - 1 : ℕ) : ℝ)) := by
      rw [le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hn1_pos)]
      linarith only [hlim_le]
    have hch2 : (Nat.choose n 2 : ℝ) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) / 2 := by
      have hR : (n.choose 2 : ℝ) * 2 = (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by
        exact_mod_cast GTCP410.choose_two_mul_two n
      linarith only [hR]
    have hexp_le : ∑ p ∈ upperPairs, specWeight φ p.1 p.2 ≤ (n : ℝ) ^ 2 / 4 := by
      rw [hsum_eq]
      calc (Nat.choose n 2 : ℝ) * t_φ
          ≤ (Nat.choose n 2 : ℝ) * ((n : ℝ) / (2 * ((n - 1 : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_left ht_bound (Nat.cast_nonneg _)
        _ = (n : ℝ) ^ 2 / 4 := by
            rw [hch2]
            have hn1_ne : ((n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            field_simp [hn1_ne]
            ring
    exact hφ_le.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le)


lemma lem_quadratic_spectral_constraint {K : Type u} [Field K] {n : ℕ} (hn : 1 < n)
    (φ : Spec K n hn) (a : Fin n → ℝ) (ha : 0 ≤ a) :
    4 * (∑ i, ∑ j, if i < j then a i * a j * specWeight φ i j else 0) ≤ (∑ i, a i) ^ 2 := by
  classical
  let upperPairsN : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.1 < p.2
  have hsum_up : (∑ i : Fin n, ∑ j : Fin n, if i < j then a i * a j * specWeight φ i j else 0) =
      ∑ p ∈ upperPairsN, a p.1 * a p.2 * specWeight φ p.1 p.2 := by
    dsimp [upperPairsN]; rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
  rw [hsum_up]
  have hnat : ∀ b : Fin n → ℕ,
      4 * (∑ p ∈ upperPairsN, (b p.1 : ℝ) * (b p.2 : ℝ) * specWeight φ p.1 p.2) ≤
        (∑ i : Fin n, (b i : ℝ)) ^ 2 := by
    intro b
    set A : ℕ := ∑ i : Fin n, b i
    by_cases hA : A ≤ 1
    · have hzero : ∑ p ∈ upperPairsN,
          (b p.1 : ℝ) * (b p.2 : ℝ) * specWeight φ p.1 p.2 = 0 := by
        refine Finset.sum_eq_zero fun p hp => ?_
        have hlt := (Finset.mem_filter.mp hp).2
        have hsum2 : b p.1 + b p.2 ≤ A := by
          dsimp [A]; rw [← Finset.sum_pair hlt.ne]; exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        have hmul0 : b p.1 * b p.2 = 0 := by
          by_cases h1 : b p.1 = 0
          · rw [h1, zero_mul]
          · have : b p.2 = 0 := by omega
            rw [this, mul_zero]
        have hmulR : (b p.1 : ℝ) * (b p.2 : ℝ) = 0 := by exact_mod_cast hmul0
        rw [hmulR, zero_mul]
      rw [hzero, mul_zero]; exact sq_nonneg _
    · have hA2 : 2 ≤ A := by omega
      have hA1 : 1 < A := by omega
      let g : Fin A → Fin n := blockMap' b
      let upperPairsA : Finset (Fin A × Fin A) := Finset.univ.filter fun p => p.1 < p.2
      let P_A : List (Fin A × Fin A) := upperPairsA.toList
      let KA := wt K (graphDim (⊤ : SimpleGraph (Fin A)) 2)
      let gQ : TensorObj K A → TensorQ K n := fun X => TensorQ.toQ (groupLegsObj g X)
      have hgQ_mono : ∀ {X Y : TensorObj K A}, TensorObj.Restrict X Y →
          (TensorQ.tensorStrassen K n hn).le (gQ X) (gQ Y) := fun h =>
        (TensorQ.le_toQ _ _).mpr (groupLegsObj_restrict g h)
      have hgQ_mul : ∀ X Y : TensorObj K A,
          (TensorQ.tensorStrassen K n hn).le (gQ X * gQ Y) (gQ (X.kron Y)) := fun X Y => by
        dsimp [gQ]
        change TensorQ.le (TensorQ.toQ ((groupLegsObj g X).kron (groupLegsObj g Y)))
          (TensorQ.toQ (groupLegsObj g (X.kron Y)))
        rw [TensorQ.le_toQ]
        exact groupLegsObj_kron_restrict g X Y
      have hgQ_one : (TensorQ.tensorStrassen K n hn).le
          (1 : TensorQ K n) (gQ (TensorObj.oneObj (K := K) (d := A))) := by
        dsimp [gQ]; change TensorQ.le (TensorQ.toQ TensorObj.oneObj) _
        rw [TensorQ.le_toQ]; exact groupLegsObj_one_restrict g
      have hmul_le_mul : ∀ {x₁ y₁ x₂ y₂ : TensorQ K n},
          (TensorQ.tensorStrassen K n hn).le x₁ y₁ →
          (TensorQ.tensorStrassen K n hn).le x₂ y₂ →
          (TensorQ.tensorStrassen K n hn).le (x₁ * x₂) (y₁ * y₂) := by
        intro x₁ y₁ x₂ y₂ h1 h2
        refine (TensorQ.tensorStrassen K n hn).le_trans _ _ _
          ((TensorQ.tensorStrassen K n hn).mul_right x₁ y₁ h1 x₂) ?_
        rw [mul_comm y₁ x₂, mul_comm y₁ y₂]
        exact (TensorQ.tensorStrassen K n hn).mul_right x₂ y₂ h2 y₁
      have hfin_prod_le : ∀ {ι : Type} [DecidableEq ι] (s : Finset ι)
          (f₁ f₂ : ι → TensorQ K n),
          (∀ p ∈ s, (TensorQ.tensorStrassen K n hn).le (f₁ p) (f₂ p)) →
          (TensorQ.tensorStrassen K n hn).le (∏ p ∈ s, f₁ p) (∏ p ∈ s, f₂ p) := by
        intro ι _ s f₁ f₂ hs
        induction s using Finset.induction_on with
        | empty => rw [Finset.prod_empty, Finset.prod_empty]; exact (TensorQ.tensorStrassen K n hn).le_refl _
        | insert p s hp ih =>
          rw [Finset.prod_insert hp, Finset.prod_insert hp]
          exact hmul_le_mul (hs p (Finset.mem_insert_self p s))
            (ih fun x hx => hs x (Finset.mem_insert_of_mem hx))
      have hprod_le_gQ : ∀ (s : List (Fin A × Fin A)), (∀ p ∈ s, p.1 < p.2) →
          (TensorQ.tensorStrassen K n hn).le
            (s.map fun p => gQ (edgeTensor K p.1 p.2 2)).prod
            (gQ (edgeKronGen K (graphDim (⊤ : SimpleGraph (Fin A)) 2) s)) := by
        intro s hs
        induction s with
        | nil => simpa only [List.map_nil, List.prod_nil, edgeKronGen] using hgQ_one
        | cons p rest ih =>
          have hp_lt : p.1 < p.2 := hs p List.mem_cons_self
          have hrest_lt : ∀ q ∈ rest, q.1 < q.2 := fun q hq => hs q (List.mem_cons_of_mem _ hq)
          have hdim2 : graphDim (⊤ : SimpleGraph (Fin A)) 2 p.1 p.2 = 2 := by
            dsimp [graphDim]; rw [if_pos (by simp only [SimpleGraph.top_adj]; exact hp_lt.ne)]
          dsimp [edgeKronGen]; rw [List.map_cons, List.prod_cons, hdim2]
          exact (TensorQ.tensorStrassen K n hn).le_trans _ _ _
            (hmul_le_mul ((TensorQ.tensorStrassen K n hn).le_refl _) (ih hrest_lt)) (hgQ_mul _ _)
      have hKA_dim : IsDimMatrix (graphDim (⊤ : SimpleGraph (Fin A)) 2) :=
        ⟨by ext i j; dsimp [graphDim]; by_cases hij : i = j <;> simp [hij, ne_comm],
         fun i j => by dsimp [graphDim]; split_ifs <;> omega,
         fun i => by dsimp [graphDim]; simp⟩
      have hP_A_lt : ∀ p ∈ P_A, p.1 < p.2 :=
        fun p hp => (Finset.mem_filter.mp (Finset.mem_toList.mp hp)).2
      have hprod_eq_A :
          (P_A.map fun p => gQ (edgeTensor K p.1 p.2 2)).prod =
            ∏ p ∈ upperPairsA, gQ (edgeTensor K p.1 p.2 2) := by
        rw [← Multiset.prod_coe (P_A.map fun p => gQ (edgeTensor K p.1 p.2 2)),
          ← Multiset.map_coe]
        congr 1
        exact Multiset.map_congr (Finset.coe_toList upperPairsA) fun _ _ => rfl
      have hA_le_KA : (TensorQ.tensorStrassen K n hn).le
          (∏ p ∈ upperPairsA, gQ (edgeTensor K p.1 p.2 2)) (gQ KA) := by
        rw [← hprod_eq_A]
        exact (TensorQ.tensorStrassen K n hn).le_trans _ _ _ (hprod_le_gQ P_A hP_A_lt)
          (hgQ_mono (edgeKron_upper_restrict_wt (graphDim (⊤ : SimpleGraph (Fin A)) 2) hKA_dim))
      have hint_ge1 : (TensorQ.tensorStrassen K n hn).le (1 : TensorQ K n)
          (∏ p ∈ upperPairsA.filter (fun p => g p.1 = g p.2), gQ (edgeTensor K p.1 p.2 2)) := by
        have hall : ∀ s : Finset (Fin A × Fin A),
            (∀ p ∈ s, (TensorQ.tensorStrassen K n hn).le (1 : TensorQ K n)
              (gQ (edgeTensor K p.1 p.2 2))) →
            (TensorQ.tensorStrassen K n hn).le (1 : TensorQ K n)
              (∏ p ∈ s, gQ (edgeTensor K p.1 p.2 2)) := by
          intro s hs
          induction s using Finset.induction_on with
          | empty => rw [Finset.prod_empty]; exact (TensorQ.tensorStrassen K n hn).le_refl _
          | insert p s hp ih =>
            rw [Finset.prod_insert hp, ← one_mul (1 : TensorQ K n)]
            exact hmul_le_mul
              (hs p (Finset.mem_insert_self p s))
              (ih fun x hx => hs x (Finset.mem_insert_of_mem hx))
        refine hall _ fun p hp => ?_
        have hp_mem := Finset.mem_filter.mp hp
        have hlt := (Finset.mem_filter.mp hp_mem.1).2
        dsimp [gQ]; change TensorQ.le (TensorQ.toQ TensorObj.oneObj) _
        rw [TensorQ.le_toQ]
        exact groupLegsObj_edgeTensor_eq_ge1 g hlt.ne hp_mem.2
      set crossSet := upperPairsA.filter (fun p => ¬ g p.1 = g p.2)
      have hcross_le : (TensorQ.tensorStrassen K n hn).le
          (∏ q ∈ upperPairsN, (TensorQ.toQ (edgeTensor K q.1 q.2 2)) ^ (b q.1 * b q.2))
          (∏ p ∈ crossSet, gQ (edgeTensor K p.1 p.2 2)) :=
        cross_edgeTensor_le hn g (blockMap'_mono b) b (card_blockMap'_fiber b)
          upperPairsN (fun q => by simp [upperPairsN])
          crossSet (fun p => by simp [crossSet, upperPairsA])
      have hsplitA : (∏ p ∈ upperPairsA, gQ (edgeTensor K p.1 p.2 2)) =
          (∏ p ∈ upperPairsA.filter (fun p => g p.1 = g p.2), gQ (edgeTensor K p.1 p.2 2)) *
            (∏ p ∈ crossSet, gQ (edgeTensor K p.1 p.2 2)) :=
        (Finset.prod_filter_mul_prod_filter_not upperPairsA (fun p => g p.1 = g p.2) _).symm
      have hTb_le : (TensorQ.tensorStrassen K n hn).le
          (∏ q ∈ upperPairsN, (TensorQ.toQ (edgeTensor K q.1 q.2 2)) ^ (b q.1 * b q.2))
          (gQ KA) := by
        refine (TensorQ.tensorStrassen K n hn).le_trans _ _ _ ?_ hA_le_KA
        rw [hsplitA, ← one_mul (∏ q ∈ upperPairsN, _)]
        exact hmul_le_mul hint_ge1 hcross_le
      have hφ_le := φ.monotone' hTb_le
      change φ (∏ q ∈ upperPairsN, (TensorQ.toQ (edgeTensor K q.1 q.2 2)) ^ (b q.1 * b q.2)) ≤
        φ (gQ KA) at hφ_le
      have hφ_lhs : φ (∏ q ∈ upperPairsN, (TensorQ.toQ (edgeTensor K q.1 q.2 2)) ^ (b q.1 * b q.2)) =
          (2 : ℝ) ^ (∑ q ∈ upperPairsN, (b q.1 : ℝ) * (b q.2 : ℝ) * specWeight φ q.1 q.2) := by
        rw [map_prod]
        have hterm : ∀ q ∈ upperPairsN,
            φ ((TensorQ.toQ (edgeTensor K q.1 q.2 2)) ^ (b q.1 * b q.2)) =
              (2 : ℝ) ^ ((b q.1 : ℝ) * (b q.2 : ℝ) * specWeight φ q.1 q.2) := fun q hq => by
          rw [map_pow, GTCP4Base.spec_edgeTensor_pow hn φ (Finset.mem_filter.mp hq).2.ne (by norm_num)]
          rw [Nat.cast_ofNat, ← Real.rpow_natCast ((2 : ℝ) ^ specWeight φ q.1 q.2),
            ← Real.rpow_mul (by norm_num)]
          congr 1; rw [Nat.cast_mul]; ring
        rw [Finset.prod_congr rfl hterm, Real.rpow_sum_of_pos zero_lt_two]
      have hφ_rhs : φ (gQ KA) ≤ (2 : ℝ) ^ ((A : ℝ) ^ 2 / 4) := by
        have h1 : φ (gQ KA) ≤ MME.tensorAsymptoticRank (groupLegsObj g KA) := by
          dsimp [gQ]
          rw [MME.TensorQ.tensorAsymptoticRank_eq hn (groupLegsObj g KA)]
          exact MME.StrassenPreorder.eval_le_asymptoticRank _ _ φ
        have h2 : MME.tensorAsymptoticRank (groupLegsObj g KA) ≤ MME.tensorAsymptoticRank KA :=
          tensorAsymptoticRank_groupLegsObj_le hA1 g KA
        have hKA_pos : 0 < MME.tensorAsymptoticRank KA := by
          have hS0 : ({⟨0, by omega⟩} : Finset (Fin A)) ≠ Finset.univ := fun h => by
            have h1 : (⟨1, by omega⟩ : Fin A) ∈ ({⟨0, by omega⟩} : Finset (Fin A)) :=
              h ▸ Finset.mem_univ _
            simp at h1
          exact lt_of_lt_of_le (Real.rpow_pos_of_pos zero_lt_two _)
            (wt_cut_lower_bound hA2 hKA_dim {⟨0, by omega⟩} (Finset.singleton_nonempty _) hS0).1
        have h3 := wt_completeGraph_upper_bound (K := K) hA2 hKA_pos
        rw [Real.logb_le_iff_le_rpow (by norm_num) hKA_pos] at h3
        exact h1.trans (h2.trans h3)
      rw [hφ_lhs] at hφ_le
      have hexp_le : ∑ q ∈ upperPairsN, (b q.1 : ℝ) * (b q.2 : ℝ) * specWeight φ q.1 q.2 ≤
          (A : ℝ) ^ 2 / 4 := by
        by_contra hnot; push Not at hnot
        have hlt := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hnot
        linarith only [hlt, hφ_le, hφ_rhs]
      have hA_cast : (A : ℝ) = ∑ i : Fin n, (b i : ℝ) := by dsimp [A]; push_cast; rfl
      rw [hA_cast] at hexp_le
      linarith only [hexp_le]
  have hseq : ∀ m : ℕ, 1 ≤ m →
      4 * (∑ p ∈ upperPairsN,
        ((Nat.floor ((m : ℝ) * a p.1) : ℝ) / (m : ℝ)) *
        ((Nat.floor ((m : ℝ) * a p.2) : ℝ) / (m : ℝ)) * specWeight φ p.1 p.2) ≤
      (∑ i : Fin n, (Nat.floor ((m : ℝ) * a i) : ℝ) / (m : ℝ)) ^ 2 := by
    intro m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    let b : Fin n → ℕ := fun i => Nat.floor ((m : ℝ) * a i)
    have hb := hnat b
    have hdiv := div_le_div_of_nonneg_right hb (sq_nonneg (m : ℝ))
    have hlhs : (4 * ∑ p ∈ upperPairsN,
        (b p.1 : ℝ) * (b p.2 : ℝ) * specWeight φ p.1 p.2) / (m : ℝ) ^ 2 =
        4 * ∑ p ∈ upperPairsN,
          ((b p.1 : ℝ) / (m : ℝ)) * ((b p.2 : ℝ) / (m : ℝ)) * specWeight φ p.1 p.2 := by
      rw [mul_div_assoc, Finset.sum_div]; congr 1
      refine Finset.sum_congr rfl fun p _ => ?_
      field_simp [hm_pos.ne']
    have hrhs : (∑ i : Fin n, (b i : ℝ)) ^ 2 / (m : ℝ) ^ 2 =
        (∑ i : Fin n, (b i : ℝ) / (m : ℝ)) ^ 2 := by
      rw [← div_pow, Finset.sum_div]
    rwa [hlhs, hrhs] at hdiv
  have hcoord_tend : ∀ i : Fin n,
      Filter.Tendsto (fun m : ℕ => (Nat.floor ((m : ℝ) * a i) : ℝ) / (m : ℝ))
        Filter.atTop (nhds (a i)) := by
    intro i
    have hlow : Filter.Tendsto (fun m : ℕ => a i - ((m : ℝ))⁻¹) Filter.atTop (nhds (a i - 0)) :=
      tendsto_const_nhds.sub (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
    simp only [sub_zero] at hlow
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds
      ((Filter.eventually_ge_atTop 1).mono fun m hm => ?_)
      ((Filter.eventually_ge_atTop 1).mono fun m hm => ?_)
    · have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      have hgt := Nat.lt_floor_add_one ((m : ℝ) * a i)
      rw [le_div_iff₀ hm_pos, sub_mul, inv_mul_cancel₀ hm_pos.ne']
      linarith only [hgt]
    · have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      rw [div_le_iff₀ hm_pos]
      exact (Nat.floor_le (mul_nonneg hm_pos.le (ha i))).trans_eq (mul_comm _ _)
  have hlhs_tend : Filter.Tendsto
      (fun m : ℕ => 4 * ∑ p ∈ upperPairsN,
        ((Nat.floor ((m : ℝ) * a p.1) : ℝ) / (m : ℝ)) *
        ((Nat.floor ((m : ℝ) * a p.2) : ℝ) / (m : ℝ)) * specWeight φ p.1 p.2)
      Filter.atTop
      (nhds (4 * ∑ p ∈ upperPairsN, a p.1 * a p.2 * specWeight φ p.1 p.2)) :=
    tendsto_const_nhds.mul <| tendsto_finsetSum _ fun p _ =>
      ((hcoord_tend p.1).mul (hcoord_tend p.2)).mul tendsto_const_nhds
  have hrhs_tend : Filter.Tendsto
      (fun m : ℕ => (∑ i : Fin n, (Nat.floor ((m : ℝ) * a i) : ℝ) / (m : ℝ)) ^ 2)
      Filter.atTop (nhds ((∑ i : Fin n, a i) ^ 2)) :=
    (tendsto_finsetSum _ fun i _ => hcoord_tend i).pow 2
  exact le_of_tendsto_of_tendsto hlhs_tend hrhs_tend
    ((Filter.eventually_ge_atTop 1).mono hseq)

lemma isPathCPFeasible_specWeight {K : Type u} [Field K] {n : ℕ} (hn : 1 < n)
    (φ : Spec K n hn) : IsPathCPFeasible (specWeight φ) := by
  have hsymm : Matrix.IsSymm (specWeight φ) := by
    ext i j; exact GTCP4Base.specWeight_symm φ j i
  have hdiag : ∀ i : Fin n, specWeight φ i i = 0 := fun i => by
    dsimp [specWeight]; rw [if_pos rfl]
  have hnn : ∀ i j : Fin n, 0 ≤ specWeight φ i j := fun i j => by
    by_cases hij : i = j
    · subst hij; rw [hdiag i]
    · exact (GTCP4Base.specWeight_bounds hn φ hij).1
  refine ⟨hsymm, hdiag, hnn, ?_, fun i j k hij hjk hik =>
    lem_spectral_triangle hn φ hij hik hjk⟩
  intro a ha
  change 0 ≤ a ⬝ᵥ ((Matrix.of (fun _ _ => (1 : ℝ)) - (2 : ℝ) • Matrix.of (specWeight φ)).mulVec a)
  have hall1 : a ⬝ᵥ (Matrix.of (fun _ _ => (1 : ℝ))).mulVec a = (∑ i : Fin n, a i) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, one_mul, ← Finset.sum_mul, sq]
  have hP_sum : a ⬝ᵥ (Matrix.of (specWeight φ)).mulVec a =
      2 * ∑ i : Fin n, ∑ j : Fin n, if i < j then a i * a j * specWeight φ i j else 0 := by
    classical
    let up := (Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 < p.2
    have hpart : (Finset.univ : Finset (Fin n × Fin n)) =
        (up ∪ up.image Prod.swap) ∪ Finset.univ.filter (fun p : Fin n × Fin n => p.1 = p.2) := by
      ext ⟨i, j⟩
      simp only [Finset.mem_univ, Finset.mem_union, up, Finset.mem_filter, Finset.mem_image,
        Prod.swap, Prod.mk.injEq, true_and, true_iff]
      rcases lt_trichotomy i j with h | rfl | h
      · exact .inl (.inl h)
      · exact .inr rfl
      · exact .inl (.inr ⟨(j, i), h, rfl, rfl⟩)
    have hd1 : Disjoint up (up.image Prod.swap) := by
      rw [Finset.disjoint_left]; intro ⟨i, j⟩ h1 h2
      rw [Finset.mem_image] at h2; obtain ⟨⟨u, v⟩, huv, heq⟩ := h2; cases heq
      exact lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp huv).2
    have hd2 : Disjoint (up ∪ up.image Prod.swap)
        (Finset.univ.filter (fun p : Fin n × Fin n => p.1 = p.2)) := by
      rw [Finset.disjoint_right]; intro ⟨i, j⟩ hd hmem
      have hij : i = j := (Finset.mem_filter.mp hd).2; subst hij
      rcases Finset.mem_union.mp hmem with h1 | h2
      · exact lt_irrefl i (Finset.mem_filter.mp h1).2
      · rw [Finset.mem_image] at h2; obtain ⟨⟨u, v⟩, huv, heq⟩ := h2; cases heq
        exact lt_irrefl u (Finset.mem_filter.mp huv).2
    conv_lhs => simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [← Finset.sum_product', Finset.univ_product_univ, hpart,
      Finset.sum_union hd2, Finset.sum_union hd1]
    have hdiag0 : ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 = p.2),
        a p.1 * (Matrix.of (specWeight φ) p.1 p.2 * a p.2) = 0 :=
      Finset.sum_eq_zero fun ⟨i, j⟩ h => by
        have hij : i = j := (Finset.mem_filter.mp h).2; subst hij; simp [Matrix.of_apply, hdiag i]
    have hswap : ∑ p ∈ up.image Prod.swap, a p.1 * (Matrix.of (specWeight φ) p.1 p.2 * a p.2) =
        ∑ p ∈ up, a p.1 * a p.2 * specWeight φ p.1 p.2 := by
      rw [Finset.sum_image (fun _ _ _ _ h => Prod.swap_injective h)]
      refine Finset.sum_congr rfl fun ⟨i, j⟩ _ => ?_
      dsimp [Prod.swap]; rw [GTCP4Base.specWeight_symm φ j i]; ring
    have hup : ∑ p ∈ up, a p.1 * (Matrix.of (specWeight φ) p.1 p.2 * a p.2) =
        ∑ p ∈ up, a p.1 * a p.2 * specWeight φ p.1 p.2 :=
      Finset.sum_congr rfl fun _ _ => by dsimp; ring
    have hup2 : ∑ p ∈ up, a p.1 * a p.2 * specWeight φ p.1 p.2 =
        ∑ i : Fin n, ∑ j : Fin n, if i < j then a i * a j * specWeight φ i j else 0 := by
      dsimp [up]; rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
    rw [hdiag0, add_zero, hswap, hup, ← two_mul, hup2]
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    hall1, hP_sum]
  linarith [lem_quadratic_spectral_constraint hn φ a ha]

lemma uCPDelta_bddAbove {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) :
    BddAbove {v : ℝ | ∃ P : Matrix (Fin n) (Fin n) ℝ, IsPathCPFeasible P ∧
      v = ∑ i, ∑ j, if i < j then W i j * P i j else 0} := by
  refine ⟨∑ i : Fin n, ∑ j : Fin n, if i < j then |W i j| else 0, ?_⟩
  rintro _ ⟨P, hP, rfl⟩
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  split_ifs with hij
  · have hPnn : 0 ≤ P i j := hP.2.2.1 i j
    have hP1 : P i j ≤ 1 := by
      let v : Fin n → ℝ := Pi.single i 1 + Pi.single j 1
      have hv_nn : 0 ≤ v := fun k => add_nonneg
        (by simp [Pi.single_apply]; split_ifs <;> norm_num)
        (by simp [Pi.single_apply]; split_ifs <;> norm_num)
      have hcop := hP.2.2.2.1 v hv_nn
      change 0 ≤ v ⬝ᵥ ((Matrix.of (fun _ _ => (1 : ℝ)) - (2 : ℝ) • P).mulVec v) at hcop
      have hv_sum : ∑ k : Fin n, v k = 2 := by
        have hs : ∀ a : Fin n, ∑ k : Fin n, (Pi.single a (1 : ℝ) : Fin n → ℝ) k = 1 := fun a => by
          rw [Finset.sum_eq_single a]
          · simp
          · intro b _ hba; exact Pi.single_eq_of_ne hba _
          · intro ha; exact absurd (Finset.mem_univ a) ha
        simp only [v, Pi.add_apply, Finset.sum_add_distrib]; linarith [hs i, hs j]
      have hall1 : v ⬝ᵥ (Matrix.of (fun _ _ => (1 : ℝ))).mulVec v = 4 := by
        simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, one_mul, ← Finset.sum_mul, hv_sum]
        norm_num
      have hP_quad : v ⬝ᵥ P.mulVec v = 2 * P i j := by
        have hvi : v i = 1 := by simp [v, Pi.single_eq_same, Pi.single_eq_of_ne hij.ne]
        have hvj : v j = 1 := by simp [v, Pi.single_eq_same, Pi.single_eq_of_ne hij.ne.symm]
        have hvk : ∀ k : Fin n, k ≠ i → k ≠ j → v k = 0 := fun k hki hkj => by
          simp [v, Pi.single_eq_of_ne hki, Pi.single_eq_of_ne hkj]
        have hmulv : ∀ a : Fin n, P.mulVec v a = P a i + P a j := fun a => by
          simp only [Matrix.mulVec, dotProduct]
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
            ← Finset.add_sum_erase (Finset.univ.erase i) _
              (Finset.mem_erase.mpr ⟨hij.ne.symm, Finset.mem_univ j⟩)]
          have h0 : ∑ x ∈ (Finset.univ.erase i).erase j, P a x * v x = 0 :=
            Finset.sum_eq_zero fun k hk => by
              have hkj := Finset.ne_of_mem_erase hk
              have hki := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
              rw [hvk k hki hkj, mul_zero]
          rw [h0, add_zero, hvi, hvj, mul_one, mul_one]
        simp only [dotProduct, hmulv]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase (Finset.univ.erase i) _
            (Finset.mem_erase.mpr ⟨hij.ne.symm, Finset.mem_univ j⟩)]
        have h0 : ∑ x ∈ (Finset.univ.erase i).erase j, v x * (P x i + P x j) = 0 :=
          Finset.sum_eq_zero fun k hk => by
            have hkj := Finset.ne_of_mem_erase hk
            have hki := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
            rw [hvk k hki hkj, zero_mul]
        have hsym : P j i = P i j := Matrix.IsSymm.ext_iff.mp hP.1 i j
        rw [h0, add_zero, hvi, hvj, hP.2.1 i, hP.2.1 j, hsym]
        ring
      rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
        hall1, hP_quad] at hcop
      linarith
    calc W i j * P i j ≤ |W i j| * P i j := mul_le_mul_of_nonneg_right (le_abs_self _) hPnn
      _ ≤ |W i j| * 1 := mul_le_mul_of_nonneg_left hP1 (abs_nonneg _)
      _ = |W i j| := mul_one _
  · exact le_rfl

lemma gammaF_le_uCPDelta {K : Type u} [Field K] {n : ℕ} (hn : 1 < n)
    (W : Matrix (Fin n) (Fin n) ℝ) :
    gammaF K hn W ≤ uCPDelta W := by
  have : Nonempty (Spec K n hn) := MME.mme_spectrum_nonempty (MME.TensorQ.tensorStrassen K n hn)
  refine ciSup_le fun φ => ?_
  exact le_csSup (uCPDelta_bddAbove W) ⟨specWeight φ, isPathCPFeasible_specWeight hn φ, rfl⟩

end GTCP5Base



namespace GTCP614

open GraphTensorCP

private lemma gammaF_pos_smul {K : Type u} [Field K] {n : ℕ} (hn : 1 < n)
    {c : ℝ} (hc : 0 ≤ c) (W : Matrix (Fin n) (Fin n) ℝ) :
    gammaF K hn (c • W) = c * gammaF K hn W := by
  have : Nonempty (Spec K n hn) := MME.mme_spectrum_nonempty (MME.TensorQ.tensorStrassen K n hn)
  have hterm : ∀ φ : Spec K n hn,
      (∑ i : Fin n, ∑ j : Fin n, if i < j then (c • W) i j * specWeight φ i j else 0) =
        c * ∑ i : Fin n, ∑ j : Fin n, if i < j then W i j * specWeight φ i j else 0 := by
    intro φ
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp [Matrix.smul_apply, mul_assoc]
  simp only [gammaF, hterm]
  exact (Real.mul_iSup_of_nonneg hc _).symm

private lemma gammaF_sub_le {K : Type u} [Field K] {n : ℕ} (hn : 1 < n)
    (W₁ W₂ : Matrix (Fin n) (Fin n) ℝ) :
    gammaF K hn W₁ - gammaF K hn W₂ ≤
      ∑ i : Fin n, ∑ j : Fin n, if i < j then |W₁ i j - W₂ i j| else 0 := by
  have : Nonempty (Spec K n hn) := MME.mme_spectrum_nonempty (MME.TensorQ.tensorStrassen K n hn)
  rw [sub_le_iff_le_add]
  refine ciSup_le fun φ => ?_
  have hφ₂ : (∑ i : Fin n, ∑ j : Fin n, if i < j then W₂ i j * specWeight φ i j else 0) ≤
      gammaF K hn W₂ :=
    le_ciSup (GTCP5Base.gammaF_bddAbove hn W₂) φ
  have hdiff : (∑ i : Fin n, ∑ j : Fin n, if i < j then W₁ i j * specWeight φ i j else 0) -
      (∑ i : Fin n, ∑ j : Fin n, if i < j then W₂ i j * specWeight φ i j else 0) ≤
      ∑ i : Fin n, ∑ j : Fin n, if i < j then |W₁ i j - W₂ i j| else 0 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    split_ifs with hij
    · rw [← sub_mul]
      have h0 := (GTCP4Base.specWeight_bounds hn φ hij.ne).1
      have h1 := (GTCP4Base.specWeight_bounds hn φ hij.ne).2
      calc (W₁ i j - W₂ i j) * specWeight φ i j
          ≤ |W₁ i j - W₂ i j| * specWeight φ i j :=
            mul_le_mul_of_nonneg_right (le_abs_self _) h0
        _ ≤ |W₁ i j - W₂ i j| * 1 := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
        _ = |W₁ i j - W₂ i j| := mul_one _
    · norm_num
  linarith

private lemma maxCut_le_gammaF {K : Type u} [Field K] {n : ℕ} (hn : 2 ≤ n)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsWeightMatrix W) :
    maxCut W ≤ gammaF K (by omega) W := by
  have hn1 : 1 < n := by omega
  have : Nonempty {S : Finset (Fin n) // S.Nonempty ∧ S ≠ Finset.univ} := by
    refine ⟨⟨{⟨0, by omega⟩}, Finset.singleton_nonempty _, fun h => ?_⟩⟩
    have h1 : (⟨1, by omega⟩ : Fin n) ∈ ({⟨0, by omega⟩} : Finset (Fin n)) :=
      h ▸ Finset.mem_univ _
    simp at h1
  unfold maxCut
  refine ciSup_le fun S => ?_
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let C_pairs : ℝ := (n : ℝ) * (n : ℝ) + 1
  have hC_pos : 0 < C_pairs := by dsimp [C_pairs]; positivity
  obtain ⟨s, hs_gt⟩ := exists_nat_gt (2 * C_pairs / ε + 1)
  have hs1 : 1 ≤ s := by
    have : 0 < 2 * C_pairs / ε := div_pos (by positivity) hε
    exact_mod_cast (show (1 : ℝ) < (s : ℝ) by linarith).le
  have hsR_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs1
  let Q_s : Matrix (Fin n) (Fin n) ℕ :=
    Matrix.of fun i j => if i = j then 1 else 2 ^ Nat.floor ((s : ℝ) * W i j)
  have hQ_s : IsDimMatrix Q_s :=
    ⟨by ext i j; dsimp [Q_s]; by_cases hij : i = j
        · subst hij; simp
        · rw [if_neg (Ne.symm hij), if_neg hij, Matrix.IsSymm.ext_iff.mp hW.1 i j],
     fun i j => by dsimp [Q_s]; split_ifs <;> [exact le_rfl; exact Nat.one_le_pow _ 2 (by decide)],
     fun i => by dsimp [Q_s]; simp⟩
  let W_s : Matrix (Fin n) (Fin n) ℝ := ((s : ℝ)⁻¹) • logWeight Q_s
  have hlogQ_entry : ∀ i j : Fin n, i < j →
      logWeight Q_s i j = (Nat.floor ((s : ℝ) * W i j) : ℝ) := fun i j hij => by
    simp only [logWeight, Q_s, Matrix.of_apply, if_neg hij.ne, Nat.cast_pow, Nat.cast_ofNat]
    rw [← Real.rpow_natCast, Real.logb_rpow zero_lt_two (by norm_num)]
  have hdiff_p : ∀ i j : Fin n, i < j →
      0 ≤ W i j - W_s i j ∧ W i j - W_s i j ≤ (s : ℝ)⁻¹ := fun i j hij => by
    simp only [W_s, Matrix.smul_apply, smul_eq_mul, hlogQ_entry i j hij]
    have hfl_le : (Nat.floor ((s : ℝ) * W i j) : ℝ) ≤ (s : ℝ) * W i j :=
      Nat.floor_le (mul_nonneg hsR_pos.le (hW.2.2 i j))
    have hfl_gt := Nat.lt_floor_add_one ((s : ℝ) * W i j)
    constructor
    · have hdiv := div_le_div_of_nonneg_right hfl_le hsR_pos.le
      rw [mul_div_cancel_left₀ _ hsR_pos.ne', div_eq_inv_mul] at hdiv; linarith
    · have hdiv := (div_lt_div_iff_of_pos_right hsR_pos).mpr hfl_gt
      rw [mul_div_cancel_left₀ _ hsR_pos.ne', add_div, one_div, div_eq_inv_mul] at hdiv; linarith
  have hQs_cut : cutWeight (logWeight Q_s) S.1 ≤ gammaF K hn1 (logWeight Q_s) :=
    (GTCP5Base.wt_cut_lower_bound hn hQ_s S.1 S.2.1 S.2.2).2.trans
      (GTCP5Base.log_aR_wt_le_gammaF hn hn1 hQ_s)
  have hWs_cut : cutWeight W_s S.1 ≤ gammaF K hn1 W_s := by
    have hscale_cut : cutWeight W_s S.1 = (s : ℝ)⁻¹ * cutWeight (logWeight Q_s) S.1 := by
      dsimp [cutWeight, W_s]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> simp
    rw [hscale_cut, gammaF_pos_smul hn1 (inv_nonneg.mpr hsR_pos.le)]
    exact mul_le_mul_of_nonneg_left hQs_cut (inv_nonneg.mpr hsR_pos.le)
  have hcut_diff : cutWeight W S.1 - cutWeight W_s S.1 ≤ (n : ℝ) * (n : ℝ) * (s : ℝ)⁻¹ := by
    dsimp [cutWeight]
    rw [← Finset.sum_sub_distrib]
    calc ∑ i : Fin n, ((∑ j : Fin n, if i < j ∧ (i ∈ S.1 ↔ j ∉ S.1) then W i j else 0) -
            (∑ j : Fin n, if i < j ∧ (i ∈ S.1 ↔ j ∉ S.1) then W_s i j else 0))
        = ∑ i : Fin n, ∑ j : Fin n,
            if i < j ∧ (i ∈ S.1 ↔ j ∉ S.1) then (W i j - W_s i j) else 0 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
      _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, (s : ℝ)⁻¹ := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          split_ifs with h
          · exact (hdiff_p i j h.1).2
          · exact inv_nonneg.mpr hsR_pos.le
      _ = (n : ℝ) * (n : ℝ) * (s : ℝ)⁻¹ := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
  have hexp_diff : gammaF K hn1 W_s - gammaF K hn1 W ≤ (n : ℝ) * (n : ℝ) * (s : ℝ)⁻¹ := by
    have h1 := gammaF_sub_le (K := K) hn1 W_s W
    refine h1.trans ?_
    calc ∑ i : Fin n, ∑ j : Fin n, (if i < j then |W_s i j - W i j| else 0)
        ≤ ∑ _i : Fin n, ∑ _j : Fin n, (s : ℝ)⁻¹ := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          split_ifs with h
          · rw [abs_sub_comm, abs_of_nonneg (hdiff_p i j h).1]
            exact (hdiff_p i j h).2
          · exact inv_nonneg.mpr hsR_pos.le
      _ = (n : ℝ) * (n : ℝ) * (s : ℝ)⁻¹ := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
  have h2ns : 2 * ((n : ℝ) * (n : ℝ) * (s : ℝ)⁻¹) ≤ ε := by
    have hs_gt2 : 2 * C_pairs / ε < (s : ℝ) := by linarith
    have hs_inv : (s : ℝ)⁻¹ < ε / (2 * C_pairs) := by
      rw [← one_div, div_lt_div_iff₀ hsR_pos (by positivity), one_mul]
      rw [div_lt_iff₀ hε] at hs_gt2
      linarith
    calc 2 * ((n : ℝ) * (n : ℝ) * (s : ℝ)⁻¹)
        ≤ 2 * (C_pairs * (s : ℝ)⁻¹) := by
          have : (n : ℝ) * (n : ℝ) ≤ C_pairs := by dsimp [C_pairs]; linarith
          nlinarith [inv_nonneg.mpr hsR_pos.le]
      _ ≤ 2 * (C_pairs * (ε / (2 * C_pairs))) := by gcongr
      _ = ε := by field_simp [hC_pos.ne']
  linarith

private lemma uCP_le_of_rank_one_cover {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (_hW : IsWeightMatrix W) {b : Fin n → ℝ} (hb_nn : ∀ i, 0 ≤ b i)
    (hcov : ∀ i j : Fin n, i < j → W i j ≤ b i * b j) :
    Supplement.uCP W ≤ (∑ i : Fin n, b i) ^ 2 / 4 := by
  let Z : Matrix (Fin n) (Fin n) ℝ := fun i j => b i * b j
  have hZ_cp : Supplement.IsCompletelyPositive Z :=
    ⟨1, fun _ => b, fun _ => hb_nn, by ext i j; simp [Z]⟩
  have hZ_sum : ∑ i : Fin n, ∑ j : Fin n, Z i j = (∑ i : Fin n, b i) ^ 2 := by
    simp only [Z, sq, ← Finset.mul_sum, ← Finset.sum_mul]
  dsimp [Supplement.uCP]
  have hbdd : BddBelow {c : ℝ | ∃ Z : Matrix (Fin n) (Fin n) ℝ,
      Supplement.IsCompletelyPositive Z ∧ (∀ i j, i < j → W i j ≤ Z i j) ∧
        c = ∑ i, ∑ j, Z i j} := by
    refine ⟨0, ?_⟩
    rintro c ⟨Z', ⟨t, b', hb', rfl⟩, _, rfl⟩
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      Finset.sum_nonneg fun ν _ => mul_nonneg (hb' ν i) (hb' ν j)
  have hle := (csInf_le hbdd ⟨Z, hZ_cp, hcov, rfl⟩).trans_eq hZ_sum
  linarith

private lemma symm_upper_sum_eq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hMsym : M.IsSymm) (hMdiag : ∀ i, M i i = 0) :
    2 * ∑ i : Fin n, ∑ j : Fin n, (if i < j then M i j else 0) = ∑ i : Fin n, ∑ j : Fin n, M i j := by
  let up := (Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 < p.2
  have hpart : (Finset.univ : Finset (Fin n × Fin n)) =
      (up ∪ up.image Prod.swap) ∪ Finset.univ.filter (fun p : Fin n × Fin n => p.1 = p.2) := by
    ext ⟨i, j⟩
    simp only [Finset.mem_univ, Finset.mem_union, up, Finset.mem_filter, Finset.mem_image,
      Prod.swap, Prod.mk.injEq, true_and, true_iff]
    rcases lt_trichotomy i j with h | rfl | h
    · exact .inl (.inl h)
    · exact .inr rfl
    · exact .inl (.inr ⟨(j, i), h, rfl, rfl⟩)
  have hd1 : Disjoint up (up.image Prod.swap) := by
    rw [Finset.disjoint_left]; intro ⟨i, j⟩ h1 h2
    rw [Finset.mem_image] at h2; obtain ⟨⟨u, v⟩, huv, heq⟩ := h2; cases heq
    exact lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp huv).2
  have hd2 : Disjoint (up ∪ up.image Prod.swap)
      (Finset.univ.filter (fun p : Fin n × Fin n => p.1 = p.2)) := by
    rw [Finset.disjoint_right]; intro ⟨i, j⟩ hd hmem
    have hij : i = j := (Finset.mem_filter.mp hd).2; subst hij
    rcases Finset.mem_union.mp hmem with h1 | h2
    · exact lt_irrefl i (Finset.mem_filter.mp h1).2
    · rw [Finset.mem_image] at h2; obtain ⟨⟨u, v⟩, huv, heq⟩ := h2; cases heq
      exact lt_irrefl u (Finset.mem_filter.mp huv).2
  have hdiag0 : ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 = p.2), M p.1 p.2 = 0 :=
    Finset.sum_eq_zero fun ⟨i, j⟩ h => by
      have hij : i = j := (Finset.mem_filter.mp h).2; subst hij; exact hMdiag i
  have hswap : ∑ p ∈ up.image Prod.swap, M p.1 p.2 = ∑ p ∈ up, M p.1 p.2 := by
    rw [Finset.sum_image (fun _ _ _ _ h => Prod.swap_injective h)]
    refine Finset.sum_congr rfl fun ⟨i, j⟩ _ => Matrix.IsSymm.ext_iff.mp hMsym _ _
  have hup2 : ∑ p ∈ up, M p.1 p.2 = ∑ i : Fin n, ∑ j : Fin n, if i < j then M i j else 0 := by
    dsimp [up]; rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
  have hsum_all : (∑ i : Fin n, ∑ j : Fin n, M i j) =
      ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)), M p.1 p.2 :=
    (Fintype.sum_prod_type' (fun i j => M i j)).symm
  rw [hsum_all, hpart, Finset.sum_union hd2, Finset.sum_union hd1, hdiag0, add_zero, hswap,
    ← two_mul, hup2]

private lemma graph_iso_adjMatrix_congr {n : ℕ}
    {G₁ G₂ : SimpleGraph (Fin n)} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (π : Equiv.Perm (Fin n)) (hiso : ∀ i j, G₁.Adj i j ↔ G₂.Adj (π i) (π j)) :
    (∀ i j, (G₁.adjMatrix ℝ) i j = (G₂.adjMatrix ℝ) (π i) (π j)) := fun i j => by
  classical
  simp only [SimpleGraph.adjMatrix_apply]
  exact if_congr (hiso i j) rfl rfl

private lemma graph_iso_gammaF {K : Type u} [Field K] {n : ℕ} (hn : 1 < n)
    {W₁ W₂ : Matrix (Fin n) (Fin n) ℝ} (hW₁ : IsWeightMatrix W₁) (hW₂ : IsWeightMatrix W₂)
    (π : Equiv.Perm (Fin n)) (hperm : ∀ i j, W₁ i j = W₂ (π i) (π j)) :
    gammaF K hn W₁ = gammaF K hn W₂ := by
  have : Nonempty (Spec K n hn) := MME.mme_spectrum_nonempty (MME.TensorQ.tensorStrassen K n hn)
  have heval : ∀ (φ : Spec K n hn) (π' : Equiv.Perm (Fin n))
      {A B : Matrix (Fin n) (Fin n) ℝ}, A.IsSymm → (∀ i, A i i = 0) →
      B.IsSymm → (∀ i, B i i = 0) → (∀ i j, A i j = B (π' i) (π' j)) →
      (∑ i : Fin n, ∑ j : Fin n, if i < j then A i j * specWeight φ i j else 0) =
        (∑ i : Fin n, ∑ j : Fin n, if i < j then B i j * specWeight (GTCP4Base.permuteSpectralPoint φ π'.symm) i j else 0) := by
    intro φ π' A B hAs hAd hBs hBd hAB
    let M₁ : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => A i j * specWeight φ i j
    let M₂ : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j =>
      B i j * specWeight (GTCP4Base.permuteSpectralPoint φ π'.symm) i j
    have hM₁s : M₁.IsSymm := by
      ext i j; simp only [Matrix.transpose_apply, M₁, Matrix.of_apply]
      rw [Matrix.IsSymm.ext_iff.mp hAs i j, GTCP4Base.specWeight_symm φ i j]
    have hM₁d : ∀ i, M₁ i i = 0 := fun i => by simp [M₁, hAd i]
    have hM₂s : M₂.IsSymm := by
      ext i j; simp only [Matrix.transpose_apply, M₂, Matrix.of_apply]
      rw [Matrix.IsSymm.ext_iff.mp hBs i j, GTCP4Base.specWeight_symm _ i j]
    have hM₂d : ∀ i, M₂ i i = 0 := fun i => by simp [M₂, hBd i]
    have h1 := symm_upper_sum_eq M₁ hM₁s hM₁d
    have h2 := symm_upper_sum_eq M₂ hM₂s hM₂d
    have hsum_eq : ∑ i : Fin n, ∑ j : Fin n, M₁ i j = ∑ i : Fin n, ∑ j : Fin n, M₂ i j := by
      rw [← Equiv.sum_comp π' (fun i => ∑ j : Fin n, M₂ i j)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Equiv.sum_comp π' (fun j => M₂ (π' i) j)]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp [M₁, M₂]
      rw [GTCP4Base.specWeight_permuteSpectralPoint φ π'.symm (π' i) (π' j),
        Equiv.symm_apply_apply, Equiv.symm_apply_apply, hAB i j]
    dsimp [M₁, M₂] at h1 h2 hsum_eq
    linarith
  refine le_antisymm ?_ ?_
  · refine ciSup_le fun φ => ?_
    have h1 := heval φ π hW₁.1 hW₁.2.1 hW₂.1 hW₂.2.1 hperm
    rw [h1]
    exact le_ciSup (GTCP5Base.gammaF_bddAbove hn W₂) (GTCP4Base.permuteSpectralPoint φ π.symm)
  · refine ciSup_le fun φ => ?_
    have hperm' : ∀ i j, W₂ i j = W₁ (π.symm i) (π.symm j) := fun i j => by
      rw [hperm (π.symm i) (π.symm j), Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    have h1 := heval φ π.symm hW₂.1 hW₂.2.1 hW₁.1 hW₁.2.1 hperm'
    rw [h1]
    exact le_ciSup (GTCP5Base.gammaF_bddAbove hn W₁) (GTCP4Base.permuteSpectralPoint φ π)

private lemma graph_iso_uCPDelta {n : ℕ}
    {W₁ W₂ : Matrix (Fin n) (Fin n) ℝ} (hW₁ : IsWeightMatrix W₁) (hW₂ : IsWeightMatrix W₂)
    (π : Equiv.Perm (Fin n)) (hperm : ∀ i j, W₁ i j = W₂ (π i) (π j)) :
    uCPDelta W₁ = uCPDelta W₂ := by
  have hle : ∀ (A B : Matrix (Fin n) (Fin n) ℝ) (σ : Equiv.Perm (Fin n)),
      A.IsSymm → (∀ i, A i i = 0) → B.IsSymm → (∀ i, B i i = 0) →
      (∀ i j, A i j = B (σ i) (σ j)) → uCPDelta A ≤ uCPDelta B := by
    intro A B σ hAs hAd hBs hBd hAB
    refine csSup_le ⟨0, 0, ⟨Matrix.isSymm_zero, fun _ => rfl, fun _ _ => le_rfl,
      fun x _ => by
        change 0 ≤ x ⬝ᵥ ((Matrix.of (fun _ _ => (1 : ℝ)) - (2 : ℝ) • 0).mulVec x)
        simp only [smul_zero, sub_zero, dotProduct, Matrix.mulVec, Matrix.of_apply, one_mul,
          ← Finset.sum_mul]
        exact mul_self_nonneg _, fun _ _ _ _ _ _ => by simp⟩, by simp⟩ ?_
    rintro _ ⟨P, hP, rfl⟩
    let Q : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => P (σ.symm i) (σ.symm j)
    have hQ_feas : IsPathCPFeasible Q := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · ext i j; simp only [Matrix.transpose_apply, Q, Matrix.of_apply]
        exact Matrix.IsSymm.ext_iff.mp hP.1 _ _
      · intro i; simp [Q, hP.2.1]
      · intro i j; exact hP.2.2.1 _ _
      · intro x hx
        have hcop := hP.2.2.2.1 (fun k => x (σ k)) (fun k => hx (σ k))
        change 0 ≤ (fun k => x (σ k)) ⬝ᵥ
          ((Matrix.of (fun _ _ => (1 : ℝ)) - (2 : ℝ) • P).mulVec (fun k => x (σ k))) at hcop
        change 0 ≤ x ⬝ᵥ ((Matrix.of (fun _ _ => (1 : ℝ)) - (2 : ℝ) • Q).mulVec x)
        have heq : x ⬝ᵥ ((Matrix.of (fun _ _ : Fin n => (1 : ℝ)) - (2 : ℝ) • Q).mulVec x) =
            (fun k => x (σ k)) ⬝ᵥ
              ((Matrix.of (fun _ _ : Fin n => (1 : ℝ)) - (2 : ℝ) • P).mulVec (fun k => x (σ k))) := by
          simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply, Matrix.of_apply, Matrix.smul_apply,
            smul_eq_mul]
          rw [← Equiv.sum_comp σ (fun i => x i * ∑ j : Fin n, (1 - 2 * Q i j) * x j)]
          refine Finset.sum_congr rfl fun i _ => ?_
          congr 1
          rw [← Equiv.sum_comp σ (fun j => (1 - 2 * Q (σ i) j) * x j)]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp [Q, Equiv.symm_apply_apply]
        linarith
      · intro i j k hij hjk hik
        exact hP.2.2.2.2 (σ.symm i) (σ.symm j) (σ.symm k)
          (σ.symm.injective.ne hij) (σ.symm.injective.ne hjk) (σ.symm.injective.ne hik)
    have hobj : (∑ i : Fin n, ∑ j : Fin n, if i < j then A i j * P i j else 0) =
        ∑ i : Fin n, ∑ j : Fin n, if i < j then B i j * Q i j else 0 := by
      let M₁ : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => A i j * P i j
      let M₂ : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => B i j * Q i j
      have hM₁s : M₁.IsSymm := by
        ext i j; simp only [Matrix.transpose_apply, M₁, Matrix.of_apply]
        rw [Matrix.IsSymm.ext_iff.mp hAs i j, Matrix.IsSymm.ext_iff.mp hP.1 i j]
      have hM₁d : ∀ i, M₁ i i = 0 := fun i => by simp [M₁, hAd i]
      have hM₂s : M₂.IsSymm := by
        ext i j; simp only [Matrix.transpose_apply, M₂, Matrix.of_apply]
        rw [Matrix.IsSymm.ext_iff.mp hBs i j, Matrix.IsSymm.ext_iff.mp hQ_feas.1 i j]
      have hM₂d : ∀ i, M₂ i i = 0 := fun i => by simp [M₂, hBd i]
      have h1 := symm_upper_sum_eq M₁ hM₁s hM₁d
      have h2 := symm_upper_sum_eq M₂ hM₂s hM₂d
      have hsum_eq : ∑ i : Fin n, ∑ j : Fin n, M₁ i j = ∑ i : Fin n, ∑ j : Fin n, M₂ i j := by
        rw [← Equiv.sum_comp σ (fun i => ∑ j : Fin n, M₂ i j)]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Equiv.sum_comp σ (fun j => M₂ (σ i) j)]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [M₁, M₂, Q, hAB i j, Equiv.symm_apply_apply]
      dsimp [M₁, M₂] at h1 h2 hsum_eq
      linarith
    rw [hobj]
    exact le_csSup (GTCP5Base.uCPDelta_bddAbove B) ⟨Q, hQ_feas, rfl⟩
  exact le_antisymm (hle W₁ W₂ π hW₁.1 hW₁.2.1 hW₂.1 hW₂.2.1 hperm)
    (hle W₂ W₁ π.symm hW₂.1 hW₂.2.1 hW₁.1 hW₁.2.1 fun i j => by
      rw [hperm (π.symm i) (π.symm j), Equiv.apply_symm_apply, Equiv.apply_symm_apply])

private lemma isPathSDPFeasible_to_cp {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : Supplement.IsPathSDPFeasible P) : IsPathCPFeasible P := by
  have hnn : ∀ i j : Fin n, 0 ≤ P i j := fun i j => by
    by_cases hij : i = j
    · subst hij; rw [hP.2.1 i]
    · let v : Fin n → ℝ := Pi.single i 1 - Pi.single j 1
      have hpsd' : 0 ≤ v ⬝ᵥ ((Matrix.of (fun _ _ => (1 : ℝ)) - (2 : ℝ) • P).mulVec v) := by
        have hpsd := hP.2.2.1.dotProduct_mulVec_nonneg v
        simpa [star_trivial] using hpsd
      have hv_sum : ∑ k : Fin n, v k = 0 := by
        have hs : ∀ a : Fin n, ∑ k : Fin n, (Pi.single a (1 : ℝ) : Fin n → ℝ) k = 1 := fun a => by
          rw [Finset.sum_eq_single a]
          · simp
          · intro b _ hba; exact Pi.single_eq_of_ne hba _
          · intro ha; exact absurd (Finset.mem_univ a) ha
        simp only [v, Pi.sub_apply, Finset.sum_sub_distrib]; linarith [hs i, hs j]
      have hall1 : v ⬝ᵥ (Matrix.of (fun _ _ => (1 : ℝ))).mulVec v = 0 := by
        simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, one_mul, hv_sum, mul_zero,
          Finset.sum_const_zero]
      have hP_quad : v ⬝ᵥ P.mulVec v = -2 * P i j := by
        have hvi : v i = 1 := by simp [v, Pi.single_eq_same, Pi.single_eq_of_ne hij]
        have hvj : v j = -1 := by simp [v, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hij)]
        have hvk : ∀ k : Fin n, k ≠ i → k ≠ j → v k = 0 := fun k hki hkj => by
          simp [v, Pi.single_eq_of_ne hki, Pi.single_eq_of_ne hkj]
        have hmulv : ∀ a : Fin n, P.mulVec v a = P a i - P a j := fun a => by
          simp only [Matrix.mulVec, dotProduct]
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
            ← Finset.add_sum_erase (Finset.univ.erase i) _
              (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)]
          have h0 : ∑ x ∈ (Finset.univ.erase i).erase j, P a x * v x = 0 :=
            Finset.sum_eq_zero fun k hk => by
              have hkj := Finset.ne_of_mem_erase hk
              have hki := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
              rw [hvk k hki hkj, mul_zero]
          rw [h0, add_zero, hvi, hvj]; ring
        simp only [dotProduct, hmulv]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase (Finset.univ.erase i) _
            (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)]
        have h0 : ∑ x ∈ (Finset.univ.erase i).erase j, v x * (P x i - P x j) = 0 :=
          Finset.sum_eq_zero fun k hk => by
            have hkj := Finset.ne_of_mem_erase hk
            have hki := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
            rw [hvk k hki hkj, zero_mul]
        have hsym : P j i = P i j := Matrix.IsSymm.ext_iff.mp hP.1 i j
        rw [h0, add_zero, hvi, hvj, hP.2.1 i, hP.2.1 j, hsym]
        ring
      rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
        hall1, hP_quad] at hpsd'
      linarith
  exact ⟨hP.1, hP.2.1, hnn, fun x _ => by
    change 0 ≤ x ⬝ᵥ ((Matrix.of (fun _ _ => (1 : ℝ)) - (2 : ℝ) • P).mulVec x)
    simpa [star_trivial] using hP.2.2.1.dotProduct_mulVec_nonneg x, hP.2.2.2⟩

private lemma graph_iso_uSDPDelta {n : ℕ}
    {W₁ W₂ : Matrix (Fin n) (Fin n) ℝ} (hW₁ : IsWeightMatrix W₁) (hW₂ : IsWeightMatrix W₂)
    (π : Equiv.Perm (Fin n)) (hperm : ∀ i j, W₁ i j = W₂ (π i) (π j)) :
    Supplement.uSDPDelta W₁ = Supplement.uSDPDelta W₂ := by
  have hle : ∀ (A B : Matrix (Fin n) (Fin n) ℝ) (σ : Equiv.Perm (Fin n)),
      A.IsSymm → (∀ i, A i i = 0) → B.IsSymm → (∀ i, B i i = 0) →
      (∀ i j, A i j = B (σ i) (σ j)) → Supplement.uSDPDelta A ≤ Supplement.uSDPDelta B := by
    intro A B σ hAs hAd hBs hBd hAB
    refine csSup_le ⟨0, 0, ⟨Matrix.isSymm_zero, fun _ => rfl, by
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (by ext i j; simp) fun x => ?_
      simp only [star_trivial, smul_zero, sub_zero, dotProduct, Matrix.mulVec, Matrix.of_apply,
        one_mul, ← Finset.sum_mul]
      exact mul_self_nonneg _, fun _ _ _ _ _ _ => by simp⟩, by simp⟩ ?_
    rintro _ ⟨P, hP, rfl⟩
    let Q : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => P (σ.symm i) (σ.symm j)
    have hQ_feas : Supplement.IsPathSDPFeasible Q := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · ext i j; simp only [Matrix.transpose_apply, Q, Matrix.of_apply]
        exact Matrix.IsSymm.ext_iff.mp hP.1 _ _
      · intro i; simp [Q, hP.2.1]
      · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
        · ext i j
          simp only [Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.of_apply, Matrix.smul_apply,
            smul_eq_mul, star_trivial, Q]
          rw [Matrix.IsSymm.ext_iff.mp hP.1 (σ.symm j) (σ.symm i)]
        · simp only [star_trivial]
          have hpsd := hP.2.2.1.dotProduct_mulVec_nonneg (fun k => x (σ k))
          simp only [star_trivial] at hpsd
          have heq : x ⬝ᵥ ((Matrix.of (fun _ _ : Fin n => (1 : ℝ)) - (2 : ℝ) • Q).mulVec x) =
              (fun k => x (σ k)) ⬝ᵥ
                ((Matrix.of (fun _ _ : Fin n => (1 : ℝ)) - (2 : ℝ) • P).mulVec (fun k => x (σ k))) := by
            simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply, Matrix.of_apply, Matrix.smul_apply,
              smul_eq_mul]
            rw [← Equiv.sum_comp σ (fun i => x i * ∑ j : Fin n, (1 - 2 * Q i j) * x j)]
            refine Finset.sum_congr rfl fun i _ => ?_
            congr 1
            rw [← Equiv.sum_comp σ (fun j => (1 - 2 * Q (σ i) j) * x j)]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp [Q, Equiv.symm_apply_apply]
          linarith
      · intro i j k hij hjk hik
        exact hP.2.2.2 (σ.symm i) (σ.symm j) (σ.symm k)
          (σ.symm.injective.ne hij) (σ.symm.injective.ne hjk) (σ.symm.injective.ne hik)
    have hobj : (∑ i : Fin n, ∑ j : Fin n, if i < j then A i j * P i j else 0) =
        ∑ i : Fin n, ∑ j : Fin n, if i < j then B i j * Q i j else 0 := by
      let M₁ : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => A i j * P i j
      let M₂ : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => B i j * Q i j
      have hM₁s : M₁.IsSymm := by
        ext i j; simp only [Matrix.transpose_apply, M₁, Matrix.of_apply]
        rw [Matrix.IsSymm.ext_iff.mp hAs i j, Matrix.IsSymm.ext_iff.mp hP.1 i j]
      have hM₁d : ∀ i, M₁ i i = 0 := fun i => by simp [M₁, hAd i]
      have hM₂s : M₂.IsSymm := by
        ext i j; simp only [Matrix.transpose_apply, M₂, Matrix.of_apply]
        rw [Matrix.IsSymm.ext_iff.mp hBs i j, Matrix.IsSymm.ext_iff.mp hQ_feas.1 i j]
      have hM₂d : ∀ i, M₂ i i = 0 := fun i => by simp [M₂, hBd i]
      have h1 := symm_upper_sum_eq M₁ hM₁s hM₁d
      have h2 := symm_upper_sum_eq M₂ hM₂s hM₂d
      have hsum_eq : ∑ i : Fin n, ∑ j : Fin n, M₁ i j = ∑ i : Fin n, ∑ j : Fin n, M₂ i j := by
        rw [← Equiv.sum_comp σ (fun i => ∑ j : Fin n, M₂ i j)]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Equiv.sum_comp σ (fun j => M₂ (σ i) j)]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [M₁, M₂, Q, hAB i j, Equiv.symm_apply_apply]
      dsimp [M₁, M₂] at h1 h2 hsum_eq
      linarith
    have hbdd : BddAbove {v : ℝ | ∃ P : Matrix (Fin n) (Fin n) ℝ,
        Supplement.IsPathSDPFeasible P ∧ v = ∑ i, ∑ j, if i < j then B i j * P i j else 0} := by
      refine (GTCP5Base.uCPDelta_bddAbove B).mono ?_
      rintro _ ⟨R, hR, rfl⟩
      exact ⟨R, isPathSDPFeasible_to_cp hR, rfl⟩
    rw [hobj]
    exact le_csSup hbdd ⟨Q, hQ_feas, rfl⟩
  exact le_antisymm (hle W₁ W₂ π hW₁.1 hW₁.2.1 hW₂.1 hW₂.2.1 hperm)
    (hle W₂ W₁ π.symm hW₂.1 hW₂.2.1 hW₁.1 hW₁.2.1 fun i j => by
      rw [hperm (π.symm i) (π.symm j), Equiv.apply_symm_apply, Equiv.apply_symm_apply])

private lemma graph_iso_uCP {n : ℕ}
    {W₁ W₂ : Matrix (Fin n) (Fin n) ℝ} (hW₁ : IsWeightMatrix W₁) (hW₂ : IsWeightMatrix W₂)
    (π : Equiv.Perm (Fin n)) (hperm : ∀ i j, W₁ i j = W₂ (π i) (π j)) :
    Supplement.uCP W₁ = Supplement.uCP W₂ := by
  have hle : ∀ (A B : Matrix (Fin n) (Fin n) ℝ) (σ : Equiv.Perm (Fin n)),
      IsWeightMatrix A → IsWeightMatrix B → (∀ i j, A i j = B (σ i) (σ j)) →
      Supplement.uCP A ≤ Supplement.uCP B := by
    intro A B σ hA hB hAB
    dsimp [Supplement.uCP]
    refine mul_le_mul_of_nonneg_left (le_csInf ?_ ?_) (by norm_num)
    · let M : ℝ := ∑ i : Fin n, ∑ j : Fin n, B i j
      have hMnn : 0 ≤ M := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hB.2.2 i j
      refine ⟨∑ i, ∑ j, M, fun _ _ => M, ⟨1, fun _ _ => Real.sqrt M, fun _ _ => Real.sqrt_nonneg _,
        by ext i j; simp [Real.mul_self_sqrt hMnn]⟩, fun i j _ => ?_, rfl⟩
      calc B i j ≤ ∑ k : Fin n, B i k := Finset.single_le_sum (fun k _ => hB.2.2 i k) (Finset.mem_univ j)
        _ ≤ M := Finset.single_le_sum (fun r _ => Finset.sum_nonneg fun k _ => hB.2.2 r k) (Finset.mem_univ i)
    · rintro _ ⟨Z, ⟨t, b, hb_nn, rfl⟩, hZ_cov, rfl⟩
      let b' : Fin t → Fin n → ℝ := fun ν i => b ν (σ i)
      let Z' : Matrix (Fin n) (Fin n) ℝ := fun i j => ∑ ν : Fin t, b' ν i * b' ν j
      have hZ'_cp : Supplement.IsCompletelyPositive Z' := ⟨t, b', fun ν i => hb_nn ν (σ i), rfl⟩
      have hZ'_cov : ∀ i j : Fin n, i < j → A i j ≤ Z' i j := by
        intro i j hij
        rw [hAB i j]
        have hne : σ i ≠ σ j := σ.injective.ne hij.ne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hZ_cov (σ i) (σ j) hlt
        · have h1 := hZ_cov (σ j) (σ i) hgt
          rw [← Matrix.IsSymm.ext_iff.mp hB.1 (σ j) (σ i)] at h1
          change B (σ i) (σ j) ≤ _ at h1
          refine h1.trans ?_
          refine le_of_eq ?_
          dsimp [Z', b']; refine Finset.sum_congr rfl fun ν _ => mul_comm _ _
      have hsum : ∑ i : Fin n, ∑ j : Fin n, Z' i j =
          ∑ i : Fin n, ∑ j : Fin n, ∑ ν : Fin t, b ν i * b ν j := by
        rw [← Equiv.sum_comp σ (fun i => ∑ j : Fin n, ∑ ν : Fin t, b ν i * b ν j)]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Equiv.sum_comp σ (fun j => ∑ ν : Fin t, b ν (σ i) * b ν j)]
      have hbdd : BddBelow {c : ℝ | ∃ Z : Matrix (Fin n) (Fin n) ℝ,
          Supplement.IsCompletelyPositive Z ∧ (∀ i j, i < j → A i j ≤ Z i j) ∧
            c = ∑ i, ∑ j, Z i j} := by
        refine ⟨0, ?_⟩
        rintro _ ⟨_, ⟨t', b'', hb'', rfl⟩, _, rfl⟩
        exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
          Finset.sum_nonneg fun ν _ => mul_nonneg (hb'' ν i) (hb'' ν j)
      rw [← hsum]
      exact csInf_le hbdd ⟨Z', hZ'_cp, hZ'_cov, rfl⟩
  exact le_antisymm (hle W₁ W₂ π hW₁ hW₂ hperm)
    (hle W₂ W₁ π.symm hW₂ hW₁ fun i j => by
      rw [hperm (π.symm i) (π.symm j), Equiv.apply_symm_apply, Equiv.apply_symm_apply])

private def wheelEquiv (m : ℕ) : Fin (m + 1) ≃ Option (Fin m) where
  toFun := Fin.cases none some
  invFun := Option.elim' 0 Fin.succ
  left_inv := Fin.cases rfl fun _ => rfl
  right_inv := Option.rec rfl fun _ => rfl

private def wheelGraph (m : ℕ) : SimpleGraph (Fin (m + 1)) where
  Adj u v :=
    if hu : u = 0 then v ≠ 0
    else if hv : v = 0 then True
    else (SimpleGraph.cycleGraph m).Adj (u.pred hu) (v.pred hv)
  symm := ⟨fun u v h => by
    by_cases hu : u = 0 <;> by_cases hv : v = 0
    · subst hu hv; simp at h
    · subst hu; simp [hv]
    · subst hv; simp [hu]
    · simp only [dif_neg hu, dif_neg hv] at h ⊢
      exact (SimpleGraph.cycleGraph m).adj_symm h⟩
  loopless := ⟨fun u h => by
    by_cases hu : u = 0
    · subst hu; simp at h
    · simp only [dif_neg hu] at h
      exact (SimpleGraph.cycleGraph m).loopless.irrefl _ h⟩

private lemma wheelGraph_adj_iff_sparse (m : ℕ) (u v : Fin (m + 1)) :
    (wheelGraph m).Adj u v ↔ (SparseDisc.wheel m).Adj (wheelEquiv m u) (wheelEquiv m v) := by
  rcases Fin.eq_zero_or_eq_succ u with rfl | ⟨i, rfl⟩ <;>
    rcases Fin.eq_zero_or_eq_succ v with rfl | ⟨j, rfl⟩
  · simp [wheelGraph, SparseDisc.wheel, wheelEquiv]
  · simp [wheelGraph, SparseDisc.wheel, wheelEquiv, Fin.succ_ne_zero]
  · simp [wheelGraph, SparseDisc.wheel, wheelEquiv, Fin.succ_ne_zero]
  · change (wheelGraph m).Adj i.succ j.succ ↔ (SparseDisc.wheel m).Adj (some i) (some j)
    simp only [wheelGraph, SparseDisc.wheel, SimpleGraph.fromRel_adj, Fin.succ_ne_zero, ↓reduceDIte,
      Fin.pred_succ, ne_eq, Option.some.injEq, SimpleGraph.adj_comm]
    exact ⟨fun h => ⟨h.ne, Or.inl h⟩, fun h => h.2.elim id id⟩

private noncomputable instance (m : ℕ) : DecidableRel (wheelGraph m).Adj := Classical.decRel _

private def cycFin {m : ℕ} (hm : 1 ≤ m) (x : ℕ) : Fin m :=
  ⟨x % m, Nat.mod_lt x hm⟩

private lemma cycFin_add {m : ℕ} (hm : 1 ≤ m) (v : Fin m) (a b : ℕ) :
    cycFin hm ((cycFin hm (v.1 + a)).1 + b) = cycFin hm (v.1 + (a + b)) := by
  apply Fin.ext; dsimp [cycFin]; rw [Nat.mod_add_mod, Nat.add_assoc]

private lemma cycleGraph_adj_iff_cyc {m : ℕ} (hm : 3 ≤ m) (u v : Fin m) :
    (SimpleGraph.cycleGraph m).Adj u v ↔
      v = cycFin (by omega) (u.1 + 1) ∨ u = cycFin (by omega) (v.1 + 1) := by
  have hm1 : 1 ≤ m := by omega
  rw [SimpleGraph.cycleGraph_adj']
  have hstep : ∀ a b : Fin m, (b - a).val = 1 ↔ b = cycFin hm1 (a.1 + 1) := fun a b => by
    constructor
    · intro h
      apply Fin.ext
      have hb := b.2; have ha := a.2
      by_cases hle : a ≤ b
      · have hsub : b.1 - a.1 = 1 := by rw [Fin.coe_sub_iff_le.mpr hle] at h; exact h
        dsimp [cycFin]; rw [show a.1 + 1 = b.1 by omega, Nat.mod_eq_of_lt hb]
      · have hlt : b < a := lt_of_not_ge hle
        have hsub : m + b.1 - a.1 = 1 := by rw [Fin.coe_sub_iff_lt.mpr hlt] at h; exact h
        have ha1 : a.1 = m - 1 := by omega
        have hb0 : b.1 = 0 := by omega
        dsimp [cycFin]; rw [ha1, show m - 1 + 1 = m by omega, Nat.mod_self, hb0]
    · rintro rfl
      dsimp [cycFin]
      by_cases ha : a.1 + 1 < m
      · have h1 : (⟨(a.1 + 1) % m, Nat.mod_lt _ hm1⟩ : Fin m).1 = a.1 + 1 := Nat.mod_eq_of_lt ha
        rw [Fin.coe_sub_iff_le.mpr (by rw [Fin.le_def, h1]; omega), h1]; omega
      · have ha_eq : a.1 = m - 1 := by have := a.2; omega
        have h1 : (⟨(a.1 + 1) % m, Nat.mod_lt _ hm1⟩ : Fin m).1 = 0 := by
          dsimp; rw [ha_eq, show m - 1 + 1 = m by omega, Nat.mod_self]
        have hlt : (⟨(a.1 + 1) % m, Nat.mod_lt _ hm1⟩ : Fin m) < a := by
          rw [Fin.lt_def, h1]; omega
        rw [Fin.coe_sub_iff_lt.mpr hlt, h1, ha_eq]; omega
  rw [or_comm, hstep u v, hstep v u, or_comm]

private def cycleEdgeOf {m : ℕ} (hm : 1 ≤ m) (v : Fin m) : Fin m × Fin m :=
  let w := cycFin hm (v.1 + 1)
  if v < w then (v, w) else (w, v)

private lemma cycleEdgeOf_injective {m : ℕ} (hm : 3 ≤ m) :
    Function.Injective (cycleEdgeOf (m := m) (by omega)) := by
  have hm1 : 1 ≤ m := by omega
  intro v₁ v₂ h
  have h2ne : ∀ a : Fin m, cycFin hm1 (a.1 + 2) ≠ a := fun a heq => by
    have hmod := congrArg Fin.val heq
    dsimp [cycFin] at hmod
    by_cases hlt : a.1 + 2 < m
    · rw [Nat.mod_eq_of_lt hlt] at hmod; omega
    · have hlt2 : a.1 + 2 - m < m := by have := a.2; omega
      have hmod2 : (a.1 + 2) % m = a.1 + 2 - m := by
        conv_lhs => rw [show a.1 + 2 = (a.1 + 2 - m) + m by omega]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
      rw [hmod2] at hmod; omega
  dsimp [cycleEdgeOf] at h
  split_ifs at h with h1 h2 h2
  · exact congrArg Prod.fst h
  · have he1 : v₁ = cycFin hm1 (v₂.1 + 1) := congrArg Prod.fst h
    have he2 : cycFin hm1 (v₁.1 + 1) = v₂ := congrArg Prod.snd h
    rw [he1, cycFin_add, show 1 + 1 = 2 by rfl] at he2
    exact absurd he2 (h2ne v₂)
  · have he1 : cycFin hm1 (v₁.1 + 1) = v₂ := congrArg Prod.fst h
    have he2 : v₁ = cycFin hm1 (v₂.1 + 1) := congrArg Prod.snd h
    rw [he2, cycFin_add, show 1 + 1 = 2 by rfl] at he1
    exact absurd he1 (h2ne v₂)
  · have he : cycFin hm1 (v₁.1 + 1) = cycFin hm1 (v₂.1 + 1) := congrArg Prod.fst h
    have he2 := congrArg (fun x : Fin m => cycFin hm1 (x.1 + (m - 1))) he
    rw [cycFin_add, cycFin_add] at he2
    have hm_eq : ∀ a : Fin m, cycFin hm1 (a.1 + (1 + (m - 1))) = a := fun a => by
      apply Fin.ext; dsimp [cycFin]
      rw [show 1 + (m - 1) = m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt a.2]
    rwa [hm_eq, hm_eq] at he2

private lemma image_cycleEdgeOf {m : ℕ} (hm : 3 ≤ m) :
    Finset.univ.image (cycleEdgeOf (m := m) (by omega)) =
      ((Finset.univ : Finset (Fin m × Fin m)).filter fun p => p.1 < p.2).filter
        fun p => (SimpleGraph.cycleGraph m).Adj p.1 p.2 := by
  have hm1 : 1 ≤ m := by omega
  ext p
  constructor
  · intro hp
    rcases Finset.mem_image.mp hp with ⟨v, _, rfl⟩
    have hne : v ≠ cycFin hm1 (v.1 + 1) := by
      intro h; have hv := congrArg Fin.val h; dsimp [cycFin] at hv
      by_cases hlt : v.1 + 1 < m
      · rw [Nat.mod_eq_of_lt hlt] at hv; omega
      · have : v.1 = m - 1 := by have := v.2; omega
        rw [this, show m - 1 + 1 = m by omega, Nat.mod_self] at hv; omega
    have hadj : (SimpleGraph.cycleGraph m).Adj v (cycFin hm1 (v.1 + 1)) :=
      (cycleGraph_adj_iff_cyc hm v (cycFin hm1 (v.1 + 1))).mpr (.inl rfl)
    dsimp [cycleEdgeOf]
    split_ifs with hlt
    · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, hadj⟩
    · exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_ne (not_lt.mp hlt) hne.symm⟩,
          hadj.symm⟩
  · intro hp
    obtain ⟨hp_up, hadj⟩ := Finset.mem_filter.mp hp
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp_up).2
    rw [Finset.mem_image]
    rw [cycleGraph_adj_iff_cyc hm] at hadj
    rcases hadj with h | h
    · refine ⟨p.1, Finset.mem_univ _, ?_⟩; dsimp [cycleEdgeOf]; rw [← h, if_pos hlt]
    · refine ⟨p.2, Finset.mem_univ _, ?_⟩; dsimp [cycleEdgeOf]; rw [← h, if_neg (not_lt.mpr hlt.le)]

private lemma odd_cycle_chord_pairing {m : ℕ} (hm : 3 ≤ m) (hodd : Odd m)
    {P : Matrix (Fin m) (Fin m) ℝ} (hPsym : P.IsSymm) (hPdiag : ∀ i, P i i = 0)
    (hPtri : ∀ i j k : Fin m, i ≠ j → j ≠ k → i ≠ k → P i j ≤ P i k + P k j) :
    ((m : ℝ) + 1) *
        (∑ i : Fin m, ∑ j : Fin m, if i < j then ((SimpleGraph.cycleGraph m).adjMatrix ℝ) i j * P i j else 0) ≤
      4 * ∑ i : Fin m, ∑ j : Fin m, if i < j then P i j else 0 := by
  have hm1 : 1 ≤ m := by omega
  obtain ⟨k, hk_eq⟩ := hodd
  have hk1 : 1 ≤ k := by omega
  let A := ∑ v : Fin m, P v (cycFin hm1 (v.1 + 1))
  have hA_eq : (∑ i : Fin m, ∑ j : Fin m,
        if i < j then ((SimpleGraph.cycleGraph m).adjMatrix ℝ) i j * P i j else 0) = A := by
    let up := (Finset.univ : Finset (Fin m × Fin m)).filter fun p => p.1 < p.2
    have hsum_up : (∑ i : Fin m, ∑ j : Fin m,
          if i < j then ((SimpleGraph.cycleGraph m).adjMatrix ℝ) i j * P i j else 0) =
        ∑ p ∈ up, ((SimpleGraph.cycleGraph m).adjMatrix ℝ) p.1 p.2 * P p.1 p.2 := by
      dsimp [up]; rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
    rw [hsum_up]
    rw [← Finset.sum_filter_add_sum_filter_not up (fun p => (SimpleGraph.cycleGraph m).Adj p.1 p.2)]
    have h0 : ∑ p ∈ up.filter (fun p => ¬(SimpleGraph.cycleGraph m).Adj p.1 p.2),
        ((SimpleGraph.cycleGraph m).adjMatrix ℝ) p.1 p.2 * P p.1 p.2 = 0 :=
      Finset.sum_eq_zero fun p hp => by
        simp [SimpleGraph.adjMatrix_apply, (Finset.mem_filter.mp hp).2]
    rw [h0, add_zero, ← image_cycleEdgeOf hm,
      Finset.sum_image fun _ _ _ _ h => cycleEdgeOf_injective hm h]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hadj_v : (SimpleGraph.cycleGraph m).Adj v (cycFin hm1 (v.1 + 1)) :=
      (cycleGraph_adj_iff_cyc hm v (cycFin hm1 (v.1 + 1))).mpr (.inl rfl)
    dsimp [cycleEdgeOf]
    by_cases hlt : v < cycFin hm1 (v.1 + 1)
    · rw [if_pos hlt]; dsimp only; rw [if_pos hadj_v, one_mul]
    · rw [if_neg hlt]; dsimp only; rw [if_pos hadj_v.symm, one_mul]
      exact Matrix.IsSymm.ext_iff.mp hPsym _ _
  have hdouble := (symm_upper_sum_eq P hPsym hPdiag).symm
  let shiftEquiv (s : ℕ) : Fin m ≃ Fin m :=
    { toFun := fun v => cycFin hm1 (v.1 + s)
      invFun := fun u => cycFin hm1 (u.1 + (m - s % m))
      left_inv := fun v => Fin.ext <| by
        dsimp [cycFin]
        have hdiv := Nat.div_add_mod s m
        have hs_lt : s % m < m := Nat.mod_lt s hm1
        have hsum : s + (m - s % m) = (s / m + 1) * m := by
          calc s + (m - s % m) = (m * (s / m) + s % m) + (m - s % m) := by rw [hdiv]
            _ = m * (s / m) + (s % m + (m - s % m)) := add_assoc _ _ _
            _ = m * (s / m) + m := by rw [Nat.add_sub_of_le hs_lt.le]
            _ = (s / m + 1) * m := by ring
        rw [Nat.mod_add_mod, add_assoc, hsum, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt v.2]
      right_inv := fun u => Fin.ext <| by
        dsimp [cycFin]
        have hdiv := Nat.div_add_mod s m
        have hs_lt : s % m < m := Nat.mod_lt s hm1
        have hsum : (m - s % m) + s = (s / m + 1) * m := by
          calc (m - s % m) + s = s + (m - s % m) := add_comm _ _
            _ = (m * (s / m) + s % m) + (m - s % m) := by rw [hdiv]
            _ = m * (s / m) + (s % m + (m - s % m)) := add_assoc _ _ _
            _ = m * (s / m) + m := by rw [Nat.add_sub_of_le hs_lt.le]
            _ = (s / m + 1) * m := by ring
        rw [Nat.mod_add_mod, add_assoc, hsum, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt u.2] }
  have hoff_total : ∑ v : Fin m, ∑ s ∈ Finset.Icc 1 (2 * k), P v (cycFin hm1 (v.1 + s)) =
      ∑ u : Fin m, ∑ v : Fin m, P u v := by
    refine Finset.sum_congr rfl fun v _ => ?_
    have himg : (Finset.Icc 1 (2 * k)).image (fun s => cycFin hm1 (v.1 + s)) =
        Finset.univ.erase v := by
      ext u
      simp only [Finset.mem_image, Finset.mem_Icc, Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · rintro ⟨s, ⟨hs1, hs2⟩, rfl⟩ heq
        have hmod : (v.1 + s) % m = v.1 := congrArg Fin.val heq
        have hv_lt : v.1 < m := v.2
        by_cases hlt : v.1 + s < m
        · rw [Nat.mod_eq_of_lt hlt] at hmod; omega
        · have hlt2 : v.1 + s - m < m := by omega
          have heq2 : (v.1 + s) % m = v.1 + s - m := by
            conv_lhs => rw [show v.1 + s = (v.1 + s - m) + m by omega]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
          rw [heq2] at hmod; omega
      · intro hne
        let s : ℕ := if v.1 < u.1 then u.1 - v.1 else u.1 + m - v.1
        refine ⟨s, ⟨by dsimp [s]; split_ifs <;> omega, by
          dsimp [s]; split_ifs with hlt
          · have := u.2; omega
          · have : u.1 < v.1 := lt_of_le_of_ne (not_lt.mp hlt) (Fin.val_ne_of_ne hne)
            omega⟩, Fin.ext ?_⟩
        dsimp [cycFin, s]
        split_ifs with hlt
        · rw [show v.1 + (u.1 - v.1) = u.1 by omega, Nat.mod_eq_of_lt u.2]
        · rw [show v.1 + (u.1 + m - v.1) = u.1 + m by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt u.2]
    have hinj : Set.InjOn (fun s => cycFin hm1 (v.1 + s)) (Finset.Icc 1 (2 * k)) := by
      intro s₁ hs₁ s₂ hs₂ heq
      rw [Finset.mem_coe, Finset.mem_Icc] at hs₁ hs₂
      have hmod : (v.1 + s₁) % m = (v.1 + s₂) % m := congrArg Fin.val heq
      by_cases c1 : v.1 + s₁ < m <;> by_cases c2 : v.1 + s₂ < m
      · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at hmod; omega
      · have h2 : (v.1 + s₂) % m = v.1 + s₂ - m := by
          conv_lhs => rw [show v.1 + s₂ = (v.1 + s₂ - m) + m by omega]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [Nat.mod_eq_of_lt c1, h2] at hmod; omega
      · have h1 : (v.1 + s₁) % m = v.1 + s₁ - m := by
          conv_lhs => rw [show v.1 + s₁ = (v.1 + s₁ - m) + m by omega]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [h1, Nat.mod_eq_of_lt c2] at hmod; omega
      · have h1 : (v.1 + s₁) % m = v.1 + s₁ - m := by
          conv_lhs => rw [show v.1 + s₁ = (v.1 + s₁ - m) + m by omega]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have h2 : (v.1 + s₂) % m = v.1 + s₂ - m := by
          conv_lhs => rw [show v.1 + s₂ = (v.1 + s₂ - m) + m by omega]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [h1, h2] at hmod; omega
    rw [← Finset.sum_image hinj, himg, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v),
      hPdiag v, zero_add]
  have hoff_last : ∑ v : Fin m, P v (cycFin hm1 (v.1 + 2 * k)) = A := by
    symm
    dsimp [A]
    rw [← (shiftEquiv (2 * k)).sum_comp]
    refine Finset.sum_congr rfl fun v _ => ?_
    dsimp only [shiftEquiv, Equiv.coe_fn_mk]
    rw [cycFin_add hm1 v (2 * k) 1, show 2 * k + 1 = m from hk_eq.symm]
    have hv_self : cycFin hm1 (v.1 + m) = v := Fin.ext <| by
      dsimp [cycFin]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt v.2]
    rw [hv_self]
    exact Matrix.IsSymm.ext_iff.mp hPsym v (cycFin hm1 (v.1 + 2 * k))
  have hpair_ge : ∀ r ∈ Finset.Icc 1 (k - 1),
      A ≤ ∑ v : Fin m, (P v (cycFin hm1 (v.1 + 2 * r)) + P v (cycFin hm1 (v.1 + (2 * r + 1)))) := by
    intro r hr
    rw [Finset.mem_Icc] at hr
    have hshift_A : A = ∑ v : Fin m,
        P (cycFin hm1 (v.1 + 2 * r)) (cycFin hm1 (v.1 + (2 * r + 1))) := by
      dsimp [A]
      rw [← (shiftEquiv (2 * r)).sum_comp]
      exact Finset.sum_congr rfl fun v _ => by
        dsimp only [shiftEquiv, Equiv.coe_fn_mk]; rw [cycFin_add hm1 v (2 * r) 1]
    rw [hshift_A]
    refine Finset.sum_le_sum fun v _ => ?_
    set u₁ := cycFin hm1 (v.1 + 2 * r)
    set u₂ := cycFin hm1 (v.1 + (2 * r + 1))
    have hdistinct : ∀ (a b : ℕ), a < b → b < m →
        cycFin hm1 (v.1 + a) ≠ cycFin hm1 (v.1 + b) := fun a b hab hbm heq => by
      have hmod : (v.1 + a) % m = (v.1 + b) % m := congrArg Fin.val heq
      by_cases c1 : v.1 + a < m <;> by_cases c2 : v.1 + b < m
      · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at hmod; omega
      · have h2 : (v.1 + b) % m = v.1 + b - m := by
          conv_lhs => rw [show v.1 + b = (v.1 + b - m) + m by omega]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [Nat.mod_eq_of_lt c1, h2] at hmod; omega
      · omega
      · have h1 : (v.1 + a) % m = v.1 + a - m := by
          conv_lhs => rw [show v.1 + a = (v.1 + a - m) + m by omega]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have h2 : (v.1 + b) % m = v.1 + b - m := by
          conv_lhs => rw [show v.1 + b = (v.1 + b - m) + m by omega]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [h1, h2] at hmod; omega
    have hv_eq : cycFin hm1 (v.1 + 0) = v := Fin.ext (by simp [cycFin, Nat.mod_eq_of_lt v.2])
    have hu12 : u₁ ≠ u₂ := hdistinct (2 * r) (2 * r + 1) (by omega) (by omega)
    have hu1v : u₁ ≠ v := by rw [← hv_eq]; exact (hdistinct 0 (2 * r) (by omega) (by omega)).symm
    have hu2v : u₂ ≠ v := by
      rw [← hv_eq]; exact (hdistinct 0 (2 * r + 1) (by omega) (by omega)).symm
    have htri := hPtri u₁ u₂ v hu12 hu2v hu1v
    have hs1 : P u₁ v = P v u₁ := Matrix.IsSymm.ext_iff.mp hPsym v u₁
    have hs2 : P u₂ v = P v u₂ := Matrix.IsSymm.ext_iff.mp hPsym v u₂
    linarith
  have hIcc_part : ∀ f : ℕ → ℝ,
      ∑ s ∈ Finset.Icc 1 (2 * k), f s =
        f 1 + f (2 * k) + ∑ r ∈ Finset.Icc 1 (k - 1), (f (2 * r) + f (2 * r + 1)) := by
    intro f
    clear hk_eq hm hA_eq hdouble hoff_total hoff_last hpair_ge shiftEquiv A hm1
    induction k, hk1 using Nat.le_induction with
    | base =>
      have h12 : Finset.Icc 1 2 = {1, 2} := by decide
      have hemp : Finset.Icc 1 0 = ∅ := by decide
      rw [Nat.mul_one, h12, Finset.sum_pair (by decide), Nat.sub_self, hemp, Finset.sum_empty,
        add_zero]
    | succ q hq1 ih =>
      have hsplit : Finset.Icc 1 (2 * (q + 1)) =
          insert (2 * q + 1) (insert (2 * (q + 1)) (Finset.Icc 1 (2 * q))) := by
        ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hsplit_r : Finset.Icc 1 q = insert q (Finset.Icc 1 (q - 1)) := by
        ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp), ih,
        Nat.add_sub_cancel, hsplit_r, Finset.sum_insert (by simp; omega)]
      ring
  have hsum_ge : ((k + 1 : ℕ) : ℝ) * A ≤ ∑ u : Fin m, ∑ v : Fin m, P u v := by
    rw [← hoff_total]
    simp_rw [hIcc_part]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm]
    have hmid : ((k - 1 : ℕ) : ℝ) * A ≤
        ∑ r ∈ Finset.Icc 1 (k - 1),
          ∑ v : Fin m, (P v (cycFin hm1 (v.1 + 2 * r)) + P v (cycFin hm1 (v.1 + (2 * r + 1)))) := by
      calc ((k - 1 : ℕ) : ℝ) * A
          = ∑ _ ∈ Finset.Icc 1 (k - 1), A := by simp [Nat.card_Icc]
        _ ≤ _ := Finset.sum_le_sum hpair_ge
    rw [hoff_last]
    have hk_cast : ((k + 1 : ℕ) : ℝ) = 2 + ((k - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub hk1, Nat.cast_one]; ring
    change ((k + 1 : ℕ) : ℝ) * A ≤ A + A + _
    rw [hk_cast]; linarith
  have hm_cast : (m : ℝ) + 1 = 2 * ((k + 1 : ℕ) : ℝ) := by
    rw [hk_eq]; push_cast; ring
  rw [hA_eq, hm_cast]
  linarith

private def oddCycleSign {m : ℕ} (h i : Fin m) : ℝ :=
  if Even ((i.1 + m - h.1) % m) then 1 else -1

private lemma oddCycleSign_properties {m : ℕ} (hm : 3 ≤ m) (hodd : Odd m) :
    (∀ h i : Fin m, (oddCycleSign h i) ^ 2 = 1) ∧
    (∀ h : Fin m, ∑ i : Fin m, oddCycleSign h i = 1) ∧
    (∀ i : Fin m, ∑ h : Fin m, oddCycleSign h i = 1) ∧
    (∀ i j : Fin m, i < j → (SimpleGraph.cycleGraph m).Adj i j →
      ∑ h : Fin m, (1 - oddCycleSign h i * oddCycleSign h j) / 2 = (m : ℝ) - 1) := by
  have hm1 : 1 ≤ m := by omega
  obtain ⟨k, hk_eq⟩ := hodd
  have hsq : ∀ h i : Fin m, (oddCycleSign h i) ^ 2 = 1 := fun h i => by
    dsimp [oddCycleSign]; split_ifs <;> norm_num
  have hbase_sum : ∑ r : Fin m, (if Even r.1 then (1 : ℝ) else -1) = 1 := by
    have hrange : ∑ r : Fin m, (if Even r.1 then (1 : ℝ) else -1) =
        ∑ r ∈ Finset.range m, (if Even r then (1 : ℝ) else -1) :=
      (Fin.sum_univ_eq_sum_range (fun r => if Even r then (1 : ℝ) else -1) m)
    rw [hrange, hk_eq]
    clear hk_eq hm hm1 hsq hrange
    induction k with
    | zero => simp
    | succ q ih =>
      rw [show 2 * (q + 1) + 1 = (2 * q + 1) + 1 + 1 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ, ih]
      have hnot : ¬ Even (2 * q + 1) := by simp
      have hev : Even (2 * q + 2) := ⟨q + 1, by omega⟩
      simp [hnot, hev]
  let rotI (h : Fin m) : Fin m ≃ Fin m :=
    { toFun := fun i => ⟨(i.1 + m - h.1) % m, Nat.mod_lt _ hm1⟩
      invFun := fun r => ⟨(r.1 + h.1) % m, Nat.mod_lt _ hm1⟩
      left_inv := fun i => Fin.ext <| by
        dsimp
        calc ((i.1 + m - h.1) % m + h.1) % m
            = (i.1 + m - h.1 + h.1) % m := Nat.mod_add_mod _ _ _
          _ = (i.1 + m) % m := by rw [Nat.sub_add_cancel (by have := h.2; omega)]
          _ = i.1 := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
      right_inv := fun r => Fin.ext <| by
        dsimp
        calc ((r.1 + h.1) % m + m - h.1) % m
            = ((r.1 + h.1) % m + (m - h.1)) % m := by congr 1; omega
          _ = (r.1 + h.1 + (m - h.1)) % m := Nat.mod_add_mod _ _ _
          _ = (r.1 + m) % m := by congr 1; have := h.2; omega
          _ = r.1 := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt r.2] }
  let rotH (i : Fin m) : Fin m ≃ Fin m :=
    { toFun := fun h => ⟨(i.1 + m - h.1) % m, Nat.mod_lt _ hm1⟩
      invFun := fun r => ⟨(i.1 + m - r.1) % m, Nat.mod_lt _ hm1⟩
      left_inv := fun h => Fin.ext <| by
        dsimp
        by_cases hle : h.1 ≤ i.1
        · have hr : (i.1 + m - h.1) % m = i.1 - h.1 := by
            rw [show i.1 + m - h.1 = (i.1 - h.1) + m by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by have := i.2; omega)]
          rw [hr, show i.1 + m - (i.1 - h.1) = h.1 + m by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt h.2]
        · have hr : (i.1 + m - h.1) % m = i.1 + m - h.1 :=
            Nat.mod_eq_of_lt (by have := h.2; omega)
          rw [hr, show i.1 + m - (i.1 + m - h.1) = h.1 by have := h.2; omega,
            Nat.mod_eq_of_lt h.2]
      right_inv := fun r => Fin.ext <| by
        dsimp
        by_cases hle : r.1 ≤ i.1
        · have hr : (i.1 + m - r.1) % m = i.1 - r.1 := by
            rw [show i.1 + m - r.1 = (i.1 - r.1) + m by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by have := i.2; omega)]
          rw [hr, show i.1 + m - (i.1 - r.1) = r.1 + m by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt r.2]
        · have hr : (i.1 + m - r.1) % m = i.1 + m - r.1 :=
            Nat.mod_eq_of_lt (by have := r.2; omega)
          rw [hr, show i.1 + m - (i.1 + m - r.1) = r.1 by have := r.2; omega,
            Nat.mod_eq_of_lt r.2] }
  refine ⟨hsq, fun h => ?_, fun i => ?_, fun i j hij hadj => ?_⟩
  · rw [← (rotI h).symm.sum_comp]
    refine (Finset.sum_congr rfl fun r _ => ?_).trans hbase_sum
    dsimp only [oddCycleSign]
    have hval : (((rotI h).symm r).1 + m - h.1) % m = r.1 :=
      congrArg Fin.val ((rotI h).apply_symm_apply r)
    rw [hval]
  · rw [← (rotH i).symm.sum_comp]
    refine (Finset.sum_congr rfl fun r _ => ?_).trans hbase_sum
    dsimp only [oddCycleSign]
    have hval : (i.1 + m - ((rotH i).symm r).1) % m = r.1 :=
      congrArg Fin.val ((rotH i).apply_symm_apply r)
    rw [hval]
  · have hedge_step : ∀ u v : Fin m, (u.1 + 1) % m = v.1 →
        ∑ h : Fin m, (1 - oddCycleSign h u * oddCycleSign h v) / 2 = (m : ℝ) - 1 := by
      intro u v huv
      have hrel : ∀ h : Fin m, (v.1 + m - h.1) % m = ((u.1 + m - h.1) % m + 1) % m := fun h => by
        rw [← huv]
        calc ((u.1 + 1) % m + m - h.1) % m
            = ((u.1 + 1) % m + (m - h.1)) % m := by congr 1; omega
          _ = (u.1 + 1 + (m - h.1)) % m := Nat.mod_add_mod _ _ _
          _ = ((u.1 + m - h.1) + 1) % m := by congr 1; have := h.2; omega
          _ = ((u.1 + m - h.1) % m + 1) % m := (Nat.mod_add_mod _ _ _).symm
      have hterm : ∀ h : Fin m, (1 - oddCycleSign h u * oddCycleSign h v) / 2 =
          if (u.1 + m - h.1) % m = m - 1 then 0 else 1 := fun h => by
        dsimp only [oddCycleSign]
        rw [hrel h]
        set r := (u.1 + m - h.1) % m
        have hr_lt : r < m := Nat.mod_lt _ hm1
        by_cases hrm : r = m - 1
        · rw [if_pos hrm, hrm, show m - 1 + 1 = m by omega, Nat.mod_self]
          have hev_m1 : Even (m - 1) := ⟨k, by omega⟩
          simp [hev_m1]
        · rw [if_neg hrm, Nat.mod_eq_of_lt (by omega : r + 1 < m)]
          by_cases hr_ev : Even r
          · have hnot : ¬ Even (r + 1) := by simpa [Nat.even_add_one] using hr_ev
            simp [hr_ev, hnot]
          · have hev1 : Even (r + 1) := Nat.even_add_one.mpr hr_ev
            simp [hr_ev, hev1]
      simp_rw [hterm]
      rw [← (rotH u).symm.sum_comp]
      have hsub : ∑ x : Fin m,
          (if (u.1 + m - ((rotH u).symm x).1) % m = m - 1 then (0 : ℝ) else 1) =
          ∑ x : Fin m, (if x.1 = m - 1 then (0 : ℝ) else 1) :=
        Finset.sum_congr rfl fun x _ => by
          have hval : (u.1 + m - ((rotH u).symm x).1) % m = x.1 :=
            congrArg Fin.val ((rotH u).apply_symm_apply x)
          rw [hval]
      rw [hsub, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨m - 1, by omega⟩ : Fin m))]
      have hrest : ∑ x ∈ Finset.univ.erase (⟨m - 1, by omega⟩ : Fin m),
          (if x.1 = m - 1 then (0 : ℝ) else 1) = (m : ℝ) - 1 := by
        have h1 : ∀ x ∈ Finset.univ.erase (⟨m - 1, by omega⟩ : Fin m),
            (if x.1 = m - 1 then (0 : ℝ) else 1) = 1 := fun x hx =>
          if_neg (fun h => (Finset.ne_of_mem_erase hx) (Fin.ext h))
        rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_fin, nsmul_eq_mul, mul_one, Nat.cast_sub hm1, Nat.cast_one]
      rw [hrest]; simp
    rw [SimpleGraph.cycleGraph_adj'] at hadj
    rcases hadj with h1 | h2
    · have hstep : (j.1 + 1) % m = i.1 := by
        rw [Fin.coe_sub_iff_lt.mpr hij] at h1
        have : j.1 + 1 = i.1 + m := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
      have hcomm : ∑ h : Fin m, (1 - oddCycleSign h i * oddCycleSign h j) / 2 =
          ∑ h : Fin m, (1 - oddCycleSign h j * oddCycleSign h i) / 2 :=
        Finset.sum_congr rfl fun h _ => by ring
      rw [hcomm]; exact hedge_step j i hstep
    · have hstep : (i.1 + 1) % m = j.1 := by
        rw [Fin.coe_sub_iff_le.mpr hij.le] at h2
        rw [show i.1 + 1 = j.1 by omega, Nat.mod_eq_of_lt j.2]
      exact hedge_step i j hstep

private lemma sum_wheelGraph_edges {m : ℕ} (_hm : 3 ≤ m)
    (f : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        (if i < j then ((wheelGraph m).adjMatrix ℝ) i j * f i j else 0) =
      (∑ i : Fin m, f 0 i.succ) +
      ∑ i : Fin m, ∑ j : Fin m,
        (if i < j then ((SimpleGraph.cycleGraph m).adjMatrix ℝ) i j * f i.succ j.succ else 0) := by
  classical
  let up := (Finset.univ : Finset (Fin (m + 1) × Fin (m + 1))).filter fun p => p.1 < p.2
  have hlhs : (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        if i < j then ((wheelGraph m).adjMatrix ℝ) i j * f i j else 0) =
      ∑ p ∈ up, ((wheelGraph m).adjMatrix ℝ) p.1 p.2 * f p.1 p.2 := by
    dsimp [up]; rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
  rw [hlhs, ← Finset.sum_filter_add_sum_filter_not up (fun p => p.1 = 0)]
  congr 1
  · have himg : up.filter (fun p => p.1 = 0) =
        (Finset.univ : Finset (Fin m)).image (fun i => (0, i.succ)) := by
      ext ⟨u, v⟩
      simp only [up, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Prod.mk.injEq]
      constructor
      · rintro ⟨hlt, rfl⟩
        have hv0 : v ≠ 0 := hlt.ne'
        exact ⟨v.pred hv0, rfl, Fin.succ_pred v hv0⟩
      · rintro ⟨i, rfl, rfl⟩
        exact ⟨Fin.succ_pos i, rfl⟩
    rw [himg, Finset.sum_image (fun i _ j _ h => Fin.succ_inj.mp (Prod.mk.inj h).2)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hadj : (wheelGraph m).Adj 0 i.succ := by simp [wheelGraph, Fin.succ_ne_zero]
    simp [SimpleGraph.adjMatrix_apply, hadj]
  · have himg : up.filter (fun p => ¬ p.1 = 0) =
        ((Finset.univ : Finset (Fin m × Fin m)).filter fun p => p.1 < p.2).image
          (fun p => (p.1.succ, p.2.succ)) := by
      ext ⟨u, v⟩
      simp only [up, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Prod.mk.injEq]
      constructor
      · rintro ⟨hlt, hu0⟩
        have hv0 : v ≠ 0 := by intro hv; subst hv; exact not_lt_zero hlt
        refine ⟨(u.pred hu0, v.pred hv0), ?_, Fin.succ_pred u hu0, Fin.succ_pred v hv0⟩
        rw [← Fin.succ_lt_succ_iff, Fin.succ_pred, Fin.succ_pred]; exact hlt
      · rintro ⟨⟨a, b⟩, hab, rfl, rfl⟩
        exact ⟨Fin.succ_lt_succ_iff.mpr hab, Fin.succ_ne_zero a⟩
    rw [himg, Finset.sum_image (fun ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h =>
      Prod.ext (Fin.succ_inj.mp (Prod.mk.inj h).1) (Fin.succ_inj.mp (Prod.mk.inj h).2))]
    conv_lhs => rw [Finset.sum_filter]
    rw [← Fintype.sum_prod_type']
    refine Finset.sum_congr rfl fun ⟨a, b⟩ _ => ?_
    dsimp only
    by_cases hab : a < b
    · rw [if_pos hab]
      have hadj_iff : (wheelGraph m).Adj a.succ b.succ ↔ (SimpleGraph.cycleGraph m).Adj a b := by
        simp [wheelGraph, Fin.succ_ne_zero]
      simp [SimpleGraph.adjMatrix_apply, hadj_iff, hab]
    · simp [hab]

private lemma wheel_cut_lower {m : ℕ} (hm : 3 ≤ m) :
    (((3 * m) / 2 : ℕ) : ℝ) ≤ maxCut ((wheelGraph m).adjMatrix ℝ) := by
  have hm1 : 1 ≤ m := by omega
  let S_alt : Finset (Fin (m + 1)) :=
    (Finset.univ.filter fun i : Fin m => Even i.1).image Fin.succ
  have hS_ne : S_alt.Nonempty :=
    ⟨(⟨0, by omega⟩ : Fin m).succ, Finset.mem_image_of_mem _ (by simp)⟩
  have hS_proper : S_alt ≠ Finset.univ := fun huniv => by
    have h0 : (0 : Fin (m + 1)) ∈ S_alt := huniv ▸ Finset.mem_univ 0
    simp [S_alt, Fin.succ_ne_zero] at h0
  have h0_not : (0 : Fin (m + 1)) ∉ S_alt := by simp [S_alt, Fin.succ_ne_zero]
  have hsucc_mem : ∀ i : Fin m, i.succ ∈ S_alt ↔ Even i.1 := fun i => by
    simp [S_alt, Fin.succ_inj]
  let P_S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.of fun u v =>
    if (u ∈ S_alt ↔ v ∉ S_alt) then 1 else 0
  have hcut_eq : cutWeight ((wheelGraph m).adjMatrix ℝ) S_alt =
      ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        (if i < j then ((wheelGraph m).adjMatrix ℝ) i j * P_S i j else 0) := by
    dsimp [cutWeight]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i < j
    · rw [if_pos hij]
      by_cases hcut : i ∈ S_alt ↔ j ∉ S_alt
      · rw [if_pos ⟨hij, hcut⟩]; simp [P_S, hcut]
      · rw [if_neg (by tauto)]; simp [P_S, hcut]
    · rw [if_neg hij, if_neg (by tauto)]
  have hcut_val : (((3 * m) / 2 : ℕ) : ℝ) ≤ cutWeight ((wheelGraph m).adjMatrix ℝ) S_alt := by
    rw [hcut_eq, sum_wheelGraph_edges hm]
    have hcard_even : (Finset.univ.filter fun i : Fin m => Even i.1).card = (m + 1) / 2 := by
      have h1 : (Finset.univ.filter fun i : Fin m => Even i.1).card =
          ((Finset.range m).filter Even).card := by
        refine Finset.card_bij (fun i _ => i.1)
          (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.2,
            (Finset.mem_filter.mp hi).2⟩)
          (fun _ _ _ _ h => Fin.ext h)
          (fun k hk => ⟨⟨k, Finset.mem_range.mp (Finset.mem_filter.mp hk).1⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩, rfl⟩)
      have hrange : ∀ n : ℕ, ((Finset.range n).filter Even).card = (n + 1) / 2 := fun n => by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Finset.range_add_one, Finset.filter_insert]
          rcases Nat.even_or_odd n with ⟨q, rfl⟩ | ⟨q, rfl⟩
          · have hev : Even (q + q) := ⟨q, rfl⟩
            rw [if_pos hev, Finset.card_insert_of_notMem (by simp), ih]; omega
          · have hnot : ¬ Even (2 * q + 1) := by simp
            rw [if_neg hnot, ih]; omega
      rw [h1, hrange]
    have hspoke : ∑ i : Fin m, P_S 0 i.succ = (((m + 1) / 2 : ℕ) : ℝ) := by
      have h1 : ∀ i : Fin m, P_S 0 i.succ = if Even i.1 then 1 else 0 := fun i => by
        dsimp [P_S]; simp [h0_not, hsucc_mem]
      simp_rw [h1, Finset.sum_boole, hcard_even]
    rcases Nat.even_or_odd m with ⟨q, rfl⟩ | ⟨q, hq⟩
    · have hrim : ∑ i : Fin (q + q), ∑ j : Fin (q + q),
          (if i < j then ((SimpleGraph.cycleGraph (q + q)).adjMatrix ℝ) i j * P_S i.succ j.succ else 0) =
          ((q + q : ℕ) : ℝ) := by
        let up := (Finset.univ : Finset (Fin (q + q) × Fin (q + q))).filter fun p => p.1 < p.2
        have hlhs : (∑ i : Fin (q + q), ∑ j : Fin (q + q),
              if i < j then ((SimpleGraph.cycleGraph (q + q)).adjMatrix ℝ) i j * P_S i.succ j.succ else 0) =
            ∑ p ∈ up, ((SimpleGraph.cycleGraph (q + q)).adjMatrix ℝ) p.1 p.2 * P_S p.1.succ p.2.succ := by
          dsimp [up]; rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
        rw [hlhs, ← Finset.sum_filter_add_sum_filter_not up
          (fun p => (SimpleGraph.cycleGraph (q + q)).Adj p.1 p.2)]
        have h0 : ∑ p ∈ up.filter (fun p => ¬(SimpleGraph.cycleGraph (q + q)).Adj p.1 p.2),
            ((SimpleGraph.cycleGraph (q + q)).adjMatrix ℝ) p.1 p.2 * P_S p.1.succ p.2.succ = 0 :=
          Finset.sum_eq_zero fun p hp => by
            simp [SimpleGraph.adjMatrix_apply, (Finset.mem_filter.mp hp).2]
        rw [h0, add_zero, ← image_cycleEdgeOf hm,
          Finset.sum_image fun _ _ _ _ h => cycleEdgeOf_injective hm h]
        have hterm : ∀ v : Fin (q + q),
            ((SimpleGraph.cycleGraph (q + q)).adjMatrix ℝ)
              (cycleEdgeOf (by omega) v).1 (cycleEdgeOf (by omega) v).2 *
            P_S (cycleEdgeOf (by omega) v).1.succ (cycleEdgeOf (by omega) v).2.succ = 1 := fun v => by
          have hmem := Finset.mem_image_of_mem (cycleEdgeOf (m := q + q) (by omega)) (Finset.mem_univ v)
          rw [image_cycleEdgeOf hm] at hmem
          have hadj := (Finset.mem_filter.mp hmem).2
          rw [SimpleGraph.adjMatrix_apply, if_pos hadj, one_mul]
          have hpar : Even (cycleEdgeOf (by omega) v).1.1 ↔
              ¬ Even (cycleEdgeOf (by omega) v).2.1 := by
            have hadj2 := hadj
            rw [cycleGraph_adj_iff_cyc hm] at hadj2
            have hstep_par : ∀ a : Fin (q + q),
                Even a.1 ↔ ¬ Even (cycFin (by omega : 1 ≤ q + q) (a.1 + 1)).1 := fun a => by
              dsimp [cycFin]
              by_cases ha : a.1 + 1 < q + q
              · rw [Nat.mod_eq_of_lt ha]; simp [Nat.even_add_one]
              · have ha_eq : a.1 = q + q - 1 := by have := a.2; omega
                rw [ha_eq, show q + q - 1 + 1 = q + q by omega, Nat.mod_self]
                have hodd_a : ¬ Even (q + q - 1) := by rintro ⟨t, ht⟩; omega
                have hev0 : Even 0 := ⟨0, rfl⟩
                tauto
            rcases hadj2 with h | h
            · rw [h]; exact hstep_par _
            · rw [h]; have h' := hstep_par (cycleEdgeOf (by omega) v).2; tauto
          dsimp [P_S]
          have hcut : (cycleEdgeOf (by omega) v).1.succ ∈ S_alt ↔
              (cycleEdgeOf (by omega) v).2.succ ∉ S_alt := by
            simpa only [hsucc_mem] using hpar
          rw [if_pos hcut]
        rw [Finset.sum_congr rfl fun v _ => hterm v, Finset.sum_const, Finset.card_fin,
          nsmul_eq_mul, mul_one]
      rw [hspoke, hrim]
      have h1 : (q + q + 1) / 2 = q := by omega
      have h2 : 3 * (q + q) / 2 = 3 * q := by omega
      rw [h1, h2]; push_cast; linarith
    · subst hq
      have hsub : (((2 * q + 1 - 1 : ℕ) : ℝ)) ≤
          ∑ i : Fin (2 * q + 1), ∑ j : Fin (2 * q + 1),
            (if i < j then ((SimpleGraph.cycleGraph (2 * q + 1)).adjMatrix ℝ) i j *
              P_S i.succ j.succ else 0) := by
        let edgeMap : Fin (2 * q) → Fin (2 * q + 1) × Fin (2 * q + 1) := fun k =>
          (⟨k.1, by omega⟩, ⟨k.1 + 1, by omega⟩)
        have hedgeMap_inj : Function.Injective edgeMap := fun a b h =>
          Fin.ext (by simpa [edgeMap] using congrArg (Fin.val ∘ Prod.fst) h)
        have hterm : ∀ k : Fin (2 * q),
            (1 : ℝ) ≤ if (edgeMap k).1 < (edgeMap k).2 then
              ((SimpleGraph.cycleGraph (2 * q + 1)).adjMatrix ℝ) (edgeMap k).1 (edgeMap k).2 *
                P_S (edgeMap k).1.succ (edgeMap k).2.succ
            else 0 := fun k => by
          have hlt : (edgeMap k).1 < (edgeMap k).2 := by simp [edgeMap, Fin.lt_def]
          have hadj : (SimpleGraph.cycleGraph (2 * q + 1)).Adj (edgeMap k).1 (edgeMap k).2 := by
            rw [SimpleGraph.cycleGraph_adj']; right
            rw [Fin.coe_sub_iff_le.mpr hlt.le]; dsimp [edgeMap]; omega
          have hpar : (edgeMap k).1.succ ∈ S_alt ↔ (edgeMap k).2.succ ∉ S_alt := by
            simp only [hsucc_mem, edgeMap, Nat.even_add_one, not_not]
          rw [if_pos hlt, SimpleGraph.adjMatrix_apply, if_pos hadj, one_mul]
          dsimp [P_S]; rw [if_pos hpar]
        calc (((2 * q + 1 - 1 : ℕ) : ℝ))
            = ∑ _ : Fin (2 * q), (1 : ℝ) := by simp
          _ ≤ ∑ k : Fin (2 * q),
                if (edgeMap k).1 < (edgeMap k).2 then
                  ((SimpleGraph.cycleGraph (2 * q + 1)).adjMatrix ℝ) (edgeMap k).1 (edgeMap k).2 *
                    P_S (edgeMap k).1.succ (edgeMap k).2.succ
                else 0 := Finset.sum_le_sum fun k _ => hterm k
          _ = ∑ p ∈ (Finset.univ : Finset (Fin (2 * q))).image edgeMap,
                if p.1 < p.2 then ((SimpleGraph.cycleGraph (2 * q + 1)).adjMatrix ℝ) p.1 p.2 *
                  P_S p.1.succ p.2.succ else 0 := by
              rw [Finset.sum_image (fun a _ b _ h => hedgeMap_inj h)]
          _ ≤ ∑ p ∈ (Finset.univ : Finset (Fin (2 * q + 1) × Fin (2 * q + 1))),
                if p.1 < p.2 then ((SimpleGraph.cycleGraph (2 * q + 1)).adjMatrix ℝ) p.1 p.2 *
                  P_S p.1.succ p.2.succ else 0 := by
              refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun p _ _ => ?_
              split_ifs
              · refine mul_nonneg ?_ ?_
                · simp [SimpleGraph.adjMatrix_apply]; split_ifs <;> norm_num
                · dsimp [P_S]; split_ifs <;> norm_num
              · exact le_rfl
          _ = _ := Fintype.sum_prod_type' (fun i j =>
                if i < j then ((SimpleGraph.cycleGraph (2 * q + 1)).adjMatrix ℝ) i j *
                  P_S i.succ j.succ else 0)
      rw [hspoke]
      have h1 : (2 * q + 1 + 1) / 2 = q + 1 := by omega
      have h2 : 3 * (2 * q + 1) / 2 = 3 * q + 1 := by omega
      rw [h1, h2]
      have hsub' : ((2 * q : ℕ) : ℝ) ≤
          ∑ i : Fin (2 * q + 1), ∑ j : Fin (2 * q + 1),
            (if i < j then ((SimpleGraph.cycleGraph (2 * q + 1)).adjMatrix ℝ) i j *
              P_S i.succ j.succ else 0) := by
        simpa using hsub
      push_cast at hsub' ⊢
      linarith
  have hle : cutWeight ((wheelGraph m).adjMatrix ℝ) S_alt ≤
      maxCut ((wheelGraph m).adjMatrix ℝ) :=
    le_ciSup (f := fun S : {S : Finset (Fin (m + 1)) // S.Nonempty ∧ S ≠ Finset.univ} =>
      cutWeight ((wheelGraph m).adjMatrix ℝ) S.1)
      (Set.finite_range _).bddAbove ⟨S_alt, hS_ne, hS_proper⟩
  exact hcut_val.trans hle

private lemma wheel_even_uCP_le {m : ℕ} (hm : 3 ≤ m) :
    Supplement.uCP ((wheelGraph m).adjMatrix ℝ) ≤ 25 * (m : ℝ) / 16 := by
  have hm1 : 1 ≤ m := by omega
  have hWW : IsWeightMatrix ((wheelGraph m).adjMatrix ℝ) :=
    ⟨by ext i j; simp [SimpleGraph.adjMatrix_apply, SimpleGraph.adj_comm],
     fun i => by simp [SimpleGraph.adjMatrix_apply],
     fun i j => by simp [SimpleGraph.adjMatrix_apply]; split_ifs <;> norm_num⟩
  let b_fac (e : Fin m) : Fin (m + 1) → ℝ := fun u =>
    if u = 0 then 1 / 2
    else if u = e.succ ∨ u = (cycFin hm1 (e.1 + 1)).succ then 1
    else 0
  let Z : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := fun u v =>
    ∑ e : Fin m, b_fac e u * b_fac e v
  have hb_nn : ∀ (e : Fin m) (u : Fin (m + 1)), 0 ≤ b_fac e u := fun e u => by
    dsimp [b_fac]; split_ifs <;> norm_num
  have hZ_cp : Supplement.IsCompletelyPositive Z := ⟨m, b_fac, hb_nn, rfl⟩
  have hZ_cov : ∀ u v : Fin (m + 1), u < v →
      ((wheelGraph m).adjMatrix ℝ) u v ≤ Z u v := by
    intro u v huv
    rw [SimpleGraph.adjMatrix_apply]
    by_cases hadj : (wheelGraph m).Adj u v
    · rw [if_pos hadj]
      by_cases hu0 : u = 0
      · subst hu0
        have hv0 : v ≠ 0 := huv.ne'
        set i : Fin m := v.pred hv0
        have hvi : i.succ = v := Fin.succ_pred v hv0
        rw [← hvi]
        let e_prev : Fin m := cycFin hm1 (i.1 + (m - 1))
        have he_prev_next : cycFin hm1 (e_prev.1 + 1) = i := Fin.ext <| by
          simp only [e_prev, cycFin]
          calc ((i.1 + (m - 1)) % m + 1) % m
              = (i.1 + (m - 1) + 1) % m := Nat.mod_add_mod _ _ _
            _ = (i.1 + m) % m := by congr 1; omega
            _ = i.1 := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
        have he_ne : i ≠ e_prev := fun heq => by
          have hmod : i.1 = (i.1 + (m - 1)) % m := congrArg Fin.val heq
          by_cases hi0 : i.1 = 0
          · rw [hi0, zero_add, Nat.mod_eq_of_lt (by omega)] at hmod; omega
          · have h1 : (i.1 + (m - 1)) % m = i.1 - 1 := by
              rw [show i.1 + (m - 1) = (i.1 - 1) + m by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by have := i.2; omega)]
            rw [h1] at hmod; omega
        have hge := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({i, e_prev} : Finset (Fin m)))
          (f := fun e => b_fac e 0 * b_fac e i.succ)
          (fun e _ _ => mul_nonneg (hb_nn e 0) (hb_nn e i.succ))
        rw [Finset.sum_pair he_ne] at hge
        have hi_val : b_fac i 0 * b_fac i i.succ = 1 / 2 := by
          simp [b_fac, Fin.succ_ne_zero]
        have hp_val : b_fac e_prev 0 * b_fac e_prev i.succ = 1 / 2 := by
          simp [b_fac, Fin.succ_ne_zero, he_prev_next]
        dsimp [Z]; linarith
      · have hv0 : v ≠ 0 := by intro h; subst h; exact not_lt_zero huv
        set i := u.pred hu0; set j := v.pred hv0
        have hui : i.succ = u := Fin.succ_pred u hu0
        have hvj : j.succ = v := Fin.succ_pred v hv0
        dsimp [wheelGraph] at hadj
        simp only [dif_neg hu0, dif_neg hv0] at hadj
        rw [← hui, ← hvj]
        rw [cycleGraph_adj_iff_cyc hm] at hadj
        rcases hadj with h | h
        · have hge := Finset.single_le_sum
            (f := fun e : Fin m => b_fac e i.succ * b_fac e j.succ)
            (fun e _ => mul_nonneg (hb_nn e _) (hb_nn e _)) (Finset.mem_univ i)
          have hj_eq : j = cycFin hm1 (i.1 + 1) := h
          have h1 : b_fac i i.succ * b_fac i j.succ = 1 := by
            rw [hj_eq]; simp [b_fac, Fin.succ_ne_zero]
          dsimp [Z]; linarith
        · have hge := Finset.single_le_sum
            (f := fun e : Fin m => b_fac e i.succ * b_fac e j.succ)
            (fun e _ => mul_nonneg (hb_nn e _) (hb_nn e _)) (Finset.mem_univ j)
          have hi_eq : i = cycFin hm1 (j.1 + 1) := h
          have h1 : b_fac j i.succ * b_fac j j.succ = 1 := by
            rw [hi_eq]; simp [b_fac, Fin.succ_ne_zero]
          dsimp [Z]; linarith
    · rw [if_neg hadj]
      exact Finset.sum_nonneg fun e _ => mul_nonneg (hb_nn e u) (hb_nn e v)
  have hZ_cost : (1 / 4 : ℝ) * ∑ u : Fin (m + 1), ∑ v : Fin (m + 1), Z u v =
      25 * (m : ℝ) / 16 := by
    have hswap : (∑ u : Fin (m + 1), ∑ v : Fin (m + 1), Z u v) =
        ∑ e : Fin m, (∑ u : Fin (m + 1), b_fac e u) ^ 2 := by
      dsimp [Z]
      calc (∑ u : Fin (m + 1), ∑ v : Fin (m + 1), ∑ e : Fin m, b_fac e u * b_fac e v)
          = ∑ u : Fin (m + 1), ∑ e : Fin m, ∑ v : Fin (m + 1), b_fac e u * b_fac e v :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ e : Fin m, ∑ u : Fin (m + 1), ∑ v : Fin (m + 1), b_fac e u * b_fac e v :=
            Finset.sum_comm
        _ = ∑ e : Fin m, (∑ u : Fin (m + 1), b_fac e u) ^ 2 := by
            refine Finset.sum_congr rfl fun e _ => ?_
            simp [← Finset.mul_sum, ← Finset.sum_mul, sq]
    have hb_sum : ∀ e : Fin m, ∑ u : Fin (m + 1), b_fac e u = 5 / 2 := fun e => by
      rw [Fin.sum_univ_succ]
      have hne_next : e ≠ cycFin hm1 (e.1 + 1) := fun h => by
        have hmod : e.1 = (e.1 + 1) % m := congrArg Fin.val h
        by_cases he1 : e.1 + 1 < m
        · rw [Nat.mod_eq_of_lt he1] at hmod; omega
        · rw [show e.1 + 1 = m by have := e.2; omega, Nat.mod_self] at hmod; omega
      have hrim_b : ∑ i : Fin m, b_fac e i.succ = 2 := by
        have h1 : ∀ i : Fin m, b_fac e i.succ =
            if i ∈ ({e, cycFin hm1 (e.1 + 1)} : Finset (Fin m)) then 1 else 0 := fun i => by
          simp [b_fac, Fin.succ_ne_zero, Fin.succ_inj]
        simp_rw [h1, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter,
          Finset.card_pair hne_next]
        norm_num
      have h0_b : b_fac e 0 = 1 / 2 := by simp [b_fac]
      rw [h0_b, hrim_b]; norm_num
    rw [hswap]; simp_rw [hb_sum]; rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
  have hbdd : BddBelow {c : ℝ | ∃ Z : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ,
      Supplement.IsCompletelyPositive Z ∧
        (∀ i j, i < j → ((wheelGraph m).adjMatrix ℝ) i j ≤ Z i j) ∧
        c = ∑ i, ∑ j, Z i j} := by
    refine ⟨0, ?_⟩
    rintro _ ⟨_, ⟨t, b', hb', rfl⟩, _, rfl⟩
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      Finset.sum_nonneg fun ν _ => mul_nonneg (hb' ν i) (hb' ν j)
  dsimp [Supplement.uCP]
  rw [← hZ_cost]
  exact mul_le_mul_of_nonneg_left (csInf_le hbdd ⟨Z, hZ_cp, hZ_cov, rfl⟩) (by norm_num)

private lemma wheel_even_uSDPDelta_ge {m : ℕ} (hm : 3 ≤ m) (hev_m : Even m) :
    25 * (m : ℝ) / 16 ≤ Supplement.uSDPDelta ((wheelGraph m).adjMatrix ℝ) := by
  let v_alt : Fin m → ℝ := fun i => if Even i.1 then 1 else -1
  have hv_pm : ∀ i : Fin m, v_alt i = 1 ∨ v_alt i = -1 := fun i => by
    dsimp [v_alt]; split_ifs <;> simp
  let P : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.of fun u w =>
    if hu : u = 0 then (if w = 0 then 0 else 5 / 8)
    else if hw : w = 0 then 5 / 8
    else (15 / 16 : ℝ) * (1 - v_alt (u.pred hu) * v_alt (w.pred hw)) / 2
  have hPsym : P.IsSymm := by
    ext u w
    by_cases hu : u = 0 <;> by_cases hw : w = 0
    · subst hu hw; rfl
    · subst hu; simp [P, hw]
    · subst hw; simp [P, hu]
    · simp only [Matrix.transpose_apply, P, Matrix.of_apply, dif_neg hu, dif_neg hw]; ring
  have hPdiag : ∀ u, P u u = 0 := fun u => by
    by_cases hu : u = 0
    · subst hu; simp [P]
    · dsimp [P]; rw [dif_neg hu, dif_neg hu]
      rcases hv_pm (u.pred hu) with h | h <;> rw [h] <;> norm_num
  have hP_psd : (Matrix.of (fun _ _ => (1 : ℝ)) - (2 : ℝ) • P).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun w => ?_
    · ext i j; simp [Matrix.IsSymm.ext_iff.mp hPsym j i]
    · simp only [star_trivial]
      have hsos : w ⬝ᵥ ((Matrix.of (fun _ _ => (1 : ℝ)) - (2 : ℝ) • P).mulVec w) =
          (w 0 - (1 / 4 : ℝ) * ∑ i : Fin m, w i.succ) ^ 2 +
          (15 / 16 : ℝ) * (∑ i : Fin m, v_alt i * w i.succ) ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_succ]
        have hrow0 : (Matrix.of (fun _ _ : Fin (m + 1) => (1 : ℝ)) - (2 : ℝ) • P) 0 0 * w 0 +
            ∑ j : Fin m, (Matrix.of (fun _ _ : Fin (m + 1) => (1 : ℝ)) - (2 : ℝ) • P) 0 j.succ * w j.succ =
            w 0 - (1 / 4 : ℝ) * ∑ j : Fin m, w j.succ := by
          have h00 : (Matrix.of (fun _ _ : Fin (m + 1) => (1 : ℝ)) - (2 : ℝ) • P) 0 0 = 1 := by simp [P]
          have h0j : ∀ j : Fin m, (Matrix.of (fun _ _ : Fin (m + 1) => (1 : ℝ)) - (2 : ℝ) • P) 0 j.succ = -1 / 4 :=
            fun j => by simp [P, Fin.succ_ne_zero]; norm_num
          rw [h00]; simp_rw [h0j, ← Finset.mul_sum]; ring
        have hrow_i : ∀ i : Fin m,
            (Matrix.of (fun _ _ : Fin (m + 1) => (1 : ℝ)) - (2 : ℝ) • P) i.succ 0 * w 0 +
            ∑ j : Fin m, (Matrix.of (fun _ _ : Fin (m + 1) => (1 : ℝ)) - (2 : ℝ) • P) i.succ j.succ * w j.succ =
            -(1 / 4 : ℝ) * w 0 + (1 / 16 : ℝ) * (∑ j : Fin m, w j.succ) +
            (15 / 16 : ℝ) * v_alt i * ∑ j : Fin m, v_alt j * w j.succ := fun i => by
          have hi0 : (Matrix.of (fun _ _ : Fin (m + 1) => (1 : ℝ)) - (2 : ℝ) • P) i.succ 0 = -1 / 4 := by
            simp [P, Fin.succ_ne_zero]; norm_num
          have hij : ∀ j : Fin m, (Matrix.of (fun _ _ : Fin (m + 1) => (1 : ℝ)) - (2 : ℝ) • P) i.succ j.succ =
              1 / 16 + (15 / 16 : ℝ) * v_alt i * v_alt j := fun j => by
            simp [P, Fin.succ_ne_zero]; ring
          rw [hi0]
          simp_rw [hij, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc, ← Finset.mul_sum]
          ring
        rw [hrow0]
        simp_rw [hrow_i]
        have hsum_i : ∑ i : Fin m, w i.succ *
            (-(1 / 4 : ℝ) * w 0 + (1 / 16 : ℝ) * (∑ j : Fin m, w j.succ) +
              (15 / 16 : ℝ) * v_alt i * ∑ j : Fin m, v_alt j * w j.succ) =
            -(1 / 4 : ℝ) * w 0 * (∑ i : Fin m, w i.succ) +
            (1 / 16 : ℝ) * (∑ i : Fin m, w i.succ) ^ 2 +
            (15 / 16 : ℝ) * (∑ i : Fin m, v_alt i * w i.succ) ^ 2 := by
          simp only [mul_add, Finset.sum_add_distrib]
          congr 1
          · congr 1
            · rw [← Finset.sum_mul]; ring
            · rw [← Finset.sum_mul, sq]; ring
          · rw [sq, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by ring
        rw [hsum_i]; ring
      rw [hsos]; positivity
  have hP_tri : ∀ u v w : Fin (m + 1), u ≠ v → v ≠ w → u ≠ w → P u v ≤ P u w + P w v := by
    have hP0L : ∀ {x : Fin (m + 1)}, x ≠ 0 → P 0 x = 5 / 8 := fun hx => by simp [P, hx]
    have hP0R : ∀ {x : Fin (m + 1)}, x ≠ 0 → P x 0 = 5 / 8 := fun hx => by simp [P, hx]
    have hPrim : ∀ {x y : Fin (m + 1)} (hx : x ≠ 0) (hy : y ≠ 0),
        P x y = (15 / 16 : ℝ) * (1 - v_alt (x.pred hx) * v_alt (y.pred hy)) / 2 :=
      fun hx hy => by simp [P, hx, hy]
    intro u v w huv hvw huw
    by_cases hu0 : u = 0
    · subst hu0
      have hv0 : v ≠ 0 := huv.symm
      have hw0 : w ≠ 0 := huw.symm
      rw [hP0L hv0, hP0L hw0, hPrim hw0 hv0]
      rcases hv_pm (w.pred hw0) with hw | hw <;> rcases hv_pm (v.pred hv0) with hv | hv <;>
        rw [hw, hv] <;> norm_num
    · by_cases hv0 : v = 0
      · subst hv0
        have hw0 : w ≠ 0 := hvw.symm
        rw [hP0R hu0, hPrim hu0 hw0, hP0R hw0]
        rcases hv_pm (u.pred hu0) with hu | hu <;> rcases hv_pm (w.pred hw0) with hw | hw <;>
          rw [hu, hw] <;> norm_num
      · by_cases hw0 : w = 0
        · subst hw0
          rw [hPrim hu0 hv0, hP0R hu0, hP0L hv0]
          rcases hv_pm (u.pred hu0) with hu | hu <;> rcases hv_pm (v.pred hv0) with hv | hv <;>
            rw [hu, hv] <;> norm_num
        · rw [hPrim hu0 hv0, hPrim hu0 hw0, hPrim hw0 hv0]
          rcases hv_pm (u.pred hu0) with hu | hu <;> rcases hv_pm (v.pred hv0) with hv | hv <;>
            rcases hv_pm (w.pred hw0) with hw | hw <;> rw [hu, hv, hw] <;> norm_num
  have hP_obj : ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
      (if i < j then ((wheelGraph m).adjMatrix ℝ) i j * P i j else 0) = 25 * (m : ℝ) / 16 := by
    rw [sum_wheelGraph_edges hm]
    have hspoke : ∑ i : Fin m, P 0 i.succ = (5 / 8 : ℝ) * (m : ℝ) := by
      simp [P, Fin.succ_ne_zero]; ring
    have hrim : ∑ i : Fin m, ∑ j : Fin m,
        (if i < j then ((SimpleGraph.cycleGraph m).adjMatrix ℝ) i j * P i.succ j.succ else 0) =
        (15 / 16 : ℝ) * (m : ℝ) := by
      classical
      let up := (Finset.univ : Finset (Fin m × Fin m)).filter fun p => p.1 < p.2
      have hlhs : (∑ i : Fin m, ∑ j : Fin m,
            if i < j then ((SimpleGraph.cycleGraph m).adjMatrix ℝ) i j * P i.succ j.succ else 0) =
          ∑ p ∈ up, ((SimpleGraph.cycleGraph m).adjMatrix ℝ) p.1 p.2 * P p.1.succ p.2.succ := by
        dsimp [up]; rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
      rw [hlhs, ← Finset.sum_filter_add_sum_filter_not up (fun p => (SimpleGraph.cycleGraph m).Adj p.1 p.2)]
      have h0 : ∑ p ∈ up.filter (fun p => ¬(SimpleGraph.cycleGraph m).Adj p.1 p.2),
          ((SimpleGraph.cycleGraph m).adjMatrix ℝ) p.1 p.2 * P p.1.succ p.2.succ = 0 :=
        Finset.sum_eq_zero fun p hp => by simp [SimpleGraph.adjMatrix_apply, (Finset.mem_filter.mp hp).2]
      rw [h0, add_zero, ← image_cycleEdgeOf hm,
        Finset.sum_image fun _ _ _ _ h => cycleEdgeOf_injective hm h]
      have hterm : ∀ v : Fin m,
          ((SimpleGraph.cycleGraph m).adjMatrix ℝ)
            (cycleEdgeOf (by omega) v).1 (cycleEdgeOf (by omega) v).2 *
          P (cycleEdgeOf (by omega) v).1.succ (cycleEdgeOf (by omega) v).2.succ = 15 / 16 := fun v => by
        have hmem := Finset.mem_image_of_mem (cycleEdgeOf (m := m) (by omega)) (Finset.mem_univ v)
        rw [image_cycleEdgeOf hm] at hmem
        have hadj := (Finset.mem_filter.mp hmem).2
        rw [SimpleGraph.adjMatrix_apply, if_pos hadj, one_mul]
        obtain ⟨q, hq_eq⟩ := hev_m
        have hprod_neg : v_alt (cycleEdgeOf (by omega) v).1 *
            v_alt (cycleEdgeOf (by omega) v).2 = -1 := by
          have hadj2 := hadj
          rw [cycleGraph_adj_iff_cyc hm] at hadj2
          have hstep_par : ∀ a : Fin m,
              v_alt a * v_alt (cycFin (by omega : 1 ≤ m) (a.1 + 1)) = -1 := fun a => by
            dsimp [v_alt]
            by_cases ha : a.1 + 1 < m
            · have hc : (cycFin (by omega : 1 ≤ m) (a.1 + 1)).1 = a.1 + 1 :=
                Nat.mod_eq_of_lt ha
              rw [hc]
              by_cases he : Even a.1
              · have hn : ¬ Even (a.1 + 1) := by simpa [Nat.even_add_one] using he
                simp [he, hn]
              · have he2 : Even (a.1 + 1) := Nat.even_add_one.mpr he
                simp [he, he2]
            · have ha_eq : a.1 = m - 1 := by have := a.2; omega
              have hc : (cycFin (by omega : 1 ≤ m) (a.1 + 1)).1 = 0 := by
                dsimp [cycFin]; rw [ha_eq, show m - 1 + 1 = m by omega, Nat.mod_self]
              rw [hc, ha_eq]
              have hodd_a : ¬ Even (m - 1) := by rintro ⟨t, ht⟩; omega
              have hev0 : Even 0 := ⟨0, rfl⟩
              simp [hodd_a, hev0]
          rcases hadj2 with h | h
          · rw [h]; exact hstep_par _
          · rw [h, mul_comm]; exact hstep_par _
        simp [P, Fin.succ_ne_zero, hprod_neg]; norm_num
      rw [Finset.sum_congr rfl fun v _ => hterm v, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      ring
    rw [hspoke, hrim]; ring
  have hsdp_bdd : BddAbove {v : ℝ | ∃ P : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ,
      Supplement.IsPathSDPFeasible P ∧
        v = ∑ i, ∑ j, if i < j then ((wheelGraph m).adjMatrix ℝ) i j * P i j else 0} := by
    refine (GTCP5Base.uCPDelta_bddAbove ((wheelGraph m).adjMatrix ℝ)).mono ?_
    rintro _ ⟨Q, hQ, rfl⟩
    exact ⟨Q, isPathSDPFeasible_to_cp hQ, rfl⟩
  dsimp [Supplement.uSDPDelta]
  rw [← hP_obj]
  exact le_csSup hsdp_bdd ⟨P, ⟨hPsym, hPdiag, hP_psd, hP_tri⟩, rfl⟩

private lemma wheel_odd_uCPDelta_le {m : ℕ} (hm : 3 ≤ m) (hodd_m : Odd m) :
    uCPDelta ((wheelGraph m).adjMatrix ℝ) ≤ (5 * (m : ℝ) + 1) ^ 2 / (16 * ((m : ℝ) + 1)) := by
  have hm1 : 1 ≤ m := by omega
  have hmR_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  refine csSup_le ⟨0, 0, ⟨Matrix.isSymm_zero, fun _ => rfl, fun _ _ => le_rfl,
    fun x _ => by
      change 0 ≤ x ⬝ᵥ ((Matrix.of (fun _ _ => (1 : ℝ)) - (2 : ℝ) • 0).mulVec x)
      simp only [smul_zero, sub_zero, dotProduct, Matrix.mulVec, Matrix.of_apply, one_mul,
        ← Finset.sum_mul]
      exact mul_self_nonneg _, fun _ _ _ _ _ _ => by simp⟩, by simp⟩ ?_
  rintro _ ⟨P, hP, rfl⟩
  rw [sum_wheelGraph_edges hm]
  let P_rim : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j => P i.succ j.succ
  have hPrim_sym : P_rim.IsSymm := by
    ext i j; simp only [Matrix.transpose_apply, P_rim, Matrix.of_apply]
    exact Matrix.IsSymm.ext_iff.mp hP.1 i.succ j.succ
  have hPrim_diag : ∀ i, P_rim i i = 0 := fun i => hP.2.1 i.succ
  have hPrim_tri : ∀ i j k : Fin m, i ≠ j → j ≠ k → i ≠ k → P_rim i j ≤ P_rim i k + P_rim k j :=
    fun i j k hij hjk hik =>
      hP.2.2.2.2 i.succ j.succ k.succ (Fin.succ_inj.ne.mpr hij)
        (Fin.succ_inj.ne.mpr hjk) (Fin.succ_inj.ne.mpr hik)
  have hchord := odd_cycle_chord_pairing hm hodd_m hPrim_sym hPrim_diag hPrim_tri
  set x : ℝ := ((m : ℝ) + 1) / 4
  let w : Fin (m + 1) → ℝ := fun u => if u = 0 then x else 1
  have hw_nn : ∀ u, 0 ≤ w u := fun u => by dsimp [w, x]; split_ifs <;> positivity
  have hcop_w := hP.2.2.2.1 w hw_nn
  change 0 ≤ w ⬝ᵥ ((Matrix.of (fun _ _ => (1 : ℝ)) - (2 : ℝ) • P).mulVec w) at hcop_w
  have hJ_w : w ⬝ᵥ (Matrix.of (fun _ _ => (1 : ℝ))).mulVec w = (x + (m : ℝ)) ^ 2 := by
    have hw_sum : ∑ u : Fin (m + 1), w u = x + (m : ℝ) := by
      rw [Fin.sum_univ_succ]; simp [w, Fin.succ_ne_zero]
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, one_mul, ← Finset.sum_mul, hw_sum, sq]
  have hP_w : w ⬝ᵥ P.mulVec w =
      2 * (x * (∑ i : Fin m, P 0 i.succ) + ∑ i : Fin m, ∑ j : Fin m, if i < j then P_rim i j else 0) := by
    let M_w : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.of fun u v => w u * (P u v * w v)
    have hMs : M_w.IsSymm := by
      ext u v; simp only [Matrix.transpose_apply, M_w, Matrix.of_apply]
      rw [Matrix.IsSymm.ext_iff.mp hP.1 u v]; ring
    have hMd : ∀ u, M_w u u = 0 := fun u => by simp [M_w, hP.2.1 u]
    have hsym := symm_upper_sum_eq M_w hMs hMd
    have hdot : w ⬝ᵥ P.mulVec w = ∑ u : Fin (m + 1), ∑ v : Fin (m + 1), M_w u v := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, M_w, Matrix.of_apply]
    rw [hdot, ← hsym]
    congr 1
    let up := (Finset.univ : Finset (Fin (m + 1) × Fin (m + 1))).filter fun p => p.1 < p.2
    have hlhs : (∑ u : Fin (m + 1), ∑ v : Fin (m + 1), if u < v then M_w u v else 0) =
        ∑ p ∈ up, M_w p.1 p.2 := by
      dsimp [up]; rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
    rw [hlhs, ← Finset.sum_filter_add_sum_filter_not up (fun p => p.1 = 0)]
    congr 1
    · have himg : up.filter (fun p => p.1 = 0) =
          (Finset.univ : Finset (Fin m)).image (fun i => (0, i.succ)) := by
        ext ⟨u, v⟩
        simp only [up, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Prod.mk.injEq]
        exact ⟨by rintro ⟨hlt, rfl⟩; exact ⟨v.pred hlt.ne', rfl, Fin.succ_pred v hlt.ne'⟩,
          by rintro ⟨i, rfl, rfl⟩; exact ⟨Fin.succ_pos i, rfl⟩⟩
      rw [himg, Finset.sum_image (fun i _ j _ h => Fin.succ_inj.mp (Prod.mk.inj h).2),
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by simp [M_w, w, Fin.succ_ne_zero]
    · have himg : up.filter (fun p => ¬ p.1 = 0) =
          ((Finset.univ : Finset (Fin m × Fin m)).filter fun p => p.1 < p.2).image
            (fun p => (p.1.succ, p.2.succ)) := by
        ext ⟨u, v⟩
        simp only [up, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Prod.mk.injEq]
        constructor
        · rintro ⟨hlt, hu0⟩
          have hv0 : v ≠ 0 := by intro h; subst h; exact not_lt_zero hlt
          refine ⟨(u.pred hu0, v.pred hv0), ?_, Fin.succ_pred u hu0, Fin.succ_pred v hv0⟩
          rw [← Fin.succ_lt_succ_iff, Fin.succ_pred, Fin.succ_pred]; exact hlt
        · rintro ⟨⟨a, b⟩, hab, rfl, rfl⟩
          exact ⟨Fin.succ_lt_succ_iff.mpr hab, Fin.succ_ne_zero a⟩
      rw [himg, Finset.sum_image (fun ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h =>
        Prod.ext (Fin.succ_inj.mp (Prod.mk.inj h).1) (Fin.succ_inj.mp (Prod.mk.inj h).2))]
      conv_lhs => rw [Finset.sum_filter]
      rw [← Fintype.sum_prod_type']
      exact Finset.sum_congr rfl fun ⟨a, b⟩ _ => by
        by_cases hab : a < b <;> simp [hab, M_w, w, Fin.succ_ne_zero, P_rim]
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    hJ_w, hP_w] at hcop_w
  have h4x : 4 * x = (m : ℝ) + 1 := by dsimp [x]; ring
  have hsum_le : ((m : ℝ) + 1) *
      ((∑ i : Fin m, P 0 i.succ) +
       ∑ i : Fin m, ∑ j : Fin m,
         if i < j then ((SimpleGraph.cycleGraph m).adjMatrix ℝ) i j * P i.succ j.succ else 0) ≤
      (x + (m : ℝ)) ^ 2 := by
    dsimp only [P_rim, Matrix.of_apply] at hchord hcop_w
    have h4xB : 4 * (x * ∑ i : Fin m, P 0 i.succ) =
        ((m : ℝ) + 1) * ∑ i : Fin m, P 0 i.succ := by
      rw [← mul_assoc, h4x]
    have hexp : ((m : ℝ) + 1) *
        ((∑ i : Fin m, P 0 i.succ) +
         ∑ i : Fin m, ∑ j : Fin m,
           if i < j then ((SimpleGraph.cycleGraph m).adjMatrix ℝ) i j * P i.succ j.succ else 0) =
        ((m : ℝ) + 1) * (∑ i : Fin m, P 0 i.succ) +
        ((m : ℝ) + 1) * ∑ i : Fin m, ∑ j : Fin m,
          if i < j then ((SimpleGraph.cycleGraph m).adjMatrix ℝ) i j * P i.succ j.succ else 0 := by
      ring
    linarith [hcop_w, hchord, h4xB, hexp]
  rw [le_div_iff₀ (by positivity)]
  have hxm_sq : 16 * (x + (m : ℝ)) ^ 2 = (5 * (m : ℝ) + 1) ^ 2 := by dsimp [x]; ring
  nlinarith

private lemma wheel_odd_uSDPDelta_ge {m : ℕ} (hm : 3 ≤ m) (hodd_m : Odd m) :
    (5 * (m : ℝ) + 1) ^ 2 / (16 * ((m : ℝ) + 1)) ≤
      Supplement.uSDPDelta ((wheelGraph m).adjMatrix ℝ) := by
  have hm1 : 1 ≤ m := by omega
  have hmR_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hmR_ge3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  obtain ⟨hsq, _, hsum_h, hedge_cut⟩ := oddCycleSign_properties hm hodd_m
  have hs_pm : ∀ (h i : Fin m), oddCycleSign h i = 1 ∨ oddCycleSign h i = -1 := fun h i => by
    dsimp [oddCycleSign]; split_ifs <;> simp
  set x : ℝ := ((m : ℝ) + 1) / 4
  set s_sp : ℝ := (1 + x / (m : ℝ)) / 2
  set c : ℝ := ((m : ℝ) ^ 2 - x ^ 2) / ((m : ℝ) ^ 2 - 1)
  have hx_ge1 : 1 ≤ x := by dsimp [x]; linarith
  have hx_le_m : x ≤ (m : ℝ) := by dsimp [x]; linarith
  have hc_nn : 0 ≤ c := div_nonneg (by nlinarith) (by nlinarith)
  have hc_le1 : c ≤ 1 := (div_le_one (by nlinarith)).mpr (by nlinarith)
  let P_h (h : Fin m) : Matrix (Fin m) (Fin m) ℝ :=
    Matrix.of fun i j => (1 - oddCycleSign h i * oddCycleSign h j) / 2
  let P : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.of fun u w =>
    if hu : u = 0 then (if w = 0 then 0 else s_sp)
    else if hw : w = 0 then s_sp
    else (c / (m : ℝ)) * ∑ h : Fin m, P_h h (u.pred hu) (w.pred hw)
  have hPsym : P.IsSymm := by
    ext u w
    by_cases hu : u = 0 <;> by_cases hw : w = 0
    · subst hu hw; rfl
    · subst hu; simp [P, hw]
    · subst hw; simp [P, hu]
    · simp only [Matrix.transpose_apply, P, Matrix.of_apply, dif_neg hu, dif_neg hw, P_h]
      congr 1; refine Finset.sum_congr rfl fun h _ => by rw [mul_comm]
  have hPdiag : ∀ u, P u u = 0 := fun u => by
    by_cases hu : u = 0
    · subst hu; simp [P]
    · simp [P, hu, P_h, ← sq, hsq]
  have hP_psd : (Matrix.of (fun _ _ => (1 : ℝ)) - (2 : ℝ) • P).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun w => ?_
    · ext i j; simp [Matrix.IsSymm.ext_iff.mp hPsym j i]
    · simp only [star_trivial]
      set W_rim := ∑ i : Fin m, w i.succ
      let A_h : Fin m → ℝ := fun h => ∑ i : Fin m, oddCycleSign h i * w i.succ
      have hsum_Ah : ∑ h : Fin m, A_h h = W_rim := by
        dsimp [A_h, W_rim]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_mul, hsum_h i, one_mul]
      have hsos : w ⬝ᵥ ((Matrix.of (fun _ _ => (1 : ℝ)) - (2 : ℝ) • P).mulVec w) =
          (w 0 - (x / (m : ℝ)) * W_rim) ^ 2 +
          (c / (m : ℝ)) * ∑ h : Fin m, (A_h h - W_rim / (m : ℝ)) ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_succ]
        have h00 : (Matrix.of (fun _ _ : Fin (m + 1) => (1 : ℝ)) - (2 : ℝ) • P) 0 0 = 1 := by simp [P]
        have h0j : ∀ j : Fin m, (Matrix.of (fun _ _ : Fin (m + 1) => (1 : ℝ)) - (2 : ℝ) • P) 0 j.succ = -(x / (m : ℝ)) :=
          fun j => by simp [P, Fin.succ_ne_zero, s_sp]; ring
        have hi0 : ∀ i : Fin m, (Matrix.of (fun _ _ : Fin (m + 1) => (1 : ℝ)) - (2 : ℝ) • P) i.succ 0 = -(x / (m : ℝ)) :=
          fun i => by simp [P, Fin.succ_ne_zero, s_sp]; ring
        have hij : ∀ i j : Fin m, (Matrix.of (fun _ _ : Fin (m + 1) => (1 : ℝ)) - (2 : ℝ) • P) i.succ j.succ =
            (1 - c) + (c / (m : ℝ)) * ∑ h : Fin m, oddCycleSign h i * oddCycleSign h j := fun i j => by
          simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, P,
            Fin.succ_ne_zero, ↓reduceDIte, Fin.pred_succ, P_h]
          have hsum_sub : ∑ h : Fin m, (1 - oddCycleSign h i * oddCycleSign h j) / 2 =
              ((m : ℝ) - ∑ h : Fin m, oddCycleSign h i * oddCycleSign h j) / 2 := by
            simp only [sub_div, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const,
              Finset.card_fin, nsmul_eq_mul, mul_one]
          rw [hsum_sub]; field_simp [hmR_pos.ne']; ring
        rw [h00]; simp_rw [h0j, hi0, hij]
        have hrim_quad : ∑ i : Fin m, w i.succ *
            (-(x / (m : ℝ)) * w 0 + ∑ j : Fin m,
              ((1 - c) + (c / (m : ℝ)) * ∑ h : Fin m, oddCycleSign h i * oddCycleSign h j) *
                w j.succ) =
            -(x / (m : ℝ)) * w 0 * W_rim + (1 - c) * W_rim ^ 2 +
              (c / (m : ℝ)) * ∑ h : Fin m, (A_h h) ^ 2 := by
          simp only [mul_add, add_mul, Finset.sum_add_distrib, ← add_assoc]
          congr 1
          · congr 1
            · dsimp [W_rim]; rw [← Finset.sum_mul]; ring
            · dsimp [W_rim]; simp only [← Finset.mul_sum, ← Finset.sum_mul, sq]; ring
          · simp only [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun h _ => ?_
            dsimp [A_h]; rw [sq, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by ring
        rw [← Finset.mul_sum, hrim_quad]
        have hAh_sos : ∑ h : Fin m, (A_h h - W_rim / (m : ℝ)) ^ 2 =
            (∑ h : Fin m, (A_h h) ^ 2) - W_rim ^ 2 / (m : ℝ) := by
          have h1 : ∀ h : Fin m, (A_h h - W_rim / (m : ℝ)) ^ 2 =
              (A_h h) ^ 2 - 2 * (W_rim / (m : ℝ)) * A_h h + (W_rim / (m : ℝ)) ^ 2 := fun _ => by ring
          simp_rw [h1]
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_Ah,
            Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          field_simp [hmR_pos.ne']; ring
        rw [hAh_sos]
        have hc_id : 1 - c + c / (m : ℝ) ^ 2 = (x / (m : ℝ)) ^ 2 := by
          dsimp [c]; have hm2_ne : (m : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
          field_simp [hmR_pos.ne', hm2_ne]; ring
        have hrem : (1 - c) * W_rim ^ 2 + (c / (m : ℝ)) * (W_rim ^ 2 / (m : ℝ)) =
            (x / (m : ℝ)) ^ 2 * W_rim ^ 2 := by
          have hmul := congrArg (· * W_rim ^ 2) hc_id
          have hre : (1 - c) * W_rim ^ 2 + (c / (m : ℝ)) * (W_rim ^ 2 / (m : ℝ)) =
              (1 - c + c / (m : ℝ) ^ 2) * W_rim ^ 2 := by ring
          linarith
        linarith
      rw [hsos]
      exact add_nonneg (sq_nonneg _)
        (mul_nonneg (div_nonneg hc_nn hmR_pos.le) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hP_tri : ∀ u v w : Fin (m + 1), u ≠ v → v ≠ w → u ≠ w → P u v ≤ P u w + P w v := by
    have hP0L : ∀ {u : Fin (m + 1)}, u ≠ 0 → P 0 u = s_sp := fun hu => by simp [P, hu]
    have hP0R : ∀ {u : Fin (m + 1)}, u ≠ 0 → P u 0 = s_sp := fun hu => by simp [P, hu]
    have hPrim : ∀ {u v : Fin (m + 1)} (hu : u ≠ 0) (hv : v ≠ 0),
        P u v = (c / (m : ℝ)) * ∑ h : Fin m, P_h h (u.pred hu) (v.pred hv) :=
      fun hu hv => by simp [P, hu, hv]
    have hrim_bounds : ∀ i j : Fin m,
        0 ≤ (c / (m : ℝ)) * ∑ h : Fin m, P_h h i j ∧
        (c / (m : ℝ)) * ∑ h : Fin m, P_h h i j ≤ 1 := fun i j => by
      have hp_01 : ∀ h : Fin m, 0 ≤ P_h h i j ∧ P_h h i j ≤ 1 := fun h => by
        rcases hs_pm h i with hi | hi <;> rcases hs_pm h j with hj | hj <;>
          simp only [P_h, Matrix.of_apply, hi, hj] <;> norm_num
      have hsum_0 : 0 ≤ ∑ h : Fin m, P_h h i j := Finset.sum_nonneg fun h _ => (hp_01 h).1
      have hsum_m : ∑ h : Fin m, P_h h i j ≤ (m : ℝ) := by
        calc ∑ h : Fin m, P_h h i j ≤ ∑ _ : Fin m, (1 : ℝ) :=
              Finset.sum_le_sum fun h _ => (hp_01 h).2
          _ = (m : ℝ) := by simp
      refine ⟨mul_nonneg (div_nonneg hc_nn hmR_pos.le) hsum_0, ?_⟩
      calc (c / (m : ℝ)) * ∑ h : Fin m, P_h h i j
          ≤ (c / (m : ℝ)) * (m : ℝ) :=
            mul_le_mul_of_nonneg_left hsum_m (div_nonneg hc_nn hmR_pos.le)
        _ = c := div_mul_cancel₀ c hmR_pos.ne'
        _ ≤ 1 := hc_le1
    have hs_half : (1 / 2 : ℝ) ≤ s_sp := by
      dsimp [s_sp]
      have : 0 ≤ x / (m : ℝ) := by positivity
      linarith
    intro u v w huv hvw huw
    by_cases hu0 : u = 0
    · subst hu0
      have hv0 : v ≠ 0 := huv.symm; have hw0 : w ≠ 0 := huw.symm
      rw [hP0L hv0, hP0L hw0, hPrim hw0 hv0]
      linarith [(hrim_bounds (w.pred hw0) (v.pred hv0)).1]
    · by_cases hv0 : v = 0
      · subst hv0
        have hw0 : w ≠ 0 := hvw.symm
        rw [hP0R hu0, hPrim hu0 hw0, hP0R hw0]
        linarith [(hrim_bounds (u.pred hu0) (w.pred hw0)).1]
      · by_cases hw0 : w = 0
        · subst hw0
          rw [hPrim hu0 hv0, hP0R hu0, hP0L hv0]
          linarith [(hrim_bounds (u.pred hu0) (v.pred hv0)).2]
        · rw [hPrim hu0 hv0, hPrim hu0 hw0, hPrim hw0 hv0, ← mul_add, ← Finset.sum_add_distrib]
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h _ => ?_)
            (div_nonneg hc_nn hmR_pos.le)
          rcases hs_pm h (u.pred hu0) with hu | hu <;>
            rcases hs_pm h (v.pred hv0) with hv | hv <;>
            rcases hs_pm h (w.pred hw0) with hw | hw <;>
            simp only [P_h, Matrix.of_apply, hu, hv, hw] <;> norm_num
  have hP_obj : ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
      (if i < j then ((wheelGraph m).adjMatrix ℝ) i j * P i j else 0) =
      (5 * (m : ℝ) + 1) ^ 2 / (16 * ((m : ℝ) + 1)) := by
    rw [sum_wheelGraph_edges hm]
    have hspoke : ∑ i : Fin m, P 0 i.succ = (m : ℝ) * s_sp := by
      simp [P, Fin.succ_ne_zero]
    have hrim : ∑ i : Fin m, ∑ j : Fin m,
        (if i < j then ((SimpleGraph.cycleGraph m).adjMatrix ℝ) i j * P i.succ j.succ else 0) =
        c * ((m : ℝ) - 1) := by
      classical
      let up := (Finset.univ : Finset (Fin m × Fin m)).filter fun p => p.1 < p.2
      have hlhs : (∑ i : Fin m, ∑ j : Fin m,
            if i < j then ((SimpleGraph.cycleGraph m).adjMatrix ℝ) i j * P i.succ j.succ else 0) =
          ∑ p ∈ up, ((SimpleGraph.cycleGraph m).adjMatrix ℝ) p.1 p.2 * P p.1.succ p.2.succ := by
        dsimp [up]; rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
      rw [hlhs, ← Finset.sum_filter_add_sum_filter_not up (fun p => (SimpleGraph.cycleGraph m).Adj p.1 p.2)]
      have h0 : ∑ p ∈ up.filter (fun p => ¬(SimpleGraph.cycleGraph m).Adj p.1 p.2),
          ((SimpleGraph.cycleGraph m).adjMatrix ℝ) p.1 p.2 * P p.1.succ p.2.succ = 0 :=
        Finset.sum_eq_zero fun p hp => by simp [SimpleGraph.adjMatrix_apply, (Finset.mem_filter.mp hp).2]
      rw [h0, add_zero]
      have hconst : ∀ p ∈ up.filter (fun p => (SimpleGraph.cycleGraph m).Adj p.1 p.2),
          ((SimpleGraph.cycleGraph m).adjMatrix ℝ) p.1 p.2 * P p.1.succ p.2.succ =
            (c / (m : ℝ)) * ((m : ℝ) - 1) := fun p hp => by
        obtain ⟨hp_up, hadj⟩ := Finset.mem_filter.mp hp
        have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp_up).2
        rw [SimpleGraph.adjMatrix_apply, if_pos hadj, one_mul]
        simp only [P, Matrix.of_apply, Fin.succ_ne_zero, ↓reduceDIte, Fin.pred_succ, P_h]
        rw [hedge_cut p.1 p.2 hlt hadj]
      have hcard : (up.filter (fun p => (SimpleGraph.cycleGraph m).Adj p.1 p.2)).card = m := by
        rw [← image_cycleEdgeOf hm, Finset.card_image_of_injective _ (cycleEdgeOf_injective hm),
          Finset.card_fin]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, hcard, nsmul_eq_mul]
      field_simp [hmR_pos.ne']
    rw [hspoke, hrim]
    dsimp [s_sp, c, x]
    have hm1_ne : (m : ℝ) + 1 ≠ 0 := by linarith
    have hm2_ne : (m : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
    field_simp [hmR_pos.ne', hm1_ne, hm2_ne]; ring
  have hsdp_bdd : BddAbove {v : ℝ | ∃ P : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ,
      Supplement.IsPathSDPFeasible P ∧
        v = ∑ i, ∑ j, if i < j then ((wheelGraph m).adjMatrix ℝ) i j * P i j else 0} := by
    refine (GTCP5Base.uCPDelta_bddAbove ((wheelGraph m).adjMatrix ℝ)).mono ?_
    rintro _ ⟨Q, hQ, rfl⟩
    exact ⟨Q, isPathSDPFeasible_to_cp hQ, rfl⟩
  dsimp [Supplement.uSDPDelta]
  rw [← hP_obj]
  exact le_csSup hsdp_bdd ⟨P, ⟨hPsym, hPdiag, hP_psd, hP_tri⟩, rfl⟩

private lemma uSDPDelta_le_uCPDelta {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) :
    Supplement.uSDPDelta W ≤ uCPDelta W := by
  have hne : {v : ℝ | ∃ P : Matrix (Fin n) (Fin n) ℝ, Supplement.IsPathSDPFeasible P ∧
      v = ∑ i, ∑ j, if i < j then W i j * P i j else 0}.Nonempty :=
    ⟨0, 0, ⟨Matrix.isSymm_zero, fun _ => rfl, by
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (by ext i j; simp) fun x => ?_
      simp only [smul_zero, sub_zero, star_trivial, dotProduct, Matrix.mulVec, Matrix.of_apply,
        one_mul, ← Finset.sum_mul]
      exact mul_self_nonneg _, fun _ _ _ _ _ _ => by simp⟩, by simp⟩
  refine csSup_le hne ?_
  rintro v ⟨P, hP, rfl⟩
  exact le_csSup (GTCP5Base.uCPDelta_bddAbove W) ⟨P, isPathSDPFeasible_to_cp hP, rfl⟩

private lemma uCP_ge_of_copositive_dual {n : ℕ} {W P : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsWeightMatrix W) (hPsym : P.IsSymm) (hPdiag : ∀ i, P i i = 0)
    (hPnn : ∀ i j, 0 ≤ P i j)
    (hPcop : MurtyKabadi.Reduction.Copositive (Matrix.of (fun _ _ => (1 : ℝ)) - (2 : ℝ) • P)) :
    (∑ i : Fin n, ∑ j : Fin n, if i < j then W i j * P i j else 0) ≤ Supplement.uCP W := by
  classical
  dsimp [Supplement.uCP]
  have hne : {c : ℝ | ∃ Z : Matrix (Fin n) (Fin n) ℝ,
      Supplement.IsCompletelyPositive Z ∧ (∀ i j, i < j → W i j ≤ Z i j) ∧
        c = ∑ i, ∑ j, Z i j}.Nonempty := by
    let M : ℝ := ∑ i : Fin n, ∑ j : Fin n, W i j
    have hMnn : 0 ≤ M := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hW.2.2 i j
    let Z₀ : Matrix (Fin n) (Fin n) ℝ := fun _ _ => M
    refine ⟨∑ i, ∑ j, Z₀ i j, Z₀, ⟨1, fun _ _ => Real.sqrt M, fun _ _ => Real.sqrt_nonneg _, ?_⟩,
      fun i j _ => ?_, rfl⟩
    · ext i j; simp [Z₀, Real.mul_self_sqrt hMnn]
    · dsimp [Z₀, M]
      calc W i j ≤ ∑ k : Fin n, W i k :=
            Finset.single_le_sum (fun k _ => hW.2.2 i k) (Finset.mem_univ j)
        _ ≤ ∑ r : Fin n, ∑ k : Fin n, W r k :=
            Finset.single_le_sum (fun r _ => Finset.sum_nonneg fun k _ => hW.2.2 r k)
              (Finset.mem_univ i)
  have h4le : 4 * ∑ i : Fin n, ∑ j : Fin n, (if i < j then W i j * P i j else 0) ≤
      sInf {c : ℝ | ∃ Z : Matrix (Fin n) (Fin n) ℝ,
        Supplement.IsCompletelyPositive Z ∧ (∀ i j, i < j → W i j ≤ Z i j) ∧
          c = ∑ i, ∑ j, Z i j} := by
    refine le_csInf hne ?_
    rintro c ⟨Z, ⟨t, b, hb_nn, rfl⟩, hZ_ge, rfl⟩
    have h1 : 4 * ∑ i : Fin n, ∑ j : Fin n, (if i < j then W i j * P i j else 0) ≤
        4 * ∑ i : Fin n, ∑ j : Fin n, (if i < j then (∑ ν : Fin t, b ν i * b ν j) * P i j else 0) := by
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      split_ifs with hij
      · exact mul_le_mul_of_nonneg_right (hZ_ge i j hij) (hPnn i j)
      · exact le_rfl
    have hswap_sum : (∑ i : Fin n, ∑ j : Fin n,
          if i < j then (∑ ν : Fin t, b ν i * b ν j) * P i j else 0) =
        ∑ ν : Fin t, ∑ i : Fin n, ∑ j : Fin n,
          if i < j then b ν i * b ν j * P i j else 0 := by
      have hsplit : ∀ i j : Fin n,
          (if i < j then (∑ ν : Fin t, b ν i * b ν j) * P i j else 0) =
            ∑ ν : Fin t, if i < j then b ν i * b ν j * P i j else 0 := fun i j => by
        split_ifs <;> simp [Finset.sum_mul]
      simp_rw [hsplit]
      calc (∑ i : Fin n, ∑ j : Fin n, ∑ ν : Fin t, if i < j then b ν i * b ν j * P i j else 0)
          = ∑ i : Fin n, ∑ ν : Fin t, ∑ j : Fin n, if i < j then b ν i * b ν j * P i j else 0 :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ ν : Fin t, ∑ i : Fin n, ∑ j : Fin n, if i < j then b ν i * b ν j * P i j else 0 :=
            Finset.sum_comm
    have hν_bound : ∀ ν : Fin t,
        4 * (∑ i : Fin n, ∑ j : Fin n, if i < j then b ν i * b ν j * P i j else 0) ≤
          ∑ i : Fin n, ∑ j : Fin n, b ν i * b ν j := by
      intro ν
      have hcop := hPcop (b ν) (fun i => hb_nn ν i)
      change 0 ≤ (b ν) ⬝ᵥ ((Matrix.of (fun _ _ => (1 : ℝ)) - (2 : ℝ) • P).mulVec (b ν)) at hcop
      have hall1 : (b ν) ⬝ᵥ (Matrix.of (fun _ _ => (1 : ℝ))).mulVec (b ν) =
          ∑ i : Fin n, ∑ j : Fin n, b ν i * b ν j := by
        simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, one_mul, Finset.mul_sum]
      have hP_sum : (b ν) ⬝ᵥ P.mulVec (b ν) =
          2 * ∑ i : Fin n, ∑ j : Fin n, if i < j then b ν i * b ν j * P i j else 0 := by
        let M_ν : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => b ν i * (P i j * b ν j)
        have hMs : M_ν.IsSymm := by
          ext i j; simp only [Matrix.transpose_apply, M_ν, Matrix.of_apply]
          rw [Matrix.IsSymm.ext_iff.mp hPsym i j]; ring
        have hMd : ∀ i, M_ν i i = 0 := fun i => by simp [M_ν, hPdiag i]
        have hsym := symm_upper_sum_eq M_ν hMs hMd
        have hdot : (b ν) ⬝ᵥ P.mulVec (b ν) = ∑ i : Fin n, ∑ j : Fin n, M_ν i j := by
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, M_ν, Matrix.of_apply]
        rw [hdot, ← hsym]
        congr 1; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> simp [M_ν]; ring
      rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
        hall1, hP_sum] at hcop
      linarith
    have hsum_Z : (∑ i : Fin n, ∑ j : Fin n, ∑ ν : Fin t, b ν i * b ν j) =
        ∑ ν : Fin t, ∑ i : Fin n, ∑ j : Fin n, b ν i * b ν j := by
      calc (∑ i : Fin n, ∑ j : Fin n, ∑ ν : Fin t, b ν i * b ν j)
          = ∑ i : Fin n, ∑ ν : Fin t, ∑ j : Fin n, b ν i * b ν j :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ ν : Fin t, ∑ i : Fin n, ∑ j : Fin n, b ν i * b ν j := Finset.sum_comm
    calc 4 * ∑ i : Fin n, ∑ j : Fin n, (if i < j then W i j * P i j else 0)
        ≤ 4 * ∑ i : Fin n, ∑ j : Fin n,
            (if i < j then (∑ ν : Fin t, b ν i * b ν j) * P i j else 0) := h1
      _ = ∑ ν : Fin t, 4 * ∑ i : Fin n, ∑ j : Fin n,
            if i < j then b ν i * b ν j * P i j else 0 := by rw [hswap_sum, Finset.mul_sum]
      _ ≤ ∑ ν : Fin t, ∑ i : Fin n, ∑ j : Fin n, b ν i * b ν j :=
          Finset.sum_le_sum fun ν _ => hν_bound ν
      _ = ∑ i : Fin n, ∑ j : Fin n, ∑ ν : Fin t, b ν i * b ν j := hsum_Z.symm
  linarith

private lemma uCPDelta_le_uCP {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsWeightMatrix W) :
    uCPDelta W ≤ Supplement.uCP W := by
  have hne : {v : ℝ | ∃ P : Matrix (Fin n) (Fin n) ℝ, IsPathCPFeasible P ∧
      v = ∑ i, ∑ j, if i < j then W i j * P i j else 0}.Nonempty :=
    ⟨0, 0, ⟨Matrix.isSymm_zero, fun _ => rfl, fun _ _ => le_rfl,
      fun x _ => by
        change 0 ≤ x ⬝ᵥ ((Matrix.of (fun _ _ => (1 : ℝ)) - (2 : ℝ) • 0).mulVec x)
        simp only [smul_zero, sub_zero, dotProduct, Matrix.mulVec, Matrix.of_apply, one_mul,
          ← Finset.sum_mul]
        exact mul_self_nonneg _, fun _ _ _ _ _ _ => by simp⟩, by simp⟩
  refine csSup_le hne ?_
  rintro v ⟨P, hP, rfl⟩
  exact uCP_ge_of_copositive_dual hW hP.1 hP.2.1 hP.2.2.1 hP.2.2.2.1

theorem thm_6_14 {K : Type u} [Field K] (m : ℕ) (hm : 3 ≤ m)
    (G : SimpleGraph (Fin (m + 1))) [DecidableRel G.Adj]
    (hG : Nonempty (G ≃g SparseDisc.wheel m)) :
    (((3 * m) / 2 : ℕ) : ℝ) ≤ gammaF K (by omega) (G.adjMatrix ℝ) ∧
    gammaF K (by omega) (G.adjMatrix ℝ) ≤ uCPDelta (G.adjMatrix ℝ) ∧
    uCPDelta (G.adjMatrix ℝ) = Supplement.uSDPDelta (G.adjMatrix ℝ) ∧
    (Even m →
      uCPDelta (G.adjMatrix ℝ) = 25 * (m : ℝ) / 16 ∧
      Supplement.uCP (G.adjMatrix ℝ) = 25 * (m : ℝ) / 16) ∧
    (Odd m →
      uCPDelta (G.adjMatrix ℝ) = (5 * (m : ℝ) + 1) ^ 2 / (16 * (m + 1))) := by
  obtain ⟨e⟩ := hG
  let π : Equiv.Perm (Fin (m + 1)) := e.toEquiv.trans (wheelEquiv m).symm
  have hiso : ∀ i j, G.Adj i j ↔ (wheelGraph m).Adj (π i) (π j) := fun i j => by
    have h1 : G.Adj i j ↔ (SparseDisc.wheel m).Adj (e i) (e j) := e.map_rel_iff.symm
    have h2 : (wheelGraph m).Adj (π i) (π j) ↔ (SparseDisc.wheel m).Adj (e i) (e j) := by
      dsimp [π]
      rw [wheelGraph_adj_iff_sparse, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact h1.trans h2.symm
  have hWG : IsWeightMatrix (G.adjMatrix ℝ) :=
    ⟨by ext i j; simp [SimpleGraph.adjMatrix_apply, SimpleGraph.adj_comm],
     fun i => by simp [SimpleGraph.adjMatrix_apply],
     fun i j => by simp [SimpleGraph.adjMatrix_apply]; split_ifs <;> norm_num⟩
  have hWW : IsWeightMatrix ((wheelGraph m).adjMatrix ℝ) :=
    ⟨by ext i j; simp [SimpleGraph.adjMatrix_apply, SimpleGraph.adj_comm],
     fun i => by simp [SimpleGraph.adjMatrix_apply],
     fun i j => by simp [SimpleGraph.adjMatrix_apply]; split_ifs <;> norm_num⟩
  have hperm := graph_iso_adjMatrix_congr π hiso
  rw [graph_iso_gammaF (K := K) (by omega) hWG hWW π hperm,
    graph_iso_uCPDelta hWG hWW π hperm,
    graph_iso_uSDPDelta hWG hWW π hperm,
    graph_iso_uCP hWG hWW π hperm]
  have hlow := (wheel_cut_lower hm).trans (maxCut_le_gammaF (K := K) (by omega) hWW)
  have hgam := GTCP5Base.gammaF_le_uCPDelta (K := K) (by omega) ((wheelGraph m).adjMatrix ℝ)
  have hsdp_le := uSDPDelta_le_uCPDelta ((wheelGraph m).adjMatrix ℝ)
  have hcp_le := uCPDelta_le_uCP hWW
  by_cases hev : Even m
  · have hucp_le := wheel_even_uCP_le hm
    have hsdp_ge := wheel_even_uSDPDelta_ge hm hev
    exact ⟨hlow, hgam, by linarith, fun _ => ⟨by linarith, by linarith⟩, fun hodd => absurd hev (Nat.not_even_iff_odd.mpr hodd)⟩
  · have hodd : Odd m := Nat.not_even_iff_odd.mp hev
    have hcpd_le := wheel_odd_uCPDelta_le hm hodd
    have hsdp_ge := wheel_odd_uSDPDelta_ge hm hodd
    exact ⟨hlow, hgam, by linarith, fun h => absurd h hev, fun _ => by linarith⟩

end GTCP614


theorem solution {K : Type u} [Field K] (m : ℕ) (hm : 3 ≤ m)
    (G : SimpleGraph (Fin (m + 1))) [DecidableRel G.Adj]
    (hG : Nonempty (G ≃g SparseDisc.wheel m)) :
    (((3 * m) / 2 : ℕ) : ℝ) ≤ GraphTensorCP.gammaF K (by omega) (G.adjMatrix ℝ) ∧
    GraphTensorCP.gammaF K (by omega) (G.adjMatrix ℝ) ≤
      GraphTensorCP.uCPDelta (G.adjMatrix ℝ) ∧
    GraphTensorCP.uCPDelta (G.adjMatrix ℝ) =
      GraphTensorCP.Supplement.uSDPDelta (G.adjMatrix ℝ) ∧
    (Even m →
      GraphTensorCP.uCPDelta (G.adjMatrix ℝ) = 25 * (m : ℝ) / 16 ∧
      GraphTensorCP.Supplement.uCP (G.adjMatrix ℝ) = 25 * (m : ℝ) / 16) ∧
    (Odd m →
      GraphTensorCP.uCPDelta (G.adjMatrix ℝ) = (5 * (m : ℝ) + 1) ^ 2 / (16 * (m + 1))) :=
  GTCP614.thm_6_14 m hm G hG

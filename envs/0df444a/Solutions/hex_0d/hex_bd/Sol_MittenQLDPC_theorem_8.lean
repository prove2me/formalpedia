-- Prove2me | solution 1 for MittenQLDPC.theorem_8
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T07:41:55.449938+00:00
-- url     : https://prove2.me/submissions/cc3045a6-0d3f-4cc5-92fb-3d3f07489c56

import Mathlib
import Definitions.hex_10.hex_72.Def_MittenQLDPC_GroupBounds

set_option autoImplicit false

open Matrix Kronecker

noncomputable section

open MittenQLDPC
open ZSZLPCodes

namespace P2M_0dbd7a76

variable {G : Type*} [Group G]

section Kron

variable {m n p : Type*} [DecidableEq p]

lemma matL_kron_one (A : Matrix m n (GA G)) (i : m) (j : p) (y : G) (k : n) (l : p) (g : G) :
    matL (A ⊗ₖ (1 : Matrix p p (GA G))) ((i, j), y) ((k, l), g) =
      if j = l then (A i k).coeff (y * g⁻¹) else 0 := by
  simp only [matL, kronecker_apply, one_apply, mul_ite, mul_one, mul_zero]
  split_ifs <;> simp

lemma matR_one_kron (B : Matrix m n (GA G)) (i : p) (j : m) (y : G) (k : p) (l : n) (g : G) :
    matR ((1 : Matrix p p (GA G)) ⊗ₖ B) ((i, j), y) ((k, l), g) =
      if i = k then (B j l).coeff (y⁻¹ * g) else 0 := by
  simp only [matR, kronecker_apply, one_apply, ite_mul, one_mul, zero_mul]
  split_ifs <;> simp

end Kron

lemma mem_rowSpace_iff {r c : Type*} [Fintype r] (H : Matrix r c (ZMod 2)) (v : c → ZMod 2) :
    v ∈ rowSpace H ↔ ∃ w, w ᵥ* H = v := by
  unfold rowSpace
  have : Submodule.span (ZMod 2) (Set.range H) = LinearMap.range H.vecMulLinear := by
    rw [_root_.range_vecMulLinear]; rfl
  rw [this, LinearMap.mem_range]
  rfl

lemma coeff_one_add_gOf [DecidableEq G] (g y : G) :
    (1 + gOf g).coeff y = (if 1 = y then 1 else 0) + (if g = y then 1 else 0) := by
  rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, MonoidAlgebra.one_def]
  simp [MonoidAlgebra.coeff_single, Finsupp.single_apply]

lemma sum_coset_kill [Fintype G] [DecidableEq G] (g h y : G) :
    ∑ t : G, (1 + gOf g).coeff (y * t⁻¹) *
      (if t * h⁻¹ ∈ Subgroup.zpowers g then 1 else 0) = 0 := by
  have e1 : ∀ t : G, (1 = y * t⁻¹) ↔ (t = y) := by
    intro t
    constructor <;> intro ht
    · rw [eq_mul_inv_iff_mul_eq, one_mul] at ht
      exact ht
    · rw [ht, mul_inv_cancel]
  have e2 : ∀ t : G, (g = y * t⁻¹) ↔ (t = g⁻¹ * y) := by
    intro t
    constructor <;> intro ht
    · rw [ht]; group
    · rw [ht]; group
  simp only [coeff_one_add_gOf, e1, e2, add_mul, Finset.sum_add_distrib, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hmem : g⁻¹ * y * h⁻¹ ∈ Subgroup.zpowers g ↔ y * h⁻¹ ∈ Subgroup.zpowers g := by
    rw [mul_assoc]
    exact Subgroup.mul_mem_cancel_left _ (Subgroup.inv_mem _ (Subgroup.mem_zpowers g))
  simp only [hmem]
  split_ifs <;> decide

lemma card_coset [Fintype G] (g h : G) :
    ∑ t : G, (if t * h⁻¹ ∈ Subgroup.zpowers g then 1 else 0 : ℕ) = orderOf g := by
  refine (Fintype.sum_equiv (Equiv.mulRight h⁻¹) _
    (fun s => if s ∈ Subgroup.zpowers g then 1 else 0) (fun t => rfl)).trans ?_
  rw [← Finset.card_filter, ← Fintype.card_zpowers, Fintype.card_subtype]

lemma zpowers_invariant {α : Type*} (g : G) (f : G → α) (hf : ∀ t, f (g * t) = f t) :
    ∀ k ∈ Subgroup.zpowers g, ∀ t, f (k * t) = f t := by
  intro k hk
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hk
  clear hk
  induction n using Int.induction_on with
  | zero => intro t; simp
  | succ n ih => intro t; rw [_root_.zpow_add_one, mul_assoc, ih, hf]
  | pred n ih =>
    intro t
    rw [_root_.zpow_sub_one, mul_assoc, ih]
    have := hf (g⁻¹ * t)
    rw [mul_inv_cancel_left] at this
    exact this.symm

lemma vecMul_injective_of_fullRowRank {m n : Type*} [Fintype m] [Fintype n]
    (H : Matrix m n (ZMod 2)) (hH : FullRowRank H) : Function.Injective H.vecMul := by
  rw [Matrix.vecMul_injective_iff, linearIndependent_iff_card_eq_finrank_span]
  unfold FullRowRank at hH
  rw [Matrix.rank_eq_finrank_span_row] at hH
  rw [← hH]
  rfl

lemma vecMul_matR_shift [Fintype G] {r c : Type*} [Fintype r] (B : Matrix r c (GA G)) (g : G)
    (x : r × G → ZMod 2) :
    (fun q : r × G => x (q.1, g⁻¹ * q.2)) ᵥ* matR B =
      fun q => (x ᵥ* matR B) (q.1, g⁻¹ * q.2) := by
  funext ⟨l', t⟩
  simp only [vecMul, dotProduct, Fintype.sum_prod_type, matR]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  refine Fintype.sum_equiv (Equiv.mulLeft g⁻¹) _ _ (fun y => ?_)
  simp only [Equiv.coe_mulLeft]
  congr 2
  group

lemma counting [Fintype G] [DecidableEq G] {r c : ℕ} (B : Matrix (Fin r) (Fin c) (GA G)) (g : G)
    (hrc : r < c) (hB : FullRowRank (matR B)) :
    ∃ (β : Fin c) (h : G), ∀ x : Fin r × G → ZMod 2,
      x ᵥ* matR B ≠ fun q => if q.1 = β ∧ q.2 * h⁻¹ ∈ Subgroup.zpowers g then 1 else 0 := by
  by_contra hcon
  push Not at hcon
  choose X hX using hcon
  set T := matR B with hT
  have hinj : Function.Injective T.vecMul := vecMul_injective_of_fullRowRank T hB
  -- each preimage is invariant under left multiplication by `g`
  have hXg : ∀ β h l t, X β h (l, g⁻¹ * t) = X β h (l, t) := by
    intro β h
    have h1 : (fun q : Fin r × G => X β h (q.1, g⁻¹ * q.2)) ᵥ* T = X β h ᵥ* T := by
      rw [hT, vecMul_matR_shift, ← hT, hX β h]
      funext ⟨l, t⟩
      have hmem : g⁻¹ * t * h⁻¹ ∈ Subgroup.zpowers g ↔ t * h⁻¹ ∈ Subgroup.zpowers g := by
        rw [mul_assoc]
        exact Subgroup.mul_mem_cancel_left _ (Subgroup.inv_mem _ (Subgroup.mem_zpowers g))
      simp only [hmem]
    have h2 := hinj h1
    intro l t
    exact congrFun h2 (l, t)
  have hXH : ∀ β h l, ∀ k ∈ Subgroup.zpowers g, ∀ t, X β h (l, k * t) = X β h (l, t) := by
    intro β h l
    apply zpowers_invariant g (fun t => X β h (l, t))
    intro t
    have := hXg β h l (g * t)
    rw [inv_mul_cancel_left] at this
    exact this.symm
  -- right cosets of `⟨g⟩`
  let Q := Quotient (QuotientGroup.rightRel (Subgroup.zpowers g))
  have : Fintype Q := Fintype.ofFinite Q
  let F : Fin c × Q → (Fin r × G → ZMod 2) := fun p => X p.1 p.2.out
  let ρ : (Fin c × G → ZMod 2) →ₗ[ZMod 2] (Fin c × Q → ZMod 2) :=
    LinearMap.funLeft (ZMod 2) (ZMod 2) (fun p : Fin c × Q => (p.1, p.2.out))
  have hrel : ∀ q q' : Q, q'.out * q.out⁻¹ ∈ Subgroup.zpowers g ↔ q' = q := by
    intro q q'
    rw [eq_comm, ← Quotient.out_equiv_out]
    exact QuotientGroup.rightRel_apply.symm
  have hρF : ∀ p, ρ (T.vecMulLinear (F p)) = Pi.single p 1 := by
    intro p
    funext p'
    simp only [ρ, F, LinearMap.funLeft_apply, Matrix.vecMulLinear_apply, hX, hrel]
    rw [Pi.single_apply]
    simp [Prod.ext_iff]
  have hli : LinearIndependent (ZMod 2) F := by
    apply LinearIndependent.of_comp (ρ ∘ₗ T.vecMulLinear)
    have : (ρ ∘ₗ T.vecMulLinear) ∘ F = ⇑(Pi.basisFun (ZMod 2) (Fin c × Q)) := by
      funext p
      rw [Function.comp_apply, LinearMap.comp_apply, hρF p, Pi.basisFun_apply]
    rw [this]
    exact (Pi.basisFun (ZMod 2) (Fin c × Q)).linearIndependent
  -- the preimages are constant on right cosets, i.e. lie in the range of `lift`
  let lift : (Fin r × Q → ZMod 2) →ₗ[ZMod 2] (Fin r × G → ZMod 2) :=
    LinearMap.funLeft (ZMod 2) (ZMod 2)
      (fun q : Fin r × G => (q.1, (Quotient.mk (QuotientGroup.rightRel (Subgroup.zpowers g)) q.2 : Q)))
  have hF_mem : ∀ p, F p ∈ LinearMap.range lift := by
    intro p
    refine ⟨fun q => F p (q.1, q.2.out), ?_⟩
    funext ⟨l, y⟩
    simp only [lift, LinearMap.funLeft_apply]
    have hr := Quotient.mk_out (s := QuotientGroup.rightRel (Subgroup.zpowers g)) y
    rw [QuotientGroup.rightRel_apply] at hr
    have := hXH p.1 p.2.out l _ (Subgroup.inv_mem _ hr) y
    simp only [_root_.mul_inv_rev, inv_inv, inv_mul_cancel_right] at this
    exact this
  let F' : Fin c × Q → LinearMap.range lift := fun p => ⟨F p, hF_mem p⟩
  have hli' : LinearIndependent (ZMod 2) F' := by
    apply LinearIndependent.of_comp (LinearMap.range lift).subtype
    exact hli
  have h1 := hli'.fintype_card_le_finrank
  have h2 := LinearMap.finrank_range_le lift
  rw [Module.finrank_fintype_fun_eq_card] at h2
  simp only [Fintype.card_prod, Fintype.card_fin] at h1 h2
  have hQ : 0 < Fintype.card Q := Fintype.card_pos_iff.mpr ⟨Quotient.mk _ 1⟩
  have hcr : c ≤ r := Nat.le_of_mul_le_mul_right (h1.trans h2) hQ
  omega

end P2M_0dbd7a76

theorem solution {G : Type*} [Group G] [Fintype G] [DecidableEq G] {nₐ : ℕ} (A : Matrix (Fin 1) (Fin nₐ) (GA G)) (j : Fin nₐ) (g : G)
    (hA : A 0 j = 1 + gOf g) :
    (∃ u : Fin nₐ × G → ZMod 2, u ≠ 0 ∧ matL A *ᵥ u = 0 ∧ hammingNorm u = orderOf g) ∧
    dL A ≤ (orderOf g : ℕ∞) ∧
    ∀ {r₂ c₂ : ℕ} (B : Matrix (Fin r₂) (Fin c₂) (GA G)), 1 < nₐ → r₂ < c₂ →
      FullRowRank (matL A) → FullRowRank (matR B) → lpD A B ≤ (orderOf g : ℕ∞) := by
  -- Part 1: the codeword `(1 + g + ⋯ + g^{ord g - 1}) e_j`
  let u : Fin nₐ × G → ZMod 2 := fun q => if q.1 = j ∧ q.2 ∈ Subgroup.zpowers g then 1 else 0
  have hu0 : u ≠ 0 := by
    intro hu
    have := congrFun hu (j, 1)
    simp [u] at this
  have hu1 : matL A *ᵥ u = 0 := by
    funext ⟨i, y⟩
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    have key := P2M_0dbd7a76.sum_coset_kill g 1 y
    simp only [inv_one, mul_one] at key
    simp only [mulVec, dotProduct, Fintype.sum_prod_type, matL, u, Pi.zero_apply, ite_and,
      mul_ite, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    rw [hA]
    simp only [mul_ite, mul_one, mul_zero] at key ⊢
    exact key
  have hu2 : hammingNorm u = orderOf g := by
    have key := P2M_0dbd7a76.card_coset g 1
    simp only [inv_one, mul_one] at key
    unfold hammingNorm
    rw [Finset.card_filter, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single j]
    · rw [← key]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      by_cases hy : y ∈ Subgroup.zpowers g <;> simp [u, hy]
    · intro x _ hx
      simp [u, hx]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  refine ⟨⟨u, hu0, hu1, hu2⟩, ?_, ?_⟩
  · unfold dL codeDistance
    exact iInf_le_of_le u (iInf_le_of_le hu1 (iInf_le_of_le hu0 (le_of_eq (by rw [hu2]))))
  · intro r₂ c₂ B _ hrc _ hB
    obtain ⟨β, h, hβ⟩ := P2M_0dbd7a76.counting B g hrc hB
    let z : LPQubit (Fin 1) (Fin nₐ) (Fin r₂) (Fin c₂) G → ZMod 2 :=
      Sum.elim (fun q => if q.1.1 = j ∧ q.1.2 = β ∧ q.2 * h⁻¹ ∈ Subgroup.zpowers g then 1 else 0) 0
    have hX : lpHX A B *ᵥ z = 0 := by
      unfold lpHX
      rw [fromCols_mulVec]
      have hzr : z ∘ Sum.inr = 0 := by
        funext q
        simp [z]
      rw [hzr, mulVec_zero, add_zero]
      funext ⟨⟨i, l⟩, y⟩
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      have key := P2M_0dbd7a76.sum_coset_kill g h y
      simp only [mulVec, dotProduct, Fintype.sum_prod_type, P2M_0dbd7a76.matL_kron_one, z,
        Function.comp_apply, Sum.elim_inl, ite_and, ite_mul, mul_ite, zero_mul, mul_zero]
      simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ,
        if_true, Pi.zero_apply]
      by_cases hl : l = β
      · subst hl
        simp only [if_true, mul_one]
        rw [hA]
        simp only [mul_ite, mul_one, mul_zero] at key
        exact key
      · simp [hl]
    have hnot : z ∉ rowSpace (lpHZ A B) := by
      intro hmem
      rw [P2M_0dbd7a76.mem_rowSpace_iff] at hmem
      obtain ⟨w, hw⟩ := hmem
      apply hβ (fun q => w ((j, q.1), q.2))
      funext ⟨l', t⟩
      have := congrFun hw (Sum.inl ((j, l'), t))
      unfold lpHZ at this
      rw [vecMul_fromCols] at this
      simp only [Sum.elim_inl, vecMul, dotProduct, Fintype.sum_prod_type,
        P2M_0dbd7a76.matR_one_kron, mul_ite, mul_zero, Finset.sum_ite_irrel,
        Finset.sum_const_zero, z] at this
      simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, true_and] at this
      simp only [vecMul, dotProduct, Fintype.sum_prod_type, matR]
      exact this
    have hham : hammingNorm z = orderOf g := by
      unfold hammingNorm
      rw [Finset.card_filter, Fintype.sum_sum_type]
      have hr : (∑ a₂ : (Fin 1 × Fin r₂) × G, if z (Sum.inr a₂) ≠ 0 then 1 else 0) = 0 := by
        simp [z]
      rw [hr, add_zero, Fintype.sum_prod_type, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single j]
      · rw [Finset.sum_eq_single β]
        · rw [← P2M_0dbd7a76.card_coset g h]
          refine Finset.sum_congr rfl (fun t _ => ?_)
          by_cases ht : t * h⁻¹ ∈ Subgroup.zpowers g <;> simp [z, ht]
        · intro l _ hl
          simp [z, hl]
        · intro hb
          exact absurd (Finset.mem_univ β) hb
      · intro k _ hk
        simp [z, hk]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    unfold lpD cssDistance
    refine le_trans (min_le_right _ _) ?_
    unfold zDistance
    refine le_trans (iInf₂_le z ⟨hX, hnot⟩) ?_
    rw [hham]

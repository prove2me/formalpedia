-- Prove2me | solution 1 for AdvFTQC.CodeSwitching.lemma_5_10
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T02:07:05.310589+00:00
-- url     : https://prove2.me/submissions/e3bc7030-3bb4-4257-95b9-b6b271727b08

import Mathlib
import Definitions.hex_27.hex_3d.Def_AdvFTQC_CodeSwitching_DualEncoding

open scoped BigOperators Matrix
open AdvFTQC.CodeSwitching
set_option linter.unusedSectionVars false

namespace M108

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

lemma dual_eq_comap {V : Type} [Fintype V] [DecidableEq V] (C : Submodule F (V → F)) :
    dual C = (C.dualAnnihilator).comap (dotProductEquiv F V).toLinearMap := by
  ext x
  simp only [Submodule.mem_comap, Submodule.mem_dualAnnihilator]
  rfl

lemma finrank_dual' {V : Type} [Fintype V] [DecidableEq V] (C : Submodule F (V → F)) :
    Module.finrank F (dual C) + Module.finrank F C = Fintype.card V := by
  rw [dual_eq_comap, Submodule.comap_equiv_eq_map_symm, LinearEquiv.finrank_map_eq, add_comm,
    Subspace.finrank_add_finrank_dualAnnihilator_eq, Module.finrank_fintype_fun_eq_card]

lemma dual_dual' {V : Type} [Fintype V] [DecidableEq V] (C : Submodule F (V → F)) :
    dual (dual C) = C := by
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · intro c hc x hx
    rw [dotProduct_comm]; exact hx c hc
  · have h1 := finrank_dual' C
    have h2 := finrank_dual' (dual C)
    omega

def elimL (K K' : Type) : (K → F) →ₗ[F] (K ⊕ K' → F) where
  toFun x := Sum.elim x 0
  map_add' x y := by funext s; cases s <;> simp
  map_smul' c x := by funext s; cases s <;> simp

section Enc
variable {V K K' : Type} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K]
  [Fintype K'] [DecidableEq K']

lemma enc_mem_CZ {D : EncodedCode F V K K'} (h : D.IsCSSEncoding) (x : K → F) :
    D.enc (Sum.elim x 0) ∈ D.CZ := by
  have hm : D.encQ (Sum.elim x 0) ∈ (D.CZ.map D.stab.mkQ : Set _) := by
    rw [← h.2.2.1]; exact ⟨x, rfl⟩
  obtain ⟨z, hz, hzq⟩ := hm
  simp only [EncodedCode.encQ, LinearMap.comp_apply, Submodule.mkQ_apply] at hzq
  rw [Submodule.Quotient.eq] at hzq
  have hs : z - D.enc (Sum.elim x 0) ∈ D.CZ := (inf_le_left : D.stab ≤ D.CZ) hzq
  have := D.CZ.sub_mem hz hs
  simpa using this

lemma CZ_decomp {D : EncodedCode F V K K'} (h : D.IsCSSEncoding) {z : V → F} (hz : z ∈ D.CZ) :
    ∃ y : K → F, z - D.enc (Sum.elim y 0) ∈ D.stab := by
  have hm : D.stab.mkQ z ∈ (D.CZ.map D.stab.mkQ : Set _) := ⟨z, hz, rfl⟩
  rw [← h.2.2.1] at hm
  obtain ⟨y, hy⟩ := hm
  refine ⟨y, ?_⟩
  simp only [EncodedCode.encQ, LinearMap.comp_apply, Submodule.mkQ_apply] at hy
  rw [Submodule.Quotient.eq] at hy
  have := D.stab.neg_mem hy
  simpa using this

lemma stab_dot {D : EncodedCode F V K K'} {s w : V → F} (hs : s ∈ D.stab) (hw : w ∈ D.CX) :
    s ⬝ᵥ w = 0 := hs.2 w hw

end Enc

lemma dot_mul_assoc' {V : Type} [Fintype V] (a b w : V → F) : (a * b) ⬝ᵥ w = a ⬝ᵥ (b * w) := by
  simp [dotProduct, mul_assoc]

lemma dot_mul_comm' {V : Type} [Fintype V] (a b w : V → F) : (a * b) ⬝ᵥ w = b ⬝ᵥ (a * w) := by
  simp only [dotProduct, Pi.mul_apply]
  exact Finset.sum_congr rfl fun _ _ => by ring

section Tensor
variable {ι : Type} [Fintype ι] [DecidableEq ι] {W : ι → Type} [∀ i, Fintype (W i)]

lemma tensor_mul_mem {A B C : ∀ i, Submodule F (W i → F)}
    (h : ∀ i, ∀ a ∈ A i, ∀ b ∈ B i, a * b ∈ C i) {f g : (∀ i, W i) → F}
    (hf : f ∈ tensorCode A) (hg : g ∈ tensorCode B) : f * g ∈ tensorCode C := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨c, hc, rfl⟩ := hf
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨d, hd, rfl⟩ := hg
      apply Submodule.subset_span
      refine ⟨fun i => c i * d i, fun i => h i _ (hc i) _ (hd i), ?_⟩
      funext v; simp [Finset.prod_mul_distrib]
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
    | smul r x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hx
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hx

lemma mem_dual_tensor {A : ∀ i, Submodule F (W i → F)} {x : (∀ i, W i) → F}
    (h : ∀ c : ∀ i, W i → F, (∀ i, c i ∈ A i) → x ⬝ᵥ (fun v => ∏ i, c i (v i)) = 0) :
    x ∈ dual (tensorCode A) := by
  intro w hw
  induction hw using Submodule.span_induction with
  | mem w hw => obtain ⟨c, hc, rfl⟩ := hw; exact h c hc
  | zero => simp
  | add x y _ _ hx hy => rw [dotProduct_add, hx, hy, add_zero]
  | smul r x _ hx => rw [dotProduct_smul, hx, smul_zero]

lemma pure_mem {A : ∀ i, Submodule F (W i → F)} (c : ∀ i, W i → F) (hc : ∀ i, c i ∈ A i) :
    tensorVec c ∈ tensorCode A := Submodule.subset_span ⟨c, hc, rfl⟩

lemma tv_dot (a b : ∀ i, W i → F) : tensorVec a ⬝ᵥ tensorVec b = ∏ i, a i ⬝ᵥ b i := by
  simp only [dotProduct, tensorVec, ← Finset.prod_mul_distrib]
  rw [Fintype.prod_sum]

lemma tv_mul (a b : ∀ i, W i → F) : tensorVec a * tensorVec b = tensorVec (fun i => a i * b i) := by
  funext v; simp [tensorVec, Finset.prod_mul_distrib]

variable [∀ i, DecidableEq (W i)]

lemma single_eq_tv (α : ∀ i, W i) :
    (Pi.single α (1 : F) : (∀ i, W i) → F) = tensorVec (fun i => (Pi.single (α i) (1 : F) : W i → F)) := by
  funext v
  simp only [tensorVec, Pi.single_apply]
  rw [Finset.prod_ite_zero]
  simp [funext_iff]

end Tensor


section Dual
variable {V K K' : Type} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K]
  [Fintype K'] [DecidableEq K']

lemma enc_mem_A {D : EncodedCode F V K K'} (h : D.IsCSSEncoding) (x : K ⊕ K' → F) :
    D.enc x ∈ D.CZ ⊔ dual D.CX := by
  have hm : D.encQ x ∈ ((D.CZ ⊔ dual D.CX).map D.stab.mkQ : Set _) := by
    rw [← h.2.1]; exact ⟨x, rfl⟩
  obtain ⟨z, hz, hzq⟩ := hm
  simp only [EncodedCode.encQ, LinearMap.comp_apply, Submodule.mkQ_apply] at hzq
  rw [Submodule.Quotient.eq] at hzq
  have hs : z - D.enc x ∈ D.CZ ⊔ dual D.CX :=
    le_sup_of_le_left (inf_le_left : D.stab ≤ D.CZ) hzq
  have := Submodule.sub_mem _ hz hs
  simpa using this

lemma A_decomp {D : EncodedCode F V K K'} (h : D.IsCSSEncoding) {z : V → F}
    (hz : z ∈ D.CZ ⊔ dual D.CX) : ∃ y, z - D.enc y ∈ D.stab := by
  have hm : D.stab.mkQ z ∈ ((D.CZ ⊔ dual D.CX).map D.stab.mkQ) := ⟨z, hz, rfl⟩
  rw [← h.2.1] at hm
  obtain ⟨y, hy⟩ := hm
  refine ⟨y, ?_⟩
  simp only [EncodedCode.encQ, LinearMap.comp_apply, Submodule.mkQ_apply] at hy
  rw [Submodule.Quotient.eq] at hy
  have := D.stab.neg_mem hy
  simpa using this

lemma enc_inr_mem {D : EncodedCode F V K K'} (h : D.IsCSSEncoding) (y : K' → F) :
    D.enc (Sum.elim 0 y) ∈ dual D.CX := by
  have hm : D.encQ (Sum.elim 0 y) ∈ ((dual D.CX).map D.stab.mkQ : Set _) := by
    rw [← h.2.2.2]; exact ⟨y, rfl⟩
  obtain ⟨z, hz, hzq⟩ := hm
  simp only [EncodedCode.encQ, LinearMap.comp_apply, Submodule.mkQ_apply] at hzq
  rw [Submodule.Quotient.eq] at hzq
  have hs : z - D.enc (Sum.elim 0 y) ∈ dual D.CX := (inf_le_right : D.stab ≤ dual D.CX) hzq
  have := Submodule.sub_mem _ hz hs
  simpa using this

lemma inr_decomp {D : EncodedCode F V K K'} (h : D.IsCSSEncoding) {z : V → F}
    (hz : z ∈ dual D.CX) : ∃ y : K' → F, z - D.enc (Sum.elim 0 y) ∈ D.stab := by
  have hm : D.stab.mkQ z ∈ ((dual D.CX).map D.stab.mkQ : Set _) := ⟨z, hz, rfl⟩
  rw [← h.2.2.2] at hm
  obtain ⟨y, hy⟩ := hm
  refine ⟨y, ?_⟩
  simp only [EncodedCode.encQ, LinearMap.comp_apply, Submodule.mkQ_apply] at hy
  rw [Submodule.Quotient.eq] at hy
  have := D.stab.neg_mem hy
  simpa using this

/-- an element orthogonal to the encoding and the stabilizer lies in `C_X ∩ C_Z^⊥`. -/
lemma orth_mem {D : EncodedCode F V K K'} (h : D.IsCSSEncoding) {d : V → F}
    (h1 : ∀ y, d ⬝ᵥ D.enc y = 0) (h2 : ∀ s ∈ D.stab, d ⬝ᵥ s = 0) :
    d ∈ D.CX ⊓ dual D.CZ := by
  have key : ∀ c ∈ D.CZ ⊔ dual D.CX, d ⬝ᵥ c = 0 := by
    intro c hc
    obtain ⟨y, hy⟩ := A_decomp h hc
    have : c = D.enc y + (c - D.enc y) := by abel
    rw [this, dotProduct_add, h1, h2 _ hy, add_zero]
  refine ⟨?_, ?_⟩
  · rw [← dual_dual' D.CX]
    intro t ht
    exact key t (le_sup_right (a := D.CZ) ht)
  · intro c hc
    exact key c (le_sup_left (b := dual D.CX) hc)

lemma perp_stab {D : EncodedCode F V K K'} {b : V → F} (hb : b ∈ D.CX ⊔ dual D.CZ)
    {s : V → F} (hs : s ∈ D.stab) : b ⬝ᵥ s = 0 := by
  obtain ⟨b1, hb1, b2, hb2, rfl⟩ := Submodule.mem_sup.mp hb
  rw [add_dotProduct, dotProduct_comm b1, hs.2 b1 hb1, hb2 s hs.1, add_zero]

/-- The pairing map `Φ(b)_κ = Enc(e_κ) · b`. -/
def Phi (D : EncodedCode F V K K') : (V → F) →ₗ[F] (K ⊕ K' → F) where
  toFun b κ := D.enc (fun j => if κ = j then 1 else 0) ⬝ᵥ b
  map_add' a b := by funext κ; simp [dotProduct_add]
  map_smul' c a := by funext κ; simp [dotProduct_smul]

lemma enc_dot_eq (D : EncodedCode F V K K') (x : K ⊕ K' → F) (b : V → F) :
    D.enc x ⬝ᵥ b = x ⬝ᵥ Phi D b := by
  conv_lhs => rw [pi_eq_sum_univ x]
  rw [map_sum, sum_dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_dotProduct, smul_eq_mul]
  rfl

lemma exists_dual (D : EncodedCode F V K K') (h : D.IsCSSEncoding) :
    ∃ D' : EncodedCode F V K K', IsDualEncoding D D' := by
  set B : Submodule F (V → F) := dual D.stab with hBdef
  have hsurj : LinearMap.range ((Phi D).domRestrict B) = ⊤ := by
    rw [LinearMap.range_domRestrict]
    apply Submodule.eq_top_of_finrank_eq
    have h1 := finrank_dual' (B.map (Phi D))
    have h0 : dual (B.map (Phi D)) = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      have hx' : ∀ b ∈ B, D.enc x ⬝ᵥ b = 0 := fun b hb => by
        rw [enc_dot_eq]; exact hx _ ⟨b, hb, rfl⟩
      have hS : D.enc x ∈ D.stab := by
        rw [← dual_dual' D.stab]; exact hx'
      have : D.encQ x = D.encQ 0 := by
        simp only [EncodedCode.encQ, LinearMap.comp_apply, Submodule.mkQ_apply, map_zero]
        exact (Submodule.Quotient.mk_eq_zero _).mpr hS
      exact (Submodule.mem_bot F).mpr (h.1 this)
    rw [h0, finrank_bot] at h1
    rw [Module.finrank_fintype_fun_eq_card]; omega
  obtain ⟨g, hg⟩ := LinearMap.exists_rightInverse_of_surjective _ hsurj
  let enc' : ((K ⊕ K') → F) →ₗ[F] (V → F) := B.subtype ∘ₗ g
  have hPhi : ∀ v, Phi D (enc' v) = v := fun v => by
    have := congrArg (fun f => f v) hg
    simpa [enc'] using this
  have hB : ∀ v, enc' v ∈ B := fun v => (g v).2
  let D' : EncodedCode F V K K' := ⟨⟨D.CZ, D.CX⟩, enc'⟩
  have hpair : ∀ x x', D.enc x ⬝ᵥ enc' x' = x ⬝ᵥ x' := fun x x' => by
    rw [enc_dot_eq, hPhi]
  have hstab' : D'.stab = D.CX ⊓ dual D.CZ := rfl
  -- enc'(x,0) ∈ C_X, enc'(0,y) ∈ C_Z^⊥
  have hin1 : ∀ x : K → F, enc' (Sum.elim x 0) ∈ D.CX := fun x => by
    rw [← dual_dual' D.CX]
    intro t ht
    obtain ⟨y, hy⟩ := inr_decomp h ht
    have : t = D.enc (Sum.elim 0 y) + (t - D.enc (Sum.elim 0 y)) := by abel
    rw [this, dotProduct_add, dotProduct_comm (enc' _) (D.enc _), hpair, hB _ _ hy,
      sumElim_dotProduct_sumElim]
    simp
  have hin2 : ∀ y : K' → F, enc' (Sum.elim 0 y) ∈ dual D.CZ := fun y => by
    intro c hc
    obtain ⟨x, hx⟩ := CZ_decomp h hc
    have : c = D.enc (Sum.elim x 0) + (c - D.enc (Sum.elim x 0)) := by abel
    rw [this, dotProduct_add, dotProduct_comm (enc' _) (D.enc _), hpair, hB _ _ hx,
      sumElim_dotProduct_sumElim]
    simp
  have hsplit : ∀ v : K ⊕ K' → F, v = Sum.elim (v ∘ Sum.inl) (0 : K' → F) + Sum.elim (0 : K → F) (v ∘ Sum.inr) :=
    fun v => by funext κ; cases κ <;> simp
  have hinA : ∀ v, enc' v ∈ D.CX ⊔ dual D.CZ := fun v => by
    rw [hsplit v, map_add]
    exact Submodule.add_mem_sup (hin1 _) (hin2 _)
  -- the defect `b - enc'(Φ b)` lies in the dual stabilizer
  have hdef : ∀ b ∈ D.CX ⊔ dual D.CZ, b - enc' (Phi D b) ∈ D.CX ⊓ dual D.CZ := by
    intro b hb
    apply orth_mem h
    · intro y
      rw [dotProduct_comm, enc_dot_eq, map_sub, hPhi, sub_self, dotProduct_zero]
    · intro s hs
      rw [sub_dotProduct, perp_stab hb hs, perp_stab (hinA _) hs, sub_self]
  have hQ : ∀ b v, b - enc' v ∈ D'.stab → D'.stab.mkQ b = D'.encQ v := fun b v hbv => by
    simp only [EncodedCode.encQ, LinearMap.comp_apply, Submodule.mkQ_apply]
    exact (Submodule.Quotient.eq _).mpr hbv
  have hmk : ∀ v, D'.stab.mkQ (enc' v) = D'.encQ v := fun v => rfl
  have e_inl : ∀ k : K, (fun j : K ⊕ K' => if Sum.inl k = j then (1:F) else 0) =
      Sum.elim (fun j => if k = j then 1 else 0) (0 : K' → F) := fun k => by
    funext j; cases j <;> simp
  have e_inr : ∀ k : K', (fun j : K ⊕ K' => if Sum.inr k = j then (1:F) else 0) =
      Sum.elim (0 : K → F) (fun j => if k = j then 1 else 0) := fun k => by
    funext j; cases j <;> simp
  refine ⟨D', h, rfl, ⟨?_, ?_, ?_, ?_⟩, hpair⟩
  · -- injective
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x' hx'
    rw [LinearMap.mem_ker] at hx'
    simp only [EncodedCode.encQ, LinearMap.comp_apply, Submodule.mkQ_apply] at hx'
    rw [Submodule.Quotient.mk_eq_zero] at hx'
    rw [Submodule.mem_bot]
    funext κ
    have h1 := hpair (fun j => if κ = j then 1 else 0) x'
    have h2 := perp_stab (D := D') (enc_mem_A h (fun j => if κ = j then 1 else 0)) hx'
    rw [h2] at h1
    simpa [dotProduct] using h1.symm
  · ext q
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨enc' v, hinA v, hmk v⟩
    · rintro ⟨b, hb, rfl⟩
      exact ⟨Phi D b, (hQ b _ (hdef b hb)).symm⟩
  · ext q
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨_, hin1 x, hmk _⟩
    · rintro ⟨b, hb, rfl⟩
      have hb' : b ∈ D.CX ⊔ dual D.CZ := le_sup_left (b := dual D.CZ) hb
      have hz : Phi D b = Sum.elim (Phi D b ∘ Sum.inl) (0 : K' → F) := by
        funext κ
        cases κ with
        | inl k => rfl
        | inr k =>
          simp only [Phi, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inr, Pi.zero_apply]
          rw [e_inr]
          exact enc_inr_mem h _ b hb
      refine ⟨Phi D b ∘ Sum.inl, ?_⟩
      show D'.encQ _ = _
      rw [← hz]
      exact (hQ b _ (hdef b hb')).symm
  · ext q
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨_, hin2 x, hmk _⟩
    · rintro ⟨b, hb, rfl⟩
      have hb' : b ∈ D.CX ⊔ dual D.CZ := le_sup_right (a := D.CX) hb
      have hz : Phi D b = Sum.elim (0 : K → F) (Phi D b ∘ Sum.inr) := by
        funext κ
        cases κ with
        | inr k => rfl
        | inl k =>
          simp only [Phi, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inl, Pi.zero_apply]
          rw [e_inl, dotProduct_comm]
          exact hb _ (enc_mem_CZ h _)
      refine ⟨Phi D b ∘ Sum.inr, ?_⟩
      show D'.encQ _ = _
      rw [← hz]
      exact (hQ b _ (hdef b hb')).symm

end Dual

section Dual2
variable {V K K' : Type} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K]
  [Fintype K'] [DecidableEq K']

lemma dual_unique {D D' D'' : EncodedCode F V K K'} (h1 : IsDualEncoding D D')
    (h2 : IsDualEncoding D D'') : D'.Same D'' := by
  have hX1 : D'.CX = D.CZ := congrArg CSSCode.CX h1.2.1
  have hZ1 : D'.CZ = D.CX := congrArg CSSCode.CZ h1.2.1
  have hX2 : D''.CX = D.CZ := congrArg CSSCode.CX h2.2.1
  have hZ2 : D''.CZ = D.CX := congrArg CSSCode.CZ h2.2.1
  refine ⟨hX1.trans hX2.symm, hZ1.trans hZ2.symm, fun x => ?_⟩
  have hA1 := enc_mem_A h1.2.2.1 x
  have hA2 := enc_mem_A h2.2.2.1 x
  rw [hX1, hZ1] at hA1
  rw [hX2, hZ2] at hA2
  have hst : D'.stab = D.CX ⊓ dual D.CZ := by
    simp only [EncodedCode.stab, hX1, hZ1]
  rw [hst]
  apply orth_mem h1.1
  · intro y
    rw [dotProduct_comm, dotProduct_sub, h1.2.2.2, h2.2.2.2, sub_self]
  · intro s hs
    rw [sub_dotProduct, perp_stab hA1 hs, perp_stab hA2 hs, sub_self]

end Dual2

section Prod2
variable {ι : Type} [Fintype ι] [DecidableEq ι] {W Kᵢ : ι → Type} [∀ i, Fintype (W i)]
  [∀ i, DecidableEq (W i)] [∀ i, Fintype (Kᵢ i)] [∀ i, DecidableEq (Kᵢ i)]
  {K' : Type} [Fintype K'] [DecidableEq K']

lemma dual_antitone {V : Type} [Fintype V] {A B : Submodule F (V → F)} (h : A ≤ B) :
    dual B ≤ dual A := fun x hx c hc => hx c (h hc)

lemma prod_dual (Ci : ∀ i, EncodedCode F (W i) (Kᵢ i) Empty)
    (D : EncodedCode F (∀ i, W i) (∀ i, Kᵢ i) K') (hP : IsProductEncoding Ci D)
    (Cip : ∀ i, EncodedCode F (W i) (Kᵢ i) Empty) (Dp : EncodedCode F (∀ i, W i) (∀ i, Kᵢ i) K')
    (hCi : ∀ i, IsDualEncoding (Ci i) (Cip i)) (hD : IsDualEncoding D Dp) :
    IsProductEncoding Cip Dp := by
  have hXi : ∀ i, (Cip i).CX = (Ci i).CZ := fun i => congrArg CSSCode.CX (hCi i).2.1
  have hZi : ∀ i, (Cip i).CZ = (Ci i).CX := fun i => congrArg CSSCode.CZ (hCi i).2.1
  have hXp : Dp.CX = D.CZ := congrArg CSSCode.CX hD.2.1
  have hZp : Dp.CZ = D.CX := congrArg CSSCode.CZ hD.2.1
  have hDZ : D.CZ = tensorCode (fun i => (Ci i).CZ) := congrArg CSSCode.CZ hP.2.1
  have hDX : D.CX = tensorCode (fun i => (Ci i).CX) := congrArg CSSCode.CX hP.2.1
  refine ⟨fun i => ⟨?_, (hCi i).2.2.1⟩, ?_, hD.2.2.1, fun x => ?_⟩
  · show dual (Cip i).CX ≤ (Cip i).CZ
    rw [hXi, hZi, ← dual_dual' (Ci i).CX]
    exact dual_antitone (hP.1 i).1
  · rw [hD.2.1]
    show (⟨D.CZ, D.CX⟩ : CSSCode F _) = ⟨tensorCode _, tensorCode _⟩
    rw [hDZ, hDX]
    simp only [hXi, hZi]
  · set d := Dp.enc (Sum.elim (tensorVec x) 0) -
      tensorVec (fun i => (Cip i).enc (Sum.elim (x i) 0)) with hd
    have hdX : d ∈ D.CX := by
      refine Submodule.sub_mem _ ?_ ?_
      · rw [← hZp]; exact enc_mem_CZ hD.2.2.1 _
      · rw [hDX]; exact pure_mem _ fun i => by rw [← hZi]; exact enc_mem_CZ (hCi i).2.2.1 _
    have hst : Dp.stab = D.CX ⊓ dual D.CZ := by
      simp only [EncodedCode.stab, hXp, hZp]
    rw [hst]
    refine ⟨hdX, ?_⟩
    have hdS : ∀ s ∈ D.stab, d ⬝ᵥ s = 0 := fun s hs => by
      rw [dotProduct_comm]; exact hs.2 d hdX
    -- d is orthogonal to the encoded logical vectors
    have hdE : ∀ y : (∀ i, Kᵢ i) → F, d ⬝ᵥ D.enc (Sum.elim y 0) = 0 := by
      let L : ((∀ i, Kᵢ i) → F) →ₗ[F] F :=
        (dotProductEquiv F _ d) ∘ₗ D.enc ∘ₗ elimL _ _
      have hL : ∀ y, L y = d ⬝ᵥ D.enc (Sum.elim y 0) := fun y => rfl
      have hL0 : L = 0 := by
        refine (Pi.basisFun F _).ext fun α => ?_
        rw [hL, Pi.basisFun_apply, single_eq_tv α]
        generalize (fun i => (Pi.single (α i) (1 : F) : Kᵢ i → F)) = a
        obtain ⟨r, hr, e⟩ : ∃ r ∈ D.stab,
            D.enc (Sum.elim (tensorVec a) 0) = tensorVec (fun i => (Ci i).enc (Sum.elim (a i) 0)) + r :=
          ⟨_, hP.2.2.2 a, by abel⟩
        rw [e, dotProduct_add, hdS r hr, add_zero, LinearMap.zero_apply, hd, sub_dotProduct,
          tv_dot]
        have h1 : Dp.enc (Sum.elim (tensorVec x) 0) ⬝ᵥ
            tensorVec (fun i => (Ci i).enc (Sum.elim (a i) 0)) = ∏ i, x i ⬝ᵥ a i := by
          have : tensorVec (fun i => (Ci i).enc (Sum.elim (a i) 0)) =
              D.enc (Sum.elim (tensorVec a) 0) - r := by rw [e]; abel
          rw [this, dotProduct_sub, dotProduct_comm _ r]
          have hr0 : r ⬝ᵥ Dp.enc (Sum.elim (tensorVec x) 0) = 0 :=
            hr.2 _ (by rw [← hZp]; exact enc_mem_CZ hD.2.2.1 _)
          rw [hr0, sub_zero, dotProduct_comm, hD.2.2.2, sumElim_dotProduct_sumElim,
            dotProduct_zero, add_zero, dotProduct_comm, tv_dot]
        rw [h1, sub_eq_zero]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [dotProduct_comm ((Cip i).enc _) _, (hCi i).2.2.2, sumElim_dotProduct_sumElim,
          dotProduct_zero, add_zero, dotProduct_comm]
      intro y
      rw [← hL, hL0, LinearMap.zero_apply]
    intro c hc
    obtain ⟨y, hy⟩ := CZ_decomp hP.2.2.1 hc
    have : c = D.enc (Sum.elim y 0) + (c - D.enc (Sum.elim y 0)) := by abel
    rw [this, dotProduct_add, hdE, hdS _ hy, add_zero]

end Prod2

end M108

open M108

theorem solution {F : Type} [Field F] [Fintype F] [DecidableEq F] :
    (∀ {V K K' : Type} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K] [Fintype K']
        [DecidableEq K'] (D : EncodedCode F V K K'), D.IsCSSEncoding →
        (∃ D' : EncodedCode F V K K', IsDualEncoding D D') ∧
        ∀ D' D'' : EncodedCode F V K K', IsDualEncoding D D' → IsDualEncoding D D'' →
          D'.Same D'') ∧
    (∀ {ι : Type} [Fintype ι] [DecidableEq ι] {W Kᵢ : ι → Type} [∀ i, Fintype (W i)]
        [∀ i, DecidableEq (W i)] [∀ i, Fintype (Kᵢ i)] [∀ i, DecidableEq (Kᵢ i)]
        {K' : Type} [Fintype K'] [DecidableEq K']
        (Ci : ∀ i, EncodedCode F (W i) (Kᵢ i) Empty) (D : EncodedCode F (∀ i, W i) (∀ i, Kᵢ i) K'),
        IsProductEncoding Ci D →
        ∀ (Cip : ∀ i, EncodedCode F (W i) (Kᵢ i) Empty) (Dp : EncodedCode F (∀ i, W i) (∀ i, Kᵢ i) K'),
          (∀ i, IsDualEncoding (Ci i) (Cip i)) → IsDualEncoding D Dp → IsProductEncoding Cip Dp) := by
  refine ⟨fun D hD => ⟨exists_dual D hD, fun D' D'' h1 h2 => dual_unique h1 h2⟩, ?_⟩
  intro ι _ _ W Kᵢ _ _ _ _ K' _ _ Ci D hP Cip Dp hCi hD
  exact prod_dual Ci D hP Cip Dp hCi hD

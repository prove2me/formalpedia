-- Prove2me | solution 1 for AdvFTQC.CodeSwitching.lemma_5_17
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T02:01:26.374488+00:00
-- url     : https://prove2.me/submissions/3b766a9e-6f7e-461f-9416-aa0eaf936365

import Mathlib
import Definitions.hex_a1.hex_06.Def_AdvFTQC_CodeSwitching_LogicalOps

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


section Comp
variable {V K : Type} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K]

lemma comp_CZ_mul {D₀ D₁ D₂ : EncodedCode F V K Empty} (h0 : D₀.IsCSSEncoding)
    (h1 : D₁.IsCSSEncoding) (h2 : D₂.IsCSSEncoding) (h : IsMultiplicativeTriple D₀ D₁ D₂)
    {a b : V → F} (ha : a ∈ D₀.CZ) (hb : b ∈ D₁.CZ) : a * b ∈ D₂.CZ := by
  obtain ⟨y1, hy1⟩ := CZ_decomp h0 ha
  obtain ⟨y2, hy2⟩ := CZ_decomp h1 hb
  have := h y1 y2 _ hy1 _ hy2
  simp only [add_sub_cancel] at this
  have h3 := D₂.CZ.add_mem ((inf_le_left : D₂.stab ≤ D₂.CZ) this) (enc_mem_CZ h2 (y1 * y2))
  simpa using h3

lemma comp_CX_mul1 {D₀ D₁ D₂ : EncodedCode F V K Empty} (h0 : D₀.toCSSCode.IsNonSubsystem)
    (h1 : D₁.IsCSSEncoding) (h : IsMultiplicativeTriple D₀ D₁ D₂)
    {g w : V → F} (hg : g ∈ D₁.CZ) (hw : w ∈ D₂.CX) : g * w ∈ D₀.CX := by
  rw [← dual_dual' D₀.CX]
  intro t ht
  have hts : t ∈ D₀.stab := ⟨h0 ht, ht⟩
  obtain ⟨y, hy⟩ := CZ_decomp h1 hg
  have := h 0 y t hts _ hy
  have e0 : (Sum.elim (0 : K → F) (0 : Empty → F)) = 0 := Sum.elim_zero_zero
  simp only [e0, map_zero, zero_add, add_sub_cancel, zero_mul, sub_zero] at this
  have := stab_dot this hw
  rw [dot_mul_assoc'] at this
  rw [dotProduct_comm]; exact this

lemma comp_CX_mul2 {D₀ D₁ D₂ : EncodedCode F V K Empty} (h1 : D₁.toCSSCode.IsNonSubsystem)
    (h0 : D₀.IsCSSEncoding) (h : IsMultiplicativeTriple D₀ D₁ D₂)
    {g w : V → F} (hg : g ∈ D₀.CZ) (hw : w ∈ D₂.CX) : g * w ∈ D₁.CX := by
  rw [← dual_dual' D₁.CX]
  intro t ht
  have hts : t ∈ D₁.stab := ⟨h1 ht, ht⟩
  obtain ⟨y, hy⟩ := CZ_decomp h0 hg
  have := h y 0 _ hy t hts
  have e0 : (Sum.elim (0 : K → F) (0 : Empty → F)) = 0 := Sum.elim_zero_zero
  simp only [e0, map_zero, zero_add, add_sub_cancel, mul_zero, sub_zero] at this
  have := stab_dot this hw
  rw [dot_mul_comm'] at this
  rw [dotProduct_comm]; exact this

lemma comp_dot {D₀ D₁ D₂ : EncodedCode F V K Empty} (h : IsMultiplicativeTriple D₀ D₁ D₂)
    (y1 y2 : K → F) {w : V → F} (hw : w ∈ D₂.CX) :
    (D₀.enc (Sum.elim y1 0) * D₁.enc (Sum.elim y2 0)) ⬝ᵥ w =
      D₂.enc (Sum.elim (y1 * y2) 0) ⬝ᵥ w := by
  have := h y1 y2 0 (Submodule.zero_mem _) 0 (Submodule.zero_mem _)
  simp only [add_zero] at this
  have := stab_dot this hw
  rw [sub_dotProduct, sub_eq_zero] at this
  exact this

end Comp

end M108

open M108

theorem solution {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (u : ℕ) (n k : Fin u → ℕ)
    (C : ∀ (_ : Fin 3) (j : Fin u), EncodedCode F (Fin (n j)) (Fin (k j)) Empty)
    {K' : Fin 3 → Type} [∀ i, Fintype (K' i)] [∀ i, DecidableEq (K' i)]
    (Cprod : ∀ i, EncodedCode F (∀ j, Fin (n j)) (∀ j, Fin (k j)) (K' i))
    (hprod : ∀ i, IsProductEncoding (C i) (Cprod i))
    (h37 : ∀ j, IsMultiplicativeTriple (C 0 j) (C 1 j) (C 2 j)) :
    IsMultiplicativeTriple (Cprod 0) (Cprod 1) (Cprod 2) := by
  have hZ : ∀ i, (Cprod i).CZ = tensorCode (fun j => (C i j).CZ) := fun i =>
    congrArg CSSCode.CZ (hprod i).2.1
  have hX : ∀ i, (Cprod i).CX = tensorCode (fun j => (C i j).CX) := fun i =>
    congrArg CSSCode.CX (hprod i).2.1
  have hcss : ∀ i j, (C i j).IsCSSEncoding := fun i j => ((hprod i).1 j).2
  have hns : ∀ i j, (C i j).toCSSCode.IsNonSubsystem := fun i j => ((hprod i).1 j).1
  have hPcss : ∀ i, (Cprod i).IsCSSEncoding := fun i => (hprod i).2.2.1
  -- linear encoders
  let G : ∀ i, ((∀ j, Fin (k j)) → F) →ₗ[F] ((∀ j, Fin (n j)) → F) := fun i =>
    (Cprod i).enc ∘ₗ elimL _ _
  have hG : ∀ i x, G i x = (Cprod i).enc (Sum.elim x 0) := fun _ _ => rfl
  have hGZ : ∀ i x, G i x ∈ tensorCode (fun j => (C i j).CZ) := fun i x => by
    rw [hG, ← hZ]; exact enc_mem_CZ (hPcss i) x
  -- stabilizer elements are orthogonal to the X tensor code
  have hstabX : ∀ i {s w}, s ∈ (Cprod i).stab → w ∈ tensorCode (fun j => (C i j).CX) →
      s ⬝ᵥ w = 0 := fun i s w hs hw => stab_dot hs (by rw [hX]; exact hw)
  intro x1 x2 s1 hs1 s2 hs2
  refine ⟨?_, ?_⟩
  · -- membership in C_Z
    rw [hZ]
    refine Submodule.sub_mem _ (tensor_mul_mem (fun j a ha b hb =>
      comp_CZ_mul (hcss 0 j) (hcss 1 j) (hcss 2 j) (h37 j) ha hb) ?_ ?_) ?_
    · rw [← hZ]; exact Submodule.add_mem _ (enc_mem_CZ (hPcss 0) x1) hs1.1
    · rw [← hZ]; exact Submodule.add_mem _ (enc_mem_CZ (hPcss 1) x2) hs2.1
    · rw [← hZ]; exact enc_mem_CZ (hPcss 2) _
  · rw [hX]
    apply mem_dual_tensor
    intro wc hwc
    set W : (∀ j, Fin (n j)) → F := fun v => ∏ j, wc j (v j) with hWdef
    have hW : W ∈ tensorCode (fun j => (C 2 j).CX) := Submodule.subset_span ⟨wc, hwc, rfl⟩
    have m1 : ∀ g ∈ tensorCode (fun j => (C 1 j).CZ), g * W ∈ tensorCode (fun j => (C 0 j).CX) :=
      fun g hg => tensor_mul_mem (fun j a ha b hb =>
        comp_CX_mul1 (hns 0 j) (hcss 1 j) (h37 j) ha hb) hg hW
    have m0 : ∀ g ∈ tensorCode (fun j => (C 0 j).CZ), g * W ∈ tensorCode (fun j => (C 1 j).CX) :=
      fun g hg => tensor_mul_mem (fun j a ha b hb =>
        comp_CX_mul2 (hns 1 j) (hcss 0 j) (h37 j) ha hb) hg hW
    -- key bilinear identity
    have key : ∀ y1 y2, (G 0 y1 * G 1 y2) ⬝ᵥ W = G 2 (y1 * y2) ⬝ᵥ W := by
      let B1 : ((∀ j, Fin (k j)) → F) →ₗ[F] ((∀ j, Fin (k j)) → F) →ₗ[F] F :=
        LinearMap.mk₂ F (fun y1 y2 => (G 0 y1 * G 1 y2) ⬝ᵥ W)
          (by intros; simp [add_mul, add_dotProduct])
          (by intros; simp [smul_mul_assoc, smul_dotProduct])
          (by intros; simp [mul_add, add_dotProduct])
          (by intros; simp [mul_smul_comm, smul_dotProduct])
      let B2 : ((∀ j, Fin (k j)) → F) →ₗ[F] ((∀ j, Fin (k j)) → F) →ₗ[F] F :=
        LinearMap.mk₂ F (fun y1 y2 => G 2 (y1 * y2) ⬝ᵥ W)
          (by intros; simp [add_mul, add_dotProduct])
          (by intros; simp [smul_mul_assoc, smul_dotProduct])
          (by intros; simp [mul_add, add_dotProduct])
          (by intros; simp [mul_smul_comm, smul_dotProduct])
      have hB : B1 = B2 := by
        refine LinearMap.ext_basis (Pi.basisFun F _) (Pi.basisFun F _) fun α β => ?_
        simp only [B1, B2, LinearMap.mk₂_apply, Pi.basisFun_apply]
        rw [single_eq_tv α, single_eq_tv β]
        generalize (fun j => (Pi.single (α j) (1 : F) : Fin (k j) → F)) = a
        generalize (fun j => (Pi.single (β j) (1 : F) : Fin (k j) → F)) = b
        obtain ⟨r1, hr1, e1⟩ : ∃ r ∈ (Cprod 0).stab,
            G 0 (tensorVec a) = tensorVec (fun j => (C 0 j).enc (Sum.elim (a j) 0)) + r :=
          ⟨_, (hprod 0).2.2.2 a, by rw [hG]; abel⟩
        obtain ⟨r2, hr2, e2⟩ : ∃ r ∈ (Cprod 1).stab,
            G 1 (tensorVec b) = tensorVec (fun j => (C 1 j).enc (Sum.elim (b j) 0)) + r :=
          ⟨_, (hprod 1).2.2.2 b, by rw [hG]; abel⟩
        obtain ⟨r3, hr3, e3⟩ : ∃ r ∈ (Cprod 2).stab,
            G 2 (tensorVec (fun j => a j * b j)) =
              tensorVec (fun j => (C 2 j).enc (Sum.elim (a j * b j) 0)) + r :=
          ⟨_, (hprod 2).2.2.2 _, by rw [hG]; abel⟩
        have hp0 : tensorVec (fun j => (C 0 j).enc (Sum.elim (a j) 0)) ∈
            tensorCode (fun j => (C 0 j).CZ) := pure_mem _ fun j => enc_mem_CZ (hcss 0 j) _
        rw [tv_mul, e3, add_dotProduct, hstabX 2 hr3 hW, add_zero]
        rw [e1, add_mul, add_dotProduct, dot_mul_assoc' r1, hstabX 0 hr1 (m1 _ (hGZ 1 _)),
          add_zero, e2, mul_add, add_dotProduct, dot_mul_comm' _ r2, hstabX 1 hr2 (m0 _ hp0),
          add_zero, tv_mul, hWdef]
        change tensorVec _ ⬝ᵥ tensorVec wc = tensorVec _ ⬝ᵥ tensorVec wc
        rw [tv_dot, tv_dot]
        refine Finset.prod_congr rfl fun j _ => ?_
        exact comp_dot (h37 j) (a j) (b j) (hwc j)
      intro y1 y2
      have := congrArg (fun B => B y1 y2) hB
      simpa [B1, B2] using this
    have hb : (Cprod 1).enc (Sum.elim x2 0) + s2 ∈ tensorCode (fun j => (C 1 j).CZ) := by
      rw [← hZ]; exact Submodule.add_mem _ (enc_mem_CZ (hPcss 1) x2) hs2.1
    rw [sub_dotProduct, dot_mul_assoc', add_dotProduct, hstabX 0 hs1 (m1 _ hb), add_zero,
      ← dot_mul_assoc', dot_mul_comm', add_dotProduct, hstabX 1 hs2 (m0 _ (by rw [← hG]; exact hGZ 0 x1)), add_zero,
      ← dot_mul_comm']
    have := key x1 x2
    rw [hG, hG, hG] at this
    rw [this, sub_self]


-- Prove2me | solution 1 for UnivCorrDetect.theorem_16
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T10:08:17.612057+00:00
-- url     : https://prove2.me/submissions/65126669-5868-4972-a303-10f0260aee20

import Mathlib
import Definitions.hex_65.hex_c1.Def_UnivCorrDetect_Basic
import Definitions.hex_72.hex_5f.Def_UnivCorrDetect_PetzRenyi
import Theorems.hex_ba.hex_95.Thm_Matrix_hasDerivAt_trace_rpow_at_one
import Definitions.hex_8e.hex_0c.Def_DattaDiscord_mutualInfo
import Definitions.hex_0b.hex_93.Def_UnivCorrDetect_SRCode
import Definitions.hex_d3.hex_2d.Def_UnivCorrDetect_EACode
import Theorems.hex_ae.hex_12.Thm_QAlgorithms_Papers_Independent_Gap48_P38_lemma4_hayashiNagaoka

open scoped ComplexOrder Kronecker

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace W357

open Matrix

variable {n : Type} [Fintype n] [DecidableEq n]

/-- Matrix from an orthonormal basis (columns). -/
noncomputable def onbU (w : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)) : Matrix.unitaryGroup n ℂ :=
  ⟨(EuclideanSpace.basisFun n ℂ).toBasis.toMatrix w.toBasis,
    (EuclideanSpace.basisFun n ℂ).toMatrix_orthonormalBasis_mem_unitary w⟩

theorem onbU_apply (w : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)) (i j : n) :
    (onbU w : Matrix n n ℂ) i j = (w j) i := rfl

theorem onbU_mulVec (w : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)) (j : n) :
    (onbU w : Matrix n n ℂ) *ᵥ Pi.single j 1 = ⇑(w j) := by
  ext i
  simp [mulVec_single_one, onbU_apply]

theorem star_onbU_mulVec (w : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)) (j : n) :
    (star (onbU w : Matrix n n ℂ)) *ᵥ ⇑(w j) = Pi.single j 1 := by
  rw [← onbU_mulVec, mulVec_mulVec, Unitary.coe_star_mul_self, one_mulVec]

/-- diagonalization from an orthonormal eigenbasis -/
theorem diag_of_onb (A : Matrix n n ℂ) (w : OrthonormalBasis n ℂ (EuclideanSpace ℂ n))
    (a : n → ℝ) (h : ∀ j, A *ᵥ ⇑(w j) = (a j : ℂ) • ⇑(w j)) :
    A = (onbU w : Matrix n n ℂ) * diagonal (fun i => (a i : ℂ)) * star (onbU w : Matrix n n ℂ) := by
  have key : star (onbU w : Matrix n n ℂ) * A * (onbU w : Matrix n n ℂ) =
      diagonal (fun i => (a i : ℂ)) := by
    apply Matrix.toEuclideanLin.injective <| (EuclideanSpace.basisFun n ℂ).toBasis.ext fun i ↦ ?_
    simp only [toLpLin_apply, OrthonormalBasis.coe_toBasis,
      EuclideanSpace.basisFun_apply, PiLp.ofLp_single, ← mulVec_mulVec,
      onbU_mulVec, h, Matrix.diagonal_mulVec_single, mulVec_smul, star_onbU_mulVec, mul_one]
    apply PiLp.ext fun j ↦ ?_
    simp [Pi.single_apply]
  have hU1 : (onbU w : Matrix n n ℂ) * star (onbU w : Matrix n n ℂ) = 1 :=
    Unitary.coe_mul_star_self _
  calc A = ((onbU w : Matrix n n ℂ) * star (onbU w : Matrix n n ℂ)) * A *
        ((onbU w : Matrix n n ℂ) * star (onbU w : Matrix n n ℂ)) := by rw [hU1, one_mul, mul_one]
    _ = (onbU w : Matrix n n ℂ) * (star (onbU w : Matrix n n ℂ) * A * (onbU w : Matrix n n ℂ)) *
        star (onbU w : Matrix n n ℂ) := by simp only [mul_assoc]
    _ = _ := by rw [key]

set_option maxHeartbeats 1000000 in
/-- Simultaneous unitary diagonalization of commuting Hermitian matrices. -/
theorem sd (A B : Matrix n n ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian) (hAB : Commute A B) :
    ∃ (U : Matrix.unitaryGroup n ℂ) (a b : n → ℝ),
      A = (U : Matrix n n ℂ) * diagonal (fun i => (a i : ℂ)) * star (U : Matrix n n ℂ) ∧
      B = (U : Matrix n n ℂ) * diagonal (fun i => (b i : ℂ)) * star (U : Matrix n n ℂ) := by
  classical
  set T1 := toEuclideanLin A with hT1def
  set T2 := toEuclideanLin B with hT2def
  have hT1 : T1.IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr hA
  have hT2 : T2.IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr hB
  have hc : Commute T1 T2 := by
    show T1 * T2 = T2 * T1
    have h1 : toEuclideanLin (A * B) = T1 * T2 := toLpLin_mul_same _ _ _
    have h2 : toEuclideanLin (B * A) = T2 * T1 := toLpLin_mul_same _ _ _
    rw [← h1, ← h2, hAB.eq]
  set V : ℂ × ℂ → Submodule ℂ (EuclideanSpace ℂ n) :=
    fun i => Module.End.eigenspace T1 i.2 ⊓ Module.End.eigenspace T2 i.1 with hVdef
  have hint : DirectSum.IsInternal V :=
    LinearMap.IsSymmetric.directSum_isInternal_of_commute hT1 hT2 hc
  have hof : OrthogonalFamily ℂ (fun i => V i) (fun i => (V i).subtypeₗᵢ) :=
    LinearMap.IsSymmetric.orthogonalFamily_eigenspace_inf_eigenspace hT1 hT2
  let _ : Fintype {i // V i ≠ ⊥} := hint.submodule_iSupIndep.fintypeNeBotOfFiniteDimensional
  have hint' : DirectSum.IsInternal (fun i : {i // V i ≠ ⊥} => V i) :=
    DirectSum.isInternal_ne_bot_iff.mpr hint
  have hof' : OrthogonalFamily ℂ (fun i : {i // V i ≠ ⊥} => V i)
      (fun i => (V i).subtypeₗᵢ) := hof.comp Subtype.val_injective
  let e : Fin (Fintype.card n) ≃ n := Fintype.equivOfCardEq (Fintype.card_fin _)
  let w0 := hint'.subordinateOrthonormalBasis finrank_euclideanSpace hof'
  let w : OrthonormalBasis n ℂ (EuclideanSpace ℂ n) := w0.reindex e
  let idx : n → ℂ × ℂ := fun j =>
    (hint'.subordinateOrthonormalBasisIndex finrank_euclideanSpace (e.symm j) hof').1
  have hmem : ∀ j, w j ∈ V (idx j) := fun j => by
    have := hint'.subordinateOrthonormalBasis_subordinate finrank_euclideanSpace (e.symm j) hof'
    simpa [w, w0, OrthonormalBasis.reindex_apply, idx] using this
  have hne : ∀ j, w j ≠ 0 := fun j => w.orthonormal.ne_zero j
  have hev1 : ∀ j, T1 (w j) = (idx j).2 • w j := fun j => by
    have := (hmem j)
    rw [hVdef, Submodule.mem_inf, Module.End.mem_eigenspace_iff] at this
    exact this.1
  have hev2 : ∀ j, T2 (w j) = (idx j).1 • w j := fun j => by
    have := (hmem j)
    rw [hVdef, Submodule.mem_inf, Module.End.mem_eigenspace_iff,
      Module.End.mem_eigenspace_iff] at this
    exact this.2
  have hreal1 : ∀ j, (idx j).2 = (((idx j).2.re : ℝ) : ℂ) := fun j => by
    have hμ : Module.End.HasEigenvalue T1 (idx j).2 :=
      Module.End.hasEigenvalue_of_hasEigenvector
        ⟨Module.End.mem_eigenspace_iff.mpr (hev1 j), hne j⟩
    exact (RCLike.conj_eq_iff_re.mp (hT1.conj_eigenvalue_eq_self hμ)).symm
  have hreal2 : ∀ j, (idx j).1 = (((idx j).1.re : ℝ) : ℂ) := fun j => by
    have hμ : Module.End.HasEigenvalue T2 (idx j).1 :=
      Module.End.hasEigenvalue_of_hasEigenvector
        ⟨Module.End.mem_eigenspace_iff.mpr (hev2 j), hne j⟩
    exact (RCLike.conj_eq_iff_re.mp (hT2.conj_eigenvalue_eq_self hμ)).symm
  refine ⟨onbU w, fun j => (idx j).2.re, fun j => (idx j).1.re, ?_, ?_⟩
  · apply diag_of_onb
    intro j
    have := congrArg (fun v => WithLp.ofLp v) (hev1 j)
    simp only [hT1def, toLpLin_apply] at this
    rw [← hreal1 j]
    simpa using this
  · apply diag_of_onb
    intro j
    have := congrArg (fun v => WithLp.ofLp v) (hev2 j)
    simp only [hT2def, toLpLin_apply] at this
    rw [← hreal2 j]
    simpa using this

theorem aeval_diag (d : n → ℝ) (p : Polynomial ℝ) :
    Polynomial.aeval (diagonal (fun i => (d i : ℂ))) p =
      diagonal (fun i => ((p.eval (d i) : ℝ) : ℂ)) := by
  have h1 : diagonal (fun i => (d i : ℂ)) = diagonalAlgHom ℝ (fun i => (d i : ℂ)) := rfl
  rw [h1, Polynomial.aeval_algHom_apply]
  show diagonal _ = _
  congr 1
  funext i
  have h2 : (Polynomial.aeval (fun i => (d i : ℂ)) p) i =
      Polynomial.aeval (d i : ℂ) p := by
    have := Polynomial.aeval_algHom_apply (Pi.evalAlgHom ℝ (fun _ : n => ℂ) i)
      (fun i => (d i : ℂ)) p
    simpa using this.symm
  rw [h2]
  have h3 : ((d i : ℝ) : ℂ) = algebraMap ℝ ℂ (d i) := rfl
  rw [h3, Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval]
  rfl

theorem aeval_conj (U : Matrix.unitaryGroup n ℂ) (M : Matrix n n ℂ) (p : Polynomial ℝ) :
    Polynomial.aeval ((U : Matrix n n ℂ) * M * star (U : Matrix n n ℂ)) p =
      (U : Matrix n n ℂ) * Polynomial.aeval M p * star (U : Matrix n n ℂ) := by
  have := Polynomial.aeval_algHom_apply
    ((Unitary.conjStarAlgAut ℝ (Matrix n n ℂ) U).toAlgEquiv.toAlgHom) M p
  simpa using this

/-- cfc of a unitarily diagonalized Hermitian matrix. -/
theorem cfc_udiag (A : Matrix n n ℂ) (hA : A.IsHermitian) (U : Matrix.unitaryGroup n ℂ)
    (d : n → ℝ)
    (h : A = (U : Matrix n n ℂ) * diagonal (fun i => (d i : ℂ)) * star (U : Matrix n n ℂ))
    (f : ℝ → ℝ) :
    cfc f A = (U : Matrix n n ℂ) * diagonal (fun i => (f (d i) : ℂ)) *
      star (U : Matrix n n ℂ) := by
  classical
  set s : Finset ℝ := Finset.univ.image d ∪ Finset.univ.image hA.eigenvalues with hs
  set p : Polynomial ℝ := Lagrange.interpolate s id f with hpdef
  have hp : ∀ x ∈ s, p.eval x = f x := fun x hx => by
    have := Lagrange.eval_interpolate_at_node (r := f) (v := id) (s := s)
      (Set.injOn_id _) hx
    exact this
  have h1 : cfc f A = cfc (fun x => p.eval x) A := by
    rw [hA.cfc_eq, hA.cfc_eq]
    unfold IsHermitian.cfc
    congr 2
    funext i
    simp only [Function.comp_apply]
    rw [hp]
    simp [hs]
  rw [h1, cfc_polynomial p A hA.isSelfAdjoint]
  conv_lhs => rw [h]
  rw [aeval_conj, aeval_diag]
  have hfun : (fun i => ((p.eval (d i) : ℝ) : ℂ)) = (fun i => (f (d i) : ℂ)) := by
    funext i; rw [hp]; simp [hs]
  rw [hfun]

/-! ## unitary-diagonal calculus -/

noncomputable def ud (U : Matrix.unitaryGroup n ℂ) (x : n → ℝ) : Matrix n n ℂ :=
  (U : Matrix n n ℂ) * diagonal (fun i => (x i : ℂ)) * star (U : Matrix n n ℂ)

section UD
variable (U : Matrix.unitaryGroup n ℂ)

theorem su : star (U : Matrix n n ℂ) * (U : Matrix n n ℂ) = 1 := Unitary.coe_star_mul_self U
theorem us : (U : Matrix n n ℂ) * star (U : Matrix n n ℂ) = 1 := Unitary.coe_mul_star_self U

theorem ud_mul (x y : n → ℝ) : ud U x * ud U y = ud U (fun i => x i * y i) := by
  unfold ud
  have h : (U : Matrix n n ℂ) * diagonal (fun i => (x i : ℂ)) * star (U : Matrix n n ℂ) *
      ((U : Matrix n n ℂ) * diagonal (fun i => (y i : ℂ)) * star (U : Matrix n n ℂ)) =
      (U : Matrix n n ℂ) * (diagonal (fun i => (x i : ℂ)) * (star (U : Matrix n n ℂ) *
        (U : Matrix n n ℂ)) * diagonal (fun i => (y i : ℂ))) * star (U : Matrix n n ℂ) := by
    simp only [mul_assoc]
  rw [h, su, mul_one, diagonal_mul_diagonal]
  congr 2
  funext i
  push_cast; ring

theorem ud_add (x y : n → ℝ) : ud U x + ud U y = ud U (fun i => x i + y i) := by
  unfold ud
  rw [← add_mul, ← mul_add, diagonal_add]
  congr 3
  funext i; push_cast; ring

theorem ud_sub (x y : n → ℝ) : ud U x - ud U y = ud U (fun i => x i - y i) := by
  unfold ud
  rw [← sub_mul, ← mul_sub, diagonal_sub]
  congr 3
  funext i; push_cast; ring

theorem ud_smul (c : ℝ) (x : n → ℝ) : (c : ℂ) • ud U x = ud U (fun i => c * x i) := by
  unfold ud
  have h : diagonal (fun i => ((c * x i : ℝ) : ℂ)) = (c : ℂ) • diagonal (fun i => (x i : ℂ)) := by
    rw [← diagonal_smul]; congr 1; funext i; simp
  show _ = (U : Matrix n n ℂ) * diagonal (fun i => ((c * x i : ℝ) : ℂ)) * star (U : Matrix n n ℂ)
  rw [h, mul_smul_comm, smul_mul_assoc]

theorem ud_one : ud U (fun _ => 1) = 1 := by
  unfold ud
  simp

theorem trace_ud (x : n → ℝ) : (ud U x).trace = ∑ i, (x i : ℂ) := by
  unfold ud
  rw [trace_mul_cycle, su, one_mul, trace_diagonal]

theorem ud_herm (x : n → ℝ) : (ud U x).IsHermitian := by
  unfold ud
  simp [IsHermitian, conjTranspose_mul, mul_assoc, diagonal_conjTranspose,
    Matrix.star_eq_conjTranspose]
  congr 3
  funext i
  simp

theorem ud_psd (x : n → ℝ) (hx : ∀ i, 0 ≤ x i) : (ud U x).PosSemidef := by
  unfold ud
  have hd : (diagonal (fun i => (x i : ℂ))).PosSemidef :=
    posSemidef_diagonal_iff.mpr (fun i => by exact_mod_cast hx i)
  have := hd.mul_mul_conjTranspose_same (U : Matrix n n ℂ)
  simpa [Matrix.star_eq_conjTranspose] using this

theorem ud_conj (x : n → ℝ) :
    star (U : Matrix n n ℂ) * ud U x * (U : Matrix n n ℂ) = diagonal (fun i => (x i : ℂ)) := by
  unfold ud
  have h : star (U : Matrix n n ℂ) * ((U : Matrix n n ℂ) * diagonal (fun i => (x i : ℂ)) *
      star (U : Matrix n n ℂ)) * (U : Matrix n n ℂ) = (star (U : Matrix n n ℂ) *
      (U : Matrix n n ℂ)) * diagonal (fun i => (x i : ℂ)) * (star (U : Matrix n n ℂ) *
      (U : Matrix n n ℂ)) := by simp only [mul_assoc]
  rw [h, su, one_mul, mul_one]

theorem ud_psd_iff (x : n → ℝ) (h : (ud U x).PosSemidef) (i : n) : 0 ≤ x i := by
  have h2 := h.conjTranspose_mul_mul_same (U : Matrix n n ℂ)
  rw [← Matrix.star_eq_conjTranspose, ud_conj] at h2
  have := h2.diag_nonneg (i := i)
  simpa using this

end UD

/-- every Hermitian matrix is unitarily diagonal -/
theorem herm_ud {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    A = ud hA.eigenvectorUnitary hA.eigenvalues := by
  conv_lhs => rw [hA.spectral_theorem]
  rfl

theorem trace_psd_mul_nonneg {ρ M : Matrix n n ℂ} (hρ : ρ.PosSemidef) (hM : M.PosSemidef) :
    0 ≤ (ρ * M).trace.re := by
  set V := hM.1.eigenvectorUnitary
  have hMe : M = ud V hM.1.eigenvalues := herm_ud hM.1
  rw [hMe]
  unfold ud
  rw [show ρ * ((V : Matrix n n ℂ) * diagonal (fun i => (hM.1.eigenvalues i : ℂ)) *
      star (V : Matrix n n ℂ)) = (ρ * (V : Matrix n n ℂ)) * diagonal (fun i =>
        (hM.1.eigenvalues i : ℂ)) * star (V : Matrix n n ℂ) by simp only [mul_assoc]]
  rw [trace_mul_cycle]
  rw [show star (V : Matrix n n ℂ) * (ρ * (V : Matrix n n ℂ)) =
    star (V : Matrix n n ℂ) * ρ * (V : Matrix n n ℂ) by simp only [mul_assoc]]
  have hN := hρ.conjTranspose_mul_mul_same (V : Matrix n n ℂ)
  rw [← Matrix.star_eq_conjTranspose] at hN
  simp only [trace, diag_apply, mul_diagonal, Complex.re_sum]
  apply Finset.sum_nonneg
  intro i _
  have h1 := hN.diag_nonneg (i := i)
  have h2 := hM.eigenvalues_nonneg i
  have h3 : 0 ≤ (star (V : Matrix n n ℂ) * ρ * (V : Matrix n n ℂ)) i i *
      (hM.1.eigenvalues i : ℂ) := mul_nonneg h1 (by exact_mod_cast h2)
  exact (Complex.nonneg_iff.mp h3).1

theorem psd_sub_eps {A : Matrix n n ℂ} (U : Matrix.unitaryGroup n ℂ) (a : n → ℝ)
    (hA : A = ud U a) (ε : ℝ) (h : (A - (ε : ℂ) • 1).PosSemidef) (i : n) : ε ≤ a i := by
  have : A - (ε : ℂ) • 1 = ud U (fun i => a i - ε) := by
    rw [hA, ← ud_one U, ud_smul, ud_sub]
    congr 1; funext j; ring
  rw [this] at h
  have := ud_psd_iff U _ h i
  linarith

theorem real_ineq_j1 (a b c t : ℝ) (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 < c) (ht0 : 0 < t) :
    0 ≤ c ^ t * (a ^ (-t) * b ^ t) - (1 - if 0 ≤ a - c * b then (1:ℝ) else 0) := by
  split_ifs with h
  · have : 0 ≤ c ^ t * (a ^ (-t) * b ^ t) := by positivity
    linarith
  · rw [not_le] at h
    have hcb : a < c * b := by linarith
    have hb' : 0 < b := by
      by_contra hb0; rw [not_lt] at hb0
      have : b = 0 := le_antisymm hb0 hb
      rw [this] at hcb; linarith
    have key : c ^ t * (a ^ (-t) * b ^ t) = (c * b / a) ^ t := by
      rw [Real.div_rpow (by positivity) ha.le, Real.mul_rpow hc.le hb, Real.rpow_neg ha.le]
      field_simp
    rw [key]
    have h1 : 1 ≤ c * b / a := by rw [le_div_iff₀ ha]; linarith
    have := Real.one_le_rpow h1 ht0.le
    linarith

theorem real_ineq_j2 (r a D t : ℝ) (hr : 0 ≤ r) (ha : 0 < a) (hD : 0 < D) (hrD : r ≤ D * a)
    (ht0 : 0 < t) (ht1 : t < 1) :
    0 ≤ D ^ t * r ^ (1 - t) - r * a ^ (-t) := by
  rcases hr.eq_or_lt with h | h
  · rw [← h, Real.zero_rpow (by linarith)]; simp
  · have key : r * a ^ (-t) = r ^ (1 - t) * (r / a) ^ t := by
      rw [Real.div_rpow h.le ha.le, Real.rpow_neg ha.le]
      have : r = r ^ (1 - t) * r ^ t := by
        rw [← Real.rpow_add h]; simp
      conv_lhs => rw [this]
      field_simp
    rw [key]
    have h1 : r / a ≤ D := by rw [div_le_iff₀ ha]; linarith
    have h2 : (r / a) ^ t ≤ D ^ t := Real.rpow_le_rpow (by positivity) h1 ht0.le
    have h3 : 0 ≤ r ^ (1 - t) := by positivity
    nlinarith

/-- J1: the Neyman–Pearson projector for commuting matrices. -/
theorem j1 (A B : Matrix n n ℂ) (hA : A.IsHermitian) (hB : B.PosSemidef) (hAB : Commute A B)
    (εA : ℝ) (hεA : 0 < εA) (hApos : (A - (εA : ℂ) • 1).PosSemidef)
    (c t : ℝ) (hc : 0 < c) (ht0 : 0 < t) :
    (cfc (fun x : ℝ => if 0 ≤ x then (1:ℝ) else 0) (A - (c : ℂ) • B)).PosSemidef ∧
    (1 - cfc (fun x : ℝ => if 0 ≤ x then (1:ℝ) else 0) (A - (c : ℂ) • B)).PosSemidef ∧
    (((c ^ t : ℝ) : ℂ) • (cfc (fun x : ℝ => x ^ (-t)) A * cfc (fun x : ℝ => x ^ t) B) -
      (1 - cfc (fun x : ℝ => if 0 ≤ x then (1:ℝ) else 0) (A - (c : ℂ) • B))).PosSemidef ∧
    (B * cfc (fun x : ℝ => if 0 ≤ x then (1:ℝ) else 0) (A - (c : ℂ) • B)).trace.re ≤
      c⁻¹ * A.trace.re := by
  obtain ⟨U, a, b, hAe, hBe⟩ := sd A B hA hB.1 hAB
  have hA' : A = ud U a := hAe
  have hB' : B = ud U b := hBe
  have ha : ∀ i, εA ≤ a i := psd_sub_eps U a hA' εA hApos
  have hb : ∀ i, 0 ≤ b i := fun i => ud_psd_iff U b (hB' ▸ hB) i
  have hD : A - (c : ℂ) • B = ud U (fun i => a i - c * b i) := by
    rw [hA', hB', ud_smul, ud_sub]
  have hDh : (A - (c : ℂ) • B).IsHermitian := hD ▸ ud_herm U _
  set ind : ℝ → ℝ := fun x => if 0 ≤ x then (1:ℝ) else 0 with hind
  have hQ : cfc ind (A - (c : ℂ) • B) = ud U (fun i => ind (a i - c * b i)) :=
    cfc_udiag _ hDh U _ hD ind
  have hAt : cfc (fun x : ℝ => x ^ (-t)) A = ud U (fun i => a i ^ (-t)) :=
    cfc_udiag _ hA U _ hA' _
  have hBt : cfc (fun x : ℝ => x ^ t) B = ud U (fun i => b i ^ t) :=
    cfc_udiag _ hB.1 U _ hB' _
  rw [hQ, hAt, hBt]
  refine ⟨ud_psd U _ (fun i => by simp only [hind]; split_ifs <;> norm_num), ?_, ?_, ?_⟩
  · rw [← ud_one U, ud_sub]
    exact ud_psd U _ (fun i => by simp only [hind]; split_ifs <;> norm_num)
  · rw [ud_mul, ud_smul, ← ud_one U, ud_sub, ud_sub]
    exact ud_psd U _ (fun i => real_ineq_j1 (a i) (b i) c t (lt_of_lt_of_le hεA (ha i)) (hb i)
      hc ht0)
  · rw [hB', ud_mul, hA', trace_ud, trace_ud, Complex.re_sum, Complex.re_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    simp only [hind]
    split_ifs with h
    · simp only [mul_one, Complex.ofReal_re]
      rw [le_inv_mul_iff₀ hc]; linarith
    · simp only [mul_zero, Complex.ofReal_zero, Complex.zero_re]
      have := lt_of_lt_of_le hεA (ha i)
      simp only [Complex.ofReal_re]; positivity

/-- J2: `ρ A^{-t} ≤ D^t ρ^{1-t}` for commuting `ρ ≤ D A`. -/
theorem j2 (ρ A : Matrix n n ℂ) (hρ : ρ.PosSemidef) (hA : A.IsHermitian) (hρA : Commute ρ A)
    (εA : ℝ) (hεA : 0 < εA) (hApos : (A - (εA : ℂ) • 1).PosSemidef)
    (D : ℝ) (hD : 0 < D) (hdom : ((D : ℂ) • A - ρ).PosSemidef) (t : ℝ) (ht0 : 0 < t)
    (ht1 : t < 1) :
    (((D ^ t : ℝ) : ℂ) • cfc (fun x : ℝ => x ^ (1 - t)) ρ -
      ρ * cfc (fun x : ℝ => x ^ (-t)) A).PosSemidef := by
  obtain ⟨U, r, a, hρe, hAe⟩ := sd ρ A hρ.1 hA hρA
  have hρ' : ρ = ud U r := hρe
  have hA' : A = ud U a := hAe
  have ha : ∀ i, εA ≤ a i := psd_sub_eps U a hA' εA hApos
  have hr : ∀ i, 0 ≤ r i := fun i => ud_psd_iff U r (hρ' ▸ hρ) i
  have hdom' : ∀ i, r i ≤ D * a i := by
    intro i
    have h1 : (D : ℂ) • A - ρ = ud U (fun i => D * a i - r i) := by
      rw [hA', hρ', ud_smul, ud_sub]
    rw [h1] at hdom
    have := ud_psd_iff U _ hdom i
    linarith
  have hρt : cfc (fun x : ℝ => x ^ (1 - t)) ρ = ud U (fun i => r i ^ (1 - t)) :=
    cfc_udiag _ hρ.1 U _ hρ' _
  have hAt : cfc (fun x : ℝ => x ^ (-t)) A = ud U (fun i => a i ^ (-t)) :=
    cfc_udiag _ hA U _ hA' _
  rw [hρt, hAt, hρ', ud_mul, ud_smul, ud_sub]
  exact ud_psd U _ (fun i => real_ineq_j2 (r i) (a i) D t (hr i) (lt_of_lt_of_le hεA (ha i)) hD
    (hdom' i) ht0 ht1)


/-! ## tensor products -/

section TP
variable {a : Type} [Fintype a] [DecidableEq a]

open UnivCorrDetect

theorem tensorProd_mul {m : ℕ} (A B : Fin m → Matrix a a ℂ) :
    tensorProd (fun k => A k * B k) = tensorProd A * tensorProd B := by
  ext i j
  simp only [tensorProd, of_apply, mul_apply]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  apply Finset.sum_congr rfl
  intro l _
  rw [Finset.prod_mul_distrib]

theorem tensorProd_conjTranspose {m : ℕ} (A : Fin m → Matrix a a ℂ) :
    (tensorProd A)ᴴ = tensorProd (fun k => (A k)ᴴ) := by
  ext i j
  simp [tensorProd, conjTranspose_apply, star_prod]

theorem tensorProd_diagonal {m : ℕ} (d : Fin m → a → ℂ) :
    tensorProd (fun k => diagonal (d k)) = diagonal (fun i => ∏ k, d k (i k)) := by
  ext i j
  simp only [tensorProd, of_apply, diagonal_apply]
  rw [Finset.prod_ite_zero]
  by_cases h : i = j
  · subst h; simp
  · have : ¬ ∀ k, i k = j k := fun hk => h (funext hk)
    simp [this, h]

theorem tensorProd_one {m : ℕ} : tensorProd (fun _ : Fin m => (1 : Matrix a a ℂ)) = 1 := by
  have := tensorProd_diagonal (a := a) (m := m) (fun _ => fun _ => (1:ℂ))
  rw [diagonal_one] at this
  rw [this]; simp

noncomputable def tensorU {m : ℕ} (U : Fin m → Matrix.unitaryGroup a ℂ) :
    Matrix.unitaryGroup (Fin m → a) ℂ :=
  ⟨tensorProd (fun k => (U k : Matrix a a ℂ)), by
    rw [Matrix.mem_unitaryGroup_iff]
    have h1 : star (tensorProd (fun k => (U k : Matrix a a ℂ))) =
        tensorProd (fun k => star (U k : Matrix a a ℂ)) := by
      rw [Matrix.star_eq_conjTranspose, tensorProd_conjTranspose]; rfl
    rw [h1, ← tensorProd_mul (a := a)]
    have h2 : (fun k => (U k : Matrix a a ℂ) * star (U k : Matrix a a ℂ)) = fun _ => 1 :=
      funext fun k => Unitary.coe_mul_star_self (U k)
    rw [h2]; exact tensorProd_one⟩

theorem tensorProd_ud {m : ℕ} (U : Fin m → Matrix.unitaryGroup a ℂ) (d : Fin m → a → ℝ) :
    tensorProd (fun k => ud (U k) (d k)) = ud (tensorU U) (fun i => ∏ k, d k (i k)) := by
  unfold ud
  rw [tensorProd_mul (fun k => (U k : Matrix a a ℂ) * diagonal (fun i => (d k i : ℂ)))
    (fun k => star (U k : Matrix a a ℂ))]
  rw [tensorProd_mul (fun k => (U k : Matrix a a ℂ)) (fun k => diagonal (fun i => (d k i : ℂ)))]
  rw [tensorProd_diagonal]
  have e2 : tensorProd (fun k => star (U k : Matrix a a ℂ)) =
      star ((tensorU U : Matrix (Fin m → a) (Fin m → a) ℂ)) := by
    show _ = star (tensorProd (fun k => (U k : Matrix a a ℂ)))
    rw [Matrix.star_eq_conjTranspose, tensorProd_conjTranspose]; rfl
  rw [e2]
  congr 3
  funext i; push_cast; rfl

theorem tensorProd_eq_ud {m : ℕ} (ρ : Fin m → Matrix a a ℂ) (hρ : ∀ k, (ρ k).IsHermitian) :
    tensorProd ρ = ud (tensorU (fun k => (hρ k).eigenvectorUnitary))
      (fun i => ∏ k, (hρ k).eigenvalues (i k)) := by
  rw [← tensorProd_ud]; congr 1; funext k; exact herm_ud (hρ k)

theorem tensorProd_psd {m : ℕ} (ρ : Fin m → Matrix a a ℂ) (hρ : ∀ k, (ρ k).PosSemidef) :
    (tensorProd ρ).PosSemidef := by
  rw [tensorProd_eq_ud ρ (fun k => (hρ k).1)]
  exact ud_psd _ _ (fun i => Finset.prod_nonneg (fun k _ => (hρ k).eigenvalues_nonneg _))

theorem cfc_tensorProd_rpow {m : ℕ} (ρ : Fin m → Matrix a a ℂ) (hρ : ∀ k, (ρ k).PosSemidef)
    (s : ℝ) :
    cfc (fun x : ℝ => x ^ s) (tensorProd ρ) =
      tensorProd (fun k => cfc (fun x : ℝ => x ^ s) (ρ k)) := by
  have hT := tensorProd_eq_ud ρ (fun k => (hρ k).1)
  rw [cfc_udiag _ (hT ▸ ud_herm _ _) _ _ hT]
  have : ∀ k, cfc (fun x : ℝ => x ^ s) (ρ k) =
      ud (hρ k).1.eigenvectorUnitary (fun i => (hρ k).1.eigenvalues i ^ s) := fun k =>
    cfc_udiag _ (hρ k).1 _ _ (herm_ud (hρ k).1) _
  rw [show (fun k => cfc (fun x : ℝ => x ^ s) (ρ k)) = fun k =>
      ud (hρ k).1.eigenvectorUnitary (fun i => (hρ k).1.eigenvalues i ^ s) from funext this]
  rw [tensorProd_ud]
  unfold ud
  congr 3
  funext i
  congr 1
  beta_reduce
  rw [Real.finsetProd_rpow]
  intro k _; exact (hρ k).eigenvalues_nonneg _

theorem trace_tensorProd {m : ℕ} (A : Fin m → Matrix a a ℂ) :
    (tensorProd A).trace = ∏ k, (A k).trace := by
  simp only [trace, diag_apply, tensorProd, of_apply]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

theorem sum_tensorProd {m : ℕ} {X : Type*} [Fintype X] (p : X → ℝ) (M : X → Matrix a a ℂ) :
    ∑ x : Fin m → X, ((∏ k, p (x k) : ℝ) : ℂ) • tensorProd (fun k => M (x k)) =
      tensorPow (∑ y, (p y : ℂ) • M y) m := by
  ext i j
  simp only [tensorPow, tensorProd, of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  apply Finset.sum_congr rfl
  intro x _
  push_cast
  rw [Finset.prod_mul_distrib]

end TP

/-! ## Hölder -/

theorem trace_ud_mul_ud (V U : Matrix.unitaryGroup n ℂ) (x y : n → ℝ) :
    (ud V x * ud U y).trace.re =
      ∑ i, ∑ j, x i * y j * ‖(star (V : Matrix n n ℂ) * (U : Matrix n n ℂ)) i j‖ ^ 2 := by
  set W := star (V : Matrix n n ℂ) * (U : Matrix n n ℂ) with hW
  have e : (ud V x * ud U y).trace = (diagonal (fun i => (x i : ℂ)) * W *
      diagonal (fun i => (y i : ℂ)) * star W).trace := by
    unfold ud
    rw [hW, star_mul, star_star]
    rw [show (V : Matrix n n ℂ) * diagonal (fun i => (x i : ℂ)) * star (V : Matrix n n ℂ) *
      ((U : Matrix n n ℂ) * diagonal (fun i => (y i : ℂ)) * star (U : Matrix n n ℂ)) =
      (V : Matrix n n ℂ) * (diagonal (fun i => (x i : ℂ)) * star (V : Matrix n n ℂ) *
      (U : Matrix n n ℂ) * diagonal (fun i => (y i : ℂ)) * star (U : Matrix n n ℂ)) by
        simp only [mul_assoc]]
    rw [trace_mul_comm]
    simp only [mul_assoc]
  rw [e]
  simp only [trace, diag_apply]
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl; intro i _
  rw [mul_apply, Complex.re_sum]
  apply Finset.sum_congr rfl; intro j _
  rw [mul_diagonal, diagonal_mul, Matrix.star_apply]
  have h1 : W i j * star (W i j) = ((‖W i j‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [show (x i : ℂ) * W i j * (y j : ℂ) * star (W i j) =
    (x i : ℂ) * (y j : ℂ) * (W i j * star (W i j)) by ring, h1]
  simp only [← Complex.ofReal_mul, Complex.ofReal_re]

theorem unitary_row (U : Matrix.unitaryGroup n ℂ) (i : n) :
    ∑ j, ‖(U : Matrix n n ℂ) i j‖ ^ 2 = 1 := by
  have h := congrFun (congrFun (Unitary.coe_mul_star_self U) i) i
  rw [mul_apply, one_apply_eq] at h
  have h2 : ∀ j, (U : Matrix n n ℂ) i j * star (U : Matrix n n ℂ) j i =
      ((‖(U : Matrix n n ℂ) i j‖ ^ 2 : ℝ) : ℂ) := by
    intro j
    rw [Matrix.star_apply, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h3 : (∑ j, ((‖(U : Matrix n n ℂ) i j‖ ^ 2 : ℝ) : ℂ)) = 1 := by
    rw [← h]; apply Finset.sum_congr rfl; intro j _; exact (h2 j).symm
  exact_mod_cast h3

theorem unitary_col (U : Matrix.unitaryGroup n ℂ) (j : n) :
    ∑ i, ‖(U : Matrix n n ℂ) i j‖ ^ 2 = 1 := by
  have h := congrFun (congrFun (Unitary.coe_star_mul_self U) j) j
  rw [mul_apply, one_apply_eq] at h
  have h2 : ∀ i, star (U : Matrix n n ℂ) j i * (U : Matrix n n ℂ) i j =
      ((‖(U : Matrix n n ℂ) i j‖ ^ 2 : ℝ) : ℂ) := by
    intro i
    rw [Matrix.star_apply, Complex.star_def, mul_comm, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
  have h3 : (∑ i, ((‖(U : Matrix n n ℂ) i j‖ ^ 2 : ℝ) : ℂ)) = 1 := by
    rw [← h]; apply Finset.sum_congr rfl; intro i _; exact (h2 i).symm
  exact_mod_cast h3

theorem holder_ds (x s : n → ℝ) (w : n → n → ℝ) (hx : ∀ i, 0 ≤ x i) (hs : ∀ j, 0 ≤ s j)
    (hw : ∀ i j, 0 ≤ w i j) (hrow : ∀ i, ∑ j, w i j = 1) (hcol : ∀ j, ∑ i, w i j = 1)
    (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    ∑ i, ∑ j, x i * s j ^ t * w i j ≤
      (∑ i, x i ^ (1 / (1 - t))) ^ (1 - t) * (∑ j, s j) ^ t := by
  set p := 1 / (1 - t) with hp
  set q := 1 / t with hq
  have hp0 : 0 < p := by rw [hp]; apply div_pos one_pos; linarith
  have hq0 : 0 < q := by rw [hq]; exact div_pos one_pos ht0
  have hpq : p.HolderConjugate q := ⟨by rw [hp, hq]; simp, hp0, hq0⟩
  let f : n × n → ℝ := fun ij => x ij.1 * w ij.1 ij.2 ^ (1 - t)
  let g : n × n → ℝ := fun ij => s ij.2 ^ t * w ij.1 ij.2 ^ t
  have hfg : ∀ i j, x i * s j ^ t * w i j = f (i, j) * g (i, j) := by
    intro i j; simp only [f, g]
    have : w i j = w i j ^ (1 - t) * w i j ^ t := by
      rw [← Real.rpow_add' (hw i j) (by linarith)]; simp
    conv_lhs => rw [this]
    ring
  have hH := Real.inner_le_Lp_mul_Lq_of_nonneg (s := Finset.univ) (f := f) (g := g) hpq
    (fun ij _ => mul_nonneg (hx _) (Real.rpow_nonneg (hw _ _) _))
    (fun ij _ => mul_nonneg (Real.rpow_nonneg (hs _) _) (Real.rpow_nonneg (hw _ _) _))
  have hsum1 : ∑ i, ∑ j, x i * s j ^ t * w i j = ∑ ij : n × n, f ij * g ij := by
    rw [← Finset.univ_product_univ, Finset.sum_product]
    simp only [hfg]
  have hsumf : ∑ ij : n × n, f ij ^ p = ∑ i, x i ^ p := by
    rw [← Finset.univ_product_univ, Finset.sum_product]
    apply Finset.sum_congr rfl; intro i _
    calc ∑ j, f (i, j) ^ p = ∑ j, x i ^ p * w i j := by
          apply Finset.sum_congr rfl; intro j _
          simp only [f]
          rw [Real.mul_rpow (hx i) (Real.rpow_nonneg (hw i j) _), ← Real.rpow_mul (hw i j)]
          rw [show (1 - t) * p = 1 by
            rw [hp, mul_one_div, div_self (by linarith : (0:ℝ) < 1 - t).ne']]
          simp
      _ = x i ^ p := by rw [← Finset.mul_sum, hrow i, mul_one]
  have hsumg : ∑ ij : n × n, g ij ^ q = ∑ j, s j := by
    rw [← Finset.univ_product_univ, Finset.sum_product_right]
    apply Finset.sum_congr rfl; intro j _
    calc ∑ i, g (i, j) ^ q = ∑ i, s j * w i j := by
          apply Finset.sum_congr rfl; intro i _
          simp only [g]
          rw [Real.mul_rpow (Real.rpow_nonneg (hs j) _) (Real.rpow_nonneg (hw i j) _),
            ← Real.rpow_mul (hs j), ← Real.rpow_mul (hw i j)]
          rw [show t * q = 1 by rw [hq, mul_one_div, div_self ht0.ne']]
          simp
      _ = s j := by rw [← Finset.mul_sum, hcol j, mul_one]
  rw [hsum1]
  calc _ ≤ _ := hH
    _ = _ := by
      rw [hsumf, hsumg]
      congr 2
      · rw [hp]; field_simp
      · rw [hq]; field_simp

/-- matrix Hölder: `Tr[X σ^t] ≤ (Tr X^{1/(1-t)})^{1-t} (Tr σ)^t`. -/
theorem holder_trace (X σ : Matrix n n ℂ) (hX : X.PosSemidef) (hσ : σ.PosSemidef)
    (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    (X * cfc (fun x : ℝ => x ^ t) σ).trace.re ≤
      ((cfc (fun x : ℝ => x ^ (1 / (1 - t))) X).trace.re) ^ (1 - t) * (σ.trace.re) ^ t := by
  set V := hX.1.eigenvectorUnitary
  set U := hσ.1.eigenvectorUnitary
  have hXe : X = ud V hX.1.eigenvalues := herm_ud hX.1
  have hσe : σ = ud U hσ.1.eigenvalues := herm_ud hσ.1
  have hc1 : cfc (fun x : ℝ => x ^ t) σ = ud U (fun j => hσ.1.eigenvalues j ^ t) :=
    cfc_udiag _ hσ.1 U _ hσe _
  have hc2 : cfc (fun x : ℝ => x ^ (1 / (1 - t))) X =
      ud V (fun j => hX.1.eigenvalues j ^ (1 / (1 - t))) := cfc_udiag _ hX.1 V _ hXe _
  have hs1 : σ.trace.re = ∑ j, hσ.1.eigenvalues j := by
    conv_lhs => rw [hσe]
    rw [trace_ud, Complex.re_sum]; simp
  rw [hc1, hc2, trace_ud, Complex.re_sum, hs1]
  simp only [Complex.ofReal_re]
  conv_lhs => rw [hXe]
  rw [trace_ud_mul_ud]
  set W := star (V : Matrix n n ℂ) * (U : Matrix n n ℂ)
  have hWU : W ∈ Matrix.unitaryGroup n ℂ := Submonoid.mul_mem _ (Unitary.star_mem V.2) U.2
  exact holder_ds hX.1.eigenvalues hσ.1.eigenvalues (fun i j => ‖W i j‖ ^ 2)
    hX.eigenvalues_nonneg hσ.eigenvalues_nonneg (fun i j => by positivity)
    (fun i => unitary_row ⟨W, hWU⟩ i) (fun j => unitary_col ⟨W, hWU⟩ j) t ht0 ht1


/-! ## permutation operators and universal states -/

section Perm
variable {D : Type} [Fintype D] [DecidableEq D] {m : ℕ}

def permM (π : Equiv.Perm (Fin m)) : Matrix (Fin m → D) (Fin m → D) ℂ :=
  of fun f g => if g = f ∘ π then 1 else 0

theorem permM_mul (π τ : Equiv.Perm (Fin m)) :
    (permM π : Matrix (Fin m → D) (Fin m → D) ℂ) * permM τ = permM (π * τ) := by
  ext f h
  simp only [permM, mul_apply, of_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, if_true, Equiv.Perm.coe_mul]
  rfl

theorem permM_one : (permM (1 : Equiv.Perm (Fin m)) : Matrix (Fin m → D) (Fin m → D) ℂ) = 1 := by
  ext f g
  simp only [permM, of_apply, one_apply, Equiv.Perm.coe_one, Function.comp_id]
  by_cases h : f = g
  · simp [h]
  · simp [h, Ne.symm h]

theorem permM_conjTranspose (π : Equiv.Perm (Fin m)) :
    (permM π : Matrix (Fin m → D) (Fin m → D) ℂ)ᴴ = permM π⁻¹ := by
  ext f g
  simp only [permM, conjTranspose_apply, of_apply]
  have : (f = g ∘ π) ↔ (g = f ∘ ⇑π⁻¹) := by
    constructor
    · rintro rfl; funext i; simp
    · rintro rfl; funext i; simp
  by_cases h : f = g ∘ π
  · rw [if_pos h, if_pos (this.mp h)]; simp
  · rw [if_neg h, if_neg (fun h' => h (this.mpr h'))]; simp

theorem permM_mulVec (π : Equiv.Perm (Fin m)) (w : (Fin m → D) → ℂ) (f : Fin m → D) :
    ((permM π : Matrix (Fin m → D) (Fin m → D) ℂ) *ᵥ w) f = w (f ∘ π) := by
  simp only [permM, mulVec, dotProduct, of_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq']
  simp

theorem trace_permM_conj (π τ : Equiv.Perm (Fin m)) :
    (permM (τ * π * τ⁻¹) : Matrix (Fin m → D) (Fin m → D) ℂ).trace =
      (permM π : Matrix (Fin m → D) (Fin m → D) ℂ).trace := by
  rw [← permM_mul, ← permM_mul, trace_mul_cycle, permM_mul (D := D) τ⁻¹ τ, inv_mul_cancel,
    permM_one, one_mul]

end Perm

section Group
variable {K : Type} [Fintype K] [DecidableEq K] {m : ℕ}

/-- the stabilizer of a colouring -/
def Gc (c : Fin m → K) : Finset (Equiv.Perm (Fin m)) :=
  Finset.univ.filter (fun π => c ∘ π = c)

theorem mem_Gc {c : Fin m → K} {π : Equiv.Perm (Fin m)} : π ∈ Gc c ↔ c ∘ π = c := by
  simp [Gc]

theorem one_mem_Gc (c : Fin m → K) : (1 : Equiv.Perm (Fin m)) ∈ Gc c := by
  rw [mem_Gc]; rfl

theorem mul_mem_Gc {c : Fin m → K} {π τ : Equiv.Perm (Fin m)} (hπ : π ∈ Gc c) (hτ : τ ∈ Gc c) :
    π * τ ∈ Gc c := by
  rw [mem_Gc] at *
  rw [Equiv.Perm.coe_mul, ← Function.comp_assoc, hπ, hτ]

theorem inv_mem_Gc {c : Fin m → K} {π : Equiv.Perm (Fin m)} (hπ : π ∈ Gc c) : π⁻¹ ∈ Gc c := by
  rw [mem_Gc] at *
  funext i
  have := congrFun hπ (π⁻¹ i)
  simp only [Function.comp_apply, Equiv.Perm.inv_def, Equiv.apply_symm_apply] at this
  simp only [Function.comp_apply, Equiv.Perm.inv_def]
  exact this.symm

theorem card_Gc_pos (c : Fin m → K) : 0 < (Gc c).card :=
  Finset.card_pos.mpr ⟨1, one_mem_Gc c⟩

end Group

section Xi
variable {K : Type} [Fintype K] [DecidableEq K] {D : Type} [Fintype D] [DecidableEq D] {m : ℕ}

/-- the averaging projector over the stabilizer of `c` -/
noncomputable def Xi (c : Fin m → K) : Matrix (Fin m → D) (Fin m → D) ℂ :=
  (1 / ((Gc c).card : ℂ)) • ∑ π ∈ Gc c, permM π

theorem sum_Gc_reindex_mul (c : Fin m → K) {π : Equiv.Perm (Fin m)} (hπ : π ∈ Gc c)
    (F : Equiv.Perm (Fin m) → Matrix (Fin m → D) (Fin m → D) ℂ) :
    ∑ τ ∈ Gc c, F (π * τ) = ∑ τ ∈ Gc c, F τ := by
  apply Finset.sum_nbij' (fun τ => π * τ) (fun τ => π⁻¹ * τ)
  · intro τ hτ; exact mul_mem_Gc hπ hτ
  · intro τ hτ; exact mul_mem_Gc (inv_mem_Gc hπ) hτ
  · intro τ _; simp
  · intro τ _; simp
  · intro τ _; rfl

theorem Xi_herm (c : Fin m → K) : (Xi c : Matrix (Fin m → D) (Fin m → D) ℂ)ᴴ = Xi c := by
  unfold Xi
  rw [conjTranspose_smul, conjTranspose_sum]
  simp only [permM_conjTranspose]
  congr 1
  · simp
  · apply Finset.sum_nbij' (fun τ => τ⁻¹) (fun τ => τ⁻¹)
    · intro τ hτ; exact inv_mem_Gc hτ
    · intro τ hτ; exact inv_mem_Gc hτ
    · intro τ _; simp
    · intro τ _; simp
    · intro τ _; rfl

theorem Xi_idem (c : Fin m → K) :
    (Xi c : Matrix (Fin m → D) (Fin m → D) ℂ) * Xi c = Xi c := by
  unfold Xi
  rw [smul_mul_smul_comm, Finset.sum_mul_sum]
  have h1 : ∑ π ∈ Gc c, ∑ τ ∈ Gc c,
      (permM π : Matrix (Fin m → D) (Fin m → D) ℂ) * permM τ =
      ∑ π ∈ Gc c, ∑ τ ∈ Gc c, (permM τ : Matrix (Fin m → D) (Fin m → D) ℂ) := by
    apply Finset.sum_congr rfl
    intro π hπ
    simp only [permM_mul]
    exact sum_Gc_reindex_mul c hπ (fun τ => permM τ)
  rw [h1, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  have hG : ((Gc c).card : ℂ) ≠ 0 := by exact_mod_cast (card_Gc_pos c).ne'
  congr 1
  field_simp

theorem Xi_mulVec_fix (c : Fin m → K) (w : (Fin m → D) → ℂ)
    (hw : ∀ π ∈ Gc c, ∀ f, w (f ∘ π) = w f) :
    (Xi c : Matrix (Fin m → D) (Fin m → D) ℂ) *ᵥ w = w := by
  unfold Xi
  rw [smul_mulVec, sum_mulVec]
  funext f
  simp only [Pi.smul_apply, Finset.sum_apply, permM_mulVec, smul_eq_mul]
  rw [Finset.sum_congr rfl (fun π hπ => hw π hπ f), Finset.sum_const, nsmul_eq_mul]
  have hG : ((Gc c).card : ℂ) ≠ 0 := by exact_mod_cast (card_Gc_pos c).ne'
  field_simp

theorem Xi_psd (c : Fin m → K) : (Xi c : Matrix (Fin m → D) (Fin m → D) ℂ).PosSemidef := by
  have h := posSemidef_conjTranspose_mul_self (Xi c : Matrix (Fin m → D) (Fin m → D) ℂ)
  rwa [Xi_herm, Xi_idem] at h

/-- domination of a rank-one projector onto an invariant unit vector -/
theorem Xi_sub_proj_psd (c : Fin m → K) (w : (Fin m → D) → ℂ)
    (hw : ∀ π ∈ Gc c, ∀ f, w (f ∘ π) = w f) (hn : star w ⬝ᵥ w = 1) :
    ((Xi c : Matrix (Fin m → D) (Fin m → D) ℂ) - vecMulVec w (star w)).PosSemidef := by
  set P : Matrix (Fin m → D) (Fin m → D) ℂ := 1 - vecMulVec w (star w) with hP
  have hPh : Pᴴ = P := by
    rw [hP, conjTranspose_sub, conjTranspose_one, conjTranspose_vecMulVec, star_star]
  have hPP : P * P = P := by
    rw [hP, sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, vecMulVec_mul_vecMulVec, hn,
      one_smul]
    abel
  have hX := Xi_herm (D := D) c
  have hXX := Xi_idem (D := D) c
  have hXw := Xi_mulVec_fix (D := D) c w hw
  have h1 : (Xi c : Matrix (Fin m → D) (Fin m → D) ℂ)ᴴ * (Pᴴ * P) * Xi c =
      (Xi c : Matrix (Fin m → D) (Fin m → D) ℂ) - vecMulVec w (star w) := by
    have hvX : star w ᵥ* (Xi c : Matrix (Fin m → D) (Fin m → D) ℂ) = star w := by
      conv_lhs => rw [← hX]
      rw [← star_mulVec, hXw]
    rw [hPh, hPP, hX, hP, mul_sub, sub_mul, mul_one, hXX, mul_vecMulVec, hXw,
      vecMulVec_mul, hvX]
  rw [← h1]
  exact (posSemidef_conjTranspose_mul_self P).conjTranspose_mul_mul_same _

end Xi


/-! ## partial trace, domination, trace bound, commutation -/

section PTr
variable {B : Type} [Fintype B] [DecidableEq B] {m : ℕ}

def zipF (a b : Fin m → B) : Fin m → B × B := fun k => (a k, b k)

def ptr2 (M : Matrix (Fin m → B × B) (Fin m → B × B) ℂ) : Matrix (Fin m → B) (Fin m → B) ℂ :=
  of fun a a' => ∑ b : Fin m → B, M (zipF a b) (zipF a' b)

def insK (b : Fin m → B) : Matrix (Fin m → B × B) (Fin m → B) ℂ :=
  of fun f a => if f = zipF a b then 1 else 0

theorem ptr2_eq_sum (M : Matrix (Fin m → B × B) (Fin m → B × B) ℂ) :
    ptr2 M = ∑ b : Fin m → B, (insK b : Matrix (Fin m → B × B) (Fin m → B) ℂ)ᴴ * M *
      (insK b : Matrix (Fin m → B × B) (Fin m → B) ℂ) := by
  ext a a'
  simp only [ptr2, of_apply, Matrix.sum_apply, mul_apply, conjTranspose_apply, insK]
  apply Finset.sum_congr rfl; intro b _
  simp [Finset.sum_ite_eq']

theorem ptr2_psd {M : Matrix (Fin m → B × B) (Fin m → B × B) ℂ} (hM : M.PosSemidef) :
    (ptr2 M).PosSemidef := by
  rw [ptr2_eq_sum]
  apply Finset.sum_induction _ (fun N : Matrix (Fin m → B) (Fin m → B) ℂ => N.PosSemidef)
  · intro x y hx hy; exact hx.add hy
  · exact PosSemidef.zero
  · intro b _; exact hM.conjTranspose_mul_mul_same _

theorem ptr2_sub (M N : Matrix (Fin m → B × B) (Fin m → B × B) ℂ) :
    ptr2 (M - N) = ptr2 M - ptr2 N := by
  ext a a'; simp [ptr2, Finset.sum_sub_distrib]

theorem ptr2_smul (z : ℂ) (M : Matrix (Fin m → B × B) (Fin m → B × B) ℂ) :
    ptr2 (z • M) = z • ptr2 M := by
  ext a a'; simp [ptr2, Finset.mul_sum]

theorem ptr2_sum {ι : Type} (s : Finset ι) (M : ι → Matrix (Fin m → B × B) (Fin m → B × B) ℂ) :
    ptr2 (∑ i ∈ s, M i) = ∑ i ∈ s, ptr2 (M i) := by
  ext a a'; simp only [ptr2, of_apply, Matrix.sum_apply]; rw [Finset.sum_comm]

theorem trace_ptr2 (M : Matrix (Fin m → B × B) (Fin m → B × B) ℂ) :
    (ptr2 M).trace = M.trace := by
  simp only [trace, diag_apply, ptr2, of_apply]
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow (Fin m) (fun _ => B) (fun _ => B)).symm
    _ _ (fun ab => rfl)

theorem ptr2_permM (π : Equiv.Perm (Fin m)) :
    ptr2 (permM (D := B × B) π) = (permM (D := B) π).trace • permM (D := B) π := by
  ext a a'
  simp only [ptr2, permM, of_apply, Matrix.smul_apply, trace, diag_apply, smul_eq_mul]
  have key : ∀ b : Fin m → B, (zipF a' b = zipF a b ∘ π) ↔ (a' = a ∘ π ∧ b = b ∘ π) := by
    intro b; constructor
    · intro h
      constructor
      · funext k; have := congrFun h k; simp only [zipF, Function.comp_apply, Prod.mk.injEq] at this
        exact this.1
      · funext k; have := congrFun h k; simp only [zipF, Function.comp_apply, Prod.mk.injEq] at this
        exact this.2
    · rintro ⟨h1, h2⟩; funext k
      simp only [zipF, Function.comp_apply]
      rw [congrFun h1 k, congrFun h2 k]; rfl
  simp_rw [key]
  by_cases ha : a' = a ∘ π
  · simp [ha]
  · simp [ha]

end PTr

section Dom
variable {K : Type} [Fintype K] [DecidableEq K] {B : Type} [Fintype B] [DecidableEq B] {m : ℕ}

theorem sqrt_mul_sqrt_density (R : Matrix B B ℂ) (hR : R.PosSemidef) :
    cfc Real.sqrt R * (cfc Real.sqrt R)ᴴ = R ∧ (cfc Real.sqrt R).IsHermitian := by
  have hRe := herm_ud hR.1
  have hs : cfc Real.sqrt R = ud hR.1.eigenvectorUnitary (fun i => Real.sqrt (hR.1.eigenvalues i)) :=
    cfc_udiag _ hR.1 _ _ hRe _
  have hh : (cfc Real.sqrt R).IsHermitian := hs ▸ ud_herm _ _
  refine ⟨?_, hh⟩
  rw [hh.eq, hs, ud_mul]
  conv_rhs => rw [hRe]
  congr 1
  funext i
  exact Real.mul_self_sqrt (hR.eigenvalues_nonneg i)

/-- the product purification vector -/
noncomputable def purVec (R : Fin m → Matrix B B ℂ) : (Fin m → B × B) → ℂ :=
  fun f => ∏ k, (cfc Real.sqrt (R k)) (f k).1 (f k).2

theorem ptr2_purVec (R : Fin m → Matrix B B ℂ) (hR : ∀ k, (R k).PosSemidef) :
    ptr2 (vecMulVec (purVec R) (star (purVec R))) = UnivCorrDetect.tensorProd R := by
  ext a a'
  simp only [ptr2, vecMulVec_apply, Pi.star_apply, purVec, zipF, UnivCorrDetect.tensorProd,
    of_apply, star_prod, ← Finset.prod_mul_distrib]
  have hps := Finset.prod_univ_sum (fun _ : Fin m => (Finset.univ : Finset B))
    (fun k β => cfc Real.sqrt (R k) (a k) β * star (cfc Real.sqrt (R k) (a' k) β))
  rw [Fintype.piFinset_univ] at hps
  rw [← hps]
  apply Finset.prod_congr rfl
  intro k _
  have h := (sqrt_mul_sqrt_density (R k) (hR k)).1
  have := congrFun (congrFun h (a k)) (a' k)
  rw [← this, mul_apply]
  simp [conjTranspose_apply]

theorem purVec_norm (R : Fin m → Matrix B B ℂ) (hR : ∀ k, QAlgorithms.IsDensityMatrix (R k)) :
    star (purVec R) ⬝ᵥ purVec R = 1 := by
  simp only [dotProduct, Pi.star_apply, purVec, star_prod, ← Finset.prod_mul_distrib]
  have hps := Finset.prod_univ_sum (fun _ : Fin m => (Finset.univ : Finset (B × B)))
    (fun k e => star (cfc Real.sqrt (R k) e.1 e.2) * cfc Real.sqrt (R k) e.1 e.2)
  rw [Fintype.piFinset_univ] at hps
  rw [← hps]
  apply Finset.prod_eq_one
  intro k _
  have h := (sqrt_mul_sqrt_density (R k) (hR k).1)
  have htr := (hR k).2
  rw [← h.1] at htr
  rw [← htr, trace, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro α _
  simp only [diag_apply, mul_apply, conjTranspose_apply]
  apply Finset.sum_congr rfl; intro β _
  ring

theorem purVec_inv (c : Fin m → K) (R0 : K → Matrix B B ℂ) :
    ∀ π ∈ Gc c, ∀ f, purVec (fun k => R0 (c k)) (f ∘ π) = purVec (fun k => R0 (c k)) f := by
  intro π hπ f
  rw [mem_Gc] at hπ
  simp only [purVec, Function.comp_apply]
  have h2 : ∀ k, cfc Real.sqrt (R0 (c k)) (f (π k)).1 (f (π k)).2 =
      (fun j => cfc Real.sqrt (R0 (c j)) (f j).1 (f j).2) (π k) := fun k => by
    simp only []; rw [show c (π k) = c k from congrFun hπ k]
  rw [Finset.prod_congr rfl (fun k _ => h2 k)]
  exact Equiv.prod_comp π (fun j => cfc Real.sqrt (R0 (c j)) (f j).1 (f j).2)

/-- domination `ρ^{x} ≤ Tr(Ξ_x) σ^x`, in the form `ptr2 Ξ_c - ⊗ R0(c k) ≥ 0`. -/
theorem domination (c : Fin m → K) (R0 : K → Matrix B B ℂ)
    (hR : ∀ y, QAlgorithms.IsDensityMatrix (R0 y)) :
    (ptr2 (Xi (D := B × B) c) - UnivCorrDetect.tensorProd (fun k => R0 (c k))).PosSemidef := by
  rw [← ptr2_purVec (fun k => R0 (c k)) (fun k => (hR (c k)).1), ← ptr2_sub]
  exact ptr2_psd (Xi_sub_proj_psd c _ (purVec_inv c R0)
    (purVec_norm _ (fun k => hR (c k))))

end Dom


/-! ## counting and commutation -/

section Count
variable {K : Type} [Fintype K] [DecidableEq K] {D : Type} [Fintype D] [DecidableEq D] {m : ℕ}

/-- joint type count -/
def kap (c : Fin m → K) (f : Fin m → D) : K × D → Fin (m + 1) :=
  fun v => ⟨(Finset.univ.filter (fun i => c i = v.1 ∧ f i = v.2)).card,
    Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (by simp))⟩

theorem trans_of_kap {c : Fin m → K} {f g : Fin m → D} (h : kap c g = kap c f) :
    ∃ π ∈ Gc c, g = f ∘ π := by
  classical
  let F : Fin m → K × D := fun i => (c i, f i)
  let G' : Fin m → K × D := fun i => (c i, g i)
  have hcard : ∀ v, Fintype.card {i // G' i = v} = Fintype.card {i // F i = v} := by
    intro v
    rw [Fintype.card_subtype, Fintype.card_subtype]
    have := congrArg Fin.val (congrFun h v)
    simp only [kap] at this
    convert this using 2 <;> ext i <;> simp [F, G', Prod.ext_iff]
  let e : ∀ v, {i // G' i = v} ≃ {i // F i = v} := fun v => Fintype.equivOfCardEq (hcard v)
  let π : Equiv.Perm (Fin m) := Equiv.ofFiberEquiv e
  have hπ : ∀ i, F (π i) = G' i := fun i => Equiv.ofFiberEquiv_map e i
  refine ⟨π, ?_, ?_⟩
  · rw [mem_Gc]; funext i; exact congrArg Prod.fst (hπ i)
  · funext i; exact (congrArg Prod.snd (hπ i)).symm

theorem stab_mul_class_le (c : Fin m → K) (f : Fin m → D) :
    ((Gc c).filter (fun σ : Equiv.Perm (Fin m) => f = f ∘ ⇑σ)).card *
      (Finset.univ.filter (fun g => kap c g = kap c f)).card ≤ (Gc c).card := by
  classical
  have hch : ∀ g ∈ Finset.univ.filter (fun g => kap c g = kap c f), ∃ π ∈ Gc c, g = f ∘ π :=
    fun g hg => trans_of_kap (Finset.mem_filter.mp hg).2
  choose! pg hpg using hch
  rw [← Finset.card_product]
  have ex : ∀ z ∈ ((Gc c).filter (fun σ : Equiv.Perm (Fin m) => f = f ∘ ⇑σ)) ×ˢ
      (Finset.univ.filter (fun g => kap c g = kap c f)), f ∘ ⇑(z.1 * pg z.2) = z.2 := by
    intro z hz
    rw [Finset.mem_product] at hz
    rw [Equiv.Perm.coe_mul, ← Function.comp_assoc, ← (Finset.mem_filter.mp hz.1).2,
      ← (hpg z.2 hz.2).2]
  apply Finset.card_le_card_of_injOn (fun x => x.1 * pg x.2)
  · intro x hx
    have hx' := Finset.mem_product.mp hx
    exact mul_mem_Gc (Finset.mem_filter.mp hx'.1).1 (hpg x.2 hx'.2).1
  · intro x hx y hy hxy
    have h2 : x.2 = y.2 := by
      rw [← ex x hx, ← ex y hy]
      simp only at hxy
      rw [hxy]
    have h1 : x.1 = y.1 := by
      simp only at hxy
      rw [h2] at hxy
      exact mul_right_cancel hxy
    exact Prod.ext h1 h2

theorem trace_permM (π : Equiv.Perm (Fin m)) :
    (permM (D := D) π).trace =
      ((Finset.univ.filter (fun f : Fin m → D => f = f ∘ π)).card : ℂ) := by
  simp [trace, permM, Finset.sum_boole]

theorem sum_inv_class_le (c : Fin m → K) :
    ∑ f : Fin m → D, (1 / ((Finset.univ.filter (fun g => kap c g = kap c f)).card : ℝ)) ≤
      ((m : ℝ) + 1) ^ (Fintype.card K * Fintype.card D) := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ (kap c)]
  calc ∑ v : K × D → Fin (m + 1), ∑ f ∈ Finset.univ.filter (fun f => kap c f = v),
        (1 / ((Finset.univ.filter (fun g => kap c g = kap c f)).card : ℝ))
      ≤ ∑ v : K × D → Fin (m + 1), (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro v _
        rw [Finset.sum_congr rfl (fun f hf => by rw [(Finset.mem_filter.mp hf).2])]
        rw [Finset.sum_const, nsmul_eq_mul]
        by_cases h0 : (Finset.univ.filter (fun g => kap c g = v)).card = 0
        · rw [h0]; simp
        · rw [mul_one_div, div_self (by exact_mod_cast h0)]
    _ = ((m : ℝ) + 1) ^ (Fintype.card K * Fintype.card D) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_prod,
          Fintype.card_fin]
        simp

theorem trace_Xi (c : Fin m → K) :
    (Xi (D := D) c).trace = ((((∑ π ∈ Gc c,
      (Finset.univ.filter (fun f : Fin m → D => f = f ∘ π)).card : ℕ) : ℝ) /
        (Gc c).card : ℝ) : ℂ) := by
  unfold Xi
  rw [trace_smul, trace_sum]
  simp only [trace_permM, smul_eq_mul]
  push_cast
  ring

theorem trace_Xi_le (c : Fin m → K) :
    (((∑ π ∈ Gc c, (Finset.univ.filter (fun f : Fin m → D => f = f ∘ π)).card : ℕ) : ℝ) /
        (Gc c).card : ℝ) ≤ ((m : ℝ) + 1) ^ (Fintype.card K * Fintype.card D) := by
  classical
  have hG : (0 : ℝ) < (Gc c).card := by exact_mod_cast card_Gc_pos c
  have hswap : (∑ π ∈ Gc c, (Finset.univ.filter (fun f : Fin m → D => f = f ∘ π)).card) =
      ∑ f : Fin m → D, ((Gc c).filter (fun σ : Equiv.Perm (Fin m) => f = f ∘ ⇑σ)).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
  rw [hswap, div_le_iff₀ hG]
  calc ((∑ f : Fin m → D, ((Gc c).filter (fun σ : Equiv.Perm (Fin m) => f = f ∘ ⇑σ)).card : ℕ) : ℝ)
      ≤ ∑ f : Fin m → D, ((Gc c).card : ℝ) *
          (1 / ((Finset.univ.filter (fun g => kap c g = kap c f)).card : ℝ)) := by
        push_cast
        apply Finset.sum_le_sum
        intro f _
        have hpos : (0 : ℝ) < (Finset.univ.filter (fun g => kap c g = kap c f)).card := by
          exact_mod_cast Finset.card_pos.mpr ⟨f, by simp⟩
        rw [mul_one_div, le_div_iff₀ hpos]
        exact_mod_cast stab_mul_class_le c f
    _ = ((Gc c).card : ℝ) * ∑ f : Fin m → D,
          (1 / ((Finset.univ.filter (fun g => kap c g = kap c f)).card : ℝ)) := by
        rw [Finset.mul_sum]
    _ ≤ ((Gc c).card : ℝ) * ((m : ℝ) + 1) ^ (Fintype.card K * Fintype.card D) := by
        apply mul_le_mul_of_nonneg_left (sum_inv_class_le c) hG.le
    _ = _ := by ring

end Count

section Comm
variable {K : Type} [Fintype K] [DecidableEq K] {B : Type} [Fintype B] [DecidableEq B] {m : ℕ}

theorem ptr2_Xi_eq (c : Fin m → K) :
    ptr2 (Xi (D := B × B) c) = (1 / ((Gc c).card : ℂ)) •
      ∑ π ∈ Gc c, (permM (D := B) π).trace • permM (D := B) π := by
  unfold Xi; rw [ptr2_smul, ptr2_sum]; simp only [ptr2_permM]

theorem commute_ptr2_Xi (c : Fin m → K) (M : Matrix (Fin m → B) (Fin m → B) ℂ)
    (hM : ∀ π ∈ Gc c, Commute M (permM π)) : Commute M (ptr2 (Xi (D := B × B) c)) := by
  rw [ptr2_Xi_eq]
  apply Commute.smul_right
  apply Commute.sum_right
  intro π hπ
  exact (hM π hπ).smul_right _

theorem tensorProd_commute_permM (c : Fin m → K) (R0 : K → Matrix B B ℂ)
    (π : Equiv.Perm (Fin m)) (hπ : π ∈ Gc c) :
    Commute (UnivCorrDetect.tensorProd (fun k => R0 (c k))) (permM π) := by
  rw [mem_Gc] at hπ
  ext f g
  simp only [mul_apply, permM, of_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq']
  rw [Finset.sum_eq_single (g ∘ ⇑π⁻¹)]
  · have hg : g = g ∘ ⇑π⁻¹ ∘ ⇑π := by funext i; simp
    rw [if_pos (by rw [← Function.comp_assoc] at hg; exact hg)]
    simp only [Finset.mem_univ, if_true, UnivCorrDetect.tensorProd, of_apply]
    symm
    have h2 : ∀ k, R0 (c k) (f (π k)) (g k) =
        (fun j => R0 (c j) (f j) (g (π⁻¹ j))) (π k) := fun k => by
      simp only [Equiv.Perm.inv_def, Equiv.symm_apply_apply]
      rw [show c (π k) = c k from congrFun hπ k]
    simp only [Function.comp_apply]
    rw [Finset.prod_congr rfl (fun k _ => h2 k)]
    exact Equiv.prod_comp π (fun j => R0 (c j) (f j) (g (π⁻¹ j)))
  · intro h _ hh
    rw [if_neg]
    intro hc
    apply hh
    rw [hc]; funext i; simp
  · simp

theorem permM_commute_ptr2_Xi_const (τ : Equiv.Perm (Fin m)) :
    Commute (permM (D := B) τ) (ptr2 (Xi (D := B × B) (fun _ : Fin m => ()))) := by
  rw [ptr2_Xi_eq]
  apply Commute.smul_right
  set S := ∑ π ∈ Gc (fun _ : Fin m => ()), (permM (D := B) π).trace • permM (D := B) π
  have hall : ∀ π : Equiv.Perm (Fin m), π ∈ Gc (fun _ : Fin m => ()) := fun π => by
    rw [mem_Gc]
  have hconj : permM (D := B) τ * S * permM τ⁻¹ = S := by
    simp only [S, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, permM_mul]
    apply Finset.sum_nbij' (fun π => τ * π * τ⁻¹) (fun π => τ⁻¹ * π * τ)
    · intro π _; exact hall _
    · intro π _; exact hall _
    · intro π _; group
    · intro π _; group
    · intro π _
      rw [trace_permM_conj]
  show permM τ * S = S * permM τ
  calc permM (D := B) τ * S = permM τ * S * (permM τ⁻¹ * permM τ) := by
        rw [permM_mul, inv_mul_cancel, permM_one, mul_one]
    _ = (permM τ * S * permM τ⁻¹) * permM τ := by simp only [mul_assoc]
    _ = S * permM τ := by rw [hconj]

theorem commute_sigma (c : Fin m → K) :
    Commute (ptr2 (Xi (D := B × B) c)) (ptr2 (Xi (D := B × B) (fun _ : Fin m => ()))) := by
  rw [ptr2_Xi_eq]
  apply Commute.smul_left
  apply Commute.sum_left
  intro π _
  exact (permM_commute_ptr2_Xi_const π).smul_left _

end Comm


/-! ## cq block structure -/

section CQ
variable {X B : Type} [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B]

open UnivCorrDetect

/-- block-diagonal matrix on `(X × B)^n` from blocks indexed by `x ∈ X^n` -/
def blk {n : ℕ} (M : (Fin n → X) → Matrix (Fin n → B) (Fin n → B) ℂ) :
    Matrix (Fin n → X × B) (Fin n → X × B) ℂ :=
  of fun i j => if (fun k => (i k).1) = (fun k => (j k).1) then
    M (fun k => (i k).1) (fun k => (i k).2) (fun k => (j k).2) else 0

def eqv (n : ℕ) : (Fin n → X × B) ≃ (Fin n → X) × (Fin n → B) :=
  Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => X) (fun _ => B)

theorem blk_sub {n : ℕ} (M N : (Fin n → X) → Matrix (Fin n → B) (Fin n → B) ℂ) :
    blk M - blk N = blk (fun x => M x - N x) := by
  ext i j; simp only [blk, of_apply, Matrix.sub_apply]; split_ifs <;> simp

theorem blk_one {n : ℕ} : blk (fun _ : Fin n → X => (1 : Matrix (Fin n → B) (Fin n → B) ℂ)) = 1 := by
  ext i j
  simp only [blk, of_apply, one_apply]
  by_cases h : (fun k => (i k).1) = (fun k => (j k).1)
  · rw [if_pos h]
    by_cases h2 : (fun k => (i k).2) = (fun k => (j k).2)
    · rw [if_pos h2, if_pos]; funext k; exact Prod.ext (congrFun h k) (congrFun h2 k)
    · rw [if_neg h2, if_neg]; intro h3; apply h2; rw [h3]
  · rw [if_neg h, if_neg]; intro h3; apply h; rw [h3]

def blkE {n : ℕ} (x : Fin n → X) : Matrix (Fin n → B) (Fin n → X × B) ℂ :=
  of fun b i => if (fun k => (i k).1) = x ∧ (fun k => (i k).2) = b then 1 else 0

theorem blkE_conj_apply {n : ℕ} (x : Fin n → X) (M : Matrix (Fin n → B) (Fin n → B) ℂ)
    (i j : Fin n → X × B) :
    ((blkE (B := B) x)ᴴ * M * blkE (B := B) x) i j =
      if (fun k => (i k).1) = x ∧ (fun k => (j k).1) = x then
        M (fun k => (i k).2) (fun k => (j k).2) else 0 := by
  have h1 : ∀ b', ((blkE (B := B) x)ᴴ * M) i b' =
      if (fun k => (i k).1) = x then M (fun k => (i k).2) b' else 0 := by
    intro b'
    rw [mul_apply]
    by_cases hx : (fun k => (i k).1) = x
    · rw [if_pos hx, Finset.sum_eq_single (fun k => (i k).2)]
      · simp [blkE, hx, conjTranspose_apply]
      · intro b _ hb; simp [blkE, Ne.symm hb, conjTranspose_apply]
      · simp
    · rw [if_neg hx]; apply Finset.sum_eq_zero; intro b _; simp [blkE, hx, conjTranspose_apply]
  rw [mul_apply]
  simp_rw [h1]
  by_cases hj : (fun k => (j k).1) = x
  · rw [Finset.sum_eq_single (fun k => (j k).2)]
    · by_cases hi : (fun k => (i k).1) = x <;> simp [blkE, hi, hj]
    · intro b _ hb; simp [blkE, Ne.symm hb]
    · simp
  · rw [if_neg (fun h => hj h.2)]; apply Finset.sum_eq_zero; intro b _; simp [blkE, hj]

theorem blk_eq_sum {n : ℕ} (M : (Fin n → X) → Matrix (Fin n → B) (Fin n → B) ℂ) :
    blk M = ∑ x, (blkE (B := B) x : Matrix (Fin n → B) (Fin n → X × B) ℂ)ᴴ * M x *
      blkE (B := B) x := by
  ext i j
  rw [Matrix.sum_apply]
  simp_rw [blkE_conj_apply]
  simp only [blk, of_apply]
  by_cases h : (fun k => (i k).1) = (fun k => (j k).1)
  · rw [if_pos h, Finset.sum_eq_single (fun k => (i k).1)]
    · rw [if_pos ⟨rfl, h.symm⟩]
    · intro x _ hx; rw [if_neg (fun h2 => hx h2.1.symm)]
    · simp
  · rw [if_neg h]; symm; apply Finset.sum_eq_zero; intro x _
    rw [if_neg (fun h2 => h (h2.1.trans h2.2.symm))]

theorem blkE_mul {n : ℕ} (x y : Fin n → X) :
    (blkE (B := B) x : Matrix (Fin n → B) (Fin n → X × B) ℂ) * (blkE (B := B) y)ᴴ =
      if x = y then 1 else 0 := by
  ext b b'
  simp only [blkE, mul_apply, conjTranspose_apply, of_apply]
  rw [Finset.sum_eq_single (fun k => (x k, b k))]
  · by_cases hxy : x = y
    · subst hxy
      by_cases hb : b = b'
      · subst hb; simp
      · simp [hb]
    · simp [hxy]
  · intro i _ hi
    have : ¬ ((fun k => (i k).1) = x ∧ (fun k => (i k).2) = b) := by
      rintro ⟨h1, h2⟩; apply hi; funext k; exact Prod.ext (congrFun h1 k) (congrFun h2 k)
    simp [this]
  · simp

theorem blk_mul {n : ℕ} (M N : (Fin n → X) → Matrix (Fin n → B) (Fin n → B) ℂ) :
    blk M * blk N = blk (fun x => M x * N x) := by
  rw [blk_eq_sum M, blk_eq_sum N, blk_eq_sum (fun x => M x * N x), Finset.sum_mul_sum]
  apply Finset.sum_congr rfl; intro x _
  rw [Finset.sum_eq_single x]
  · simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (blkE (B := B) x) (blkE (B := B) x)ᴴ, blkE_mul, if_pos rfl,
      Matrix.one_mul]
  · intro y _ hy
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (blkE (B := B) x) (blkE (B := B) y)ᴴ, blkE_mul, if_neg (Ne.symm hy)]
    simp
  · simp

theorem trace_blk {n : ℕ} (M : (Fin n → X) → Matrix (Fin n → B) (Fin n → B) ℂ) :
    (blk M).trace = ∑ x, (M x).trace := by
  rw [blk_eq_sum, trace_sum]
  apply Finset.sum_congr rfl; intro x _
  rw [trace_mul_cycle, blkE_mul, if_pos rfl, one_mul]

theorem blk_psd {n : ℕ} (M : (Fin n → X) → Matrix (Fin n → B) (Fin n → B) ℂ)
    (hM : ∀ x, (M x).PosSemidef) : (blk M).PosSemidef := by
  rw [blk_eq_sum]
  apply Finset.sum_induction _ (fun N : Matrix (Fin n → X × B) (Fin n → X × B) ℂ => N.PosSemidef)
  · intro x y hx hy; exact hx.add hy
  · exact PosSemidef.zero
  · intro x _; exact (hM x).conjTranspose_mul_mul_same _

theorem tensorPow_cqState (p : X → ℝ) (ρs : X → Matrix B B ℂ) (n : ℕ) :
    tensorPow (cqState p ρs) n =
      blk (fun x => ((∏ k, p (x k) : ℝ) : ℂ) • tensorProd (fun k => ρs (x k))) := by
  ext i j
  simp only [tensorPow, cqState, tensorProd, blk, of_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.prod_ite_zero]
  by_cases h : (fun k => (i k).1) = (fun k => (j k).1)
  · rw [if_pos (fun k _ => congrFun h k), if_pos h, Finset.prod_mul_distrib]; push_cast; rfl
  · rw [if_neg (fun hk => h (funext fun k => hk k (Finset.mem_univ k))), if_neg h]

theorem traceRight_cqState (p : X → ℝ) (ρs : X → Matrix B B ℂ)
    (hρ : ∀ x, QAlgorithms.IsDensityMatrix (ρs x)) (σ : Matrix B B ℂ) :
    QAlgorithms.traceRight (cqState p ρs) ⊗ₖ σ = cqState p (fun _ => σ) := by
  ext i j
  simp only [QAlgorithms.traceRight, cqState, kroneckerMap_apply, of_apply]
  by_cases h : i.1 = j.1
  · rw [if_pos h, h]
    simp only [if_true]
    have : ∑ x : B, (p j.1 : ℂ) * ρs j.1 x x = p j.1 := by
      rw [← Finset.mul_sum]
      have := (hρ j.1).2
      simp only [trace, diag_apply] at this
      rw [this, mul_one]
    rw [this]
  · rw [if_neg h]; simp [h]

end CQ


section Aux
variable {N : Type} [Fintype N] [DecidableEq N]

theorem cfc_rpow_psd {M : Matrix N N ℂ} (hM : M.PosSemidef) (s : ℝ) :
    (cfc (fun x : ℝ => x ^ s) M).PosSemidef := by
  rw [cfc_udiag _ hM.1 _ _ (herm_ud hM.1)]
  exact ud_psd _ _ (fun i => Real.rpow_nonneg (hM.eigenvalues_nonneg i) _)

theorem herm_trace_real {M : Matrix N N ℂ} (hM : M.IsHermitian) :
    M.trace = ((M.trace.re : ℝ) : ℂ) := by
  conv_lhs => rw [herm_ud hM]
  conv_rhs => rw [herm_ud hM]
  rw [trace_ud]; simp

theorem trace_re_mul_le_of_psd {ρ A B : Matrix N N ℂ} (hρ : ρ.PosSemidef)
    (h : (B - A).PosSemidef) : (ρ * A).trace.re ≤ (ρ * B).trace.re := by
  have := trace_psd_mul_nonneg hρ h
  rw [mul_sub, trace_sub, Complex.sub_re] at this
  linarith

theorem trace_re_mul_le_of_psd' {Q A B : Matrix N N ℂ} (hQ : Q.PosSemidef)
    (h : (B - A).PosSemidef) : (A * Q).trace.re ≤ (B * Q).trace.re := by
  have := trace_psd_mul_nonneg h hQ
  rw [sub_mul, trace_sub, Complex.sub_re] at this
  linarith

/-- the per-block type-I estimate -/
theorem typeI_block (ρ A Bm : Matrix N N ℂ) (hρ : ρ.PosSemidef) (hA : A.IsHermitian)
    (hB : Bm.PosSemidef) (hAB : Commute A Bm) (hρA : Commute ρ A)
    (εA : ℝ) (hεA : 0 < εA) (hApos : (A - (εA : ℂ) • 1).PosSemidef)
    (hdom : (A - ρ).PosSemidef) (c t : ℝ) (hc : 0 < c) (ht0 : 0 < t) (ht1 : t < 1) :
    (ρ * (1 - cfc (fun x : ℝ => if 0 ≤ x then (1:ℝ) else 0) (A - (c : ℂ) • Bm))).trace.re ≤
      c ^ t * (cfc (fun x : ℝ => x ^ (1 - t)) ρ * cfc (fun x : ℝ => x ^ t) Bm).trace.re := by
  obtain ⟨_, _, hJ1, _⟩ := j1 A Bm hA hB hAB εA hεA hApos c t hc ht0
  have h1 := trace_re_mul_le_of_psd hρ hJ1
  rw [mul_smul_comm, trace_smul, smul_eq_mul, Complex.re_ofReal_mul] at h1
  have hJ2 := j2 ρ A hρ hA hρA εA hεA hApos 1 one_pos (by simpa using hdom) t ht0 ht1
  have hBt := cfc_rpow_psd hB t
  have h2 := trace_re_mul_le_of_psd' hBt hJ2
  rw [Real.one_rpow, Complex.ofReal_one, one_smul] at h2
  have hct : 0 ≤ c ^ t := Real.rpow_nonneg hc.le t
  calc (ρ * (1 - cfc (fun x : ℝ => if 0 ≤ x then (1:ℝ) else 0) (A - (c : ℂ) • Bm))).trace.re
      ≤ c ^ t * (ρ * (cfc (fun x : ℝ => x ^ (-t)) A * cfc (fun x : ℝ => x ^ t) Bm)).trace.re := by
        convert h1 using 2
    _ ≤ c ^ t * (cfc (fun x : ℝ => x ^ (1 - t)) ρ * cfc (fun x : ℝ => x ^ t) Bm).trace.re := by
        apply mul_le_mul_of_nonneg_left _ hct
        rw [← Matrix.mul_assoc]
        exact h2

end Aux


/-! ## Sibson's optimal state -/

section SB
variable {X B : Type} [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B]
open UnivCorrDetect

theorem sum_prod_fst {F : X × B → ℂ} (a : X) (hF : ∀ k : X × B, k.1 ≠ a → F k = 0) :
    ∑ k : X × B, F k = ∑ c : B, F (a, c) := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
  · intro y _ hy; apply Finset.sum_eq_zero; intro c _; exact hF (y, c) hy
  · simp

/-- block unitary -/
noncomputable def cqU (U : X → Matrix.unitaryGroup B ℂ) : Matrix.unitaryGroup (X × B) ℂ :=
  ⟨of fun i j => if i.1 = j.1 then (U i.1 : Matrix B B ℂ) i.2 j.2 else 0, by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    rw [mul_apply, sum_prod_fst i.1 (fun k hk => by simp [of_apply, Ne.symm hk])]
    simp only [of_apply, Matrix.star_apply, if_true]
    by_cases h : i.1 = j.1
    · have hU := congrFun (congrFun (Unitary.coe_mul_star_self (U j.1)) i.2) j.2
      rw [mul_apply] at hU
      simp only [Unitary.coe_star] at hU
      simp only [h, if_true]
      rw [show (∑ c, (U j.1 : Matrix B B ℂ) i.2 c * star ((U j.1 : Matrix B B ℂ) j.2 c)) =
        ∑ c, (U j.1 : Matrix B B ℂ) i.2 c * (star (U j.1 : Matrix B B ℂ)) c j.2 from rfl, hU,
        one_apply, one_apply]
      by_cases h2 : i.2 = j.2
      · rw [if_pos h2, if_pos (Prod.ext h h2)]
      · rw [if_neg h2, if_neg (fun h3 => h2 (congrArg Prod.snd h3))]
    · rw [one_apply, if_neg (fun h3 => h (congrArg Prod.fst h3))]
      apply Finset.sum_eq_zero; intro c _
      rw [if_neg (Ne.symm h)]; simp⟩

theorem cqU_apply (U : X → Matrix.unitaryGroup B ℂ) (i j : X × B) :
    (cqU U : Matrix (X × B) (X × B) ℂ) i j =
      if i.1 = j.1 then (U i.1 : Matrix B B ℂ) i.2 j.2 else 0 := rfl

theorem cqState_ud (p : X → ℝ) (U : X → Matrix.unitaryGroup B ℂ) (d : X → B → ℝ) :
    cqState p (fun x => ud (U x) (d x)) = ud (cqU U) (fun i => p i.1 * d i.1 i.2) := by
  ext i j
  have lhs : cqState p (fun x => ud (U x) (d x)) i j = if i.1 = j.1 then (p i.1 : ℂ) *
      ∑ c, (U i.1 : Matrix B B ℂ) i.2 c * (d i.1 c : ℂ) * star ((U i.1 : Matrix B B ℂ) j.2 c)
      else 0 := by
    simp only [cqState, of_apply, ud, mul_apply, diagonal_apply, Matrix.star_apply]
    split_ifs with h
    · congr 1
      apply Finset.sum_congr rfl; intro c _
      rw [Finset.sum_eq_single c]
      · simp
      · intro c' _ hc'; simp [hc']
      · simp
    · rfl
  rw [lhs]
  simp only [ud, mul_apply, diagonal_apply, Matrix.star_apply, cqU_apply]
  rw [sum_prod_fst j.1 (fun k hk => by simp [Ne.symm hk])]
  simp only [if_true]
  have inner : ∀ c : B, (∑ k : X × B, (if i.1 = k.1 then (U i.1 : Matrix B B ℂ) i.2 k.2 else 0) *
      (if k = (j.1, c) then ((p k.1 * d k.1 k.2 : ℝ) : ℂ) else 0)) =
      if i.1 = j.1 then (U i.1 : Matrix B B ℂ) i.2 c * ((p j.1 * d j.1 c : ℝ) : ℂ) else 0 := by
    intro c
    rw [Finset.sum_eq_single (j.1, c)]
    · simp
    · intro k _ hk; simp [hk]
    · simp
  simp only [inner]
  split_ifs with h
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro c _
    rw [h]; push_cast; ring
  · simp

theorem cfc_cqState_rpow (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) (ρs : X → Matrix B B ℂ)
    (hρ : ∀ x, (ρs x).PosSemidef) (s : ℝ) (hs : 0 < s) :
    cfc (fun z : ℝ => z ^ s) (cqState p ρs) =
      cqState (fun x => p x ^ s) (fun x => cfc (fun z : ℝ => z ^ s) (ρs x)) := by
  have hρe : ρs = fun x => ud (hρ x).1.eigenvectorUnitary (hρ x).1.eigenvalues :=
    funext fun x => herm_ud (hρ x).1
  have hc : (fun x => cfc (fun z : ℝ => z ^ s) (ρs x)) =
      fun x => ud (hρ x).1.eigenvectorUnitary (fun b => (hρ x).1.eigenvalues b ^ s) :=
    funext fun x => cfc_udiag _ (hρ x).1 _ _ (herm_ud (hρ x).1) _
  rw [hc]
  conv_lhs => rw [hρe]
  rw [cqState_ud, cqState_ud]
  rw [cfc_udiag _ (ud_herm _ _) _ _ rfl]
  unfold ud
  congr 3
  funext i
  rw [Real.mul_rpow (hp _) ((hρ i.1).eigenvalues_nonneg _)]

theorem cqState_mul (a b : X → ℝ) (A Bm : X → Matrix B B ℂ) :
    cqState a A * cqState b Bm = cqState (fun x => a x * b x) (fun x => A x * Bm x) := by
  ext i j
  simp only [cqState, mul_apply, of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i.1]
  · simp only [if_true]
    by_cases h : i.1 = j.1
    · simp only [h, if_true, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro c _
      push_cast; ring
    · simp [h]
  · intro y _ hy; simp [Ne.symm hy]
  · simp

theorem trace_cqState (q : X → ℝ) (M : X → Matrix B B ℂ) :
    (cqState q M).trace = ∑ x, (q x : ℂ) * (M x).trace := by
  simp only [trace, diag_apply, cqState, of_apply, if_true, Fintype.sum_prod_type,
    Finset.mul_sum]

theorem cqState_mulVec (q : X → ℝ) (M : X → Matrix B B ℂ) (v : X × B → ℂ) (i : X × B) :
    (cqState q M *ᵥ v) i = (q i.1 : ℂ) * (M i.1 *ᵥ (fun b => v (i.1, b))) i.2 := by
  simp only [mulVec, dotProduct, cqState, of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i.1]
  · simp only [if_true, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro b _; ring
  · intro y _ hy; simp [Ne.symm hy]
  · simp

theorem ud_mulVec_zero {N : Type} [Fintype N] [DecidableEq N] (U : Matrix.unitaryGroup N ℂ)
    (x : N → ℝ) (w : N → ℂ) :
    ud U x *ᵥ w = 0 ↔ ∀ j, (x j : ℂ) * (star (U : Matrix N N ℂ) *ᵥ w) j = 0 := by
  have key : ud U x *ᵥ w = (U : Matrix N N ℂ) *ᵥ (diagonal (fun i => (x i : ℂ)) *ᵥ
      (star (U : Matrix N N ℂ) *ᵥ w)) := by
    unfold ud; simp only [mulVec_mulVec, Matrix.mul_assoc]
  rw [key]
  constructor
  · intro h j
    have h2 := congrArg (fun v => star (U : Matrix N N ℂ) *ᵥ v) h
    rw [mulVec_mulVec, su, one_mulVec, mulVec_zero] at h2
    have := congrFun h2 j
    rwa [mulVec_diagonal] at this
  · intro h
    have : diagonal (fun i => (x i : ℂ)) *ᵥ (star (U : Matrix N N ℂ) *ᵥ w) = 0 := by
      funext j; rw [mulVec_diagonal]; exact h j
    rw [this, mulVec_zero]

/-- support inclusion for the Sibson state -/
theorem supportLE_sibson (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) (ρs : X → Matrix B B ℂ)
    (hρ : ∀ x, (ρs x).PosSemidef) (α : ℝ) (hα : 0 < α)
    (V : Matrix.unitaryGroup B ℂ) (lam s : B → ℝ) (hlam : ∀ j, 0 ≤ lam j)
    (hS : ∑ y, (p y : ℂ) • cfc (fun z : ℝ => z ^ α) (ρs y) = ud V lam)
    (hs : ∀ j, s j = 0 → lam j = 0) :
    SupportLE (cqState p ρs) (cqState p (fun _ => ud V s)) := by
  intro v hv
  funext i
  rw [cqState_mulVec, Pi.zero_apply]
  by_cases hpx : p i.1 = 0
  · rw [hpx]; simp
  · set w : B → ℂ := fun b => v (i.1, b)
    have hσw : ud V s *ᵥ w = 0 := by
      funext b
      have := congrFun hv (i.1, b)
      rw [cqState_mulVec, Pi.zero_apply] at this
      exact (mul_eq_zero.mp this).resolve_left (by exact_mod_cast hpx)
    have hSw : ud V lam *ᵥ w = 0 := by
      rw [ud_mulVec_zero] at hσw ⊢
      intro j
      by_cases hsj : s j = 0
      · rw [hs j hsj]; simp
      · have := hσw j
        exact (mul_eq_zero.mp this).elim (fun h => absurd (by exact_mod_cast h) hsj)
          (fun h => by rw [h, mul_zero])
    have hq : star w ⬝ᵥ (ud V lam *ᵥ w) = 0 := by rw [hSw, dotProduct_zero]
    rw [← hS, sum_mulVec, dotProduct_sum] at hq
    have hterm : ∀ y ∈ Finset.univ, 0 ≤ star w ⬝ᵥ (((p y : ℂ) • cfc (fun z : ℝ => z ^ α) (ρs y)) *ᵥ w) := by
      intro y _
      rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
      exact mul_nonneg (by exact_mod_cast hp y)
        ((posSemidef_iff_dotProduct_mulVec.mp (cfc_rpow_psd (hρ y) α)).2 w)
    have hx0 := (Finset.sum_eq_zero_iff_of_nonneg hterm).mp hq i.1 (Finset.mem_univ _)
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at hx0
    have hx1 : star w ⬝ᵥ (cfc (fun z : ℝ => z ^ α) (ρs i.1) *ᵥ w) = 0 :=
      (mul_eq_zero.mp hx0).resolve_left (by exact_mod_cast hpx)
    have hx2 := ((cfc_rpow_psd (hρ i.1) α).dotProduct_mulVec_zero_iff w).mp hx1
    have hρe := herm_ud (hρ i.1).1
    rw [cfc_udiag _ (hρ i.1).1 _ _ hρe] at hx2
    have hx3 : ρs i.1 *ᵥ w = 0 := by
      rw [hρe, ud_mulVec_zero]
      have hx2' : ud (hρ i.1).1.eigenvectorUnitary (fun j => (hρ i.1).1.eigenvalues j ^ α) *ᵥ w
          = 0 := hx2
      rw [ud_mulVec_zero] at hx2'
      intro j
      have := hx2' j
      rcases mul_eq_zero.mp this with h | h
      · have h' : (hρ i.1).1.eigenvalues j ^ α = 0 := by exact_mod_cast h
        rw [Real.rpow_eq_zero ((hρ i.1).eigenvalues_nonneg j) hα.ne'] at h'
        rw [h']; simp
      · rw [h, mul_zero]
    rw [hx3]; simp

end SB


/-! ## main assembly -/



section Main
variable {X B : Type} [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B]
open UnivCorrDetect

noncomputable def Sx {n : ℕ} (x : Fin n → X) : Matrix (Fin n → B) (Fin n → B) ℂ :=
  ptr2 (Xi (D := B × B) x)

noncomputable def S0 (n : ℕ) : Matrix (Fin n → B) (Fin n → B) ℂ :=
  ptr2 (Xi (D := B × B) (fun _ : Fin n => ()))

noncomputable def testQ (a : ℝ) {n : ℕ} (x : Fin n → X) : Matrix (Fin n → B) (Fin n → B) ℂ :=
  cfc (fun z : ℝ => if 0 ≤ z then (1:ℝ) else 0)
    (Sx (B := B) x - (((2:ℝ) ^ ((n:ℝ) * a) : ℝ) : ℂ) • S0 n)

noncomputable def testP (a : ℝ) (n : ℕ) : Matrix (Fin n → X × B) (Fin n → X × B) ℂ :=
  blk (fun x => testQ (B := B) a x)

theorem Sx_psd {n : ℕ} (x : Fin n → X) : (Sx (B := B) x).PosSemidef := ptr2_psd (Xi_psd x)

theorem S0_psd (n : ℕ) : (S0 (B := B) n).PosSemidef := ptr2_psd (Xi_psd _)

theorem Sx_comm_S0 {n : ℕ} (x : Fin n → X) : Commute (Sx (B := B) x) (S0 n) := commute_sigma x

theorem trace_Sx_le {n : ℕ} (x : Fin n → X) :
    (Sx (B := B) x).trace.re ≤ ((n : ℝ) + 1) ^ (Fintype.card X * Fintype.card (B × B)) := by
  unfold Sx
  rw [trace_ptr2, trace_Xi, Complex.ofReal_re]
  exact trace_Xi_le x

theorem trace_S0_le (n : ℕ) :
    (S0 (B := B) n).trace.re ≤ ((n : ℝ) + 1) ^ (Fintype.card Unit * Fintype.card (B × B)) := by
  unfold S0
  rw [trace_ptr2, trace_Xi, Complex.ofReal_re]
  exact trace_Xi_le _

theorem Sx_pos [Nonempty B] {n : ℕ} (x : Fin n → X) :
    (Sx (B := B) x - (((1 / (Fintype.card B : ℝ)) ^ n : ℝ) : ℂ) • 1).PosSemidef := by
  have hd : (0 : ℝ) < Fintype.card B := by exact_mod_cast Fintype.card_pos
  set R0 : X → Matrix B B ℂ := fun _ => ((1 / (Fintype.card B : ℝ) : ℝ) : ℂ) • 1
  have hR : ∀ y, QAlgorithms.IsDensityMatrix (R0 y) := by
    intro y
    refine ⟨?_, ?_⟩
    · exact PosSemidef.one.smul (by exact_mod_cast (by positivity : (0:ℝ) ≤ 1 / (Fintype.card B : ℝ)))
    · simp only [R0, trace_smul, trace_one, smul_eq_mul]
      push_cast
      field_simp
  have h := domination x R0 hR
  have ht : tensorProd (fun k => R0 (x k)) =
      (((1 / (Fintype.card B : ℝ)) ^ n : ℝ) : ℂ) • (1 : Matrix (Fin n → B) (Fin n → B) ℂ) := by
    simp only [R0]
    rw [show (fun k : Fin n => ((1 / (Fintype.card B : ℝ) : ℝ) : ℂ) • (1 : Matrix B B ℂ)) =
      fun k => diagonal (fun _ => ((1 / (Fintype.card B : ℝ) : ℝ) : ℂ)) by
        funext k; rw [← diagonal_one, ← diagonal_smul]; congr 1; funext _; simp]
    rw [tensorProd_diagonal]
    rw [← diagonal_one, ← diagonal_smul]
    congr 1
    funext i
    simp
  rw [ht] at h
  exact h

theorem herm_sub_smul {N : Type} [Fintype N] {A Bm : Matrix N N ℂ} (hA : A.IsHermitian)
    (hB : Bm.IsHermitian) (r : ℝ) : (A - (r : ℂ) • Bm).IsHermitian := by
  unfold IsHermitian
  rw [conjTranspose_sub, conjTranspose_smul, hA.eq, hB.eq]
  simp [Complex.star_def, Complex.conj_ofReal]

theorem testQ_psd (a : ℝ) {n : ℕ} (x : Fin n → X) :
    (testQ (B := B) a x).PosSemidef ∧ (1 - testQ (B := B) a x).PosSemidef := by
  unfold testQ
  have hA : (Sx (B := B) x - (((2:ℝ) ^ ((n:ℝ) * a) : ℝ) : ℂ) • S0 n).IsHermitian :=
    herm_sub_smul (Sx_psd x).1 (S0_psd n).1 _
  rw [cfc_udiag _ hA _ _ (herm_ud hA)]
  constructor
  · exact ud_psd _ _ (fun i => by split_ifs <;> norm_num)
  · rw [← ud_one hA.eigenvectorUnitary]
    show (ud _ (fun _ => 1) - ud hA.eigenvectorUnitary
      (fun i => if 0 ≤ hA.eigenvalues i then (1:ℝ) else 0)).PosSemidef
    rw [ud_sub]
    exact ud_psd _ _ (fun i => by split_ifs <;> norm_num)

theorem testP_isTest (a : ℝ) (n : ℕ) : IsTest (testP (X := X) (B := B) a n) := by
  unfold testP
  refine ⟨blk_psd _ (fun x => (testQ_psd a x).1), ?_⟩
  rw [← blk_one, blk_sub]
  exact blk_psd _ (fun x => (testQ_psd a x).2)

theorem sum_iidProb (p : X → ℝ) (hp : IsProbVec p) (n : ℕ) :
    ∑ x : Fin n → X, ∏ k, p (x k) = 1 := by
  have h := Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset X)) (fun _ y => p y)
  rw [Fintype.piFinset_univ] at h
  rw [← h, hp.2]; simp

theorem traceLeft_cqState (p : X → ℝ) (ρs : X → Matrix B B ℂ) :
    QAlgorithms.traceLeft (cqState p ρs) = ∑ x, (p x : ℂ) • ρs x := by
  ext b b'
  simp [QAlgorithms.traceLeft, cqState, Matrix.sum_apply]

theorem rhoB_density (p : X → ℝ) (ρs : X → Matrix B B ℂ) (hp : IsProbVec p)
    (hρ : ∀ x, QAlgorithms.IsDensityMatrix (ρs x)) :
    QAlgorithms.IsDensityMatrix (QAlgorithms.traceLeft (cqState p ρs)) := by
  rw [traceLeft_cqState]
  refine ⟨?_, ?_⟩
  · apply Finset.sum_induction _ (fun N : Matrix B B ℂ => N.PosSemidef)
    · intro x y hx hy; exact hx.add hy
    · exact PosSemidef.zero
    · intro x _; exact (hρ x).1.smul (by exact_mod_cast hp.1 x)
  · rw [trace_sum]
    simp only [trace_smul, smul_eq_mul, (hρ _).2, mul_one]
    exact_mod_cast hp.2

theorem nonempty_of_density (p : X → ℝ) (ρs : X → Matrix B B ℂ) (hp : IsProbVec p)
    (hρ : ∀ x, QAlgorithms.IsDensityMatrix (ρs x)) : Nonempty B := by
  by_contra hB
  rw [not_nonempty_iff] at hB
  have hX : Nonempty X := by
    by_contra hX
    rw [not_nonempty_iff] at hX
    have := hp.2
    rw [Finset.univ_eq_empty, Finset.sum_empty] at this
    exact zero_ne_one this
  obtain ⟨x⟩ := hX
  have := (hρ x).2
  rw [trace, Finset.univ_eq_empty, Finset.sum_empty] at this
  exact zero_ne_one this

theorem typeII (a : ℝ) (p : X → ℝ) (ρs : X → Matrix B B ℂ) (hp : IsProbVec p)
    (hρ : ∀ x, QAlgorithms.IsDensityMatrix (ρs x)) (n : ℕ) :
    (tensorPow (QAlgorithms.traceRight (cqState p ρs) ⊗ₖ
        QAlgorithms.traceLeft (cqState p ρs)) n * testP (X := X) (B := B) a n).trace.re ≤
      ((n : ℝ) + 1) ^ (Fintype.card X * Fintype.card (B × B)) * (2 : ℝ) ^ (-((n : ℝ) * a)) := by
  haveI := nonempty_of_density p ρs hp hρ
  set ρB := QAlgorithms.traceLeft (cqState p ρs) with hρBdef
  have hρB : QAlgorithms.IsDensityMatrix ρB := rhoB_density p ρs hp hρ
  rw [traceRight_cqState p ρs hρ, tensorPow_cqState, testP, blk_mul, trace_blk, Complex.re_sum]
  set c := (2:ℝ) ^ ((n:ℝ) * a) with hcdef
  have hc : 0 < c := by positivity
  set M := ((n : ℝ) + 1) ^ (Fintype.card X * Fintype.card (B × B))
  have hd : (0 : ℝ) < Fintype.card B := by exact_mod_cast Fintype.card_pos
  have hε : (0 : ℝ) < (1 / (Fintype.card B : ℝ)) ^ n := by positivity
  have hx : ∀ x : Fin n → X, ((((∏ k, p (x k) : ℝ) : ℂ) • tensorProd (fun _ : Fin n => ρB)) *
      testQ (B := B) a x).trace.re ≤ (∏ k, p (x k)) * (c⁻¹ * M) := by
    intro x
    rw [smul_mul_assoc, trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
    apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg (fun k _ => hp.1 _))
    have hdom0 : (S0 (B := B) n - tensorProd (fun _ : Fin n => ρB)).PosSemidef :=
      domination (fun _ : Fin n => ()) (fun _ => ρB) (fun _ => hρB)
    have h1 := trace_re_mul_le_of_psd' (testQ_psd a x).1 hdom0
    obtain ⟨_, _, _, h2⟩ := j1 (Sx (B := B) x) (S0 n) (Sx_psd x).1 (S0_psd n) (Sx_comm_S0 x)
      _ hε (Sx_pos x) c 1 hc one_pos
    calc (tensorProd (fun _ : Fin n => ρB) * testQ (B := B) a x).trace.re
        ≤ (S0 (B := B) n * testQ (B := B) a x).trace.re := h1
      _ ≤ c⁻¹ * (Sx (B := B) x).trace.re := h2
      _ ≤ c⁻¹ * M := mul_le_mul_of_nonneg_left (trace_Sx_le x) (inv_nonneg.mpr hc.le)
  calc ∑ x : Fin n → X, ((((∏ k, p (x k) : ℝ) : ℂ) • tensorProd (fun _ : Fin n => ρB)) *
        testQ (B := B) a x).trace.re
      ≤ ∑ x : Fin n → X, (∏ k, p (x k)) * (c⁻¹ * M) := Finset.sum_le_sum (fun x _ => hx x)
    _ = c⁻¹ * M := by rw [← Finset.sum_mul, sum_iidProb p hp n, one_mul]
    _ = M * (2 : ℝ) ^ (-((n : ℝ) * a)) := by rw [Real.rpow_neg (by norm_num), hcdef]; ring

theorem sibson (p : X → ℝ) (ρs : X → Matrix B B ℂ) (hp : IsProbVec p)
    (hρ : ∀ x, QAlgorithms.IsDensityMatrix (ρs x)) (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) (y : ℝ)
    (hy : (y : EReal) ≤ petzRenyiMI (1 - t) (cqState p ρs)) :
    ((cfc (fun z : ℝ => z ^ (1 / (1 - t)))
      (∑ x, (p x : ℂ) • cfc (fun z : ℝ => z ^ (1 - t)) (ρs x))).trace.re) ^ (1 - t) ≤
      (2:ℝ) ^ (-(t * y)) := by
  set α := 1 - t with hαdef
  have hα0 : 0 < α := by linarith
  have hα1 : α < 1 := by linarith
  set S := ∑ x, (p x : ℂ) • cfc (fun z : ℝ => z ^ α) (ρs x) with hSdef
  have hSpsd : S.PosSemidef := by
    apply Finset.sum_induction _ (fun N : Matrix B B ℂ => N.PosSemidef)
    · intro x y hx hy; exact hx.add hy
    · exact PosSemidef.zero
    · intro x _; exact (cfc_rpow_psd (hρ x).1 _).smul (by exact_mod_cast hp.1 x)
  set V := hSpsd.1.eigenvectorUnitary
  set lam := hSpsd.1.eigenvalues
  have hSe : S = ud V lam := herm_ud hSpsd.1
  have hlam : ∀ j, 0 ≤ lam j := hSpsd.eigenvalues_nonneg
  have hR : cfc (fun z : ℝ => z ^ (1 / α)) S = ud V (fun j => lam j ^ (1 / α)) :=
    cfc_udiag _ hSpsd.1 V _ hSe _
  set T := ∑ j, lam j ^ (1 / α) with hTdef
  have hTr : (cfc (fun z : ℝ => z ^ (1 / α)) S).trace.re = T := by
    rw [hR, trace_ud, Complex.re_sum]; simp [hTdef]
  rw [hTr]
  have hT0 : 0 ≤ T := Finset.sum_nonneg (fun j _ => Real.rpow_nonneg (hlam j) _)
  rcases hT0.eq_or_lt with hT | hT
  · rw [← hT, Real.zero_rpow hα0.ne']; positivity
  set s : B → ℝ := fun j => lam j ^ (1 / α) / T with hsdef
  set σs := ud V s with hσsdef
  have hs0 : ∀ j, 0 ≤ s j := fun j => div_nonneg (Real.rpow_nonneg (hlam j) _) hT.le
  have hσpsd : σs.PosSemidef := ud_psd V s hs0
  have hσ : QAlgorithms.IsDensityMatrix σs := by
    refine ⟨hσpsd, ?_⟩
    rw [hσsdef, trace_ud]
    simp only [hsdef]
    rw [← Complex.ofReal_sum, ← Finset.sum_div, ← hTdef, div_self hT.ne']
    simp
  have hs : ∀ j, s j = 0 → lam j = 0 := by
    intro j hj
    simp only [hsdef] at hj
    rcases div_eq_zero_iff.mp hj with h | h
    · exact (Real.rpow_eq_zero (hlam j) (by positivity)).mp h
    · exact absurd h hT.ne'
  have hsupp := supportLE_sibson p hp.1 ρs (fun x => (hρ x).1) α hα0 V lam s hlam
    (by rw [← hSdef]; exact hSe) hs
  have hreal : ∀ l : ℝ, 0 ≤ l → l * (l ^ (1 / α) / T) ^ (1 - α) = l ^ (1 / α) / T ^ (1 - α) := by
    intro l hl
    rcases hl.eq_or_lt with h0 | hpos
    · rw [← h0, Real.zero_rpow (by positivity)]; simp
    · rw [Real.div_rpow (Real.rpow_nonneg hl _) hT.le, ← Real.rpow_mul hl, mul_div_assoc']
      congr 1
      have h1 : (1:ℝ) + 1 / α * (1 - α) = 1 / α := by field_simp; ring
      rw [show l ^ (1 / α) = l ^ ((1:ℝ) + 1 / α * (1 - α)) by rw [h1],
        Real.rpow_add hpos, Real.rpow_one]
  have hval : (cfc (fun z : ℝ => z ^ α) (cqState p ρs) *
      cfc (fun z : ℝ => z ^ (1 - α)) (QAlgorithms.traceRight (cqState p ρs) ⊗ₖ σs)).trace.re =
      T ^ α := by
    rw [traceRight_cqState p ρs hρ, cfc_cqState_rpow p hp.1 ρs (fun x => (hρ x).1) α hα0,
      cfc_cqState_rpow p hp.1 (fun _ => σs) (fun _ => hσpsd) (1 - α) (by linarith),
      cqState_mul, trace_cqState]
    have hpp : ∀ x, p x ^ α * p x ^ (1 - α) = p x := by
      intro x
      rw [← Real.rpow_add' (hp.1 x) (by ring_nf; norm_num)]
      simp
    simp only [hpp]
    have hlin : ∑ x, (p x : ℂ) * (cfc (fun z : ℝ => z ^ α) (ρs x) *
        cfc (fun z : ℝ => z ^ (1 - α)) σs).trace =
        (S * cfc (fun z : ℝ => z ^ (1 - α)) σs).trace := by
      rw [hSdef, Finset.sum_mul, trace_sum]
      apply Finset.sum_congr rfl; intro x _
      rw [smul_mul_assoc, trace_smul, smul_eq_mul]
    rw [hlin, hSe, cfc_udiag _ (ud_herm V s) V s rfl, show (V : Matrix B B ℂ) *
        diagonal (fun i => ((s i ^ (1 - α) : ℝ) : ℂ)) * star (V : Matrix B B ℂ) =
        ud V (fun i => s i ^ (1 - α)) from rfl, ud_mul, trace_ud, Complex.re_sum]
    simp only [Complex.ofReal_re, hsdef]
    rw [Finset.sum_congr rfl (fun j _ => hreal (lam j) (hlam j)), ← Finset.sum_div, ← hTdef]
    rw [Real.rpow_sub hT, Real.rpow_one, div_div_eq_mul_div, mul_div_cancel_left₀ _ hT.ne']
  have hle : petzRenyiMI α (cqState p ρs) ≤
      petzRenyi α (cqState p ρs) (QAlgorithms.traceRight (cqState p ρs) ⊗ₖ σs) := by
    unfold petzRenyiMI
    exact iInf_le (fun σ : {σ : Matrix B B ℂ // QAlgorithms.IsDensityMatrix σ} =>
      petzRenyi α (cqState p ρs) (QAlgorithms.traceRight (cqState p ρs) ⊗ₖ σ.1)) ⟨σs, hσ⟩
  have heq : petzRenyi α (cqState p ρs) (QAlgorithms.traceRight (cqState p ρs) ⊗ₖ σs) =
      (((1 / (α - 1)) * Real.logb 2 (T ^ α) : ℝ) : EReal) := by
    unfold petzRenyi
    rw [if_pos (Or.inl ⟨hα0, hα1, Or.inl (by rw [traceRight_cqState p ρs hρ]; exact hsupp)⟩),
      hval]
  have hy2 : y ≤ (1 / (α - 1)) * Real.logb 2 (T ^ α) := by
    have := hy.trans (hle.trans_eq heq)
    exact_mod_cast this
  have hTα : 0 < T ^ α := Real.rpow_pos_of_pos hT α
  have hlog : Real.logb 2 (T ^ α) ≤ -(t * y) := by
    have hα1' : α - 1 = -t := by rw [hαdef]; ring
    rw [hα1'] at hy2
    have h3 := mul_le_mul_of_nonneg_left hy2 ht0.le
    rw [show t * (1 / -t * Real.logb 2 (T ^ α)) = - Real.logb 2 (T ^ α) by
      field_simp] at h3
    linarith
  exact (Real.logb_le_iff_le_rpow (by norm_num) hTα).mp hlog

theorem typeI (a : ℝ) (p : X → ℝ) (ρs : X → Matrix B B ℂ) (hp : IsProbVec p)
    (hρ : ∀ x, QAlgorithms.IsDensityMatrix (ρs x)) (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) (n : ℕ)
    (y : ℝ) (hy : (y : EReal) ≤ petzRenyiMI (1 - t) (cqState p ρs)) :
    (tensorPow (cqState p ρs) n * (1 - testP (X := X) (B := B) a n)).trace.re ≤
      ((n : ℝ) + 1) ^ (Fintype.card Unit * Fintype.card (B × B)) *
        (2 : ℝ) ^ ((n : ℝ) * t * (a - y)) := by
  haveI := nonempty_of_density p ρs hp hρ
  rw [tensorPow_cqState, testP, ← blk_one, blk_sub, blk_mul, trace_blk, Complex.re_sum]
  set c := (2:ℝ) ^ ((n:ℝ) * a) with hcdef
  have hc : 0 < c := by positivity
  have hd : (0 : ℝ) < Fintype.card B := by exact_mod_cast Fintype.card_pos
  have hε : (0 : ℝ) < (1 / (Fintype.card B : ℝ)) ^ n := by positivity
  set M0 := ((n : ℝ) + 1) ^ (Fintype.card Unit * Fintype.card (B × B)) with hM0
  -- per-block
  have hx : ∀ x : Fin n → X, ((((∏ k, p (x k) : ℝ) : ℂ) • tensorProd (fun k => ρs (x k))) *
      (1 - testQ (B := B) a x)).trace.re ≤ (∏ k, p (x k)) * (c ^ t *
        (cfc (fun z : ℝ => z ^ (1 - t)) (tensorProd (fun k => ρs (x k))) *
          cfc (fun z : ℝ => z ^ t) (S0 (B := B) n)).trace.re) := by
    intro x
    rw [smul_mul_assoc, trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
    apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg (fun k _ => hp.1 _))
    have hρx : (tensorProd (fun k => ρs (x k))).PosSemidef :=
      tensorProd_psd _ (fun k => (hρ (x k)).1)
    have hcomm : Commute (tensorProd (fun k => ρs (x k))) (Sx (B := B) x) :=
      commute_ptr2_Xi x _ (fun π hπ => tensorProd_commute_permM x ρs π hπ)
    exact typeI_block _ _ _ hρx (Sx_psd x).1 (S0_psd n) (Sx_comm_S0 x) hcomm _ hε (Sx_pos x)
      (domination x ρs hρ) c t hc ht0 ht1
  -- the sum
  set S := ∑ y, (p y : ℂ) • cfc (fun z : ℝ => z ^ (1 - t)) (ρs y) with hSdef
  have hSpsd : S.PosSemidef := by
    apply Finset.sum_induction _ (fun N : Matrix B B ℂ => N.PosSemidef)
    · intro x y hx hy; exact hx.add hy
    · exact PosSemidef.zero
    · intro x _; exact (cfc_rpow_psd (hρ x).1 _).smul (by exact_mod_cast hp.1 x)
  have hsum : ∑ x : Fin n → X, (∏ k, p (x k)) *
      (cfc (fun z : ℝ => z ^ (1 - t)) (tensorProd (fun k => ρs (x k))) *
        cfc (fun z : ℝ => z ^ t) (S0 (B := B) n)).trace.re =
      (tensorPow S n * cfc (fun z : ℝ => z ^ t) (S0 (B := B) n)).trace.re := by
    rw [← sum_tensorProd, Finset.sum_mul, trace_sum, Complex.re_sum]
    apply Finset.sum_congr rfl; intro x _
    rw [cfc_tensorProd_rpow _ (fun k => (hρ (x k)).1), smul_mul_assoc, trace_smul, smul_eq_mul,
      Complex.re_ofReal_mul]
  have hHol := holder_trace (tensorPow S n) (S0 (B := B) n)
    (tensorProd_psd (fun _ : Fin n => S) (fun _ => hSpsd)) (S0_psd n) t ht0 ht1
  have hpow : cfc (fun z : ℝ => z ^ (1 / (1 - t))) (tensorPow S n) =
      tensorPow (cfc (fun z : ℝ => z ^ (1 / (1 - t))) S) n :=
    cfc_tensorProd_rpow (fun _ : Fin n => S) (fun _ => hSpsd) _
  have hS' := cfc_rpow_psd hSpsd (1 / (1 - t))
  set T := (cfc (fun z : ℝ => z ^ (1 / (1 - t))) S).trace.re with hT
  have hT0 : 0 ≤ T := by
    have h := hS'.trace_nonneg.1
    rw [Complex.zero_re] at h
    exact h
  have htrpow : (cfc (fun z : ℝ => z ^ (1 / (1 - t))) (tensorPow S n)).trace.re = T ^ n := by
    rw [hpow]
    show (tensorProd (fun _ : Fin n => cfc (fun z : ℝ => z ^ (1 / (1 - t))) S)).trace.re = T ^ n
    rw [trace_tensorProd, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      herm_trace_real hS'.1, ← Complex.ofReal_pow, Complex.ofReal_re]
  have hsib := sibson p ρs hp hρ t ht0 ht1 y hy
  have hS0tr := trace_S0_le (B := B) n
  have hS0nn : 0 ≤ (S0 (B := B) n).trace.re := by
    have h := (S0_psd (B := B) n).trace_nonneg.1
    rw [Complex.zero_re] at h
    exact h
  have hM01 : 1 ≤ M0 := by
    rw [hM0]; apply one_le_pow₀; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have hS0t : (S0 (B := B) n).trace.re ^ t ≤ M0 := by
    calc (S0 (B := B) n).trace.re ^ t ≤ M0 ^ t := Real.rpow_le_rpow hS0nn hS0tr ht0.le
      _ ≤ M0 ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le hM01 ht1.le
      _ = M0 := Real.rpow_one M0
  have hTn : (T ^ n) ^ (1 - t) = (T ^ (1 - t)) ^ n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hT0, mul_comm, Real.rpow_mul hT0, Real.rpow_natCast]
  have h2y : 0 ≤ (2:ℝ) ^ (-(t * y)) := by positivity
  have hTt : 0 ≤ T ^ (1 - t) := Real.rpow_nonneg hT0 _
  have hct : 0 ≤ c ^ t := Real.rpow_nonneg hc.le t
  calc ∑ x : Fin n → X, ((((∏ k, p (x k) : ℝ) : ℂ) • tensorProd (fun k => ρs (x k))) *
        (1 - testQ (B := B) a x)).trace.re
      ≤ ∑ x : Fin n → X, (∏ k, p (x k)) * (c ^ t *
        (cfc (fun z : ℝ => z ^ (1 - t)) (tensorProd (fun k => ρs (x k))) *
          cfc (fun z : ℝ => z ^ t) (S0 (B := B) n)).trace.re) :=
        Finset.sum_le_sum (fun x _ => hx x)
    _ = c ^ t * (tensorPow S n * cfc (fun z : ℝ => z ^ t) (S0 (B := B) n)).trace.re := by
        rw [← hsum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro x _; ring
    _ ≤ c ^ t * ((T ^ n) ^ (1 - t) * (S0 (B := B) n).trace.re ^ t) := by
        apply mul_le_mul_of_nonneg_left _ hct
        rw [← htrpow]; exact hHol
    _ ≤ c ^ t * (((2:ℝ) ^ (-(t * y))) ^ n * M0) := by
        apply mul_le_mul_of_nonneg_left _ hct
        rw [hTn]
        apply mul_le_mul (pow_le_pow_left₀ hTt hsib n) hS0t (Real.rpow_nonneg hS0nn _)
          (pow_nonneg h2y n)
    _ = M0 * (2 : ℝ) ^ ((n : ℝ) * t * (a - y)) := by
        rw [hcdef, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2), ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
        rw [mul_comm M0, ← mul_assoc, ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
        congr 2
        ring

end Main


/-! ## Proposition 8 infrastructure: n-copy Kronecker, partial traces, support -/

section KR
variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
open UnivCorrDetect

/-- `X ⊗ Y` on `A^n ⊗ B^n`, written on the register layout `(A × B)^n` -/
def kr {n : ℕ} (X : Matrix (Fin n → A) (Fin n → A) ℂ) (Y : Matrix (Fin n → B) (Fin n → B) ℂ) :
    Matrix (Fin n → A × B) (Fin n → A × B) ℂ :=
  (X ⊗ₖ Y).submatrix (eqv (X := A) (B := B) n) (eqv (X := A) (B := B) n)

theorem kr_apply {n : ℕ} (X : Matrix (Fin n → A) (Fin n → A) ℂ)
    (Y : Matrix (Fin n → B) (Fin n → B) ℂ) (i j : Fin n → A × B) :
    kr X Y i j = X (fun k => (i k).1) (fun k => (j k).1) * Y (fun k => (i k).2) (fun k => (j k).2) :=
  rfl

theorem kr_mul {n : ℕ} (X X' : Matrix (Fin n → A) (Fin n → A) ℂ)
    (Y Y' : Matrix (Fin n → B) (Fin n → B) ℂ) : kr X Y * kr X' Y' = kr (X * X') (Y * Y') := by
  unfold kr
  rw [submatrix_mul_equiv, mul_kronecker_mul]

theorem kr_conjTranspose {n : ℕ} (X : Matrix (Fin n → A) (Fin n → A) ℂ)
    (Y : Matrix (Fin n → B) (Fin n → B) ℂ) : (kr X Y)ᴴ = kr Xᴴ Yᴴ := by
  unfold kr
  rw [conjTranspose_submatrix, conjTranspose_kronecker]

theorem kr_one {n : ℕ} : kr (1 : Matrix (Fin n → A) (Fin n → A) ℂ)
    (1 : Matrix (Fin n → B) (Fin n → B) ℂ) = 1 := by
  unfold kr
  rw [one_kronecker_one, submatrix_one_equiv]

theorem kr_diagonal {n : ℕ} (x : (Fin n → A) → ℂ) (y : (Fin n → B) → ℂ) :
    kr (diagonal x) (diagonal y) =
      diagonal (fun i => x (fun k => (i k).1) * y (fun k => (i k).2)) := by
  unfold kr
  rw [diagonal_kronecker_diagonal, submatrix_diagonal_equiv]
  rfl

noncomputable def krU {n : ℕ} (U : Matrix.unitaryGroup (Fin n → A) ℂ)
    (V : Matrix.unitaryGroup (Fin n → B) ℂ) : Matrix.unitaryGroup (Fin n → A × B) ℂ :=
  ⟨kr (U : Matrix (Fin n → A) (Fin n → A) ℂ) (V : Matrix (Fin n → B) (Fin n → B) ℂ), by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, kr_conjTranspose, kr_mul,
      ← Matrix.star_eq_conjTranspose, ← Matrix.star_eq_conjTranspose,
      Matrix.mem_unitaryGroup_iff.mp U.2, Matrix.mem_unitaryGroup_iff.mp V.2, kr_one]⟩

theorem kr_ud {n : ℕ} (U : Matrix.unitaryGroup (Fin n → A) ℂ) (V : Matrix.unitaryGroup (Fin n → B) ℂ)
    (x : (Fin n → A) → ℝ) (y : (Fin n → B) → ℝ) :
    kr (ud U x) (ud V y) = ud (krU U V) (fun i => x (fun k => (i k).1) * y (fun k => (i k).2)) := by
  unfold ud
  rw [← kr_mul, ← kr_mul, kr_diagonal]
  have e2 : kr (star (U : Matrix (Fin n → A) (Fin n → A) ℂ)) (star (V : Matrix (Fin n → B) (Fin n → B) ℂ))
      = star ((krU U V : Matrix (Fin n → A × B) (Fin n → A × B) ℂ)) := by
    show _ = star (kr (U : Matrix (Fin n → A) (Fin n → A) ℂ) (V : Matrix (Fin n → B) (Fin n → B) ℂ))
    simp only [Matrix.star_eq_conjTranspose, kr_conjTranspose]
  rw [e2]
  congr 3
  funext i; push_cast; rfl

theorem kr_eq_ud {n : ℕ} {X : Matrix (Fin n → A) (Fin n → A) ℂ} {Y : Matrix (Fin n → B) (Fin n → B) ℂ}
    (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    kr X Y = ud (krU hX.eigenvectorUnitary hY.eigenvectorUnitary)
      (fun i => hX.eigenvalues (fun k => (i k).1) * hY.eigenvalues (fun k => (i k).2)) := by
  rw [← kr_ud, ← herm_ud hX, ← herm_ud hY]

theorem kr_psd {n : ℕ} {X : Matrix (Fin n → A) (Fin n → A) ℂ} {Y : Matrix (Fin n → B) (Fin n → B) ℂ}
    (hX : X.PosSemidef) (hY : Y.PosSemidef) : (kr X Y).PosSemidef := by
  rw [kr_eq_ud hX.1 hY.1]
  exact ud_psd _ _ (fun i => mul_nonneg (hX.eigenvalues_nonneg _) (hY.eigenvalues_nonneg _))

theorem cfc_kr_rpow {n : ℕ} {X : Matrix (Fin n → A) (Fin n → A) ℂ}
    {Y : Matrix (Fin n → B) (Fin n → B) ℂ} (hX : X.PosSemidef) (hY : Y.PosSemidef) (s : ℝ) :
    cfc (fun z : ℝ => z ^ s) (kr X Y) =
      kr (cfc (fun z : ℝ => z ^ s) X) (cfc (fun z : ℝ => z ^ s) Y) := by
  have hT := kr_eq_ud hX.1 hY.1
  rw [cfc_udiag _ (hT ▸ ud_herm _ _) _ _ hT, cfc_udiag _ hX.1 _ _ (herm_ud hX.1),
    cfc_udiag _ hY.1 _ _ (herm_ud hY.1)]
  rw [show (hX.1.eigenvectorUnitary : Matrix (Fin n → A) (Fin n → A) ℂ) *
      diagonal (fun i => ((hX.1.eigenvalues i ^ s : ℝ) : ℂ)) * star (hX.1.eigenvectorUnitary :
      Matrix (Fin n → A) (Fin n → A) ℂ) = ud hX.1.eigenvectorUnitary
        (fun i => hX.1.eigenvalues i ^ s) from rfl,
    show (hY.1.eigenvectorUnitary : Matrix (Fin n → B) (Fin n → B) ℂ) *
      diagonal (fun i => ((hY.1.eigenvalues i ^ s : ℝ) : ℂ)) * star (hY.1.eigenvectorUnitary :
      Matrix (Fin n → B) (Fin n → B) ℂ) = ud hY.1.eigenvectorUnitary
        (fun i => hY.1.eigenvalues i ^ s) from rfl, kr_ud]
  unfold ud
  congr 3
  funext i
  rw [Real.mul_rpow (hX.eigenvalues_nonneg _) (hY.eigenvalues_nonneg _)]

theorem trace_kr {n : ℕ} (X : Matrix (Fin n → A) (Fin n → A) ℂ)
    (Y : Matrix (Fin n → B) (Fin n → B) ℂ) : (kr X Y).trace = X.trace * Y.trace := by
  rw [← trace_kronecker]
  unfold kr
  simp only [trace, diag_apply, submatrix_apply]
  exact Equiv.sum_comp (eqv (X := A) (B := B) n) (fun p => (X ⊗ₖ Y) p p)

theorem kr_sub_left {n : ℕ} (X X' : Matrix (Fin n → A) (Fin n → A) ℂ)
    (Y : Matrix (Fin n → B) (Fin n → B) ℂ) : kr X Y - kr X' Y = kr (X - X') Y := by
  ext i j; rw [Matrix.sub_apply, kr_apply, kr_apply, kr_apply, Matrix.sub_apply]; ring

theorem tensorPow_kron (ρA : Matrix A A ℂ) (ρB : Matrix B B ℂ) (n : ℕ) :
    tensorPow (ρA ⊗ₖ ρB) n = kr (tensorPow ρA n) (tensorPow ρB n) := by
  ext i j
  simp only [tensorPow, kr_apply, of_apply, kroneckerMap_apply]
  rw [Finset.prod_mul_distrib]

theorem mul_permM_apply {D : Type} [Fintype D] [DecidableEq D] {n : ℕ}
    (M : Matrix (Fin n → D) (Fin n → D) ℂ) (π : Equiv.Perm (Fin n)) (i j : Fin n → D) :
    (M * (permM π : Matrix (Fin n → D) (Fin n → D) ℂ)) i j = M i (j ∘ ⇑π⁻¹) := by
  simp only [mul_apply, permM, of_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (j ∘ ⇑π⁻¹)]
  · rw [if_pos]; funext k; simp
  · intro l _ hl; rw [if_neg]; intro h; apply hl; rw [h]; funext k; simp
  · simp

theorem permM_mul_apply {D : Type} [Fintype D] [DecidableEq D] {n : ℕ}
    (M : Matrix (Fin n → D) (Fin n → D) ℂ) (π : Equiv.Perm (Fin n)) (i j : Fin n → D) :
    ((permM π : Matrix (Fin n → D) (Fin n → D) ℂ) * M) i j = M (i ∘ ⇑π) j := by
  simp only [mul_apply, permM, of_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq']; simp

theorem kr_commute_permM {n : ℕ} (X : Matrix (Fin n → A) (Fin n → A) ℂ)
    (Y : Matrix (Fin n → B) (Fin n → B) ℂ) (π : Equiv.Perm (Fin n))
    (hX : Commute X (permM π)) (hY : Commute Y (permM π)) :
    Commute (kr X Y) (permM π) := by
  ext i j
  rw [mul_permM_apply, permM_mul_apply, kr_apply, kr_apply]
  have h1 := congrFun (congrFun hX.eq (fun k => (i k).1)) (fun k => (j k).1)
  have h2 := congrFun (congrFun hY.eq (fun k => (i k).2)) (fun k => (j k).2)
  rw [mul_permM_apply, permM_mul_apply] at h1 h2
  exact congrArg₂ (· * ·) h1 h2

end KR

section KQ
variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

noncomputable def kronU (U : Matrix.unitaryGroup A ℂ) (V : Matrix.unitaryGroup B ℂ) :
    Matrix.unitaryGroup (A × B) ℂ :=
  ⟨(U : Matrix A A ℂ) ⊗ₖ (V : Matrix B B ℂ), kronecker_mem_unitary U.2 V.2⟩

theorem kron_ud (U : Matrix.unitaryGroup A ℂ) (V : Matrix.unitaryGroup B ℂ) (x : A → ℝ)
    (y : B → ℝ) : ud U x ⊗ₖ ud V y = ud (kronU U V) (fun i => x i.1 * y i.2) := by
  unfold ud
  rw [mul_kronecker_mul, mul_kronecker_mul, diagonal_kronecker_diagonal]
  have e2 : star (U : Matrix A A ℂ) ⊗ₖ star (V : Matrix B B ℂ) =
      star ((kronU U V : Matrix (A × B) (A × B) ℂ)) := by
    show _ = star ((U : Matrix A A ℂ) ⊗ₖ (V : Matrix B B ℂ))
    simp only [Matrix.star_eq_conjTranspose, conjTranspose_kronecker]
  rw [e2]
  congr 3
  funext i; push_cast; rfl

theorem cfc_kron_rpow {X : Matrix A A ℂ} {Y : Matrix B B ℂ} (hX : X.PosSemidef)
    (hY : Y.PosSemidef) (s : ℝ) :
    cfc (fun z : ℝ => z ^ s) (X ⊗ₖ Y) = cfc (fun z : ℝ => z ^ s) X ⊗ₖ cfc (fun z : ℝ => z ^ s) Y := by
  have hT : X ⊗ₖ Y = ud (kronU hX.1.eigenvectorUnitary hY.1.eigenvectorUnitary)
      (fun i => hX.1.eigenvalues i.1 * hY.1.eigenvalues i.2) := by
    rw [← kron_ud, ← herm_ud hX.1, ← herm_ud hY.1]
  rw [cfc_udiag _ (hT ▸ ud_herm _ _) _ _ hT, cfc_udiag _ hX.1 _ _ (herm_ud hX.1),
    cfc_udiag _ hY.1 _ _ (herm_ud hY.1)]
  rw [show (hX.1.eigenvectorUnitary : Matrix A A ℂ) *
      diagonal (fun i => ((hX.1.eigenvalues i ^ s : ℝ) : ℂ)) * star (hX.1.eigenvectorUnitary :
      Matrix A A ℂ) = ud hX.1.eigenvectorUnitary (fun i => hX.1.eigenvalues i ^ s) from rfl,
    show (hY.1.eigenvectorUnitary : Matrix B B ℂ) *
      diagonal (fun i => ((hY.1.eigenvalues i ^ s : ℝ) : ℂ)) * star (hY.1.eigenvectorUnitary :
      Matrix B B ℂ) = ud hY.1.eigenvectorUnitary (fun i => hY.1.eigenvalues i ^ s) from rfl,
    kron_ud]
  unfold ud
  congr 3
  funext i
  rw [Real.mul_rpow (hX.eigenvalues_nonneg _) (hY.eigenvalues_nonneg _)]

theorem traceRight_mul_one_kron (R : Matrix (A × B) (A × B) ℂ) (W : Matrix B B ℂ) (a a' : A) :
    QAlgorithms.traceRight (R * ((1 : Matrix A A ℂ) ⊗ₖ W)) a a' =
      ∑ b, ∑ b', R (a, b) (a', b') * W b' b := by
  simp only [QAlgorithms.traceRight, of_apply, mul_apply, kroneckerMap_apply, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro b _
  rw [Finset.sum_eq_single a']
  · simp [one_apply]
  · intro a'' _ h; apply Finset.sum_eq_zero; intro b'' _; simp [one_apply, h]
  · simp

/-- `Tr[R (X ⊗ W)] = Tr[Tr_B[R (1 ⊗ W)] X]` -/
theorem trace_mul_kron (R : Matrix (A × B) (A × B) ℂ) (X : Matrix A A ℂ) (W : Matrix B B ℂ) :
    (R * (X ⊗ₖ W)).trace =
      (QAlgorithms.traceRight (R * ((1 : Matrix A A ℂ) ⊗ₖ W)) * X).trace := by
  rw [trace, trace]
  simp only [diag_apply, mul_apply, traceRight_mul_one_kron, kroneckerMap_apply,
    Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a' _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro b _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro b' _
  ring

end KQ


section KQ2
variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
open UnivCorrDetect

def insB (b : B) : Matrix (A × B) A ℂ := of fun x a => if x = (a, b) then 1 else 0

theorem insB_conj_apply (M : Matrix (A × B) (A × B) ℂ) (b : B) (a a' : A) :
    ((insB b : Matrix (A × B) A ℂ)ᴴ * M * (insB b : Matrix (A × B) A ℂ)) a a' = M (a, b) (a', b) := by
  have h1 : ∀ y : A × B, ((insB b : Matrix (A × B) A ℂ)ᴴ * M) a y = M (a, b) y := by
    intro y
    rw [mul_apply, Finset.sum_eq_single (a, b)]
    · simp [insB, conjTranspose_apply]
    · intro x _ hx; simp [insB, conjTranspose_apply, hx]
    · simp
  rw [mul_apply]
  simp_rw [h1]
  rw [Finset.sum_eq_single (a', b)]
  · simp [insB]
  · intro x _ hx; simp [insB, hx]
  · simp

theorem traceRight_eq_sum (M : Matrix (A × B) (A × B) ℂ) :
    QAlgorithms.traceRight M = ∑ b : B, (insB b : Matrix (A × B) A ℂ)ᴴ * M *
      (insB b : Matrix (A × B) A ℂ) := by
  ext a a'
  rw [Matrix.sum_apply]
  simp_rw [insB_conj_apply]
  rfl

theorem traceRight_psd {M : Matrix (A × B) (A × B) ℂ} (hM : M.PosSemidef) :
    (QAlgorithms.traceRight M).PosSemidef := by
  rw [traceRight_eq_sum]
  apply Finset.sum_induction _ (fun N : Matrix A A ℂ => N.PosSemidef)
  · intro x y hx hy; exact hx.add hy
  · exact PosSemidef.zero
  · intro b _; exact hM.conjTranspose_mul_mul_same _

theorem traceRight_one_kron_mul (M : Matrix (A × B) (A × B) ℂ) (N : Matrix B B ℂ) (a a' : A) :
    QAlgorithms.traceRight (((1 : Matrix A A ℂ) ⊗ₖ N) * M) a a' =
      ∑ b, ∑ b', N b b' * M (a, b') (a', b) := by
  simp only [QAlgorithms.traceRight, of_apply, mul_apply, kroneckerMap_apply, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro b _
  rw [Finset.sum_eq_single a]
  · simp [one_apply]
  · intro a'' _ h; apply Finset.sum_eq_zero; intro b'' _; simp [one_apply, Ne.symm h]
  · simp

theorem traceRight_cycl (M : Matrix (A × B) (A × B) ℂ) (N : Matrix B B ℂ) :
    QAlgorithms.traceRight (M * ((1 : Matrix A A ℂ) ⊗ₖ N)) =
      QAlgorithms.traceRight (((1 : Matrix A A ℂ) ⊗ₖ N) * M) := by
  ext a a'
  rw [traceRight_mul_one_kron, traceRight_one_kron_mul, Finset.sum_comm]
  apply Finset.sum_congr rfl; intro b _
  apply Finset.sum_congr rfl; intro b' _
  ring

theorem traceRight_mul_one_kron_psd {R : Matrix (A × B) (A × B) ℂ} {W : Matrix B B ℂ}
    (hR : R.PosSemidef) (hW : W.PosSemidef) :
    (QAlgorithms.traceRight (R * ((1 : Matrix A A ℂ) ⊗ₖ W))).PosSemidef := by
  obtain ⟨hsq, hsh⟩ := sqrt_mul_sqrt_density W hW
  set Q := cfc Real.sqrt W
  have hQ : W = Q * Q := by rw [hsh.eq] at hsq; exact hsq.symm
  have h1 : (1 : Matrix A A ℂ) ⊗ₖ W = ((1 : Matrix A A ℂ) ⊗ₖ Q) * ((1 : Matrix A A ℂ) ⊗ₖ Q) := by
    rw [← mul_kronecker_mul, Matrix.one_mul, ← hQ]
  rw [h1, ← Matrix.mul_assoc, traceRight_cycl, ← Matrix.mul_assoc]
  apply traceRight_psd
  have hherm : ((1 : Matrix A A ℂ) ⊗ₖ Q)ᴴ = (1 : Matrix A A ℂ) ⊗ₖ Q := by
    rw [conjTranspose_kronecker, conjTranspose_one, hsh.eq]
  have := hR.conjTranspose_mul_mul_same ((1 : Matrix A A ℂ) ⊗ₖ Q)
  rwa [hherm] at this

theorem sum_AB {n : ℕ} (G : (Fin n → A × B) → ℂ) :
    ∑ i, G i = ∑ a : Fin n → A, ∑ b : Fin n → B, G (fun k => (a k, b k)) := by
  rw [← (eqv (X := A) (B := B) n).symm.sum_comp, Fintype.sum_prod_type]
  rfl

/-- `Tr[R^{⊗n} (X ⊗ W^{⊗n})] = Tr[Y^{⊗n} X]` with `Y = Tr_B[R (1 ⊗ W)]` -/
theorem trace_tensorPow_kr (R : Matrix (A × B) (A × B) ℂ) (W : Matrix B B ℂ) (n : ℕ)
    (X : Matrix (Fin n → A) (Fin n → A) ℂ) :
    (tensorPow R n * kr X (tensorPow W n)).trace =
      (tensorPow (QAlgorithms.traceRight (R * ((1 : Matrix A A ℂ) ⊗ₖ W))) n * X).trace := by
  have hY : ∀ a a' : Fin n → A,
      tensorPow (QAlgorithms.traceRight (R * ((1 : Matrix A A ℂ) ⊗ₖ W))) n a a' =
      ∑ b : Fin n → B, ∑ b' : Fin n → B,
        (∏ k, R (a k, b k) (a' k, b' k)) * ∏ k, W (b' k) (b k) := by
    intro a a'
    simp only [tensorPow, of_apply, traceRight_mul_one_kron]
    rw [Finset.prod_univ_sum (fun _ => (Finset.univ : Finset B))
      (fun k β => ∑ β', R (a k, β) (a' k, β') * W β' β), Fintype.piFinset_univ]
    apply Finset.sum_congr rfl; intro b _
    rw [Finset.prod_univ_sum (fun _ => (Finset.univ : Finset B))
      (fun k β' => R (a k, b k) (a' k, β') * W β' (b k)), Fintype.piFinset_univ]
    apply Finset.sum_congr rfl; intro b' _
    rw [Finset.prod_mul_distrib]
  rw [trace, trace]
  simp only [diag_apply, mul_apply, hY]
  rw [sum_AB]
  apply Finset.sum_congr rfl; intro a _
  simp_rw [sum_AB (fun j => tensorPow R n _ j * kr X (tensorPow W n) j _)]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a' _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro b _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro b' _
  simp only [tensorPow, of_apply, kr_apply]
  ring

end KQ2


section KQ3
variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
open UnivCorrDetect

theorem quad_slice (ρ : Matrix (A × B) (A × B) ℂ) (w : B → ℂ) (a : A) :
    star (fun x : A × B => if x.1 = a then w x.2 else 0) ⬝ᵥ
      (ρ *ᵥ (fun x : A × B => if x.1 = a then w x.2 else 0)) =
      ∑ b, ∑ b', star (w b) * ρ (a, b) (a, b') * w b' := by
  simp only [dotProduct, mulVec, Pi.star_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a]
  · simp only [if_true]
    apply Finset.sum_congr rfl; intro b _
    rw [Finset.mul_sum]
    rw [Finset.sum_eq_single a]
    · simp only [if_true, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro b' _; ring
    · intro a' _ ha'; simp [ha']
    · simp
  · intro a' _ ha'; simp [ha']
  · simp

theorem supportLE_kron (ρ : Matrix (A × B) (A × B) ℂ) (hρ : ρ.PosSemidef)
    (ρB : Matrix B B ℂ) (hρB : ρB.PosSemidef) (hmarg : QAlgorithms.traceLeft ρ = ρB)
    (U : Matrix.unitaryGroup A ℂ) (s : A → ℝ) (hs : ∀ a, 0 < s a) :
    SupportLE ρ (ud U s ⊗ₖ ρB) := by
  intro v hv
  set W := hρB.1.eigenvectorUnitary
  set r := hρB.1.eigenvalues
  have hρBe : ρB = ud W r := herm_ud hρB.1
  have h1 : ud U s ⊗ₖ ρB = ud (kronU U W) (fun i => s i.1 * r i.2) := by
    rw [hρBe, kron_ud]
  have h2 : (1 : Matrix A A ℂ) ⊗ₖ ρB = ud (kronU U W) (fun i => 1 * r i.2) := by
    rw [← ud_one U, hρBe, kron_ud]
  rw [h1, ud_mulVec_zero] at hv
  have hv2 : ((1 : Matrix A A ℂ) ⊗ₖ ρB) *ᵥ v = 0 := by
    rw [h2, ud_mulVec_zero]
    intro j
    rcases mul_eq_zero.mp (hv j) with h | h
    · have h' : s j.1 * r j.2 = 0 := by exact_mod_cast h
      rcases mul_eq_zero.mp h' with h'' | h''
      · exact absurd h'' (hs j.1).ne'
      · simp [h'']
    · rw [h, mul_zero]
  have hva : ∀ a, ρB *ᵥ (fun b => v (a, b)) = 0 := by
    intro a
    funext b
    have := congrFun hv2 (a, b)
    simp only [mulVec, dotProduct, kroneckerMap_apply, Fintype.sum_prod_type, Pi.zero_apply]
      at this ⊢
    rw [Finset.sum_eq_single a] at this
    · simpa using this
    · intro a' _ ha'; apply Finset.sum_eq_zero; intro b' _; simp [one_apply, Ne.symm ha']
    · simp
  have hstep3 : ∀ (w : B → ℂ), ρB *ᵥ w = 0 → ∀ a,
      ρ *ᵥ (fun x : A × B => if x.1 = a then w x.2 else 0) = 0 := by
    intro w hw a
    have hsum : ∑ a', star (fun x : A × B => if x.1 = a' then w x.2 else 0) ⬝ᵥ
        (ρ *ᵥ (fun x : A × B => if x.1 = a' then w x.2 else 0)) = 0 := by
      simp only [quad_slice]
      have hw2 : star w ⬝ᵥ (ρB *ᵥ w) = 0 := by rw [hw, dotProduct_zero]
      rw [← hmarg] at hw2
      simp only [dotProduct, mulVec, QAlgorithms.traceLeft, of_apply, Pi.star_apply,
        Finset.mul_sum, Finset.sum_mul] at hw2
      rw [← hw2, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro b _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro b' _
      apply Finset.sum_congr rfl; intro a' _
      ring
    have hnn : ∀ a' ∈ Finset.univ, 0 ≤ star (fun x : A × B => if x.1 = a' then w x.2 else 0) ⬝ᵥ
        (ρ *ᵥ (fun x : A × B => if x.1 = a' then w x.2 else 0)) :=
      fun a' _ => (posSemidef_iff_dotProduct_mulVec.mp hρ).2 _
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum a (Finset.mem_univ _)
    exact (hρ.dotProduct_mulVec_zero_iff _).mp h0
  have hvdec : v = ∑ a, (fun x : A × B => if x.1 = a then v (a, x.2) else 0) := by
    funext x
    rw [Finset.sum_apply, Finset.sum_eq_single x.1]
    · simp
    · intro a _ ha; simp [Ne.symm ha]
    · simp
  rw [hvdec, mulVec_sum]
  apply Finset.sum_eq_zero
  intro a _
  exact hstep3 _ (hva a) a

end KQ3


section Sib8
variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
open UnivCorrDetect

theorem sibson_sum (yv : A → ℝ) (hyv : ∀ a, 0 ≤ yv a) (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1)
    (hT : 0 < ∑ a, yv a ^ (1 / (1 - t))) :
    ∑ a, yv a * (yv a ^ (1 / (1 - t)) / ∑ a', yv a' ^ (1 / (1 - t))) ^ t =
      (∑ a, yv a ^ (1 / (1 - t))) ^ (1 - t) := by
  set T := ∑ a', yv a' ^ (1 / (1 - t)) with hTdef
  have hα0 : 0 < 1 - t := by linarith
  have hreal : ∀ l : ℝ, 0 ≤ l → l * (l ^ (1 / (1 - t)) / T) ^ t = l ^ (1 / (1 - t)) / T ^ t := by
    intro l hl
    rcases hl.eq_or_lt with h0 | hpos
    · rw [← h0, Real.zero_rpow (by positivity)]; simp
    · rw [Real.div_rpow (Real.rpow_nonneg hl _) hT.le, ← Real.rpow_mul hl, mul_div_assoc']
      congr 1
      have h1 : (1:ℝ) + 1 / (1 - t) * t = 1 / (1 - t) := by field_simp; ring
      rw [show l ^ (1 / (1 - t)) = l ^ ((1:ℝ) + 1 / (1 - t) * t) by rw [h1],
        Real.rpow_add hpos, Real.rpow_one]
  rw [Finset.sum_congr rfl (fun a _ => hreal (yv a) (hyv a)), ← Finset.sum_div, ← hTdef]
  rw [show (1 - t) = 1 - t from rfl, Real.rpow_sub hT, Real.rpow_one]

theorem sibson8 (ρ : Matrix (A × B) (A × B) ℂ) (hρ : QAlgorithms.IsDensityMatrix ρ)
    (ρB : Matrix B B ℂ) (hρB : QAlgorithms.IsDensityMatrix ρB)
    (hmarg : QAlgorithms.traceLeft ρ = ρB) (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) (y : ℝ)
    (hy : (y : EReal) ≤ petzRenyiMIFirst (1 - t) ρ) :
    ((cfc (fun z : ℝ => z ^ (1 / (1 - t)))
      (QAlgorithms.traceRight (cfc (fun z : ℝ => z ^ (1 - t)) ρ *
        ((1 : Matrix A A ℂ) ⊗ₖ cfc (fun z : ℝ => z ^ t) ρB)))).trace.re) ^ (1 - t) ≤
      (2:ℝ) ^ (-(t * y)) := by
  have hα0 : 0 < 1 - t := by linarith
  set Y := QAlgorithms.traceRight (cfc (fun z : ℝ => z ^ (1 - t)) ρ *
    ((1 : Matrix A A ℂ) ⊗ₖ cfc (fun z : ℝ => z ^ t) ρB)) with hYdef
  have hYpsd : Y.PosSemidef :=
    traceRight_mul_one_kron_psd (cfc_rpow_psd hρ.1 _) (cfc_rpow_psd hρB.1 _)
  set U := hYpsd.1.eigenvectorUnitary
  set yv := hYpsd.1.eigenvalues
  have hYe : Y = ud U yv := herm_ud hYpsd.1
  have hyv : ∀ a, 0 ≤ yv a := hYpsd.eigenvalues_nonneg
  have hR : cfc (fun z : ℝ => z ^ (1 / (1 - t))) Y = ud U (fun a => yv a ^ (1 / (1 - t))) :=
    cfc_udiag _ hYpsd.1 U _ hYe _
  set T := ∑ a, yv a ^ (1 / (1 - t)) with hTdef
  have hTr : (cfc (fun z : ℝ => z ^ (1 / (1 - t))) Y).trace.re = T := by
    rw [hR, trace_ud, Complex.re_sum]; simp [hTdef]
  rw [hTr]
  have hT0 : 0 ≤ T := Finset.sum_nonneg (fun a _ => Real.rpow_nonneg (hyv a) _)
  rcases hT0.eq_or_lt with hT | hT
  · rw [← hT, Real.zero_rpow hα0.ne']; positivity
  have hA : Nonempty A := by
    by_contra h
    rw [not_nonempty_iff] at h
    rw [hTdef, Finset.univ_eq_empty, Finset.sum_empty] at hT
    exact lt_irrefl _ hT
  set dA : ℝ := (Fintype.card A : ℝ) with hdAdef
  have hdA : 0 < dA := by rw [hdAdef]; exact_mod_cast Fintype.card_pos
  set s : A → ℝ := fun a => yv a ^ (1 / (1 - t)) / T with hsdef
  have hs0 : ∀ a, 0 ≤ s a := fun a => div_nonneg (Real.rpow_nonneg (hyv a) _) hT.le
  have hs1 : ∑ a, s a = 1 := by
    simp only [hsdef]; rw [← Finset.sum_div, ← hTdef, div_self hT.ne']
  have hval0 : ∑ a, yv a * s a ^ t = T ^ (1 - t) := sibson_sum yv hyv t ht0 ht1 hT
  have hkey : ∀ ε : ℝ, 0 < ε → ε < 1 → (1 - ε) * T ^ (1 - t) ≤ (2:ℝ) ^ (-(t * y)) := by
    intro ε hε0 hε1
    set sε : A → ℝ := fun a => (1 - ε) * s a + ε / dA with hsεdef
    have hsε : ∀ a, 0 < sε a := fun a => by
      simp only [hsεdef]
      have := hs0 a
      have h2 : 0 < ε / dA := div_pos hε0 hdA
      nlinarith
    set σε := ud U sε with hσεdef
    have hσε : QAlgorithms.IsDensityMatrix σε := by
      refine ⟨ud_psd U sε (fun a => (hsε a).le), ?_⟩
      rw [hσεdef, trace_ud, ← Complex.ofReal_sum]
      simp only [hsεdef]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hs1, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, ← hdAdef]
      field_simp
      push_cast; ring
    have hsupp : SupportLE ρ (σε ⊗ₖ QAlgorithms.traceLeft ρ) := by
      rw [hmarg]; exact supportLE_kron ρ hρ.1 ρB hρB.1 hmarg U sε hsε
    have hVε : (cfc (fun z : ℝ => z ^ (1 - t)) ρ * cfc (fun z : ℝ => z ^ (1 - (1 - t)))
        (σε ⊗ₖ QAlgorithms.traceLeft ρ)).trace.re = ∑ a, yv a * sε a ^ t := by
      rw [sub_sub_cancel, hmarg, cfc_kron_rpow (ud_psd U sε (fun a => (hsε a).le)) hρB.1,
        trace_mul_kron, ← hYdef, hYe, cfc_udiag _ (ud_herm U sε) U sε rfl]
      rw [show (U : Matrix A A ℂ) * diagonal (fun i => ((sε i ^ t : ℝ) : ℂ)) *
          star (U : Matrix A A ℂ) = ud U (fun a => sε a ^ t) from rfl, ud_mul, trace_ud,
        Complex.re_sum]
      simp
    have hle : petzRenyiMIFirst (1 - t) ρ ≤
        petzRenyi (1 - t) ρ (σε ⊗ₖ QAlgorithms.traceLeft ρ) := by
      unfold petzRenyiMIFirst
      exact iInf_le (fun σ : {σ : Matrix A A ℂ // QAlgorithms.IsDensityMatrix σ} =>
        petzRenyi (1 - t) ρ (σ.1 ⊗ₖ QAlgorithms.traceLeft ρ)) ⟨σε, hσε⟩
    have heq : petzRenyi (1 - t) ρ (σε ⊗ₖ QAlgorithms.traceLeft ρ) =
        (((1 / ((1 - t) - 1)) * Real.logb 2 (∑ a, yv a * sε a ^ t) : ℝ) : EReal) := by
      unfold petzRenyi
      rw [if_pos (Or.inl ⟨hα0, by linarith, Or.inl hsupp⟩), hVε]
    have hy2 : y ≤ (1 / ((1 - t) - 1)) * Real.logb 2 (∑ a, yv a * sε a ^ t) := by
      have := hy.trans (hle.trans_eq heq)
      exact_mod_cast this
    have hVlow : (1 - ε) * T ^ (1 - t) ≤ ∑ a, yv a * sε a ^ t := by
      rw [← hval0, Finset.mul_sum]
      apply Finset.sum_le_sum; intro a _
      have h1 : (1 - ε) * s a ^ t ≤ sε a ^ t := by
        have h1a : (1 - ε) ≤ (1 - ε) ^ t := by
          have := Real.rpow_le_rpow_of_exponent_ge (x := 1 - ε) (by linarith) (by linarith)
            ht1.le
          rwa [Real.rpow_one] at this
        calc (1 - ε) * s a ^ t ≤ (1 - ε) ^ t * s a ^ t :=
              mul_le_mul_of_nonneg_right h1a (Real.rpow_nonneg (hs0 a) _)
          _ = ((1 - ε) * s a) ^ t := by rw [Real.mul_rpow (by linarith) (hs0 a)]
          _ ≤ sε a ^ t := by
              apply Real.rpow_le_rpow (mul_nonneg (by linarith) (hs0 a)) _ ht0.le
              simp only [hsεdef]
              have := div_pos hε0 hdA
              linarith
      have := hyv a
      nlinarith
    have hVpos : 0 < ∑ a, yv a * sε a ^ t :=
      lt_of_lt_of_le (mul_pos (by linarith) (Real.rpow_pos_of_pos hT _)) hVlow
    have hlog : Real.logb 2 (∑ a, yv a * sε a ^ t) ≤ -(t * y) := by
      have h3 : (1 - t) - 1 = -t := by ring
      rw [h3] at hy2
      have h4 := mul_le_mul_of_nonneg_left hy2 ht0.le
      rw [show t * (1 / -t * Real.logb 2 (∑ a, yv a * sε a ^ t)) =
        - Real.logb 2 (∑ a, yv a * sε a ^ t) by field_simp] at h4
      linarith
    have hV := (Real.logb_le_iff_le_rpow (by norm_num) hVpos).mp hlog
    linarith
  by_contra hcon
  rw [not_le] at hcon
  set K := (2:ℝ) ^ (-(t * y)) with hK
  have hTpos : 0 < T ^ (1 - t) := Real.rpow_pos_of_pos hT _
  have hK0 : 0 ≤ K := by positivity
  have hε0 : 0 < (T ^ (1 - t) - K) / (2 * T ^ (1 - t)) := div_pos (by linarith) (by positivity)
  have hε1 : (T ^ (1 - t) - K) / (2 * T ^ (1 - t)) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  have h1 := hkey _ hε0 hε1
  have h2 : (1 - (T ^ (1 - t) - K) / (2 * T ^ (1 - t))) * T ^ (1 - t) = (T ^ (1 - t) + K) / 2 := by
    field_simp; ring
  linarith

end Sib8


section Main8
variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
open UnivCorrDetect

theorem trace_traceRight (M : Matrix (A × B) (A × B) ℂ) :
    (QAlgorithms.traceRight M).trace = M.trace := by
  simp only [trace, diag_apply, QAlgorithms.traceRight, of_apply, Fintype.sum_prod_type]

theorem traceRight_density {ρ : Matrix (A × B) (A × B) ℂ} (hρ : QAlgorithms.IsDensityMatrix ρ) :
    QAlgorithms.IsDensityMatrix (QAlgorithms.traceRight ρ) :=
  ⟨traceRight_psd hρ.1, by rw [trace_traceRight, hρ.2]⟩

noncomputable def M8 (ρB : Matrix B B ℂ) (n : ℕ) : Matrix (Fin n → A × B) (Fin n → A × B) ℂ :=
  kr (S0 (B := A) n) (tensorPow ρB n)

noncomputable def testP8 (a : ℝ) (ρB : Matrix B B ℂ) (n : ℕ) :
    Matrix (Fin n → A × B) (Fin n → A × B) ℂ :=
  cfc (fun z : ℝ => if 0 ≤ z then (1:ℝ) else 0)
    (S0 (B := A × B) n - (((2:ℝ) ^ ((n:ℝ) * a) : ℝ) : ℂ) • M8 (A := A) ρB n)

theorem M8_psd (ρB : Matrix B B ℂ) (hρB : ρB.PosSemidef) (n : ℕ) :
    (M8 (A := A) ρB n).PosSemidef :=
  kr_psd (S0_psd n) (tensorProd_psd (fun _ : Fin n => ρB) (fun _ => hρB))

theorem M8_comm (ρB : Matrix B B ℂ) (n : ℕ) :
    Commute (S0 (B := A × B) n) (M8 (A := A) ρB n) := by
  apply Commute.symm
  apply commute_ptr2_Xi
  intro π _
  apply kr_commute_permM
  · exact (permM_commute_ptr2_Xi_const π).symm
  · exact tensorProd_commute_permM (fun _ : Fin n => ()) (fun _ => ρB) π (by rw [mem_Gc])

theorem testP8_proj (a : ℝ) (ρB : Matrix B B ℂ) (hρB : ρB.PosSemidef) (n : ℕ) :
    IsProjector (testP8 (A := A) a ρB n) := by
  unfold testP8
  have hA : (S0 (B := A × B) n - (((2:ℝ) ^ ((n:ℝ) * a) : ℝ) : ℂ) • M8 (A := A) ρB n).IsHermitian :=
    herm_sub_smul (S0_psd n).1 (M8_psd ρB hρB n).1 _
  rw [cfc_udiag _ hA _ _ (herm_ud hA)]
  refine ⟨ud_herm _ _, ?_⟩
  show ud _ _ * ud _ _ = ud _ _
  rw [ud_mul]
  congr 1
  funext i
  split_ifs <;> norm_num

theorem testP8_psd (a : ℝ) (ρB : Matrix B B ℂ) (hρB : ρB.PosSemidef) (n : ℕ) :
    (testP8 (A := A) a ρB n).PosSemidef := by
  unfold testP8
  have hA : (S0 (B := A × B) n - (((2:ℝ) ^ ((n:ℝ) * a) : ℝ) : ℂ) • M8 (A := A) ρB n).IsHermitian :=
    herm_sub_smul (S0_psd n).1 (M8_psd ρB hρB n).1 _
  rw [cfc_udiag _ hA _ _ (herm_ud hA)]
  exact ud_psd _ _ (fun i => by split_ifs <;> norm_num)

theorem typeII8 (a : ℝ) (ρB : Matrix B B ℂ) (hρB : QAlgorithms.IsDensityMatrix ρB)
    (ρ : Matrix (A × B) (A × B) ℂ) (hρ : QAlgorithms.IsDensityMatrix ρ)
    (hmarg : QAlgorithms.traceLeft ρ = ρB) (n : ℕ) :
    (tensorPow (QAlgorithms.traceRight ρ ⊗ₖ ρB) n * testP8 (A := A) a ρB n).trace.re ≤
      ((n : ℝ) + 1) ^ (Fintype.card Unit * Fintype.card ((A × B) × (A × B))) *
        (2 : ℝ) ^ (-((n : ℝ) * a)) := by
  haveI : Nonempty (A × B) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := hρ.2
    rw [trace, Finset.univ_eq_empty, Finset.sum_empty] at this
    exact zero_ne_one this
  set c := (2:ℝ) ^ ((n:ℝ) * a) with hcdef
  have hc : 0 < c := by positivity
  have hd : (0 : ℝ) < Fintype.card (A × B) := by exact_mod_cast Fintype.card_pos
  have hε : (0 : ℝ) < (1 / (Fintype.card (A × B) : ℝ)) ^ n := by positivity
  rw [tensorPow_kron]
  have hdomA : (S0 (B := A) n - tensorPow (QAlgorithms.traceRight ρ) n).PosSemidef :=
    domination (fun _ : Fin n => ()) (fun _ => QAlgorithms.traceRight ρ)
      (fun _ => traceRight_density hρ)
  have hdom : (M8 (A := A) ρB n - kr (tensorPow (QAlgorithms.traceRight ρ) n) (tensorPow ρB n)).PosSemidef := by
    unfold M8
    rw [kr_sub_left]
    exact kr_psd hdomA (tensorProd_psd (fun _ : Fin n => ρB) (fun _ => hρB.1))
  have h1 := trace_re_mul_le_of_psd' (testP8_psd a ρB hρB.1 n) hdom
  obtain ⟨_, _, _, h2⟩ := j1 (S0 (B := A × B) n) (M8 (A := A) ρB n) (S0_psd n).1
    (M8_psd ρB hρB.1 n) (M8_comm ρB n) _ hε (Sx_pos (X := Unit) (B := A × B) (fun _ => ()))
    c 1 hc one_pos
  have h3 := trace_S0_le (B := A × B) n
  calc (kr (tensorPow (QAlgorithms.traceRight ρ) n) (tensorPow ρB n) *
        testP8 (A := A) a ρB n).trace.re
      ≤ (M8 (A := A) ρB n * testP8 (A := A) a ρB n).trace.re := h1
    _ ≤ c⁻¹ * (S0 (B := A × B) n).trace.re := h2
    _ ≤ c⁻¹ * ((n : ℝ) + 1) ^ (Fintype.card Unit * Fintype.card ((A × B) × (A × B))) :=
        mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr hc.le)
    _ = _ := by rw [Real.rpow_neg (by norm_num), hcdef]; ring

theorem typeI8 (a : ℝ) (ρB : Matrix B B ℂ) (hρB : QAlgorithms.IsDensityMatrix ρB)
    (ρ : Matrix (A × B) (A × B) ℂ) (hρ : QAlgorithms.IsDensityMatrix ρ)
    (hmarg : QAlgorithms.traceLeft ρ = ρB) (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) (n : ℕ) (y : ℝ)
    (hy : (y : EReal) ≤ petzRenyiMIFirst (1 - t) ρ) :
    (tensorPow ρ n * (1 - testP8 (A := A) a ρB n)).trace.re ≤
      ((n : ℝ) + 1) ^ (Fintype.card Unit * Fintype.card (A × A)) *
        (2 : ℝ) ^ (-((n : ℝ) * t * (y - a))) := by
  haveI : Nonempty (A × B) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := hρ.2
    rw [trace, Finset.univ_eq_empty, Finset.sum_empty] at this
    exact zero_ne_one this
  set c := (2:ℝ) ^ ((n:ℝ) * a) with hcdef
  have hc : 0 < c := by positivity
  have hd : (0 : ℝ) < Fintype.card (A × B) := by exact_mod_cast Fintype.card_pos
  have hε : (0 : ℝ) < (1 / (Fintype.card (A × B) : ℝ)) ^ n := by positivity
  set M0 := ((n : ℝ) + 1) ^ (Fintype.card Unit * Fintype.card (A × A)) with hM0
  have hρn : (tensorPow ρ n).PosSemidef := tensorProd_psd (fun _ : Fin n => ρ) (fun _ => hρ.1)
  have hcomm : Commute (tensorPow ρ n) (S0 (B := A × B) n) :=
    commute_ptr2_Xi (fun _ : Fin n => ()) _
      (fun π hπ => tensorProd_commute_permM (fun _ : Fin n => ()) (fun _ => ρ) π hπ)
  have hdomρ : (S0 (B := A × B) n - tensorPow ρ n).PosSemidef :=
    domination (fun _ : Fin n => ()) (fun _ => ρ) (fun _ => hρ)
  have h1 := typeI_block (tensorPow ρ n) (S0 (B := A × B) n) (M8 (A := A) ρB n) hρn
    (S0_psd n).1 (M8_psd ρB hρB.1 n) (M8_comm ρB n) hcomm _ hε
    (Sx_pos (X := Unit) (B := A × B) (fun _ => ())) hdomρ c t hc ht0 ht1
  -- rewrite the right-hand side
  have hpowρ : cfc (fun z : ℝ => z ^ (1 - t)) (tensorPow ρ n) =
      tensorPow (cfc (fun z : ℝ => z ^ (1 - t)) ρ) n :=
    cfc_tensorProd_rpow (fun _ : Fin n => ρ) (fun _ => hρ.1) _
  have hpowB : cfc (fun z : ℝ => z ^ t) (tensorPow ρB n) =
      tensorPow (cfc (fun z : ℝ => z ^ t) ρB) n :=
    cfc_tensorProd_rpow (fun _ : Fin n => ρB) (fun _ => hρB.1) _
  have hpowM : cfc (fun z : ℝ => z ^ t) (M8 (A := A) ρB n) =
      kr (cfc (fun z : ℝ => z ^ t) (S0 (B := A) n)) (tensorPow (cfc (fun z : ℝ => z ^ t) ρB) n) := by
    unfold M8
    rw [cfc_kr_rpow (S0_psd n) (show (tensorPow ρB n).PosSemidef from
      tensorProd_psd (fun _ : Fin n => ρB) (fun _ => hρB.1)), hpowB]
  rw [hpowρ, hpowM, trace_tensorPow_kr] at h1
  set Y := QAlgorithms.traceRight (cfc (fun z : ℝ => z ^ (1 - t)) ρ *
    ((1 : Matrix A A ℂ) ⊗ₖ cfc (fun z : ℝ => z ^ t) ρB)) with hYdef
  have hYpsd : Y.PosSemidef :=
    traceRight_mul_one_kron_psd (cfc_rpow_psd hρ.1 _) (cfc_rpow_psd hρB.1 _)
  have hHol := holder_trace (tensorPow Y n) (S0 (B := A) n)
    (tensorProd_psd (fun _ : Fin n => Y) (fun _ => hYpsd)) (S0_psd n) t ht0 ht1
  have hpow : cfc (fun z : ℝ => z ^ (1 / (1 - t))) (tensorPow Y n) =
      tensorPow (cfc (fun z : ℝ => z ^ (1 / (1 - t))) Y) n :=
    cfc_tensorProd_rpow (fun _ : Fin n => Y) (fun _ => hYpsd) _
  have hY' := cfc_rpow_psd hYpsd (1 / (1 - t))
  set T := (cfc (fun z : ℝ => z ^ (1 / (1 - t))) Y).trace.re with hT
  have hT0 : 0 ≤ T := by
    have h := hY'.trace_nonneg.1
    rw [Complex.zero_re] at h
    exact h
  have htrpow : (cfc (fun z : ℝ => z ^ (1 / (1 - t))) (tensorPow Y n)).trace.re = T ^ n := by
    rw [hpow]
    show (tensorProd (fun _ : Fin n => cfc (fun z : ℝ => z ^ (1 / (1 - t))) Y)).trace.re = T ^ n
    rw [trace_tensorProd, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      herm_trace_real hY'.1, ← Complex.ofReal_pow, Complex.ofReal_re]
  have hsib := sibson8 ρ hρ ρB hρB hmarg t ht0 ht1 y hy
  have hS0tr := trace_S0_le (B := A) n
  have hS0nn : 0 ≤ (S0 (B := A) n).trace.re := by
    have h := (S0_psd (B := A) n).trace_nonneg.1
    rw [Complex.zero_re] at h
    exact h
  have hM01 : 1 ≤ M0 := by
    rw [hM0]; apply one_le_pow₀; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have hS0t : (S0 (B := A) n).trace.re ^ t ≤ M0 := by
    calc (S0 (B := A) n).trace.re ^ t ≤ M0 ^ t := Real.rpow_le_rpow hS0nn hS0tr ht0.le
      _ ≤ M0 ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le hM01 ht1.le
      _ = M0 := Real.rpow_one M0
  have hTn : (T ^ n) ^ (1 - t) = (T ^ (1 - t)) ^ n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hT0, mul_comm, Real.rpow_mul hT0, Real.rpow_natCast]
  have h2y : 0 ≤ (2:ℝ) ^ (-(t * y)) := by positivity
  have hTt : 0 ≤ T ^ (1 - t) := Real.rpow_nonneg hT0 _
  have hct : 0 ≤ c ^ t := Real.rpow_nonneg hc.le t
  calc (tensorPow ρ n * (1 - testP8 (A := A) a ρB n)).trace.re
      ≤ c ^ t * (tensorPow Y n * cfc (fun z : ℝ => z ^ t) (S0 (B := A) n)).trace.re := h1
    _ ≤ c ^ t * ((T ^ n) ^ (1 - t) * (S0 (B := A) n).trace.re ^ t) := by
        apply mul_le_mul_of_nonneg_left _ hct
        rw [← htrpow]; exact hHol
    _ ≤ c ^ t * (((2:ℝ) ^ (-(t * y))) ^ n * M0) := by
        apply mul_le_mul_of_nonneg_left _ hct
        rw [hTn]
        apply mul_le_mul (pow_le_pow_left₀ hTt hsib n) hS0t (Real.rpow_nonneg hS0nn _)
          (pow_nonneg h2y n)
    _ = M0 * (2 : ℝ) ^ (-((n : ℝ) * t * (y - a))) := by
        rw [hcdef, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2), ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
        rw [mul_comm M0, ← mul_assoc, ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
        congr 2
        ring

end Main8


/-! ## Theorem 10: Rényi limit -/

section Limit
variable {X B : Type} [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B]
open UnivCorrDetect

theorem rpow_inv_hasDerivAt (l : ℝ) (hl : 0 ≤ l) :
    HasDerivAt (fun β : ℝ => l ^ (1 / β)) (-(l * Real.log l)) 1 := by
  rcases hl.eq_or_lt with h0 | hpos
  · rw [← h0]
    have hev : (fun β : ℝ => (0:ℝ) ^ (1 / β)) =ᶠ[nhds 1] fun _ => 0 := by
      filter_upwards [eventually_ne_nhds (one_ne_zero : (1:ℝ) ≠ 0)] with β hβ
      exact Real.zero_rpow (by simpa using hβ)
    simp only [zero_mul, neg_zero]
    exact (hasDerivAt_const (1:ℝ) (0:ℝ)).congr_of_eventuallyEq hev
  · have hinv : HasDerivAt (fun β : ℝ => 1 / β) (-1) 1 := by
      have := hasDerivAt_inv (one_ne_zero : (1:ℝ) ≠ 0)
      simpa [one_div] using this
    have := hinv.const_rpow hpos
    convert this using 1
    simp; ring

theorem ud_entry {N : Type} [Fintype N] [DecidableEq N] (U : Matrix.unitaryGroup N ℂ) (x : N → ℝ)
    (i j : N) : ud U x i j = ∑ k, (U : Matrix N N ℂ) i k * (x k : ℂ) * star ((U : Matrix N N ℂ) j k) := by
  simp only [ud, mul_apply, diagonal_apply, Matrix.star_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem ud_continuousAt {N : Type} [Fintype N] [DecidableEq N] (U : Matrix.unitaryGroup N ℂ)
    (f : ℝ → N → ℝ) (hf : ∀ k, ContinuousAt (fun β => f β k) 1) :
    ContinuousAt (fun β => ud U (f β)) 1 := by
  apply continuousAt_pi.mpr; intro i
  apply continuousAt_pi.mpr; intro j
  simp only [ud_entry]
  exact tendsto_finsetSum _ (fun k _ =>
    (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp (hf k))).mul
      continuousAt_const)

/-- `H β = Σ_x p_x ρ_x^{1/β}` -/
noncomputable def Hfam (p : X → ℝ) (W : X → Matrix B B ℂ) (β : ℝ) : Matrix B B ℂ :=
  ∑ x, (p x : ℂ) • cfc (fun z : ℝ => z ^ (1 / β)) (W x)

theorem Hfam_psd (p : X → ℝ) (hp : IsProbVec p) (W : X → Matrix B B ℂ)
    (hW : ∀ x, QAlgorithms.IsDensityMatrix (W x)) (β : ℝ) : (Hfam p W β).PosSemidef := by
  apply Finset.sum_induction _ (fun N : Matrix B B ℂ => N.PosSemidef)
  · intro x y hx hy; exact hx.add hy
  · exact PosSemidef.zero
  · intro x _; exact (cfc_rpow_psd (hW x).1 _).smul (by exact_mod_cast hp.1 x)

theorem Hfam_ud (p : X → ℝ) (W : X → Matrix B B ℂ) (hW : ∀ x, QAlgorithms.IsDensityMatrix (W x))
    (β : ℝ) : Hfam p W β = ∑ x, (p x : ℂ) •
      ud (hW x).1.1.eigenvectorUnitary (fun k => (hW x).1.1.eigenvalues k ^ (1 / β)) := by
  unfold Hfam
  apply Finset.sum_congr rfl; intro x _
  rw [cfc_udiag _ (hW x).1.1 _ _ (herm_ud (hW x).1.1)]
  rfl

theorem Hfam_continuousAt (p : X → ℝ) (W : X → Matrix B B ℂ)
    (hW : ∀ x, QAlgorithms.IsDensityMatrix (W x)) : ContinuousAt (Hfam p W) 1 := by
  have : Hfam p W = fun β => ∑ x, (p x : ℂ) •
      ud (hW x).1.1.eigenvectorUnitary (fun k => (hW x).1.1.eigenvalues k ^ (1 / β)) :=
    funext (Hfam_ud p W hW)
  rw [this]
  exact tendsto_finsetSum _ (fun x _ => Filter.Tendsto.const_smul (ud_continuousAt _ _
    (fun k => (rpow_inv_hasDerivAt _ ((hW x).1.eigenvalues_nonneg k)).continuousAt)) _)

theorem Hfam_trace_hasDerivAt (p : X → ℝ) (W : X → Matrix B B ℂ)
    (hW : ∀ x, QAlgorithms.IsDensityMatrix (W x)) :
    HasDerivAt (fun β => (Hfam p W β).trace.re)
      (∑ x, p x * ∑ k, -((hW x).1.1.eigenvalues k * Real.log ((hW x).1.1.eigenvalues k))) 1 := by
  have : (fun β => (Hfam p W β).trace.re) = fun β => ∑ x, p x *
      ∑ k, (hW x).1.1.eigenvalues k ^ (1 / β) := by
    funext β
    rw [Hfam_ud p W hW, trace_sum, Complex.re_sum]
    apply Finset.sum_congr rfl; intro x _
    rw [trace_smul, trace_ud, smul_eq_mul, ← Complex.ofReal_sum, Complex.re_ofReal_mul]
    simp
  rw [this]
  apply HasDerivAt.fun_sum
  intro x _
  apply HasDerivAt.const_mul
  apply HasDerivAt.fun_sum
  intro k _
  exact rpow_inv_hasDerivAt _ ((hW x).1.eigenvalues_nonneg k)

end Limit


section Limit2
variable {X B : Type} [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B]
open UnivCorrDetect

theorem trace_cfc_ud {N : Type} [Fintype N] [DecidableEq N] {M : Matrix N N ℂ}
    (hM : M.IsHermitian) (U : Matrix.unitaryGroup N ℂ) (d : N → ℝ) (hMe : M = ud U d)
    (f : ℝ → ℝ) : (cfc f M).trace.re = ∑ k, f (d k) := by
  rw [cfc_udiag _ hM U d hMe f]
  rw [show (U : Matrix N N ℂ) * diagonal (fun i => ((f (d i) : ℝ) : ℂ)) * star (U : Matrix N N ℂ)
    = ud U (fun i => f (d i)) from rfl, trace_ud, Complex.re_sum]
  simp

theorem xlogb_mul (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * b * Real.logb 2 (a * b) = b * (a * Real.logb 2 a) + a * (b * Real.logb 2 b) := by
  rcases ha.eq_or_lt with h | h
  · rw [← h]; simp
  rcases hb.eq_or_lt with h' | h'
  · rw [← h']; simp
  rw [Real.logb_mul h.ne' h'.ne']; ring

theorem vnEntropy_cq (p : X → ℝ) (hp : IsProbVec p) (W : X → Matrix B B ℂ)
    (hW : ∀ x, QAlgorithms.IsDensityMatrix (W x)) :
    QAlgorithms.vnEntropy (cqState p W) =
      -(∑ x, p x * Real.logb 2 (p x)) + ∑ x, p x * QAlgorithms.vnEntropy (W x) := by
  have hWe : W = fun x => ud (hW x).1.1.eigenvectorUnitary (hW x).1.1.eigenvalues :=
    funext fun x => herm_ud (hW x).1.1
  have hcq := cqState_ud p (fun x => (hW x).1.1.eigenvectorUnitary)
    (fun x => (hW x).1.1.eigenvalues)
  rw [← hWe] at hcq
  unfold QAlgorithms.vnEntropy
  rw [trace_cfc_ud (hcq ▸ ud_herm _ _) _ _ hcq]
  have hent : ∀ x, (cfc (fun z : ℝ => z * Real.logb 2 z) (W x)).trace.re =
      ∑ k, (hW x).1.1.eigenvalues k * Real.logb 2 ((hW x).1.1.eigenvalues k) :=
    fun x => trace_cfc_ud (hW x).1.1 _ _ (herm_ud (hW x).1.1) _
  simp only [hent]
  have hsum1 : ∀ x, ∑ k, (hW x).1.1.eigenvalues k = 1 := by
    intro x
    have h1 : (ud (hW x).1.1.eigenvectorUnitary (hW x).1.1.eigenvalues).trace = 1 := by
      rw [← herm_ud (hW x).1.1]; exact (hW x).2
    rw [trace_ud] at h1
    have h2 := congrArg Complex.re h1
    simp only [Complex.one_re, Complex.re_sum, Complex.ofReal_re] at h2
    exact h2
  rw [Fintype.sum_prod_type]
  simp only [xlogb_mul _ _ (hp.1 _) ((hW _).1.eigenvalues_nonneg _), Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, hsum1, one_mul]
  simp only [Finset.mul_sum]
  ring_nf
  simp only [Finset.mul_sum, mul_assoc]
  rw [Finset.sum_neg_distrib]
  ring

theorem traceRight_cq (p : X → ℝ) (W : X → Matrix B B ℂ)
    (hW : ∀ x, QAlgorithms.IsDensityMatrix (W x)) :
    QAlgorithms.traceRight (cqState p W) = diagonal (fun x => (p x : ℂ)) := by
  ext i j
  simp only [QAlgorithms.traceRight, cqState, of_apply, diagonal_apply]
  by_cases h : i = j
  · subst h
    simp only [if_true]
    rw [← Finset.mul_sum]
    have := (hW i).2
    simp only [trace, diag_apply] at this
    rw [this, mul_one]
  · simp [h]

theorem vnEntropy_diag (p : X → ℝ) :
    QAlgorithms.vnEntropy (diagonal (fun x => (p x : ℂ))) = -(∑ x, p x * Real.logb 2 (p x)) := by
  have h1 : diagonal (fun x => (p x : ℂ)) = ud 1 p := by unfold ud; simp
  unfold QAlgorithms.vnEntropy
  rw [trace_cfc_ud (h1 ▸ ud_herm _ _) 1 p h1]

theorem mutualInfo_cq (p : X → ℝ) (hp : IsProbVec p) (W : X → Matrix B B ℂ)
    (hW : ∀ x, QAlgorithms.IsDensityMatrix (W x)) :
    DattaDiscord.mutualInfo (cqState p W) =
      QAlgorithms.vnEntropy (∑ x, (p x : ℂ) • W x) - ∑ x, p x * QAlgorithms.vnEntropy (W x) := by
  unfold DattaDiscord.mutualInfo
  rw [traceRight_cq p W hW, vnEntropy_diag, traceLeft_cqState, vnEntropy_cq p hp W hW]
  ring

end Limit2


section Limit3
variable {X B : Type} [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B]
open UnivCorrDetect Filter Topology

theorem log_trace_cfc (M : Matrix B B ℂ) (hM : M.IsHermitian) :
    (cfc (fun z : ℝ => z * Real.log z) M).trace.re = -(Real.log 2 * QAlgorithms.vnEntropy M) := by
  unfold QAlgorithms.vnEntropy
  rw [trace_cfc_ud hM _ _ (herm_ud hM), trace_cfc_ud hM _ _ (herm_ud hM), mul_neg, neg_neg,
    Finset.mul_sum]
  apply Finset.sum_congr rfl; intro k _
  rw [Real.logb]
  have : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  field_simp

theorem renyi_limit (p : X → ℝ) (hp : IsProbVec p) (W : X → Matrix B B ℂ)
    (hW : ∀ x, QAlgorithms.IsDensityMatrix (W x)) (y : ℝ)
    (hy : y < DattaDiscord.mutualInfo (cqState p W)) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧
      (1 - t) * Real.logb 2 ((cfc (fun z : ℝ => z ^ (1 / (1 - t)))
        (∑ x, (p x : ℂ) • cfc (fun z : ℝ => z ^ (1 - t)) (W x))).trace.re) < -(t * y) := by
  haveI := nonempty_of_density p W hp hW
  set I := DattaDiscord.mutualInfo (cqState p W) with hIdef
  set d := ∑ x, p x * ∑ k, -((hW x).1.1.eigenvalues k * Real.log ((hW x).1.1.eigenvalues k))
    with hddef
  have hG := Matrix.hasDerivAt_trace_rpow_at_one (Hfam p W) (Hfam_continuousAt p W hW)
    (Hfam_psd p hp W hW) d (Hfam_trace_hasDerivAt p W hW)
  set ρB := ∑ x, (p x : ℂ) • W x with hρBdef
  have hρB : QAlgorithms.IsDensityMatrix ρB := by
    have := rhoB_density p W hp hW
    rwa [traceLeft_cqState] at this
  have hH1 : Hfam p W 1 = ρB := by
    unfold Hfam
    apply Finset.sum_congr rfl; intro x _
    congr 1
    rw [show (fun z : ℝ => z ^ (1 / (1:ℝ))) = id by funext z; simp]
    exact cfc_id ℝ (W x) (hW x).1.1
  have hG1 : (cfc (fun z : ℝ => z ^ (1:ℝ)) (Hfam p W 1)).trace.re = 1 := by
    rw [hH1, show (fun z : ℝ => z ^ (1:ℝ)) = id by funext z; simp,
      cfc_id ℝ ρB (show IsSelfAdjoint ρB from hρB.1.1), hρB.2, Complex.one_re]
  have hD : d + (cfc (fun z : ℝ => z * Real.log z) (Hfam p W 1)).trace.re =
      -(Real.log 2 * I) := by
    rw [hH1, hIdef, mutualInfo_cq p hp W hW, log_trace_cfc ρB hρB.1.1]
    have hd1 : ∀ x, ∑ k, -((hW x).1.1.eigenvalues k * Real.log ((hW x).1.1.eigenvalues k)) =
        Real.log 2 * QAlgorithms.vnEntropy (W x) := by
      intro x
      rw [Finset.sum_neg_distrib, ← trace_cfc_ud (hW x).1.1 _ _ (herm_ud (hW x).1.1)
        (fun z => z * Real.log z), log_trace_cfc _ (hW x).1.1, neg_neg]
    rw [hddef]
    simp only [hd1]
    have h5 : ∑ x, p x * (Real.log 2 * QAlgorithms.vnEntropy (W x)) =
        Real.log 2 * ∑ x, p x * QAlgorithms.vnEntropy (W x) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; ring
    rw [h5, ← hρBdef]
    ring
  set G : ℝ → ℝ := fun β => (cfc (fun z : ℝ => z ^ β) (Hfam p W β)).trace.re with hGdef
  have hG1' : G 1 = 1 := hG1
  have hlogG : HasDerivAt (fun β => Real.log (G β)) (-(Real.log 2 * I)) 1 := by
    have := hG.log (by rw [hG1']; norm_num)
    rw [hD, hG1', div_one] at this
    exact this
  have hslope := hasDerivAt_iff_tendsto_slope.mp hlogG
  have hslope' : Tendsto (slope (fun β => Real.log (G β)) 1) (𝓝[>] 1)
      (𝓝 (-(Real.log 2 * I))) :=
    hslope.mono_left (nhdsWithin_mono _ (fun z hz => ne_of_gt hz))
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlt : -(Real.log 2 * I) < -(Real.log 2 * y) := by nlinarith
  have hev := hslope'.eventually (gt_mem_nhds hlt)
  have hGcont : ContinuousAt G 1 := hG.continuousAt
  have hGpos : ∀ᶠ β in 𝓝[>] (1:ℝ), 0 < G β := by
    have := hGcont.eventually (lt_mem_nhds (show (0:ℝ) < G 1 by rw [hG1']; norm_num))
    exact nhdsWithin_le_nhds this
  obtain ⟨β, ⟨hβslope, hβpos⟩, hβ1⟩ := ((hev.and hGpos).and self_mem_nhdsWithin).exists
  have hβ1' : (1:ℝ) < β := hβ1
  have hβ0 : 0 < β := by linarith
  refine ⟨1 - 1 / β, ?_, ?_, ?_⟩
  · have : 1 / β < 1 := by rw [div_lt_one hβ0]; exact hβ1'
    linarith
  · have : 0 < 1 / β := by positivity
    linarith
  · have h1t : 1 - (1 - 1 / β) = 1 / β := by ring
    have h1t' : 1 / (1 - (1 - 1 / β)) = β := by rw [h1t]; field_simp
    rw [h1t', h1t]
    change 1 / β * Real.logb 2 (G β) < -((1 - 1 / β) * y)
    rw [slope_def_field, hG1', Real.log_one, sub_zero] at hβslope
    have hb1 : 0 < β - 1 := by linarith
    have h3 : Real.log (G β) < -(Real.log 2 * y) * (β - 1) := by
      rwa [div_lt_iff₀ hb1] at hβslope
    rw [Real.logb]
    have key : 1 / β * (Real.log (G β) / Real.log 2) = Real.log (G β) / (β * Real.log 2) := by
      field_simp
    have key2 : -((1 - 1 / β) * y) = (-(Real.log 2 * y) * (β - 1)) / (β * Real.log 2) := by
      field_simp
    rw [key, key2]
    exact div_lt_div_of_pos_right h3 (by positivity)

end Limit3


/-! ## Theorem 16: fully quantum Rényi limit -/

section QLimit
variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
open UnivCorrDetect Filter Topology

theorem ker_one_kron (ρ : Matrix (A × B) (A × B) ℂ) (hρ : ρ.PosSemidef)
    (ρB : Matrix B B ℂ) (hmarg : QAlgorithms.traceLeft ρ = ρB) (v : A × B → ℂ)
    (hv2 : ((1 : Matrix A A ℂ) ⊗ₖ ρB) *ᵥ v = 0) : ρ *ᵥ v = 0 := by
  have hva : ∀ a, ρB *ᵥ (fun b => v (a, b)) = 0 := by
    intro a
    funext b
    have := congrFun hv2 (a, b)
    simp only [mulVec, dotProduct, kroneckerMap_apply, Fintype.sum_prod_type, Pi.zero_apply]
      at this ⊢
    rw [Finset.sum_eq_single a] at this
    · simpa using this
    · intro a' _ ha'; apply Finset.sum_eq_zero; intro b' _; simp [one_apply, Ne.symm ha']
    · simp
  have hstep3 : ∀ (w : B → ℂ), ρB *ᵥ w = 0 → ∀ a,
      ρ *ᵥ (fun x : A × B => if x.1 = a then w x.2 else 0) = 0 := by
    intro w hw a
    have hsum : ∑ a', star (fun x : A × B => if x.1 = a' then w x.2 else 0) ⬝ᵥ
        (ρ *ᵥ (fun x : A × B => if x.1 = a' then w x.2 else 0)) = 0 := by
      simp only [quad_slice]
      have hw2 : star w ⬝ᵥ (ρB *ᵥ w) = 0 := by rw [hw, dotProduct_zero]
      rw [← hmarg] at hw2
      simp only [dotProduct, mulVec, QAlgorithms.traceLeft, of_apply, Pi.star_apply,
        Finset.mul_sum, Finset.sum_mul] at hw2
      rw [← hw2, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro b _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro b' _
      apply Finset.sum_congr rfl; intro a' _
      ring
    have hnn : ∀ a' ∈ Finset.univ, 0 ≤ star (fun x : A × B => if x.1 = a' then w x.2 else 0) ⬝ᵥ
        (ρ *ᵥ (fun x : A × B => if x.1 = a' then w x.2 else 0)) :=
      fun a' _ => (posSemidef_iff_dotProduct_mulVec.mp hρ).2 _
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum a (Finset.mem_univ _)
    exact (hρ.dotProduct_mulVec_zero_iff _).mp h0
  have hvdec : v = ∑ a, (fun x : A × B => if x.1 = a then v (a, x.2) else 0) := by
    funext x
    rw [Finset.sum_apply, Finset.sum_eq_single x.1]
    · simp
    · intro a _ ha; simp [Ne.symm ha]
    · simp
  rw [hvdec, mulVec_sum]
  apply Finset.sum_eq_zero
  intro a _
  exact hstep3 _ (hva a) a

theorem ud_mul_W {N : Type} [Fintype N] [DecidableEq N] (W : Matrix.unitaryGroup N ℂ)
    (y : N → ℝ) : ud W y * (W : Matrix N N ℂ) = (W : Matrix N N ℂ) * diagonal (fun i => (y i : ℂ)) := by
  unfold ud
  rw [Matrix.mul_assoc, Unitary.coe_star_mul_self, Matrix.mul_one]

theorem star_mul_ud {N : Type} [Fintype N] [DecidableEq N] (U : Matrix.unitaryGroup N ℂ)
    (x : N → ℝ) : star (U : Matrix N N ℂ) * ud U x = diagonal (fun i => (x i : ℂ)) * star (U : Matrix N N ℂ) := by
  unfold ud
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Unitary.coe_star_mul_self, Matrix.one_mul]

/-- overlap between the support of `ρ` and the kernel of `1 ⊗ ρ_B` vanishes -/
theorem overlap_zero (ρ : Matrix (A × B) (A × B) ℂ) (hρ : ρ.PosSemidef)
    (ρB : Matrix B B ℂ) (hρB : ρB.PosSemidef) (hmarg : QAlgorithms.traceLeft ρ = ρB)
    (i j : A × B) (hi : hρ.1.eigenvalues i ≠ 0) (hj : hρB.1.eigenvalues j.2 = 0) :
    (star (hρ.1.eigenvectorUnitary : Matrix (A × B) (A × B) ℂ) *
      (kronU (1 : Matrix.unitaryGroup A ℂ) hρB.1.eigenvectorUnitary :
        Matrix (A × B) (A × B) ℂ)) i j = 0 := by
  set U := hρ.1.eigenvectorUnitary
  set V := hρB.1.eigenvectorUnitary
  set W := kronU (1 : Matrix.unitaryGroup A ℂ) V
  set lam := hρ.1.eigenvalues
  set mu := hρB.1.eigenvalues
  have hρe : ρ = ud U lam := herm_ud hρ.1
  have hK : (1 : Matrix A A ℂ) ⊗ₖ ρB = ud W (fun k => 1 * mu k.2) := by
    rw [herm_ud hρB.1, ← ud_one (1 : Matrix.unitaryGroup A ℂ), kron_ud]
  set col : A × B → ℂ := fun k => (W : Matrix (A × B) (A × B) ℂ) k j
  have hw : ((1 : Matrix A A ℂ) ⊗ₖ ρB) *ᵥ col = 0 := by
    funext k
    have h1 := congrFun (congrFun (ud_mul_W W (fun k => 1 * mu k.2)) k) j
    rw [← hK, mul_apply, mul_diagonal] at h1
    simp only [mulVec, dotProduct, Pi.zero_apply, col]
    rw [h1, hj]; simp
  have hρw := ker_one_kron ρ hρ ρB hmarg col hw
  have h2 : (star (U : Matrix (A × B) (A × B) ℂ) * (ρ * (W : Matrix (A × B) (A × B) ℂ))) i j = 0 := by
    rw [mul_apply]
    apply Finset.sum_eq_zero; intro k _
    have : (ρ * (W : Matrix (A × B) (A × B) ℂ)) k j = (ρ *ᵥ col) k := by
      simp only [mul_apply, mulVec, dotProduct, col]
    rw [this, hρw]; simp
  rw [← Matrix.mul_assoc, hρe, star_mul_ud, Matrix.mul_assoc, diagonal_mul] at h2
  rcases mul_eq_zero.mp h2 with h | h
  · exact absurd (by exact_mod_cast h) hi
  · exact h

theorem rpow_sub_inv_hasDerivAt (m : ℝ) (hm : 0 < m) :
    HasDerivAt (fun β : ℝ => m ^ (1 - 1 / β)) (Real.log m) 1 := by
  have hg : HasDerivAt (fun β : ℝ => 1 - 1 / β) 1 1 := by
    have := (hasDerivAt_inv (one_ne_zero : (1:ℝ) ≠ 0)).const_sub 1
    simpa [one_div] using this
  have := hg.const_rpow hm
  convert this using 1
  simp

/-- each weighted term `λ_i^{1/β} μ_j^{1-1/β} w_{ij}` is differentiable at `β = 1` -/
theorem term_hasDerivAt (l m w : ℝ) (hl : 0 ≤ l) (hm : 0 ≤ m) (hbad : l ≠ 0 → m = 0 → w = 0) :
    HasDerivAt (fun β : ℝ => l ^ (1 / β) * m ^ (1 - 1 / β) * w)
      (w * (l * (Real.log m - Real.log l))) 1 := by
  rcases hl.eq_or_lt with h0 | hlpos
  · rw [← h0]
    have hev : (fun β : ℝ => (0:ℝ) ^ (1 / β) * m ^ (1 - 1 / β) * w) =ᶠ[nhds 1] fun _ => 0 := by
      filter_upwards [eventually_ne_nhds (one_ne_zero : (1:ℝ) ≠ 0)] with β hβ
      rw [Real.zero_rpow (by simpa using hβ)]; ring
    simp only [zero_mul, mul_zero]
    exact (hasDerivAt_const (1:ℝ) (0:ℝ)).congr_of_eventuallyEq hev
  rcases hm.eq_or_lt with hm0 | hmpos
  · have hw : w = 0 := hbad hlpos.ne' hm0.symm
    rw [hw]
    simp only [mul_zero, zero_mul]
    exact hasDerivAt_const (1:ℝ) (0:ℝ)
  · have h1 := rpow_inv_hasDerivAt l hl
    have h2 := rpow_sub_inv_hasDerivAt m hmpos
    have h3 := (h1.mul h2).mul_const w
    have e : ((-(l * Real.log l)) * m ^ (1 - 1 / (1:ℝ)) + l ^ (1 / (1:ℝ)) * Real.log m) * w =
        w * (l * (Real.log m - Real.log l)) := by norm_num; ring
    rw [e] at h3
    exact h3

theorem term_continuousAt (l m : ℝ) (o : ℂ) (hl : 0 ≤ l) (hm : 0 ≤ m)
    (hbad : l ≠ 0 → m = 0 → o = 0) :
    ContinuousAt (fun β : ℝ => ((l ^ (1 / β) * m ^ (1 - 1 / β) : ℝ) : ℂ) * o) 1 := by
  by_cases ho : o = 0
  · simp only [ho, mul_zero]; exact continuousAt_const
  · have h : HasDerivAt (fun β : ℝ => l ^ (1 / β) * m ^ (1 - 1 / β) * 1)
        (1 * (l * (Real.log m - Real.log l))) 1 :=
      term_hasDerivAt l m 1 hl hm (fun h1 h2 => absurd (hbad h1 h2) ho)
    have hc := h.continuousAt
    simp only [mul_one] at hc
    exact (Complex.continuous_ofReal.continuousAt.comp hc).mul continuousAt_const

end QLimit


section QLimit2
variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
open UnivCorrDetect Filter Topology

def insA (a : A) : Matrix (A × B) B ℂ := of fun x b => if x = (a, b) then 1 else 0

theorem insA_conj_apply (M : Matrix (A × B) (A × B) ℂ) (a : A) (b b' : B) :
    ((insA a : Matrix (A × B) B ℂ)ᴴ * M * (insA a : Matrix (A × B) B ℂ)) b b' = M (a, b) (a, b') := by
  have h1 : ∀ y : A × B, ((insA a : Matrix (A × B) B ℂ)ᴴ * M) b y = M (a, b) y := by
    intro y
    rw [mul_apply, Finset.sum_eq_single (a, b)]
    · simp [insA, conjTranspose_apply]
    · intro x _ hx; simp [insA, conjTranspose_apply, hx]
    · simp
  rw [mul_apply]
  simp_rw [h1]
  rw [Finset.sum_eq_single (a, b')]
  · simp [insA]
  · intro x _ hx; simp [insA, hx]
  · simp

theorem traceLeft_psd {M : Matrix (A × B) (A × B) ℂ} (hM : M.PosSemidef) :
    (QAlgorithms.traceLeft M).PosSemidef := by
  have e : QAlgorithms.traceLeft M = ∑ a : A, (insA a : Matrix (A × B) B ℂ)ᴴ * M *
      (insA a : Matrix (A × B) B ℂ) := by
    ext b b'
    rw [Matrix.sum_apply]
    simp_rw [insA_conj_apply]
    rfl
  rw [e]
  apply Finset.sum_induction _ (fun N : Matrix B B ℂ => N.PosSemidef)
  · intro x y hx hy; exact hx.add hy
  · exact PosSemidef.zero
  · intro a _; exact hM.conjTranspose_mul_mul_same _

theorem trace_traceLeft (M : Matrix (A × B) (A × B) ℂ) :
    (QAlgorithms.traceLeft M).trace = M.trace := by
  simp only [trace, diag_apply, QAlgorithms.traceLeft, of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]

theorem trace_mul_one_kron' (ρ : Matrix (A × B) (A × B) ℂ) (Z : Matrix B B ℂ) :
    (ρ * ((1 : Matrix A A ℂ) ⊗ₖ Z)).trace = (QAlgorithms.traceLeft ρ * Z).trace := by
  simp only [trace, diag_apply, mul_apply, QAlgorithms.traceLeft, of_apply, kroneckerMap_apply,
    Fintype.sum_prod_type, one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro b _
  have h : ∀ x : A, (∑ x1 : A, ∑ x2 : B, if x1 = x then ρ (x, b) (x1, x2) * Z x2 b else 0) =
      ∑ x2, ρ (x, b) (x, x2) * Z x2 b := by
    intro x
    rw [Finset.sum_eq_single x]
    · simp
    · intro x1 _ hx; apply Finset.sum_eq_zero; intro x2 _; rw [if_neg hx]
    · simp
  rw [Finset.sum_congr rfl (fun x _ => h x), Finset.sum_comm]

noncomputable def Hq (ρ : Matrix (A × B) (A × B) ℂ) (β : ℝ) : Matrix A A ℂ :=
  QAlgorithms.traceRight (cfc (fun z : ℝ => z ^ (1 / β)) ρ *
    ((1 : Matrix A A ℂ) ⊗ₖ cfc (fun z : ℝ => z ^ (1 - 1 / β)) (QAlgorithms.traceLeft ρ)))

theorem Hq_psd (ρ : Matrix (A × B) (A × B) ℂ) (hρ : ρ.PosSemidef) (β : ℝ) :
    (Hq ρ β).PosSemidef :=
  traceRight_mul_one_kron_psd (cfc_rpow_psd hρ _) (cfc_rpow_psd (traceLeft_psd hρ) _)

theorem ud_mul_ud_entry {N : Type} [Fintype N] [DecidableEq N] (U W : Matrix.unitaryGroup N ℂ)
    (x y : N → ℝ) (k l : N) :
    (ud U x * ud W y) k l = ∑ j, (∑ i, (U : Matrix N N ℂ) k i *
      (((x i * y j : ℝ) : ℂ) * (star (U : Matrix N N ℂ) * (W : Matrix N N ℂ)) i j)) *
        star (W : Matrix N N ℂ) j l := by
  have e : ud U x * ud W y = (U : Matrix N N ℂ) * (diagonal (fun i => (x i : ℂ)) *
      (star (U : Matrix N N ℂ) * (W : Matrix N N ℂ)) * diagonal (fun i => (y i : ℂ))) *
        star (W : Matrix N N ℂ) := by
    unfold ud; simp only [Matrix.mul_assoc]
  rw [e, mul_apply]
  apply Finset.sum_congr rfl; intro j _
  congr 1
  rw [mul_apply]
  apply Finset.sum_congr rfl; intro i _
  congr 1
  rw [mul_diagonal, diagonal_mul]
  push_cast; ring

end QLimit2


section QLimit3
variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
open UnivCorrDetect Filter Topology

theorem one_kron_ud (V : Matrix.unitaryGroup B ℂ) (z : B → ℝ) :
    (1 : Matrix A A ℂ) ⊗ₖ ud V z = ud (kronU (1 : Matrix.unitaryGroup A ℂ) V) (fun k => z k.2) := by
  rw [← ud_one (1 : Matrix.unitaryGroup A ℂ), kron_ud]
  simp only [one_mul]

theorem Hq_ud (ρ : Matrix (A × B) (A × B) ℂ) (hρ : ρ.PosSemidef) (β : ℝ) :
    Hq ρ β = QAlgorithms.traceRight
      (ud hρ.1.eigenvectorUnitary (fun i => hρ.1.eigenvalues i ^ (1 / β)) *
        ud (kronU (1 : Matrix.unitaryGroup A ℂ) (traceLeft_psd hρ).1.eigenvectorUnitary)
          (fun k => (traceLeft_psd hρ).1.eigenvalues k.2 ^ (1 - 1 / β))) := by
  unfold Hq
  rw [cfc_udiag _ hρ.1 _ _ (herm_ud hρ.1),
    cfc_udiag _ (traceLeft_psd hρ).1 _ _ (herm_ud (traceLeft_psd hρ).1)]
  rw [show ((traceLeft_psd hρ).1.eigenvectorUnitary : Matrix B B ℂ) *
      diagonal (fun i => (((traceLeft_psd hρ).1.eigenvalues i ^ (1 - 1 / β) : ℝ) : ℂ)) *
      star ((traceLeft_psd hρ).1.eigenvectorUnitary : Matrix B B ℂ) =
      ud (traceLeft_psd hρ).1.eigenvectorUnitary
        (fun i => (traceLeft_psd hρ).1.eigenvalues i ^ (1 - 1 / β)) from rfl, one_kron_ud]
  rfl

theorem Hq_continuousAt (ρ : Matrix (A × B) (A × B) ℂ) (hρ : ρ.PosSemidef) :
    ContinuousAt (Hq ρ) 1 := by
  rw [show Hq ρ = fun β => QAlgorithms.traceRight
      (ud hρ.1.eigenvectorUnitary (fun i => hρ.1.eigenvalues i ^ (1 / β)) *
        ud (kronU (1 : Matrix.unitaryGroup A ℂ) (traceLeft_psd hρ).1.eigenvectorUnitary)
          (fun k => (traceLeft_psd hρ).1.eigenvalues k.2 ^ (1 - 1 / β))) from
      funext (Hq_ud ρ hρ)]
  apply continuousAt_pi.mpr; intro a
  apply continuousAt_pi.mpr; intro a'
  simp only [QAlgorithms.traceRight, of_apply, ud_mul_ud_entry]
  exact tendsto_finsetSum _ (fun h _ => tendsto_finsetSum _ (fun j _ =>
    (tendsto_finsetSum _ (fun i _ => continuousAt_const.mul
      (term_continuousAt _ _ _ (hρ.eigenvalues_nonneg i) ((traceLeft_psd hρ).eigenvalues_nonneg j.2)
        (fun hi hj => overlap_zero ρ hρ _ (traceLeft_psd hρ) rfl i j hi hj)))).mul
      continuousAt_const))

theorem Hq_trace (ρ : Matrix (A × B) (A × B) ℂ) (hρ : ρ.PosSemidef) (β : ℝ) :
    (Hq ρ β).trace.re = ∑ i, ∑ j, hρ.1.eigenvalues i ^ (1 / β) *
      (traceLeft_psd hρ).1.eigenvalues j.2 ^ (1 - 1 / β) *
      ‖(star (hρ.1.eigenvectorUnitary : Matrix (A × B) (A × B) ℂ) *
        (kronU (1 : Matrix.unitaryGroup A ℂ) (traceLeft_psd hρ).1.eigenvectorUnitary :
          Matrix (A × B) (A × B) ℂ)) i j‖ ^ 2 := by
  rw [Hq_ud ρ hρ, trace_traceRight, trace_ud_mul_ud]

theorem Hq_trace_hasDerivAt (ρ : Matrix (A × B) (A × B) ℂ) (hρ : ρ.PosSemidef) :
    HasDerivAt (fun β => (Hq ρ β).trace.re)
      (∑ i, ∑ j, ‖(star (hρ.1.eigenvectorUnitary : Matrix (A × B) (A × B) ℂ) *
        (kronU (1 : Matrix.unitaryGroup A ℂ) (traceLeft_psd hρ).1.eigenvectorUnitary :
          Matrix (A × B) (A × B) ℂ)) i j‖ ^ 2 *
        (hρ.1.eigenvalues i * (Real.log ((traceLeft_psd hρ).1.eigenvalues j.2) -
          Real.log (hρ.1.eigenvalues i)))) 1 := by
  rw [show (fun β => (Hq ρ β).trace.re) = fun β => ∑ i, ∑ j, hρ.1.eigenvalues i ^ (1 / β) *
      (traceLeft_psd hρ).1.eigenvalues j.2 ^ (1 - 1 / β) *
      ‖(star (hρ.1.eigenvectorUnitary : Matrix (A × B) (A × B) ℂ) *
        (kronU (1 : Matrix.unitaryGroup A ℂ) (traceLeft_psd hρ).1.eigenvectorUnitary :
          Matrix (A × B) (A × B) ℂ)) i j‖ ^ 2 from funext (Hq_trace ρ hρ)]
  apply HasDerivAt.fun_sum; intro i _
  apply HasDerivAt.fun_sum; intro j _
  exact term_hasDerivAt _ _ _ (hρ.eigenvalues_nonneg i) ((traceLeft_psd hρ).eigenvalues_nonneg j.2)
    (fun hi hj => by rw [overlap_zero ρ hρ _ (traceLeft_psd hρ) rfl i j hi hj]; simp)

end QLimit3


section QLimit4
variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
open UnivCorrDetect Filter Topology

theorem Hq_one (ρ : Matrix (A × B) (A × B) ℂ) (hρ : ρ.PosSemidef) :
    Hq ρ 1 = QAlgorithms.traceRight ρ := by
  rw [Hq_ud ρ hρ]
  have e1 : (fun i => hρ.1.eigenvalues i ^ (1 / (1:ℝ))) = hρ.1.eigenvalues := by
    funext i; simp
  have e2 : (fun k : A × B => (traceLeft_psd hρ).1.eigenvalues k.2 ^ (1 - 1 / (1:ℝ))) =
      fun _ => 1 := by
    funext k; simp
  rw [e1, e2, ud_one, Matrix.mul_one, ← herm_ud hρ.1]

theorem d_value (ρ : Matrix (A × B) (A × B) ℂ) (hρ : ρ.PosSemidef) :
    ∑ i, ∑ j, ‖(star (hρ.1.eigenvectorUnitary : Matrix (A × B) (A × B) ℂ) *
        (kronU (1 : Matrix.unitaryGroup A ℂ) (traceLeft_psd hρ).1.eigenvectorUnitary :
          Matrix (A × B) (A × B) ℂ)) i j‖ ^ 2 *
        (hρ.1.eigenvalues i * (Real.log ((traceLeft_psd hρ).1.eigenvalues j.2) -
          Real.log (hρ.1.eigenvalues i))) =
      -(Real.log 2 * QAlgorithms.vnEntropy (QAlgorithms.traceLeft ρ)) +
        Real.log 2 * QAlgorithms.vnEntropy ρ := by
  set U := hρ.1.eigenvectorUnitary
  set lam := hρ.1.eigenvalues
  set hB := traceLeft_psd hρ
  set V := hB.1.eigenvectorUnitary
  set mu := hB.1.eigenvalues
  set W := kronU (1 : Matrix.unitaryGroup A ℂ) V
  have hsplit : ∀ i j, ‖(star (U : Matrix (A × B) (A × B) ℂ) * (W : Matrix (A × B) (A × B) ℂ)) i j‖ ^ 2 *
      (lam i * (Real.log (mu j.2) - Real.log (lam i))) =
      lam i * Real.log (mu j.2) * ‖(star (U : Matrix (A × B) (A × B) ℂ) *
        (W : Matrix (A × B) (A × B) ℂ)) i j‖ ^ 2 -
      lam i * Real.log (lam i) * ‖(star (U : Matrix (A × B) (A × B) ℂ) *
        (W : Matrix (A × B) (A × B) ℂ)) i j‖ ^ 2 := by
    intros; ring
  simp only [hsplit, Finset.sum_sub_distrib]
  have h1' := trace_ud_mul_ud U W lam (fun k => Real.log (mu k.2))
  have h1 : ∑ i, ∑ j, lam i * Real.log (mu j.2) * ‖(star (U : Matrix (A × B) (A × B) ℂ) *
      (W : Matrix (A × B) (A × B) ℂ)) i j‖ ^ 2 =
      -(Real.log 2 * QAlgorithms.vnEntropy (QAlgorithms.traceLeft ρ)) := by
    rw [← h1', ← one_kron_ud V (fun c => Real.log (mu c)), ← herm_ud hρ.1, trace_mul_one_kron']
    have hBe : QAlgorithms.traceLeft ρ = ud V mu := herm_ud hB.1
    rw [hBe, ← log_trace_cfc _ (ud_herm V mu), trace_cfc_ud (ud_herm V mu) V mu rfl, ud_mul,
      trace_ud, Complex.re_sum]
    simp
  have hrow : ∀ i, ∑ j, ‖(star (U : Matrix (A × B) (A × B) ℂ) *
      (W : Matrix (A × B) (A × B) ℂ)) i j‖ ^ 2 = 1 := by
    intro i; exact unitary_row (star U * W) i
  have h2 : ∑ i, ∑ j, lam i * Real.log (lam i) * ‖(star (U : Matrix (A × B) (A × B) ℂ) *
      (W : Matrix (A × B) (A × B) ℂ)) i j‖ ^ 2 = -(Real.log 2 * QAlgorithms.vnEntropy ρ) := by
    simp only [← Finset.mul_sum, hrow, mul_one]
    rw [← log_trace_cfc _ hρ.1, trace_cfc_ud hρ.1 _ _ (herm_ud hρ.1)]
  rw [h1, h2]; ring

end QLimit4


section QLimit5
variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
open UnivCorrDetect Filter Topology

theorem renyi_limit_q (ρ : Matrix (A × B) (A × B) ℂ) (hρ : QAlgorithms.IsDensityMatrix ρ)
    (y : ℝ) (hy : y < DattaDiscord.mutualInfo ρ) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧
      (1 - t) * Real.logb 2 ((cfc (fun z : ℝ => z ^ (1 / (1 - t)))
        (QAlgorithms.traceRight (cfc (fun z : ℝ => z ^ (1 - t)) ρ *
          ((1 : Matrix A A ℂ) ⊗ₖ cfc (fun z : ℝ => z ^ t) (QAlgorithms.traceLeft ρ))))).trace.re) <
        -(t * y) := by
  haveI hne : Nonempty (A × B) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := hρ.2
    rw [trace, Finset.univ_eq_empty, Finset.sum_empty] at this
    exact zero_ne_one this
  haveI : Nonempty A := ⟨(Classical.arbitrary (A × B)).1⟩
  set I := DattaDiscord.mutualInfo ρ with hIdef
  set d := ∑ i, ∑ j, ‖(star (hρ.1.1.eigenvectorUnitary : Matrix (A × B) (A × B) ℂ) *
        (kronU (1 : Matrix.unitaryGroup A ℂ) (traceLeft_psd hρ.1).1.eigenvectorUnitary :
          Matrix (A × B) (A × B) ℂ)) i j‖ ^ 2 *
        (hρ.1.1.eigenvalues i * (Real.log ((traceLeft_psd hρ.1).1.eigenvalues j.2) -
          Real.log (hρ.1.1.eigenvalues i))) with hddef
  have hG := Matrix.hasDerivAt_trace_rpow_at_one (Hq ρ) (Hq_continuousAt ρ hρ.1)
    (Hq_psd ρ hρ.1) d (Hq_trace_hasDerivAt ρ hρ.1)
  have hH1 := Hq_one ρ hρ.1
  have hρA : QAlgorithms.IsDensityMatrix (QAlgorithms.traceRight ρ) := traceRight_density hρ
  have hG1 : (cfc (fun z : ℝ => z ^ (1:ℝ)) (Hq ρ 1)).trace.re = 1 := by
    rw [hH1, show (fun z : ℝ => z ^ (1:ℝ)) = id by funext z; simp,
      cfc_id ℝ _ (show IsSelfAdjoint (QAlgorithms.traceRight ρ) from hρA.1.1), hρA.2,
      Complex.one_re]
  have hD : d + (cfc (fun z : ℝ => z * Real.log z) (Hq ρ 1)).trace.re =
      -(Real.log 2 * I) := by
    rw [hH1, hddef, d_value ρ hρ.1, log_trace_cfc _ hρA.1.1, hIdef]
    unfold DattaDiscord.mutualInfo
    ring
  set G : ℝ → ℝ := fun β => (cfc (fun z : ℝ => z ^ β) (Hq ρ β)).trace.re with hGdef
  have hG1' : G 1 = 1 := hG1
  have hlogG : HasDerivAt (fun β => Real.log (G β)) (-(Real.log 2 * I)) 1 := by
    have := hG.log (by rw [hG1']; norm_num)
    rw [hD, hG1', div_one] at this
    exact this
  have hslope := hasDerivAt_iff_tendsto_slope.mp hlogG
  have hslope' : Tendsto (slope (fun β => Real.log (G β)) 1) (𝓝[>] 1)
      (𝓝 (-(Real.log 2 * I))) :=
    hslope.mono_left (nhdsWithin_mono _ (fun z hz => ne_of_gt hz))
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlt : -(Real.log 2 * I) < -(Real.log 2 * y) := by nlinarith
  have hev := hslope'.eventually (gt_mem_nhds hlt)
  have hGcont : ContinuousAt G 1 := hG.continuousAt
  have hGpos : ∀ᶠ β in 𝓝[>] (1:ℝ), 0 < G β := by
    have := hGcont.eventually (lt_mem_nhds (show (0:ℝ) < G 1 by rw [hG1']; norm_num))
    exact nhdsWithin_le_nhds this
  obtain ⟨β, ⟨hβslope, hβpos⟩, hβ1⟩ := ((hev.and hGpos).and self_mem_nhdsWithin).exists
  have hβ1' : (1:ℝ) < β := hβ1
  have hβ0 : 0 < β := by linarith
  refine ⟨1 - 1 / β, ?_, ?_, ?_⟩
  · have : 1 / β < 1 := by rw [div_lt_one hβ0]; exact hβ1'
    linarith
  · have : 0 < 1 / β := by positivity
    linarith
  · have h1t : 1 - (1 - 1 / β) = 1 / β := by ring
    have h1t' : 1 / (1 - (1 - 1 / β)) = β := by rw [h1t]; field_simp
    rw [h1t', h1t]
    change 1 / β * Real.logb 2 (G β) < -((1 - 1 / β) * y)
    rw [slope_def_field, hG1', Real.log_one, sub_zero] at hβslope
    have hb1 : 0 < β - 1 := by linarith
    have h3 : Real.log (G β) < -(Real.log 2 * y) * (β - 1) := by
      rwa [div_lt_iff₀ hb1] at hβslope
    rw [Real.logb]
    have key : 1 / β * (Real.log (G β) / Real.log 2) = Real.log (G β) / (β * Real.log 2) := by
      field_simp
    have key2 : -((1 - 1 / β) * y) = (-(Real.log 2 * y) * (β - 1)) / (β * Real.log 2) := by
      field_simp
    rw [key, key2]
    exact div_lt_div_of_pos_right h3 (by positivity)

end QLimit5


section Main8T
variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
open UnivCorrDetect

theorem typeI8_T (a : ℝ) (ρB : Matrix B B ℂ) (hρB : QAlgorithms.IsDensityMatrix ρB)
    (ρ : Matrix (A × B) (A × B) ℂ) (hρ : QAlgorithms.IsDensityMatrix ρ)
    (hmarg : QAlgorithms.traceLeft ρ = ρB) (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) (n : ℕ) :
    (tensorPow ρ n * (1 - testP8 (A := A) a ρB n)).trace.re ≤
      ((n : ℝ) + 1) ^ (Fintype.card Unit * Fintype.card (A × A)) *
        (((2:ℝ) ^ ((n:ℝ) * a)) ^ t *
          (((cfc (fun z : ℝ => z ^ (1 / (1 - t))) (QAlgorithms.traceRight
            (cfc (fun z : ℝ => z ^ (1 - t)) ρ * ((1 : Matrix A A ℂ) ⊗ₖ
              cfc (fun z : ℝ => z ^ t) ρB)))).trace.re) ^ (1 - t)) ^ n) := by
  haveI : Nonempty (A × B) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := hρ.2
    rw [trace, Finset.univ_eq_empty, Finset.sum_empty] at this
    exact zero_ne_one this
  set c := (2:ℝ) ^ ((n:ℝ) * a) with hcdef
  have hc : 0 < c := by positivity
  have hd : (0 : ℝ) < Fintype.card (A × B) := by exact_mod_cast Fintype.card_pos
  have hε : (0 : ℝ) < (1 / (Fintype.card (A × B) : ℝ)) ^ n := by positivity
  set M0 := ((n : ℝ) + 1) ^ (Fintype.card Unit * Fintype.card (A × A)) with hM0
  have hρn : (tensorPow ρ n).PosSemidef := tensorProd_psd (fun _ : Fin n => ρ) (fun _ => hρ.1)
  have hcomm : Commute (tensorPow ρ n) (S0 (B := A × B) n) :=
    commute_ptr2_Xi (fun _ : Fin n => ()) _
      (fun π hπ => tensorProd_commute_permM (fun _ : Fin n => ()) (fun _ => ρ) π hπ)
  have hdomρ : (S0 (B := A × B) n - tensorPow ρ n).PosSemidef :=
    domination (fun _ : Fin n => ()) (fun _ => ρ) (fun _ => hρ)
  have h1 := typeI_block (tensorPow ρ n) (S0 (B := A × B) n) (M8 (A := A) ρB n) hρn
    (S0_psd n).1 (M8_psd ρB hρB.1 n) (M8_comm ρB n) hcomm _ hε
    (Sx_pos (X := Unit) (B := A × B) (fun _ => ())) hdomρ c t hc ht0 ht1
  -- rewrite the right-hand side
  have hpowρ : cfc (fun z : ℝ => z ^ (1 - t)) (tensorPow ρ n) =
      tensorPow (cfc (fun z : ℝ => z ^ (1 - t)) ρ) n :=
    cfc_tensorProd_rpow (fun _ : Fin n => ρ) (fun _ => hρ.1) _
  have hpowB : cfc (fun z : ℝ => z ^ t) (tensorPow ρB n) =
      tensorPow (cfc (fun z : ℝ => z ^ t) ρB) n :=
    cfc_tensorProd_rpow (fun _ : Fin n => ρB) (fun _ => hρB.1) _
  have hpowM : cfc (fun z : ℝ => z ^ t) (M8 (A := A) ρB n) =
      kr (cfc (fun z : ℝ => z ^ t) (S0 (B := A) n)) (tensorPow (cfc (fun z : ℝ => z ^ t) ρB) n) := by
    unfold M8
    rw [cfc_kr_rpow (S0_psd n) (show (tensorPow ρB n).PosSemidef from
      tensorProd_psd (fun _ : Fin n => ρB) (fun _ => hρB.1)), hpowB]
  rw [hpowρ, hpowM, trace_tensorPow_kr] at h1
  set Y := QAlgorithms.traceRight (cfc (fun z : ℝ => z ^ (1 - t)) ρ *
    ((1 : Matrix A A ℂ) ⊗ₖ cfc (fun z : ℝ => z ^ t) ρB)) with hYdef
  have hYpsd : Y.PosSemidef :=
    traceRight_mul_one_kron_psd (cfc_rpow_psd hρ.1 _) (cfc_rpow_psd hρB.1 _)
  have hHol := holder_trace (tensorPow Y n) (S0 (B := A) n)
    (tensorProd_psd (fun _ : Fin n => Y) (fun _ => hYpsd)) (S0_psd n) t ht0 ht1
  have hpow : cfc (fun z : ℝ => z ^ (1 / (1 - t))) (tensorPow Y n) =
      tensorPow (cfc (fun z : ℝ => z ^ (1 / (1 - t))) Y) n :=
    cfc_tensorProd_rpow (fun _ : Fin n => Y) (fun _ => hYpsd) _
  have hY' := cfc_rpow_psd hYpsd (1 / (1 - t))
  set T := (cfc (fun z : ℝ => z ^ (1 / (1 - t))) Y).trace.re with hT
  have hT0 : 0 ≤ T := by
    have h := hY'.trace_nonneg.1
    rw [Complex.zero_re] at h
    exact h
  have htrpow : (cfc (fun z : ℝ => z ^ (1 / (1 - t))) (tensorPow Y n)).trace.re = T ^ n := by
    rw [hpow]
    show (tensorProd (fun _ : Fin n => cfc (fun z : ℝ => z ^ (1 / (1 - t))) Y)).trace.re = T ^ n
    rw [trace_tensorProd, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      herm_trace_real hY'.1, ← Complex.ofReal_pow, Complex.ofReal_re]
  have hS0tr := trace_S0_le (B := A) n
  have hS0nn : 0 ≤ (S0 (B := A) n).trace.re := by
    have h := (S0_psd (B := A) n).trace_nonneg.1
    rw [Complex.zero_re] at h
    exact h
  have hM01 : 1 ≤ M0 := by
    rw [hM0]; apply one_le_pow₀; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have hS0t : (S0 (B := A) n).trace.re ^ t ≤ M0 := by
    calc (S0 (B := A) n).trace.re ^ t ≤ M0 ^ t := Real.rpow_le_rpow hS0nn hS0tr ht0.le
      _ ≤ M0 ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le hM01 ht1.le
      _ = M0 := Real.rpow_one M0
  have hTn : (T ^ n) ^ (1 - t) = (T ^ (1 - t)) ^ n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hT0, mul_comm, Real.rpow_mul hT0, Real.rpow_natCast]
  have hTt : 0 ≤ T ^ (1 - t) := Real.rpow_nonneg hT0 _
  have hct : 0 ≤ c ^ t := Real.rpow_nonneg hc.le t
  calc (tensorPow ρ n * (1 - testP8 (A := A) a ρB n)).trace.re
      ≤ c ^ t * (tensorPow Y n * cfc (fun z : ℝ => z ^ t) (S0 (B := A) n)).trace.re := h1
    _ ≤ c ^ t * ((T ^ n) ^ (1 - t) * (S0 (B := A) n).trace.re ^ t) := by
        apply mul_le_mul_of_nonneg_left _ hct
        rw [← htrpow]; exact hHol
    _ ≤ c ^ t * ((T ^ (1 - t)) ^ n * M0) := by
        apply mul_le_mul_of_nonneg_left _ hct
        rw [hTn]
        exact mul_le_mul_of_nonneg_left hS0t (pow_nonneg hTt n)
    _ = M0 * (c ^ t * (T ^ (1 - t)) ^ n) := by ring

end Main8T


section GenHN
variable {J : Type} [Fintype J] [DecidableEq J]
open UnivCorrDetect

noncomputable def SsumG {M : ℕ} (T : Fin M → Matrix J J ℂ) : Matrix J J ℂ := ∑ m, T m

noncomputable def GsG {M : ℕ} (T : Fin M → Matrix J J ℂ) : Matrix J J ℂ :=
  QAlgorithms.Papers.Independent.Next46.P39.inverseSqrt (SsumG T)

noncomputable def LamG {M : ℕ} (hM : 0 < M) (T : Fin M → Matrix J J ℂ) (m : Fin M) :
    Matrix J J ℂ :=
  GsG T * T m * GsG T + (if m = ⟨0, hM⟩ then 1 - GsG T * SsumG T * GsG T else 0)

variable {M : ℕ} (T : Fin M → Matrix J J ℂ) (hT : ∀ m, QAlgorithms.IsEffect (T m))
include hT

theorem SsumG_psd : (SsumG T).PosSemidef := by
  unfold SsumG
  apply Finset.sum_induction _ (fun N : Matrix J J ℂ => N.PosSemidef)
  · intro x y hx hy; exact hx.add hy
  · exact PosSemidef.zero
  · intro m _; exact (hT m).1

theorem GsG_ud : GsG T = ud (SsumG_psd T hT).1.eigenvectorUnitary
      (fun k => (Real.sqrt ((SsumG_psd T hT).1.eigenvalues k))⁻¹) := by
  unfold GsG QAlgorithms.Papers.Independent.Next46.P39.inverseSqrt
  rw [cfc_udiag _ (SsumG_psd T hT).1 _ _ (herm_ud (SsumG_psd T hT).1)]
  rfl

theorem GsG_herm : (GsG T)ᴴ = GsG T := by
  rw [GsG_ud T hT]; exact ud_herm _ _

theorem one_sub_GSG_psdG : (1 - GsG T * SsumG T * GsG T).PosSemidef := by
  set U := (SsumG_psd T hT).1.eigenvectorUnitary
  set ev := (SsumG_psd T hT).1.eigenvalues
  have hS : SsumG T = ud U ev := herm_ud (SsumG_psd T hT).1
  have hG : GsG T = ud U (fun k => (Real.sqrt (ev k))⁻¹) := GsG_ud T hT
  rw [hG, hS, ud_mul, ud_mul, ← ud_one U, ud_sub]
  apply ud_psd
  intro k
  have hv : 0 ≤ ev k := (SsumG_psd T hT).eigenvalues_nonneg k
  rcases hv.eq_or_lt with h | h
  · rw [← h]; simp
  · have hs : Real.sqrt (ev k) ≠ 0 := (Real.sqrt_pos.mpr h).ne'
    have : (Real.sqrt (ev k))⁻¹ * ev k * (Real.sqrt (ev k))⁻¹ = 1 := by
      field_simp
      nlinarith [Real.sq_sqrt h.le, Real.mul_self_sqrt h.le]
    rw [this]; norm_num

theorem LamG_psd (hM : 0 < M) (m : Fin M) : (LamG hM T m).PosSemidef := by
  unfold LamG
  apply PosSemidef.add
  · have := (hT m).1.conjTranspose_mul_mul_same (GsG T)
    rwa [GsG_herm T hT] at this
  · split_ifs
    · exact one_sub_GSG_psdG T hT
    · exact PosSemidef.zero

theorem LamG_sum (hM : 0 < M) : ∑ m, LamG hM T m = 1 := by
  unfold LamG
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ (⟨0, hM⟩ : Fin M),
    if_pos (Finset.mem_univ _), ← Finset.sum_mul, ← Finset.mul_sum]
  unfold SsumG
  abel

theorem LamG_povm (hM : 0 < M) : IsPOVM (LamG hM T) :=
  ⟨LamG_psd T hT hM, LamG_sum T hT hM⟩

theorem hn_boundG [Nonempty J] (hM : 0 < M) (m : Fin M) (ρ : Matrix J J ℂ)
    (hρ : QAlgorithms.IsDensityMatrix ρ) :
    1 - (LamG hM T m * ρ).trace.re ≤
      2 * ((1 - T m) * ρ).trace.re + 4 * ∑ m' ∈ Finset.univ.erase m, (T m' * ρ).trace.re := by
  have hrest : SsumG T - T m = ∑ m' ∈ Finset.univ.erase m, T m' := by
    unfold SsumG
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m)]
    abel
  have hrest_psd : (SsumG T - T m).PosSemidef := by
    rw [hrest]
    apply Finset.sum_induction _ (fun N : Matrix J J ℂ => N.PosSemidef)
    · intro x y hx hy; exact hx.add hy
    · exact PosSemidef.zero
    · intro m' _; exact (hT m').1
  have hHN := QAlgorithms.Papers.Independent.Gap48.P38.lemma4_hayashiNagaoka J
    (T m) (SsumG T) (hT m) hrest_psd
  set Q := T m with hQ
  set S := SsumG T with hS
  have hHN' : ((2 : ℂ) • (1 - Q) + (4 : ℂ) • (S - Q) - (1 - GsG T * Q * GsG T)).PosSemidef := hHN
  set G := GsG T with hG
  have h1 := trace_psd_mul_nonneg hHN' hρ.1
  have e1 : ((1 - G * Q * G) * ρ).trace.re = 1 - (G * Q * G * ρ).trace.re := by
    rw [sub_mul, one_mul, trace_sub, Complex.sub_re, hρ.2, Complex.one_re]
  have hD : (((2 : ℂ) • (1 - Q) + (4 : ℂ) • (S - Q) - (1 - G * Q * G)) * ρ).trace.re =
      2 * ((1 - Q) * ρ).trace.re + 4 * ((S - Q) * ρ).trace.re -
        (1 - (G * Q * G * ρ).trace.re) := by
    rw [sub_mul, add_mul, smul_mul_assoc, smul_mul_assoc, trace_sub, trace_add, trace_smul,
      trace_smul, Complex.sub_re, Complex.add_re, e1]
    simp
  rw [hD] at h1
  have hsum : ((S - Q) * ρ).trace.re = ∑ m' ∈ Finset.univ.erase m, (T m' * ρ).trace.re := by
    rw [hrest, Finset.sum_mul, trace_sum, Complex.re_sum]
  have h2 : 0 ≤ ((if m = ⟨0, hM⟩ then 1 - G * S * G else 0) * ρ).trace.re := by
    split_ifs
    · exact trace_psd_mul_nonneg (one_sub_GSG_psdG T hT) hρ.1
    · simp
  have hLam : (LamG hM T m * ρ).trace.re = (G * Q * G * ρ).trace.re +
      ((if m = ⟨0, hM⟩ then 1 - G * S * G else 0) * ρ).trace.re := by
    unfold LamG; rw [add_mul, trace_add, Complex.add_re]
  rw [hLam, ← hsum]
  linarith

end GenHN


section EAcode
variable {A B C : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C]
open UnivCorrDetect

abbrev EAt (A : Type) (M n : ℕ) := Fin M → Fin n → A

noncomputable def eE (A : Type) [Fintype A] [DecidableEq A] (M n : ℕ) :
    EAt A M n ≃ Fin (Fintype.card (EAt A M n)) := Fintype.equivFin _

/-- the shared state `θ^{⊗ M n}`: register `m`, position `k` -/
noncomputable def thetaC (θ : Matrix (A × C) (A × C) ℂ) (M n : ℕ) :
    Matrix (Fin (Fintype.card (EAt A M n)) × Fin (Fintype.card (EAt C M n)))
      (Fin (Fintype.card (EAt A M n)) × Fin (Fintype.card (EAt C M n))) ℂ :=
  of fun p q => ∏ m, ∏ k, θ ((eE A M n).symm p.1 m k, (eE C M n).symm p.2 m k)
    ((eE A M n).symm q.1 m k, (eE C M n).symm q.2 m k)

theorem thetaC_eq (θ : Matrix (A × C) (A × C) ℂ) (M n : ℕ) :
    thetaC θ M n = (tensorPow θ (M * n)).submatrix
      (fun p l => ((eE A M n).symm p.1 (finProdFinEquiv.symm l).1 (finProdFinEquiv.symm l).2,
        (eE C M n).symm p.2 (finProdFinEquiv.symm l).1 (finProdFinEquiv.symm l).2))
      (fun p l => ((eE A M n).symm p.1 (finProdFinEquiv.symm l).1 (finProdFinEquiv.symm l).2,
        (eE C M n).symm p.2 (finProdFinEquiv.symm l).1 (finProdFinEquiv.symm l).2)) := by
  ext p q
  simp only [thetaC, tensorPow, of_apply, submatrix_apply]
  rw [← Fintype.prod_prod_type']
  exact Fintype.prod_equiv finProdFinEquiv _ _ (fun x => by simp)

theorem thetaC_density (θ : Matrix (A × C) (A × C) ℂ) (hθ : QAlgorithms.IsDensityMatrix θ)
    (M n : ℕ) : QAlgorithms.IsDensityMatrix (thetaC θ M n) := by
  refine ⟨?_, ?_⟩
  · rw [thetaC_eq]
    exact (tensorProd_psd (fun _ : Fin (M * n) => θ) (fun _ => hθ.1)).submatrix _
  · simp only [trace, diag_apply, thetaC, of_apply]
    rw [Fintype.sum_prod_type]
    rw [← (eE A M n).sum_comp]
    simp only [Equiv.symm_apply_apply]
    have h1 : ∀ e : EAt A M n, ∑ j : Fin (Fintype.card (EAt C M n)),
        ∏ m, ∏ k, θ (e m k, (eE C M n).symm j m k) (e m k, (eE C M n).symm j m k) =
        ∏ m, ∑ γ : Fin n → C, ∏ k, θ (e m k, γ k) (e m k, γ k) := by
      intro e
      rw [← (eE C M n).sum_comp]
      simp only [Equiv.symm_apply_apply]
      rw [Finset.prod_univ_sum (fun _ => (Finset.univ : Finset (Fin n → C)))
        (fun m γ => ∏ k, θ (e m k, γ k) (e m k, γ k)), Fintype.piFinset_univ]
    simp only [h1]
    have hprod := Finset.prod_univ_sum (fun _ : Fin M => (Finset.univ : Finset (Fin n → A)))
      (fun m u => ∑ γ : Fin n → C, ∏ k, θ (u k, γ k) (u k, γ k))
    rw [Fintype.piFinset_univ] at hprod
    rw [← hprod]
    have h2 : ∀ u : Fin n → A, ∑ γ : Fin n → C, ∏ k, θ (u k, γ k) (u k, γ k) =
        ∏ k, ∑ c, θ (u k, c) (u k, c) := by
      intro u
      rw [Finset.prod_univ_sum (fun _ => (Finset.univ : Finset C))
        (fun k c => θ (u k, c) (u k, c)), Fintype.piFinset_univ]
    simp only [h2]
    have h3 : ∑ u : Fin n → A, ∏ k, ∑ c, θ (u k, c) (u k, c) = ∏ k : Fin n, ∑ a, ∑ c, θ (a, c) (a, c) := by
      rw [Finset.prod_univ_sum (fun _ => (Finset.univ : Finset A))
        (fun k a => ∑ c, θ (a, c) (a, c)), Fintype.piFinset_univ]
    have htr : ∑ a, ∑ c, θ (a, c) (a, c) = 1 := by
      have := hθ.2
      simp only [trace, diag_apply, Fintype.sum_prod_type] at this
      exact this
    rw [h3, htr]
    simp

/-- Kraus operators of "keep register `m`, trace out the others" -/
noncomputable def encK (M n : ℕ) (m : Fin M) (r : {x // x ≠ m} → Fin n → A) :
    Matrix (Fin n → A) (Fin (Fintype.card (EAt A M n))) ℂ :=
  of fun a i => if (eE A M n).symm i = (Equiv.funSplitAt m (Fin n → A)).symm (a, r) then 1 else 0

theorem encK_complete (M n : ℕ) (m : Fin M) :
    ∑ r, (encK (A := A) M n m r)ᴴ * encK M n m r = 1 := by
  ext i i'
  rw [Matrix.sum_apply]
  simp only [mul_apply, conjTranspose_apply, encK, of_apply]
  have h : ∀ r : {x // x ≠ m} → Fin n → A, ∀ a : Fin n → A,
      star (if (eE A M n).symm i = (Equiv.funSplitAt m (Fin n → A)).symm (a, r) then (1:ℂ) else 0) *
        (if (eE A M n).symm i' = (Equiv.funSplitAt m (Fin n → A)).symm (a, r) then 1 else 0) =
      (fun e => if (eE A M n).symm i = e then (if (eE A M n).symm i' = e then (1:ℂ) else 0) else 0)
        ((Equiv.funSplitAt m (Fin n → A)).symm (a, r)) := by
    intro r a
    split_ifs <;> simp_all
  simp only [h]
  rw [Finset.sum_comm, ← Fintype.sum_prod_type']
  rw [(Equiv.funSplitAt m (Fin n → A)).symm.sum_comp
    (fun e => if (eE A M n).symm i = e then (if (eE A M n).symm i' = e then (1:ℂ) else 0) else 0)]
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _), one_apply]
  simp only [(eE A M n).symm.injective.eq_iff]
  by_cases h : i = i'
  · subst h; simp
  · rw [if_neg (Ne.symm h), if_neg h]

noncomputable def enc (M n : ℕ) (m : Fin M) :
    WildeQIT.QChannel (Fin (Fintype.card (EAt A M n))) (Fin n → A) where
  ι := {x // x ≠ m} → Fin n → A
  K := encK M n m
  complete := encK_complete M n m

end EAcode


section Output
open UnivCorrDetect

theorem conj_kron_one_apply {X Y G : Type} [Fintype X] [Fintype Y] [Fintype G] [DecidableEq G]
    (K : Matrix X Y ℂ) (Z : Matrix (Y × G) (Y × G) ℂ) (x x' : X) (c c' : G) :
    ((K ⊗ₖ (1 : Matrix G G ℂ)) * Z * (K ⊗ₖ (1 : Matrix G G ℂ))ᴴ) (x, c) (x', c') =
      ∑ y, ∑ y', K x y * Z (y, c) (y', c') * star (K x' y') := by
  have hP : ∀ (y' : Y) (g' : G), ((K ⊗ₖ (1 : Matrix G G ℂ)) * Z) (x, c) (y', g') =
      ∑ y, K x y * Z (y, c) (y', g') := by
    intro y' g'
    rw [mul_apply, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro y _
    rw [Finset.sum_eq_single c]
    · simp
    · intro g _ hg; simp [one_apply, Ne.symm hg]
    · simp
  have h2 : ∀ y' : Y, ∑ g : G, ((K ⊗ₖ (1 : Matrix G G ℂ)) * Z) (x, c) (y', g) *
      (K ⊗ₖ (1 : Matrix G G ℂ))ᴴ (y', g) (x', c') =
      (∑ y, K x y * Z (y, c) (y', c')) * star (K x' y') := by
    intro y'
    rw [Finset.sum_eq_single c']
    · rw [hP, conjTranspose_apply, kroneckerMap_apply]; simp
    · intro g _ hg; rw [conjTranspose_apply, kroneckerMap_apply]; simp [one_apply, Ne.symm hg]
    · simp
  rw [mul_apply, Fintype.sum_prod_type]
  simp only [h2, Finset.sum_mul]
  rw [Finset.sum_comm]

theorem sum3_prod {ι α α' : Type} [Fintype ι] [Fintype α] [Fintype α']
    {n : ℕ} (g : Fin n → ι → α → α' → ℂ) :
    ∑ i : Fin n → ι, ∑ a : Fin n → α, ∑ a' : Fin n → α', ∏ k, g k (i k) (a k) (a' k) =
      ∏ k, ∑ x, ∑ y, ∑ z, g k x y z := by
  classical
  rw [Finset.prod_univ_sum (fun _ => (Finset.univ : Finset ι))
    (fun k x => ∑ y, ∑ z, g k x y z), Fintype.piFinset_univ]
  apply Finset.sum_congr rfl; intro i _
  rw [Finset.prod_univ_sum (fun _ => (Finset.univ : Finset α))
    (fun k y => ∑ z, g k (i k) y z), Fintype.piFinset_univ]
  apply Finset.sum_congr rfl; intro a _
  rw [Finset.prod_univ_sum (fun _ => (Finset.univ : Finset α'))
    (fun k z => g k (i k) (a k) z), Fintype.piFinset_univ]

variable {A B C : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C]

theorem chanApplyId_apply (N : WildeQIT.QChannel A B) (θ : Matrix (A × C) (A × C) ℂ)
    (b b' : B) (c c' : C) :
    chanApplyId N θ (b, c) (b', c') =
      ∑ i, ∑ a, ∑ a', N.K i b a * θ (a, c) (a', c') * star (N.K i b' a') := by
  unfold chanApplyId
  rw [Matrix.sum_apply]
  apply Finset.sum_congr rfl; intro i _
  exact conj_kron_one_apply _ _ _ _ _ _

/-- state after encoding message `m` (before the channel) -/
theorem encoded_apply (θ : Matrix (A × C) (A × C) ℂ) (M n : ℕ) (m : Fin M)
    (a a' : Fin n → A) (j j' : Fin (Fintype.card (EAt C M n))) :
    chanApplyId (enc (A := A) M n m) (thetaC θ M n) (a, j) (a', j') =
      (∏ k, θ (a k, (eE C M n).symm j m k) (a' k, (eE C M n).symm j' m k)) *
        ∏ x : {x // x ≠ m}, ∏ k, QAlgorithms.traceLeft θ ((eE C M n).symm j x.1 k)
          ((eE C M n).symm j' x.1 k) := by
  rw [chanApplyId_apply]
  simp only [enc, encK, of_apply, thetaC]
  have hcol : ∀ (r : {x // x ≠ m} → Fin n → A) (u u' : Fin n → A),
      ∑ i, ∑ i', (if (eE A M n).symm i = (Equiv.funSplitAt m (Fin n → A)).symm (u, r) then (1:ℂ) else 0) *
        (∏ m'', ∏ k, θ ((eE A M n).symm i m'' k, (eE C M n).symm j m'' k)
          ((eE A M n).symm i' m'' k, (eE C M n).symm j' m'' k)) *
        star (if (eE A M n).symm i' = (Equiv.funSplitAt m (Fin n → A)).symm (u', r) then (1:ℂ) else 0) =
      ∏ m'', ∏ k, θ ((Equiv.funSplitAt m (Fin n → A)).symm (u, r) m'' k, (eE C M n).symm j m'' k)
          ((Equiv.funSplitAt m (Fin n → A)).symm (u', r) m'' k, (eE C M n).symm j' m'' k) := by
    intro r u u'
    rw [Finset.sum_eq_single ((eE A M n) ((Equiv.funSplitAt m (Fin n → A)).symm (u, r)))]
    · rw [Finset.sum_eq_single ((eE A M n) ((Equiv.funSplitAt m (Fin n → A)).symm (u', r)))]
      · simp
      · intro i' _ hi'
        have : (eE A M n).symm i' ≠ (Equiv.funSplitAt m (Fin n → A)).symm (u', r) := by
          intro h; apply hi'; rw [← h]; simp
        simp [this]
      · simp
    · intro i _ hi
      have : (eE A M n).symm i ≠ (Equiv.funSplitAt m (Fin n → A)).symm (u, r) := by
        intro h; apply hi; rw [← h]; simp
      apply Finset.sum_eq_zero; intro i' _
      simp [this]
    · simp
  simp only [hcol]
  have hsplit : ∀ r : {x // x ≠ m} → Fin n → A,
      ∏ m'', ∏ k, θ ((Equiv.funSplitAt m (Fin n → A)).symm (a, r) m'' k, (eE C M n).symm j m'' k)
          ((Equiv.funSplitAt m (Fin n → A)).symm (a', r) m'' k, (eE C M n).symm j' m'' k) =
      (∏ k, θ (a k, (eE C M n).symm j m k) (a' k, (eE C M n).symm j' m k)) *
        ∏ x : {x // x ≠ m}, ∏ k, θ (r x k, (eE C M n).symm j x.1 k)
          (r x k, (eE C M n).symm j' x.1 k) := by
    intro r
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ m]
    congr 1
    · simp [Equiv.funSplitAt_symm_apply]
    · apply Finset.prod_congr rfl; intro x _
      have hx : x.1 ≠ m := x.2
      simp [Equiv.funSplitAt_symm_apply, hx]
  simp only [hsplit, ← Finset.mul_sum]
  congr 1
  have hprod := Finset.prod_univ_sum (fun _ : {x // x ≠ m} => (Finset.univ : Finset (Fin n → A)))
    (fun x u => ∏ k, θ (u k, (eE C M n).symm j x.1 k) (u k, (eE C M n).symm j' x.1 k))
  rw [Fintype.piFinset_univ] at hprod
  erw [← hprod]
  apply Finset.prod_congr rfl; intro x _
  simp only [QAlgorithms.traceLeft, of_apply]
  rw [Finset.prod_univ_sum (fun _ => (Finset.univ : Finset A))
    (fun k α => θ (α, (eE C M n).symm j x.1 k) (α, (eE C M n).symm j' x.1 k)),
    Fintype.piFinset_univ]

end Output


section Output2
open UnivCorrDetect
variable {A B C : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C]

theorem output_apply (N : WildeQIT.QChannel A B) (θ : Matrix (A × C) (A × C) ℂ) (M n : ℕ)
    (m : Fin M) (b b' : Fin n → B) (j j' : Fin (Fintype.card (EAt C M n))) :
    chanTensorPowApplyId N n (chanApplyId (enc (A := A) M n m) (thetaC θ M n)) (b, j) (b', j') =
      (∏ k, chanApplyId N θ (b k, (eE C M n).symm j m k) (b' k, (eE C M n).symm j' m k)) *
        ∏ x : {x // x ≠ m}, ∏ k, QAlgorithms.traceLeft θ ((eE C M n).symm j x.1 k)
          ((eE C M n).symm j' x.1 k) := by
  unfold chanTensorPowApplyId
  rw [Matrix.sum_apply]
  simp only [conj_kron_one_apply, encoded_apply, chanTensorPowKraus, of_apply]
  set Rest := ∏ x : {x // x ≠ m}, ∏ k, QAlgorithms.traceLeft θ ((eE C M n).symm j x.1 k)
    ((eE C M n).symm j' x.1 k) with hRest
  have h1 : ∀ (idx : Fin n → N.ι) (a a' : Fin n → A),
      (∏ k, N.K (idx k) (b k) (a k)) *
        ((∏ k, θ (a k, (eE C M n).symm j m k) (a' k, (eE C M n).symm j' m k)) * Rest) *
        star (∏ k, N.K (idx k) (b' k) (a' k)) =
      Rest * ∏ k, (N.K (idx k) (b k) (a k) * θ (a k, (eE C M n).symm j m k)
        (a' k, (eE C M n).symm j' m k) * star (N.K (idx k) (b' k) (a' k))) := by
    intro idx a a'
    rw [star_prod, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    ring
  simp only [h1, ← Finset.mul_sum]
  rw [sum3_prod (fun k x y z => N.K x (b k) y * θ (y, (eE C M n).symm j m k)
    (z, (eE C M n).symm j' m k) * star (N.K x (b' k) z)), mul_comm]
  congr 1
  apply Finset.prod_congr rfl; intro k _
  rw [chanApplyId_apply]

end Output2


section Tests
open UnivCorrDetect
variable {B C : Type} [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]

noncomputable def psiT (M n : ℕ) (m' : Fin M) (p : (Fin n → B) × Fin (Fintype.card (EAt C M n))) :
    (Fin n → B × C) × ({x // x ≠ m'} → Fin n → C) :=
  (fun k => (p.1 k, (eE C M n).symm p.2 m' k), fun x => (eE C M n).symm p.2 x.1)

theorem psiT_inj (M n : ℕ) (m' : Fin M) : Function.Injective (psiT (B := B) (C := C) M n m') := by
  intro p q h
  simp only [psiT, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have hb : p.1 = q.1 := funext fun k => congrArg Prod.fst (congrFun h1 k)
  have hc : (eE C M n).symm p.2 = (eE C M n).symm q.2 := by
    funext x k
    by_cases hx : x = m'
    · subst hx; exact congrArg Prod.snd (congrFun h1 k)
    · exact congrFun (congrFun h2 ⟨x, hx⟩) k
  exact Prod.ext hb ((eE C M n).symm.injective hc)

noncomputable def Tm {n : ℕ} (Q : Matrix (Fin n → B × C) (Fin n → B × C) ℂ) (M : ℕ) (m' : Fin M) :
    Matrix ((Fin n → B) × Fin (Fintype.card (EAt C M n)))
      ((Fin n → B) × Fin (Fintype.card (EAt C M n))) ℂ :=
  (Q ⊗ₖ (1 : Matrix ({x // x ≠ m'} → Fin n → C) ({x // x ≠ m'} → Fin n → C) ℂ)).submatrix
    (psiT M n m') (psiT M n m')

theorem Tm_apply {n : ℕ} (Q : Matrix (Fin n → B × C) (Fin n → B × C) ℂ) (M : ℕ) (m' : Fin M)
    (b b' : Fin n → B) (j j' : Fin (Fintype.card (EAt C M n))) :
    Tm Q M m' (b, j) (b', j') =
      Q (fun k => (b k, (eE C M n).symm j m' k)) (fun k => (b' k, (eE C M n).symm j' m' k)) *
        (if (fun x : {x // x ≠ m'} => (eE C M n).symm j x.1) =
          (fun x : {x // x ≠ m'} => (eE C M n).symm j' x.1) then 1 else 0) := by
  simp only [Tm, submatrix_apply, kroneckerMap_apply, psiT, one_apply]

theorem one_sub_Tm {n : ℕ} (Q : Matrix (Fin n → B × C) (Fin n → B × C) ℂ) (M : ℕ) (m' : Fin M) :
    1 - Tm Q M m' = Tm (1 - Q) M m' := by
  have h1 : (1 : Matrix ((Fin n → B) × Fin (Fintype.card (EAt C M n)))
      ((Fin n → B) × Fin (Fintype.card (EAt C M n))) ℂ) = Tm 1 M m' := by
    unfold Tm
    rw [one_kronecker_one, submatrix_one _ (psiT_inj M n m')]
  rw [h1]
  ext p q
  simp only [Tm, Matrix.sub_apply, submatrix_apply, kroneckerMap_apply]
  ring

theorem Tm_effect {n : ℕ} (Q : Matrix (Fin n → B × C) (Fin n → B × C) ℂ) (hQ : IsTest Q)
    (M : ℕ) (m' : Fin M) : QAlgorithms.IsEffect (Tm Q M m') := by
  refine ⟨(hQ.1.kronecker PosSemidef.one).submatrix _, ?_⟩
  rw [one_sub_Tm]
  exact (hQ.2.kronecker PosSemidef.one).submatrix _

/-- collapsing the indicator `c'_{-m'} = c_{-m'}` -/
theorem sum_upd {M : ℕ} {V : Type} [Fintype V] [DecidableEq V] (m' : Fin M) (c : Fin M → V)
    (f : (Fin M → V) → ℂ) :
    ∑ c' : Fin M → V, (if (fun x : {x // x ≠ m'} => c x.1) = (fun x : {x // x ≠ m'} => c' x.1)
      then f c' else 0) = ∑ γ : V, f (Function.update c m' γ) := by
  rw [← (Equiv.funSplitAt m' V).symm.sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro γ _
  have hr : ∀ r : {x // x ≠ m'} → V,
      (fun x : {x // x ≠ m'} => (Equiv.funSplitAt m' V).symm (γ, r) x.1) = r := by
    intro r; funext x
    have hx : x.1 ≠ m' := x.2
    simp [Equiv.funSplitAt_symm_apply, hx]
  simp only [hr]
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
  congr 1

end Tests


section Traces
open UnivCorrDetect
variable {A B C : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C]

theorem trace_Tm {n M : ℕ} (Q : Matrix (Fin n → B × C) (Fin n → B × C) ℂ) (m' : Fin M)
    (ω : Matrix ((Fin n → B) × Fin (Fintype.card (EAt C M n)))
      ((Fin n → B) × Fin (Fintype.card (EAt C M n))) ℂ) :
    (Tm Q M m' * ω).trace = ∑ b : Fin n → B, ∑ b' : Fin n → B, ∑ c : EAt C M n,
      ∑ γ' : Fin n → C, Q (fun k => (b k, c m' k)) (fun k => (b' k, γ' k)) *
        ω (b', eE C M n (Function.update c m' γ')) (b, eE C M n c) := by
  rw [trace]
  simp only [diag_apply, mul_apply, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro b _
  rw [← (eE C M n).sum_comp, Finset.sum_comm]
  apply Finset.sum_congr rfl; intro b' _
  apply Finset.sum_congr rfl; intro c _
  rw [← (eE C M n).sum_comp]
  simp only [Tm_apply, Equiv.symm_apply_apply]
  have h := sum_upd m' c (fun c' => Q (fun k => (b k, c m' k)) (fun k => (b' k, c' m' k)) *
    ω (b', eE C M n c') (b, eE C M n c))
  simp only [Function.update_self] at h
  rw [← h]
  apply Finset.sum_congr rfl; intro c' _
  split_ifs <;> ring

theorem sum_prod_fun {M : ℕ} {V : Type} [Fintype V] (f : Fin M → V → ℂ) :
    ∑ c : Fin M → V, ∏ x, f x (c x) = ∏ x, ∑ v, f x v := by
  classical
  rw [Finset.prod_univ_sum (fun _ => (Finset.univ : Finset V)) f, Fintype.piFinset_univ]

theorem trace_tensorPow_one {n : ℕ} (ρ : Matrix C C ℂ) (hρ : ρ.trace = 1) :
    ∑ v : Fin n → C, ∏ k, ρ (v k) (v k) = 1 := by
  have h := Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset C))
    (fun _ c => ρ c c)
  rw [Fintype.piFinset_univ] at h
  rw [← h]
  have : ∑ c, ρ c c = 1 := hρ
  simp [this]

end Traces


section Traces2
open UnivCorrDetect
variable {A B C : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C]

theorem trace_Tm_same (N : WildeQIT.QChannel A B) (θ : Matrix (A × C) (A × C) ℂ)
    (hθC : (QAlgorithms.traceLeft θ).trace = 1) {n M : ℕ} (m : Fin M)
    (Q : Matrix (Fin n → B × C) (Fin n → B × C) ℂ) :
    (Tm Q M m * chanTensorPowApplyId N n (chanApplyId (enc (A := A) M n m) (thetaC θ M n))).trace =
      (Q * tensorPow (chanApplyId N θ) n).trace := by
  rw [trace_Tm]
  simp only [output_apply, Equiv.symm_apply_apply, Function.update_self]
  have hupd : ∀ (c : EAt C M n) (γ' : Fin n → C) (x : {x // x ≠ m}),
      Function.update c m γ' x.1 = c x.1 := fun c γ' x => Function.update_of_ne x.2 _ _
  simp only [hupd]
  set Nθ := chanApplyId N θ with hNθ
  set θC := QAlgorithms.traceLeft θ with hθCdef
  have key : ∀ (b b' : Fin n → B) (γ' : Fin n → C),
      ∑ c : EAt C M n, Q (fun k => (b k, c m k)) (fun k => (b' k, γ' k)) *
        ((∏ k, Nθ (b' k, γ' k) (b k, c m k)) * ∏ x : {x // x ≠ m}, ∏ k, θC (c x.1 k) (c x.1 k)) =
      ∑ v : Fin n → C, Q (fun k => (b k, v k)) (fun k => (b' k, γ' k)) *
        ∏ k, Nθ (b' k, γ' k) (b k, v k) := by
    intro b b' γ'
    have h := sum_prod_fun (fun x (v : Fin n → C) => if x = m then
      Q (fun k => (b k, v k)) (fun k => (b' k, γ' k)) * ∏ k, Nθ (b' k, γ' k) (b k, v k)
      else ∏ k, θC (v k) (v k))
    have e1 : ∀ c : EAt C M n, (∏ x, (if x = m then
        Q (fun k => (b k, c x k)) (fun k => (b' k, γ' k)) * ∏ k, Nθ (b' k, γ' k) (b k, c x k)
        else ∏ k, θC (c x k) (c x k))) =
        Q (fun k => (b k, c m k)) (fun k => (b' k, γ' k)) *
          ((∏ k, Nθ (b' k, γ' k) (b k, c m k)) * ∏ x : {x // x ≠ m}, ∏ k, θC (c x.1 k) (c x.1 k)) := by
      intro c
      rw [Fintype.prod_eq_mul_prod_subtype_ne _ m, if_pos rfl, mul_assoc]
      congr 2
      apply Finset.prod_congr rfl; intro x _
      rw [if_neg x.2]
    simp only [e1] at h
    rw [h, Fintype.prod_eq_mul_prod_subtype_ne _ m]
    simp only [eq_self_iff_true, if_true]
    have h1 : ∀ x : {x // x ≠ m}, (∑ v : Fin n → C, if x.1 = m then
        Q (fun k => (b k, v k)) (fun k => (b' k, γ' k)) * ∏ k, Nθ (b' k, γ' k) (b k, v k)
        else ∏ k, θC (v k) (v k)) = 1 := by
      intro x
      simp only [if_neg x.2]
      exact trace_tensorPow_one θC hθC
    simp only [h1, Finset.prod_const_one, mul_one]
  have hL : ∀ b b' : Fin n → B, ∑ c : EAt C M n, ∑ γ' : Fin n → C,
      Q (fun k => (b k, c m k)) (fun k => (b' k, γ' k)) *
        ((∏ k, Nθ (b' k, γ' k) (b k, c m k)) * ∏ x : {x // x ≠ m}, ∏ k, θC (c x.1 k) (c x.1 k)) =
      ∑ γ' : Fin n → C, ∑ v : Fin n → C, Q (fun k => (b k, v k)) (fun k => (b' k, γ' k)) *
        ∏ k, Nθ (b' k, γ' k) (b k, v k) := by
    intro b b'
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun γ' _ => key b b' γ')
  simp only [hL]
  have hR : (Q * tensorPow Nθ n).trace = ∑ b : Fin n → B, ∑ v : Fin n → C, ∑ b' : Fin n → B,
      ∑ γ' : Fin n → C, Q (fun k => (b k, v k)) (fun k => (b' k, γ' k)) *
        ∏ k, Nθ (b' k, γ' k) (b k, v k) := by
    rw [trace]; simp only [diag_apply, mul_apply]; rw [sum_AB]
    apply Finset.sum_congr rfl; intro b _; apply Finset.sum_congr rfl; intro v _
    rw [sum_AB]; simp only [tensorPow, of_apply]
  rw [hR]
  apply Finset.sum_congr rfl; intro b _
  calc ∑ b' : Fin n → B, ∑ γ' : Fin n → C, ∑ v : Fin n → C,
        Q (fun k => (b k, v k)) (fun k => (b' k, γ' k)) * ∏ k, Nθ (b' k, γ' k) (b k, v k)
      = ∑ b' : Fin n → B, ∑ v : Fin n → C, ∑ γ' : Fin n → C,
        Q (fun k => (b k, v k)) (fun k => (b' k, γ' k)) * ∏ k, Nθ (b' k, γ' k) (b k, v k) :=
        Finset.sum_congr rfl (fun b' _ => Finset.sum_comm)
    _ = _ := Finset.sum_comm

end Traces2


section Traces3
open UnivCorrDetect
variable {A B C : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C]

theorem trace_Tm_other (N : WildeQIT.QChannel A B) (θ : Matrix (A × C) (A × C) ℂ)
    (hθC : (QAlgorithms.traceLeft θ).trace = 1) {n M : ℕ} (m m' : Fin M) (hmm : m' ≠ m)
    (Q : Matrix (Fin n → B × C) (Fin n → B × C) ℂ) :
    (Tm Q M m' * chanTensorPowApplyId N n (chanApplyId (enc (A := A) M n m) (thetaC θ M n))).trace =
      (Q * tensorPow (QAlgorithms.traceRight (chanApplyId N θ) ⊗ₖ QAlgorithms.traceLeft θ) n).trace := by
  rw [trace_Tm]
  simp only [output_apply, Equiv.symm_apply_apply, Function.update_of_ne (Ne.symm hmm)]
  set Nθ := chanApplyId N θ with hNθ
  set θC := QAlgorithms.traceLeft θ with hθCdef
  set ρB := QAlgorithms.traceRight Nθ with hρBdef
  have key : ∀ (b b' : Fin n → B) (γ' : Fin n → C),
      ∑ c : EAt C M n, Q (fun k => (b k, c m' k)) (fun k => (b' k, γ' k)) *
        ((∏ k, Nθ (b' k, c m k) (b k, c m k)) *
          ∏ x : {x // x ≠ m}, ∏ k, θC (Function.update c m' γ' x.1 k) (c x.1 k)) =
      (∏ k, ρB (b' k) (b k)) *
        ∑ v : Fin n → C, Q (fun k => (b k, v k)) (fun k => (b' k, γ' k)) *
          ∏ k, θC (γ' k) (v k) := by
    intro b b' γ'
    set f : Fin M → (Fin n → C) → ℂ := fun x v => if x = m then ∏ k, Nθ (b' k, v k) (b k, v k)
      else if x = m' then Q (fun k => (b k, v k)) (fun k => (b' k, γ' k)) * ∏ k, θC (γ' k) (v k)
      else ∏ k, θC (v k) (v k) with hf
    have hm'ne : (⟨m', hmm⟩ : {x // x ≠ m}).1 = m' := rfl
    have e1 : ∀ c : EAt C M n, Q (fun k => (b k, c m' k)) (fun k => (b' k, γ' k)) *
        ((∏ k, Nθ (b' k, c m k) (b k, c m k)) *
          ∏ x : {x // x ≠ m}, ∏ k, θC (Function.update c m' γ' x.1 k) (c x.1 k)) =
        ∏ x, f x (c x) := by
      intro c
      rw [Fintype.prod_eq_mul_prod_subtype_ne _ m,
        Fintype.prod_eq_mul_prod_subtype_ne (fun x : {x // x ≠ m} => f x.1 (c x.1)) ⟨m', hmm⟩,
        Fintype.prod_eq_mul_prod_subtype_ne
          (fun x : {x // x ≠ m} => ∏ k, θC (Function.update c m' γ' x.1 k) (c x.1 k)) ⟨m', hmm⟩]
      have h1 : f m (c m) = ∏ k, Nθ (b' k, c m k) (b k, c m k) := by simp [hf]
      have h2 : f m' (c m') = Q (fun k => (b k, c m' k)) (fun k => (b' k, γ' k)) *
          ∏ k, θC (γ' k) (c m' k) := by simp [hf, hmm]
      have h3 : ∀ y : {y : {x // x ≠ m} // y ≠ ⟨m', hmm⟩},
          f y.1.1 (c y.1.1) = ∏ k, θC (Function.update c m' γ' y.1.1 k) (c y.1.1 k) := by
        intro y
        have hy1 : y.1.1 ≠ m := y.1.2
        have hy2 : y.1.1 ≠ m' := fun h => y.2 (Subtype.ext h)
        simp [hf, hy1, hy2, Function.update_of_ne hy2]
      rw [h1]
      simp only [hm'ne, h2, Function.update_self]
      rw [Finset.prod_congr rfl (fun y _ => h3 y)]
      ring
    rw [Finset.sum_congr rfl (fun c _ => e1 c), sum_prod_fun,
      Fintype.prod_eq_mul_prod_subtype_ne _ m,
      Fintype.prod_eq_mul_prod_subtype_ne (fun x : {x // x ≠ m} => ∑ v, f x.1 v) ⟨m', hmm⟩]
    have g1 : ∑ v, f m v = ∏ k, ρB (b' k) (b k) := by
      simp only [hf, if_pos rfl, hρBdef, QAlgorithms.traceRight, of_apply]
      rw [Finset.prod_univ_sum (fun _ => (Finset.univ : Finset C))
        (fun k γ => Nθ (b' k, γ) (b k, γ)), Fintype.piFinset_univ]
    have g2 : ∑ v, f m' v = ∑ v : Fin n → C, Q (fun k => (b k, v k)) (fun k => (b' k, γ' k)) *
        ∏ k, θC (γ' k) (v k) := by
      simp only [hf, if_neg hmm, if_true]
    have g3 : ∀ y : {y : {x // x ≠ m} // y ≠ ⟨m', hmm⟩}, ∑ v, f y.1.1 v = 1 := by
      intro y
      have hy1 : y.1.1 ≠ m := y.1.2
      have hy2 : y.1.1 ≠ m' := fun h => y.2 (Subtype.ext h)
      simp only [hf, if_neg hy1, if_neg hy2]
      exact trace_tensorPow_one θC hθC
    rw [g1]
    simp only [hm'ne, g2]
    rw [Finset.prod_congr rfl (fun y _ => g3 y), Finset.prod_const_one, mul_one]
  have hL : ∀ b b' : Fin n → B, ∑ c : EAt C M n, ∑ γ' : Fin n → C,
      Q (fun k => (b k, c m' k)) (fun k => (b' k, γ' k)) *
        ((∏ k, Nθ (b' k, c m k) (b k, c m k)) *
          ∏ x : {x // x ≠ m}, ∏ k, θC (Function.update c m' γ' x.1 k) (c x.1 k)) =
      ∑ γ' : Fin n → C, (∏ k, ρB (b' k) (b k)) *
        ∑ v : Fin n → C, Q (fun k => (b k, v k)) (fun k => (b' k, γ' k)) *
          ∏ k, θC (γ' k) (v k) := by
    intro b b'
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun γ' _ => key b b' γ')
  simp only [hL]
  have hR : (Q * tensorPow (ρB ⊗ₖ θC) n).trace = ∑ b : Fin n → B, ∑ v : Fin n → C,
      ∑ b' : Fin n → B, ∑ γ' : Fin n → C, Q (fun k => (b k, v k)) (fun k => (b' k, γ' k)) *
        ((∏ k, ρB (b' k) (b k)) * ∏ k, θC (γ' k) (v k)) := by
    rw [trace]; simp only [diag_apply, mul_apply]; rw [sum_AB]
    apply Finset.sum_congr rfl; intro b _; apply Finset.sum_congr rfl; intro v _
    rw [sum_AB]; simp only [tensorPow, of_apply, kroneckerMap_apply, Finset.prod_mul_distrib]
  rw [hR]
  apply Finset.sum_congr rfl; intro b _
  simp only [Finset.mul_sum]
  calc ∑ b' : Fin n → B, ∑ γ' : Fin n → C, ∑ v : Fin n → C, (∏ k, ρB (b' k) (b k)) *
        (Q (fun k => (b k, v k)) (fun k => (b' k, γ' k)) * ∏ k, θC (γ' k) (v k))
      = ∑ b' : Fin n → B, ∑ v : Fin n → C, ∑ γ' : Fin n → C, (∏ k, ρB (b' k) (b k)) *
        (Q (fun k => (b k, v k)) (fun k => (b' k, γ' k)) * ∏ k, θC (γ' k) (v k)) :=
        Finset.sum_congr rfl (fun b' _ => Finset.sum_comm)
    _ = ∑ v : Fin n → C, ∑ b' : Fin n → B, ∑ γ' : Fin n → C, (∏ k, ρB (b' k) (b k)) *
        (Q (fun k => (b k, v k)) (fun k => (b' k, γ' k)) * ∏ k, θC (γ' k) (v k)) := Finset.sum_comm
    _ = _ := by
        apply Finset.sum_congr rfl; intro v _
        apply Finset.sum_congr rfl; intro b' _
        apply Finset.sum_congr rfl; intro γ' _
        ring

end Traces3


section Final16
open UnivCorrDetect
variable {A B C : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C]

theorem testP8_isTest (a : ℝ) (ρB : Matrix C C ℂ) (hρB : ρB.PosSemidef) (n : ℕ) :
    IsTest (testP8 (A := B) a ρB n) := by
  refine ⟨testP8_psd a ρB hρB n, ?_⟩
  unfold testP8
  have hA : (S0 (B := B × C) n - (((2:ℝ) ^ ((n:ℝ) * a) : ℝ) : ℂ) • M8 (A := B) ρB n).IsHermitian :=
    herm_sub_smul (S0_psd n).1 (M8_psd ρB hρB n).1 _
  rw [cfc_udiag _ hA _ _ (herm_ud hA)]
  rw [show ((hA.eigenvectorUnitary : Matrix _ _ ℂ) * diagonal (fun i => (((fun z : ℝ =>
      if 0 ≤ z then (1:ℝ) else 0) (hA.eigenvalues i) : ℝ) : ℂ)) *
      star (hA.eigenvectorUnitary : Matrix _ _ ℂ)) = ud hA.eigenvectorUnitary
        (fun i => if 0 ≤ hA.eigenvalues i then (1:ℝ) else 0) from rfl]
  rw [← ud_one hA.eigenvectorUnitary, ud_sub]
  exact ud_psd _ _ (fun i => by split_ifs <;> norm_num)

theorem chanApplyId_psd (N : WildeQIT.QChannel A B) {θ : Matrix (A × C) (A × C) ℂ}
    (hθ : θ.PosSemidef) : (chanApplyId N θ).PosSemidef := by
  unfold chanApplyId
  apply Finset.sum_induction _ (fun X : Matrix (B × C) (B × C) ℂ => X.PosSemidef)
  · intro x y hx hy; exact hx.add hy
  · exact PosSemidef.zero
  · intro i _; exact hθ.mul_mul_conjTranspose_same _

theorem traceLeft_chanApplyId (N : WildeQIT.QChannel A B) (θ : Matrix (A × C) (A × C) ℂ) :
    QAlgorithms.traceLeft (chanApplyId N θ) = QAlgorithms.traceLeft θ := by
  ext c c'
  simp only [QAlgorithms.traceLeft, of_apply, chanApplyId_apply]
  have hc : ∀ a a' : A, ∑ i, ∑ b, star (N.K i b a') * N.K i b a = (1 : Matrix A A ℂ) a' a := by
    intro a a'
    rw [← N.complete, Matrix.sum_apply]
    apply Finset.sum_congr rfl; intro i _
    rw [mul_apply]; simp [conjTranspose_apply]
  calc ∑ b, ∑ i, ∑ a, ∑ a', N.K i b a * θ (a, c) (a', c') * star (N.K i b a')
      = ∑ i, ∑ b, ∑ a, ∑ a', N.K i b a * θ (a, c) (a', c') * star (N.K i b a') := Finset.sum_comm
    _ = ∑ i, ∑ a, ∑ b, ∑ a', N.K i b a * θ (a, c) (a', c') * star (N.K i b a') :=
        Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
    _ = ∑ i, ∑ a, ∑ a', ∑ b, N.K i b a * θ (a, c) (a', c') * star (N.K i b a') :=
        Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun a _ => Finset.sum_comm))
    _ = ∑ a, ∑ i, ∑ a', ∑ b, N.K i b a * θ (a, c) (a', c') * star (N.K i b a') := Finset.sum_comm
    _ = ∑ a, ∑ a', ∑ i, ∑ b, N.K i b a * θ (a, c) (a', c') * star (N.K i b a') :=
        Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
    _ = ∑ a, ∑ a', θ (a, c) (a', c') * ∑ i, ∑ b, star (N.K i b a') * N.K i b a := by
        apply Finset.sum_congr rfl; intro a _
        apply Finset.sum_congr rfl; intro a' _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro b _
        ring
    _ = ∑ a, θ (a, c) (a, c') := by
        apply Finset.sum_congr rfl; intro a _
        simp only [hc, one_apply]
        simp

end Final16


section Final16b
open UnivCorrDetect
variable {A B C : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C]

theorem chanApplyId_density (N : WildeQIT.QChannel A B) (θ : Matrix (A × C) (A × C) ℂ)
    (hθ : QAlgorithms.IsDensityMatrix θ) : QAlgorithms.IsDensityMatrix (chanApplyId N θ) :=
  ⟨chanApplyId_psd N hθ.1, by
    rw [← trace_traceLeft, traceLeft_chanApplyId, trace_traceLeft, hθ.2]⟩

theorem chanTensorPowApplyId_psd (N : WildeQIT.QChannel A B) (n : ℕ) {G : Type} [Fintype G]
    [DecidableEq G] {X : Matrix ((Fin n → A) × G) ((Fin n → A) × G) ℂ} (hX : X.PosSemidef) :
    (chanTensorPowApplyId N n X).PosSemidef := by
  unfold chanTensorPowApplyId
  apply Finset.sum_induction _ (fun Y : Matrix ((Fin n → B) × G) ((Fin n → B) × G) ℂ => Y.PosSemidef)
  · intro x y hx hy; exact hx.add hy
  · exact PosSemidef.zero
  · intro i _; exact hX.mul_mul_conjTranspose_same _

theorem Tm_one {n : ℕ} (M : ℕ) (m' : Fin M) :
    Tm (1 : Matrix (Fin n → B × C) (Fin n → B × C) ℂ) M m' = 1 := by
  unfold Tm
  rw [one_kronecker_one, submatrix_one _ (psiT_inj M n m')]

theorem omega_density (N : WildeQIT.QChannel A B) (θ : Matrix (A × C) (A × C) ℂ)
    (hθ : QAlgorithms.IsDensityMatrix θ) (n M : ℕ) (m : Fin M) :
    QAlgorithms.IsDensityMatrix
      (chanTensorPowApplyId N n (chanApplyId (enc (A := A) M n m) (thetaC θ M n))) := by
  have hθC : (QAlgorithms.traceLeft θ).trace = 1 := by rw [trace_traceLeft, hθ.2]
  refine ⟨chanTensorPowApplyId_psd N n (chanApplyId_psd _ (thetaC_density θ hθ M n).1), ?_⟩
  have h := trace_Tm_same N θ hθC m (1 : Matrix (Fin n → B × C) (Fin n → B × C) ℂ)
  rw [Tm_one, Matrix.one_mul, Matrix.one_mul] at h
  rw [h]
  show (tensorProd (fun _ : Fin n => chanApplyId N θ)).trace = 1
  rw [trace_tensorProd, (chanApplyId_density N θ hθ).2]
  simp

theorem msgCount_pos (R : ℝ) (n : ℕ) : 0 < msgCount R n := by
  unfold msgCount; exact Nat.ceil_pos.mpr (by positivity)

theorem msgCount_sub_le (R : ℝ) (n : ℕ) :
    ((msgCount R n : ℕ) : ℝ) - 1 ≤ (2:ℝ) ^ ((n:ℝ) * R) := by
  unfold msgCount
  have := Nat.ceil_lt_add_one (show (0:ℝ) ≤ 2 ^ ((n:ℝ) * R) by positivity)
  linarith

noncomputable def aSeqK (k1 : ℕ) (R : ℝ) (n : ℕ) : ℝ :=
  R + ((k1 : ℝ) + 2) * Real.logb 2 ((n:ℝ) + 1) / n

theorem typeII_rateK (k1 : ℕ) (R : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    (2:ℝ) ^ ((n:ℝ) * R) * (((n : ℝ) + 1) ^ k1 * (2 : ℝ) ^ (-((n : ℝ) * aSeqK k1 R n))) =
      1 / ((n:ℝ) + 1) ^ 2 := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hn1 : (0:ℝ) < (n:ℝ) + 1 := by linarith
  have e1 : (n:ℝ) * aSeqK k1 R n = (n:ℝ) * R + ((k1 : ℝ) + 2) * Real.logb 2 ((n:ℝ) + 1) := by
    unfold aSeqK; field_simp
  rw [e1, neg_add, Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  have e2 : (2:ℝ) ^ (-(((k1 : ℝ) + 2) * Real.logb 2 ((n:ℝ) + 1))) =
      ((n:ℝ) + 1) ^ (-((k1:ℝ) + 2)) := by
    rw [show -(((k1 : ℝ) + 2) * Real.logb 2 ((n:ℝ) + 1)) = Real.logb 2 ((n:ℝ) + 1) * (-((k1:ℝ) + 2))
      by ring, Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2), Real.rpow_logb (by norm_num) (by norm_num) hn1]
  rw [e2]
  have e3 : ((n:ℝ) + 1) ^ k1 * ((n:ℝ) + 1) ^ (-((k1:ℝ) + 2)) = 1 / ((n:ℝ) + 1) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hn1, show (k1 : ℝ) + -((k1:ℝ) + 2) = -2 by ring,
      Real.rpow_neg hn1.le, show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast]
    simp
  have e4 : (2:ℝ) ^ ((n:ℝ) * R) * (2:ℝ) ^ (-((n:ℝ) * R)) = 1 := by
    rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]; simp
  calc (2:ℝ) ^ ((n:ℝ) * R) * (((n:ℝ) + 1) ^ k1 * ((2:ℝ) ^ (-((n:ℝ) * R)) *
        ((n:ℝ) + 1) ^ (-((k1:ℝ) + 2))))
      = ((2:ℝ) ^ ((n:ℝ) * R) * (2:ℝ) ^ (-((n:ℝ) * R))) *
          (((n:ℝ) + 1) ^ k1 * ((n:ℝ) + 1) ^ (-((k1:ℝ) + 2))) := by ring
    _ = 1 / ((n:ℝ) + 1) ^ 2 := by rw [e3, e4, one_mul]

noncomputable def P16 (B C : Type) [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
    (θC : Matrix C C ℂ) (R : ℝ) (n : ℕ) : Matrix (Fin n → B × C) (Fin n → B × C) ℂ :=
  testP8 (A := B) (aSeqK (Fintype.card Unit * Fintype.card ((B × C) × (B × C))) R n) θC n

noncomputable def code16 (A B C : Type) [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C] (θ : Matrix (A × C) (A × C) ℂ)
    (hθ : QAlgorithms.IsDensityMatrix θ) (R : ℝ) (n : ℕ) : EACode A B n (msgCount R n) where
  dE := Fintype.card (EAt A (msgCount R n) n)
  dC := Fintype.card (EAt C (msgCount R n) n)
  θ := thetaC θ (msgCount R n) n
  θ_density := thetaC_density θ hθ _ n
  enc := fun m => enc (msgCount R n) n m
  dec := fun m => LamG (msgCount_pos R n)
    (fun m' => Tm (P16 B C (QAlgorithms.traceLeft θ) R n) (msgCount R n) m') m
  dec_povm := LamG_povm _ (fun m' => Tm_effect _
    (testP8_isTest _ _ (traceLeft_psd hθ.1) n) _ m') _

theorem code16_error (θ : Matrix (A × C) (A × C) ℂ) (hθ : QAlgorithms.IsDensityMatrix θ)
    (R : ℝ) (n : ℕ) (N : WildeQIT.QChannel A B) (m : Fin (msgCount R n)) :
    (code16 A B C θ hθ R n).error N m = 1 - (LamG (msgCount_pos R n)
      (fun m' => Tm (P16 B C (QAlgorithms.traceLeft θ) R n) (msgCount R n) m') m *
      chanTensorPowApplyId N n (chanApplyId (enc (A := A) (msgCount R n) n m)
        (thetaC θ (msgCount R n) n))).trace.re := rfl

theorem code16_error_bound (θ : Matrix (A × C) (A × C) ℂ) (hθ : QAlgorithms.IsDensityMatrix θ)
    (R : ℝ) (n : ℕ) (N : WildeQIT.QChannel A B) (m : Fin (msgCount R n)) :
    (code16 A B C θ hθ R n).error N m ≤
      2 * (tensorPow (chanApplyId N θ) n * (1 - P16 B C (QAlgorithms.traceLeft θ) R n)).trace.re +
      4 * (((msgCount R n : ℕ) : ℝ) - 1) *
        (tensorPow (QAlgorithms.traceRight (chanApplyId N θ) ⊗ₖ QAlgorithms.traceLeft θ) n *
          P16 B C (QAlgorithms.traceLeft θ) R n).trace.re := by
  have hθC : (QAlgorithms.traceLeft θ).trace = 1 := by rw [trace_traceLeft, hθ.2]
  have hNθ := chanApplyId_density N θ hθ
  haveI : Nonempty (B × C) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := hNθ.2
    rw [trace, Finset.univ_eq_empty, Finset.sum_empty] at this
    exact zero_ne_one this
  haveI : Nonempty B := ⟨(Classical.arbitrary (B × C)).1⟩
  haveI : Nonempty C := ⟨(Classical.arbitrary (B × C)).2⟩
  haveI : Nonempty (Fin (Fintype.card (EAt C (msgCount R n) n))) :=
    ⟨(eE C (msgCount R n) n) (fun _ _ => Classical.arbitrary C)⟩
  have hω := omega_density N θ hθ n (msgCount R n) m
  have hT : ∀ m', QAlgorithms.IsEffect (Tm (P16 B C (QAlgorithms.traceLeft θ) R n) (msgCount R n) m') :=
    fun m' => Tm_effect _ (testP8_isTest _ _ (traceLeft_psd hθ.1) n) _ m'
  have hHN := hn_boundG (fun m' => Tm (P16 B C (QAlgorithms.traceLeft θ) R n) (msgCount R n) m')
    hT (msgCount_pos R n) m _ hω
  rw [code16_error]
  refine hHN.trans (le_of_eq ?_)
  have h1 : ((1 - Tm (P16 B C (QAlgorithms.traceLeft θ) R n) (msgCount R n) m) *
      chanTensorPowApplyId N n (chanApplyId (enc (A := A) (msgCount R n) n m)
        (thetaC θ (msgCount R n) n))).trace.re =
      (tensorPow (chanApplyId N θ) n * (1 - P16 B C (QAlgorithms.traceLeft θ) R n)).trace.re := by
    rw [one_sub_Tm, trace_Tm_same N θ hθC m, trace_mul_comm]
  have h2 : ∀ m' ∈ Finset.univ.erase m, (Tm (P16 B C (QAlgorithms.traceLeft θ) R n) (msgCount R n) m' *
      chanTensorPowApplyId N n (chanApplyId (enc (A := A) (msgCount R n) n m)
        (thetaC θ (msgCount R n) n))).trace.re =
      (tensorPow (QAlgorithms.traceRight (chanApplyId N θ) ⊗ₖ QAlgorithms.traceLeft θ) n *
        P16 B C (QAlgorithms.traceLeft θ) R n).trace.re := by
    intro m' hm'
    rw [trace_Tm_other N θ hθC m m' (Finset.ne_of_mem_erase hm'), trace_mul_comm]
  rw [h1, Finset.sum_congr rfl h2, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (msgCount_pos R n).ne'), Nat.cast_one]
  ring

end Final16b


section Asym
open Filter Topology

theorem tendsto_poly_geom (k : ℕ) (κ : ℝ) (hκ : 0 < κ) :
    Tendsto (fun n : ℕ => ((n:ℝ) + 1) ^ k * (2:ℝ) ^ (-((n:ℝ) * κ))) atTop (𝓝 0) := by
  set r := (2:ℝ) ^ (-κ) with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have h1 := tendsto_pow_const_mul_const_pow_of_abs_lt_one k (r := r)
    (by rw [abs_of_pos hr0]; exact hr1)
  have h2 := (h1.comp (tendsto_add_atTop_nat 1)).const_mul r⁻¹
  rw [mul_zero] at h2
  refine Tendsto.congr (fun n => ?_) h2
  simp only [Function.comp, Nat.cast_add, Nat.cast_one]
  have e : (2:ℝ) ^ (-((n:ℝ) * κ)) = r ^ n := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
    congr 1; ring
  rw [e, pow_succ]
  field_simp

theorem tendsto_delta (C : ℝ) :
    Tendsto (fun n : ℕ => C * Real.logb 2 ((n:ℝ) + 1) / n) atTop (𝓝 0) := by
  have h := Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero
  have hn : Tendsto (fun n : ℕ => (n:ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1:ℝ)))
  have h2 := (h.comp hn).const_mul (C / Real.log 2)
  rw [mul_zero] at h2
  refine Tendsto.congr (fun n => ?_) h2
  simp only [Function.comp, pow_one, Real.logb]
  ring

end Asym

end W357

open UnivCorrDetect

set_option maxHeartbeats 1000000 in
theorem solution (A B C : Type) [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C] (θ : Matrix (A × C) (A × C) ℂ)
    (hθ : QAlgorithms.IsDensityMatrix θ) (R : ℝ) :
    ∃ code : (n : ℕ) → EACode A B n (msgCount R n),
      ∀ N : WildeQIT.QChannel A B, R < DattaDiscord.mutualInfo (chanApplyId N θ) →
        ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ m, (code n).error N m ≤ ε := by
  refine ⟨W357.code16 A B C θ hθ R, ?_⟩
  intro N hR ε hε
  have hNθ := W357.chanApplyId_density N θ hθ
  have hmarg := W357.traceLeft_chanApplyId N θ
  have hθC : QAlgorithms.IsDensityMatrix (QAlgorithms.traceLeft θ) :=
    ⟨W357.traceLeft_psd hθ.1, by rw [W357.trace_traceLeft, hθ.2]⟩
  obtain ⟨t, ht0, ht1, hL⟩ := W357.renyi_limit_q (chanApplyId N θ) hNθ R hR
  rw [hmarg] at hL
  set T := (cfc (fun z : ℝ => z ^ (1 / (1 - t))) (QAlgorithms.traceRight
    (cfc (fun z : ℝ => z ^ (1 - t)) (chanApplyId N θ) * ((1 : Matrix B B ℂ) ⊗ₖ
      cfc (fun z : ℝ => z ^ t) (QAlgorithms.traceLeft θ))))).trace.re with hTdef
  set L := (1 - t) * Real.logb 2 T with hLdef
  set g := -L / t - R with hgdef
  have hg : 0 < g := by
    have h1 : R < -L / t := by rw [lt_div_iff₀ ht0]; linarith
    rw [hgdef]; linarith
  have hLg : L = -(t * (R + g)) := by rw [hgdef]; field_simp; ring
  set κ := t * g / 2 with hκdef
  have hκ : 0 < κ := by positivity
  set k0 := Fintype.card Unit * Fintype.card (B × B) with hk0
  set k1 := Fintype.card Unit * Fintype.card ((B × C) × (B × C)) with hk1
  have hT0 : 0 ≤ T := by
    have hY := W357.traceRight_mul_one_kron_psd (W357.cfc_rpow_psd hNθ.1 (1 - t))
      (W357.cfc_rpow_psd hθC.1 t)
    have h := (W357.cfc_rpow_psd hY (1 / (1 - t))).trace_nonneg.1
    rw [Complex.zero_re] at h; exact h
  have hTL : T ^ (1 - t) ≤ (2:ℝ) ^ L := by
    rcases hT0.eq_or_lt with h | h
    · rw [← h, Real.zero_rpow (by linarith)]; positivity
    · rw [hLdef, mul_comm, Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
        Real.rpow_logb (by norm_num) (by norm_num) h]
  have hA : ∀ᶠ n : ℕ in Filter.atTop,
      2 * (((n:ℝ) + 1) ^ k0 * (2:ℝ) ^ (-((n:ℝ) * κ))) < ε / 2 := by
    have := (W357.tendsto_poly_geom k0 κ hκ).const_mul 2
    rw [mul_zero] at this
    exact this.eventually (gt_mem_nhds (by linarith))
  have hB : ∀ᶠ n : ℕ in Filter.atTop, (4:ℝ) / n < ε / 2 :=
    (tendsto_const_div_atTop_nhds_zero_nat (4:ℝ)).eventually (gt_mem_nhds (by linarith))
  have hC : ∀ᶠ n : ℕ in Filter.atTop, ((k1:ℝ) + 2) * Real.logb 2 ((n:ℝ) + 1) / n < g / 2 :=
    (W357.tendsto_delta ((k1:ℝ) + 2)).eventually (gt_mem_nhds (by linarith))
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    (hA.and (hB.and (hC.and (Filter.eventually_ge_atTop 1))))
  refine ⟨N₀, fun n hn m => ?_⟩
  obtain ⟨hAn, hBn, hCn, hDn⟩ := hN₀ n hn
  have hE := W357.code16_error_bound θ hθ R n N m
  unfold W357.P16 at hE
  rw [← hk1] at hE
  set a := W357.aSeqK k1 R n with hadef
  have hI := W357.typeI8_T (A := B) (B := C) a (QAlgorithms.traceLeft θ) hθC (chanApplyId N θ)
    hNθ hmarg t ht0 ht1 n
  rw [← hTdef] at hI
  have hII := W357.typeII8 (A := B) (B := C) a (QAlgorithms.traceLeft θ) hθC (chanApplyId N θ)
    hNθ hmarg n
  set TI := (tensorPow (chanApplyId N θ) n *
    (1 - W357.testP8 (A := B) a (QAlgorithms.traceLeft θ) n)).trace.re with hTIdef
  set TII := (tensorPow (QAlgorithms.traceRight (chanApplyId N θ) ⊗ₖ QAlgorithms.traceLeft θ) n *
    W357.testP8 (A := B) a (QAlgorithms.traceLeft θ) n).trace.re with hTIIdef
  have hTII0 : 0 ≤ TII := by
    have hρBC : (QAlgorithms.traceRight (chanApplyId N θ) ⊗ₖ QAlgorithms.traceLeft θ).PosSemidef :=
      (W357.traceRight_psd hNθ.1).kronecker hθC.1
    exact W357.trace_psd_mul_nonneg (W357.tensorProd_psd _ (fun _ => hρBC))
      (W357.testP8_psd a _ hθC.1 n)
  have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have hdelta : a = R + ((k1:ℝ) + 2) * Real.logb 2 ((n:ℝ) + 1) / n := by
    rw [hadef]; rfl
  have hexp : a * t + L ≤ -κ := by
    have h1 : t * (((k1:ℝ) + 2) * Real.logb 2 ((n:ℝ) + 1) / n) ≤ t * (g / 2) :=
      mul_le_mul_of_nonneg_left hCn.le ht0.le
    have e : a * t + L = t * (((k1:ℝ) + 2) * Real.logb 2 ((n:ℝ) + 1) / n) - t * g := by
      rw [hdelta, hLg]; ring
    rw [e, hκdef]
    linarith
  have hcT : ((2:ℝ) ^ ((n:ℝ) * a)) ^ t * (T ^ (1 - t)) ^ n ≤ (2:ℝ) ^ (-((n:ℝ) * κ)) := by
    have h1 : ((2:ℝ) ^ ((n:ℝ) * a)) ^ t = (2:ℝ) ^ ((n:ℝ) * a * t) := by
      rw [← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
    have h2 : (T ^ (1 - t)) ^ n ≤ (2:ℝ) ^ (L * n) := by
      calc (T ^ (1 - t)) ^ n ≤ ((2:ℝ) ^ L) ^ n :=
            pow_le_pow_left₀ (Real.rpow_nonneg hT0 _) hTL n
        _ = (2:ℝ) ^ (L * n) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
    calc ((2:ℝ) ^ ((n:ℝ) * a)) ^ t * (T ^ (1 - t)) ^ n
        ≤ (2:ℝ) ^ ((n:ℝ) * a * t) * (2:ℝ) ^ (L * n) := by
          rw [h1]; exact mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (2:ℝ) ^ ((n:ℝ) * a * t + L * n) := by
          rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
      _ ≤ (2:ℝ) ^ (-((n:ℝ) * κ)) := by
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          nlinarith
  have hM0 : (0:ℝ) ≤ ((n:ℝ) + 1) ^ k0 := by positivity
  have hTIb : 2 * TI ≤ 2 * (((n:ℝ) + 1) ^ k0 * (2:ℝ) ^ (-((n:ℝ) * κ))) := by
    have := hI.trans (mul_le_mul_of_nonneg_left hcT hM0)
    linarith
  have hMsub := W357.msgCount_sub_le R n
  have hMsub0 : (0:ℝ) ≤ ((msgCount R n : ℕ) : ℝ) - 1 := by
    have := W357.msgCount_pos R n
    have : (1:ℝ) ≤ ((msgCount R n : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  have hrate := W357.typeII_rateK k1 R n hDn
  have hIIb : 4 * (((msgCount R n : ℕ) : ℝ) - 1) * TII ≤ 4 / n := by
    have h1 : (((msgCount R n : ℕ) : ℝ) - 1) * TII ≤ (2:ℝ) ^ ((n:ℝ) * R) *
        (((n : ℝ) + 1) ^ k1 * (2 : ℝ) ^ (-((n : ℝ) * a))) :=
      mul_le_mul hMsub hII hTII0 (by positivity)
    rw [hrate] at h1
    have hnpos : (0:ℝ) < n := by exact_mod_cast hDn
    have h2 : 1 / ((n:ℝ) + 1) ^ 2 ≤ 1 / n := by
      apply one_div_le_one_div_of_le hnpos
      nlinarith
    calc 4 * (((msgCount R n : ℕ) : ℝ) - 1) * TII
        = 4 * ((((msgCount R n : ℕ) : ℝ) - 1) * TII) := by ring
      _ ≤ 4 * (1 / (n:ℝ)) := mul_le_mul_of_nonneg_left (h1.trans h2) (by norm_num)
      _ = 4 / n := by ring
  linarith

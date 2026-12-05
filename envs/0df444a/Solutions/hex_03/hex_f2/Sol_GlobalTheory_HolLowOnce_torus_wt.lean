-- Prove2me | solution 1 for GlobalTheory.HolLowOnce.torus_wt
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:27:10.462623+00:00
-- url     : https://prove2.me/submissions/c45fceea-11a3-4d05-99e9-768fda726ed2

import Mathlib
import Definitions.hex_eb.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqTopOfTranslates
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_5b.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLowestKTypeLeSmoothVectors
import Definitions.hex_fa.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtremalVectorMatrixCoeffHolomorphicType
import Definitions.hex_3d.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicTypeEqZeroOfTorusLawAtOne
import Definitions.hex_2d.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseFrameBorelActsExtremalVectorByWeight
import Definitions.hex_10.hex_06.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EmbeddingXiZeroNeZero
import Definitions.hex_19.hex_72.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HolomorphicDiscreteSeriesLowestKTypeSmoothIrredu
import Theorems.hex_a9.hex_19.Thm_Formalism_IndefR_FWT_nNeg_le
import Theorems.hex_40.hex_4f.Thm_Formalism_IndefR_FWT_torus_x0Mat
import Theorems.hex_c2.hex_79.Thm_GlobalTheory_HolDict_CoefExt_arr_bijective
import Theorems.hex_98.hex_de.Thm_GlobalTheory_HolDict_CoefExt_diagonal_mem_Kset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HolLowOnce
open GlobalTheory.HolDict.HolTo GlobalTheory.HolDict.CoefExt
theorem solution {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar} (M : DSModel V S) {w : D.what₂.Tau → Fin V.rank → ℤ}
    (hw : WtIs M w) (τ : D.what₂.Tau) {l : M.H τ} (hl : IsWtOn (Formalism.REAL.Kset (M.ε τ)) (M.σ τ) (extWt M τ) l)
    (s : Unit → Fin V.rank → ℝ) (hx : (x0Mat M τ).det ≠ 0) :
    M.rep τ (torEl (fun _ : Unit => x0Mat M τ) s ()) l = torCh (fun _ : Unit => w τ) s • l := by
  set e := Equiv.ofBijective _ (arr_bijective (nNeg_le (M.ε τ))) with he
  have hfr : IsUnit (M.fr τ).det := (Matrix.isUnit_iff_isUnit_det _).1 (M.fr_unit τ)
  have h1 := torus_x0Mat M τ fun a => Complex.exp ((s () (e.symm a) : ℂ) * Complex.I)
  have h2 : ∀ c, e.symm (arr (nNeg (M.ε τ)) c) = c := fun c => e.symm_apply_apply c
  simp only [h2] at h1
  have h3 : M.fr τ * torEl (fun _ : Unit => x0Mat M τ) s () * (M.fr τ)⁻¹ =
      diagonal fun a => Complex.exp ((s () (e.symm a) : ℂ) * Complex.I) := by
    unfold torEl
    rw [← h1, Matrix.mul_nonsing_inv_cancel_right _ _ hx.isUnit, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv_cancel_left _ _ hfr, Matrix.mul_nonsing_inv_cancel_right _ _ hfr]
  unfold DSModel.rep torCh
  rw [h3, hl (fun a => s () (e.symm a)) (diagonal_mem_Kset _ _), Fintype.prod_unique]
  congr 1
  rw [← e.sum_comp]
  simp only [← Complex.exp_int_mul, ← Complex.exp_sum, Equiv.symm_apply_apply]
  congr 1
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  have h4 : extWt M τ (e c) = (w τ c : ℝ) := (hw τ c).symm
  rw [h4]
  push_cast
  ring

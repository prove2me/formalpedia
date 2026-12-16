-- Prove2me | solution 2 for GlobalTheory.ShFam.Pad.Pull.lin_symm
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T19:38:24.593482+00:00
-- url     : https://prove2.me/submissions/c32603be-f22b-4972-8f86-210ef919390b

import Mathlib
import Definitions.hex_40.hex_b3.Def_Development_AbelianVarietyTheory_Statements_HeightBoundStatement_HTBoundSt
import Definitions.hex_77.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LineModel
import Definitions.hex_96.hex_6c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsBlockMetricDiagForm
import Definitions.hex_ae.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntOIsLocalRing
import Definitions.hex_e9.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GrNormPush
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.LocM GlobalTheory.TrueGeo GlobalTheory.Cartier
open Formalism.MainNotions.DIV.Cons (intO)
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.LieMet MonObj
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Pad.Pull
attribute [local instance] Over.cartesianMonoidalCategory
variable {k V : Type} [Field k] [AddCommGroup V] [Module k V] {m : ℕ}
theorem _root_.solution {u u' : Fin m → V} (hi : ∀ c c' : Fin m → k, ∑ i, c i • u' i = ∑ i, c' i • u' i → c = c')
    (A : Fin m → Fin m → k) (hA : ∀ j i, j < i → A j i = 0) (hu : ∀ j, u' j = ∑ i, A j i • u i) :
    ∃ B : Fin m → Fin m → k, (∀ j i, j < i → B j i = 0) ∧ (∀ j, u j = ∑ i, B j i • u' i) ∧ ∀ j, A j j * B j j = 1 := by
  classical
  let Am : Matrix (Fin m) (Fin m) k := Matrix.of A
  have hB : Am.BlockTriangular OrderDual.toDual := fun j i hij =>
    hA j i (OrderDual.toDual_lt_toDual.1 hij)
  have hdet : Am.det ≠ 0 := by
    intro h0
    obtain ⟨c, hc0, hc⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
    apply hc0
    apply hi c 0
    rw [show (∑ i, (0 : Fin m → k) i • u' i) = 0 by simp]
    simp only [hu, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← Finset.sum_smul]
    have := congrFun hc i
    simp only [Matrix.vecMul, dotProduct, Pi.zero_apply] at this
    rw [show ∑ j, c j * A j i = 0 from this, zero_smul]
  have hU : IsUnit Am.det := Ne.isUnit hdet
  letI := Am.invertibleOfIsUnitDet hU
  have hBi : Am⁻¹.BlockTriangular OrderDual.toDual := Matrix.blockTriangular_inv_of_blockTriangular hB
  refine ⟨fun j i => Am⁻¹ j i, fun j i hji => hBi (OrderDual.toDual_lt_toDual.2 hji), fun j => ?_, fun j => ?_⟩
  · have hinv : Am⁻¹ * Am = 1 := Matrix.nonsing_inv_mul Am hU
    simp only [hu, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul]
    have e : ∀ l, ∑ i, Am⁻¹ j i * A i l = (1 : Matrix (Fin m) (Fin m) k) j l := fun l => by
      rw [← hinv, Matrix.mul_apply]; rfl
    simp_rw [e]
    simp [Matrix.one_apply]
  · have hinv : Am * Am⁻¹ = 1 := Matrix.mul_nonsing_inv Am hU
    have h1 := congrFun (congrFun hinv j) j
    rw [Matrix.mul_apply, Matrix.one_apply_eq, Finset.sum_eq_single j] at h1
    · exact h1
    · intro i _ hij
      rcases lt_or_gt_of_ne hij with h | h
      · simp [hBi (OrderDual.toDual_lt_toDual.2 h)]
      · simp [Am, hA j i h]
    · simp

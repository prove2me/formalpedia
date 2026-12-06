-- Prove2me | solution 1 for GlobalTheory.KerStd.AdBas.dualM_left
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:25:33.941832+00:00
-- url     : https://prove2.me/submissions/a9168a29-0a1d-4f98-841a-669e15cd29d3

import Mathlib
import Definitions.hex_ec.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_StdBases
import Definitions.hex_06.hex_6e.Def_Formalism_LocalToGlobal_KernelLattices_AdaptedEnt
import Definitions.hex_19.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsRBasisOfLocBasis
import Definitions.hex_4e.hex_64.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormTauEmbPosPlConjEq
import Definitions.hex_0f.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PartnerPlaceInvolutiveNormConjEqStatement
import Definitions.hex_4c.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsStandardBasesLatticeAtPlaceOfAdaptedBases
import Theorems.hex_53.hex_ce.Thm_P2M_GlobalTheory_KerStd_AdBas_conj_conj__fb5e64ae1a41
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.TaylorLogMetric GlobalTheory.KerStd Classical
noncomputable section
open GlobalTheory GlobalTheory.KerStd GlobalTheory.KerStd.AdBas
variable {D : D7}
theorem solution {N : ℕ} (M : Matrix (Fin N) (Fin N) D.host.E) (hM : M.det ≠ 0) :
    ((Formalism.L2.Ker.dualM M).map D.host.conj).transpose * M = 1 := by
  let c : D.host.E →+* D.host.E := (D.host.conj : D.host.E ≃ₐ[ℚ] D.host.E).toRingEquiv.toRingHom
  have hc : ∀ x, c (c x) = x := fun x => conj_conj' x
  have hdet : ((M.map c).transpose).det ≠ 0 := by
    rw [Matrix.det_transpose]
    have := c.map_det M
    rw [RingHom.mapMatrix_apply] at this
    rw [← this]
    exact (map_ne_zero c).2 hM
  have h1 : (M.map c).transpose * Formalism.L2.Ker.dualM M = 1 :=
    Matrix.mul_nonsing_inv _ (Ne.isUnit hdet)
  have h2 := congrArg (fun X => X.map c) h1
  simp only [Matrix.map_mul, Matrix.map_one _ (map_zero c) (map_one c)] at h2
  have h3 : ((M.map c).transpose).map c = M.transpose := by
    ext i j; simp [hc]
  rw [h3] at h2
  have h4 := congrArg Matrix.transpose h2
  rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one] at h4
  exact h4

-- Prove2me | solution 1 for GlobalTheory.KapIsom.form_u
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:19:01.115129+00:00
-- url     : https://prove2.me/submissions/f3d5edd3-7db0-413d-bbed-9539ed0eb8e9

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_8b.hex_6f.Def_Formalism_LocalToGlobal_KernelLattices_LateralTheory
import Definitions.hex_75.hex_7d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_IsAdmissibleFlagPairOfUnitriangularLeftAutomorph
import Definitions.hex_74.hex_fe.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PStdOK
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_40.hex_79.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_QuasiPeriodConstUnique
import Definitions.hex_bd.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LinearEquivDescendsOfPreservesImageStatement
import Definitions.hex_6a.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnitaryFourfoldLatticePreservesRationalVectorsStatement
import Definitions.hex_76.hex_77.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FourfoldLatticeIsometryDenominatorCoprimeStatement
import Definitions.hex_4f.hex_60.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_InverseIsometryFourfoldLatticeDenominatorCoprimeStatement
import Definitions.hex_cb.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnitaryStandardAtQFromIsometryOverField
import Theorems.hex_7d.hex_a5.Thm_Formalism_L2_Ker_matH_hOne
import Theorems.hex_71.hex_73.Thm_Formalism_L2_Th1_F_areaPos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Classical Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker GlobalTheory.MomN
open GlobalTheory GlobalTheory.KapIsom
namespace GlobalTheory.KapIsom
theorem _root_.solution (D : D7) (L : PeriodPair) (u : (Fin 4 × D.what₂.Tau → ℂ) ≃ₗ[ℂ] (Fin 4 × D.what₂.Tau → ℂ))
    (hu : Formalism.L2.Th1.H.IsIsom (Formalism.L2.Th1.H.stdH L (Fin 4 × D.what₂.Tau)) (Formalism.L2.Th1.H.stdH L (Fin 4 × D.what₂.Tau)) (u : (Fin 4 × D.what₂.Tau → ℂ) →ₗ[ℂ] (Fin 4 × D.what₂.Tau → ℂ)))
    (x y : Fin 4 × D.what₂.Tau → ℂ) :
    ∑ w, u x w * (starRingEnd ℂ) (u y w) = ∑ w, x w * (starRingEnd ℂ) (y w) := by
  have h := hu x y
  change Formalism.L2.Th1.H.matH (hOne L _) (u x) (u y) = Formalism.L2.Th1.H.matH (hOne L _) x y at h
  rw [matH_hOne, matH_hOne] at h
  have hA : ((Formalism.L2.Th1.F.area L : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Formalism.L2.Th1.F.areaPos L).ne'
  exact (div_left_inj' hA).1 h
end GlobalTheory.KapIsom

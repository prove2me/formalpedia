-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.TBij.Adp.coordinates_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-08T17:07:48.390669+00:00
-- url     : https://prove2.me/submissions/cff185eb-c554-474d-bfe7-8ec3f8b9dd45

import Definitions.hex_31.hex_01.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ThetaBijections_SySmulRight
import Definitions.hex_91.hex_c4.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ThetaBijections_SymplecticFormCoordinates
import Theorems.hex_3e.hex_fb.Thm_PositivityTheory_SiegelWeilFormula_TBij_Adp_coordinates_apply
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_5b.hex_97.Thm_PositivityTheory_SiegelWeilFormula_TBij_Adp_sy_frame
import Theorems.hex_da.hex_a5.Thm_PositivityTheory_SiegelWeilFormula_TBij_Adp_xs_frame
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.TBij
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open PositivityTheory.SiegelWeilFormula.TBij.Adp
variable (d : SD σ)
namespace PositivityTheory.SiegelWeilFormula.TBij.Adp
theorem _root_.solution {κ : Type} [Fintype κ] (τ : κ ≃ Ix d) (X : Mx F E d.m d.n) :
    c0 d τ (X * (yy d)ᵀ) = (fun k => d.crd X (τ k), 0) := by
  rw [coordinates_apply, xs_frame]
  refine Prod.ext rfl (funext fun k => ?_)
  exact sy_frame d _ _
end PositivityTheory.SiegelWeilFormula.TBij.Adp

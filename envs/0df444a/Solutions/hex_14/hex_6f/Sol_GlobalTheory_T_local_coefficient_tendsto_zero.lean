-- Prove2me | solution 1 for GlobalTheory.T.local_coefficient_tendsto_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:23:29.328504+00:00
-- url     : https://prove2.me/submissions/55d78d83-21bf-40b4-9e86-82285456a805

import Mathlib
import Definitions.hex_97.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalCoefficientTendstoZero
import Mathlib
import Definitions.hex_a9.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UAtMemIsoB
import Definitions.hex_fc.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalCoefficientTendstoZeroStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_84.hex_0a.Thm_GlobalTheory_VanishLocCont_tendsto_locCo_uAt
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ConeSoB
open scoped TensorProduct GlobalTheory.VacAny
open Matrix
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n d n₁ d₁ : ℕ}
    {X : Spc F E n} {W : Spc F E d} (M : Model σ X W) (H : Plane E n n₁) (H' : Plane E d d₁) (v : Pl F),
    Tendsto (fun t : Fv F v ⊗[F] E => GlobalTheory.LatVac.locCo M.co v (GlobalTheory.VanishLoc.uAt H H' v t)) (nhds 0) (nhds 0) := by
  first | exact @GlobalTheory.VanishLocCont.tendsto_locCo_uAt | exact GlobalTheory.VanishLocCont.tendsto_locCo_uAt | (intros; apply GlobalTheory.VanishLocCont.tendsto_locCo_uAt <;> assumption)
end _root_.GlobalTheory.T

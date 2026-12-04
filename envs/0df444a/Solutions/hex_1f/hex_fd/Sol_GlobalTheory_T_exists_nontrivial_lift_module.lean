-- Prove2me | solution 1 for GlobalTheory.T.exists_nontrivial_lift_module
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T18:05:22.721663+00:00
-- url     : https://prove2.me/submissions/e33b8d8d-a6e3-4723-ad47-65ab335bf8af

import Mathlib
import Definitions.hex_af.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNontrivialLiftModule
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_bf.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNontrivialLiftModuleStatement
import Theorems.hex_5b.hex_60.Thm_Formalism_FrobeniusOrbits_Galois_exists_lift
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_12.hex_b4.Thm_GlobalTheory_FockQuot_exists_lift
import Theorems.hex_15.hex_45.Thm_GlobalTheory_Member_Arch_exists_lift
import Theorems.hex_35.hex_34.Thm_GlobalTheory_SmallThetaModules_exists_lift


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (P Q R S : ℕ) (x t : ℚ), GlobalTheory.RealLift.HasForm P Q R S x → ∃ (M : Formalism.BasicNotions.TH.GKMod R S) (pr : Formalism.BasicNotions.TH.Pol P Q R S →ₗ[ℂ] M.V), GlobalTheory.RealLift.IsLift x t M pr ∧ Nontrivial M.V := by
  first | exact @GlobalTheory.FockQuot.exists_lift | exact GlobalTheory.FockQuot.exists_lift | (intros; apply GlobalTheory.FockQuot.exists_lift <;> assumption)
end _root_.GlobalTheory.T

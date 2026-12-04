-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.forgetFr_frm_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T23:26:28.846861+00:00
-- url     : https://prove2.me/submissions/f6c46ec4-e224-4cbf-8b2d-a0ffb06ee5b9

import Mathlib
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPEqZeroOfDiv
import Definitions.hex_6a.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsDecorationExtensionAtPrimes
import Definitions.hex_5f.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSmulOfDecoEq
import Definitions.hex_c8.hex_19.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CardStabilizerForgetFr
import Theorems.hex_84.hex_d2.Thm_GlobalTheory_Mem_Col2_forgetFr_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV GlobalTheory.TopStep
variable {X : Fields} {n : ℕ} {ST SG Q : Finset (HeightOneSpectrum (𝓞 X.E))}
  (Λ : LevFam X.E X.K n SG) (Θ : LevFam X.E X.K n Q)
namespace GlobalTheory.Mem.Col2
theorem _root_.solution (g : FrmG Λ (levRedFam Θ)) (p : DecoF X.E n ST SG Q) :
    forgetFr (g • p) = redFG Λ Θ g • forgetFr p := forgetFr_smul (FrmG.incl Λ _ g) p
end GlobalTheory.Mem.Col2

-- Prove2me | solution 1 for GlobalTheory.Pst.phiB_actQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T08:56:11.154879+00:00
-- url     : https://prove2.me/submissions/9df45c19-5199-4689-a9fc-44b32f5e20e2

import Mathlib
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_84.hex_0a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MonodromyZeroOfWeilDeligneRepClassIff
import Definitions.hex_dc.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PadicIntHomUnique
import Definitions.hex_a8.hex_45.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAlgEquivRootOfUnityEqPow
import Definitions.hex_07.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LocalPrimeGaloisActionPeriodT

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Polynomial
open GlobalTheory GlobalTheory.Pst
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l)
namespace GlobalTheory.Pst
theorem _root_.solution (g : GQ l) (b : P.R.B) : P.φB (P.actQ g b) = P.actQ g (P.φB b) := by
  have h := (P.PD (botExt l)).φ_comm ⟨g, mem_GK_botExt g⟩ b
  rwa [P.PD_actB, P.PD_actB, P.PD_φ, P.PD_φ] at h
end GlobalTheory.Pst

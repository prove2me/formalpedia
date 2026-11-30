-- Prove2me | solution 1 for GlobalTheory.Mem.Osc.nonempty_osc_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:11:35.915029+00:00
-- url     : https://prove2.me/submissions/a2993797-b00f-4e89-bee8-9f036f14ff41

import Mathlib
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_91.hex_04.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousOfDense
import Definitions.hex_a4.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NotTrivialAndTwist
import Definitions.hex_d7.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsGrpDataMapHaar
import Definitions.hex_fd.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCoverTensorHom
import Definitions.hex_81.hex_33.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_OscActMonomialOfUnique

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Osc
attribute [instance] Fock.nacg Fock.ips Fock.cs
open MvPolynomial GlobalTheory.Oscillator
variable {P Q : ℕ} {T0 : GrpData P Q}
namespace GlobalTheory.Mem.Osc
theorem _root_.solution :
    Nonempty (GlobalTheory.Osc P Q T0) ↔ ∃ (F : Fock (Ix P Q)) (Om : T0.G →* (F.H →L[ℂ] F.H)), IsOsc T0 F Om :=
  ⟨fun ⟨O⟩ => ⟨_, _, isOsc_fockOf O⟩, fun ⟨_, _, h⟩ => ⟨h.toOsc⟩⟩
end GlobalTheory.Mem.Osc

-- Prove2me | solution 1 for GlobalTheory.Mem.Osc.isOsc_rankOne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:11:32.809556+00:00
-- url     : https://prove2.me/submissions/9679980f-d27b-43c8-8bb5-8cef1b8ca9ea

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
theorem _root_.solution [Unique (Ix P Q)] (T0 : GrpData P Q) :
    IsOsc T0 (seqFock (Ix P Q)) (GlobalTheory.Osc.rankOneRep T0) :=
  isOsc_fockOf (GlobalTheory.Osc.rankOne T0)
end GlobalTheory.Mem.Osc

-- Prove2me | Definitions.hex_0e.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalThetaNonsplitInvariant
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalThetaNonsplitInvariant
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T12:12:35.336286+00:00
-- url     : https://prove2.me/theorems/0ef6ab0f-dfae-5610-8244-387d24e09970
-- title:
--   Local Theta Nonsplit Invariant
-- statement:
--   Definitions and structural lemmas for Local Theta Nonsplit Invariant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalThetaNonsplitInvariant.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8d.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAtAlt
import Definitions.hex_21.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocKLeLocU
import Definitions.hex_35.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactFixesVacuumNonsplitStatement
import Definitions.hex_19.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RankSchwartzBruhatFinitePlaceCompletionLeAleph0
import Definitions.hex_d2.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GelfandPairIrreduciblePairingSymmetricStatement
import Definitions.hex_53.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedLocalUnitaryRepresentationExistsStatement
import Definitions.hex_62.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SphericalCompactConjugateRelativeIndexStatement
import Definitions.hex_48.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SphericalAntiInvolutionGelfandTrickStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
noncomputable section
namespace GlobalTheory.SphLine
end GlobalTheory.SphLine
end



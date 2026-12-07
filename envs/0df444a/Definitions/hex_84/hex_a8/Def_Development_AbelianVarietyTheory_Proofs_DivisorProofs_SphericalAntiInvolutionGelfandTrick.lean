-- Prove2me | Definitions.hex_84.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SphericalAntiInvolutionGelfandTrick
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SphericalAntiInvolutionGelfandTrick
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T23:12:26.791742+00:00
-- url     : https://prove2.me/theorems/84a85fa9-6780-5071-a82a-6e7dca722fc1
-- title:
--   Spherical Anti Involution Gelfand Trick
-- statement:
--   Definitions and structural lemmas for Spherical Anti Involution Gelfand Trick, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SphericalAntiInvolutionGelfandTrick.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8d.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAtAlt
import Definitions.hex_21.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocKLeLocU
import Definitions.hex_af.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InvMemDoubleCosetAndComm
import Definitions.hex_50.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueIsConjAt
import Definitions.hex_57.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInertPrimeNonsplitPlaceStatement
import Definitions.hex_2f.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSelfDualScaledHermitianInertStatement
import Definitions.hex_fe.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalUnitaryIsoStabilizerStatement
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



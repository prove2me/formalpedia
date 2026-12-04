-- Prove2me | Definitions.hex_0d.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SymplecticRestrictionIsotropicPartEqPairing
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_SymplecticRestrictionIsotropicPartEqPairing
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T12:35:28.601163+00:00
-- url     : https://prove2.me/theorems/0df1efe0-49fe-5599-90b0-4a67e4a4b53b
-- title:
--   Symplectic Restriction Isotropic Part Eq Pairing
-- statement:
--   Definitions and structural lemmas for Symplectic Restriction Isotropic Part Eq Pairing, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SymplecticRestrictionIsotropicPartEqPairing.lean

import Mathlib
import Definitions.hex_49.hex_de.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HalfSymplZeroRight
import Definitions.hex_e9.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FinTensMemLatO
import Definitions.hex_b5.hex_08.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_StarPurelyImaginaryEqNeg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition GlobalTheory.HalfAverage
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.HalfAverage
variable {D : D7}
end GlobalTheory.HalfAverage



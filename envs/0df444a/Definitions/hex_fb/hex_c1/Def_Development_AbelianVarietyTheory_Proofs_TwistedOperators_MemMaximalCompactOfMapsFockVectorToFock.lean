-- Prove2me | Definitions.hex_fb.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemMaximalCompactOfMapsFockVectorToFock
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemMaximalCompactOfMapsFockVectorToFock
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T10:53:19.497202+00:00
-- url     : https://prove2.me/theorems/fbc15055-ad15-5305-8bc5-6948b4026cd2
-- title:
--   Mem Maximal Compact Of Maps Fock Vector To Fock
-- statement:
--   Definitions and structural lemmas for Mem Maximal Compact Of Maps Fock Vector To Fock, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MemMaximalCompactOfMapsFockVectorToFock.lean

import Mathlib
import Definitions.hex_71.hex_02.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ChosenSeries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Matrix GlobalTheory.Chain GlobalTheory.Chain.RealIt
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.Chain.RealIt.CompactStab
open scoped ComplexOrder
variable {n : ℕ} {ε : Fin n → Bool}
end GlobalTheory.Chain.RealIt.CompactStab
end



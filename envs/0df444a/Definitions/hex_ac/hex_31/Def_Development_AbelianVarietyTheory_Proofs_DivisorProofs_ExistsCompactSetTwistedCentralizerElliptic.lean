-- Prove2me | Definitions.hex_ac.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompactSetTwistedCentralizerElliptic
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompactSetTwistedCentralizerElliptic
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T11:53:22.185485+00:00
-- url     : https://prove2.me/theorems/ac313c86-c4d1-5c3b-ba83-fcd9e1f73fc7
-- title:
--   Exists Compact Set Twisted Centralizer Elliptic
-- statement:
--   Definitions and structural lemmas for Exists Compact Set Twisted Centralizer Elliptic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCompactSetTwistedCentralizerElliptic.lean

import Mathlib
import Definitions.hex_c2.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GaloisRepOfPolarizedCuspidal
import Definitions.hex_fd.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexNeZeroOfSubsetCpt
import Definitions.hex_25.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteTwistedClassesCharpoly
import Definitions.hex_05.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedEntriesIsCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT
open scoped Classical TensorProduct Pointwise
namespace GlobalTheory.CentCpt
section Closed
variable {L : Type} [NormedField L] [IsAlgClosed L] {n : ℕ}
end Closed
end GlobalTheory.CentCpt
namespace GlobalTheory.CentCpt
section Local
variable {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F] {n : ℕ}
end Local
end GlobalTheory.CentCpt
namespace GlobalTheory.CentCpt
end GlobalTheory.CentCpt



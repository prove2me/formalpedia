-- Prove2me | Definitions.hex_38.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalUnitaryConjugateTranspose
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalUnitaryConjugateTranspose
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T19:02:51.361134+00:00
-- url     : https://prove2.me/theorems/389ae421-8efe-4e29-b50c-6541edf2c183
-- title:
--   Exists Local Unitary Conjugate Transpose
-- statement:
--   Definitions and structural lemmas for Exists Local Unitary Conjugate Transpose, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLocalUnitaryConjugateTranspose.lean

import Definitions.hex_5b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntLocConjIntLocConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open scoped TensorProduct
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdelicU GlobalTheory.TamOne
namespace GlobalTheory.TamOne
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
end GlobalTheory.TamOne



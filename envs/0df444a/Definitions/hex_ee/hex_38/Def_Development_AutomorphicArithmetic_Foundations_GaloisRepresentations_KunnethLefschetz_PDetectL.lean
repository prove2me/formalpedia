-- Prove2me | Definitions.hex_ee.hex_38.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_PDetectL
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_PDetectL
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T19:34:33.038556+00:00
-- url     : https://prove2.me/theorems/ee38c575-8157-58ab-af67-7630fa2df66d
-- title:
--   PDetect L
-- statement:
--   Definitions and structural lemmas for PDetect L, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/KunnethLefschetz/PDetectL.lean

import Definitions.hex_ff.hex_7d.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_BasisOne
import Definitions.hex_34.hex_77.Def_Development_EtaleCohomology_EtaleTrace_LPdCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.EtaleTrace
open scoped TensorProduct DirectSum
namespace UpperTheory.Gal.KunnethLefschetz
variable {l : ℕ} [Fact l.Prime] {k : Type} [Field k]
end UpperTheory.Gal.KunnethLefschetz



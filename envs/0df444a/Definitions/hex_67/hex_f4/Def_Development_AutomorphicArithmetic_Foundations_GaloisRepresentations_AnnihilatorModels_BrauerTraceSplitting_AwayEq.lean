-- Prove2me | Definitions.hex_67.hex_f4.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_BrauerTraceSplitting_AwayEq
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_BrauerTraceSplitting_AwayEq
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T23:38:09.61404+00:00
-- url     : https://prove2.me/theorems/67f4d479-e2b7-51de-b4c2-1bbb312c91a0
-- title:
--   Away Eq
-- statement:
--   Definitions and structural lemmas for Away Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AnnihilatorModels/BrauerTraceSplitting/AwayEq.lean

import Definitions.hex_b5.hex_0b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_LocFacts
import Definitions.hex_87.hex_51.Def_GroundTheory_PAdicHodge_BdRAlg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GroundTheory.PAdicHodge Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations CrystallineSemistableComparison UpperTheory.Ru.crystallineComparison
namespace UpperTheory.Gal.crystallineComparison.Br
variable {l : ℕ} [Fact l.Prime]
end UpperTheory.Gal.crystallineComparison.Br



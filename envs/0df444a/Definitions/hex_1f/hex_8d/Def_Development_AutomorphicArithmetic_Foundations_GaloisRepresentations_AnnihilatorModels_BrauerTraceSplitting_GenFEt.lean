-- Prove2me | Definitions.hex_1f.hex_8d.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_BrauerTraceSplitting_GenFEt
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_BrauerTraceSplitting_GenFEt
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T00:02:31.530969+00:00
-- url     : https://prove2.me/theorems/1f8d4edb-9334-5f85-a747-579998275211
-- title:
--   Gen FEt
-- statement:
--   Definitions and structural lemmas for Gen FEt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AnnihilatorModels/BrauerTraceSplitting/GenFEt.lean

import Mathlib
import Definitions.hex_e2.hex_07.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_HeckeCl
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicGeometry UpperTheory.Gal.G3
open UpperTheory.Gal.Int.Geo (FEt gen)
namespace UpperTheory.Gal.crystallineComparison.Br
end UpperTheory.Gal.crystallineComparison.Br



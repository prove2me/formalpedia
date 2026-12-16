-- Prove2me | Definitions.hex_f8.hex_84.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_ExistsFiniteEtaleRepresentingClopenSubschemes
-- name    : Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_ExistsFiniteEtaleRepresentingClopenSubschemes
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T05:51:02.130002+00:00
-- url     : https://prove2.me/theorems/f884bc56-b49a-567c-b325-928b530b4cc6
-- title:
--   Exists Finite Etale Representing Clopen Subschemes
-- statement:
--   Definitions and structural lemmas for Exists Finite Etale Representing Clopen Subschemes, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/ExistsFiniteEtaleRepresentingClopenSubschemes.lean

import Mathlib
import Definitions.hex_1e.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsQuasiInv
import Definitions.hex_85.hex_d8.Def_Development_AutomorphicArithmetic_RepresentationRank_RepOfRank
import Definitions.hex_c9.hex_af.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsClopRepPullback
import Definitions.hex_53.hex_22.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ClopRepFiniteEtaleOfConstantRank
import Definitions.hex_61.hex_cb.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsClopRepOfClopRepOfRank
import Definitions.hex_a8.hex_aa.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsClopRepOfRankOfLocallyNoetherian
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Hecke GlobalTheory.UPel.HT.ES



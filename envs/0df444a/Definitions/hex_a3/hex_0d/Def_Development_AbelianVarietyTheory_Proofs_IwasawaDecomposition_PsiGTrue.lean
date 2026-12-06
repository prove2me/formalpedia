-- Prove2me | Definitions.hex_a3.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PsiGTrue
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PsiGTrue
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-05T18:59:08.100635+00:00
-- url     : https://prove2.me/theorems/a30dee76-3978-5d0c-a5e2-7cae33e886ea
-- title:
--   Psi GTrue
-- statement:
--   Definitions and structural lemmas for Psi GTrue, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PsiGTrue.lean

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_df.hex_82.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedWeil
import Definitions.hex_5a.hex_86.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColumnCharacterReductionEqExp
import Definitions.hex_3c.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StandardAddCharPlaceIdempotentDivPrimeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar



-- Prove2me | Definitions.hex_6e.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsUnitaryCongruentLattice
-- name    : Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsUnitaryCongruentLattice
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T18:26:55.535517+00:00
-- url     : https://prove2.me/theorems/6e9e4e21-cbd6-5af2-b63c-1bf4fe0316a1
-- title:
--   Exists Unitary Congruent Lattice
-- statement:
--   Definitions and structural lemmas for Exists Unitary Congruent Lattice, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsUnitaryCongruentLattice.lean

import Mathlib
import Definitions.hex_3a.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_IsHermForm
import Definitions.hex_3e.hex_34.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClass
import Definitions.hex_90.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicCompletionRationalPointsAndApproximation
import Definitions.hex_5e.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_StandardHermitianFormHostFieldInhabitantStatement
import Definitions.hex_9a.hex_26.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsAdelicUnitaryTranslateStandardLatticeStatement
import Definitions.hex_85.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsRationalUnitarySplitDenominatorStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.AdLat GlobalTheory.UnRep ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open scoped TensorProduct Matrix
namespace GlobalTheory.UnRep.Move
section General
variable (F : Type) {E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] {n : ℕ}
end General
section Ideals
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
end Ideals
section Unimod
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
end Unimod
end GlobalTheory.UnRep.Move



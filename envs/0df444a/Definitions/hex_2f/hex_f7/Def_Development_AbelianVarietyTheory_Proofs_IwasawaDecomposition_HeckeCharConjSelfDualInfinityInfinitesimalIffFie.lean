-- Prove2me | Definitions.hex_2f.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharConjSelfDualInfinityInfinitesimalIffFie
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharConjSelfDualInfinityInfinitesimalIffFie
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T00:49:44.97531+00:00
-- url     : https://prove2.me/theorems/2ff74694-2018-5afd-b4e9-c7134e115826
-- title:
--   Hecke Char Conj Self Dual Infinity Infinitesimal Iff Fie
-- statement:
--   Definitions and structural lemmas for Hecke Char Conj Self Dual Infinity Infinitesimal Iff Fie, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HeckeCharConjSelfDualInfinityInfinitesimalIffFie.lean

import Mathlib
import Definitions.hex_c2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CGTrue
import Definitions.hex_ab.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsCsdOfCharOfRes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Host GlobalTheory.CuspRep Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR
open GlobalTheory.FrobDense
namespace GlobalTheory.CuspRep.CsdInf
variable {L : Type} [Field L] [NumberField L] [IsCMField L]
end GlobalTheory.CuspRep.CsdInf



-- Prove2me | Definitions.hex_96.hex_f8.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_WeightCharacters_KaplFin
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_WeightCharacters_KaplFin
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-19T02:02:35.852517+00:00
-- url     : https://prove2.me/theorems/96f8e877-0ed9-50cf-8fc1-423111f55e44
-- title:
--   Kapl Fin
-- statement:
--   Definitions and structural lemmas for Kapl Fin, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/WeightCharacters/KaplFin.lean

import Definitions.hex_85.hex_79.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_WeightCharacters_DeltaNear
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp
open GlobalTheory.GalCut GlobalTheory.UnitaryBC GlobalTheory.Cong GlobalTheory.DefU GlobalTheory.Branching
open UpperTheory.Gal.Gen (IsLevel fixedBy)
open UpperTheory.Gal.Wt
namespace UpperTheory.Gal.Wt.KaplanskyFiniteness
variable {k : Type} [NormedField k] [IsUltrametricDist k]
end UpperTheory.Gal.Wt.KaplanskyFiniteness



-- Prove2me | Definitions.hex_68.hex_13.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SeparatingAlgebras_RhoBound
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SeparatingAlgebras_RhoBound
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T00:48:40.023616+00:00
-- url     : https://prove2.me/theorems/681352f3-507a-5775-b007-84343af585cd
-- title:
--   Rho Bound
-- statement:
--   Definitions and structural lemmas for Rho Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SeparatingAlgebras/RhoBound.lean

import Definitions.hex_d6.hex_e6.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SeparatingAlgebras_BlockBoundAlt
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
open GlobalTheory.GalCut GlobalTheory.UnitaryBC GlobalTheory.Cong GlobalTheory.DefU
open UpperTheory.Gal.Gen



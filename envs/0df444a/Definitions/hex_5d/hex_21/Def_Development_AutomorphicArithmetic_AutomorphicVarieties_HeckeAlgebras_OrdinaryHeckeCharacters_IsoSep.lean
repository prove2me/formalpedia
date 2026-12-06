-- Prove2me | Definitions.hex_5d.hex_21.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_IsoSep
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_IsoSep
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-05T23:09:12.15166+00:00
-- url     : https://prove2.me/theorems/5d21cc84-817f-5813-9c12-7ce246d357a0
-- title:
--   Iso Sep
-- statement:
--   Definitions and structural lemmas for Iso Sep, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeckeAlgebras/OrdinaryHeckeCharacters/IsoSep.lean

import Definitions.hex_d2.hex_40.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_CoefficientRepTrivialOnUnramified
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib
import Definitions.hex_aa.hex_b1.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IsoSeparation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocGL GlobalTheory.GalOfCusp GlobalTheory.SmGL GlobalTheory.SplitWeil UpperTheory.V UpperTheory.V.Hi



-- Prove2me | Definitions.hex_22.hex_e7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_CyclicReductionCohomology_CountFix
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_CyclicReductionCohomology_CountFix
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-18T13:37:50.649809+00:00
-- url     : https://prove2.me/theorems/22e7fdaf-a4c5-557f-b682-3091953a1437
-- title:
--   Count Fix
-- statement:
--   Definitions and structural lemmas for Count Fix, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/TheoremsMuLinked/CyclicReductionCohomology/CountFix.lean

import Definitions.hex_6c.hex_c6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_CyclicReductionCohomology_DualPair
import Definitions.hex_0d.hex_0b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_CyclicReductionCohomology_OmFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Matrix Filter NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.Pa UpperTheory.V.HV UpperTheory.V.Th GlobalTheory.GalOfCusp
section Count
variable {R : Type} [CommRing R] {n : ℕ}
abbrev UU (n : ℕ) : Type := {p : Fin n × Fin n // p.1 < p.2}
def upM (f : UU n → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => if h : i < j then f ⟨(i, j), h⟩ else 0
end Count



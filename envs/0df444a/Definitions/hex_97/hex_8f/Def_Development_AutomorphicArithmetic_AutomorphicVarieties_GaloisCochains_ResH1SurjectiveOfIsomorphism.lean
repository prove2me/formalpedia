-- Prove2me | Definitions.hex_97.hex_8f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisCochains_ResH1SurjectiveOfIsomorphism
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisCochains_ResH1SurjectiveOfIsomorphism
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T03:45:14.064819+00:00
-- url     : https://prove2.me/theorems/978f8046-512e-5b36-b929-3856fc80223a
-- title:
--   Res H1 Surjective Of Isomorphism
-- statement:
--   Definitions and structural lemmas for Res H1 Surjective Of Isomorphism, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisCochains/ResH1SurjectiveOfIsomorphism.lean

import Definitions.hex_ee.hex_f2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisCochains_GLinkQuot
import Definitions.hex_c5.hex_c1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisCochains_ConeCount
import Definitions.hex_46.hex_cb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisCochains_H2GaloisQuotientEq
import Definitions.hex_5b.hex_c2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisCochains_H2GaloisQuotientSurjective
import Definitions.hex_7d.hex_ff.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisCochains_LocEuler
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module UpperTheory.V UpperTheory.V.Fr UpperTheory.V.GC
section
variable {k G H M : Type} [CommRing k] [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  [AddCommGroup M] [Module k M] [TopologicalSpace M] [DiscreteTopology M]
end



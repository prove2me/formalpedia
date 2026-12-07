-- Prove2me | Definitions.hex_a5.hex_fb.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_CrystallineTowers_IntMap
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_CrystallineTowers_IntMap
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T01:33:10.077877+00:00
-- url     : https://prove2.me/theorems/a5fb89f2-0b34-567b-b9d2-e224a71a8183
-- title:
--   Int Map
-- statement:
--   Definitions and structural lemmas for Int Map, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/CrystallineTowers/IntMap.lean

import Definitions.hex_d8.hex_4c.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_CrystallineTowers_LocTower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N GlobalTheory.Pst CrystallineSemistableComparison UpperTheory.Gal.Int.Geo
namespace UpperTheory.Gal.Seam
section Place
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω]
  {w : HeightOneSpectrum (𝓞 E)} {A : ValuationSubring Ω}
end Place
end UpperTheory.Gal.Seam



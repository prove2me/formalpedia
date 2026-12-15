-- Prove2me | Definitions.hex_67.hex_63.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RadicalStalks_PowCardChi
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RadicalStalks_PowCardChi
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-15T22:32:43.903243+00:00
-- url     : https://prove2.me/theorems/6763bb6c-58dc-5d3f-ba1b-3f2e261501d3
-- title:
--   Pow Card Chi
-- statement:
--   Definitions and structural lemmas for Pow Card Chi, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/RadicalStalks/PowCardChi.lean

import Definitions.hex_ae.hex_22.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RadicalStalks_IsConst
import Definitions.hex_42.hex_c5.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrystallinePull2SumCup_58eb8b9f79a66057
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.ConjSeq GlobalTheory.UPel.HT GlobalTheory.UPel.HT.ES UpperTheory.Gal.Ord
open scoped TensorProduct
namespace UpperTheory.Gal.Ord
section Helpers
variable {k : Type*} [Field k] {C : Type*} {P : Type*} [AddCommGroup P] [Module k P]
abbrev Gs (ρ : C → Module.End k P) (ψ : C → k) : Submodule k P :=
  ⨅ c, (ρ c).maxGenEigenspace (ψ c)
end Helpers
end UpperTheory.Gal.Ord



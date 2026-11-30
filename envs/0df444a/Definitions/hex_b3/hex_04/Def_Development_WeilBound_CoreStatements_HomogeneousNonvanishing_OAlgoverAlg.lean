-- Prove2me | Definitions.hex_b3.hex_04.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_OAlgoverAlg
-- name    : Development_WeilBound_CoreStatements_HomogeneousNonvanishing_OAlgoverAlg
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T09:07:24.333148+00:00
-- url     : https://prove2.me/theorems/b3048271-5f14-45e1-b95c-bc22b4635c9a
-- title:
--   OAlgover Alg
-- statement:
--   Definitions and structural lemmas for OAlgover Alg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/OAlgoverAlg.lean

import Definitions.hex_45.hex_ad.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ConjugateHermitianLineIsometries
import Definitions.hex_07.hex_28.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HodgeIPIffHodgeFormConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp
open ReciprocityTheory.ChartRestriction.G.AI.I4 (imageZ)
open scoped TensorProduct
namespace PositivityTheory.UnitarySelfGeneration.AlgOv
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
section Block
variable {I : Type} [Fintype I] (k₀ : K) (ix : I ≃ ι k₀)
def blk : (Σ _ : Unit, I) → Σ k, ι k := fun p => ⟨k₀, ix p.2⟩
end Block
end PositivityTheory.UnitarySelfGeneration.AlgOv



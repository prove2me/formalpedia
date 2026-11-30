-- Prove2me | Definitions.hex_29.hex_88.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GfForms
-- name    : Development_WeilBound_CoreStatements_HodgeTatePoints_GfForms
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T09:08:40.828771+00:00
-- url     : https://prove2.me/theorems/29882500-8d49-4b49-acfc-5c92b2936800
-- title:
--   Gf Forms
-- statement:
--   Definitions and structural lemmas for Gf Forms, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/GfForms.lean

import Mathlib
import Definitions.hex_0e.hex_c1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ArithmeticHilbertSamuelLowerBound
import Definitions.hex_78.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_InstFintypeSumElim
import Definitions.hex_60.hex_6c.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PGenericProjClosureDivisor
import Definitions.hex_d3.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_IsMultiHomogIdealIff
import Theorems.hex_1c.hex_aa.Thm_P2M_GroundTheory_Heights__Heights_Bridge_isMultiHomog_iff_c75df70a60fa
import Theorems.hex_2a.hex_4c.Thm_P2M_GroundTheory_Heights__Heights_Bridge_weight_blockWeight_3721b3973afe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles
open GroundTheory.Heights₂.Heights.NumbersDVR (blockWeight bundleIdx pairProjCoord projCoord segreVec)
open GroundTheory.Heights₂.Heights.Bridge (isMultiHomog_iff weight_blockWeight)
namespace PositivityTheory.HtPt.Gf
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {Ω : Type} [Field Ω]
section Homog
noncomputable def mon (s : ∀ k, J k) (c : K → ℕ) : MRing J := ∏ k, X ⟨k, s k⟩ ^ c k
end Homog
section Rep
noncomputable def dropVar : (Σ o, bundleIdx (bundleIdx J 0) 0 o) → MRing J
  | ⟨some (some k), i⟩ => X ⟨k, i⟩
  | ⟨some none, i⟩ => Fin.elim0 i
  | ⟨none, i⟩ => Fin.elim0 i
end Rep
section Trans
variable {o : Type} [CommRing o] [Algebra o Ω]
end Trans
end PositivityTheory.HtPt.Gf



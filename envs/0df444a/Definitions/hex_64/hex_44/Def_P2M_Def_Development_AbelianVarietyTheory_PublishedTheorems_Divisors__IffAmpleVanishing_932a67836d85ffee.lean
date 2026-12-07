-- Prove2me | Definitions.hex_64.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IffAmpleVanishing_932a67836d85ffee
-- name    : P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IffAmpleVanishing_932a67836d85ffee
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-07T19:25:12.971898+00:00
-- url     : https://prove2.me/theorems/6444f1bc-4952-54b9-9275-8decfd90fb39
-- title:
--   Iff Ample Vanishing
-- statement:
--   Definitions and structural lemmas for Iff Ample Vanishing, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/IffAmpleVanishing.lean

import Mathlib
import Definitions.hex_72.hex_96.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianAmpleAcyclic_f14d41647592b328
import Definitions.hex_b3.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AmpleLineBundleRelativelyAcyclic
import Definitions.hex_d6.hex_71.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_ExistsUniqueEqConstMulEllTheta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CxForm (IsRelAcyclic)
open GlobalTheory GlobalTheory.AbLaw GlobalTheory.RelAcyclicAmple
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.AmpleAcyclicModel
example : (⟨0, 0, 1, -1, 0⟩ : WeierstrassCurve ℚ).IsElliptic :=
  ⟨by
    rw [isUnit_iff_ne_zero]
    norm_num [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]⟩
end GlobalTheory.AmpleAcyclicModel



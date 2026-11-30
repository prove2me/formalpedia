-- Prove2me | Definitions.hex_92.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAmpleCechLineBundleDisjointUnionPushforward
-- name    : Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAmpleCechLineBundleDisjointUnionPushforward
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T19:35:37.196073+00:00
-- url     : https://prove2.me/theorems/92d0d473-78d4-5306-8c14-d839bf25267a
-- title:
--   Is Ample Cech Line Bundle Disjoint Union Pushforward
-- statement:
--   Definitions and structural lemmas for Is Ample Cech Line Bundle Disjoint Union Pushforward, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/IsAmpleCechLineBundleDisjointUnionPushforward.lean

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_00.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_OneArc
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_27.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_TopAmpExists
import Definitions.hex_1a.hex_26.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HasFramesOfAmpFrames
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Out
open GlobalTheory.ModelSum
noncomputable section
namespace GlobalTheory.ModelSum.UnionAmple
variable {Z Z' : Scheme.{0}}
structure Part (f : Z' ⟶ Z) (A : LB Z') (C : LB Z) (e : A.ι → C.ι) : Prop where
  inj : Function.Injective e
  mem : ∀ i y, f y ∈ C.U (e i) ↔ y ∈ A.U i
  sub : ∀ i x, x ∈ C.U (e i) → x ∈ Set.range f
  surj : ∀ p y, f y ∈ C.U p → ∃ i, e i = p
  g : ∀ i j y, y ∈ A.U i → y ∈ A.U j →
    gm f y (C.U (e i) ⊓ C.U (e j)) (C.g (e i) (e j)) = gm (𝟙 Z') y (A.U i ⊓ A.U j) (A.g i j)
variable {f : Z' ⟶ Z} {A : LB Z'} {C : LB Z} {e : A.ι → C.ι}
end GlobalTheory.ModelSum.UnionAmple
end



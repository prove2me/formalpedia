-- Prove2me | Definitions.hex_96.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAffineRefinementSplitExtCharts
-- name    : Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAffineRefinementSplitExtCharts
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T16:10:37.39605+00:00
-- url     : https://prove2.me/theorems/962aa295-fd69-5db6-9108-d5e76a229581
-- title:
--   Exists Affine Refinement Split Ext Charts
-- statement:
--   Definitions and structural lemmas for Exists Affine Refinement Split Ext Charts, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsAffineRefinementSplitExtCharts.lean

import Mathlib
import Definitions.hex_57.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HasWtZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH
attribute [local instance] SplitExt.free SplitExt.finite
noncomputable section
namespace GlobalTheory.ZH.UFib
def refinePull {X Y : Scheme.{0}} (A : LB Y) (π : X ⟶ Y) {I : Type} (V : I → X.Opens) (idx : I → A.ι)
    (le : ∀ l, V l ≤ π ⁻¹ᵁ A.U (idx l)) : LB X where
  «ι» := I
  U := V
  g l l' := res (show V l ⊓ V l' ≤ π ⁻¹ᵁ (A.U (idx l) ⊓ A.U (idx l')) from fun _ hy => ⟨le l hy.1, le l' hy.2⟩)
    (pullU π _ (A.g (idx l) (idx l')))
end GlobalTheory.ZH.UFib
end



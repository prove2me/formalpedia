-- Prove2me | Definitions.hex_ba.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleGlueOfOpenCoverCocycle
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleGlueOfOpenCoverCocycle
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T09:47:32.635132+00:00
-- url     : https://prove2.me/theorems/bab741e3-d70a-5a1e-afbb-7d8cd344f781
-- title:
--   Line Bundle Glue Of Open Cover Cocycle
-- statement:
--   Definitions and structural lemmas for Line Bundle Glue Of Open Cover Cocycle, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineBundleGlueOfOpenCoverCocycle.lean

import Definitions.hex_10.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WhiskerLeftEqLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.DualCon GlobalTheory.PicGlue Opposite
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.PicGlue
variable {X : Scheme.{0}} {Ix : Type}
def sigmaGlue (W : Ix → X.Opens) (L : Ix → LB X) (w : ∀ i k, Cmp (W i ⊓ W k) (L i) (L k))
    (hL : ∀ i, IsOn (W i) (L i)) : LB X :=
  ⟨Σ i, (L i).ι, fun p ↦ (L p.1).U p.2,
    fun p q ↦ res (le_inf (inf_le_inf ((hL p.1).le p.2) ((hL q.1).le q.2)) le_rfl) (w p.1 q.1 p.2 q.2)⟩
end GlobalTheory.PicGlue



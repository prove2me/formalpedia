-- Prove2me | solution 1 for GlobalTheory.UPoinc.LocSpread.isStalkMap_ratHull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T09:27:40.078269+00:00
-- url     : https://prove2.me/submissions/0e1b0eed-4d7f-4c6a-a925-414b1549c929

import Mathlib
import Definitions.hex_34.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LabRange
import Definitions.hex_a8.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitIntCastStalkIff
import Theorems.hex_a2.hex_74.Thm_GlobalTheory_UPoinc_LocSpread_isStalkMap_of
import Theorems.hex_8c.hex_83.Thm_GlobalTheory_UPoinc_LocSpread_exists_mul_eq_of_mem_O
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_4e.hex_b3.Thm_GlobalTheory_PowerPullback_backward
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZH GlobalTheory.Poinc
open scoped CategoryTheory.Obj
open GlobalTheory.UPoinc
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.UPoinc GlobalTheory.UPoinc.LocSpread
set_option backward.isDefEq.respectTransparency false
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {M : RatModel o Ω} {w : M.Z}
namespace GlobalTheory.UPoinc.LocSpread
theorem _root_.solution {V : M.Z.Opens} (hV : IsAffineOpen V) (hwV : w ∈ V) (h : ratHull (M.ringOn V) ≤ M.O w) :
    IsStalkMap (Subalgebra.inclusion h).toRingHom := by
  refine isStalkMap_of _ (Subalgebra.inclusion_injective h) fun s => ?_
  obtain ⟨a, ha, b, hb, h0, h1, e⟩ := exists_mul_eq_of_mem_O hV hwV s.2
  exact ⟨⟨a, le_ratHull _ ha⟩, ⟨b, le_ratHull _ hb⟩, (RatModel.isUnit_O_iff _).2 ⟨h0, h1⟩, Subtype.ext e⟩
end GlobalTheory.UPoinc.LocSpread

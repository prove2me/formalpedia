-- Prove2me | solution 1 for GlobalTheory.ModelSum.UnionAmple.Part.ample_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T16:24:30.930866+00:00
-- url     : https://prove2.me/submissions/1fc565ae-25e2-400e-bf99-01b7d4359755

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_00.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_OneArc
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_27.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_TopAmpExists
import Definitions.hex_1a.hex_26.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HasFramesOfAmpFrames
import Definitions.hex_92.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAmpleCechLineBundleDisjointUnionPushforward
import Theorems.hex_54.hex_aa.Thm_GlobalTheory_ModelSum_UnionAmple_Part_exists_sec
import Theorems.hex_f5.hex_a7.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_sec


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
open GlobalTheory GlobalTheory.ModelSum GlobalTheory.ModelSum.UnionAmple
variable {Z Z' : Scheme.{0}}
variable {f : Z' ⟶ Z} {A : LB Z'} {C : LB Z} {e : A.ι → C.ι}
namespace GlobalTheory.ModelSum.UnionAmple
namespace Part
theorem _root_.solution [IsOpenImmersion f] (h : Part f A C e) (ha : AmpleFam A) (y : Z') :
    ∃ (d : ℕ) (s : H0 C d), 1 ≤ d ∧ f y ∈ nonzeroLocus s ∧ IsAffineOpen (nonzeroLocus s) := by
  obtain ⟨d, s, hd, hy, haf⟩ := ha y
  obtain ⟨t, ht⟩ := h.exists_sec s
  refine ⟨d, t, hd, ?_, ?_⟩
  · rw [ht]; exact ⟨y, hy, rfl⟩
  · rw [ht]; exact haf.image_of_isOpenImmersion f
end Part
end GlobalTheory.ModelSum.UnionAmple

-- Prove2me | solution 1 for GlobalTheory.GenericIso.exists_pull_id
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T10:02:46.187301+00:00
-- url     : https://prove2.me/submissions/397a9526-b24c-4667-b11a-55275329010f

import Mathlib
import Definitions.hex_bb.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NonemptyPullbackGeneric
import Definitions.hex_b8.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExpandsGOfGenericRel
import Definitions.hex_40.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGenericRel
import Definitions.hex_d2.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_QkToAkDescendsAlongBaseChange
import Definitions.hex_2c.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGenericIsoOfUniformisationsIsoData
import Theorems.hex_f0.hex_95.Thm_GlobalTheory_Algebraise_gm_pull_g
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GenericIso
open ReciprocityTheory.ChartRestriction.G.DVR GlobalTheory.FieldBaseChange GlobalTheory.ThetaBaseChange GlobalTheory.ThetaDescent GlobalTheory.RigidSections
variable {Y Y' X X' N N' : Scheme.{0}} {L : LB X} {L' : LB X'} {M : LB N} {M' : LB N'}
namespace GlobalTheory.GenericIso
theorem _root_.solution {c : Y ⟶ X} {q : Y ⟶ N} {w : LB.Iso (L.pull c) (M.pull q)} (hw : w.IsGen) :
    ∃ u : LB.Iso (L.pull c) ((M.pull q).pull (𝟙 Y)), u.IsGen ∧
      ∀ (Z : Scheme.{0}) (f : Z ⟶ Y) (z : Z) (j : M.ι) (i : L.ι), q (f z) ∈ M.U j → c (f z) ∈ L.U i →
        isoVal u f z (fun _ => j) i = isoVal w f z j i := by
  have le : ∀ p : (PUnit → (M.pull q).ι) × (L.pull c).ι, ((M.pull q).pull (𝟙 Y)).U p.1 ⊓ (L.pull c).U p.2 ≤
      (M.pull q).U (p.1 PUnit.unit) ⊓ (L.pull c).U p.2 := fun p x hx =>
    ⟨(mem_pull (F := 𝟙 Y)).1 hx.1, hx.2⟩
  let u : LB.Iso (L.pull c) ((M.pull q).pull (𝟙 Y)) := ⟨fun p => res (le p) (w.s (p.1 PUnit.unit, p.2))⟩
  have hu : ∀ (Z : Scheme.{0}) (f : Z ⟶ Y) (z : Z) (j : (M.pull q).ι) (i : (L.pull c).ι), f z ∈ (M.pull q).U j →
      f z ∈ (L.pull c).U i → Geo.Tor.gw u f z j i = Geo.Tor.gw w f z (j PUnit.unit) i := fun Z f z j i hj hi =>
    gm_res f z (le (fun _ => j, i)) ⟨(mem_pull (F := 𝟙 Y)).2 hj, hi⟩ _
  refine ⟨u, (isGen_iff u).2 fun Z f z j j' i i' hj hj' hi hi' => ?_,
    fun Z f z j i hj hi => hu Z f z _ _ (mem_pull.2 hj) (mem_pull.2 hi)⟩
  rw [hu Z f z j i hj hi, hu Z f z j' i' hj' hi', Category.comp_id, gm_pull_g M q f z j j' hj hj']
  exact (isGen_iff w).1 hw Z f z _ _ i i' (mem_pull.1 hj) (mem_pull.1 hj') hi hi'
end GlobalTheory.GenericIso

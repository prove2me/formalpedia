-- Prove2me | solution 1 for LateralTheory.E.D2.goal_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:43:34.020882+00:00
-- url     : https://prove2.me/submissions/e1992e67-68cb-45fd-993c-6a76833caf35

import Definitions.hex_d2.hex_04.Def_Development_EtaleCohomology_EtaleSheaves_EtaleChapterDTwo
import Definitions.hex_c5.hex_13.Def_Development_EtaleCohomology_EtaleSheaves_InstCommRingR
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.D2
namespace LateralTheory.E.D2
theorem _root_.solution (hR : LeafRing) (hC : LeafChern) (hN : LeafNat) (hW : LeafWhitney) (hL : LeafLine) (hS : LeafNewton) :
    LateralTheory.E.EtaleChapterDTwo := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hD q _ k hk
  classical
  obtain ⟨P⟩ := hR q
  have hE := fun {E : Spc} (h : Inv q E) {N : ℕ} (V : E ⟶ ofCat (glCat N)) => hC hD q P h V
  choose c hc hu using @hE
  refine ⟨fun {E N} V => if h : Inv q E then P.π h k (newton (fun j => P.ι h j (c h V j)) k) else 0, ?_, ?_, ?_⟩
  · intro E E' N f V h'
    have h := inv_of f h'
    simp only [dif_pos h, dif_pos h']
    rw [← hu h (f ≫ V) _ (hN q P f h h' V _ (hc h' V)), ← P.π_map f h h', hS.1 _ _ _ _ (hc h' V).1]
    simp only [P.map_ι]
  · intro E a b V W h
    simp only [dif_pos h]
    obtain ⟨e, he, hk⟩ := hW q P h V W _ _ (hc h V) (hc h W)
    rw [← hu h _ e he, hS.2.1 _ (fun j => P.ι h j (c h V j)) (fun j => P.ι h j (c h W j)) _ (hc h V).1 (hc h W).1 hk, map_add]
  · intro E L h
    simp only [dif_pos h]
    rw [hS.2.2 _ _ _ (hc h L).1 (hL q P h L _ (hc h L)) (fun j hj => by rw [(hc h L).2.1 j hj, map_zero]) k hk,
      ← P.ι_cpow, P.π_ι]
end LateralTheory.E.D2

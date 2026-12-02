-- Prove2me | solution 1 for LateralTheory.E.PointwisePf.Pointwise_of_pushColim
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T16:17:23.516151+00:00
-- url     : https://prove2.me/submissions/0661eda6-fd05-4a24-a2c0-c4392a75c7d7

import Definitions.hex_2c.hex_04.Def_Development_EtaleCohomology_EtaleSheaves_CokernelKilling_KillCokOf
import Definitions.hex_3b.hex_ad.Def_Development_EtaleCohomology_EtaleSheaves_PointwisePf
import Theorems.hex_38.hex_0a.Thm_LateralTheory_E_PointwisePf_pc
import Theorems.hex_da.hex_4d.Thm_LateralTheory_E_PointwisePf_unit_of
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
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E3Cut
open LateralTheory LateralTheory.E LateralTheory.E.PointwisePf
namespace LateralTheory.E.PointwisePf
theorem _root_.solution (hPC : PushColim) : LateralTheory.E.KillCokPf.Pointwise := by
  intro hB1 q _ i A Y φ hq D d O o hIE hBC Y' w φ' hpo m y Q hQ
  obtain ⟨J, _, _, F, t, s, hs, ht⟩ := hIE
  have ho : ∀ j, t.app j ≫ s.app j = o := fun j => (ht j).2
  obtain ⟨G, c, hc, u, ψ, u'', φ'', hpj, hu, hψ, hcu, hcψ, hpo''⟩ := hPC φ' o F t s hs ho
  have hRE : RE q i φ'' := hBC _ (w ≫ u'') φ'' (hpo.paste_vert hpo'')
  obtain ⟨z, hz⟩ := (hRE m).2 (pull _ (sch.map (Spec.map u'')) (tw q i) m y)
  obtain ⟨j, zj, hzj⟩ := (hB1 q F (Cocone.mk O s) hs m i).1 z (unit_of (d ≫ o) q hq)
  change pull _ (sch.map (Spec.map (s.app j))) (tw q i) m zj = z at hzj
  let x : H (ZMod q) (sch.obj (Spec (G.obj j))) (tw q i) m :=
    pull _ (sch.map (Spec.map (u j))) (tw q i) m y - pull _ (sch.map (Spec.map (ψ j))) (tw q i) m zj
  have hx0 : pull _ (sch.map (Spec.map (c.ι.app j))) (tw q i) m x = 0 := by
    simp only [x, map_sub, pc, hcu, hcψ, ← hz, ← hzj]
    exact sub_self _
  obtain ⟨k, f, hk⟩ := (hB1 q G c hc m i).2 j x (unit_of (d ≫ t.app j ≫ ψ j) q hq) hx0
  change pull _ (sch.map (Spec.map (G.map f))) (tw q i) m x = 0 at hk
  refine ⟨F.obj k, t.app k, Q.comap (s.app k).hom, (ht k).1, Ideal.comap_isPrime _ _, ?_, G.obj k, u k, ψ k, hpj k,
    pull _ (sch.map (Spec.map (F.map f))) (tw q i) m zj, ?_⟩
  · rw [Ideal.comap_comap, ← ho k]; rfl
  · simp only [x, map_sub, pc, hu, hψ, sub_eq_zero] at hk
    rw [pc, hk]
end LateralTheory.E.PointwisePf

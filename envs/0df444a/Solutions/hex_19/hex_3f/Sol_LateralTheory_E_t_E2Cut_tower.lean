-- Prove2me | solution 1 for LateralTheory.E.t_E2Cut.tower
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:04:34.596303+00:00
-- url     : https://prove2.me/submissions/ea417419-0642-445a-967b-9891d0099378

import Definitions.hex_f7.hex_ab.Def_Development_EtaleCohomology_EtaleSheaves_EtaleChapterETwo
import Definitions.hex_92.hex_77.Def_Development_EtaleCohomology_EtaleSheaves_LineHigh
import Theorems.hex_a2.hex_e2.Thm_LateralTheory_E_t_E2Cut_IsLine_bc
import Theorems.hex_95.hex_8a.Thm_LateralTheory_E_t_E2Cut_IL_bc
import Theorems.hex_13.hex_e9.Thm_LateralTheory_E_t_E2Cut_IL_pre
import Theorems.hex_37.hex_37.Thm_LateralTheory_E_t_E2Cut_IL_cancel
import Theorems.hex_be.hex_e6.Thm_LateralTheory_E_t_E2Cut_IL_qc
import Theorems.hex_e2.hex_a3.Thm_LateralTheory_E_t_E2Cut_IT_qc
import Theorems.hex_da.hex_05.Thm_LateralTheory_E_t_E2Cut_IT_pre
import Theorems.hex_5b.hex_95.Thm_LateralTheory_E_t_E2Cut_IT_bc
import Theorems.hex_bc.hex_d2.Thm_LateralTheory_E_t_E2Cut_reduce
import Theorems.hex_ba.hex_4a.Thm_LateralTheory_E_t_E2Cut_line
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
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.t_E2Cut
namespace LateralTheory.E.t_E2Cut
theorem _root_.solution (H : Hyp) (hD : Desc) (hC : Cover) (h0 : HZero) (hA : AICAcyc) (l0 : LineZero) (l1 : LineOne) (l2 : LineHigh)
    (hI : IntPB) (hSt : Stein) (hF : Fib)
    (q : ℕ) (i : ℤ) (A : Type) [CommRing A] [IsLocalRing A] (hS : SH A) (hq : IsUnit (q : A))
    {X : Scheme.{0}} (p : X ⟶ Spec (CommRingCat.of A)) (hp : IT p) :
    ∀ {W : Scheme.{0}} (v : W ⟶ X), IsIntegralHom v → PB q i (v ≫ p) := by
  induction hp with
  | int p hp => exact fun v hv => hI H q i A hS hq _ inferInstance
  | step c k p hk hc e ih =>
    intro W v hv
    subst e
    obtain ⟨_, _⟩ := hc.qc
    obtain ⟨_, _⟩ := hk.qc
    refine reduce H hD hC q i A hq _ fun Z h hh hZ => ?_
    obtain ⟨T, c', k', hT, hd, hk', e⟩ := hSt ((h ≫ v) ≫ c) hZ
    have hl : IL c' := IL.cancel hk' (e ▸ hc.pre (h ≫ v) inferInstance)
    obtain ⟨_, _⟩ := hl.qc
    have e' : h ≫ v ≫ c ≫ k = c' ≫ k' ≫ k := by rw [← Category.assoc c', e]; simp
    rw [e']
    exact (hF H q i A hq c' (k' ≫ k) hZ hT fun B _ _ hB hqB t =>
      line H hD hC h0 hA l0 l1 l2 q i B hB hqB _ (hl.bc (IsPullback.of_hasPullback c' t))).2 (ih k' hk')
end LateralTheory.E.t_E2Cut

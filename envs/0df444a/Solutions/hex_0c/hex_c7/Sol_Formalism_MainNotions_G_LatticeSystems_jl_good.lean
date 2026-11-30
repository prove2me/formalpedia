-- Prove2me | solution 1 for Formalism.MainNotions.G.LatticeSystems.jl_good
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:14:11.770527+00:00
-- url     : https://prove2.me/submissions/bc644957-6b71-4cfd-8f39-515748108560

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Theorems.hex_53.hex_5f.Thm_Formalism_MainNotions_G_LatticeSystems_jl_emb_smul
import Theorems.hex_83.hex_47.Thm_Formalism_MainNotions_G_LatticeSystems_jl_mem_tenV
import Theorems.hex_4e.hex_e9.Thm_Formalism_MainNotions_G_LatticeSystems_jl_upd_self
import Theorems.hex_f0.hex_f2.Thm_Formalism_MainNotions_G_LatticeSystems_jl_upd_ne
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.LatticeSystems
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.G0
open Pointwise
variable {p : ℕ}
namespace Formalism.MainNotions.G.LatticeSystems
theorem _root_.solution (G : GAtP p) (t : Fin G.P.nV → ℕ) (B : Finset (Fin G.P.nV)) (Dd cStar : ℕ)
    (hc : 4 * (Dd + 1) ≤ cStar) (hD : JDelta G) (hS1 : JStep1 G t B (Dd + 1)) (v : Fin G.P.nV) (hv : v ∈ B)
    (i : G.comp) (L : G.P.Tup) (hL : G.P.IsLatTup L) (K : ℕ) (src : Fin K → Lat G v) (F : Fin K → Pol G v)
    (h1 : ∀ k, IsEdge p (G.P.n' v) G.P.r ⟨src k, L v⟩)
    (h2 : ∀ k, F k ∈ piLattice₂ G v (t v) Slot.ball (src k))
    (h3 : ∀ k (L' : Lat G v), IsEdge p (G.P.n' v) G.P.r ⟨src k, L'⟩ → L' ≠ L v →
      ((p : G.Kf) ^ G.P.ArV v) • F k ∈ sc G (G.P.w ^ cStar) (piLattice₂ G v (t v) Slot.dual L'))
    (f : ∀ u, Pol G u) (hf : ∀ u, u ≠ v → f u ∈ piLattice₂ G u (t u) (vertexLabel B u) (L u))
    (z : Pol G v) (hz : z ∈ Submodule.span G.O (Set.range fun k => ((p : G.Kf) ^ G.P.ArV v) • F k)) :
    delta G i L (G.P.vEmb v z * ∏ u ∈ Finset.univ \ {v}, G.P.vEmb u (f u)) ∈
      JBof G t B ⊔ sc G ((p : G.O) ^ (Dd + 1)) (MBof G t B) := by
  have dadd := hD.1
  have dsmul := hD.2.1
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨k, rfl⟩ := hz
    have e1 : G.P.vEmb v (((p : G.Kf) ^ G.P.ArV v) • F k) * ∏ u ∈ Finset.univ \ {v}, G.P.vEmb u (f u) =
        ((p : G.Kf) ^ G.P.ArV v) • (G.P.vEmb v (F k) * ∏ u ∈ Finset.univ \ {v}, G.P.vEmb u (f u)) := by
      rw [map_smul, smul_mul_assoc]
    rw [e1]
    refine hS1 v hv i L hL (src k) (h1 k) _ ?_ ?_
    · refine jl_mem_tenV G v (fun u => piLattice₂ G u (t u) (Function.update (vertexLabel B) v Slot.ball u)
        (upd G L v (src k) u)) f (F k) ?_ ?_
      · simp only [Function.update_self, jl_upd_self]
        exact h2 k
      · intro u hu
        simp only [Function.update_of_ne hu, jl_upd_ne G L v _ u hu]
        exact hf u hu
    · intro L' he hne
      obtain ⟨y, hy, hyE⟩ := h3 k L' he hne
      have hyE' : G.P.w ^ cStar • y = ((p : G.Kf) ^ G.P.ArV v) • F k := hyE
      refine ⟨G.P.w ^ (cStar - 2 * (Dd + 1)) •
        (G.P.vEmb v y * ∏ u ∈ Finset.univ \ {v}, G.P.vEmb u (f u)), ?_, ?_⟩
      · apply Submodule.smul_mem
        refine jl_mem_tenV G v (fun u => piLattice₂ G u (t u) (vertexLabel B u) (upd G L v L' u)) f y ?_ ?_
        · have hs : vertexLabel B v = Slot.dual := by simp [vertexLabel, hv]
          simp only [jl_upd_self, hs]
          exact hy
        · intro u hu
          simp only [jl_upd_ne G L v _ u hu]
          exact hf u hu
      · show (p : G.O) ^ (Dd + 1) • (G.P.w ^ (cStar - 2 * (Dd + 1)) •
          (G.P.vEmb v y * ∏ u ∈ Finset.univ \ {v}, G.P.vEmb u (f u))) = _
        rw [← e1, ← hyE', jl_emb_smul, smul_mul_assoc, smul_smul, ← (G.P.setting v).w_sq, ← pow_mul,
          ← pow_add]
        congr 2
        omega
  | zero =>
    rw [map_zero, zero_mul, jl_delta_zero G hD]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    rw [map_add, add_mul, dadd]
    exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    rw [jl_emb_smul, smul_mul_assoc, dsmul]
    exact Submodule.smul_mem _ c hx
end Formalism.MainNotions.G.LatticeSystems

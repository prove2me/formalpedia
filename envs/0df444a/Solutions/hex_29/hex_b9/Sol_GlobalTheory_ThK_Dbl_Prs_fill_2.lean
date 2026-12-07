-- Prove2me | solution 2 for GlobalTheory.ThK.Dbl.Prs.fill
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:28:50.267691+00:00
-- url     : https://prove2.me/submissions/9bf25997-b5d0-4d78-9312-21bff4196af7

import Definitions.hex_d7.hex_2d.Def_Development_WeilBound_ThetaLifts_LatticeBasics_PairsL
import Definitions.hex_64.hex_4b.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_PlaneRemovalConfiguration
import Definitions.hex_5d.hex_bc.Def_Development_WeilBound_ThetaLifts_LatticeBasics_PairsB
import Theorems.hex_d1.hex_02.Thm_GlobalTheory_ThK_Dbl_Prs_rank_pi
import Theorems.hex_6d.hex_b0.Thm_GlobalTheory_ThK_Dbl_Prs_irr_inf
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_72.hex_44.Thm_GlobalTheory_AdelicU_IsModerate_add
import Theorems.hex_29.hex_10.Thm_GlobalTheory_AdelicU_ModerateGrowth_add
import Theorems.hex_09.hex_86.Thm_GlobalTheory_Doubling_HasIwasawa_fin
import Theorems.hex_a8.hex_5e.Thm_GlobalTheory_LFun_Bounded_add
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_ed.hex_4f.Thm_GlobalTheory_SplitHecke_IntM_add
import Theorems.hex_b9.hex_fc.Thm_GlobalTheory_ThK_Dbl_Dens_exists_tmul_mem
import Theorems.hex_68.hex_68.Thm_GlobalTheory_ThK_Dbl_Prs_cl_fin
import Theorems.hex_a8.hex_b4.Thm_GlobalTheory_ThK_Dbl_Prs_cl_inf
import Theorems.hex_95.hex_1f.Thm_GlobalTheory_ThK_Dbl_Prs_fin_ops
import Theorems.hex_e6.hex_ad.Thm_GlobalTheory_ThK_Dbl_Prs_inf_ops
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl
open scoped TensorProduct Classical
open NumberField IsDedekindDomain Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Matrix
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl.Dens
open PositivityTheory.ThKF (ArchOp PureAct)
open PositivityTheory.ThK (LocRepEx)
open GlobalTheory.ThK.Dbl.Prs
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {a a' : ℕ}
  {B : Base F E} {R : RealMaps F a a'} {Rf : FinMaps F a a'} {G : Geo σ a a'} {X : Chars F E} {om : Rep σ G.V G.W}
  {om' : Rep σ G.V' G.W}
namespace GlobalTheory.ThK.Dbl.Prs
theorem _root_.solution (hL : LocRepEx) (hP : PureAct) (hO : ArchOp) (hF : PolFin) (hm : IsMatched B G X om om' R Rf) (hp : G.p = 0) (hq : G.q = 0) (T : Finset (Pl F))
    (N : Submodule ℂ (Fn F a (a + a'))) (hN : ∀ h, ∀ Φ ∈ N, om (1, h) Φ ∈ N) {Φ₀ ξ₀} (h0 : Φ₀ ∈ N)
    (c0 : (Φ₀, ξ₀) ∈ Cl B G.M R.p Rf.p T) (n0 : ξ₀ ≠ 0) (ξ) : ∃ Φ ∈ N, (Φ, ξ) ∈ Cl B G.M R.p Rf.p T := by
  let S : Submodule ℂ (PiT R Rf T) := (Cl B G.M R.p Rf.p T ⊓ N.prod ⊤).map (LinearMap.snd _ _ _)
  have mS : ∀ η, η ∈ S ↔ ∃ Φ ∈ N, (Φ, η) ∈ Cl B G.M R.p Rf.p T := fun η =>
    ⟨by rintro ⟨z, ⟨h1, h2, -⟩, rfl⟩; exact ⟨z.1, h2, h1⟩, fun ⟨Φ, h1, h2⟩ => ⟨(Φ, η), ⟨h2, h1, trivial⟩, rfl⟩⟩
  obtain ⟨a₀, ha₀, hy⟩ := exists_tmul_mem (A := R.Pi) (X := fun v : T => Rf.Pi v)
    (fun v => {Op | ∃ h, ∀ φ ∈ SB _, ∃ φ₁ ∈ SB _, Acts (evFin F v) (om (1, h)) φ φ₁ ∧ Op (Rf.p v φ) = Rf.p v φ₁})
    (fun v => rank_pi hm v) (fun v => hm.fin.nontriv v)
    (fun v P hs => hm.fin.irred v P fun h hh φ hφ φ₁ h₁ hact hφP => by
      obtain ⟨Op, o1, o2, -⟩ := fin_ops hL hm hh
      rw [← o2 φ hφ φ₁ h₁ hact]
      exact hs Op ⟨h, o1⟩ _ hφP) S
    (by
      rintro v Op ⟨h, o⟩ η hη
      obtain ⟨Φ, h1, h2⟩ := (mS η).1 hη
      exact (mS _).2 ⟨_, hN h Φ h1, cl_fin hP hm.triple.geo.hM v _ Op o h2⟩) ξ₀ ((mS _).2 ⟨_, h0, c0⟩) n0
  let Ni : Submodule ℂ R.Pi := ⨅ y, S.comap ((TensorProduct.mk ℂ R.Pi _).flip y)
  have mN : ∀ u, u ∈ Ni ↔ ∀ y, u ⊗ₜ[ℂ] y ∈ S := fun u => Submodule.mem_iInf _
  rcases irr_inf hO hF hm hp hq Ni (fun k hk f hf f₁ hact hmem => (mN _).2 fun y => by
    obtain ⟨Op, o1, o2, -⟩ := inf_ops hO hm hk
    obtain ⟨Φ, h1, h2⟩ := (mS _).1 ((mN _).1 hmem y)
    have := cl_inf hm.triple.geo.hM _ Op o1 h2
    rw [LinearMap.rTensor_tmul, o2 f hf f₁ hact] at this
    exact (mS _).2 ⟨_, hN k Φ h1, this⟩) with hb | ht
  · exact absurd ((Submodule.mem_bot ℂ).1 (hb ▸ (mN _).2 hy)) ha₀
  · refine (mS ξ).1 ?_
    induction ξ using TensorProduct.induction_on with
    | zero => exact zero_mem _
    | add x y hx hy => exact add_mem hx hy
    | tmul u y => exact (mN u).1 (ht ▸ Submodule.mem_top) y
end GlobalTheory.ThK.Dbl.Prs

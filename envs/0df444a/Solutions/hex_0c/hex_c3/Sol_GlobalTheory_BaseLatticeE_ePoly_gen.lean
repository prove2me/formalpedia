-- Prove2me | solution 1 for GlobalTheory.BaseLatticeE.ePoly_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:56:31.851142+00:00
-- url     : https://prove2.me/submissions/dc58078b-bd3f-4d85-bf98-7066f6d908c9

import Mathlib
import Definitions.hex_2c.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_JSmul
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_96.hex_69.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AevalApplyComm
import Definitions.hex_3e.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EPolyBase
import Theorems.hex_51.hex_a7.Thm_GlobalTheory_BaseLatticeE_exists_c
import Theorems.hex_d6.hex_f1.Thm_GlobalTheory_BaseLatticeE_card_Del
import Theorems.hex_4b.hex_75.Thm_GlobalTheory_BaseLatticeE_aeval_red
import Theorems.hex_8c.hex_d6.Thm_GlobalTheory_BaseLatticeE_red_smul
import Theorems.hex_d7.hex_41.Thm_P2M_GlobalTheory_BaseLatticeE_red___d22e9b7c88f1
import Theorems.hex_8b.hex_0a.Thm_GlobalTheory_BaseLatticeE_red_div
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b9.hex_51.Thm_GlobalTheory_PhiGam_mem_sh_iff_exists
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
open GlobalTheory GlobalTheory.BaseLatticeE
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps GlobalTheory.Present Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped LaurentSeries PowerSeries
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n₀ : ℕ}
    (W : LocWach PD LL O v n₀) {k : Type} [Field k] [Algebra O k]
variable {W} {l n : ℕ} {R : RingPG k l} {F : DFun R n G} {ι : k⸨X⸩ →ₐ[k] k⸨X⸩} {τ : ZMod n → ZMod n₀}
  {γ : W.Gam} (p : Pres W F ι τ γ) (T : LocLat G Qp LL O) (A : Ob k G) (q : ↥T.L.T →ₗ[O] (Fin A.m → k))
  (i : ZMod n)
variable {T A q}
namespace GlobalTheory.BaseLatticeE
theorem _root_.solution [CharP k l] (hp : PD.p = l) (hl : 2 ≤ l) (hq : Onto T A q)
    (h1 : ∃ u : (k⟦X⟧)ˣ, ι (vv k) = ((u : k⟦X⟧) : k⸨X⸩) * vv k ^ (l - 1))
    (hγ : (W.χΓ γ : O) = 1 + (PD.p : O)) (hS : WachUse.SenOp W) (U : ZMod n₀ → Multiset ℤ)
    (hU : CrysWith PD W.emb T.ρ U) (N : Submodule k⟦X⟧ (Vc k A.m))
    (hN : ∀ y, y ∈ N ↔ ∃ x : ↥(DΔ W T), (x : W.DD T) ∈ W.N T ∧ p.j T A q i x = y) (s : ℕ)
    (hs : ∀ u ∈ U (τ i), ∀ a : ℕ, a < s → (l : ℤ) ∣ (a : ℤ) - u → (a : ℤ) = u) :
    EPoly ((F.D A).γ i) N s := by
  classical
  have hk : (PD.p : k) = 0 := by rw [hp]; exact CharP.cast_eq_zero k l
  have hc := card_Del W hl hk ι h1 p.ι_v
  obtain ⟨c, hc1, hc2⟩ := exists_c (PD := PD) (LL := LL) hk (W.χΓ γ) hγ
  obtain ⟨ν, hν, hmid, -⟩ := hS T U hU γ hγ c hc1
  set I := ((Finset.range s) ×ˢ (U (τ i)).toFinset).image (fun p => (p.1 : ℤ) - p.2) with hI
  have key : ∀ y : ↥(W.NΔ T), Polynomial.aeval (nab ((F.D A).γ i))
      (∏ m ∈ I, (Polynomial.X + Polynomial.C (m : k))) (red p T A q i y) ∈ sh s N := by
    intro y
    obtain ⟨z, hz, h⟩ := hmid (τ i) s y
    obtain ⟨z', hz'⟩ := red_div p i hq hk hc s _ z hz h
    rw [aeval_red (red p T A q i) (red_smul p i hq) ν _ (red_ν p i hq ν hν), Polynomial.map_prod] at hz'
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, hc2, map_neg, sub_neg_eq_add] at hz'
    exact mem_sh_iff_exists.2 ⟨_, (hN _).2 ⟨⟨z', z'.2.2⟩, z'.2.1, rfl⟩, hz'.symm⟩
  refine ⟨∏ m ∈ I.erase 0, (Polynomial.X + Polynomial.C (m : k)), ?_, fun x hx => ?_⟩
  · rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]
    intro m hm h0
    obtain ⟨hm0, hm⟩ := Finset.mem_erase.1 hm
    obtain ⟨⟨a, u⟩, hau, rfl⟩ := Finset.mem_image.1 hm
    obtain ⟨ha, hu⟩ := Finset.mem_product.1 hau
    rw [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, zero_add, CharP.intCast_eq_zero_iff k l] at h0
    exact hm0 (sub_eq_zero.2 (hs u (Multiset.mem_toFinset.1 hu) a (Finset.mem_range.1 ha) h0))
  · obtain ⟨x, hx1, rfl⟩ := (hN x).1 hx
    let y : ↥(W.NΔ T) := ⟨x, hx1, x.2⟩
    have hy : p.j T A q i x = red p T A q i y := rfl
    rw [hy]
    by_cases h0 : (0 : ℤ) ∈ I
    · have := key y
      rw [← Finset.mul_prod_erase I _ h0, map_mul, Module.End.mul_apply] at this
      simpa using this
    · have := key (ν y)
      rw [red_ν p i hq ν hν] at this
      rw [Finset.erase_eq_of_notMem h0]
      have h2 : ∀ (f : Polynomial k) (μ : Module.End k (Vc k A.m)) w,
          μ (Polynomial.aeval μ f w) = Polynomial.aeval μ f (μ w) := fun f μ w => by
        have := congrArg (fun g => Polynomial.aeval μ g w) (mul_comm Polynomial.X f)
        simpa using this
      rw [h2]; exact this
end GlobalTheory.BaseLatticeE

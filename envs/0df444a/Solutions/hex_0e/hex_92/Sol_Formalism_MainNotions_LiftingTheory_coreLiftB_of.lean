-- Prove2me | solution 1 for Formalism.MainNotions.LiftingTheory.coreLiftB_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T09:53:35.94639+00:00
-- url     : https://prove2.me/submissions/66abe494-6050-411d-80ed-c13f0e7b72c1

import Mathlib
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Theorems.hex_c3.hex_e2.Thm_Formalism_MainNotions_LiftingTheory_liftb_mem_H1fT
import Theorems.hex_79.hex_40.Thm_Formalism_MainNotions_LiftingTheory_liftb_LiftF_of
import Theorems.hex_ea.hex_ad.Thm_Formalism_MainNotions_LiftingTheory_liftb_res_nat
import Theorems.hex_e0.hex_cd.Thm_Formalism_MainNotions_LiftingTheory_liftb_res_inj
import Theorems.hex_a0.hex_20.Thm_Formalism_MainNotions_LiftingTheory_liftb_res_surj
import Theorems.hex_da.hex_3b.Thm_Formalism_MainNotions_LiftingTheory_liftb_ns
import Theorems.hex_54.hex_fb.Thm_Formalism_MainNotions_LiftingTheory_liftb_neZero
import Theorems.hex_ea.hex_e8.Thm_Formalism_MainNotions_LiftingTheory_liftb_mx_eq
import Theorems.hex_1c.hex_63.Thm_Formalism_MainNotions_LiftingTheory_liftb_jl
import Theorems.hex_f2.hex_a6.Thm_Formalism_MainNotions_LiftingTheory_liftb_good_of
import Theorems.hex_61.hex_4f.Thm_Formalism_MainNotions_LiftingTheory_liftb_kills_all
import Theorems.hex_8e.hex_2c.Thm_Formalism_MainNotions_LiftingTheory_liftb_lifts
import Theorems.hex_59.hex_47.Thm_Formalism_MainNotions_LiftingTheory_liftb_mem_jumpSet
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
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
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply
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
open Formalism Formalism.MainNotions Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {ℓ : ℕ} [Fact ℓ.Prime] [Algebra ℤ_[ℓ] O]
attribute [local instance] liftb_modZ
attribute [local instance] liftb_towZO liftb_towZA
namespace Formalism.MainNotions.LiftingTheory
theorem _root_.solution (W : LocWach PD LL O v n) (hp : PD.p = ℓ) (u : ℤ_[ℓ]ˣ)
    (hu : algebraMap ℤ_[ℓ] O (u : ℤ_[ℓ]) = ((W.χΓ W.gam : Oˣ) : O))
    (hv : PadicInt.valuation ((u : ℤ_[ℓ]) - 1) = W.s)
    (Pt : ZMod n → LL → (K →ₐ[Qp] LL) → Prop)
    (h2 : Formalism.MainNotions.DeltaInvariantLattices.P2W W) (h5 : Formalism.MainNotions.DeltaInvariantLattices.P5W W) (h6 : Formalism.MainNotions.DeltaInvariantLattices.WachSaturationExactness W)
    (hcons : Formalism.MainNotions.DeltaInvariantLattices.GammaSemisimpleQuotient W) (h2b : Formalism.MainNotions.DeltaInvariantLattices.HerrComplexSecondProperty W) (h2c : Formalism.MainNotions.DeltaInvariantLattices.HerrComplexThirdProperty W)
    (h2d : Formalism.MainNotions.DeltaInvariantLattices.HerrComplexFourthProperty W) (hExtC : coreExt W) (hNat : W.ClNat)
    (hJmp : Formalism.MainNotions.CrystallineLiftingBounds.coreJumps PD LL O) (hWB : coreWB W)
    (hKer : liftb_HKer W) (hExact : liftb_HExact W) (hStr : liftb_HStr W) (hExt : liftb_HExt W)
    (hOne : liftb_HOne W) : coreLiftB W := by
  have := liftb_neZero W
  intro hB T₁ T₂ F Mi hi hS hJ1
  obtain ⟨c1, c2, hOnto⟩ := hS
  obtain ⟨T₀, ι, hses, c0⟩ := hKer T₁ T₂ F ⟨c1, c2, hOnto⟩
  have hJ := hJmp T₀ T₁ T₂ ι F hses c0 c1 c2
  have hJ0 : JumpsLet W T₀ Mi hi := fun i τ hτ a ha => hJ1 i τ hτ a ((hJ τ a).2 (Or.inl ha))
  have hJ2 : JumpsLet W T₂ Mi hi := fun i τ hτ a ha => hJ1 i τ hτ a ((hJ τ a).2 (Or.inr ha))
  have hc0 := h2c T₀ Mi hi c0 (liftb_jl W T₀ Mi hi hJ0)
  have hc1 := h2c T₁ Mi hi c1 (liftb_jl W T₁ Mi hi hJ1)
  have hd := h2d T₀ T₁ T₂ ι F Mi hi c0 c1 c2 (liftb_jl W T₁ Mi hi hJ1)
  rw [liftb_mx_eq] at hc0 hc1 hd
  have hQ := hc0.1
  have g₀ := liftb_good_of W T₀ c0 Mi hi (h2 T₀ c0) (h5 T₀ Mi hi c0 (liftb_jl W T₀ Mi hi hJ0)) hQ
  have g₁ := liftb_good_of W T₁ c1 Mi hi (h2 T₁ c1) (h5 T₁ Mi hi c1 (liftb_jl W T₁ Mi hi hJ1)) hQ
  have g₂ := liftb_good_of W T₂ c2 Mi hi (h2 T₂ c2) (h5 T₂ Mi hi c2 (liftb_jl W T₂ Mi hi hJ2)) hQ
  have hE := hExact T₀ T₁ T₂ ι F hses
  have hsat := (h6.2.2 T₀ T₁ T₂ ι F c0 c1 c2 hses).2.2.2.1
  have hCK : ∀ y ∈ W.N T₂, ∃ x ∈ W.N T₁,
      W.map F x = (PD.p ^ (eWB PD.p W.s (Hmax n Mi hi)) : ℕ) • y := by
    intro y hy
    obtain ⟨x, hx, hxe⟩ := liftb_kills_all W F _ (hWB hB T₁ T₂ F Mi hi ⟨c1, c2, hOnto⟩ hJ1) y hy
    exact ⟨x, hx, by rw [hxe, lp, liftb_ns]⟩
  have hL := liftb_lifts W hp u hu hv ι F (Mmax n Mi) g₀ g₁ g₂ hE hsat
    (eWB PD.p W.s (Hmax n Mi hi)) (jumpSet W T₁ (Mmax n Mi) (Mmax n hi)) hQ hses hd hCK
    (by
      rintro a ⟨τ, ha⟩
      exact liftb_mem_jumpSet W T₁ Mi hi hJ1 a τ ((hJ τ a).2 (Or.inl ha)))
    (fun hM => (hcons T₀ c0) _ hM) (hStr T₀ c0).1 (hStr T₀ c0).2 (h6.1 T₀ c0)
  apply liftb_LiftF_of PD F
  intro κ hκ
  obtain ⟨c, hc, hcf, rfl⟩ := (liftb_mem_H1fT PD T₂ κ).1 hκ
  obtain ⟨Tp, ι', π', cp, hext⟩ := hExt T₂ c c2 hcf
  obtain ⟨cone, hone0, e, he, hspan, hφe, hγe⟩ := hOne
  have hJp' := hJmp T₂ Tp W.one ι' π' hext.1 c2 cp cone
  have hJp : JumpsLet W Tp Mi hi := by
    intro i τ hτ a ha
    rcases (hJp' τ a).1 ha with h | h
    · exact hJ2 i τ hτ a h
    · rw [hone0 τ a h]
      exact ⟨by simp, by simp⟩
  have hImg : InImgA W π' (eWB PD.p W.s (Hmax n Mi hi)) := by
    obtain ⟨x, hx, hxe⟩ := liftb_kills_all W π' _
      (hWB hB Tp W.one π' Mi hi ⟨cp, cone, hext.1.2.2.1⟩ hJp) e he
    exact ⟨e, he, hspan, hφe, hγe, x, hx, by rw [hxe, lp, liftb_ns, liftb_ns]⟩
  obtain ⟨y, z, h, hy, hz, hcl⟩ := hExtC T₂ Tp ι' π' Mi hi c2 cp hJ2 c hc hext _ hImg
  obtain ⟨y₁, z₁, hy₁, ⟨m₁, hm₁, hz₁⟩, h₁, e1, e2⟩ := hL y z hy hz h
  have hf₁ := (hc1.2 y₁ z₁ hy₁ ⟨m₁, hm₁, hz₁.symm⟩ h₁).1
  obtain ⟨κ₁, hκ₁⟩ := liftb_res_surj W.GKs hB.1 T₁ (W.cl T₁ ⟨(y₁, z₁), h₁⟩)
  refine ⟨κ₁, (h2b T₁ c1 κ₁).2 (by rw [hκ₁]; exact hf₁), ?_⟩
  apply liftb_res_inj W.GKs hB.1 T₂
  rw [← liftb_res_nat, hκ₁]
  have hN := hNat F ⟨(y₁, z₁), h₁⟩
    ((PD.p ^ (eWB PD.p W.s (Hmax n Mi hi) + Formalism.LIFT.eU PD.p (Mmax n Mi) W.s
      (JSet (jumpSet W T₁ (Mmax n Mi) (Mmax n hi)) (Mmax n Mi))) : ℕ) •
        (⟨(y, z), h⟩ : ↥(W.divisibleCocycles T₂)))
    (by
      rw [e1, e2]
      rfl)
  refine Eq.trans hN ?_
  refine Eq.trans (map_nsmul (W.cl T₂) _ _) ?_
  refine Eq.trans (congrArg _ hcl) ?_
  rw [map_smul, ← liftb_ns (R := O), smul_smul, ← pow_add]
  congr 2
  simp only [ePB]
  ring
end Formalism.MainNotions.LiftingTheory

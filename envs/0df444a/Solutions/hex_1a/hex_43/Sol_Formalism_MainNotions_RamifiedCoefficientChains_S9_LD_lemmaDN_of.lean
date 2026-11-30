-- Prove2me | solution 1 for Formalism.MainNotions.RamifiedCoefficientChains.S9.LD.lemmaDN_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:36:32.695152+00:00
-- url     : https://prove2.me/submissions/b5633f3a-5f2d-40c7-9f28-f793d013da8f

import Mathlib
import Definitions.hex_25.hex_69.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeBoundsOfThreeParts
import Definitions.hex_87.hex_19.Def_Formalism_SharpRestriction_LevelLetterCocycles_LengthNeTopOfSmul
import Definitions.hex_6a.hex_07.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_LemmaDN0
import Definitions.hex_10.hex_c9.Def_Formalism_SharpRestriction_LevelLetterCocycles_UniformizerMemDeltaInvariants
import Theorems.hex_7d.hex_11.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_LD_qR_pow_mk
import Theorems.hex_83.hex_8b.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_LD_qN_pow_apply
import Theorems.hex_3b.hex_e2.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_LD_qp_pow_eq
import Theorems.hex_81.hex_21.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_LD_geom_mem
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_58.hex_0f.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_DCount_lemmaD_count
import Theorems.hex_a0.hex_a9.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_PChain_trans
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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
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
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9 Formalism.MainNotions.RamifiedCoefficientChains.S9.LD
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9 Formalism.MainNotions.RamifiedCoefficientChains.S9.DCount
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.RamifiedCoefficientChains.S9.LD
theorem _root_.solution [NeZero n] (hπ : W.π₀ ∈ W.AΔ) (hpu : ¬ IsUnit ((PD.p : ℕ) : O))
    (hD : ∀ (d : ℕ) (T₁ T₂ : LocLat G Qp LL O) (F : LatHom T₁.L T₂.L) (b : ZMod n → ℕ) (S η m : ℕ),
      SetCS W d T₁ T₂ F b S η m → ∀ i ∈ evens n d,
        DRData W T₂ hπ i (b i + S) m (2 * ⌊cD PD.p (hpar n b S + η)⌋₊) (finrank LL T₂.V * S)) :
    LemmaDN W := by
  intro d T₁ T₂ F b S η m hS i hi
  obtain ⟨hdom, hdvr, hfrac⟩ := hS.2.2.2.1
  obtain ⟨m', hm', g, k, hfree, hfinite, hnil, ⟨e, he⟩, hsat, hρ⟩ := hD d T₁ T₂ F b S η m hS i hi
  have hl0 : ((PD.p : ℕ) : O) ≠ 0 := by
    intro h0
    have h1 : ((PD.p : ℕ) : LL) = 0 := by
      rw [← map_natCast (algebraMap O LL), h0, map_zero]
    have h2 := W.v_l
    rw [h1, AddValuation.map_zero] at h2
    simp at h2
  have hlm : ((PD.p : ℕ) : O) ∈ IsLocalRing.maximalIdeal O := (IsLocalRing.mem_maximalIdeal _).mpr hpu
  have := hfree
  have := hfinite
  have hcount := lemmaD_count (R := RR W T₂ i (b i + S)) _ hl0 hlm (qR W T₂ hπ i (b i + S)) hnil
    (RRp W T₂ hπ i (b i + S) g) (RRp_stable W T₂ hπ i (b i + S) g) m' k e he _ hsat _ hρ

  have hlfin : Module.length O (O ⧸ Ideal.span {((PD.p : ℕ) : O)}) ≠ ⊤ :=
    Module.length_ne_top_iff.mpr
      (isFiniteLength_quotient_span_singleton O (mem_nonZeroDivisors_of_ne_zero hl0))
  obtain ⟨kO, hkO'⟩ : ∃ kO : ℕ, Module.length O (O ⧸ Ideal.span {((PD.p : ℕ) : O)}) = (kO : ℕ∞) :=
    ⟨_, (ENat.natCast_toNat hlfin).symm⟩

  classical
  let s : Finset (W.DD T₂) := Finset.univ.image (fun j => ((g j : ↥(NDl W T₂ i)) : W.DD T₂))
  refine ⟨s, (Finset.card_image_le).trans (by simpa using hm'), ?_, (finrank LL T₂.V * S + 2 * ⌊cD PD.p (hpar n b S + η)⌋₊ * m') * kO, kO, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    exact (g j).2
  · let Aset : Submodule O ↥(NDl W T₂ i) :=
      ((NDl W T₂ i).map (W.π₀ • (LinearMap.id : W.DD T₂ →ₗ[O] W.DD T₂)) ⊔ QhP W T₂ i (b i + S) ⊔
        Submodule.span O (↑s : Set (W.DD T₂))).comap (NDl W T₂ i).subtype
    change Module.length O (↥(NDl W T₂ i) ⧸ Aset) ≤ _
    have hZ : Zh W T₂ i (b i + S) ≤ LinearMap.ker Aset.mkQ := by
      rw [Submodule.ker_mkQ]
      intro x hx
      exact Submodule.mem_sup_left (Submodule.mem_sup_right hx)
    let f1 := (Zh W T₂ i (b i + S)).liftQ Aset.mkQ hZ
    have hmem_pi : ∀ z : ↥(NDl W T₂ i), ((qN W T₂ hπ i z : ↥(NDl W T₂ i)) : W.DD T₂) -
        ((PD.p : ℕ) : O) • (z : W.DD T₂) = W.π₀ • (z : W.DD T₂) := by
      intro z
      rw [qN_apply, Formalism.MainNotions.LiftingTheory.qp, add_smul, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul,
        add_sub_cancel_right]
    have hle2 : RRp W T₂ hπ i (b i + S) g ⊔
        LinearMap.range (qR W T₂ hπ i (b i + S) - ((PD.p : ℕ) : O) •
          (1 : Module.End O (RR W T₂ i (b i + S)))) ≤ LinearMap.ker f1 := by
      refine sup_le ?_ ?_
      · rw [RRp, Submodule.span_le]
        rintro _ ⟨a, j, rfl⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker, qR_pow_mk]
        show Aset.mkQ _ = 0
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
          Submodule.subtype_apply, qN_pow_apply, qp_pow_eq, add_smul, mul_comm _ W.π₀, mul_smul]
        refine Submodule.add_mem _ (Submodule.mem_sup_right ?_)
          (Submodule.mem_sup_left (Submodule.mem_sup_left ?_))
        · rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
          exact nsmul_mem (Submodule.subset_span (Finset.mem_coe.mpr
            (Finset.mem_image_of_mem _ (Finset.mem_univ j)))) _
        · exact Submodule.mem_map.mpr ⟨_, ndl_smul W T₂ i (geom_mem W hπ a) (g j).2, rfl⟩
      · rintro _ ⟨w, rfl⟩
        induction w using Submodule.Quotient.induction_on with | H z => ?_
        rw [LinearMap.mem_ker]
        have hz : (qR W T₂ hπ i (b i + S) - ((PD.p : ℕ) : O) •
            (1 : Module.End O (RR W T₂ i (b i + S)))) (Submodule.Quotient.mk z) =
            Submodule.Quotient.mk (qN W T₂ hπ i z - ((PD.p : ℕ) : O) • z) := by
          rw [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, Submodule.Quotient.mk_sub,
            Submodule.Quotient.mk_smul]
          rfl
        rw [hz]
        show Aset.mkQ _ = 0
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
          Submodule.subtype_apply, Submodule.coe_sub, Submodule.coe_smul, hmem_pi]
        exact Submodule.mem_sup_left (Submodule.mem_sup_left ⟨z, z.2, rfl⟩)
    let f2 := (RRp W T₂ hπ i (b i + S) g ⊔
        LinearMap.range (qR W T₂ hπ i (b i + S) - ((PD.p : ℕ) : O) •
          (1 : Module.End O (RR W T₂ i (b i + S))))).liftQ f1 hle2
    have hsurj : Function.Surjective f2 := by
      intro y
      induction y using Submodule.Quotient.induction_on with | H x => ?_
      exact ⟨Submodule.Quotient.mk (Submodule.Quotient.mk x), rfl⟩
    calc Module.length O (↥(NDl W T₂ i) ⧸ Aset) ≤ _ := Module.length_le_of_surjective f2 hsurj
      _ ≤ _ := hcount
      _ = _ := by rw [hkO']; push_cast; ring
  · exact hkO'
  · have hl11 : (11 : ℝ) ≤ (PD.p : ℝ) := by exact_mod_cast hS.2.1
    have hcD : 0 ≤ cD PD.p (hpar n b S + η) := by
      unfold cD
      have : (0 : ℝ) < (PD.p : ℝ) - 1 := by linarith
      positivity
    have hfl : (⌊cD PD.p (hpar n b S + η)⌋₊ : ℝ) ≤ cD PD.p (hpar n b S + η) := Nat.floor_le hcD
    have hm : (m' : ℝ) ≤ m := by exact_mod_cast hm'
    unfold lenC
    push_cast
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg kO)
    have : (⌊cD PD.p (hpar n b S + η)⌋₊ : ℝ) * m' ≤ m * cD PD.p (hpar n b S + η) := by
      rw [mul_comm (m : ℝ)]
      exact mul_le_mul hfl hm (Nat.cast_nonneg _) hcD
    linarith
end Formalism.MainNotions.RamifiedCoefficientChains.S9.LD

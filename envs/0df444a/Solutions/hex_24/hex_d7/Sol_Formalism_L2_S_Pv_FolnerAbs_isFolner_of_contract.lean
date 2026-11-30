-- Prove2me | solution 1 for Formalism.L2.S.Pv.FolnerAbs.isFolner_of_contract
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:23:30.401133+00:00
-- url     : https://prove2.me/submissions/a9da5d73-dec2-46a7-8e08-21796272916b

import Mathlib
import Definitions.hex_cd.hex_79.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_EnergyAbs
import Definitions.hex_fb.hex_c0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HaarOn
import Definitions.hex_44.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_FolnerAbs
import Theorems.hex_26.hex_26.Thm_Formalism_L2_S_Pv_FolnerAbs_leftOf
import Theorems.hex_93.hex_5e.Thm_Formalism_L2_S_Pv_FolnerAbs_cjB_mul
import Theorems.hex_2f.hex_f5.Thm_Formalism_L2_S_Pv_FolnerAbs_continuous_cjB
import Theorems.hex_ff.hex_05.Thm_Formalism_L2_S_Pv_FolnerAbs_map_cjB
import Theorems.hex_20.hex_1e.Thm_Formalism_L2_S_Pv_FolnerAbs_cjB_pow_iff
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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


section
noncomputable section
open MeasureTheory Measure Filter Topology
open scoped ENNReal
namespace Formalism.L2.S.Pv.FolnerAbs
open Formalism.L2.SG.Pf.EnergyAbs
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
private theorem preimage_cjB_lemma {S : Set G} {μ : Measure G} (hμ : LeftHaarSub S μ) (b : G)
    (hb : ∀ s, s ∈ S ↔ cjB b s ∈ S) :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧ ∀ A : Set G, μ (cjB b ⁻¹' A) = c * μ A := by
  obtain ⟨c, hc0, hctop, hceq⟩ := map_cjB hμ b hb
  have hinv1 : ∀ y, cjB b⁻¹ (cjB b y) = y := by
    intro y
    simp [cjB, mul_assoc]
  have hinv2 : ∀ y, cjB b (cjB b⁻¹ y) = y := by
    intro y
    simp [cjB, mul_assoc]
  let E : G ≃ₜ G :=
    { toFun := cjB b, invFun := cjB b⁻¹, left_inv := hinv1, right_inv := hinv2,
      continuous_toFun := continuous_cjB b, continuous_invFun := continuous_cjB _ }
  let M : G ≃ᵐ G := E.toMeasurableEquiv
  refine ⟨c, hc0, hctop, fun A => ?_⟩
  have h1 : (μ.map (cjB b)) A = μ (cjB b ⁻¹' A) := by
    exact MeasurableEquiv.map_apply M A
  rw [← h1, hceq, Measure.smul_apply, smul_eq_mul]
end Formalism.L2.S.Pv.FolnerAbs
end
end

set_option autoImplicit false
noncomputable section
open MeasureTheory Measure Filter Topology
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.Pv Formalism.L2.S.Pv.FolnerAbs
open Formalism.L2.SG.Pf.EnergyAbs
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
namespace Formalism.L2.S.Pv.FolnerAbs
theorem _root_.solution {S : Set G} {μS : Measure G} (hS : IsHaarSub S μS) (C : Set G) (f : G → ℝ)
    (hf : Continuous f) (hfC : ∀ c ∈ C, ∀ x, f (c * x) = f x) (hfK : ∀ ρ : ℝ, IsCompact ({x | f x ≤ ρ} ∩ S))
    (a : G) (ha : ∀ s, s ∈ S ↔ cjB a s ∈ S)
    (hcontr : ∀ K : Set G, IsCompact K → K ⊆ S → ∀ U : Set G, IsOpen U → C ⊆ U →
      ∀ᶠ m : ℕ in atTop, ∀ k ∈ K, cjB (a ^ m) k ∈ U) :
    IsFolner S μS := by
  obtain ⟨hSC, hS1, hSm, hSi, hSσ, hS0, hSc, hSl, hSK, -, -⟩ := id hS
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ → Set G, L = fun ρ => {x | f x ≤ ρ} ∩ S := ⟨_, rfl⟩
  have hLmem : ∀ ρ x, x ∈ L ρ ↔ f x ≤ ρ ∧ x ∈ S := by
    intro ρ x
    rw [hLdef]
    rfl
  have hLc : ∀ ρ, IsCompact (L ρ) := by
    rw [hLdef]
    exact hfK
  have hLm : ∀ ρ, MeasurableSet (L ρ) := fun ρ => (hLc ρ).isClosed.measurableSet
  have hLfin : ∀ ρ, μS (L ρ) ≠ ⊤ := fun ρ => (hSK _ (hLc ρ)).ne
  have hLmono : Monotone L := by
    intro ρ₁ ρ₂ h x hx
    rw [hLmem] at hx ⊢
    exact ⟨hx.1.trans h, hx.2⟩
  intro K hK hKS ε hε
  obtain ⟨n₀, hn₀⟩ : ∃ n : ℕ, μS (L n) ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    apply hS0
    have hsub : (Set.univ : Set G) ⊆ (⋃ n : ℕ, L n) ∪ Sᶜ := by
      intro x _
      by_cases hx : x ∈ S
      · left
        obtain ⟨n, hn⟩ := exists_nat_ge (f x)
        exact Set.mem_iUnion.2 ⟨n, (hLmem _ _).2 ⟨hn, hx⟩⟩
      · right
        exact hx
    rw [← Measure.measure_univ_eq_zero]
    exact measure_mono_null hsub (measure_union_null (measure_iUnion_null hcon) hSc)
  have hcount : Set.Countable {t : ℝ | 0 < μS {x | f x = t}} :=
    Measure.countable_meas_level_set_pos hf.measurable
  obtain ⟨ρ, hρI, hρN⟩ : ∃ ρ ∈ Set.Icc (n₀ : ℝ) (n₀ + 1), ρ ∉ {t : ℝ | 0 < μS {x | f x = t}} := by
    by_contra hcon
    push_neg at hcon
    have h0 : volume (Set.Icc (n₀ : ℝ) (n₀ + 1)) = 0 :=
      measure_mono_null hcon (hcount.measure_zero volume)
    rw [Real.volume_Icc] at h0
    simp at h0
  have hlevel : μS {x | f x = ρ} = 0 := by
    simp only [Set.mem_setOf_eq, not_lt, nonpos_iff_eq_zero] at hρN
    exact hρN
  have hV0 : μS (L ρ) ≠ 0 := by
    intro h
    exact hn₀ (measure_mono_null (hLmono hρI.1) h)
  have hmonoSeq : Monotone fun n : ℕ => L (ρ - 1 / ((n : ℝ) + 1)) := by
    intro i j hij
    apply hLmono
    have hij' : (i : ℝ) ≤ j := by exact_mod_cast hij
    have : (1 : ℝ) / ((j : ℝ) + 1) ≤ 1 / ((i : ℝ) + 1) := by
      apply one_div_le_one_div_of_le
      · positivity
      · linarith
    linarith
  have hunion : (⋃ n : ℕ, L (ρ - 1 / ((n : ℝ) + 1))) = {x | f x < ρ} ∩ S := by
    ext x
    simp only [Set.mem_iUnion, hLmem, Set.mem_inter_iff, Set.mem_setOf_eq]
    constructor
    · rintro ⟨n, hn, hx⟩
      refine ⟨?_, hx⟩
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    · rintro ⟨hx, hxS⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hx)
      exact ⟨n, by linarith, hxS⟩
  have hVeq : μS ({x | f x < ρ} ∩ S) = μS (L ρ) := by
    apply le_antisymm
    · apply measure_mono
      intro x hx
      exact (hLmem _ _).2 ⟨le_of_lt hx.1, hx.2⟩
    · calc μS (L ρ) ≤ μS (({x | f x < ρ} ∩ S) ∪ {x | f x = ρ}) := by
            apply measure_mono
            intro x hx
            rw [hLmem] at hx
            rcases hx.1.lt_or_eq with h | h
            · exact Or.inl ⟨h, hx.2⟩
            · exact Or.inr h
        _ ≤ μS ({x | f x < ρ} ∩ S) + μS {x | f x = ρ} := measure_union_le _ _
        _ = μS ({x | f x < ρ} ∩ S) := by rw [hlevel, add_zero]
  have hlim : Tendsto (fun n : ℕ => μS (L (ρ - 1 / ((n : ℝ) + 1)))) atTop (𝓝 (μS (L ρ))) := by
    rw [← hVeq, ← hunion]
    first
      | exact tendsto_measure_iUnion_atTop hmonoSeq
      | exact tendsto_measure_iUnion hmonoSeq
  have hlt : μS (L ρ) < (1 + ε) * μS (L ρ) := by
    rw [add_mul, one_mul]
    exact ENNReal.lt_add_right (hLfin ρ) (mul_ne_zero hε.ne' hV0)
  obtain ⟨n, hn⟩ := ((ENNReal.Tendsto.const_mul hlim (Or.inl hV0)).eventually (lt_mem_nhds hlt)).exists
  have hn' : μS (L ρ) < (1 + ε) * μS (L (ρ - 1 / ((n : ℝ) + 1))) := hn
  have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  set ρ' := ρ - 1 / ((n : ℝ) + 1) with hρ'
  set U : Set G := {x | ∀ t ∈ L ρ', f (x * t) < f t + 1 / ((n : ℝ) + 1)} with hUdef
  have hUo : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    intro x₀ hx₀
    have hx0' : ∀ t ∈ L ρ', f (x₀ * t) < f t + 1 / ((n : ℝ) + 1) := hx₀
    have hcont : Continuous fun z : G × G => f (z.1 * z.2) - f z.2 :=
      (hf.comp (continuous_fst.mul continuous_snd)).sub (hf.comp continuous_snd)
    have hev : ∀ᶠ x in 𝓝 x₀, ∀ y ∈ L ρ', f (x * y) < f y + 1 / ((n : ℝ) + 1) :=
      (hLc ρ').eventually_forall_of_forall_eventually fun y hy => by
        have hxy : f (x₀ * y) - f y < 1 / ((n : ℝ) + 1) := by
          have := hx0' y hy
          linarith
        exact ((hcont.tendsto (x₀, y)).eventually (gt_mem_nhds hxy)).mono fun z hz => by
          have hz' : f (z.1 * z.2) - f z.2 < 1 / ((n : ℝ) + 1) := hz
          linarith
    exact hev
  have hCU : C ⊆ U := by
    intro c hc
    show ∀ t ∈ L ρ', f (c * t) < f t + 1 / ((n : ℝ) + 1)
    intro t _
    rw [hfC c hc t]
    linarith
  obtain ⟨m, hmU⟩ := (hcontr K hK hKS U hUo hCU).exists
  have hb := cjB_pow_iff ha m
  obtain ⟨c, hc0, hctop, hpre⟩ := preimage_cjB_lemma (leftOf hS) (a ^ m) hb
  refine ⟨cjB (a ^ m) ⁻¹' L ρ, (continuous_cjB _).measurable (hLm ρ), ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hx' : cjB (a ^ m) x ∈ L ρ := hx
    exact (hb x).2 ((hLmem _ _).1 hx').2
  · rw [hpre]
    exact pos_iff_ne_zero.2 (mul_ne_zero hc0 hV0)
  · rw [hpre]
    exact ENNReal.mul_lt_top (lt_top_iff_ne_top.2 hctop) (lt_top_iff_ne_top.2 (hLfin ρ))
  · have hρρ : ρ' ≤ ρ := by linarith
    have hsub : cjB (a ^ m) ⁻¹' L ρ' ⊆
        {t | t ∈ cjB (a ^ m) ⁻¹' L ρ ∧ ∀ k ∈ K, k * t ∈ cjB (a ^ m) ⁻¹' L ρ} := by
      intro t ht
      have ht0 : cjB (a ^ m) t ∈ L ρ' := ht
      have ht' := (hLmem _ _).1 ht0
      refine ⟨hLmono hρρ ht0, fun k hk => ?_⟩
      show cjB (a ^ m) (k * t) ∈ L ρ
      rw [cjB_mul, hLmem]
      refine ⟨?_, hSm _ ((hb k).1 (hKS hk)) _ ht'.2⟩
      have hkU : ∀ t ∈ L ρ', f (cjB (a ^ m) k * t) < f t + 1 / ((n : ℝ) + 1) := hmU k hk
      have := hkU _ ht0
      linarith [ht'.1]
    calc μS (cjB (a ^ m) ⁻¹' L ρ) = c * μS (L ρ) := hpre _
      _ ≤ c * ((1 + ε) * μS (L ρ')) := mul_le_mul_of_nonneg_left hn'.le zero_le
      _ = (1 + ε) * (c * μS (L ρ')) := by ring
      _ = (1 + ε) * μS (cjB (a ^ m) ⁻¹' L ρ') := by rw [hpre]
      _ ≤ (1 + ε) * μS {t | t ∈ cjB (a ^ m) ⁻¹' L ρ ∧ ∀ k ∈ K, k * t ∈ cjB (a ^ m) ⁻¹' L ρ} :=
        mul_le_mul_of_nonneg_left (measure_mono hsub) zero_le
end Formalism.L2.S.Pv.FolnerAbs

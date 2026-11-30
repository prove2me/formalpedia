-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.AKill.ai_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T08:58:04.975758+00:00
-- url     : https://prove2.me/submissions/9d7c8b1c-27e0-4b91-9a24-cb3274954472

import Definitions.hex_29.hex_1c.Def_Formalism_SharpRestriction_LevelLetterCocycles_AdmBoundsBOfAdm
import Definitions.hex_ef.hex_6b.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_TsumThree
import Definitions.hex_91.hex_d8.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_HmaxLeAlt
import Theorems.hex_1e.hex_35.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_AKill_hmax_le
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_4c.hex_47.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_Aa_cut_le
import Theorems.hex_8e.hex_63.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_Aa_le
import Theorems.hex_64.hex_01.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_tsum_three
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
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries Formalism.MainNotions.N.FrobeniusPowerSeries.AKill
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.N.Ln17
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {PD : PeriodData G Qp K₀ K B BdR}
namespace Formalism.MainNotions.N.FrobeniusPowerSeries.AKill
theorem _root_.solution [NeZero n] [Fintype (K →ₐ[Qp] LL)] (W : LocWach PD LL O v n)
    {T₁ T₂ : LocLat G Qp LL O} (F : LatHom T₁.L T₂.L) {b w S η m : ℕ} {up : ZMod n → Bool}
    {size Mi hi : ZMod n → ℕ} (hB : HypB PD W T₁ T₂ F b w S η m up size Mi hi)
    (CR : ℝ) (hWR : Formalism.MainNotions.LiftingTheory.coreWR W CR) (a : ZMod n) :
    (Formalism.MainNotions.LiftingTheory.AI W F a : ℝ) ≤ ((size (a + 1) : ℝ) + S + η) / PD.p + 5 / 2 * Formalism.MainNotions.N.Ln17.Sg PD.p b w S η size ∧
      (¬ Formalism.MainNotions.TruncatedSeriesCountingBounds.Thick b η size (a + 2) →
        (Formalism.MainNotions.LiftingTheory.AI W F a : ℝ) ≤ ((size (a + 1) : ℝ) + S + η) / PD.p + 2 * Formalism.MainNotions.N.Ln17.Sg PD.p b w S η size) := by
  obtain ⟨hp11, hSet, hwb, hηb, hSb, ⟨j, hj⟩⟩ := hB
  obtain ⟨hcase, hSur, hηs, hJA, _hlow, hnt, _hJL⟩ := hSet
  set h := Formalism.MainNotions.TruncatedSeriesCountingBounds.hB b w S η size with hhdef
  have hF : (∀ i, size i + S ≤ h) ∧ w + S ≤ h := by
    rw [hhdef]
    unfold Formalism.MainNotions.TruncatedSeriesCountingBounds.hB
    split_ifs with hex
    · refine ⟨fun i => ?_, by omega⟩
      by_cases ht : Formalism.MainNotions.TruncatedSeriesCountingBounds.Thick b η size i
      · have := ht.2; omega
      · have := hnt i ht; omega
    · push Not at hex
      exact ⟨fun i => by have := hnt i (hex i); omega, le_rfl⟩
  have hη1 : η + 1 ≤ h := by
    have := hnt j hj
    have := hηs j
    have := hF.2
    omega
  let Mi' : ZMod n → ℕ := fun i => if up i then η else size i + S
  let hi' : ZMod n → ℕ := fun i => if up i then size i + S else η
  have hbox : Formalism.MainNotions.LiftingTheory.JumpsLet W T₁ Mi' hi' := by
    intro i τ hτ x hx
    have h1 := hJA i τ hτ x hx
    have h2 := hηs i
    cases hu : up i
    · simp only [hu, Mi', hi', Bool.false_eq_true, if_false, Set.mem_union, Set.mem_Icc] at h1 ⊢
      push_cast
      omega
    · simp only [hu, Mi', hi', if_true, Set.mem_union, Set.mem_Icc] at h1 ⊢
      push_cast
      omega
  have hHbox : ∀ i, Mi' i + hi' i ≤ h + η := by
    intro i
    have := hF.1 i
    cases hu : up i <;> simp only [hu, Mi', hi', Bool.false_eq_true, if_false, if_true] <;> omega
  have hbx : ∀ i, Mi' i + hi' i = size i + S + η := by
    intro i
    cases hu : up i <;> simp only [hu, Mi', hi', Bool.false_eq_true, if_false, if_true] <;> omega
  obtain ⟨hs, -⟩ := hWR hcase T₁ T₂ F Mi' hi' hSur hbox a
  set H := Formalism.MainNotions.LiftingTheory.Hmax n Mi' hi' with hHdef
  have hHle : H ≤ h + η := Finset.sup_le fun k _ => hHbox _
  have hcW : (Formalism.MainNotions.LiftingTheory.cH PD.p H : ℝ) = (cW PD.p H : ℝ) := rfl
  have hx : (11 : ℝ) ≤ PD.p := by exact_mod_cast hp11
  have hA : (Formalism.MainNotions.LiftingTheory.AI W F a : ℝ) ≤ (Formalism.MainNotions.LiftingTheory.sI W F a : ℝ) / ((PD.p : ℝ) - 1) + 1 := by
    unfold Formalism.MainNotions.LiftingTheory.AI
    have h0 : 0 ≤ (Formalism.MainNotions.LiftingTheory.sI W F a : ℝ) / ((PD.p : ℝ) - 1) :=
      div_nonneg (Nat.cast_nonneg _) (by linarith)
    exact (Nat.ceil_lt_add_one h0).le
  have hH₁ : Mi' (a + 1) + hi' (a + 1) ≤ h + η := hHbox _
  have hH₁r : ((Mi' (a + 1) + hi' (a + 1) : ℕ) : ℝ) = (size (a + 1) : ℝ) + S + η := by
    rw [hbx]; push_cast; ring
  have eSg : Formalism.MainNotions.N.Ln17.Sg PD.p b w S η size = Formalism.MainNotions.N.FrobeniusPowerSeries.Sg PD.p h w S η := rfl
  let fx : ℕ → ℝ := fun x => ((Mi' (a + ((x + 1 : ℕ) : ZMod n)) + hi' (a + ((x + 1 : ℕ) : ZMod n)) : ℕ) : ℝ) +
      Formalism.MainNotions.LiftingTheory.cH PD.p H + 3
  have hf0 : ∀ x, 0 ≤ fx x := fun x => by positivity
  have hfH : ∀ x, fx x ≤ (H : ℝ) + cW PD.p H + 3 := by
    intro x
    have := hmax_le Mi' hi' (a + ((x + 1 : ℕ) : ZMod n))
    have h' : (((Mi' (a + ((x + 1 : ℕ) : ZMod n)) + hi' (a + ((x + 1 : ℕ) : ZMod n)) : ℕ) : ℝ)) ≤ H := by
      exact_mod_cast this
    show _ + _ + _ ≤ _
    rw [hcW]; linarith
  have hf0' : fx 0 ≤ ((Mi' (a + 1) + hi' (a + 1) : ℕ) : ℝ) + cW PD.p H + 3 := by
    simp [fx, hcW]
  refine ⟨?_, fun hnt2 => ?_⟩
  · have ht := tsum_three PD.p hp11 fx _ ((H : ℝ) + cW PD.p H + 3) ((H : ℝ) + cW PD.p H + 3) hf0 hf0'
      (hfH 1) (fun x _ => hfH x)
    have hst := hs.trans ht
    have hs' : (Formalism.MainNotions.LiftingTheory.sI W F a : ℝ) ≤ (((Mi' (a + 1) + hi' (a + 1) : ℕ) : ℝ) + cW PD.p H + 3) +
        ((H : ℝ) + cW PD.p H + 3) / ((PD.p : ℝ) - 2) := by
      have h1 : (PD.p : ℝ) - 1 ≠ 0 := by intro h; linarith
      have h2 : (PD.p : ℝ) - 2 ≠ 0 := by intro h; linarith
      have e : ∀ X : ℝ, X / ((PD.p : ℝ) - 1) + X / (((PD.p : ℝ) - 1) * ((PD.p : ℝ) - 2)) =
          X / ((PD.p : ℝ) - 2) := by
        intro X; field_simp; ring
      linarith [e ((H : ℝ) + cW PD.p H + 3)]
    have := Aa_le PD.p hp11 h w S η H (Mi' (a + 1) + hi' (a + 1)) hη1 hHle hH₁ _ _ hs' hA
    rw [hH₁r] at this
    rw [eSg]; exact this
  · have hH₂ : Mi' (a + 2) + hi' (a + 2) ≤ w + S + η := by
      have := hnt (a + 2) hnt2
      rw [hbx]; omega
    have hf1 : fx 1 ≤ ((Mi' (a + 2) + hi' (a + 2) : ℕ) : ℝ) + cW PD.p H + 3 := by
      have e2 : a + ((1 + 1 : ℕ) : ZMod n) = a + 2 := by push_cast; ring
      simp only [fx, e2, hcW]; exact le_rfl
    have ht := tsum_three PD.p hp11 fx _ _ ((H : ℝ) + cW PD.p H + 3) hf0 hf0' hf1 (fun x _ => hfH x)
    have hst := hs.trans ht
    have := Aa_cut_le PD.p hp11 h w S η H (Mi' (a + 1) + hi' (a + 1)) (Mi' (a + 2) + hi' (a + 2)) hη1 hHle
      hH₁ hH₂ _ _ hst hA
    rw [hH₁r] at this
    rw [eSg]; exact this
end Formalism.MainNotions.N.FrobeniusPowerSeries.AKill

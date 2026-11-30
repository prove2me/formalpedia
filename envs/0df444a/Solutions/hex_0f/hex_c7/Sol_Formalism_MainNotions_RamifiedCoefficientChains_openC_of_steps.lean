-- Prove2me | solution 1 for Formalism.MainNotions.RamifiedCoefficientChains.openC_of_steps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:09:46.654362+00:00
-- url     : https://prove2.me/submissions/37011f2e-ee7a-44d3-8a04-c016fb20e461

import Mathlib
import Definitions.hex_49.hex_28.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsPosConstLagrangeCondition
import Definitions.hex_61.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalTheoryWindows
import Definitions.hex_86.hex_76.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeFiniteCohomologyGeneratorBound
import Theorems.hex_3e.hex_5d.Thm_Formalism_MainNotions_RamifiedCoefficientChains_lengthCount_of_kerChain
import Theorems.hex_b1.hex_eb.Thm_Formalism_MainNotions_RamifiedCoefficientChains_cover_of_gen
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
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
namespace Formalism.MainNotions.RamifiedCoefficientChains
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
section PID
variable {O : Type} [CommRing O] [IsDomain O] [IsPrincipalIdealRing O]
  {Q : Type} [AddCommGroup Q] [Module O Q]
variable {M : Type} [AddCommGroup M] [Module O M]
end PID
section Core
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
set_option maxHeartbeats 800000 in

private lemma e0_le_eBd_of_ExpC {l h η S e₀ : ℕ} (hl : 11 ≤ l) (hE : ExpC l h η S e₀) :
    (e₀ : ℝ) ≤ eBd 32 4 10 25 l (h + η) S η := by
  obtain ⟨a, b, s₁, E, e₂, hb, ha, hs₁, hEb, he₂, he₀⟩ := hE
  have hl' : (11 : ℝ) ≤ l := by exact_mod_cast hl
  have hd : 0 < (l : ℝ) - 1 := by linarith
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 1 / ((l : ℝ) - 1) := ⟨_, rfl⟩
  have ht0 : 0 < t := by rw [ht]; positivity
  have ht1 : t ≤ 1 / 10 := by rw [ht, div_le_div_iff₀ hd (by norm_num)]; linarith
  obtain ⟨Hr, hHr⟩ : ∃ Hr : ℝ, Hr = ((h + η : ℕ) : ℝ) := ⟨_, rfl⟩
  have hH0 : 0 ≤ Hr := by rw [hHr]; positivity
  have hhH : (h : ℝ) ≤ Hr := by rw [hHr]; push_cast; linarith [(Nat.cast_nonneg η : (0 : ℝ) ≤ η)]
  have hlam : 1 ≤ lam l (h + η) := by
    unfold lam
    rcases Nat.eq_zero_or_pos (h + η) with h0 | h0
    · rw [h0]; simp
    · have h1 : (1 : ℝ) ≤ 2 * ((h + η : ℕ) : ℝ) := by
        have : (1 : ℝ) ≤ ((h + η : ℕ) : ℝ) := by exact_mod_cast h0
        linarith
      have := Real.logb_nonneg (by linarith : (1 : ℝ) < l) h1
      linarith
  have haR : aR l (h + η) = 2 * (Hr * t) + Hr * t ^ 2 + 3 + lam l (h + η) := by
    unfold aR
    rw [ht, hHr]
    field_simp
    ring
  have hsig2 : Formalism.TruncatedSeriesCounting.RamifiedCoefficientChains.sig₂ l (h + η) = 2 * (Hr * t ^ 2) + 1 := by
    unfold Formalism.TruncatedSeriesCounting.RamifiedCoefficientChains.sig₂
    rw [ht, hHr]
    field_simp
  have hsig : Formalism.TruncatedSeriesCounting.RamifiedCoefficientChains.sig l h η ≤ h * t ^ 2 + t + η * t + 1 := by
    unfold Formalism.TruncatedSeriesCounting.RamifiedCoefficientChains.sig
    have hc : ((l - 1 : ℕ) : ℝ) = (l : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    have hq : (((h / (l - 1) + 1 : ℕ)) : ℝ) ≤ h * t + 1 := by
      have h1 := Nat.cast_div_le (α := ℝ) (m := h) (n := l - 1)
      rw [hc] at h1
      have e : (h : ℝ) / ((l : ℝ) - 1) = h * t := by rw [ht]; ring
      push_cast
      linarith
    have e2 : ((((h / (l - 1) + 1 : ℕ)) : ℝ) + η) / ((l : ℝ) - 1) =
        ((((h / (l - 1) + 1 : ℕ)) : ℝ) + η) * t := by rw [ht]; ring
    rw [e2]
    have h3 := mul_le_mul_of_nonneg_right hq ht0.le
    have e3 : ((((h / (l - 1) + 1 : ℕ)) : ℝ) + η) * t + 1 = (((h / (l - 1) + 1 : ℕ)) : ℝ) * t + η * t + 1 := by ring
    have e4 : ((h : ℝ) * t + 1) * t = h * t ^ 2 + t := by ring
    linarith
  have hbt : (b : ℝ) / ((l : ℝ) * ((l : ℝ) - 1)) ≤ h * t ^ 2 := by
    have hb' : (b : ℝ) ≤ h := by exact_mod_cast hb
    have e : (h : ℝ) * t ^ 2 = (h : ℝ) / (((l : ℝ) - 1) * ((l : ℝ) - 1)) := by rw [ht]; field_simp
    rw [e]
    exact div_le_div₀ (by positivity) hb' (by positivity) (mul_le_mul_of_nonneg_right (by linarith) hd.le)
  have hl2 : Hr * t ^ 2 ≤ 121 / 100 * (Hr / (l : ℝ) ^ 2) := by
    have h1 : (l : ℝ) ≤ 11 / 10 * ((l : ℝ) - 1) := by linarith
    have h2 : t ^ 2 ≤ 121 / 100 / (l : ℝ) ^ 2 := by
      rw [ht, div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      have h3 := mul_le_mul h1 h1 (by positivity) (by positivity)
      have e5 : (11 / 10 * ((l : ℝ) - 1)) * (11 / 10 * ((l : ℝ) - 1)) = 121 / 100 * ((l : ℝ) - 1) ^ 2 := by ring
      have e6 : (1 : ℝ) * (l : ℝ) ^ 2 = (l : ℝ) * (l : ℝ) := by ring
      linarith
    calc Hr * t ^ 2 ≤ Hr * (121 / 100 / (l : ℝ) ^ 2) := mul_le_mul_of_nonneg_left h2 hH0
      _ = 121 / 100 * (Hr / (l : ℝ) ^ 2) := by ring
  have e1 : (2 * (a : ℝ) + 2 * (η : ℝ) + (S : ℝ)) / ((l : ℝ) - 1) = 2 * (a * t) + 2 * (η * t) + S * t := by
    rw [ht]; ring
  have e2 : (3 * (a : ℝ) + (S : ℝ) + 2 * (η : ℝ)) / ((l : ℝ) - 1) = 3 * (a * t) + S * t + 2 * (η * t) := by
    rw [ht]; ring
  rw [e1] at hs₁
  rw [e2] at hEb
  have hat : (a : ℝ) * t ≤ 2 * (Hr * t ^ 2) + Hr * t ^ 3 + 4 * t + lam l (h + η) * t := by
    have := mul_le_mul_of_nonneg_right ha ht0.le
    rw [haR] at this
    calc (a : ℝ) * t ≤ (2 * (Hr * t) + Hr * t ^ 2 + 3 + lam l (h + η) + 1) * t := this
      _ = 2 * (Hr * t ^ 2) + Hr * t ^ 3 + 4 * t + lam l (h + η) * t := by ring
  have hHl : 0 ≤ Hr / (l : ℝ) ^ 2 := by positivity
  have hηt : 0 ≤ (η : ℝ) * t := by positivity
  have hS0 : (0 : ℝ) ≤ S := by positivity
  have hht : (h : ℝ) * t ^ 2 ≤ Hr * t ^ 2 := mul_le_mul_of_nonneg_right hhH (by positivity)
  have ht3 : Hr * t ^ 3 ≤ 1 / 10 * (Hr * t ^ 2) := by
    calc Hr * t ^ 3 = Hr * t ^ 2 * t := by ring
      _ ≤ Hr * t ^ 2 * (1 / 10) := mul_le_mul_of_nonneg_left ht1 (mul_nonneg hH0 (sq_nonneg t))
      _ = 1 / 10 * (Hr * t ^ 2) := by ring
  have hlt : lam l (h + η) * t ≤ lam l (h + η) / 10 := by
    calc lam l (h + η) * t ≤ lam l (h + η) * (1 / 10) := mul_le_mul_of_nonneg_left ht1 (by linarith)
      _ = lam l (h + η) / 10 := by ring
  have hSt : (S : ℝ) * t ≤ S / 10 := by
    calc (S : ℝ) * t ≤ S * (1 / 10) := mul_le_mul_of_nonneg_left ht1 hS0
      _ = S / 10 := by ring
  unfold eBd
  rw [hsig2] at he₂ he₀
  have e3 : 10 * (η : ℝ) / ((l : ℝ) - 1) = 10 * (η * t) := by rw [ht]; ring
  have e4 : 32 * ((h + η : ℕ) : ℝ) / (l : ℝ) ^ 2 = 32 * (Hr / (l : ℝ) ^ 2) := by rw [hHr]; ring
  rw [e3, e4]
  linarith [hsig, hbt, hat, hl2, hlam]
end Core
end Formalism.MainNotions.RamifiedCoefficientChains
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
namespace Formalism.MainNotions.RamifiedCoefficientChains
theorem _root_.solution [NeZero n] (W : LocWach PD LL O v n) (hG : LatticeFiniteCohomologyGeneratorBound W) (hS : LocalLiftingConditions W) :
    OpenC W (fun _ => True) 25 := by
  intro d T₁ T₂ F b S η m hset _
  obtain ⟨e₀, hE, hK, hL0⟩ := hS d T₁ T₂ F b S η m hset
  obtain ⟨s, hs, hcard⟩ := hG d T₁ T₂ F b S η m hset
  obtain ⟨g, hg⟩ := cover_of_gen T₂ s hs
  obtain ⟨hdomO, hdvr, -⟩ := hset.2.2.2.1
  haveI := hdomO
  haveI := hdvr
  refine ⟨e₀, e0_le_eBd_of_ExpC hset.2.1 hE,
    lengthCount_of_kerChain F (↥s → O) g hg n (finrank LL T₂.V) m _ e₀ ?_ (hK (↥s → O) g hg), hL0⟩
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
  exact hcard
end Formalism.MainNotions.RamifiedCoefficientChains

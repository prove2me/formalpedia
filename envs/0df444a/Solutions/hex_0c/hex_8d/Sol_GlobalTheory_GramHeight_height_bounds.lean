-- Prove2me | solution 1 for GlobalTheory.GramHeight.height_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T15:21:47.313749+00:00
-- url     : https://prove2.me/submissions/971d0c17-499d-4fed-bf4c-6b5447108428

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_fa.hex_2e.Def_Formalism_FlagUnipotentLattices_CardSubgroupsOfIndexLe
import Definitions.hex_58.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniquePlace
import Definitions.hex_29.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsZEquivGramBoundedMinorsStatement
import Definitions.hex_54.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EquivIntegral
import Theorems.hex_b7.hex_77.Thm_GlobalTheory_GramHeight_zhat_integral
import Theorems.hex_e2.hex_2c.Thm_GlobalTheory_GramHeight_one_le_QQ
import Theorems.hex_be.hex_f2.Thm_GlobalTheory_GramHeight_G_le
import Theorems.hex_59.hex_0b.Thm_GlobalTheory_GramHeight_G_inv_le
import Theorems.hex_24.hex_b0.Thm_GlobalTheory_GramHeight_minors_le
import Theorems.hex_41.hex_20.Thm_GlobalTheory_GramHeight_final_le
import Theorems.hex_de.hex_61.Thm_GlobalTheory_GramHeight_const_le
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_f2.hex_91.Thm_GlobalTheory_LoopV_Cover_Deep_mem
import Theorems.hex_6d.hex_d8.Thm_GlobalTheory_LoopV_Cover_Deep_trans
import Theorems.hex_6a.hex_11.Thm_GlobalTheory_RealPlaces_existsUnique_place
import Theorems.hex_f4.hex_75.Thm_GlobalTheory_RealPlaces_finrank_E
import Theorems.hex_fa.hex_50.Thm_GlobalTheory_RealPlaces_ne_conj
import Theorems.hex_59.hex_6b.Thm_GlobalTheory_RealPlaces_one_le_rdE
import Theorems.hex_03.hex_be.Thm_GlobalTheory_T_exists_zEquiv_gram_bounded_minors
import Theorems.hex_78.hex_ef.Thm_GlobalTheory_real_places_facts


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.GramHeight
variable (D : D7)
namespace GlobalTheory.GramHeight
theorem _root_.solution : ∀ Cg cb Cu cT CT C0 A : ℝ, ∃ C : ℝ, 1 ≤ C ∧ ∀ (D : D7) (large₂ : SizeData₂ D) (u u' : D.what₂.Word) (C' Cl : ℝ), 1 ≤ Cl → Formalism.MainNotions.S.UnitaryVolumeMass.stHH D large₂ u u' C' Cl Cg cb Cu cT CT C0 A C := by
  intro Cg cb Cu cT CT C0 A
  obtain ⟨N, hN⟩ : ∃ N : ℕ, |CT| + |Cg| + 1 ≤ (N : ℝ) := ⟨⌈|CT| + |Cg| + 1⌉₊, Nat.le_ceil _⟩
  have hCT : CT ≤ (N : ℝ) := by linarith [le_abs_self CT, abs_nonneg Cg]
  have hCg : Cg ≤ (N : ℝ) := by linarith [le_abs_self Cg, abs_nonneg CT]
  refine ⟨((2 * N + 7 : ℕ) : ℝ), by push_cast; linarith [(N.cast_nonneg : (0:ℝ) ≤ N)], ?_⟩
  intro D large₂ u u' C' Cl hCl
  unfold Formalism.MainNotions.S.UnitaryVolumeMass.stHH
  intro hyp F0 hF0e hF0z Λ hΛ F' hF' hrel
  have hS0 := hyp.1.1
  obtain ⟨hr1, -, -, hTu3, hTu3', -⟩ := hyp.2.1
  obtain ⟨-, -, hmf, hfk, -, -, -, -, -, -, hlrd, hkb, hg1, -, -, -, -, -, -, -, -, -, hTr, -, -⟩ := hS0
  have hm : D.R.m = 2 * D.R.rS + 2 := (GlobalTheory.real_places_facts D).2.2.2.1
  have hrd1 : 1 ≤ D.host.rdE := GlobalTheory.RealPlaces.one_le_rdE D
  have hL1 : 1 < large₂.sc.L := Real.one_lt_rpow large₂.sc.one_lt_alt large₂.sc.eps_pos
  have hb2 : 2 ≤ large₂.sc.b := by
    have := Real.add_one_le_exp large₂.sc.L
    show 2 ≤ Real.exp large₂.sc.L
    linarith
  have hb1 : 1 ≤ large₂.sc.b := by linarith
  have hb0 : 0 < large₂.sc.b := by linarith
  have hrdb : D.host.rdE ≤ large₂.sc.b := by
    have h1 : Real.log D.host.rdE ≤ large₂.sc.L := hlrd.trans (div_le_self (by linarith) hCl)
    exact (Real.log_le_iff_le_exp (by linarith)).mp h1
  have hY : D.host.rdE ^ (2 * (D.R.rS + 1) ^ 2) ≤ (large₂.sc.b ^ (D.R.m ^ 2)) := by
    refine (pow_le_pow_left₀ (by linarith) hrdb _).trans (pow_le_pow_right₀ hb1 ?_)
    rw [hm]; nlinarith
  have hB1 : 1 ≤ (large₂.sc.b ^ (D.R.m ^ 2)) := one_le_pow₀ hb1
  have hB0 : 0 ≤ (large₂.sc.b ^ (D.R.m ^ 2)) := by linarith
  have hZint : ∀ a b, IsIntegral ℤ ((ZhatL (lf D F0) F') a b) := fun a b => zhat_integral D F0 Λ hΛ F' hF' a b
  have hm2 : (2:ℝ) ≤ D.R.m := by rw [hm]; push_cast; linarith [(D.R.rS.cast_nonneg : (0:ℝ) ≤ D.R.rS)]
  have hTB : ∀ w, ((D.mem w).A.T : ℝ) ≤ (large₂.sc.b ^ (D.R.m ^ 2)) ^ N := fun w => by
    have h1 := (hTr w).2
    refine (show ((D.mem w).A.T : ℝ) ≤ _ from h1).trans ?_
    rw [← pow_mul, ← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le hb1
    push_cast
    have e1 : CT * (D.R.m : ℝ) ≤ (N : ℝ) * D.R.m := mul_le_mul_of_nonneg_right hCT (by linarith)
    have e2 : (N : ℝ) * D.R.m ≤ (N : ℝ) * (D.R.m : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith) (N.cast_nonneg)
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc NT D u = ((D.mem u).A.T : ℝ) ^ D.R.f := rfl
      _ ≤ ((large₂.sc.b ^ (D.R.m ^ 2)) ^ N) ^ D.R.f := pow_le_pow_left₀ (Nat.cast_nonneg _) (hTB u) _
      _ ≤ ((large₂.sc.b ^ (D.R.m ^ 2)) ^ N) ^ D.R.f * QQ D (ZhatL (lf D F0) F') ^ 2 :=
          le_mul_of_one_le_right (pow_nonneg (pow_nonneg hB0 _) _) (one_le_pow₀ (one_le_QQ D _))
      _ ≤ HHZ D large₂.sc.b ((2 * N + 7 : ℕ) : ℝ) (ZhatL (lf D F0) F') :=
          final_le D (ZhatL (lf D F0) F') hb1 N hY (pow_nonneg hB0 _) (pow_le_pow_right₀ hB1 (by omega))
  · have hfin := final_le D (ZhatL (lf D F0) F') hb1 N hY zero_le_one (one_le_pow₀ hB1)
    rw [one_pow, one_mul] at hfin
    exact (G_le D (ZhatL (lf D F0) F') (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans hfin
  · have hg := G_inv_le D (ZhatL (lf D F0) F') hZint hr1 (T := Tu D u) (T' := Tu D u') (by omega) (by omega) hY
    refine hg.trans (final_le D (ZhatL (lf D F0) F') hb1 N hY (by positivity) ?_)
    have hm0 : D.R.m ^ 2 ≠ 0 := by rw [hm]; positivity
    have h2B : (2:ℝ) ≤ (large₂.sc.b ^ (D.R.m ^ 2)) := hb2.trans (le_self_pow₀ hb1 hm0)
    have hT1 : ((Tu D u : ℕ) : ℝ) ≤ (large₂.sc.b ^ (D.R.m ^ 2)) ^ N := hTB u
    have hT2 : ((Tu D u' : ℕ) : ℝ) ≤ (large₂.sc.b ^ (D.R.m ^ 2)) ^ N := hTB u'
    have hTT : 2 * ((Tu D u : ℕ) : ℝ) * ((Tu D u' : ℕ) : ℝ) ≤ (large₂.sc.b ^ (D.R.m ^ 2)) * (large₂.sc.b ^ (D.R.m ^ 2)) ^ N * (large₂.sc.b ^ (D.R.m ^ 2)) ^ N :=
      mul_le_mul (mul_le_mul h2B hT1 (Nat.cast_nonneg _) hB0) hT2 (Nat.cast_nonneg _)
        (mul_nonneg hB0 (pow_nonneg hB0 _))
    calc (large₂.sc.b ^ (D.R.m ^ 2)) ^ 2 * (2 * ((Tu D u : ℕ) : ℝ) * ((Tu D u' : ℕ) : ℝ)) ≤ (large₂.sc.b ^ (D.R.m ^ 2)) ^ 2 * ((large₂.sc.b ^ (D.R.m ^ 2)) * (large₂.sc.b ^ (D.R.m ^ 2)) ^ N * (large₂.sc.b ^ (D.R.m ^ 2)) ^ N) :=
          mul_le_mul_of_nonneg_left hTT (pow_nonneg hB0 _)
      _ = (large₂.sc.b ^ (D.R.m ^ 2)) ^ (2 * N + 3) := by ring
      _ ≤ (large₂.sc.b ^ (D.R.m ^ 2)) ^ (2 * N + 5) := pow_le_pow_right₀ hB1 (by omega)
  · have hcx : ∀ w : InfinitePlace D.host.E, w.IsComplex := by
      intro w
      obtain ⟨τ, hτ, -⟩ := GlobalTheory.RealPlaces.existsUnique_place D w
      rw [← hτ, InfinitePlace.isComplex_mk_iff, ComplexEmbedding.isReal_iff]
      exact fun h => GlobalTheory.RealPlaces.ne_conj D τ τ h.symm
    obtain ⟨p, hp⟩ := hrel
    obtain ⟨Z₂, hZ2, hbd⟩ := GlobalTheory.T.exists_zEquiv_gram_bounded_minors D.host.E hcx D.R.rS (ZhatL (lf D F0) F') p hp
    refine ⟨Z₂, hZ2, fun j I J _ => ?_⟩
    have hfr : finrank ℚ D.host.E = 2 * D.R.f := GlobalTheory.RealPlaces.finrank_E D
    have hf1 : 1 ≤ D.R.f := le_trans (Nat.one_le_pow _ _ (by omega)) hmf
    have hrdE : |(discr D.host.E : ℝ)| ^ (1 / (finrank ℚ D.host.E : ℝ)) = D.host.rdE := rfl
    have hρ0 : 0 ≤ (Real.sqrt (finrank ℚ D.host.E) * |(discr D.host.E : ℝ)| ^ (1 / (finrank ℚ D.host.E : ℝ))) := by positivity
    have hρ1 : 1 ≤ (Real.sqrt (finrank ℚ D.host.E) * |(discr D.host.E : ℝ)| ^ (1 / (finrank ℚ D.host.E : ℝ))) := by
      rw [hrdE]
      refine one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.mpr ?_) hrd1
      rw [hfr]; push_cast
      have : (1:ℝ) ≤ D.R.f := by exact_mod_cast hf1
      linarith
    have hfb : (D.R.f : ℝ) ≤ large₂.sc.b ^ N := by
      have hk1 : (1 : ℝ) ≤ D.R.k := by exact_mod_cast (hf1.trans hfk)
      have hfk' : (D.R.f : ℝ) ≤ D.R.k := by exact_mod_cast hfk
      have h1 : (D.R.f : ℝ) ≤ (D.R.k : ℝ) * large₂.sc.b := by nlinarith
      have h2 : (D.R.k : ℝ) * large₂.sc.b ≤ ((D.R.k : ℝ) * large₂.sc.b) ^ 8 :=
        le_self_pow₀ (one_le_mul_of_one_le_of_one_le hk1 hb1) (by norm_num)
      have h3 : ((D.R.k : ℝ) * large₂.sc.b) ^ 8 ≤ large₂.sc.b ^ Cg := hkb.trans hg1
      have h4 : large₂.sc.b ^ Cg ≤ large₂.sc.b ^ N := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hb1 hCg
      linarith
    have hsq : Real.sqrt (finrank ℚ D.host.E) ≤ large₂.sc.b ^ (N + 1) := by
      have h1 : ((finrank ℚ D.host.E : ℕ) : ℝ) ≤ (large₂.sc.b ^ (N + 1)) ^ 2 := by
        rw [hfr]; push_cast
        calc 2 * (D.R.f : ℝ) ≤ 2 * large₂.sc.b ^ N := by linarith
          _ ≤ large₂.sc.b * large₂.sc.b ^ N := by nlinarith [pow_nonneg hb0.le N]
          _ = large₂.sc.b ^ (N + 1) := by ring
          _ ≤ (large₂.sc.b ^ (N + 1)) ^ 2 := le_self_pow₀ (one_le_pow₀ hb1) (by norm_num)
      calc Real.sqrt (finrank ℚ D.host.E) ≤ Real.sqrt ((large₂.sc.b ^ (N + 1)) ^ 2) := Real.sqrt_le_sqrt h1
        _ = large₂.sc.b ^ (N + 1) := Real.sqrt_sq (pow_nonneg hb0.le _)
    have hρb : (Real.sqrt (finrank ℚ D.host.E) * |(discr D.host.E : ℝ)| ^ (1 / (finrank ℚ D.host.E : ℝ))) ≤ large₂.sc.b ^ (N + 2) := by
      rw [hrdE]
      calc Real.sqrt (finrank ℚ D.host.E) * D.host.rdE ≤ large₂.sc.b ^ (N + 1) * large₂.sc.b :=
            mul_le_mul hsq hrdb (by linarith) (pow_nonneg hb0.le _)
        _ = large₂.sc.b ^ (N + 2) := by ring
    have hc1 : 1 ≤ (4 ^ (D.R.rS + 1) * (((D.R.rS + 1).factorial : ℕ) : ℝ) ^ 2 * (Real.sqrt (finrank ℚ D.host.E) * |(discr D.host.E : ℝ)| ^ (1 / (finrank ℚ D.host.E : ℝ))) ^ (2 * (D.R.rS + 1))) :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
          (one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _))))
        (one_le_pow₀ hρ1)
    have hcB := const_le hb2 D.R.rS N hρ0 hρb
    obtain ⟨hmA, hmB⟩ := minors_le D (ZhatL (lf D F0) F') Z₂ hZint hZ2 hc1 hY I J (fun τ => hbd (embS D τ) j I J)
    have hW : (large₂.sc.b ^ (D.R.m ^ 2)) * (4 ^ (D.R.rS + 1) * (((D.R.rS + 1).factorial : ℕ) : ℝ) ^ 2 * (Real.sqrt (finrank ℚ D.host.E) * |(discr D.host.E : ℝ)| ^ (1 / (finrank ℚ D.host.E : ℝ))) ^ (2 * (D.R.rS + 1))) ≤ (large₂.sc.b ^ (D.R.m ^ 2)) ^ (2 * N + 5) := by
      have e : (2 * D.R.rS + 2) ^ 2 = D.R.m ^ 2 := by rw [hm]
      calc (large₂.sc.b ^ (D.R.m ^ 2)) * (4 ^ (D.R.rS + 1) * (((D.R.rS + 1).factorial : ℕ) : ℝ) ^ 2 * (Real.sqrt (finrank ℚ D.host.E) * |(discr D.host.E : ℝ)| ^ (1 / (finrank ℚ D.host.E : ℝ))) ^ (2 * (D.R.rS + 1))) ≤ (large₂.sc.b ^ (D.R.m ^ 2)) * (large₂.sc.b ^ ((2 * D.R.rS + 2) ^ 2)) ^ (N + 4) :=
            mul_le_mul_of_nonneg_left hcB hB0
        _ = (large₂.sc.b ^ (D.R.m ^ 2)) ^ (N + 5) := by rw [e]; ring
        _ ≤ _ := pow_le_pow_right₀ hB1 (by omega)
    have hfW := final_le D (ZhatL (lf D F0) F') hb1 N hY (mul_nonneg hB0 (by linarith)) hW
    exact ⟨hmA.trans hfW, hmB.trans hfW⟩
end GlobalTheory.GramHeight

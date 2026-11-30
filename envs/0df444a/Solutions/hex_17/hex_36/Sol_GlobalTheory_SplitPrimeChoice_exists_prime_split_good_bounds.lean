-- Prove2me | solution 1 for GlobalTheory.SplitPrimeChoice.exists_prime_split_good_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T07:52:01.397579+00:00
-- url     : https://prove2.me/submissions/60f638fd-9bd5-4e3c-9898-79b0de42c077

import Mathlib
import Definitions.hex_17.hex_19.Def_Formalism_GL3MeanSquares_PrimeCountAsymptoticInProgressions
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_30.hex_e9.Def_Formalism_CyclotomicNorms_StatementI
import Definitions.hex_e8.hex_73.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RayPrimes
import Definitions.hex_14.hex_a2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExplZeta_63546cc11c238c13
import Definitions.hex_3d.hex_8f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExplChi_835b5c3e5944dd1c
import Definitions.hex_51.hex_30.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__LogDerOne_a1ce1da79bfc3842
import Definitions.hex_5d.hex_26.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ZeroCount_7adbd364936f9fe0
import Definitions.hex_b4.hex_6d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__IsExcRat_5b5b692fee064c30
import Definitions.hex_df.hex_f3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__PageThm_f2e9c9300440fc89
import Definitions.hex_84.hex_90.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__Jutila_fbdb89691f60b7b2
import Definitions.hex_20.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BadCharsCountOfDensity
import Definitions.hex_5d.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GChiApproximationSumStatement
import Definitions.hex_60.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CardPrimesResidueGeRpow
import Definitions.hex_88.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MultiplicativeWeightPrimeSumStatement
import Definitions.hex_6b.hex_84.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KroneckerTwoNegEqJacobiSymTwo
import Definitions.hex_c6.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqOfEqOnCoprime
import Definitions.hex_15.hex_02.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPrimeSevenModSixteenGood
import Theorems.hex_71.hex_4f.Thm_GlobalTheory_SplitPrimeChoice_exists_small_pair
import Theorems.hex_c3.hex_2f.Thm_GlobalTheory_SplitPrimeChoice_exists_modulus
import Theorems.hex_41.hex_df.Thm_GlobalTheory_SplitPrimeChoice_kronSym_eq_one_of_dvd
import Theorems.hex_2f.hex_32.Thm_GlobalTheory_SplitPrimeChoice_kronSym_two_eq_one
import Theorems.hex_09.hex_13.Thm_GlobalTheory_SplitPrimeChoice_sizes
import Theorems.hex_0e.hex_66.Thm_GlobalTheory_SplitPrimeChoice_exists_bad_set
import Theorems.hex_03.hex_5c.Thm_GlobalTheory_SplitPrimeChoice_boundsAtX_of_good
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_36.hex_93.Thm_GlobalTheory_FewBadChars_badChars_count_of_density
import Theorems.hex_22.hex_36.Thm_GlobalTheory_Mem_An_card_primes_residue_ge_rpow
import Theorems.hex_79.hex_26.Thm_GlobalTheory_T_g_chi_approximation_sum
import Theorems.hex_dc.hex_0d.Thm_GlobalTheory_T_multiplicative_weight_prime_sum
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow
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
open Finset ArithmeticFunction NumberField IsDedekindDomain Filter Topology GlobalTheory.Mem.An Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.SplitPrimeChoice
set_option maxHeartbeats 1000000
namespace GlobalTheory.SplitPrimeChoice
theorem _root_.solution : GlobalTheory.Mem.An.ExplZeta → GlobalTheory.Mem.An.ExplChi → GlobalTheory.Mem.An.LogDerOne → GlobalTheory.Mem.An.ZeroCount → Formalism.ZeroFreeDirichlet.ZFRDirichlet → GlobalTheory.Mem.An.TZRat → GlobalTheory.Mem.An.PageThm → GlobalTheory.Mem.An.Jutila → ∀ eps : ℝ, 0 < eps → eps < 1 / 52 → ∃ x₀ C : ℝ, 0 < C ∧ ∀ x : ℝ, x₀ ≤ x → ∀ q : ℕ, q.Prime → q % 8 = 3 → Real.sqrt (GlobalTheoryTheory.X1 x eps) < q → (q : ℝ) ≤ GlobalTheoryTheory.X1 x eps → ∃ d : ℕ, d.Prime ∧ d % 16 = 7 ∧ Real.sqrt (GlobalTheoryTheory.X2 x eps) < d ∧ (d : ℝ) ≤ GlobalTheoryTheory.X2 x eps ∧ GlobalTheoryTheory.kronSym (-(d : ℤ)) q = 1 ∧ (∀ p : ℕ, p.Prime → (p : ℝ) ≤ x ^ (eps / 5) → GlobalTheoryTheory.kronSym (-(d : ℤ)) p = 1) ∧ (∀ i k : Fin 2, GoodAllFor (8 * GlobalTheoryTheory.X1 x eps * GlobalTheoryTheory.X2 x eps) (fun a => GlobalTheoryTheory.chi8 a ^ k.1 * GlobalTheoryTheory.chDir d a * GlobalTheoryTheory.psDir q a ^ i.1) (8 * q * d)) ∧ BoundsAtX x eps C (GlobalTheoryTheory.chDir d) (8 * q * d) ∧ BoundsAtX x eps C (fun a => GlobalTheoryTheory.chDir d a * GlobalTheoryTheory.psDir q a) (8 * q * d) := by
  intro p1 p2 p3 p4 p5 p6 p7 p8 eps he he'
  obtain ⟨C₁, hC₁, Hbad⟩ := GlobalTheory.FewBadChars.badChars_count_of_density p8
  obtain ⟨x₁, C, hC, Htail⟩ := GlobalTheory.T.g_chi_approximation_sum p1 p2 p3 p4 p5 eps he he'
  obtain ⟨x₂, Hcard⟩ := GlobalTheory.Mem.An.card_primes_residue_ge_rpow p6 eps he he'
  obtain ⟨x₃, C₃, Hms⟩ := GlobalTheory.T.multiplicative_weight_prime_sum p6 p7 p5 eps he he'
  obtain ⟨x₀, H₀⟩ := eventually_atTop.1 ((sizes eps C₃ C₁ he).and ((eventually_ge_atTop x₁).and
    ((eventually_ge_atTop x₂).and (eventually_ge_atTop x₃))))
  refine ⟨x₀, C, hC, fun x hx q hq hq8 hq1 hq2 => ?_⟩
  obtain ⟨⟨s1, s2, s3, s4, s5, s6, s7⟩, hx1, hx2, hx3⟩ := H₀ x hx
  have hx0 : 0 < x := by linarith
  have hx1' : 1 ≤ x := by linarith
  have hq4 : q % 4 = 3 := by omega
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have h65 : x ^ (eps / 6) ≤ x ^ (eps / 5) := Real.rpow_le_rpow_of_exponent_le hx1' (by linarith)
  have h4 : x ^ (eps / 4) = x ^ (eps / 5) * x ^ (eps / 20) := by
    rw [← Real.rpow_add hx0]; congr 1; ring
  unfold GlobalTheoryTheory.X1 at hq1 hq2
  unfold GlobalTheoryTheory.X1 GlobalTheoryTheory.X2
  rw [← Real.exp_half] at hq1
  set y := x ^ (eps / 5) with hy
  set L := Real.log x with hL
  have hL2 : 4 ≤ L ^ 2 := by nlinarith
  have hyL : 4 * y ≤ y * L ^ 2 := by nlinarith
  have hl2 := Real.log_two_lt_d9
  have hl2' := Real.log_two_gt_d9
  have hl8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
  have hl16 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
  have hl4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num

  obtain ⟨M, hM2, hMq, hMp, hMd, hMle⟩ := exists_modulus ⌊y⌋₊ q hq (by omega)
  have hM0 : 0 < M := by omega
  have hM0' : (0 : ℝ) < M := by exact_mod_cast hM0
  have hcop : Nat.Coprime (8 * M - 1) (16 * M) := by
    have h1 : Nat.Coprime (8 * M - 1) (8 * M) := by
      have : 8 * M = (8 * M - 1) + 1 := by omega
      conv_rhs => rw [this]
      simp
    have h2 : Nat.Coprime (8 * M - 1) 2 := Nat.coprime_two_right.2 (Nat.odd_iff.2 (by omega))
    have := Nat.Coprime.mul_right h2 h1
    rwa [← mul_assoc] at this
  have hqz : x ^ (400 : ℝ) < q := by
    refine lt_of_le_of_lt ?_ hq1
    rw [Real.rpow_def_of_pos hx0]
    exact Real.exp_le_exp.2 (by linarith)
  have hprimes : ∀ p : ℕ, p.Prime → p ∣ 16 * M → (p : ℝ) ≤ y ∨ x ^ (400 : ℝ) < p := by
    intro p hp hd
    rcases (Nat.Prime.dvd_mul hp).1 hd with h | h
    · have h' : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 4 from h)
      have : (p : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_dvd two_pos h'
      exact Or.inl (by linarith)
    · rcases hMd p hp h with h' | rfl
      · exact Or.inl ((Nat.le_floor_iff (by linarith)).1 h')
      · exact Or.inr hqz
  have hlogm : (1 / 4) * L ^ 2 * Real.log ((16 * M : ℕ) : ℝ) ≤ Real.log (Real.exp (y * L ^ 2)) := by
    have h1 : (M : ℝ) ≤ q * 4 ^ ⌊y⌋₊ := by exact_mod_cast hMle
    have h2 := Real.log_le_log hM0' h1
    rw [Real.log_mul hq0.ne' (by positivity), Real.log_pow] at h2
    have h3 : Real.log q ≤ y := (Real.log_le_iff_le_exp hq0).2 hq2
    have h5 : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le (by linarith)
    have h6 : (⌊y⌋₊ : ℝ) * Real.log 4 ≤ y * 1.4 :=
      mul_le_mul h5 (by linarith) (by linarith) (by linarith)
    rw [Real.log_exp, Nat.cast_mul, Real.log_mul (by norm_num) hM0'.ne', Nat.cast_ofNat]
    have h7 : Real.log 16 + Real.log M ≤ 4 * y := by linarith
    have h8 := mul_le_mul_of_nonneg_left h7 (sq_nonneg L)
    linarith
  have hlogX : x ^ (eps / 6) ≤ Real.log (Real.exp (y * L ^ 2)) := by
    rw [Real.log_exp]; linarith
  have hP := Hcard x hx2 (16 * M) (8 * M - 1) (by omega) hcop _ (Real.exp_pos _) hlogm hlogX
  have hms := fun i : Fin 2 => Hms x hx3 (16 * M) (8 * M - 1) (Dvd.intro (2 * M) (by ring)) (by omega) hcop
    (by omega) hprimes _ (Real.exp_pos _) hlogm hlogX (fun n => ((jacobiSym (n : ℤ) q : ℤ) : ℂ) ^ i.1)
    (by simp) (fun m n => by rw [Nat.cast_mul, jacobiSym.mul_left, Int.cast_mul, mul_pow])
    (fun n => by
      rw [norm_pow]
      refine pow_le_one₀ (norm_nonneg _) ?_
      rcases jacobiSym.trichotomy (n : ℤ) q with h | h | h <;> simp [h])

  set Q := 8 * Real.exp y * Real.exp (y * L ^ 2) with hQ
  have hQ0 : 0 < Q := by positivity
  have hlogQ : Real.log Q = Real.log 8 + y + y * L ^ 2 := by
    rw [hQ, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_exp, Real.log_exp]
  have hQ3 : 3 ≤ Q := by
    have := Real.log_le_sub_one_of_pos hQ0
    linarith
  obtain ⟨B, hB, HB⟩ := exists_bad_set Q _ (by positivity) (Hbad Q hQ3) q hq hq4
  have hBP : 2 * (B.card : ℝ) < (Formalism.HermitianLattices.GL2PrimeSums.PP (16 * M) (8 * M - 1) (Real.exp (y * L ^ 2))).card := by
    refine lt_of_lt_of_le ?_ hP
    have h1 : 8 * C₁ < Real.exp y := by
      have := Real.add_one_le_exp y
      linarith
    have h2 : 0 < Q ^ ((1 : ℝ) / 4) := by positivity
    have h3 : Real.exp y * Q ^ ((1 : ℝ) / 4) ≤ Real.exp (y * L ^ 2) ^ ((9 : ℝ) / 10) := by
      rw [Real.rpow_def_of_pos hQ0, ← Real.exp_mul, ← Real.exp_add, hlogQ]
      exact Real.exp_le_exp.2 (by linarith)
    have h5 := mul_lt_mul_of_pos_right h1 h2
    linarith
  have hT : 4 * (C₃ * x * L) ≤ (x ^ ((1 : ℝ) / 2 + eps) / 2) ^ 2 := by
    have h1 : (x ^ ((1 : ℝ) / 2 + eps)) ^ 2 = x * x ^ (2 * eps) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le, mul_comm x, ← Real.rpow_add_one hx0.ne']
      congr 1; push_cast; ring
    have h2 := mul_le_mul_of_nonneg_left s6 hx0.le
    rw [div_pow, h1]
    linarith
  obtain ⟨d, hdP, hdB, hd0, hd1⟩ := exists_small_pair _ B _ _ _ _ (by positivity) hBP (hms 0) (hms 1) hT
  obtain ⟨hdI, hd, hdm⟩ := mem_filter.1 hdP
  obtain ⟨hdl, hdu⟩ := mem_Ioc.1 hdI
  have hdl' : Real.sqrt (Real.exp (y * L ^ 2)) < d := (Nat.floor_lt (Real.sqrt_nonneg _)).1 hdl
  have hdu' : (d : ℝ) ≤ Real.exp (y * L ^ 2) := (Nat.le_floor_iff (Real.exp_pos _).le).1 hdu
  have hd16 : d % 16 = 7 := by
    have : d % 16 = (8 * M - 1) % 16 := hdm.of_mul_right M
    omega
  have hMdvd : M ∣ d + 1 := by
    have h1 : d + 1 ≡ 8 * M - 1 + 1 [MOD M] := (hdm.of_mul_left 16).add_right 1
    rw [show 8 * M - 1 + 1 = 8 * M by omega] at h1
    exact (Nat.modEq_zero_iff_dvd.1 (h1.trans (Nat.modEq_zero_iff_dvd.2 (dvd_mul_left M 8))))
  have hqd : q ≠ d := by
    rintro rfl
    rw [← Real.exp_half] at hdl'
    have := Real.exp_lt_exp.1 (hdl'.trans_le hq2)
    linarith
  have hgood := HB d hd (by omega) hqd (by rw [hQ]; gcongr) hdB
  have hxe : x ^ eps ≤ x ^ ((1 : ℝ) / 2 + eps) / 2 := by
    rw [Real.rpow_add hx0, ← Real.sqrt_eq_rpow]
    have h1 : 2 ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by linarith)
    have h2 : 0 < x ^ eps := by positivity
    have h3 := mul_le_mul_of_nonneg_right h1 h2.le
    linarith
  have htail := fun (N : ℕ) (_ : NeZero N) (χ : DirichletCharacter ℂ N) =>
    Htail x hx1 Q N χ hQ0 (by linarith) (by
      have h1 := mul_le_mul_of_nonneg_left s5 (show 0 ≤ y by linarith)
      rw [h4, hlogQ]; linarith)
  refine ⟨d, hd, hd16, hdl', hdu', kronSym_eq_one_of_dvd d q (by omega) (hMq.trans hMdvd), ?_, hgood,
    boundsAtX_of_good x eps C Q q d hq hd hq4 (by omega) hqd 0 _ (by simp) hxe (hgood 0 0) htail hd0,
    boundsAtX_of_good x eps C Q q d hq hd hq4 (by omega) hqd 1 _ (by simp) hxe (hgood 1 0) htail hd1⟩
  intro p hp hpy
  by_cases h2 : p = 2
  · subst h2
    exact kronSym_two_eq_one d (by omega)
  · exact kronSym_eq_one_of_dvd d p (Nat.odd_iff.1 (hp.odd_of_ne_two h2))
      ((hMp p hp h2 (Nat.le_floor hpy)).trans hMdvd)
end GlobalTheory.SplitPrimeChoice

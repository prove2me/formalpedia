-- Prove2me | Definitions.hex_78.hex_08.Def_VSubmissionRecordOneNinthAdaptiveMesh
-- name    : VSubmissionRecordOneNinthAdaptiveMesh
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T08:37:40.061912+00:00
-- url     : https://prove2.me/theorems/780854a1-dc0b-56a3-8220-8eea022f875b
-- title:
--   Van der Waerden module Submission.Record.OneNinthAdaptiveMesh
-- statement:
--   Module `Submission.Record.OneNinthAdaptiveMesh` of the uniform van der Waerden lower-bound construction (anchored repeats; every real coefficient c<1/8 works with a threshold uniform in the number of colors). Definitions and proved lemmas from mvp593/math van-der-waerden, retargeted to Lean v4.33.1.
-- source:
--   mvp593/math van-der-waerden/publish (Apache-2.0). Retargeted v4.34.1->v4.33.1 (Basic imports, ite/dite/prod renames incl. GroupWithZero import, convert and gcongr fixes).

import Definitions.hex_7f.hex_21.Def_VSubmissionRecordOneNinthPrimeScale
import Definitions.hex_b3.hex_d7.Def_VSubmissionRecordParameters
import Definitions.hex_19.hex_ec.Def_VSubmissionRecordOneNinthKeyWordEntropy
import Definitions.hex_c1.hex_79.Def_VSubmissionRecordGlobalKeySpace
import Definitions.hex_0e.hex_9f.Def_VSubmissionRecordKeyTwo
import Definitions.hex_bd.hex_62.Def_VSubmissionOAICombinatoricsProgressionColoringScalarAdaptiveMesh
import Definitions.hex_48.hex_1a.Def_VSubmissionOAICombinatoricsProgressionColoringDilation
import Definitions.hex_cd.hex_9f.Def_VSubmissionOAICombinatoricsProgressionColoringKeyMultiplicity
import Definitions.hex_36.hex_03.Def_VSubmissionOAICombinatoricsProgressionColoringConstructionArithmetic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

namespace OAI.QuantitativeVanDerWaerden

set_option linter.unusedSectionVars false
variable [cfg : FixedCoeff]

open Filter

/-- Adaptive scalar mesh using the one-ninth scale's actual dimension. -/
noncomputable def OneNinthPrimeScale.mesh {k : ℕ} (s : OneNinthPrimeScale k) : AdaptiveMesh := by
  have hk : 0 < k := Nat.lt_of_lt_of_le (by decide : 0 < 3) s.k_lower
  have hD : 0 < s.D := by
    rw [s.hD]
    exact Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by exact_mod_cast hk) _)
  have hq : (2 : ℝ) ≤ s.q := by exact_mod_cast s.two_le
  have hqpos : (0 : ℝ) < s.q := by linarith
  have hDpos : 0 < s.D := by
    rw [s.hD]
    exact Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by exact_mod_cast hk) _)
  have hpow : (4 : ℝ) ≤ (s.q : ℝ) ^ (s.D + 1) := by
    calc
      (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ (s.q : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) hq 2
      _ ≤ (s.q : ℝ) ^ (s.D + 1) :=
        pow_le_pow_right₀ (by linarith [hq]) (by omega)
  refine {
    H := Parameters.meshScale k
    alpha := 1 / (s.q : ℝ) ^ (s.D + 1)
    H_pos := Parameters.meshScale_pos hk
    H_le := Parameters.selected_meshScale_le_eighth s.k_lower
    alpha_pos := by positivity
    alpha_le := one_div_le_one_div_of_le (by norm_num) hpow
  }

namespace OneNinthPrimeScale

variable {k : ℕ} (s : OneNinthPrimeScale k)

theorem mesh_radius_le : (s.mesh).R ≤ ((s.D : ℝ) + 1) * Real.log s.q := by
  have hqpos : (0 : ℝ) < s.q := by have h := s.two_le; exact_mod_cast (by omega : 0 < s.q)
  have hDpos : 0 < s.D := by
    rw [s.hD]
    exact Nat.ceil_pos.mpr (Real.rpow_pos_of_pos
      (by exact_mod_cast (Nat.lt_of_lt_of_le (by decide : 0 < 3) s.k_lower)) _)
  have hqpow : (4 : ℝ) ≤ (s.q : ℝ) ^ (s.D + 1) := by
    calc
      (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ (s.q : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast s.two_le) 2
      _ ≤ (s.q : ℝ) ^ (s.D + 1) :=
        pow_le_pow_right₀ (by linarith [show (2 : ℝ) ≤ s.q by exact_mod_cast s.two_le]) (by omega)
  have harg : 1 / (2 * (s.mesh).alpha) = (s.q : ℝ) ^ (s.D + 1) / 2 := by
    simp [OneNinthPrimeScale.mesh]
    field_simp
  change Real.log (1 + 1 / (2 * (s.mesh).alpha)) ≤ _
  rw [harg]
  have hle : 1 + (s.q : ℝ) ^ (s.D + 1) / 2 ≤ (s.q : ℝ) ^ (s.D + 1) := by
    nlinarith
  calc
    Real.log (1 + (s.q : ℝ) ^ (s.D + 1) / 2) ≤
        Real.log ((s.q : ℝ) ^ (s.D + 1)) :=
      Real.log_le_log (by positivity) hle
    _ = ((s.D : ℝ) + 1) * Real.log s.q := by
      rw [Real.log_pow]
      norm_num

theorem eventually_dimension_le_k :
    ∀ᶠ k : ℕ in atTop, ∀ s : OneNinthPrimeScale k, s.D ≤ k := by
  have hpow := Scaling.eventually_rpow_le (a := fcA) (b := 1)
    (C := 1) (eps := (1 / 2 : ℝ)) (by linarith [fcAlt, fcApos]) (by norm_num) (by norm_num)
  have hhalf := Scaling.eventually_rpow_le (a := 0) (b := 1)
    (C := 1) (eps := (1 / 2 : ℝ)) (by linarith [fcAlt, fcApos]) (by norm_num) (by norm_num)
  filter_upwards [hpow, hhalf] with k hpow hhalf
  intro s
  have hceil : (s.D : ℝ) < (k : ℝ) ^ (fcA : ℝ) + 1 := by
    rw [s.hD]
    exact Nat.ceil_lt_add_one (Real.rpow_nonneg (Nat.cast_nonneg k) _)
  have hkhalf : (1 : ℝ) ≤ (1 / 2 : ℝ) * k := by
    simpa [Real.rpow_zero, Real.rpow_one] using hhalf
  have hpow' : (k : ℝ) ^ (fcA : ℝ) ≤ (1 / 2 : ℝ) * k := by
    simpa [Real.rpow_one] using hpow
  have hbound : (k : ℝ) ^ (fcA : ℝ) + 1 ≤ k := by
    calc
      _ ≤ (1 / 2 : ℝ) * k + (1 / 2 : ℝ) * k := add_le_add hpow' hkhalf
      _ = k := by ring
  have hlt : (s.D : ℝ) < k := lt_of_lt_of_le hceil hbound
  exact_mod_cast (Nat.le_of_lt (by exact_mod_cast hlt))

theorem eventually_mesh_label_card_le :
    ∀ᶠ k : ℕ in atTop, ∀ s : OneNinthPrimeScale k,
      Fintype.card s.mesh.Label ≤ k ^ 4 := by
  have hD := Scaling.eventually_rpow_le (a := 0) (b := fcA)
    (C := 10) (eps := 1) (by linarith [fcAlt, fcApos]) (by norm_num) (by norm_num)
  have hqpow := Scaling.eventually_rpow_le (a := 0) (b := (1 - fcA))
    (C := 5) (eps := (1 / 20 : ℝ)) (by linarith [fcAlt, fcApos]) (by norm_num) (by norm_num)
  have hlog := Scaling.eventually_rpow_log_le (a := 0) (b := 1)
    (C := 1) (eps := (1 / 4 : ℝ)) (by linarith [fcAlt, fcApos]) (by norm_num) (by norm_num)
  filter_upwards [hD, hqpow, hlog] with k hD hqpow hlog
  intro s
  have hkR : (3 : ℝ) ≤ k := by exact_mod_cast s.k_lower
  have hk1 : (1 : ℝ) ≤ k := by linarith
  have hpow49 : 1 ≤ (k : ℝ) ^ (fcA : ℝ) :=
    Real.one_le_rpow hk1 fcApos.le
  have hDceil : (s.D : ℝ) < (k : ℝ) ^ (fcA : ℝ) + 1 := by
    rw [s.hD]
    exact Nat.ceil_lt_add_one (Real.rpow_nonneg (Nat.cast_nonneg k) _)
  have hlarge : 10 ≤ (k : ℝ) ^ (fcA : ℝ) := by
    simpa only [Real.rpow_zero, mul_one, one_mul] using hD
  have hDplus : (s.D : ℝ) + 1 ≤ 2 * (k : ℝ) ^ (fcA : ℝ) := by
    have hx : (k : ℝ) ^ (fcA : ℝ) + 2 ≤
        2 * (k : ℝ) ^ (fcA : ℝ) := by
      have htwo : (2 : ℝ) ≤ (k : ℝ) ^ (fcA : ℝ) :=
        le_trans (by norm_num) hlarge
      have hsum : (2 : ℝ) + (k : ℝ) ^ (fcA : ℝ) ≤
          (k : ℝ) ^ (fcA : ℝ) + (k : ℝ) ^ (fcA : ℝ) :=
        add_le_add_left htwo _
      calc
        _ = 2 + (k : ℝ) ^ (fcA : ℝ) := by ring
        _ ≤ _ := hsum
        _ = _ := by ring
    have hstep : (s.D : ℝ) + 1 < (k : ℝ) ^ (fcA : ℝ) + 2 := by linarith [hDceil]
    exact le_of_lt (lt_of_lt_of_le hstep hx)
  have hklog : 0 ≤ Real.log k := Real.log_nonneg (by
    exact_mod_cast (Nat.le_trans (by decide : 1 ≤ 3) s.k_lower))
  have hqsmall : 5 ≤ (1 / 20 : ℝ) * (k : ℝ) ^ ((1 - fcA) : ℝ) := by
    simpa only [Real.rpow_zero, mul_one, one_mul] using hqpow
  have hqLogTight : Real.log s.q ≤ (1 / 5 : ℝ) * (k : ℝ) ^ ((1 - fcA) : ℝ) * Real.log k := by
    have hadd := mul_le_mul_of_nonneg_right hqsmall hklog
    have hqLog := s.log_upper
    linarith [mul_le_mul_of_nonneg_right (show fcC ≤ 3/20 by linarith [fcClt]) (show 0 ≤ (k : ℝ) ^ (1 - fcA) * Real.log k by positivity)]
  have hp : (k : ℝ) ^ (fcA : ℝ) * (k : ℝ) ^ ((1 - fcA) : ℝ) = k := by
    rw [← Real.rpow_add (by positivity : (0 : ℝ) < k)]
    have hexp : (fcA : ℝ) + (1 - fcA) = 1 := by ring
    rw [hexp, Real.rpow_one]
  have hRsmall : (s.mesh).R ≤ (2 / 5 : ℝ) * (k : ℝ) * Real.log k := by
    calc
      (s.mesh).R ≤ ((s.D : ℝ) + 1) * Real.log s.q := s.mesh_radius_le
      _ ≤ ((s.D : ℝ) + 1) * ((1 / 5 : ℝ) * (k : ℝ) ^ ((1 - fcA) : ℝ) * Real.log k) :=
        mul_le_mul_of_nonneg_left hqLogTight (by positivity)
      _ ≤ (2 * (k : ℝ) ^ (fcA : ℝ)) *
          ((1 / 5 : ℝ) * (k : ℝ) ^ ((1 - fcA) : ℝ) * Real.log k) := by
        apply mul_le_mul_of_nonneg_right hDplus
        positivity
      _ = (2 / 5 : ℝ) * (k : ℝ) * Real.log k := by
        calc
          _ = (2 / 5 : ℝ) * ((k : ℝ) ^ (fcA : ℝ) * (k : ℝ) ^ ((1 - fcA) : ℝ)) * Real.log k := by ring
          _ = _ := by rw [hp]
  have hceil : ((s.mesh).m : ℝ) < (s.mesh).R / (s.mesh).H + 1 :=
    Nat.ceil_lt_add_one (div_nonneg (AdaptiveMesh.R_pos (s.mesh)).le (s.mesh).H_pos.le)
  have hH : (s.mesh).H = 1 / (k : ℝ) ^ 2 := rfl
  have hcard : (Fintype.card s.mesh.Label : ℝ) = 2 * (s.mesh).m := by
    simp only [AdaptiveMesh.card_label, Nat.cast_mul, Nat.cast_ofNat]
  have hlabels : (Fintype.card s.mesh.Label : ℝ) <
      (4 / 5 : ℝ) * (k : ℝ) ^ 3 * Real.log k + 2 := by
    rw [hcard]
    have hceil2 : 2 * (s.mesh).m < 2 * ((s.mesh).R / (s.mesh).H) + 2 := by
      nlinarith [hceil]
    have hkpos : (0 : ℝ) < k := by linarith
    have hratio : (s.mesh).R / (1 / (k : ℝ) ^ 2) = (k : ℝ) ^ 2 * (s.mesh).R := by
      field_simp
    rw [hH, hratio] at hceil2
    have hRmul := mul_le_mul_of_nonneg_left hRsmall (sq_nonneg (k : ℝ))
    nlinarith [hceil2, hRmul]
  have hlogsmall : Real.log k ≤ (1 / 4 : ℝ) * k := by
    simpa [Real.rpow_zero, Real.rpow_one] using hlog
  have hk4 : (81 : ℝ) ≤ (k : ℝ) ^ 4 := by
    have h := pow_le_pow_left₀ (by norm_num) hkR 4
    norm_num at h
    exact h
  have hfinal : (Fintype.card s.mesh.Label : ℝ) ≤ (k : ℝ) ^ 4 := by
    have hbound : (Fintype.card s.mesh.Label : ℝ) <
        (1 / 5 : ℝ) * (k : ℝ) ^ 4 + 2 := by
      calc
        _ < (4 / 5 : ℝ) * (k : ℝ) ^ 3 * Real.log k + 2 := hlabels
        _ ≤ _ := by
          have hlogterm := mul_le_mul_of_nonneg_left hlogsmall
            (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 5) (pow_nonneg (show (0 : ℝ) ≤ k by positivity) 3))
          nlinarith [hlogterm]
    nlinarith [hbound, hk4]
  exact_mod_cast hfinal

set_option linter.style.haveILetI false in
theorem affineProgressions_nonempty_of_coprime (dilation : ℕ)
    (hcop : Nat.Coprime dilation (s.q ^ s.D)) :
    (CyclicColoring.affineProgressions s.q s.D dilation k).Nonempty := by
  have hqsmall : 2 * k < s.q := by
    calc
      2 * k < s.P := s.prime_lower
      _ ≤ s.q := by
        rw [s.q_eq_pow]
        exact Nat.le_self_pow (n := s.e) (Nat.ne_of_gt s.exponent_pos) s.P
  have hDpos : 0 < s.D := by
    rw [s.hD]
    exact Nat.ceil_pos.mpr (Real.rpow_pos_of_pos
      (by exact_mod_cast (Nat.lt_of_lt_of_le (by decide : 0 < 3) s.k_lower)) _)
  have hN : k < s.q ^ s.D := by
    have hqN : s.q ≤ s.q ^ s.D :=
      Nat.le_self_pow (n := s.D) (Nat.ne_of_gt hDpos) s.q
    exact lt_of_lt_of_le (by omega : k < s.q) hqN
  have hk3 : 3 ≤ k := s.k_lower
  have hNgt : 1 < s.q ^ s.D := by omega
  letI : Fact (1 < s.q ^ s.D) := ⟨hNgt⟩
  have hu : IsUnit (dilation : ZMod (s.q ^ s.D)) :=
    (ZMod.isUnit_iff_coprime _ _).mpr hcop
  let u : (ZMod (s.q ^ s.D))ˣ := hu.unit
  let d : CyclicGroup s.q s.D := (u⁻¹ : (ZMod (s.q ^ s.D))ˣ)
  have hdil : (dilation : ZMod (s.q ^ s.D)) * d = 1 := by
    calc
      _ = (u : ZMod (s.q ^ s.D)) * (u⁻¹ : (ZMod (s.q ^ s.D))ˣ) := by
        rw [← hu.unit_spec]
      _ = 1 := by rw [← Units.val_mul]; simp
  let ad : CyclicGroup s.q s.D × CyclicGroup s.q s.D := (0, d)
  refine ⟨ad, (CyclicColoring.mem_affineProgressions ad).2 ⟨?_, ?_⟩⟩
  · change d ≠ 0
    intro hd0
    have hone : (1 : ZMod (s.q ^ s.D)) = 0 := by rw [← hdil, hd0]; simp
    have hdiv : s.q ^ s.D ∣ 1 :=
      (ZMod.natCast_eq_zero_iff 1 _).mp (by exact_mod_cast hone)
    have hNle : s.q ^ s.D ≤ 1 := Nat.le_of_dvd (by norm_num) hdiv
    have hk : 3 ≤ k := s.k_lower
    omega
  · refine ⟨fun _ => 0, fun i => 1 / (s.q : ℝ) ^ (i.val + 1), ?_⟩
    intro j
    funext i
    have hjN : j.val < s.q ^ s.D := lt_trans j.isLt hN
    have hprog : (dilation : ZMod (s.q ^ s.D)) *
        ((j.val : ZMod (s.q ^ s.D)) * d) = (j.val : ZMod (s.q ^ s.D)) := by
      calc
        _ = ((dilation : ZMod (s.q ^ s.D)) * d) * (j.val : ZMod (s.q ^ s.D)) := by ring
        _ = (j.val : ZMod (s.q ^ s.D)) := by rw [hdil]; simp
    have hden : s.q ≤ s.q ^ (i.val + 1) :=
      Nat.le_self_pow (n := i.val + 1) (by omega) s.q
    have hsmall : (j.val : ℝ) / (s.q : ℝ) ^ (i.val + 1) < 1 / 2 := by
      have hjk : (j.val : ℝ) < k := by exact_mod_cast j.isLt
      have hqR : (2 * (k : ℝ)) < s.q := by exact_mod_cast hqsmall
      have hdenR : (s.q : ℝ) ≤ (s.q : ℝ) ^ (i.val + 1) := by exact_mod_cast hden
      have hjq : 2 * (j.val : ℝ) < (s.q : ℝ) := by nlinarith
      have hdenpos : (0 : ℝ) < (s.q : ℝ) ^ (i.val + 1) := by
        exact pow_pos (by linarith : (0 : ℝ) < s.q) _
      apply (div_lt_iff₀ hdenpos).2
      have hhalfden := mul_le_mul_of_nonneg_left hdenR (by norm_num : (0 : ℝ) ≤ 1 / 2)
      nlinarith [hhalfden]
    simp only [ad, yRep, zero_add]
    rw [hprog]
    rw [ZMod.val_natCast_of_lt hjN]
    rw [centered_eq_of_mem (by
      have hnonneg : (0 : ℝ) ≤ (j.val : ℝ) / (s.q : ℝ) ^ (i.val + 1) := by positivity
      linarith) hsmall]
    simp [div_eq_mul_inv]

theorem affineProgressions_nonempty :
    (CyclicColoring.affineProgressions s.q s.D 1 k).Nonempty := by
  apply s.affineProgressions_nonempty_of_coprime 1
  simp [Nat.Coprime]

/-- The endpoint short-run cutoff is eventually strictly below the requested
progression length. -/
theorem eventually_fixedScale_lt_k :
    ∀ᶠ k : ℕ in atTop, fixedScale k < k := by
  filter_upwards [eventually_fixedScale_sq_lt_k] with k h
  exact lt_of_le_of_lt (Nat.le_self_pow (by decide : 2 ≠ 0) _) h

/-- The uniform short-run cutoff from the endpoint argument is the relevant
period horizon for the one-ninth outer coloring. It is smaller than the
ambient length eventually, unlike the square of the exponent dimension. -/
theorem runCode_dilation_coprime (hscale : fixedScale k < k) :
    Nat.Coprime
      (OAI.QuantitativeVanDerWaerden.dilation (fixedScale k) k)
      (s.q ^ s.D) := by
  rw [s.q_eq_pow, ← pow_mul]
  have hk2 : k < 2 * k := by nlinarith [s.k_lower]
  have hkP : k < s.P := lt_trans hk2 s.prime_lower
  have hlarge : fixedScale k < s.P := lt_trans hscale hkP
  exact OAI.QuantitativeVanDerWaerden.dilation_coprime_prime_pow
    (h₀ := fixedScale k) (M := k)
    (P := s.P) (a := s.e * s.D) s.prime hlarge

theorem runCode_dilation_kills_short_period (hscale : fixedScale k ≤ k)
    {h : ℕ} (hh : 0 < h) (hshort : h ≤ fixedScale k) :
    h ∣ OAI.QuantitativeVanDerWaerden.dilation (fixedScale k) k := by
  have hmax : h ≤ 2 * k := by omega
  exact OAI.QuantitativeVanDerWaerden.short_period_dvd_dilation hh hshort hmax

theorem runCode_affineProgressions_nonempty (hscale : fixedScale k < k) :
    (CyclicColoring.affineProgressions s.q s.D
      (OAI.QuantitativeVanDerWaerden.dilation (fixedScale k) k) k).Nonempty := by
  exact s.affineProgressions_nonempty_of_coprime _ (s.runCode_dilation_coprime hscale)

theorem runCode_dilation_key_fiber_card_le_two (hscale : fixedScale k < k)
    (a d : CyclicGroup s.q s.D) (hd : d ≠ 0)
    (key : (Fin s.D → s.mesh.Label) × ℤ) :
    (Finset.univ.filter (fun j : Fin k =>
      perturbationKey s.mesh s.q s.D
        (OAI.QuantitativeVanDerWaerden.dilation (fixedScale k) k)
        (a + (j.val : CyclicGroup s.q s.D) * d) = key)).card ≤ 2 := by
  have hk2 : k < 2 * k := by nlinarith [s.k_lower]
  have hkP : k ≤ s.P := le_of_lt (lt_trans hk2 s.prime_lower)
  have hunit := s.runCode_dilation_coprime hscale
  have hsmall : 2 * (k : ℝ) * s.mesh.H < 1 := by
    change 2 * (k : ℝ) * OAI.QuantitativeVanDerWaerden.Parameters.meshScale k < 1
    exact OAI.QuantitativeVanDerWaerden.ConstructionModel.affine_box_small s.k_lower
  exact OAI.QuantitativeVanDerWaerden.perturbationKey_fin_fiber_card_le_two
    s.mesh s.prime hkP hunit hsmall a d hd key

theorem source_dilation_kills_small_period (hD2 : s.D ^ 2 < k)
    {h : ℕ} (hh : 0 < h) (hshort : h ≤ s.D ^ 2) :
    h ∣ OAI.QuantitativeVanDerWaerden.dilation (s.D ^ 2) k := by
  apply OAI.QuantitativeVanDerWaerden.short_period_dvd_dilation hh hshort
  have hk2 : k < 2 * k := by nlinarith [s.k_lower]
  omega

theorem source_dilation_coprime (hD2 : s.D ^ 2 < k) :
    Nat.Coprime (OAI.QuantitativeVanDerWaerden.dilation (s.D ^ 2) k) (s.q ^ s.D) := by
  rw [s.q_eq_pow, ← pow_mul]
  have hk2 : k < 2 * k := by nlinarith [s.k_lower]
  have hkP : k < s.P := lt_trans hk2 s.prime_lower
  have hlarge : s.D ^ 2 < s.P := lt_trans hD2 hkP
  exact OAI.QuantitativeVanDerWaerden.dilation_coprime_prime_pow
    (h₀ := s.D ^ 2) (M := k)
    (P := s.P) (a := s.e * s.D) s.prime hlarge

theorem affineProgressions_nonempty_source_dilation (hD2 : s.D ^ 2 < k) :
    (CyclicColoring.affineProgressions s.q s.D
      (OAI.QuantitativeVanDerWaerden.dilation (s.D ^ 2) k) k).Nonempty := by
  exact s.affineProgressions_nonempty_of_coprime _ (s.source_dilation_coprime hD2)

theorem perturbationKey_fiber_card_le_four (dilation : ℕ)
    (hcop : Nat.Coprime dilation (s.q ^ s.D))
    (a d : CyclicGroup s.q s.D) (hd : d ≠ 0)
    (key : (Fin s.D → s.mesh.Label) × ℤ) :
    (Finset.univ.filter (fun j : Fin k =>
      perturbationKey s.mesh s.q s.D dilation
        (a + (j.val : CyclicGroup s.q s.D) * d) = key)).card ≤ 4 := by
  have hk2 : k < 2 * k := by nlinarith [s.k_lower]
  have hkP : k ≤ s.P := le_of_lt (lt_trans hk2 s.prime_lower)
  have hsmall : 2 * (k : ℝ) * s.mesh.H < 1 := by
    change 2 * (k : ℝ) * OAI.QuantitativeVanDerWaerden.Parameters.meshScale k < 1
    exact OAI.QuantitativeVanDerWaerden.ConstructionModel.affine_box_small s.k_lower
  exact OAI.QuantitativeVanDerWaerden.perturbationKey_fin_fiber_card_le_four
    s.mesh s.prime hkP hcop hsmall a d hd key

theorem source_dilation_key_fiber_card_le_two (hD2 : s.D ^ 2 < k)
    (a d : CyclicGroup s.q s.D) (hd : d ≠ 0)
    (key : (Fin s.D → s.mesh.Label) × ℤ) :
    (Finset.univ.filter (fun j : Fin k =>
      perturbationKey s.mesh s.q s.D
        (OAI.QuantitativeVanDerWaerden.dilation (s.D ^ 2) k)
        (a + (j.val : CyclicGroup s.q s.D) * d) = key)).card ≤ 2 := by
  have hk2 : k < 2 * k := by nlinarith [s.k_lower]
  have hkP : k ≤ s.P := le_of_lt (lt_trans hk2 s.prime_lower)
  have hunit := s.source_dilation_coprime hD2
  have hsmall : 2 * (k : ℝ) * s.mesh.H < 1 := by
    change 2 * (k : ℝ) * OAI.QuantitativeVanDerWaerden.Parameters.meshScale k < 1
    exact OAI.QuantitativeVanDerWaerden.ConstructionModel.affine_box_small s.k_lower
  exact OAI.QuantitativeVanDerWaerden.perturbationKey_fin_fiber_card_le_two
    s.mesh s.prime hkP hunit hsmall a d hd key

theorem source_dilation_key_fiber_card_le_four (hD2 : s.D ^ 2 < k)
    (a d : CyclicGroup s.q s.D) (hd : d ≠ 0)
    (key : (Fin s.D → s.mesh.Label) × ℤ) :
    (Finset.univ.filter (fun j : Fin k =>
      perturbationKey s.mesh s.q s.D
        (OAI.QuantitativeVanDerWaerden.dilation (s.D ^ 2) k)
        (a + (j.val : CyclicGroup s.q s.D) * d) = key)).card ≤ 4 := by
  exact s.perturbationKey_fiber_card_le_four _ (s.source_dilation_coprime hD2)
    a d hd key

theorem eventually_mesh_actual_keyWord_entropy :
    ∀ᶠ k : ℕ in atTop, ∀ (s : OneNinthPrimeScale k) (dilation : ℕ),
      0 < ((CyclicColoring.affineProgressions s.q s.D dilation k).image
        (fun ad (j : Fin k) => perturbationKey s.mesh s.q s.D dilation
          (ad.1 + (j.val : CyclicGroup s.q s.D) * ad.2))).card →
      Real.log (((CyclicColoring.affineProgressions s.q s.D dilation k).image
        (fun ad (j : Fin k) => perturbationKey s.mesh s.q s.D dilation
          (ad.1 + (j.val : CyclicGroup s.q s.D) * ad.2))).card : ℝ) ≤
        ((8 * fcC) + 8 * (fcE : ℝ)) * (k : ℝ) ^ ((1 - fcA) : ℝ) * Real.log k +
          120 * s.D * Real.log k := by
  filter_upwards [eventually_oneNinth_actual_keyWord_entropy,
      OneNinthPrimeScale.eventually_dimension_le_k,
      OneNinthPrimeScale.eventually_mesh_label_card_le] with k hent hD hlabels
  intro s dilation hpos
  exact hent s s.mesh dilation (hD s) (hlabels s) hpos

theorem eventually_dimension_sq_lt_k :
    ∀ᶠ k : ℕ in atTop, ∀ s : OneNinthPrimeScale k, s.D ^ 2 < k := by
  have hpow := Scaling.eventually_rpow_le (a := fcA) (b := 1 / 2)
    (C := 2) (eps := 1) (by linarith [fcAlt, fcApos]) (by norm_num) (by norm_num)
  filter_upwards [hpow] with k hpow
  intro s
  have hk3 : 3 ≤ k := s.k_lower
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hr : 1 ≤ (k : ℝ) ^ (fcA : ℝ) := Real.one_le_rpow hk1 fcApos.le
  have hceil : (s.D : ℝ) < (k : ℝ) ^ (fcA : ℝ) + 1 := by
    rw [s.hD]
    exact Nat.ceil_lt_add_one (Real.rpow_nonneg (Nat.cast_nonneg k) _)
  have hrbound : (k : ℝ) ^ (fcA : ℝ) + 1 ≤
      2 * (k : ℝ) ^ (fcA : ℝ) := by linarith
  have hDsmall : (s.D : ℝ) < (k : ℝ) ^ (1 / 2 : ℝ) := by
    have hpow' : 2 * (k : ℝ) ^ (fcA : ℝ) ≤ (k : ℝ) ^ (1 / 2 : ℝ) := by
      simpa only [one_mul] using hpow
    exact lt_of_lt_of_le (lt_of_lt_of_le hceil hrbound) hpow'
  have hsum : 0 ≤ (k : ℝ) ^ (1 / 2 : ℝ) + (s.D : ℝ) := by positivity
  have hprod := mul_pos (sub_pos.mpr hDsmall) (by positivity :
    0 < (k : ℝ) ^ (1 / 2 : ℝ) + (s.D : ℝ))
  have hpowhalf : ((k : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = k := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg k)]
    norm_num
  have hDsq : (s.D : ℝ) ^ 2 < k := by nlinarith [hprod, hpowhalf]
  exact_mod_cast hDsq

/-- The dimension-square scale eventually implies the strict `2D < k`
condition used to control every heavy-return integer form's residual. -/
theorem eventually_twice_dimension_lt_k :
    ∀ᶠ k : ℕ in atTop, ∀ s : OneNinthPrimeScale k, 2 * s.D < k := by
  filter_upwards [eventually_dimension_sq_lt_k, Filter.eventually_ge_atTop 5]
    with k hsq hk
  intro s
  by_cases hD : s.D ≤ 1
  · have hDk : 2 * s.D ≤ 2 := by omega
    omega
  · have hD2 : 2 ≤ s.D := by omega
    have hD2real : 2 ≤ (s.D : ℝ) := by exact_mod_cast hD2
    have hquad : 2 * (s.D : ℝ) ≤ (s.D : ℝ) ^ 2 := by
      nlinarith [sq_nonneg ((s.D : ℝ) - 2)]
    have hsqreal : (s.D : ℝ) ^ 2 < (k : ℝ) := by exact_mod_cast hsq s
    have hreal : 2 * (s.D : ℝ) < (k : ℝ) := lt_of_le_of_lt hquad hsqreal
    exact_mod_cast hreal

/-- The digit-rank progression count's second shifted projection has the
source's strict `q/8` margin once the ambient dimension is small compared to
`k`: eventually `32 D (k+2) < k^2`. -/
theorem eventually_second_projection_margin :
    ∀ᶠ k : ℕ in atTop, ∀ s : OneNinthPrimeScale k,
      32 * s.D * (k + 2) < k ^ 2 := by
  filter_upwards [eventually_dimension_sq_lt_k, Filter.eventually_ge_atTop 8192]
    with k hsq hk
  intro s
  have hsquare := hsq s
  have h64D : 64 * s.D < k := by
    by_cases hD : s.D ≤ 63
    · omega
    · have hD64 : 64 ≤ s.D := by omega
      have hmul : 64 * s.D ≤ s.D * s.D := by
        have h := Nat.mul_le_mul_left s.D hD64
        nlinarith [h]
      nlinarith
  have hk2 : k + 2 ≤ 2 * k := by omega
  have hprod : 32 * s.D * (k + 2) ≤ 64 * s.D * k := by
    have h := Nat.mul_le_mul_left (32 * s.D) hk2
    nlinarith [h]
  have hstrict : 64 * s.D * k < k * k := by
    have h := Nat.mul_lt_mul_of_pos_right h64D (show 0 < k by omega)
    nlinarith [h]
  nlinarith

/-- Real form of the same bound, matching the source estimate for the
second digit projection. -/
theorem eventually_second_projection_q_eighth :
    ∀ᶠ k : ℕ in atTop, ∀ s : OneNinthPrimeScale k,
      4 * (s.D : ℝ) * ((k : ℝ) + 2) / (k : ℝ) ^ 2 < 1 / 8 := by
  filter_upwards [eventually_second_projection_margin] with k hmargin
  intro s
  have hnat := hmargin s
  have hreal : 32 * (s.D : ℝ) * ((k : ℝ) + 2) < (k : ℝ) ^ 2 := by
    exact_mod_cast hnat
  have hkpos : (0 : ℝ) < (k : ℝ) ^ 2 := by
    have hk : 0 < k := by have hs := s.k_lower; omega
    exact sq_pos_of_pos (by exact_mod_cast hk)
  rw [div_lt_iff₀ hkpos]
  nlinarith

/-- Convenient coefficient form of the preceding margin. -/
theorem eventually_32_dimension_lt_k :
    ∀ᶠ k : ℕ in atTop, ∀ s : OneNinthPrimeScale k, 32 * s.D < k := by
  filter_upwards [eventually_dimension_sq_lt_k, Filter.eventually_ge_atTop 2048]
    with k hsq hk
  intro s
  have hDsq := hsq s
  have hDsqmul : s.D * s.D < k := by simpa [pow_two] using hDsq
  by_cases hD : s.D ≤ 31
  · omega
  · have hD32 : 32 ≤ s.D := by omega
    have hmul : 32 * s.D ≤ s.D * s.D := by
      have h := Nat.mul_le_mul_left s.D hD32
      nlinarith [h]
    omega


theorem eventually_source_dilation_key_fiber_card_le_four :
    ∀ᶠ k : ℕ in atTop, ∀ s : OneNinthPrimeScale k,
      ∀ a d : CyclicGroup s.q s.D, d ≠ 0 →
        ∀ key : (Fin s.D → s.mesh.Label) × ℤ,
          (Finset.univ.filter (fun j : Fin k =>
            perturbationKey s.mesh s.q s.D
              (OAI.QuantitativeVanDerWaerden.dilation (s.D ^ 2) k)
              (a + (j.val : CyclicGroup s.q s.D) * d) = key)).card ≤ 4 := by
  filter_upwards [eventually_dimension_sq_lt_k] with k hk
  intro s a d hd key
  exact s.source_dilation_key_fiber_card_le_four (hk s) a d hd key

theorem eventually_actual_keyWord_entropy_dilation_one :
    ∀ᶠ k : ℕ in atTop, ∀ s : OneNinthPrimeScale k,
      Real.log (((CyclicColoring.affineProgressions s.q s.D 1 k).image
        (fun ad (j : Fin k) => perturbationKey s.mesh s.q s.D 1
          (ad.1 + (j.val : CyclicGroup s.q s.D) * ad.2))).card : ℝ) ≤
        ((8 * fcC) + 8 * (fcE : ℝ)) * (k : ℝ) ^ ((1 - fcA) : ℝ) * Real.log k +
          120 * s.D * Real.log k := by
  filter_upwards [eventually_mesh_actual_keyWord_entropy] with k hent
  intro s
  apply hent s 1
  exact Finset.card_pos.mpr <| (s.affineProgressions_nonempty).image _

theorem eventually_actual_keyWord_entropy_source_dilation :
    ∀ᶠ k : ℕ in atTop, ∀ s : OneNinthPrimeScale k,
      Real.log (((CyclicColoring.affineProgressions s.q s.D
        (OAI.QuantitativeVanDerWaerden.dilation (s.D ^ 2) k) k).image
        (fun ad (j : Fin k) => perturbationKey s.mesh s.q s.D
          (OAI.QuantitativeVanDerWaerden.dilation (s.D ^ 2) k)
          (ad.1 + (j.val : CyclicGroup s.q s.D) * ad.2))).card : ℝ) ≤
        ((8 * fcC) + 8 * (fcE : ℝ)) * (k : ℝ) ^ ((1 - fcA) : ℝ) * Real.log k +
          120 * s.D * Real.log k := by
  filter_upwards [eventually_mesh_actual_keyWord_entropy, eventually_dimension_sq_lt_k]
    with k hent hD2
  intro s
  apply hent s _
  exact Finset.card_pos.mpr <|
    (s.affineProgressions_nonempty_source_dilation (hD2 s)).image _

theorem eventually_actual_keyWord_entropy_runCode_dilation :
    ∀ᶠ k : ℕ in atTop, ∀ s : OneNinthPrimeScale k,
      Real.log (((CyclicColoring.affineProgressions s.q s.D
        (OAI.QuantitativeVanDerWaerden.dilation (fixedScale k) k) k).image
        (fun ad (j : Fin k) => perturbationKey s.mesh s.q s.D
          (OAI.QuantitativeVanDerWaerden.dilation (fixedScale k) k)
          (ad.1 + (j.val : CyclicGroup s.q s.D) * ad.2))).card : ℝ) ≤
        ((8 * fcC) + 8 * (fcE : ℝ)) * (k : ℝ) ^ ((1 - fcA) : ℝ) * Real.log k +
          120 * s.D * Real.log k := by
  filter_upwards [eventually_mesh_actual_keyWord_entropy,
      eventually_fixedScale_lt_k] with k hent hscale
  intro s
  apply hent s _
  exact Finset.card_pos.mpr <|
    (s.runCode_affineProgressions_nonempty hscale).image _

theorem eventually_runCode_dilation_key_fiber_card_le_two :
    ∀ᶠ k : ℕ in atTop, ∀ s : OneNinthPrimeScale k,
      ∀ a d : CyclicGroup s.q s.D, d ≠ 0 →
        ∀ key : (Fin s.D → s.mesh.Label) × ℤ,
          (Finset.univ.filter (fun j : Fin k =>
            perturbationKey s.mesh s.q s.D
              (OAI.QuantitativeVanDerWaerden.dilation (fixedScale k) k)
              (a + (j.val : CyclicGroup s.q s.D) * d) = key)).card ≤ 2 := by
  filter_upwards [eventually_fixedScale_lt_k] with k hscale
  intro s a d hd key
  exact s.runCode_dilation_key_fiber_card_le_two hscale a d hd key

/-- The source geometric multiplicity bound survives in the common finite key
space, so all affine events may use one ambient Bernoulli assignment. -/
theorem eventually_runCode_dilation_global_key_fiber_card_le_two :
    ∀ᶠ k : ℕ in atTop, ∀ s : OneNinthPrimeScale k,
      ∀ a d : CyclicGroup s.q s.D, d ≠ 0 →
        ∀ key : GlobalKeySpace (fun x : CyclicGroup s.q s.D =>
          perturbationKey s.mesh s.q s.D
            (OAI.QuantitativeVanDerWaerden.dilation (fixedScale k) k) x),
          (Finset.univ.filter (fun j : Fin k =>
            globalKeyOf (fun x : CyclicGroup s.q s.D =>
              perturbationKey s.mesh s.q s.D
                (OAI.QuantitativeVanDerWaerden.dilation (fixedScale k) k) x)
              (a + (j.val : CyclicGroup s.q s.D) * d) = key)).card ≤ 2 := by
  filter_upwards [eventually_runCode_dilation_key_fiber_card_le_two] with k hfiber
  intro s a d hd key
  exact globalKeyWord_fiber_card_le_two (k := k)
    (fun x : CyclicGroup s.q s.D =>
      perturbationKey s.mesh s.q s.D
        (OAI.QuantitativeVanDerWaerden.dilation (fixedScale k) k) x)
    (fun j : Fin k => a + (j.val : CyclicGroup s.q s.D) * d)
    (hfiber s a d hd) key

end OneNinthPrimeScale

end OAI.QuantitativeVanDerWaerden



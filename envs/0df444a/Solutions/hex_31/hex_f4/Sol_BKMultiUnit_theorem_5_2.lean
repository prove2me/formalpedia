-- Prove2me | solution 1 for BKMultiUnit.theorem_5_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T18:24:46.077482+00:00
-- url     : https://prove2.me/submissions/7b2b40e8-a960-46f1-92a6-f1ed8dcd2b4b

import Theorems.hex_1f.hex_cd.Thm_BKMultiUnit_large_market_feasibility
import Theorems.hex_c3.hex_01.Thm_BKMultiUnit_truncGP_model
import Theorems.hex_64.hex_9b.Thm_BKMultiUnit_truncExp_model
import Definitions.hex_ba.hex_65.Def_BKMultiUnit_compComplexity
import Definitions.hex_a1.hex_db.Def_BKMultiUnit_ccSLSupply
import Definitions.hex_1f.hex_bc.Def_BKMultiUnit_ccSL
import Definitions.hex_ec.hex_01.Def_BKMultiUnit_HasAsymptoticCC

open BKMultiUnit Set Filter MeasureTheory
open scoped ENNReal Topology

private noncomputable def targetRate (l α Γ β : ℝ) : ℝ :=
  let σ := β*α
  let p := if l=0 then 1/Real.exp 1 else (1-l)^(1/l)
  let B := if l=0 then 1/Real.exp 1 else l*(1-l)^((1-l)/l)
  if p ≤ α then max (σ*(if l=0 then Real.exp (B*(Γ/σ)) else (1+B*(Γ/σ))^(1/l))-1) 0 else 0

private lemma nonneg_rate (l α Γ β : ℝ) : 0 ≤ targetRate l α Γ β := by
  unfold targetRate; dsimp only; split_ifs <;> simp

private lemma from_tests (P : ℕ → ℕ → Prop) (L : ℝ) (hL : 0 ≤ L)
    (hu : ∀ x, L < x → ∀ᶠ n : ℕ in atTop, P n ⌈x*n⌉₊)
    (hl : ∀ x, 0 ≤ x → x < L → ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, (k:ℝ) ≤ x*n → ¬P n k) :
    HasAsymptoticCC (fun n => ⨅ (k : ℕ) (_ : P n k), (k:ℕ∞)) L := by
  let C (n : ℕ) : ℕ∞ := ⨅ (k : ℕ) (_ : P n k), (k:ℕ∞)
  have hup (x : ℝ) (hx : L < x) : ∀ᶠ n : ℕ in atTop, C n ≤ (⌈x*n⌉₊:ℕ∞) :=
    (hu x hx).mono fun n hn => iInf₂_le _ hn
  have hfin := (hup (L+1) (by linarith)).mono (fun n hn => ne_top_of_le_ne_top (by simp) hn)
  refine ⟨hfin,tendsto_order.mpr ⟨?_,?_⟩⟩
  · intro y hy
    by_cases hy0 : y < 0
    · exact Eventually.of_forall fun n => hy0.trans_le (by positivity)
    obtain ⟨x,hyx,hxL⟩ := exists_between hy
    filter_upwards [hl x ((le_of_not_gt hy0).trans hyx.le) hxL,hfin,eventually_gt_atTop (0:ℕ)] with n hn hf hn0
    have H : (⌈x*n⌉₊:ℕ∞) ≤ C n := le_iInf fun k => le_iInf fun hk => by
      have hkn : x*n < (k:ℝ) := lt_of_not_ge fun h => hn k h hk
      exact_mod_cast Nat.ceil_le.mpr hkn.le
    rw [← ENat.natCast_toNat hf] at H
    have hr : (⌈x*n⌉₊:ℝ) ≤ (C n).toNat := by exact_mod_cast H
    change y < ((C n).toNat:ℝ)/n
    apply (lt_div_iff₀ (by positivity)).mpr
    exact (mul_lt_mul_of_pos_right hyx (by positivity : (0:ℝ)<n)).trans_le ((Nat.le_ceil _).trans hr)
  · intro y hy
    obtain ⟨x,hLx,hxy⟩ := exists_between hy
    have hlim : Tendsto (fun n : ℕ => (⌈x*n⌉₊:ℝ)/n) atTop (𝓝 x) :=
      (tendsto_nat_ceil_mul_div_atTop (hL.trans hLx.le)).comp tendsto_natCast_atTop_atTop
    filter_upwards [hup x hLx,hlim.eventually_lt_const hxy] with n h hn
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right (by exact_mod_cast ENat.toNat_le_of_le_natCast h) (Nat.cast_nonneg n)) hn

private lemma market_le_n {α : ℝ} (hα : α ≤ 1) (n : ℕ) : ⌈α*n⌉₊ ≤ n :=
  Nat.ceil_le.mpr (by nlinarith only [mul_le_mul_of_nonneg_right hα (Nat.cast_nonneg n : 0 ≤ (n:ℝ))])

private lemma required_supply {s m n k : ℕ} (hm : 0 < m) (hmn : m ≤ n) (hsm : s ≤ m) {Γ : ℝ} (hΓ : 0 < Γ)
    (h : ENNReal.ofReal Γ * revOPTWith m n (Measure.dirac 1) 1 ≤ revVCG s (n+k) (Measure.dirac 1)) :
    Γ*(m:ℝ) ≤ s ∧ s < n+k := by
  classical
  have ae_one (N : ℕ) : ∀ᵐ v ∂Measure.pi (fun _ : Fin N => Measure.dirac (1:ℝ)), ∀ i, v i = 1 := by
    apply ae_all_iff.mpr
    intro i
    exact (measurePreserving_eval (fun _ : Fin N => Measure.dirac (1:ℝ)) i).quasiMeasurePreserving.ae
      (by simp [ae_dirac_eq] : ∀ᵐ x ∂Measure.dirac (1:ℝ), x = 1)
  have opt : (m:ℝ≥0∞) ≤ revOPTWith m n (Measure.dirac 1) 1 := by
    rw [revOPTWith,← show (∫⁻ _v : Fin n → ℝ, (m:ℝ≥0∞) ∂Measure.pi (fun _ => Measure.dirac (1:ℝ)))=m by simp]
    apply lintegral_mono_ae
    filter_upwards [ae_one n] with v hv
    simpa [hv,Nat.min_eq_left hmn] using (mul_le_mul_of_nonneg_left (le_max_left (1:ℝ≥0∞) (kthHighest (m+1) v)) (zero_le : 0 ≤ (m:ℝ≥0∞)))
  have ub : revVCG s (n+k) (Measure.dirac 1) ≤ (s:ℝ≥0∞) * (if s < n+k then 1 else 0) := by
    rw [revVCG,← show (∫⁻ _v : Fin (n+k) → ℝ, (s:ℝ≥0∞) * (if s < n+k then 1 else 0) ∂Measure.pi (fun _ => Measure.dirac (1:ℝ))) = (s:ℝ≥0∞) * (if s < n+k then 1 else 0) by simp]
    apply lintegral_mono_ae
    filter_upwards [ae_one (n+k)] with v hv
    apply mul_le_mul_of_nonneg_left _ zero_le
    by_cases hs : s < n+k
    · rw [if_pos hs,kthHighest]
      exact Finset.sup_le fun i _ => by simp [hv]
    · simp [kthHighest,hv,hs,show ¬ s+1 ≤ n+k by omega]
  have H := ((mul_le_mul_of_nonneg_left opt zero_le).trans h).trans ub
  by_cases hs : s < n+k
  · refine ⟨?_,hs⟩
    rw [if_pos hs,mul_one] at H
    have H' := ENNReal.toReal_mono (by simp : (s:ℝ≥0∞) ≠ ⊤) H
    simpa [ENNReal.toReal_mul,ENNReal.toReal_ofReal hΓ.le] using H'
  · simp [hs,ENNReal.ofReal_pos.mpr hΓ |>.ne',hm.ne'] at H


private lemma unit_point {l : ℝ} (hl : l ∈ Icc (0:ℝ) 1) :
    Measure.dirac (1:ℝ) ∈ lambdaRegClass l ∧ IsMonopolyReserve (Measure.dirac 1) 1 := by
  by_cases hz : l=0
  · subst l
    have h := truncExp_model 1 ⟨le_rfl,Real.one_le_exp (by norm_num)⟩
    simpa [truncExp] using And.intro h.1 h.2.1
  · have hp := lt_of_le_of_ne hl.1 (Ne.symm hz)
    have h := truncGP_model l 1 ⟨hp,hl.2⟩ le_rfl (fun hlt => Real.one_le_rpow_of_pos_of_le_one_of_nonpos
      (sub_pos.mpr hlt) (by linarith) (div_nonpos_of_nonpos_of_nonneg (by norm_num) hp.le))
    simpa [truncGP] using And.intro h.1 h.2.1

private lemma supplies (l α Γ : ℝ) (hl : l ∈ Icc (0:ℝ) 1) (hα : α ∈ Ioc (0:ℝ) 1) (hΓ : Γ ∈ Ioo (0:ℝ) 1) :
    HasAsymptoticCC (fun n : ℕ => ccSL ⌈α*n⌉₊ n (lambdaRegClass l) Γ) (targetRate l α Γ Γ) ∧
    HasAsymptoticCC (fun n : ℕ => ccSLSupply ⌈Γ*(⌈α*n⌉₊:ℝ)⌉₊ ⌈α*n⌉₊ n (lambdaRegClass l) Γ) (targetRate l α Γ Γ) := by
  let m (n : ℕ) := ⌈α*n⌉₊
  let s (n : ℕ) := ⌈Γ*(m n:ℝ)⌉₊
  let P (n k v : ℕ) := ∀ μ ∈ lambdaRegClass l, ENNReal.ofReal Γ * revOPT (m n) n μ ≤ revVCG v (n+k) μ
  obtain ⟨hu,hd⟩ := large_market_feasibility l α Γ Γ hl hα hΓ ⟨le_rfl,hΓ.2.le⟩
  have hvalid (n : ℕ) (hn : 0 < n) : 0 < m n ∧ 1 ≤ s n ∧ s n ≤ m n := by
    have hm : 0 < m n := Nat.ceil_pos.mpr (mul_pos hα.1 (by exact_mod_cast hn))
    exact ⟨hm,Nat.ceil_pos.mpr (mul_pos hΓ.1 (by exact_mod_cast hm)),Nat.ceil_le.mpr
      (by nlinarith only [mul_le_mul_of_nonneg_right hΓ.2.le (Nat.cast_nonneg (m n) : 0 ≤ (m n:ℝ))])⟩
  have lower (x : ℝ) (hx : 0 ≤ x) (hxl : x < targetRate l α Γ Γ) :
      ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, (k:ℝ) ≤ x*n →
        ¬∃ v : ℕ, 1 ≤ v ∧ v ≤ m n ∧ P n k v := by
    obtain ⟨μ,hμ,h⟩ := hd x hx hxl
    obtain ⟨hdir,hr⟩ := unit_point hl
    filter_upwards [h,eventually_gt_atTop (0:ℕ)] with n hn hn0
    intro k hk
    rintro ⟨v,hv,hvm,hP⟩
    have HD := hP (Measure.dirac 1) hdir
    have HM := (mul_le_mul_of_nonneg_left (le_iSup₂_of_le 1 hr le_rfl : revOPTWith (m n) n (Measure.dirac 1) 1 ≤ revOPT (m n) n (Measure.dirac 1)) zero_le).trans HD
    have hS := (required_supply (hvalid n hn0).1 (market_le_n hα.2 n) hvm hΓ.1 HM).1
    have hra : (Γ*α)*n ≤ (v:ℝ) := by rw [mul_assoc]; exact (mul_le_mul_of_nonneg_left (Nat.le_ceil _) hΓ.1.le).trans hS
    exact hn _ v k (Nat.le_ceil _) (market_le_n hα.2 n) hra (hvm.trans (market_le_n hα.2 n)) hk (hP μ hμ)
  constructor
  · apply from_tests _ _ (nonneg_rate ..) _ lower
    intro x hx
    filter_upwards [hu x hx,eventually_gt_atTop (0:ℕ)] with n h hn
    exact ⟨s n,(hvalid n hn).2.1,(hvalid n hn).2.2,h⟩
  · apply from_tests (fun n k => P n k (s n)) (targetRate l α Γ Γ) (nonneg_rate ..) hu
    intro x hx hxl
    filter_upwards [lower x hx hxl,eventually_gt_atTop (0:ℕ)] with n h hn
    intro k hk hh
    exact h k hk ⟨s n,(hvalid n hn).2.1,(hvalid n hn).2.2,hh⟩

theorem solution (α Γ : ℝ) (hα : α ∈ Set.Ioc (0 : ℝ) 1) (hΓ : Γ ∈ Set.Ioo (0 : ℝ) 1) :
    (∀ lam ∈ Set.Ioc (0 : ℝ) 1,
      HasAsymptoticCC (fun n : ℕ => ccSL ⌈α * n⌉₊ n (lambdaRegClass lam) Γ)
          (max (α * Γ * (lam / α * (1 - lam) ^ ((1 - lam) / lam) + 1) ^ (1 / lam) - 1) 0 *
            if (1 - lam) ^ (1 / lam) ≤ α then 1 else 0) ∧
        HasAsymptoticCC
          (fun n : ℕ => ccSLSupply ⌈Γ * (⌈α * n⌉₊ : ℝ)⌉₊ ⌈α * n⌉₊ n (lambdaRegClass lam) Γ)
          (max (α * Γ * (lam / α * (1 - lam) ^ ((1 - lam) / lam) + 1) ^ (1 / lam) - 1) 0 *
            if (1 - lam) ^ (1 / lam) ≤ α then 1 else 0)) ∧
    (HasAsymptoticCC (fun n : ℕ => ccSL ⌈α * n⌉₊ n (lambdaRegClass 0) Γ)
          (max (α * Γ * Real.exp (1 / (Real.exp 1 * α)) - 1) 0 *
            if 1 / Real.exp 1 ≤ α then 1 else 0) ∧
        HasAsymptoticCC
          (fun n : ℕ => ccSLSupply ⌈Γ * (⌈α * n⌉₊ : ℝ)⌉₊ ⌈α * n⌉₊ n (lambdaRegClass 0) Γ)
          (max (α * Γ * Real.exp (1 / (Real.exp 1 * α)) - 1) 0 *
            if 1 / Real.exp 1 ≤ α then 1 else 0)) ∧
    HasAsymptoticCC (fun n : ℕ => ccSL ⌈α * n⌉₊ n (lambdaRegClass 1) Γ)
        (max (α * Γ + Γ - 1) 0) := by
  have hα0 := hα.1
  have hg0 := hΓ.1
  have cancel : Γ/(Γ*α)=1/α := by field_simp
  have general (l : ℝ) (hl : l ∈ Ioc (0:ℝ) 1) : targetRate l α Γ Γ =
      max (α*Γ*(l/α*(1-l)^((1-l)/l)+1)^(1/l)-1) 0 *
      (if (1-l)^(1/l) ≤ α then 1 else 0) := by
    unfold targetRate
    simp only [if_neg hl.1.ne',cancel]
    split_ifs <;> simp <;> congr 3 <;> ring
  constructor
  · intro l hl
    rw [← general l hl]
    exact supplies l α Γ ⟨hl.1.le,hl.2⟩ hα hΓ
  constructor
  · have he : targetRate 0 α Γ Γ = max (α*Γ*Real.exp (1/(Real.exp 1*α))-1) 0 *
        (if 1/Real.exp 1 ≤ α then 1 else 0) := by
      unfold targetRate; simp only [if_true,cancel]
      split_ifs <;> simp <;> congr 3 <;> ring
    rw [← he]; exact supplies 0 α Γ ⟨le_rfl,zero_le_one⟩ hα hΓ
  · have hr := (supplies 1 α Γ ⟨zero_le_one,le_rfl⟩ hα hΓ).1
    rw [general 1 ⟨zero_lt_one,le_rfl⟩] at hr
    convert hr using 1
    norm_num [hα0.le]
    congr 1; field_simp; ring

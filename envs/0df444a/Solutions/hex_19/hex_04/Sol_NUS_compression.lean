-- Prove2me | solution 1 for NUS.compression
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T05:42:26.601221+00:00
-- url     : https://prove2.me/submissions/e3d1be44-9af6-42cf-9cba-77b4ded3b000

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
import Theorems.hex_6f.hex_d1.Thm_NUS_LiveBlocks_mass_le
import Theorems.hex_cf.hex_a0.Thm_NUS_initialCompressionState_coreBound
import Theorems.hex_d5.hex_2f.Thm_NUS_exists_high_anchor_sample
import Theorems.hex_59.hex_82.Thm_NUS_PackedCompressionState_exists_round_result
import Theorems.hex_f1.hex_6e.Thm_NUS_PackedCompressionState_iterate_round_results
import Theorems.hex_1c.hex_9e.Thm_NUS_CompressionState_finish_any
import Theorems.hex_26.hex_98.Thm_NUS_Bernoulli_optionOutcome_none
import Theorems.hex_31.hex_61.Thm_NUS_Bernoulli_optionOutcome_some
import Theorems.hex_75.hex_33.Thm_NUS_Bernoulli_piOptionEquivProd_symm_apply
attribute [local simp] NUS.Bernoulli.optionOutcome_none
attribute [local simp] NUS.Bernoulli.optionOutcome_some
attribute [local simp] NUS.Bernoulli.piOptionEquivProd_symm_apply


section
namespace NUS
open MinimalNUS
namespace CompressionState
variable {p n : ℕ} {S : MinimalNUS p n} {P : S.Pairing}
variable {C V : Type*} [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
variable {B : LiveBlocks n V}
end CompressionState
namespace DepartingSystem
variable {p n : ℕ} {S : MinimalNUS p n} {P : S.Pairing}
variable {C V : Type*} [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
variable {B : LiveBlocks n V}
end DepartingSystem
namespace ForestPivotPlan
variable {p n : ℕ} {S : MinimalNUS p n} {P : S.Pairing}
variable {C V : Type*} [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
variable {st : CompressionState S P C V} {R : ℤ}
end ForestPivotPlan
attribute [instance] PackedCompressionState.fintypeC PackedCompressionState.decEqC
  PackedCompressionState.fintypeV PackedCompressionState.decEqV
namespace PackedCompressionState
variable {p n : ℕ} {S : MinimalNUS p n} {P : S.Pairing}
end PackedCompressionState
private theorem log_le_six_logThird (p : ℕ) (hp : 64 ≤ p) :
    Real.log p ≤ 6 * (Nat.log 2 p / 3 : ℕ) := by
  let ell := Nat.log 2 p
  let L := ell / 3
  have hell : 6 ≤ ell := by
    have hmono := Nat.log_mono_right (b := 2) hp
    norm_num at hmono ⊢
    exact hmono
  have hL : 2 ≤ L := by dsimp [L]; omega
  have hpPowN : p ≤ 2 ^ (ell + 1) :=
    Nat.le_of_lt (Nat.lt_pow_succ_log_self (by norm_num) p)
  have hpPowR : (p : ℝ) ≤ (2 : ℝ) ^ (ell + 1) := by exact_mod_cast hpPowN
  have hp0 : (0 : ℝ) < p := by positivity
  have hlog := Real.log_le_log hp0 hpPowR
  rw [Real.log_pow] at hlog
  have hlog2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at h
    exact h
  have hellL : ell + 1 ≤ 6 * L := by
    dsimp [L]
    omega
  have hcast : ((ell + 1 : ℕ) : ℝ) ≤ 6 * L := by exact_mod_cast hellL
  dsimp [ell, L] at hlog ⊢
  have hn : (0 : ℝ) ≤ ell + 1 := by positivity
  nlinarith
private theorem coefficient_growth_le {n r : ℕ} (hn : 2 ≤ n)
    (hr : r ≤ 2 * Nat.log 2 n + 2) :
    (30 : ℤ) ^ r + 1 ≤ (n : ℤ) ^ 22 := by
  have h30 : 30 ≤ 2 ^ 5 := by norm_num
  have hbase : 30 ^ r ≤ (2 ^ 5) ^ r := Nat.pow_le_pow_left h30 r
  have hexp : 5 * r ≤ 10 * Nat.log 2 n + 10 := by omega
  have hpowexp : 2 ^ (5 * r) ≤ 2 ^ (10 * Nat.log 2 n + 10) :=
    Nat.pow_le_pow_right (by norm_num) hexp
  have hlogpow : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hten : (2 ^ Nat.log 2 n) ^ 10 ≤ n ^ 10 := Nat.pow_le_pow_left hlogpow 10
  have hn10 : 2 ^ 10 ≤ n ^ 10 := by
    have := Nat.pow_le_pow_left hn 10
    simpa using this
  have hmain : 30 ^ r ≤ n ^ 20 := by
    calc
      30 ^ r ≤ (2 ^ 5) ^ r := hbase
      _ = 2 ^ (5 * r) := by rw [← pow_mul]
      _ ≤ 2 ^ (10 * Nat.log 2 n + 10) := hpowexp
      _ = 2 ^ 10 * (2 ^ Nat.log 2 n) ^ 10 := by ring
      _ ≤ n ^ 10 * n ^ 10 := Nat.mul_le_mul hn10 hten
      _ = n ^ 20 := by rw [← pow_add]
  have hn20 : 1 ≤ n ^ 20 := one_le_pow₀ (by omega)
  have hnat : 30 ^ r + 1 ≤ n ^ 22 := by
    calc
      30 ^ r + 1 ≤ n ^ 20 + n ^ 20 := Nat.add_le_add hmain hn20
      _ ≤ n ^ 20 * n ^ 2 := by nlinarith [show 2 ≤ n ^ 2 by nlinarith]
      _ = n ^ 22 := by rw [← pow_add]
  exact_mod_cast hnat
end NUS
end

set_option autoImplicit false
open NUS
open MinimalNUS
attribute [instance] PackedCompressionState.fintypeC PackedCompressionState.decEqC
  PackedCompressionState.fintypeV PackedCompressionState.decEqV
namespace NUS
theorem _root_.solution :
    ∃ C : ℕ, 0 < C ∧
      ∀ (p n : ℕ) (_ : Fact p.Prime) (S : MinimalNUS p n) (P : S.Pairing),
        64 ≤ p →
        ∃ (K : ℕ) (Q : Submodule ℤ (Fin n → ℤ)),
          Q ≤ S.colLat P ∧
          (∀ (v : Fin n → ℤ) (c : ℤ), c ≠ 0 → c • v ∈ Q → v ∈ Q) ∧
          Module.finrank ℤ Q = n - K ∧
          ((K : ℝ) ≤ C * (Real.sqrt n + n / Real.log p)) ∧
          ∃ b : Module.Basis (Fin K) ℤ ((Fin n → ℤ) ⧸ Q),
            ∀ i : Fin n,
              ∑ k, |b.repr (Submodule.Quotient.mk (Pi.single i 1)) k| ≤ (n : ℤ) ^ C := by
  classical
  obtain ⟨D₀, m₀, hD₀, hhigh⟩ := exists_high_anchor_sample
  let mstar := max m₀ 16
  obtain ⟨C, hC⟩ : ∃ C : ℕ,
      12 * D₀ + mstar + 6 + 22 ≤ (C : ℝ) := exists_nat_ge _
  have hCpos : 0 < C := by
    have hD : 0 < 12 * D₀ := by positivity
    exact_mod_cast (show (0 : ℝ) < C by linarith)
  refine ⟨C, hCpos, ?_⟩
  intro p n hpFact S P hp64
  let L := Nat.log 2 p / 3
  have hlog6 : 6 ≤ Nat.log 2 p := by
    have hmono := Nat.log_mono_right (b := 2) hp64
    norm_num at hmono ⊢
    exact hmono
  have hL2 : 2 ≤ L := by dsimp [L]; omega
  let X₀ := PackedCompressionState.initial S P
  have hX₀bound : X₀.st.CoreBound 1 := by
    intro a
    have h0 := initialCompressionState_coreBound S P a
    exact le_trans h0 (by norm_num)
  have hX₀light : ∀ v, (X₀.st.blocks.block v).card < L := by
    change ∀ v : Fin n, ((initialCompressionState S P).blocks.block v).card < L
    intro v
    change ({v} : Finset (Fin n)).card < L
    simp
    omega
  have hstep : ∀ (X : PackedCompressionState S P) (M : ℤ),
      X.st.CoreBound M → 1 ≤ M →
      (∀ v, (X.st.blocks.block v).card < L) →
      mstar ≤ X.liveCard →
      Nonempty (PackedCompressionState.RoundResult X M L D₀) := by
    intro X M hM hM1 hlight hm
    exact PackedCompressionState.exists_round_result D₀ m₀ hD₀ hhigh X M hM hM1
      hp64 L rfl hlight (by simpa [mstar] using hm)
  let out := Classical.choice
    (PackedCompressionState.iterate_round_results D₀ hD₀ L mstar
      (by simp [mstar]) hstep X₀ 1 hX₀bound (by norm_num) hX₀light)
  have hmass0 : X₀.mass ≤ n := by
    exact X₀.st.blocks.mass_le
  have hheavyNat : L * out.heavyCost ≤ n := by
    have hm := out.mass_charge
    omega
  have hlogp : 0 < Real.log p := Real.log_pos (by exact_mod_cast (lt_of_lt_of_le (by norm_num) hp64))
  have hlogL : Real.log p ≤ 6 * L := by
    simpa [L] using log_le_six_logThird p hp64
  have hheavy : (out.heavyCost : ℝ) ≤ 6 * (n : ℝ) / Real.log p := by
    have hnatR : (L : ℝ) * out.heavyCost ≤ n := by exact_mod_cast hheavyNat
    have hh0 : (0 : ℝ) ≤ out.heavyCost := by positivity
    have hmul : (out.heavyCost : ℝ) * Real.log p ≤ 6 * n := by
      calc
        (out.heavyCost : ℝ) * Real.log p ≤ out.heavyCost * (6 * L) :=
          mul_le_mul_of_nonneg_left hlogL hh0
        _ ≤ 6 * n := by nlinarith
    exact (le_div_iff₀ hlogp).mpr (by nlinarith)
  have hn1R : (1 : ℝ) ≤ n := by
    exact_mod_cast (le_trans (by norm_num : 1 ≤ 2) S.two_le)
  have hsqrt1 : (1 : ℝ) ≤ Real.sqrt n := Real.one_le_sqrt.mpr hn1R
  have hlive : (out.final.liveCard : ℝ) ≤ mstar * Real.sqrt n := by
    have ht : out.final.liveCard ≤ mstar := Nat.le_of_lt out.terminal
    have htR : (out.final.liveCard : ℝ) ≤ mstar := by exact_mod_cast ht
    have hm0 : (0 : ℝ) ≤ mstar := by positivity
    nlinarith
  have hsample := out.sample_bound
  have hLive0 : X₀.liveCard = n := by
    simp [X₀, PackedCompressionState.liveCard, PackedCompressionState.initial]
  rw [hLive0] at hsample
  have hheavy' : (out.heavyCost : ℝ) ≤ 6 * (n / Real.log p) := by
    (convert hheavy using 1; ring)
  have hCcoef : 12 * D₀ + mstar + 6 ≤ (C : ℝ) := by linarith
  have hA0 : (0 : ℝ) ≤ Real.sqrt n := Real.sqrt_nonneg _
  have hB0 : (0 : ℝ) ≤ (n : ℝ) / Real.log p := by positivity
  have hcoefA : 12 * D₀ + mstar ≤ (C : ℝ) := by linarith
  have hcoefB : (6 : ℝ) ≤ C := by linarith
  have hmulA := mul_le_mul_of_nonneg_right hcoefA hA0
  have hmulB := mul_le_mul_of_nonneg_right hcoefB hB0
  have hcard : (((out.final.coreCard + out.final.liveCard : ℕ) : ℝ)) ≤
      C * (Real.sqrt n + n / Real.log p) := by
    rw [out.coreCard_eq]
    have hcore0 : X₀.coreCard = 0 := by simp [X₀, PackedCompressionState.coreCard,
      PackedCompressionState.initial]
    rw [hcore0]
    norm_num [Nat.cast_add]
    calc
      (out.sampleCost : ℝ) + out.heavyCost + out.final.liveCard ≤
          12 * D₀ * Real.sqrt n + 6 * (n / Real.log p) +
            mstar * Real.sqrt n := add_le_add (add_le_add hsample hheavy') hlive
      _ = (12 * D₀ + mstar) * Real.sqrt n +
          6 * (n / Real.log p) := by ring
      _ ≤ C * Real.sqrt n + C * (n / Real.log p) := add_le_add hmulA hmulB
      _ = C * (Real.sqrt n + n / Real.log p) := by ring
  have hC22 : 22 ≤ C := by exact_mod_cast (show (22 : ℝ) ≤ C by linarith)
  have hrounds : out.rounds ≤ 2 * Nat.log 2 n + 2 := by simpa [hLive0] using out.rounds_le
  have hgrowth := coefficient_growth_le S.two_le hrounds
  have hpowmono : (n : ℤ) ^ 22 ≤ (n : ℤ) ^ C := by
    exact pow_le_pow_right₀ (by
      exact_mod_cast (le_trans (by norm_num : 1 ≤ 2) S.two_le)) hC22
  have hnorm : (30 : ℤ) ^ out.rounds + 1 ≤ (n : ℤ) ^ C :=
    le_trans hgrowth hpowmono
  have hfinalBound : out.final.st.CoreBound ((30 : ℤ) ^ out.rounds) := by
    simpa using out.coreBound
  exact out.final.st.finish_any hfinalBound (by simpa [PackedCompressionState.coreCard,
    PackedCompressionState.liveCard] using hcard) hnorm
end NUS

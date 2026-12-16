-- Prove2me | solution 1 for GraphTensorCP.theorem_2_20
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-16T01:14:21.620637+00:00
-- url     : https://prove2.me/submissions/021350b3-c1f8-4999-9787-d2ac26c61041

import Mathlib
import Definitions.hex_e5.hex_3d.Def_GraphTensorCP_specWeight
import Definitions.hex_ef.hex_cc.Def_GraphTensorCP_AsympRestrict
import Definitions.hex_30.hex_20.Def_mme_tensor_rank
import Definitions.hex_13.hex_e3.Def_mme_duality
import Definitions.hex_10.hex_e6.Def_mme_rank_bridge

universe u

open Filter Asymptotics

private lemma asympRestrict_iff_asymptoticLe {K : Type u} [Field K] {k : ℕ} (hk : 1 < k)
    (S T : MME.TensorObj K k) :
    GraphTensorCP.AsympRestrict S T ↔
      MME.AsymptoticLe (MME.TensorQ.tensorStrassen K k hk)
        (MME.TensorQ.toQ S) (MME.TensorQ.toQ T) := by
  let P := MME.TensorQ.tensorStrassen K k hk
  let a := MME.TensorQ.toQ S
  let b := MME.TensorQ.toQ T
  have hle_iff : ∀ (N m : ℕ),
      MME.TensorObj.Restrict (MME.TensorObj.kronPow S N)
        (MME.TensorObj.kron (MME.TensorObj.kronPow T N) (MME.TensorObj.diagObj K k m)) ↔
      P.le (a ^ N) ((m : MME.TensorQ K k) * b ^ N) := by
    intro N m
    change MME.TensorObj.Restrict _ _ ↔ MME.TensorQ.le (a ^ N) ((m : MME.TensorQ K k) * b ^ N)
    rw [← MME.TensorQ.toQ_kronPow S N, ← MME.TensorQ.toQ_kronPow T N,
        MME.TensorQ.natCast_eq m, mul_comm, ← MME.TensorQ.toQ_kron, MME.TensorQ.le_toQ]
  constructor
  · rintro ⟨h, hh_pos, hh_o, hh_ev⟩
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hh_ev
    by_cases hb : b = 0
    · have ha : a = 0 := by
        by_contra ha_ne
        let M := max N₀ 1
        have hM := (hle_iff M (h M)).mp (hN₀ M (le_max_left N₀ 1))
        have hM_pos : M ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one (le_max_right N₀ 1))
        rw [hb, zero_pow hM_pos, mul_zero] at hM
        have h1 : P.le (1 : MME.TensorQ K k) (a ^ M) :=
          MME.StrassenPreorder.one_le_pow_of_ne_zero P ha_ne M
        exact MME.StrassenPreorder.not_le_one_zero P (P.le_trans _ _ _ h1 hM)
      refine ⟨fun _ => 1, MME.IsSubexponential.const_one, fun n => ?_⟩
      cases n with
      | zero =>
        rw [pow_zero, pow_zero, Nat.cast_one, one_mul]
        exact P.le_refl 1
      | succ m =>
        change P.le (a ^ (m + 1)) _
        rw [ha, zero_pow (Nat.succ_ne_zero m)]
        exact P.zero_le _
    · refine ⟨fun n => if n < N₀ then P.rank (a ^ n) else h n, ?_, ?_⟩
      · intro ε hε
        have hc : 0 < Real.log (1 + ε) := Real.log_pos (by linarith)
        have hbound := (Asymptotics.isLittleO_iff.mp hh_o) hc
        filter_upwards [hbound, eventually_ge_atTop N₀] with n hn_b hn_ge
        rw [if_neg (not_lt.mpr hn_ge)]
        have hn_pos : (0 : ℝ) < (h n : ℝ) := by exact_mod_cast hh_pos n
        have hlog_nonneg : 0 ≤ Real.log (h n) := Real.log_nonneg (by exact_mod_cast hh_pos n)
        rw [Real.norm_of_nonneg hlog_nonneg, Real.norm_of_nonneg (Nat.cast_nonneg n)] at hn_b
        calc ((h n : ℕ) : ℝ) = Real.exp (Real.log (h n)) := (Real.exp_log hn_pos).symm
          _ ≤ Real.exp (Real.log (1 + ε) * n) := Real.exp_le_exp.mpr hn_b
          _ = (1 + ε) ^ (n : ℝ) := by
            rw [Real.rpow_def_of_pos (by linarith), mul_comm]
      · intro n
        dsimp only
        by_cases hn : n < N₀
        · rw [if_pos hn]
          have h1 : P.le (a ^ n) ((P.rank (a ^ n) : ℕ) : MME.TensorQ K k) :=
            MME.StrassenPreorder.le_rank P (a ^ n)
          have h2 : P.le (1 : MME.TensorQ K k) (b ^ n) :=
            MME.StrassenPreorder.one_le_pow_of_ne_zero P hb n
          have h3 := P.mul_right _ _ h2 ((P.rank (a ^ n) : ℕ) : MME.TensorQ K k)
          rw [one_mul, mul_comm] at h3
          exact P.le_trans _ _ _ h1 h3
        · rw [if_neg hn]
          exact (hle_iff n (h n)).mp (hN₀ n (not_lt.mp hn))
  · rintro ⟨f, hf_sub, hf_le⟩
    refine ⟨fun N => max (f N) 1, fun N => lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _), ?_, ?_⟩
    · rw [Asymptotics.isLittleO_iff]
      intro c hc
      have hε : 0 < Real.exp c - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hc)
      filter_upwards [hf_sub (Real.exp c - 1) hε] with N hN
      have hexp_ge : (1 : ℝ) ≤ (1 + (Real.exp c - 1)) ^ (N : ℝ) :=
        Real.one_le_rpow (by linarith [Real.one_lt_exp_iff.mpr hc]) (Nat.cast_nonneg N)
      have hmax_le : ((max (f N) 1 : ℕ) : ℝ) ≤ (1 + (Real.exp c - 1)) ^ (N : ℝ) := by
        rw [Nat.cast_max, Nat.cast_one]
        exact max_le hN hexp_ge
      have hlog_nonneg : 0 ≤ Real.log ((max (f N) 1 : ℕ) : ℝ) :=
        Real.log_nonneg (by exact_mod_cast le_max_right (f N) 1)
      have hpos : (0 : ℝ) < ((max (f N) 1 : ℕ) : ℝ) := by
        exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (le_max_right (f N) 1)
      rw [Real.norm_of_nonneg hlog_nonneg, Real.norm_of_nonneg (Nat.cast_nonneg N)]
      calc Real.log ((max (f N) 1 : ℕ) : ℝ)
          ≤ Real.log ((1 + (Real.exp c - 1)) ^ (N : ℝ)) := Real.log_le_log hpos hmax_le
        _ = Real.log (Real.exp (c * N)) := by
          congr 1
          rw [add_sub_cancel, Real.rpow_def_of_pos (Real.exp_pos c), Real.log_exp]
        _ = c * N := Real.log_exp _
    · refine Eventually.of_forall fun N => (hle_iff N (max (f N) 1)).mpr ?_
      refine P.le_trans _ _ _ (hf_le N) ?_
      exact P.mul_right _ _ ((P.nat_order_embedding (f N) (max (f N) 1)).mpr (le_max_left _ _)) _

theorem solution {K : Type u} [Field K] {k : ℕ} (hk : 1 < k) :
    (∀ T : MME.TensorObj K k,
      IsGreatest (Set.range fun φ : GraphTensorCP.Spec K k hk => φ (MME.TensorQ.toQ T))
        (MME.tensorAsymptoticRank T)) ∧
    ∀ S T : MME.TensorObj K k,
      GraphTensorCP.AsympRestrict S T ↔
        ∀ φ : GraphTensorCP.Spec K k hk, φ (MME.TensorQ.toQ S) ≤ φ (MME.TensorQ.toQ T) := by
  let P := MME.TensorQ.tensorStrassen K k hk
  refine ⟨fun T => ?_, fun S T => ?_⟩
  · rw [MME.TensorQ.tensorAsymptoticRank_eq hk T, MME.mme_strassen_duality P (MME.TensorQ.toQ T)]
    obtain ⟨φ₀, -, hφ₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
      (MME.AsymptoticSpectrumPoint.continuous_eval (MME.TensorQ.toQ T) (P := P)).continuousOn
    have hsup : (⨆ ψ : GraphTensorCP.Spec K k hk, ψ (MME.TensorQ.toQ T)) = φ₀ (MME.TensorQ.toQ T) :=
      le_antisymm (ciSup_le fun ψ => hφ₀ (Set.mem_univ ψ))
        (le_ciSup (MME.StrassenPreorder.spectrum_eval_bddAbove P (MME.TensorQ.toQ T)) φ₀)
    refine ⟨⟨φ₀, hsup.symm⟩, ?_⟩
    rintro _ ⟨φ, rfl⟩
    exact le_ciSup (MME.StrassenPreorder.spectrum_eval_bddAbove P (MME.TensorQ.toQ T)) φ
  · exact (asympRestrict_iff_asymptoticLe hk S T).trans
      (MME.StrassenPreorder.asymptoticLe_iff_spectrum_le P (MME.TensorQ.toQ S) (MME.TensorQ.toQ T))

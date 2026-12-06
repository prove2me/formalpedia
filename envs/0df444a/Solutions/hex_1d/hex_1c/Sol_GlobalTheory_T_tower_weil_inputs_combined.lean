-- Prove2me | solution 1 for GlobalTheory.T.tower_weil_inputs_combined
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:04:38.168972+00:00
-- url     : https://prove2.me/submissions/ad8cc54d-13e6-427c-a103-a6915d705949

import Mathlib
import Definitions.hex_54.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_TowerWeilInputsCombined
import Definitions.hex_3e.hex_28.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_RefLinked
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_81.hex_36.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_TowerWeilInputsCombinedStatement
import Theorems.hex_e0.hex_93.Thm_GlobalTheory_CompanionTheory_Ar_Link_divSuppArith_holds
import Theorems.hex_10.hex_d4.Thm_GlobalTheory_CompanionTheory_Ar_Top_TestRest_fib_sg
import Theorems.hex_0a.hex_00.Thm_GlobalTheory_CompanionTheory_Ar_Top_TestRest_flagI_rl
import Theorems.hex_ab.hex_57.Thm_GlobalTheory_CompanionTheory_Ar_Top_TestRest_isFlag
import Theorems.hex_ba.hex_f2.Thm_GlobalTheory_CompanionTheory_Ar_Top_TestRest_lie_eq
import Theorems.hex_ac.hex_84.Thm_GlobalTheory_CompanionTheory_Ar_Top_TestRest_mu_eq
import Theorems.hex_b3.hex_a3.Thm_GlobalTheory_CompanionTheory_Ar_Top_TestRest_psumAt_eq
import Theorems.hex_21.hex_20.Thm_GlobalTheory_CompanionTheory_Ar_Top_lower_bound_finite_arith
import Theorems.hex_25.hex_19.Thm_GlobalTheory_CompanionTheory_Ar_Top_lower_bound_key_inequality
import Theorems.hex_52.hex_47.Thm_GlobalTheory_T_cutoff_coefficients_bound
import Theorems.hex_4e.hex_ab.Thm_GlobalTheory_T_exists_unique_rational_statement
import Theorems.hex_2d.hex_4d.Thm_GlobalTheory_T_flag_height_I9_properties
import Theorems.hex_96.hex_75.Thm_GlobalTheory_T_flag_height_label_invariant
import Theorems.hex_bb.hex_77.Thm_GlobalTheory_T_flag_height_test_bound
import Theorems.hex_b8.hex_61.Thm_GlobalTheory_T_flag_variety_boundary_dimension_drop
import Theorems.hex_35.hex_07.Thm_GlobalTheory_T_homogeneous_power_sum_decomposition
import Theorems.hex_dc.hex_da.Thm_GlobalTheory_T_mean_slope_proportional_volume
import Theorems.hex_bd.hex_da.Thm_GlobalTheory_T_remainder_term_summable
import Theorems.hex_ff.hex_c6.Thm_GlobalTheory_T_test_polynomial_shift_total
import Theorems.hex_44.hex_f2.Thm_GlobalTheory_T_tower_I3_of_semipositive_nef
import Theorems.hex_f4.hex_3a.Thm_GlobalTheory_T_tower_T1_limit
import Theorems.hex_d6.hex_57.Thm_GlobalTheory_T_tower_T2
import Theorems.hex_ca.hex_3c.Thm_GlobalTheory_T_tower_height_identity_expansion
import Theorems.hex_91.hex_77.Thm_GlobalTheory_T_tower_theorem_B
import Theorems.hex_ac.hex_96.Thm_GlobalTheory_T_tower_theorem_B_averaged
import Theorems.hex_cf.hex_47.Thm_GlobalTheory_T_tower_weil_theorem
import Theorems.hex_ba.hex_d9.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_RestBound_full_9b54a3883cda
import Theorems.hex_e7.hex_a5.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_RestBound_imp_418d1793129e
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke
namespace GlobalTheory.CompanionTheory.Ar.Top.TestRest
variable {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {j k : ℕ}
theorem finite_bound [Nonempty Ψ] (hj : 1 ≤ j) (hk : 1 ≤ k) (frob : ℕ → Ψ → ℕ → Ψ ⊕ Ψ) (B₀ : ℕ)
    (Q : Ψ → ℕ → RP Ψ (j + k)) (hB : 4 * Fintype.card Ψ * (j + k) ^ 2 ≤ B₀)
    (hQ : IsDecomp (testPoly j) Q) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ B₀ < p) :
    |∑ p ∈ S, ∑ τ, ∑ m ∈ Finset.Icc 1 (j + k), restTerm j p (frob p τ) m (Q τ m)| ≤
      1.6 * (((dimX Ψ (j + k) j : ℝ) + 1) * testDeg Ψ (j + k) j) := by
  let e : Ψ ≃ Fin (Fintype.card Ψ) := Fintype.equivFin Ψ
  have hf1 : 1 ≤ Fintype.card Ψ := Fintype.card_pos
  let bot : Bool := decide (k ≤ j)
  have hsmall : RestTerms.IsSmallBlock j k bot := by
    refine ⟨fun h => by simpa [bot] using h, fun h => ?_⟩
    have : ¬ k ≤ j := by simpa [bot] using h
    omega
  obtain ⟨ε, hε, hfib⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      RestTerms.fibClass (Fintype.card Ψ) j k bot = ε • rl e j k (fibClass j) := by
    rcases fib_sg (j := j) (k := k) e bot with h | h
    · exact ⟨1, Or.inl rfl, by rw [h, one_smul]⟩
    · exact ⟨-1, Or.inr rfl, by rw [h, neg_smul, one_smul]⟩
  have hmu := mu_eq (j := j) (k := k) e bot rfl
  have hn : RestTerms.nDim (Fintype.card Ψ) j k = dimX Ψ (j + k) j := by
    have : j + k - j = k := by omega
    simp only [RestTerms.nDim, dimX, this, mul_assoc]
  have hrest : RestTerms.restPoly (Fintype.card Ψ) j k bot = ε • rl e j k (testPoly j) := by
    unfold RestTerms.restPoly testPoly
    rw [hmu, hfib, hn, map_mul, map_pow, mul_smul_comm]
  have hdeg : RestTerms.degPoly (Fintype.card Ψ) j k bot =
      ε • rl e j k (muSmall j ^ dimX Ψ (j + k) j * fibClass j) := by
    unfold RestTerms.degPoly
    rw [hmu, hfib, hn, map_mul, map_pow, mul_smul_comm]
  let Q' : Fin (Fintype.card Ψ) → ℕ → RestTerms.Roots (Fintype.card Ψ) j k :=
    fun τ m => ε • rl e j k (Q (e.symm τ) m)
  have hdec : RestTerms.IsPsumDecomp (Fintype.card Ψ) j k
      (RestTerms.restPoly (Fintype.card Ψ) j k bot) Q' := by
    refine ⟨fun τ m h1 h2 => ?_, ?_⟩
    · have h := (hQ.1 (e.symm τ) m h1 h2).rename_isHomogeneous
        (f := fun x : Ψ × Fin (j + k) => (e x.1, x.2))
      have h3 := (isHomogeneous_C (Fin (Fintype.card Ψ) × Fin (j + k)) ε).mul h
      rw [zero_add] at h3
      simp only [Q', smul_eq_C_mul]
      exact h3
    · rw [hrest, hQ.2, (Equiv.sum_comp e _).symm]
      simp only [Q', map_sum, Finset.smul_sum, map_mul, Equiv.symm_apply_apply, psumAt_eq,
        mul_smul_comm]
  let σ : ℕ → ℕ → Fin (Fintype.card Ψ) → Fin (Fintype.card Ψ) × Bool :=
    fun p n τ => conv e (frob p (e.symm τ) (n - 1))
  have hat : ∀ p, RestTerms.restAt (Fintype.card Ψ) j k (flagI e j k) 1 σ Q' p =
      ε * ∑ τ, ∑ m ∈ Finset.Icc 1 (j + k), restTerm j p (frob p τ) m (Q τ m) := by
    intro p
    have hterm : ∀ (τ : Ψ) (m n : ℕ), RestTerms.restTerm (Fintype.card Ψ) j k (flagI e j k) σ Q' p (e τ) m n =
        ε * (((p : ℝ) ^ ((n + 1) * m))⁻¹ * m * degFl (pLie j (m - 1) (frob p τ n) * Q τ m)) := by
      intro τ m n
      unfold RestTerms.restTerm
      simp only [σ, Q', Equiv.symm_apply_apply, Nat.add_sub_cancel, lie_eq, mul_smul_comm,
        ← map_mul, map_smul, flagI_rl, smul_eq_mul]
      ring
    have hin : ∀ (τ : Ψ) (m : ℕ),
        ∑' n, RestTerms.restTerm (Fintype.card Ψ) j k (flagI e j k) σ Q' p (e τ) m n =
          ε * (m * ∑' n : ℕ, ((p : ℝ) ^ m)⁻¹ ^ (n + 1) * degFl (pLie j (m - 1) (frob p τ n) * Q τ m)) := by
      intro τ m
      simp_rw [hterm]
      rw [tsum_mul_left]
      congr 1
      refine Eq.trans (tsum_congr fun n => ?_) (tsum_mul_left (a := (m : ℝ)))
      rw [inv_pow, ← pow_mul, mul_comm m (n + 1)]
      ring
    have hsub : ∀ τ : Ψ, ∑ m ∈ Finset.Icc 1 (j + k), restTerm j p (frob p τ) m (Q τ m) =
        ∑ m ∈ Finset.Icc 2 (j + k), Real.log p *
          (m * ∑' n : ℕ, ((p : ℝ) ^ m)⁻¹ ^ (n + 1) * degFl (pLie j (m - 1) (frob p τ n) * Q τ m)) := by
      intro τ
      have h := Finset.sum_subset (s₁ := Finset.Icc 2 (j + k)) (s₂ := Finset.Icc 1 (j + k))
        (f := fun m => restTerm j p (frob p τ) m (Q τ m))
        (fun x hx => by
          rw [Finset.mem_Icc] at hx ⊢
          omega)
        (fun x hx hnx => by
          rw [Finset.mem_Icc] at hx hnx
          unfold restTerm
          rw [if_neg (by omega)])
      rw [← h]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [Finset.mem_Icc] at hm
      unfold restTerm
      rw [if_pos hm.1, mul_assoc]
    unfold RestTerms.restAt
    rw [(Equiv.sum_comp e _).symm]
    simp only [hin, hsub, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun m _ => ?_
    ring
  have htsum : ∀ g : ℕ → ℝ,
      ∑' p : RestTerms.primesOver (↑S : Set ℕ) (B₀ : ℝ), g p.1 = ∑ p ∈ S, g p := by
    intro g
    let e2 : RestTerms.primesOver (↑S : Set ℕ) (B₀ : ℝ) ≃ {p // p ∈ S} :=
      { toFun := fun p => ⟨p.1, by simpa using p.2.1⟩
        invFun := fun p => ⟨p.1, by simpa using p.2, (hS _ p.2).1, by exact_mod_cast (hS _ p.2).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← Finset.tsum_subtype S g]
    exact e2.tsum_eq (fun p => g p.1)
  have hB' : 4 * ((Fintype.card Ψ : ℕ) : ℝ) * ((j + k : ℕ) : ℝ) ^ 2 ≤ (B₀ : ℝ) := by
    exact_mod_cast hB
  have hmain := (GroundTheory.Heights₂.Heights.RestTerms.RestBound.imp
    GroundTheory.Heights₂.Heights.RestTerms.RestBound.full (Fintype.card Ψ) j k hf1 hj hk bot hsmall
    (flagI e j k) (isFlag e rfl) 1 one_pos (↑S) (fun p hp => (hS p hp).1) (B₀ : ℝ) hB' σ Q' hdec).2
  rw [htsum (RestTerms.restAt (Fintype.card Ψ) j k (flagI e j k) 1 σ Q')] at hmain
  simp only [hat] at hmain
  have hI : flagI e j k (RestTerms.degPoly (Fintype.card Ψ) j k bot) = ε * testDeg Ψ (j + k) j := by
    rw [hdeg, map_smul, flagI_rl]
    rfl
  have hpos : 0 < testDeg Ψ (j + k) j := (GlobalTheory.T.test_polynomial_shift_total Ψ (j + k) j hj (by omega)).2.1
  have habs : |ε| = 1 := by rcases hε with rfl | rfl <;> simp
  rw [← Finset.mul_sum, abs_mul, habs, one_mul, hI, abs_mul, habs, one_mul, abs_of_pos hpos, hn] at hmain
  calc _ ≤ _ := hmain
    _ = _ := by ring
end GlobalTheory.CompanionTheory.Ar.Top.TestRest
end
end
section
noncomputable section
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke
namespace GlobalTheory.CompanionTheory.Ar.Top
theorem testRest_bound : ∀ (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N : ℕ) (j : ℕ) (bad : Finset ℕ) (frob : ℕ → Ψ → ℕ → Ψ ⊕ Ψ) (B₀ : ℕ) (Q : Ψ → ℕ → RP Ψ N), 1 ≤ j → j < N → 4 * Fintype.card Ψ * N ^ 2 ≤ B₀ → IsDecomp (testPoly j) Q → |∑ τ, ∑ k ∈ Finset.Icc 1 N, restSum j bad frob B₀ τ k (Q τ k)| ≤ 1.6 * (((dimX Ψ N j : ℝ) + 1) * testDeg Ψ N j) := by
  intro Ψ _ _ N j bad frob B₀ Q hj hjN hB hQ
  obtain ⟨k, rfl⟩ : ∃ k, N = j + k := ⟨N - j, by omega⟩
  have hk : 1 ≤ k := by omega
  have hJ : 0 < testDeg Ψ (j + k) j := (GlobalTheory.T.test_polynomial_shift_total Ψ (j + k) j hj hjN).2.1
  rcases isEmpty_or_nonempty Ψ with hΨ | hΨ
  · simp only [Finset.univ_eq_empty, Finset.sum_empty, abs_zero]
    exact mul_nonneg (by norm_num) (mul_nonneg (by positivity) hJ.le)
  have hlim : Tendsto (fun B : ℕ => ∑ τ, ∑ m ∈ Finset.Icc 1 (j + k),
      ∑ p ∈ (Finset.Ioc B₀ B).filter (fun p => p.Prime ∧ p ∉ bad), restTerm j p (frob p τ) m (Q τ m))
      atTop (𝓝 (∑ τ, ∑ m ∈ Finset.Icc 1 (j + k), restSum j bad frob B₀ τ m (Q τ m))) :=
    tendsto_finset_sum _ fun τ _ => tendsto_finset_sum _ fun m _ =>
      (GlobalTheory.T.remainder_term_summable Ψ (j + k) j bad frob τ m (Q τ m)).2 B₀
  refine le_of_tendsto hlim.abs (Eventually.of_forall fun B => ?_)
  have h := TestRest.finite_bound hj hk frob B₀ Q hB hQ
    ((Finset.Ioc B₀ B).filter (fun p => p.Prime ∧ p ∉ bad))
    (fun p hp => by
      rw [Finset.mem_filter, Finset.mem_Ioc] at hp
      exact ⟨hp.2.1, hp.1.1⟩)
  have h2 : ∑ p ∈ (Finset.Ioc B₀ B).filter (fun p => p.Prime ∧ p ∉ bad), ∑ τ,
      ∑ m ∈ Finset.Icc 1 (j + k), restTerm j p (frob p τ) m (Q τ m) =
      ∑ τ, ∑ m ∈ Finset.Icc 1 (j + k),
        ∑ p ∈ (Finset.Ioc B₀ B).filter (fun p => p.Prime ∧ p ∉ bad), restTerm j p (frob p τ) m (Q τ m) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun τ _ => Finset.sum_comm
  rwa [h2] at h
end GlobalTheory.CompanionTheory.Ar.Top
end
end
section
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology GlobalTheory.CompanionTheory.Ar.Top
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.test_polynomial_remainder_bound : ∀ (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N : ℕ) (j : ℕ) (bad : Finset ℕ) (frob : ℕ → Ψ → ℕ → Ψ ⊕ Ψ) (B₀ : ℕ) (Q : Ψ → ℕ → RP Ψ N), 1 ≤ j → j < N → 4 * Fintype.card Ψ * N ^ 2 ≤ B₀ → IsDecomp (testPoly j) Q → |∑ τ, ∑ k ∈ Finset.Icc 1 N, restSum j bad frob B₀ τ k (Q τ k)| ≤ 1.6 * (((dimX Ψ N j : ℝ) + 1) * testDeg Ψ N j) := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Top.testRest_bound | exact GlobalTheory.CompanionTheory.Ar.Top.testRest_bound | (intros; apply GlobalTheory.CompanionTheory.Ar.Top.testRest_bound <;> assumption)
end
section
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology GlobalTheory.CompanionTheory.Ar.Top
namespace GlobalTheory.CompanionTheory.Ar.Top
theorem test_height_bound_slope_flat : ∀ II : IntersectionSystem, ∀ (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N : ℕ) (T : RootTower Ψ N) [Nonempty Ψ] (hh : RP Ψ N →ₗ[ℝ] ℝ) (frob : ℕ → Ψ → ℕ → Ψ ⊕ Ψ) (C C' rd Lval : ℝ), 0 ≤ C → 0 ≤ C' → 1 ≤ rd → T.Proportional → I9 (Ψ := Ψ) (N := N) hh → T.PropF II C' rd Lval → T.SlopeLower II C rd Lval → hh (testPoly T.j) ≤ ((dimX Ψ N T.j : ℝ) + 1) * testDeg Ψ N T.j * (Fintype.card Ψ * ((min T.j (N - T.j) : ℕ) / 2 * Real.log (N + 1))) → T.LowerBoundAtBase II hh frob (2 * (C + C') + 3) rd Lval := by
  intro II Ψ _ _ N T _ hh frob C C' rd Lval hC hC' hrd hprop hI9 hPF hSL hhh B₀ A₀ b₀ hB128 hB4 hbad hId
  have hj1 := T.j_pos
  have hjN := T.j_lt
  obtain ⟨hhom, htd, hcase1, hcase2⟩ := GlobalTheory.T.test_polynomial_shift_total Ψ N T.j hj1 hjN
  obtain ⟨Q, hQ1, hQ2⟩ := GlobalTheory.T.homogeneous_power_sum_decomposition Ψ N (testPoly T.j) (by omega) hhom
  have hdec : IsDecomp (testPoly T.j) Q := ⟨hQ1, hQ2⟩
  have hPP := GlobalTheory.T.tower_height_identity_expansion II Ψ N T hh frob B₀ A₀ b₀ (testPoly T.j) Q hId hdec
  have hR := GlobalTheory.T.test_polynomial_remainder_bound Ψ N T.j T.bad frob B₀ Q hj1 hjN hB4 hdec
  have hAb := GlobalTheory.T.cutoff_coefficients_bound II Ψ N T hh frob C' rd Lval B₀ A₀ b₀ hprop hI9 hPF hB128 hbad hId
  have hSL' := hSL B₀ hB128 hB4 hbad
  have hvol : 0 < T.volT := by
    show 0 < ∑ c, T.vol c
    exact Finset.sum_pos (fun c _ => hprop.1 c) Finset.univ_nonempty
  have hcard : 1 ≤ Fintype.card Ψ := Fintype.card_pos
  have hf : (1:ℝ) ≤ (Fintype.card Ψ : ℝ) := by exact_mod_cast hcard
  have hN1 : N + 1 ≤ B₀ := by nlinarith
  have hlogB : Real.log (B₀:ℝ) ≤ bigLam (B₀:ℝ) rd Lval := by
    show Real.log (B₀:ℝ) ≤ Real.log ((B₀:ℝ) * rd) + |Lval|
    have hB0 : (0:ℝ) < B₀ := by exact_mod_cast (show 0 < B₀ by omega)
    have := Real.log_le_log hB0 (le_mul_of_one_le_right hB0.le hrd)
    linarith [abs_nonneg Lval]
  have hl : Real.log ((N:ℝ) + 1) ≤ Real.log (B₀:ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast hN1)
  have hl0 : 0 ≤ Real.log ((N:ℝ) + 1) := Real.log_nonneg (by linarith [(Nat.cast_nonneg N : (0:ℝ) ≤ N)])
  have h16 : 1.6 ≤ Real.log (B₀:ℝ) := by
    have h128 : Real.log 128 = 7 * Real.log 2 := by
      rw [show (128:ℝ) = 2 ^ 7 by norm_num, Real.log_pow]; norm_num
    have : Real.log 128 ≤ Real.log (B₀:ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hB128)
    linarith [Real.log_two_gt_d9]
  set Λ := bigLam (B₀:ℝ) rd Lval with hΛ
  set R := ∑ τ, ∑ k ∈ Finset.Icc 1 N, restSum T.j T.bad frob B₀ τ k (Q τ k) with hRdef
  set f : ℝ := (Fintype.card Ψ : ℝ) with hfdef
  set D : ℝ := (dimX Ψ N T.j : ℝ) with hD
  set td := testDeg Ψ N T.j with htddef
  set l := Real.log ((N:ℝ) + 1) with hldef
  have hK : 0 < (D + 1) * td := mul_pos (by positivity) htd
  have hM0 : 0 ≤ C * Λ + l / 2 + 1.6 + C' * Λ := by
    have := mul_nonneg hC (show 0 ≤ Λ by linarith)
    have := mul_nonneg hC' (show 0 ≤ Λ by linarith)
    linarith
  have hfinal : ∀ A : ℝ, -(2 * (C * Λ + l / 2 + 1.6 + C' * Λ)) ≤ A →
      -((2 * (C + C') + 3) * Λ) ≤ A := by
    intro A hA
    nlinarith
  apply hfinal
  have hAb' := abs_le.mp hAb
  by_cases hc : N - T.j ≤ T.j
  · have hs := hcase1 hc
    have hmin : min T.j (N - T.j) = N - T.j := min_eq_right hc
    rw [hmin] at hSL' hhh
    have hm1 : (1:ℝ) ≤ ((N - T.j : ℕ) : ℝ) := by
      have : 1 ≤ N - T.j := by omega
      exact_mod_cast this
    set m : ℝ := ((N - T.j : ℕ) : ℝ) with hmdef
    have hSh : ∑ σ : Ψ, Sh (N := N) T.j σ (testPoly T.j) = 0 := Finset.sum_eq_zero (fun σ _ => (hs σ).1)
    have hTot : ∑ σ : Ψ, Tot (N := N) σ (testPoly T.j) = f * ((D + 1) * td * m) := by
      rw [Finset.sum_congr rfl (fun σ _ => (hs σ).2), Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
      ring
    rw [hPP, hSh, hTot] at hSL'
    have h1 : -(C * f * m * Λ) * ((D + 1) * td) ≤
        hh (testPoly T.j) - b₀ * (f * ((D + 1) * td * m)) + R := by
      refine le_of_mul_le_mul_left ?_ hvol
      calc T.volT * (-(C * f * m * Λ) * ((D + 1) * td))
          = -(C * f * m * Λ) * ((D + 1) * (T.volT * td)) := by ring
        _ ≤ _ := hSL'
        _ = T.volT * (hh (testPoly T.j) - b₀ * (f * ((D + 1) * td * m)) + R) := by ring
    have hb := lower_bound_key_inequality ((D + 1) * td) f m b₀ Λ C (hh (testPoly T.j)) R hK hf hm1 h1 l hhh hR
    have hj0 : (0:ℝ) < (T.j : ℝ) := by
      have : 0 < T.j := by omega
      exact_mod_cast this
    have hNj : (N:ℝ) ≤ 2 * (T.j : ℝ) := by
      have : N ≤ 2 * T.j := by omega
      exact_mod_cast this
    refine lower_bound_finite_arith (N:ℝ) (T.j:ℝ) A₀ _ hj0 hM0 hNj ?_
    have hNb := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) N)
    nlinarith
  · have hs := hcase2 hc
    have hmin : min T.j (N - T.j) = T.j := min_eq_left (by omega)
    rw [hmin] at hSL' hhh
    have hm1 : (1:ℝ) ≤ (T.j : ℝ) := by exact_mod_cast hj1
    set m : ℝ := (T.j : ℝ) with hmdef
    have hSh : ∑ σ : Ψ, Sh (N := N) T.j σ (testPoly T.j) = f * (-((D + 1) * m * td)) := by
      rw [Finset.sum_congr rfl (fun σ _ => (hs σ).1), Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
    have hTot : ∑ σ : Ψ, Tot (N := N) σ (testPoly T.j) = f * (-((D + 1) * m * td)) := by
      rw [Finset.sum_congr rfl (fun σ _ => (hs σ).2), Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
    rw [hPP, hSh, hTot] at hSL'
    have h1 : -(C * f * m * Λ) * ((D + 1) * td) ≤
        hh (testPoly T.j) - (-(A₀ + b₀)) * (f * ((D + 1) * td * m)) + R := by
      refine le_of_mul_le_mul_left ?_ hvol
      calc T.volT * (-(C * f * m * Λ) * ((D + 1) * td))
          = -(C * f * m * Λ) * ((D + 1) * (T.volT * td)) := by ring
        _ ≤ _ := hSL'
        _ = T.volT * (hh (testPoly T.j) - (-(A₀ + b₀)) * (f * ((D + 1) * td * m)) + R) := by ring
    have hb := lower_bound_key_inequality ((D + 1) * td) f m (-(A₀ + b₀)) Λ C (hh (testPoly T.j)) R hK hf hm1 h1 l hhh hR
    have hcast : ((N - T.j : ℕ) : ℝ) = (N:ℝ) - (T.j:ℝ) := by
      rw [Nat.cast_sub (by omega)]
    have hpos : (0:ℝ) < ((N - T.j : ℕ) : ℝ) := by
      have : 0 < N - T.j := by omega
      exact_mod_cast this
    have hNj : (N:ℝ) ≤ 2 * ((N - T.j : ℕ) : ℝ) := by
      have : N ≤ 2 * (N - T.j) := by omega
      exact_mod_cast this
    refine lower_bound_finite_arith (N:ℝ) ((N - T.j : ℕ) : ℝ) A₀ _ hpos hM0 hNj ?_
    rw [hcast]
    have hNb := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) N)
    nlinarith
end GlobalTheory.CompanionTheory.Ar.Top
end
section
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology GlobalTheory.CompanionTheory.Ar.Top
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.test_height_bound : ∀ II : IntersectionSystem, ∀ (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N : ℕ) (T : RootTower Ψ N) [Nonempty Ψ] (hh : RP Ψ N →ₗ[ℝ] ℝ) (frob : ℕ → Ψ → ℕ → Ψ ⊕ Ψ) (C C' rd Lval : ℝ), 0 ≤ C → 0 ≤ C' → 1 ≤ rd → T.Proportional → I9 (Ψ := Ψ) (N := N) hh → T.PropF II C' rd Lval → T.SlopeLower II C rd Lval → hh (testPoly T.j) ≤ ((dimX Ψ N T.j : ℝ) + 1) * testDeg Ψ N T.j * (Fintype.card Ψ * ((min T.j (N - T.j) : ℕ) / 2 * Real.log (N + 1))) → T.LowerBoundAtBase II hh frob (2 * (C + C') + 3) rd Lval := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Top.test_height_bound_slope_flat | exact GlobalTheory.CompanionTheory.Ar.Top.test_height_bound_slope_flat | (intros; apply GlobalTheory.CompanionTheory.Ar.Top.test_height_bound_slope_flat <;> assumption)
end
section
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top
namespace GlobalTheory.CompanionTheory.Ar.Top
theorem chain_tower : PB.FlagHeight → PB.Inputs → SuccessiveMinimaLowerBound → SuccessiveMinimaUpperBound →
    GroundTheory.Heights₂.Heights.AntisymPerturbation.Statement → GroundTheory.Heights₂.Heights.LowerBoundFree.GrassmannianHeightZTwo.Statement →
    ∀ II : IntersectionSystem, IsFullIntersectionSystem II → ∀ (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N : ℕ)
    [Nonempty Ψ] (T : RootTower Ψ N) (frob : ℕ → Ψ → ℕ → Ψ ⊕ Ψ) (C C' rd Lval : ℝ), 0 ≤ C → 0 ≤ C' → 1 ≤ rd →
    FrobShape frob → T.Proportional → T.I1 II → T.I2 II → T.A1 → T.ModelNefStatement → T.M2 → T.ANef → T.I5 II → T.I6 II →
    T.I7 → T.I8 II (hhFl Ψ N II) → T.Prop6 II frob → T.PropA II → T.PropF II C' rd Lval → T.VolEq →
    T.SlopeLower II C rd Lval → T.T1 II ∧ T.ThmB II (hhFl Ψ N II) ∧ T.T2 II (2 * C + 3 * C' + 5) rd Lval ∧
      T.MeanSlope II (2 * C + 3 * C' + 5) rd Lval := by
  intro hFH hIn hZ1 hZ2 hAP hG II hII Ψ _ _ N _ T frob C C' rd Lval hC hC' hrd hfs hP hI1 hI2 hA1 hM1 hM2 hAN
    hI5 hI6 hI7 hI8 hP6 hPA hPF hVol hSL
  have hN : 2 ≤ N := by have := T.j_pos; have := T.j_lt; omega
  have hI3 : T.I3 := GlobalTheory.T.tower_I3_of_semipositive_nef Ψ N T hA1 hM1 hM2 hAN
  have hT1 : T.T1 II := GlobalTheory.T.tower_T1_limit II Ψ N T hP hI2 hI3
  have hW : T.ThmW II := GlobalTheory.T.tower_weil_theorem hIn.2.2.2.2.2.1 GlobalTheory.T.exists_unique_rational_statement GlobalTheory.CompanionTheory.Ar.Link.divSuppArith_holds hZ1 hZ2
    II hII Ψ N T hP hI1 hI2 hI3 hI5 hI6 hI7
  have hI9 : I9 (Ψ := Ψ) (N := N) (hhFl Ψ N II) := GlobalTheory.T.flag_height_I9_properties hFH hIn II hII Ψ N hN
  have hB : T.ThmB II (hhFl Ψ N II) := GlobalTheory.T.tower_theorem_B hAP II Ψ N T (hhFl Ψ N II) hP hW hI8 hI9
  have he : GroundTheory.Heights₂.Heights.antisymDegree Ψ N = dimFl Ψ N := by
    simp [GroundTheory.Heights₂.Heights.antisymDegree, dimFl, Nat.choose_two_right]
  have hAr := (GlobalTheory.T.flag_variety_boundary_dimension_drop Ψ N hN).1
  rw [he] at hAr
  have hLab : LabelInv (Ψ := Ψ) (N := N) (hhFl Ψ N II) := GlobalTheory.T.flag_height_label_invariant II hII Ψ N hN hAr
  have hBA : T.ThmBA II (hhFl Ψ N II) := GlobalTheory.T.tower_theorem_B_averaged II Ψ N T (hhFl Ψ N II) hB hPA hLab
  have hTest : HhTestBound T.j (hhFl Ψ N II) := GlobalTheory.T.flag_height_test_bound hG hIn II hII Ψ N T.j T.j_pos T.j_lt
  have hA0 : T.LowerBoundAtBase II (hhFl Ψ N II) frob (2 * (C + C') + 3) rd Lval :=
    GlobalTheory.T.test_height_bound II Ψ N T (hhFl Ψ N II) frob C C' rd Lval hC hC' hrd hP hI9 hPF hSL hTest
  have hK : (0 : ℝ) ≤ 2 * (C + C') + 3 := by linarith
  have hT2' := GlobalTheory.T.tower_T2 II Ψ N T (hhFl Ψ N II) frob (2 * (C + C') + 3) C' rd Lval hK hC' hrd hP hfs hI9 hP6
    hBA hPF hA0
  have hEq : 2 * (C + C') + 3 + C' + 2 = 2 * C + 3 * C' + 5 := by ring
  rw [hEq] at hT2'
  exact ⟨hT1, hB, hT2', GlobalTheory.T.mean_slope_proportional_volume II Ψ N T _ rd Lval hP hVol hT2'⟩
end GlobalTheory.CompanionTheory.Ar.Top
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top
set_option maxHeartbeats 1000000
theorem solution : PB.FlagHeight → PB.Inputs → SuccessiveMinimaLowerBound → SuccessiveMinimaUpperBound → GroundTheory.Heights₂.Heights.AntisymPerturbation.Statement → GroundTheory.Heights₂.Heights.LowerBoundFree.GrassmannianHeightZTwo.Statement → ∀ II : IntersectionSystem, IsFullIntersectionSystem II → ∀ (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N : ℕ) [Nonempty Ψ] (T : RootTower Ψ N) (frob : ℕ → Ψ → ℕ → Ψ ⊕ Ψ) (C C' rd Lval : ℝ), 0 ≤ C → 0 ≤ C' → 1 ≤ rd → FrobShape frob → T.Proportional → T.I1 II → T.I2 II → T.A1 → T.ModelNefStatement → T.M2 → T.ANef → T.I5 II → T.I6 II → T.I7 → T.I8 II (hhFl Ψ N II) → T.Prop6 II frob → T.PropA II → T.PropF II C' rd Lval → T.VolEq → T.SlopeLower II C rd Lval → T.T1 II ∧ T.ThmB II (hhFl Ψ N II) ∧ T.T2 II (2 * C + 3 * C' + 5) rd Lval ∧ T.MeanSlope II (2 * C + 3 * C' + 5) rd Lval := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Top.chain_tower | exact GlobalTheory.CompanionTheory.Ar.Top.chain_tower | (intros; apply GlobalTheory.CompanionTheory.Ar.Top.chain_tower <;> assumption)

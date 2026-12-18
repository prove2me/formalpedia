-- Prove2me | solution 1 for FourierRankQLB.theorem_3_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T00:54:34.382756+00:00
-- url     : https://prove2.me/submissions/ac915148-bd76-4cdd-a28d-943c513403f5

import Mathlib
import Definitions.hex_26.hex_8d.Def_FourierRankQLB_QueryCircuit_finalState
import Definitions.hex_1c.hex_84.Def_FourierRankQLB_HasFourierRankCost
import Definitions.hex_ec.hex_06.Def_FourierRankQLB_Ar
import Definitions.hex_d7.hex_d9.Def_FourierRankQLB_POVM_prob
import Definitions.hex_fe.hex_ff.Def_FourierRankQLB_boolSign

open MeasureTheory

namespace FourierRankQLB.Aux33

open FourierRankQLB

section ChiFacts

variable {n : ℕ}

theorem chi_mul (A B : Matrix (Fin n) (Fin n) ℝ) (Q : Od n) : chi A Q * chi B Q = chi (A + B) Q := by
  unfold chi
  rw [← Complex.exp_add]
  congr 1
  rw [Matrix.transpose_add, Matrix.add_mul, Matrix.trace_add]
  push_cast
  ring

theorem norm_chi (A : Matrix (Fin n) (Fin n) ℝ) (Q : Od n) : ‖chi A Q‖ = 1 := by
  unfold chi
  rw [Complex.norm_exp]
  simp

theorem chi_zero (Q : Od n) : chi (0 : Matrix (Fin n) (Fin n) ℝ) Q = 1 := by
  unfold chi
  simp

theorem conj_chi (A : Matrix (Fin n) (Fin n) ℝ) (Q : Od n) : (starRingEnd ℂ) (chi A Q) = chi (-A) Q := by
  unfold chi
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, Matrix.transpose_neg, Matrix.neg_mul,
    Matrix.trace_neg]
  push_cast
  ring

theorem mrank_add_le (A B : Matrix (Fin n) (Fin n) ℝ) : (A + B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  have h1 : LinearMap.range (A + B).mulVecLin ≤
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro _ ⟨x, rfl⟩
    have : (A + B).mulVecLin x = A.mulVecLin x + B.mulVecLin x := by
      simp [Matrix.mulVecLin_apply, Matrix.add_mulVec]
    rw [this]
    exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
  exact (Submodule.finrank_mono h1).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)

theorem mrank_neg (A : Matrix (Fin n) (Fin n) ℝ) : (-A).rank = A.rank := by
  unfold Matrix.rank
  have h : LinearMap.range (-A).mulVecLin = LinearMap.range A.mulVecLin := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      refine ⟨-x, ?_⟩
      simp [Matrix.mulVecLin_apply, Matrix.neg_mulVec, Matrix.mulVec_neg]
    · rintro _ ⟨x, rfl⟩
      refine ⟨-x, ?_⟩
      simp [Matrix.mulVecLin_apply, Matrix.neg_mulVec, Matrix.mulVec_neg]
  rw [h]

end ChiFacts

section VHFacts

variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem VH_mono {r r' : ℕ} (h : r ≤ r') : VH n r H ≤ VH n r' H := by
  apply Submodule.topologicalClosure_mono
  apply Submodule.span_mono
  rintro f ⟨Ξ, ξ, hΞ, hf⟩
  exact ⟨Ξ, ξ, hΞ.trans h, hf⟩

theorem const_mem (ξ : H) : (memLp_const ξ : MemLp (fun _ : Od n => ξ) 2 (haarO n)).toLp _ ∈ VH n 0 H := by
  apply Submodule.le_topologicalClosure
  apply Submodule.subset_span
  refine ⟨0, ξ, by simp, ?_⟩
  filter_upwards [MemLp.coeFn_toLp (memLp_const ξ : MemLp (fun _ : Od n => ξ) 2 (haarO n))] with Q hQ
  rw [hQ, chi_zero, one_smul]

theorem map_mem (L : H →L[ℂ] H) (r : ℕ) (Ψ : Lp H 2 (haarO n)) (hΨ : Ψ ∈ VH n r H) :
    L.compLp Ψ ∈ VH n r H := by
  have hcomap : VH n r H ≤ (VH n r H).comap (L.compLpL 2 (haarO n)).toLinearMap := by
    apply Submodule.topologicalClosure_minimal
    · rw [Submodule.span_le]
      rintro f ⟨Ξ, ξ, hΞ, hf⟩
      show L.compLp f ∈ VH n r H
      apply Submodule.le_topologicalClosure
      apply Submodule.subset_span
      refine ⟨Ξ, L ξ, hΞ, ?_⟩
      filter_upwards [L.coeFn_compLp f, hf] with Q e1 e2
      rw [e1, e2, L.map_smul]
    · exact (Submodule.isClosed_topologicalClosure _).preimage (L.compLpL 2 (haarO n)).continuous
  exact hcomap hΨ

end VHFacts

section PartA

variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem stateAt_mem (C : QueryCircuit H) (O : Od n → Fin C.T → (H ≃ₗᵢ[ℂ] H))
    (s : Fin C.T → ℕ) (hO : ∀ j, HasFourierRankCost (fun Q => O Q j) (s j)) :
    ∀ k (hk : k < C.T + 1), ∃ Φ ∈ VH n (∑ j ∈ Finset.univ.filter (fun j : Fin C.T => j.val < k), s j) H,
      Φ =ᵐ[haarO n] fun Q => C.stateAt (O Q) k hk := by
  intro k
  induction k with
  | zero =>
    intro hk
    refine ⟨(memLp_const (C.U 0 C.ψ₀) : MemLp (fun _ : Od n => C.U 0 C.ψ₀) 2 (haarO n)).toLp _, ?_, ?_⟩
    · have : (Finset.univ.filter (fun j : Fin C.T => j.val < 0)) = ∅ := by
        ext j; simp
      rw [this, Finset.sum_empty]
      exact const_mem _
    · filter_upwards [MemLp.coeFn_toLp (memLp_const (C.U 0 C.ψ₀) : MemLp (fun _ : Od n => C.U 0 C.ψ₀) 2 (haarO n))] with Q hQ
      rw [hQ]
      rfl
  | succ k ih =>
    intro hk
    obtain ⟨Φ, hΦ, hΦe⟩ := ih (Nat.lt_of_succ_lt hk)
    obtain ⟨⟨Φ', hΦ', hΦ'e⟩, _⟩ := hO ⟨k, Nat.lt_of_succ_lt_succ hk⟩ _ Φ hΦ
    set L : H →L[ℂ] H := (C.U ⟨k + 1, hk⟩ : H ≃ₗᵢ[ℂ] H).toContinuousLinearEquiv.toContinuousLinearMap
    refine ⟨L.compLp Φ', ?_, ?_⟩
    · apply VH_mono _ (map_mem L _ Φ' hΦ')
      have hsplit : (Finset.univ.filter (fun j : Fin C.T => j.val < k + 1)) =
          insert ⟨k, Nat.lt_of_succ_lt_succ hk⟩ (Finset.univ.filter (fun j : Fin C.T => j.val < k)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro h
          by_cases hj : j.val = k
          · left; exact Fin.ext hj
          · right; omega
        · rintro (h | h)
          · rw [h]; simp
          · omega
      rw [hsplit, Finset.sum_insert (by simp)]
      omega
    · filter_upwards [L.coeFn_compLp Φ', hΦ'e, hΦe] with Q e1 e2 e3
      rw [e1, e2]
      simp only [QueryCircuit.stateAt]
      rw [e3]
      rfl

end PartA

section PartB

variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- `Q ↦ ⟨Φ(Q), E Ψ(Q)⟩` as an element of `L¹`. -/
noncomputable def IP (E : H →L[ℂ] H) (Φ Ψ : Lp H 2 (haarO n)) : Lp ℂ 1 (haarO n) :=
  (L2.integrable_inner (𝕜 := ℂ) Φ (E.compLp Ψ)).toL1 _

theorem IP_coeFn (E : H →L[ℂ] H) (Φ Ψ : Lp H 2 (haarO n)) :
    (IP E Φ Ψ : Od n → ℂ) =ᵐ[haarO n] fun Q => inner ℂ ((Φ : Od n → H) Q) (E ((Ψ : Od n → H) Q)) := by
  filter_upwards [Integrable.coeFn_toL1 (L2.integrable_inner (𝕜 := ℂ) Φ (E.compLp Ψ)),
    E.coeFn_compLp Ψ] with Q e1 e2
  rw [IP, e1, e2]

theorem IP_norm_le (E : H →L[ℂ] H) (Φ Ψ : Lp H 2 (haarO n)) :
    ‖IP E Φ Ψ‖ ≤ ‖Φ‖ * (‖E‖ * ‖Ψ‖) := by
  have h1 : ‖IP E Φ Ψ‖ = (eLpNorm (fun Q => inner ℂ ((Φ : Od n → H) Q) ((E.compLp Ψ : Od n → H) Q)) 1 (haarO n)).toReal := by
    rw [IP, Lp.norm_def]
    congr 1
    exact eLpNorm_congr_ae (Integrable.coeFn_toL1 _)
  have hHolder : eLpNorm (fun Q => inner ℂ ((Φ : Od n → H) Q) ((E.compLp Ψ : Od n → H) Q)) 1 (haarO n) ≤
      1 * eLpNorm (Φ : Od n → H) 2 (haarO n) * eLpNorm (E.compLp Ψ : Od n → H) 2 (haarO n) := by
    have := eLpNorm_le_eLpNorm_mul_eLpNorm_of_nnnorm (Lp.aestronglyMeasurable Φ)
      (Lp.aestronglyMeasurable (E.compLp Ψ)) (fun a b => inner ℂ a b) 1
      (Filter.Eventually.of_forall fun Q => by
        simp only [one_mul]
        rw [← NNReal.coe_le_coe]
        push_cast
        exact norm_inner_le_norm _ _) (p := 2) (q := 2) (r := 1)
    simpa using this
  rw [h1]
  have hfin1 : eLpNorm (Φ : Od n → H) 2 (haarO n) ≠ ⊤ := Lp.eLpNorm_ne_top Φ
  have hfin2 : eLpNorm (E.compLp Ψ : Od n → H) 2 (haarO n) ≠ ⊤ := Lp.eLpNorm_ne_top _
  calc (eLpNorm _ 1 (haarO n)).toReal ≤
      (1 * eLpNorm (Φ : Od n → H) 2 (haarO n) * eLpNorm (E.compLp Ψ : Od n → H) 2 (haarO n)).toReal :=
        ENNReal.toReal_mono (by simp [ENNReal.mul_eq_top, hfin1, hfin2]) hHolder
    _ = ‖Φ‖ * ‖E.compLp Ψ‖ := by
        rw [one_mul, ENNReal.toReal_mul, Lp.norm_def, Lp.norm_def]
    _ ≤ ‖Φ‖ * (‖E‖ * ‖Ψ‖) := by
        apply mul_le_mul_of_nonneg_left (E.norm_compLp_le Ψ) (norm_nonneg _)

theorem IP_add_left (E : H →L[ℂ] H) (Φ₁ Φ₂ Ψ : Lp H 2 (haarO n)) :
    IP E (Φ₁ + Φ₂) Ψ = IP E Φ₁ Ψ + IP E Φ₂ Ψ := by
  apply Lp.ext
  filter_upwards [IP_coeFn E (Φ₁ + Φ₂) Ψ, IP_coeFn E Φ₁ Ψ, IP_coeFn E Φ₂ Ψ,
    Lp.coeFn_add (IP E Φ₁ Ψ) (IP E Φ₂ Ψ), Lp.coeFn_add Φ₁ Φ₂] with Q e1 e2 e3 e4 e5
  rw [e1, e4, Pi.add_apply, e2, e3, e5, Pi.add_apply, inner_add_left]

theorem IP_smul_left (E : H →L[ℂ] H) (c : ℂ) (Φ Ψ : Lp H 2 (haarO n)) :
    IP E (c • Φ) Ψ = (starRingEnd ℂ c) • IP E Φ Ψ := by
  apply Lp.ext
  filter_upwards [IP_coeFn E (c • Φ) Ψ, IP_coeFn E Φ Ψ, Lp.coeFn_smul (starRingEnd ℂ c) (IP E Φ Ψ),
    Lp.coeFn_smul c Φ] with Q e1 e2 e3 e4
  rw [e1, e3, Pi.smul_apply, e2, e4, Pi.smul_apply, inner_smul_left, smul_eq_mul]

theorem IP_add_right (E : H →L[ℂ] H) (Φ Ψ₁ Ψ₂ : Lp H 2 (haarO n)) :
    IP E Φ (Ψ₁ + Ψ₂) = IP E Φ Ψ₁ + IP E Φ Ψ₂ := by
  apply Lp.ext
  filter_upwards [IP_coeFn E Φ (Ψ₁ + Ψ₂), IP_coeFn E Φ Ψ₁, IP_coeFn E Φ Ψ₂,
    Lp.coeFn_add (IP E Φ Ψ₁) (IP E Φ Ψ₂), Lp.coeFn_add Ψ₁ Ψ₂] with Q e1 e2 e3 e4 e5
  rw [e1, e4, Pi.add_apply, e2, e3, e5, Pi.add_apply, map_add, inner_add_right]

theorem IP_smul_right (E : H →L[ℂ] H) (c : ℂ) (Φ Ψ : Lp H 2 (haarO n)) :
    IP E Φ (c • Ψ) = c • IP E Φ Ψ := by
  apply Lp.ext
  filter_upwards [IP_coeFn E Φ (c • Ψ), IP_coeFn E Φ Ψ, Lp.coeFn_smul c (IP E Φ Ψ),
    Lp.coeFn_smul c Ψ] with Q e1 e2 e3 e4
  rw [e1, e3, Pi.smul_apply, e2, e4, Pi.smul_apply, map_smul, inner_smul_right, smul_eq_mul]

theorem IP_sub_left (E : H →L[ℂ] H) (Φ₁ Φ₂ Ψ : Lp H 2 (haarO n)) :
    IP E Φ₁ Ψ - IP E Φ₂ Ψ = IP E (Φ₁ - Φ₂) Ψ := by
  rw [sub_eq_add_neg Φ₁, ← neg_one_smul ℂ Φ₂, IP_add_left, IP_smul_left]
  simp [sub_eq_add_neg]

theorem IP_sub_right (E : H →L[ℂ] H) (Φ Ψ₁ Ψ₂ : Lp H 2 (haarO n)) :
    IP E Φ Ψ₁ - IP E Φ Ψ₂ = IP E Φ (Ψ₁ - Ψ₂) := by
  rw [sub_eq_add_neg Ψ₁, ← neg_one_smul ℂ Ψ₂, IP_add_right, IP_smul_right]
  simp [sub_eq_add_neg]

theorem IP_cont_left (E : H →L[ℂ] H) (Ψ : Lp H 2 (haarO n)) : Continuous fun Φ => IP E Φ Ψ := by
  apply LipschitzWith.continuous (K := Real.toNNReal (‖E‖ * ‖Ψ‖))
  apply LipschitzWith.of_dist_le'
  intro Φ₁ Φ₂
  rw [dist_eq_norm, dist_eq_norm, IP_sub_left]
  calc ‖IP E (Φ₁ - Φ₂) Ψ‖ ≤ ‖Φ₁ - Φ₂‖ * (‖E‖ * ‖Ψ‖) := IP_norm_le E _ _
    _ = ‖E‖ * ‖Ψ‖ * ‖Φ₁ - Φ₂‖ := by ring

theorem IP_cont_right (E : H →L[ℂ] H) (Φ : Lp H 2 (haarO n)) : Continuous fun Ψ => IP E Φ Ψ := by
  apply LipschitzWith.continuous (K := Real.toNNReal (‖Φ‖ * ‖E‖))
  apply LipschitzWith.of_dist_le'
  intro Ψ₁ Ψ₂
  rw [dist_eq_norm, dist_eq_norm, IP_sub_right]
  calc ‖IP E Φ (Ψ₁ - Ψ₂)‖ ≤ ‖Φ‖ * (‖E‖ * ‖Ψ₁ - Ψ₂‖) := IP_norm_le E _ _
    _ = ‖Φ‖ * ‖E‖ * ‖Ψ₁ - Ψ₂‖ := by ring

theorem memLp_chi (Ξ : Matrix (Fin n) (Fin n) ℝ) : MemLp (chi Ξ) 1 (haarO n) := by
  have hc : Continuous (chi Ξ) := by
    unfold chi
    have : Continuous fun Q : Od n => (Q : Matrix (Fin n) (Fin n) ℝ) := continuous_subtype_val
    fun_prop
  exact MemLp.of_bound hc.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun Q => (norm_chi Ξ Q).le)

theorem IP_gen (E : H →L[ℂ] H) (R : ℕ) (Φ Ψ : Lp H 2 (haarO n)) (A B : Matrix (Fin n) (Fin n) ℝ)
    (ξ η : H) (hA : A.rank ≤ R) (hB : B.rank ≤ R)
    (hΦ : (Φ : Od n → H) =ᵐ[haarO n] fun Q => chi A Q • ξ)
    (hΨ : (Ψ : Od n → H) =ᵐ[haarO n] fun Q => chi B Q • η) :
    IP E Φ Ψ ∈ Ar n (2 * R) := by
  have hg : (memLp_chi (-A + B)).toLp _ ∈ Ar n (2 * R) := by
    apply Submodule.le_topologicalClosure
    apply Submodule.subset_span
    refine ⟨-A + B, ?_, MemLp.coeFn_toLp _⟩
    calc (-A + B).rank ≤ (-A).rank + B.rank := mrank_add_le _ _
      _ ≤ 2 * R := by rw [mrank_neg]; omega
  have heq : IP E Φ Ψ = (inner ℂ ξ (E η)) • (memLp_chi (-A + B)).toLp _ := by
    apply Lp.ext
    filter_upwards [IP_coeFn E Φ Ψ, hΦ, hΨ, Lp.coeFn_smul (inner ℂ ξ (E η)) ((memLp_chi (-A + B)).toLp _),
      MemLp.coeFn_toLp (memLp_chi (-A + B))] with Q e1 e2 e3 e4 e5
    rw [e1, e2, e3, e4, Pi.smul_apply, e5, map_smul, inner_smul_left, inner_smul_right, conj_chi,
      smul_eq_mul, ← chi_mul]
    ring
  rw [heq]
  exact Submodule.smul_mem _ _ hg

/-- Inner products of two `VH_R` states lie in `A_{2R}`. -/
theorem IP_mem (E : H →L[ℂ] H) (R : ℕ) (Φ Ψ : Lp H 2 (haarO n)) (hΦ : Φ ∈ VH n R H)
    (hΨ : Ψ ∈ VH n R H) : IP E Φ Ψ ∈ Ar n (2 * R) := by
  have hclosed : IsClosed ((Ar n (2 * R) : Submodule ℂ (Lp ℂ 1 (haarO n))) : Set (Lp ℂ 1 (haarO n))) :=
    Submodule.isClosed_topologicalClosure _
  -- first for generators on the left
  have step1 : ∀ (A : Matrix (Fin n) (Fin n) ℝ) (ξ : H), A.rank ≤ R → ∀ Φg : Lp H 2 (haarO n),
      ((Φg : Od n → H) =ᵐ[haarO n] fun Q => chi A Q • ξ) → ∀ Ψ ∈ VH n R H, IP E Φg Ψ ∈ Ar n (2 * R) := by
    intro A ξ hA Φg hΦg
    let S : Submodule ℂ (Lp H 2 (haarO n)) :=
      { carrier := {Ψ : Lp H 2 (haarO n) | IP E Φg Ψ ∈ Ar n (2 * R)}
        add_mem' := fun {a b} ha hb => by
          show IP E Φg (a + b) ∈ Ar n (2 * R)
          rw [IP_add_right]; exact Submodule.add_mem _ ha hb
        zero_mem' := by
          show IP E Φg 0 ∈ Ar n (2 * R)
          have : IP E Φg (0 : Lp H 2 (haarO n)) = 0 := by
            have := IP_smul_right E 0 Φg 0
            rw [zero_smul, zero_smul] at this
            exact this
          rw [this]; exact Submodule.zero_mem _
        smul_mem' := fun c a ha => by
          show IP E Φg (c • a) ∈ Ar n (2 * R)
          rw [IP_smul_right]; exact Submodule.smul_mem _ _ ha }
    have hS : VH n R H ≤ S := by
      apply Submodule.topologicalClosure_minimal
      · rw [Submodule.span_le]
        rintro Ψg ⟨B, η, hB, hΨg⟩
        exact IP_gen E R Φg Ψg A B ξ η hA hB hΦg hΨg
      · exact hclosed.preimage (IP_cont_right E Φg)
    exact fun Ψ hΨ => hS hΨ
  let S2 : Submodule ℂ (Lp H 2 (haarO n)) :=
    { carrier := {Φ : Lp H 2 (haarO n) | IP E Φ Ψ ∈ Ar n (2 * R)}
      add_mem' := fun {a b} ha hb => by
        show IP E (a + b) Ψ ∈ Ar n (2 * R)
        rw [IP_add_left]; exact Submodule.add_mem _ ha hb
      zero_mem' := by
        show IP E 0 Ψ ∈ Ar n (2 * R)
        have : IP E (0 : Lp H 2 (haarO n)) Ψ = 0 := by
          have := IP_smul_left E 0 0 Ψ
          rw [zero_smul, map_zero, zero_smul] at this
          exact this
        rw [this]; exact Submodule.zero_mem _
      smul_mem' := fun c a ha => by
        show IP E (c • a) Ψ ∈ Ar n (2 * R)
        rw [IP_smul_left]; exact Submodule.smul_mem _ _ ha }
  have hS2 : VH n R H ≤ S2 := by
    apply Submodule.topologicalClosure_minimal
    · rw [Submodule.span_le]
      rintro Φg ⟨A, ξ, hA, hΦg⟩
      exact step1 A ξ hA Φg hΦg Ψ hΨ
    · exact hclosed.preimage (IP_cont_left E Ψ)
  exact hS2 hΦ

end PartB

section PartC

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem stateAt_norm (C : QueryCircuit H) (O : Fin C.T → (H ≃ₗᵢ[ℂ] H)) :
    ∀ k (hk : k < C.T + 1), ‖C.stateAt O k hk‖ = 1 := by
  intro k
  induction k with
  | zero => intro hk; simp only [QueryCircuit.stateAt, LinearIsometryEquiv.norm_map]; exact C.norm_ψ₀
  | succ k ih =>
    intro hk
    simp only [QueryCircuit.stateAt, LinearIsometryEquiv.norm_map]
    exact ih _

theorem finalState_norm (C : QueryCircuit H) (O : Fin C.T → (H ≃ₗᵢ[ℂ] H)) : ‖C.finalState O‖ = 1 :=
  stateAt_norm C O _ _

theorem povm_empty (M : POVM Bool H) (ψ : H) : inner ℂ ψ (M.eff ∅ ψ) = 0 := by
  have h := M.hasSum_eff ψ (fun _ => ∅) (fun _ => MeasurableSet.empty)
    (fun i j _ => by simp [Function.onFun])
  simp only [Set.iUnion_empty] at h
  have hs : Summable (fun _ : ℕ => inner ℂ ψ (M.eff ∅ ψ)) := h.summable
  rw [summable_const_iff] at hs
  exact hs

theorem povm_two (M : POVM Bool H) (ψ : H) :
    inner ℂ ψ (M.eff {true} ψ) + inner ℂ ψ (M.eff {false} ψ) = inner ℂ ψ ψ := by
  set f : ℕ → Set Bool := fun i => if i = 0 then {true} else if i = 1 then {false} else ∅ with hf
  have hmeas : ∀ i, MeasurableSet (f i) := fun i => by
    simp only [hf]; split_ifs <;> exact MeasurableSet.of_discrete
  have hdisj : Pairwise (Function.onFun Disjoint f) := by
    intro i j hij
    simp only [Function.onFun, hf]
    split_ifs <;> simp_all
  have h := M.hasSum_eff ψ f hmeas hdisj
  have hU : (⋃ i, f i) = Set.univ := by
    ext b
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    cases b
    · exact ⟨1, by simp [hf]⟩
    · exact ⟨0, by simp [hf]⟩
  rw [hU, M.eff_univ] at h
  have h2 : HasSum (fun i => inner ℂ ψ (M.eff (f i) ψ))
      (∑ i ∈ Finset.range 2, inner ℂ ψ (M.eff (f i) ψ)) := by
    apply hasSum_sum_of_ne_finset_zero
    intro i hi
    simp only [Finset.mem_range, not_lt] at hi
    have : f i = ∅ := by simp only [hf]; rw [if_neg (by omega), if_neg (by omega)]
    rw [this, povm_empty]
  have := h.unique h2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hf] at this
  have e : inner ℂ ψ (M.eff {true} ψ) + inner ℂ ψ (M.eff {false} ψ) = inner ℂ ψ ((1 : H →L[ℂ] H) ψ) := by
    rw [this]; simp
  rw [e]
  simp

end PartC

theorem main33 {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (C : QueryCircuit H) (O : Od n → Fin C.T → (H ≃ₗᵢ[ℂ] H))
    (s : Fin C.T → ℕ) (hO : ∀ j, HasFourierRankCost (fun Q => O Q j) (s j)) :
    (∃ Φ ∈ VH n (∑ j, s j) H, Φ =ᵐ[haarO n] fun Q => C.finalState (O Q)) ∧
    (∀ E : H →L[ℂ] H, E.IsPositive → (1 - E).IsPositive →
      ∃ f ∈ Ar n (2 * ∑ j, s j), f =ᵐ[haarO n]
        fun Q => inner ℂ (C.finalState (O Q)) (E (C.finalState (O Q)))) ∧
    (∀ F : Od n → ℝ, Measurable F → (∀ Q, F Q = 1 ∨ F Q = -1) →
      (∀ f ∈ Ar n (2 * ∑ j, s j), ∫ Q, (F Q : ℂ) * f Q ∂haarO n = 0) →
      ∀ M : POVM Bool H,
        ∫ Q, M.prob (C.finalState (O Q)) {b | boolSign b = F Q} ∂haarO n = 1 / 2) := by
  obtain ⟨Φ, hΦ, hΦe⟩ := stateAt_mem C O s hO C.T (Nat.lt_succ_self _)
  have hsum : (∑ j ∈ Finset.univ.filter (fun j : Fin C.T => j.val < C.T), s j) = ∑ j, s j := by
    congr 1; ext j; simp [j.isLt]
  rw [hsum] at hΦ
  have hA : ∃ Φ ∈ VH n (∑ j, s j) H, Φ =ᵐ[haarO n] fun Q => C.finalState (O Q) := ⟨Φ, hΦ, hΦe⟩
  have hB : ∀ E : H →L[ℂ] H, ∃ f ∈ Ar n (2 * ∑ j, s j), f =ᵐ[haarO n]
        fun Q => inner ℂ (C.finalState (O Q)) (E (C.finalState (O Q))) := by
    intro E
    refine ⟨IP E Φ Φ, IP_mem E _ Φ Φ hΦ hΦ, ?_⟩
    filter_upwards [IP_coeFn E Φ Φ, hΦe] with Q e1 e2
    rw [e1, e2]
    rfl
  refine ⟨hA, fun E _ _ => hB E, ?_⟩
  intro F hF hpm horth M
  set ψ : Od n → H := fun Q => C.finalState (O Q) with hψ
  have h1mem : (memLp_chi (n := n) 0).toLp _ ∈ Ar n (2 * ∑ j, s j) := by
    apply Submodule.le_topologicalClosure
    apply Submodule.subset_span
    exact ⟨0, by simp, MemLp.coeFn_toLp _⟩
  have hF0 : ∫ Q, (F Q : ℂ) ∂haarO n = 0 := by
    have := horth _ h1mem
    rw [← this]
    apply integral_congr_ae
    filter_upwards [MemLp.coeFn_toLp (memLp_chi (n := n) 0)] with Q hQ
    rw [hQ, chi_zero, mul_one]
  obtain ⟨f, hfmem, hfe⟩ := hB (M.eff {true})
  have hFg : ∫ Q, (F Q : ℂ) * inner ℂ (ψ Q) (M.eff {true} (ψ Q)) ∂haarO n = 0 := by
    rw [← horth f hfmem]
    apply integral_congr_ae
    filter_upwards [hfe] with Q hQ
    rw [hQ]
  have hpt : ∀ Q, M.prob (ψ Q) {b | boolSign b = F Q} =
      1 / 2 + (F Q * (inner ℂ (ψ Q) (M.eff {true} (ψ Q))).re - F Q / 2) := by
    intro Q
    have hnorm : inner ℂ (ψ Q) (ψ Q) = 1 := by
      rw [inner_self_eq_norm_sq_to_K]
      simp only [hψ, finalState_norm]
      simp
    have h2 := povm_two M (ψ Q)
    rw [hnorm] at h2
    rcases hpm Q with h | h
    · have hset : {b : Bool | boolSign b = F Q} = {true} := by
        ext b; cases b <;> simp [boolSign, h] <;> norm_num
      rw [hset, h, POVM.prob]
      ring
    · have hset : {b : Bool | boolSign b = F Q} = {false} := by
        ext b; cases b <;> simp [boolSign, h] <;> norm_num
      rw [hset, h, POVM.prob]
      have : (inner ℂ (ψ Q) (M.eff {false} (ψ Q))).re = 1 - (inner ℂ (ψ Q) (M.eff {true} (ψ Q))).re := by
        have := congrArg Complex.re h2
        simp only [Complex.add_re, Complex.one_re] at this
        linarith
      rw [this]
      ring
  -- integrability
  have hFi : Integrable F (haarO n) :=
    Integrable.of_bound hF.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun Q => by
      rcases hpm Q with h | h <;> simp [h])
  have hgm : AEStronglyMeasurable (fun Q => inner ℂ (ψ Q) (M.eff {true} (ψ Q))) (haarO n) :=
    (Lp.aestronglyMeasurable f).congr hfe
  have hgb : ∀ Q, ‖inner ℂ (ψ Q) (M.eff {true} (ψ Q))‖ ≤ ‖M.eff {true}‖ := by
    intro Q
    calc ‖inner ℂ (ψ Q) (M.eff {true} (ψ Q))‖ ≤ ‖ψ Q‖ * ‖M.eff {true} (ψ Q)‖ := norm_inner_le_norm _ _
      _ ≤ ‖ψ Q‖ * (‖M.eff {true}‖ * ‖ψ Q‖) :=
          mul_le_mul_of_nonneg_left ((M.eff {true}).le_opNorm _) (norm_nonneg _)
      _ = ‖M.eff {true}‖ := by simp only [hψ, finalState_norm]; ring
  have hFgi : Integrable (fun Q => (F Q : ℂ) * inner ℂ (ψ Q) (M.eff {true} (ψ Q))) (haarO n) := by
    apply Integrable.of_bound ((Complex.measurable_ofReal.comp hF).aestronglyMeasurable.mul hgm)
      ‖M.eff {true}‖
    filter_upwards with Q
    simp only [Pi.mul_apply, Function.comp_apply]
    rw [norm_mul, Complex.norm_real]
    rcases hpm Q with h | h <;> simp [h, hgb Q]
  have hFgre : Integrable (fun Q => F Q * (inner ℂ (ψ Q) (M.eff {true} (ψ Q))).re) (haarO n) := by
    have := hFgi.re
    refine this.congr (Filter.Eventually.of_forall fun Q => ?_)
    simp [Complex.re_ofReal_mul]
  have hint1 : ∫ Q, F Q * (inner ℂ (ψ Q) (M.eff {true} (ψ Q))).re ∂haarO n = 0 := by
    calc ∫ Q, F Q * (inner ℂ (ψ Q) (M.eff {true} (ψ Q))).re ∂haarO n =
        ∫ Q, RCLike.re ((F Q : ℂ) * inner ℂ (ψ Q) (M.eff {true} (ψ Q))) ∂haarO n := by
          apply integral_congr_ae
          filter_upwards with Q
          simp [Complex.re_ofReal_mul]
      _ = RCLike.re (∫ Q, (F Q : ℂ) * inner ℂ (ψ Q) (M.eff {true} (ψ Q)) ∂haarO n) := integral_re hFgi
      _ = 0 := by rw [hFg]; simp
  have hint2 : ∫ Q, F Q ∂haarO n = 0 := by
    have := hF0
    rw [integral_complex_ofReal] at this
    exact_mod_cast this
  have hcongr : ∫ Q, M.prob (C.finalState (O Q)) {b | boolSign b = F Q} ∂haarO n =
      ∫ Q, (1 / 2 + (F Q * (inner ℂ (ψ Q) (M.eff {true} (ψ Q))).re - F Q / 2)) ∂haarO n :=
    integral_congr_ae (Filter.Eventually.of_forall hpt)
  rw [hcongr]
  have hI : Integrable (fun Q => F Q * (inner ℂ (ψ Q) (M.eff {true} (ψ Q))).re - F Q / 2) (haarO n) :=
    hFgre.sub (hFi.div_const 2)
  have hI2 : Integrable (fun Q => F Q / 2) (haarO n) := hFi.div_const 2
  have hdiv : ∫ a, F a / 2 ∂haarO n = (∫ a, F a ∂haarO n) / 2 := by
    rw [integral_div]
  rw [integral_add (integrable_const _) hI, integral_sub hFgre hI2, hdiv, hint1, hint2,
    integral_const]
  simp

end FourierRankQLB.Aux33

open FourierRankQLB

theorem solution {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (C : QueryCircuit H) (O : Od n → Fin C.T → (H ≃ₗᵢ[ℂ] H))
    (s : Fin C.T → ℕ) (hO : ∀ j, HasFourierRankCost (fun Q => O Q j) (s j)) :
    (∃ Φ ∈ VH n (∑ j, s j) H, Φ =ᵐ[haarO n] fun Q => C.finalState (O Q)) ∧
    (∀ E : H →L[ℂ] H, E.IsPositive → (1 - E).IsPositive →
      ∃ f ∈ Ar n (2 * ∑ j, s j), f =ᵐ[haarO n]
        fun Q => inner ℂ (C.finalState (O Q)) (E (C.finalState (O Q)))) ∧
    (∀ F : Od n → ℝ, Measurable F → (∀ Q, F Q = 1 ∨ F Q = -1) →
      (∀ f ∈ Ar n (2 * ∑ j, s j), ∫ Q, (F Q : ℂ) * f Q ∂haarO n = 0) →
      ∀ M : POVM Bool H,
        ∫ Q, M.prob (C.finalState (O Q)) {b | boolSign b = F Q} ∂haarO n = 1 / 2) :=
  FourierRankQLB.Aux33.main33 C O s hO

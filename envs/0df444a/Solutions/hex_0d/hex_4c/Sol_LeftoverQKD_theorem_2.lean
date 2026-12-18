-- Prove2me | solution 1 for LeftoverQKD.theorem_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T07:04:00.601057+00:00
-- url     : https://prove2.me/submissions/9286332c-16b8-4a9c-9e67-570827a8811a

import Mathlib
import Definitions.hex_58.hex_7a.Def_LeftoverQKD_Basic
import Definitions.hex_4b.hex_6c.Def_LeftoverQKD_Hashing
import Definitions.hex_25.hex_19.Def_LeftoverQKD_Sampling
import Definitions.hex_bc.hex_0e.Def_LeftoverQKD_Protocol
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_19.hex_ab.Thm_LeftoverQKD_theorem_1
import Theorems.hex_c9.hex_01.Thm_LeftoverQKD_proposition_11

open Matrix
open scoped MatrixOrder ComplexOrder ENNReal Kronecker

set_option autoImplicit false

open LeftoverQKD

namespace T2

section TN

variable {d : Type} [Fintype d] [DecidableEq d]

lemma tn_add_le (A B : Matrix d d ℂ) :
    WildeQIT.traceNorm (A + B) ≤ WildeQIT.traceNorm A + WildeQIT.traceNorm B := by
  obtain ⟨U, hU, hval⟩ := (BenyOreshkov.AQEC.traceNorm_dual (A + B)).1.1
  have hUU : Uᴴ * U ≤ 1 := by
    have : Uᴴ * U = 1 := by
      have := Matrix.mem_unitaryGroup_iff'.mp hU
      rwa [Matrix.star_eq_conjTranspose] at this
    rw [this]
  have h1 := (BenyOreshkov.AQEC.traceNorm_dual A).2 U hUU
  have h2 := (BenyOreshkov.AQEC.traceNorm_dual B).2 U hUU
  rw [hval, Matrix.add_mul, trace_add]
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

lemma tn_neg (A : Matrix d d ℂ) : WildeQIT.traceNorm (-A) = WildeQIT.traceNorm A := by
  unfold WildeQIT.traceNorm
  rw [conjTranspose_neg, neg_mul_neg]

lemma tn_sub_le (A B : Matrix d d ℂ) :
    WildeQIT.traceNorm (A - B) ≤ WildeQIT.traceNorm A + WildeQIT.traceNorm B := by
  rw [sub_eq_add_neg]
  exact (tn_add_le A (-B)).trans (by rw [tn_neg])

lemma traceNorm_psd {Q : Matrix d d ℂ} (hQ : Q.PosSemidef) :
    WildeQIT.traceNorm Q = Q.trace.re := by
  unfold WildeQIT.traceNorm
  rw [hQ.1.eq, CFC.sqrt_mul_self Q hQ.nonneg]

lemma trace_re_nonneg {M : Matrix d d ℂ} (h : M.PosSemidef) : 0 ≤ M.trace.re :=
  (Complex.nonneg_iff.mp h.trace_nonneg).1

end TN

section CQ

variable {X E : Type} [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E]

lemma cqOp_apply (A : X → Matrix E E ℂ) (p q : X × E) :
    cqOp A p q = if p.1 = q.1 then A p.1 p.2 q.2 else 0 := rfl

lemma cqOp_conjT (A : X → Matrix E E ℂ) : (cqOp A)ᴴ = cqOp (fun x => (A x)ᴴ) := by
  ext ⟨x, i⟩ ⟨y, j⟩
  simp only [conjTranspose_apply, cqOp_apply]
  by_cases h : x = y
  · subst h; simp
  · rw [if_neg (Ne.symm h), if_neg h, star_zero]

lemma cqOp_psd {A : X → Matrix E E ℂ} (hA : ∀ x, (A x).PosSemidef) : (cqOp A).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ (fun v => ?_)
  · rw [Matrix.IsHermitian, cqOp_conjT]
    congr 1; funext x; exact (hA x).1.eq
  · have : star v ⬝ᵥ (cqOp A *ᵥ v) =
        ∑ x, star (fun e => v (x, e)) ⬝ᵥ (A x *ᵥ fun e => v (x, e)) := by
      simp only [dotProduct, mulVec, cqOp_apply, Fintype.sum_prod_type, Pi.star_apply,
        Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun i _ => ?_))
      rw [Finset.sum_eq_single x]
      · simp
      · intro x' _ hx'; simp [Ne.symm hx']
      · simp
    rw [this]
    exact Finset.sum_nonneg (fun x _ => (hA x).dotProduct_mulVec_nonneg _)

lemma trace_cqOp (A : X → Matrix E E ℂ) : (cqOp A).trace = ∑ x, (A x).trace := by
  simp [trace, cqOp_apply, Fintype.sum_prod_type]

end CQ

lemma trace_ecBlocks {X E C T : Type} [Fintype E] [Fintype C] [DecidableEq C] [Fintype T]
    [DecidableEq T] (σ' : X → C → T → Matrix E E ℂ) (x : X) :
    (ecBlocks σ' x).trace = ∑ c, ∑ τ, (σ' x c τ).trace := by
  simp only [trace, diag, ecBlocks, Matrix.of_apply, Fintype.sum_prod_type, and_self, if_true]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [Finset.sum_comm]

/-- The secrecy quantity is at most the trace. -/
lemma secrecy_le_trace {X Z S E : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
    [Nonempty Z] [Fintype S] [Nonempty S] [Fintype E] [DecidableEq E]
    (ρ : X → Matrix E E ℂ) (hρ : ∀ x, (ρ x).PosSemidef) (h : S → X → Z) :
    secrecy ρ h ≤ (cqOp ρ).trace.re := by
  have hZ0 : (0 : ℝ) < Fintype.card Z := by exact_mod_cast Fintype.card_pos
  have hS0 : (0 : ℝ) < Fintype.card S := by exact_mod_cast Fintype.card_pos
  have hterm : ∀ s, (1 / 2 : ℝ) * WildeQIT.traceNorm (cqOp (hashBlocks ρ h s) -
      cqOp (fun _ : Z => ((Fintype.card Z : ℂ)⁻¹) • margE ρ)) ≤ (cqOp ρ).trace.re := by
    intro s
    have hp1 : (cqOp (hashBlocks ρ h s)).PosSemidef := by
      apply cqOp_psd; intro z
      exact Matrix.posSemidef_sum _ (fun x _ => hρ x)
    have hp2 : (cqOp (fun _ : Z => ((Fintype.card Z : ℂ)⁻¹) • margE ρ)).PosSemidef := by
      apply cqOp_psd; intro z
      apply Matrix.PosSemidef.smul (Matrix.posSemidef_sum _ (fun x _ => hρ x))
      rw [show ((Fintype.card Z : ℂ))⁻¹ = (((Fintype.card Z : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl]
      exact Complex.zero_le_real.mpr (inv_nonneg.mpr hZ0.le)
    have e1 : (cqOp (hashBlocks ρ h s)).trace = (cqOp ρ).trace := by
      rw [trace_cqOp, trace_cqOp]
      simp only [hashBlocks, trace_sum]
      exact Finset.sum_fiberwise _ _ _
    have e2 : (cqOp (fun _ : Z => ((Fintype.card Z : ℂ)⁻¹) • margE ρ)).trace = (cqOp ρ).trace := by
      rw [trace_cqOp, trace_cqOp]
      simp only [trace_smul, margE, trace_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        smul_eq_mul]
      rw [← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hZ0.ne'), one_mul]
    have := tn_sub_le (cqOp (hashBlocks ρ h s)) (cqOp (fun _ : Z => ((Fintype.card Z : ℂ)⁻¹) •
      margE ρ))
    rw [traceNorm_psd hp1, traceNorm_psd hp2, e1, e2] at this
    linarith
  unfold secrecy
  calc (1 / (Fintype.card S : ℝ)) * ∑ s, (1 / 2 : ℝ) * WildeQIT.traceNorm (cqOp (hashBlocks ρ h s) -
      cqOp (fun _ : Z => ((Fintype.card Z : ℂ)⁻¹) • margE ρ))
      ≤ (1 / (Fintype.card S : ℝ)) * ∑ _s : S, (cqOp ρ).trace.re := by
        apply mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun s _ => hterm s))
        positivity
    _ = (cqOp ρ).trace.re := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        field_simp

lemma twoPow_le (y : EReal) (H : ℝ) (hy : (H : EReal) ≤ y) :
    twoPow (-y) ≤ ENNReal.ofReal (Real.rpow 2 (-H)) := by
  induction y using EReal.rec with
  | bot => simp at hy
  | top =>
    have : -(⊤ : EReal) = ⊥ := rfl
    rw [this]; simp [twoPow]
  | coe y0 =>
    rw [EReal.coe_le_coe_iff] at hy
    have e : -((y0 : ℝ) : EReal) = ((-y0 : ℝ) : EReal) := rfl
    rw [e]
    unfold twoPow
    simp only [EReal.coe_ne_top, EReal.coe_ne_bot, if_false, EReal.toReal_coe]
    apply ENNReal.ofReal_le_ofReal
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

end T2

theorem solution (k n ℓ : ℕ) (Qtol leak εtot : ℝ) {E C S Z : Type} [Fintype E] [DecidableEq E]
    [Fintype C] [DecidableEq C] [Fintype S] [Nonempty S] [Fintype Z] [DecidableEq Z]
    [Nonempty Z]
    (P : PMF ((Fin (k + n) → Bool) × (Fin (k + n) → Bool)))
    (σ : (Fin n → Bool) → Matrix E E ℂ) (hσ : ∀ x, (σ x).PosSemidef)
    (hσtr : (cqOp σ).trace.re = (peProb Qtol P).toReal) (hEUR : EURHolds Qtol P σ)
    (hC : (Fintype.card C : ℝ) ≤ (2 : ℝ) ^ leak)
    (σ' : (t : ℕ) → (Fin n → Bool) → C → Fin (2 ^ t) → Matrix E E ℂ)
    (σpass : (t : ℕ) → (Fin n → Bool) → Matrix (E × C × Fin (2 ^ t)) (E × C × Fin (2 ^ t)) ℂ)
    (hEC : ∀ t, IsECVerification σ (σ' t) (σpass t))
    (pcor : ℕ → ℝ) (hcor : ∀ t, pcor t ≤ ((2 : ℝ) ^ t)⁻¹)
    (h : S → (Fin n → Bool) → Z) (hH : IsTwoStarUniversal h) (hZ : Fintype.card Z = 2 ^ ℓ)
    (h8 : (⨅ (ν : ℝ) (_ : 0 < ν ∧ ν < 1 / 2 - Qtol) (t : ℕ),
        ENNReal.ofReal (((2 : ℝ) ^ t)⁻¹) + epsPe k n Qtol ν +
          ENNReal.ofReal (Real.sqrt ((2 : ℝ) ^ ((ℓ : ℝ) - hStar n Qtol leak ν t) / 3))) ≤
        ENNReal.ofReal εtot) :
    ∃ t : ℕ, pcor t + secrecy (σpass t) h ≤ εtot := by
  -- notation
  set F : ℝ → ℕ → ℝ≥0∞ := fun ν t => ENNReal.ofReal (((2 : ℝ) ^ t)⁻¹) + epsPe k n Qtol ν +
    ENNReal.ofReal (Real.sqrt ((2 : ℝ) ^ ((ℓ : ℝ) - hStar n Qtol leak ν t) / 3)) with hFdef
  set g : ℕ → ℝ≥0∞ := fun t => ⨅ (ν : ℝ) (_ : 0 < ν ∧ ν < 1 / 2 - Qtol), F ν t with hgdef
  have hpe1 : peProb Qtol P ≤ 1 := by
    unfold peProb
    rw [PMF.toOuterMeasure_apply]
    calc ∑' x, {w | peEvent Qtol w}.indicator (⇑(samplingLaw P)) x ≤ ∑' x, samplingLaw P x :=
          ENNReal.tsum_le_tsum (fun x => Set.indicator_le_self _ (⇑(samplingLaw P)) x)
      _ = 1 := (samplingLaw P).tsum_coe
  have hepsfin : ∀ ν, epsPe k n Qtol ν ≠ ⊤ := by
    intro ν
    apply ne_top_of_le_ne_top ENNReal.one_ne_top
    refine iSup_le (fun z => ?_)
    unfold failProb
    rw [PMF.toOuterMeasure_apply]
    calc ∑' x, {tst : KSub k n | failEvent k n Qtol ν z tst.1}.indicator
          (⇑(uniformSubset k n)) x ≤ ∑' x, uniformSubset k n x :=
          ENNReal.tsum_le_tsum (fun x => Set.indicator_le_self _ (⇑(uniformSubset k n)) x)
      _ = 1 := (uniformSubset k n).tsum_coe
  have hA1 : (cqOp σ).trace.re ≤ 1 := by
    rw [hσtr]; exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hpe1)
  -- the accepted branch is subnormalised
  have hsubt : ∀ t, IsSubnormCQ (σpass t) := by
    intro t
    obtain ⟨hσ'psd, hσsum, hpassPsd, hle⟩ := hEC t
    refine ⟨hpassPsd, ?_⟩
    have h1 := T2.trace_re_nonneg (Matrix.le_iff.mp hle)
    have e : (cqOp (ecBlocks (σ' t))).trace = (cqOp σ).trace := by
      rw [T2.trace_cqOp, T2.trace_cqOp]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [T2.trace_ecBlocks, ← hσsum x, trace_sum]
      refine Finset.sum_congr rfl (fun c _ => ?_)
      rw [trace_sum]
    rw [trace_sub, Complex.sub_re, e] at h1
    linarith
  -- key bound: for every `t` and admissible `ν`
  have hkey : ∀ t, ∀ ν, 0 < ν ∧ ν < 1 / 2 - Qtol →
      ENNReal.ofReal (secrecy (σpass t) h) ≤ epsPe k n Qtol ν +
        ENNReal.ofReal (Real.sqrt ((2 : ℝ) ^ ((ℓ : ℝ) - hStar n Qtol leak ν t) / 3)) := by
    intro t ν hν
    by_cases hcase : (epsPe k n Qtol ν).toReal < (cqOp (σpass t)).trace.re
    · -- Theorem 1 with the smoothing parameter `√ε_pe(ν)` and Proposition 11
      have h11 := LeftoverQKD.proposition_11 k n t Qtol leak P σ hσ hσtr hEUR hC (σ' t)
        (σpass t) (hEC t) ν hν.1 hν.2 hcase
      set ε := Real.sqrt (epsPe k n Qtol ν).toReal with hεdef
      have hε0 : 0 ≤ ε := Real.sqrt_nonneg _
      have hεlt : ε < Real.sqrt (cqOp (σpass t)).trace.re :=
        Real.sqrt_lt_sqrt ENNReal.toReal_nonneg hcase
      have hT1 := LeftoverQKD.theorem_1 (σpass t) (hsubt t) ε hε0 hεlt h hH
      have hε2 : ε ^ 2 = (epsPe k n Qtol ν).toReal := Real.sq_sqrt ENNReal.toReal_nonneg
      have hε1 : ε < 1 := by
        have : ε ^ 2 < 1 := by rw [hε2]; linarith [(hsubt t).2]
        nlinarith
      have hk := hT1.2.1 ε hε0 hε1
      have h1 := hT1.1
      rw [hε2, ENNReal.ofReal_toReal (hepsfin ν)] at h1
      refine h1.trans (add_le_add le_rfl ?_)
      set H := hStar n Qtol leak ν t
      have hZr : (Fintype.card Z : ℝ) = (2 : ℝ) ^ ℓ := by rw [hZ]; push_cast; ring
      have hZ1 : (1 : ℝ) ≤ Fintype.card Z := by exact_mod_cast Fintype.card_pos
      have hb1 : ENNReal.ofReal (((Fintype.card Z : ℝ) - 1) * kappa ε) ≤
          ENNReal.ofReal ((2 : ℝ) ^ ℓ * (4 / 3)) := by
        apply ENNReal.ofReal_le_ofReal
        rw [← hZr]
        apply mul_le_mul (by linarith) hk.2 (by linarith [hk.1]) (by linarith)
      have hb2 := T2.twoPow_le _ H h11
      have hprod : ENNReal.ofReal (((Fintype.card Z : ℝ) - 1) * kappa ε) *
          twoPow (-smoothHmin ε (cqOp (σpass t))) ≤
          ENNReal.ofReal ((2 : ℝ) ^ ℓ * (4 / 3) * Real.rpow 2 (-H)) := by
        calc ENNReal.ofReal (((Fintype.card Z : ℝ) - 1) * kappa ε) *
            twoPow (-smoothHmin ε (cqOp (σpass t)))
            ≤ ENNReal.ofReal ((2 : ℝ) ^ ℓ * (4 / 3)) * ENNReal.ofReal (Real.rpow 2 (-H)) :=
              mul_le_mul' hb1 hb2
          _ = ENNReal.ofReal ((2 : ℝ) ^ ℓ * (4 / 3) * Real.rpow 2 (-H)) :=
              (ENNReal.ofReal_mul (by positivity)).symm
      have hpow := ENNReal.rpow_le_rpow hprod (by norm_num : (0 : ℝ) ≤ 1 / 2)
      have hnn : 0 ≤ (2 : ℝ) ^ ℓ * (4 / 3) * Real.rpow 2 (-H) := by
        have : 0 ≤ Real.rpow 2 (-H) := Real.rpow_nonneg (by norm_num) _
        positivity
      rw [ENNReal.ofReal_rpow_of_nonneg hnn (by norm_num)] at hpow
      refine (mul_le_mul' le_rfl hpow).trans (le_of_eq ?_)
      -- `½ √(2^ℓ · 4/3 · 2^{-H}) = √(2^{ℓ-H}/3)`
      have e1 : (2 : ℝ) ^ ℓ * (4 / 3) * Real.rpow 2 (-H) = 4 * ((2 : ℝ) ^ ((ℓ : ℝ) - H) / 3) := by
        rw [show ((ℓ : ℝ) - H) = (ℓ : ℝ) + (-H) by ring, Real.rpow_add (by norm_num),
          Real.rpow_natCast, Real.rpow_eq_pow]
        ring
      rw [e1, ← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num),
        show Real.sqrt 4 = 2 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      rw [ENNReal.ofReal_mul (by norm_num), ← mul_assoc]
      rw [show (1 / 2 : ℝ≥0∞) * ENNReal.ofReal 2 = 1 by
        rw [ENNReal.ofReal_ofNat, one_div, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]]
      rw [one_mul]
    · -- small acceptance probability
      push_neg at hcase
      have hs := T2.secrecy_le_trace (σpass t) (hsubt t).1 h
      calc ENNReal.ofReal (secrecy (σpass t) h) ≤ ENNReal.ofReal (epsPe k n Qtol ν).toReal :=
            ENNReal.ofReal_le_ofReal (hs.trans hcase)
        _ = epsPe k n Qtol ν := ENNReal.ofReal_toReal (hepsfin ν)
        _ ≤ _ := le_self_add
  -- bound for every `t`
  have hbound : ∀ t, ENNReal.ofReal (pcor t + secrecy (σpass t) h) ≤ g t := by
    intro t
    refine le_iInf₂ (fun ν hν => ?_)
    calc ENNReal.ofReal (pcor t + secrecy (σpass t) h)
        ≤ ENNReal.ofReal (pcor t) + ENNReal.ofReal (secrecy (σpass t) h) := ENNReal.ofReal_add_le
      _ ≤ ENNReal.ofReal (((2 : ℝ) ^ t)⁻¹) + (epsPe k n Qtol ν +
          ENNReal.ofReal (Real.sqrt ((2 : ℝ) ^ ((ℓ : ℝ) - hStar n Qtol leak ν t) / 3))) :=
          add_le_add (ENNReal.ofReal_le_ofReal (hcor t)) (hkey t ν hν)
      _ = F ν t := by simp only [hFdef]; rw [add_assoc]
  have hgpos : ∀ t, 0 < g t := by
    intro t
    have : ENNReal.ofReal (((2 : ℝ) ^ t)⁻¹) ≤ g t := by
      refine le_iInf₂ (fun ν _ => ?_)
      simp only [hFdef]
      rw [add_assoc]
      exact le_self_add
    exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by positivity)) this
  -- the infimum over `t` is attained
  have hM : (⨅ t, g t) ≤ ENNReal.ofReal εtot := by
    refine le_trans ?_ h8
    refine le_iInf (fun ν => le_iInf (fun hν => le_iInf (fun t => ?_)))
    exact (iInf_le _ t).trans ((iInf_le _ ν).trans (iInf_le _ hν))
  have hexists : ∃ t, g t ≤ ENNReal.ofReal εtot := by
    -- a uniform lower bound for the binary entropy on `[Q_tol, ½]`
    have hcont : Continuous WildeQIT.binaryEntropy := by
      have : WildeQIT.binaryEntropy =
          fun p => (Real.negMulLog p + Real.negMulLog (1 - p)) / Real.log 2 := by
        funext p; simp only [WildeQIT.binaryEntropy, Real.negMulLog, Real.logb]; ring
      rw [this]
      exact (Real.continuous_negMulLog.add
        (Real.continuous_negMulLog.comp (continuous_const.sub continuous_id))).div_const _
    obtain ⟨m, hm⟩ := (isCompact_Icc (a := Qtol) (b := 1 / 2)).bddBelow_image hcont.continuousOn
    set Hm : ℝ := (n : ℝ) * (1 - m) - leak with hHm
    have hH : ∀ ν t, 0 < ν ∧ ν < 1 / 2 - Qtol → hStar n Qtol leak ν t ≤ Hm - t := by
      intro ν t hν
      have hmem : WildeQIT.binaryEntropy (Qtol + ν) ∈
          WildeQIT.binaryEntropy '' Set.Icc Qtol (1 / 2) :=
        ⟨Qtol + ν, ⟨by linarith [hν.1], by linarith [hν.2]⟩, rfl⟩
      have := hm hmem
      unfold hStar
      rw [hHm]
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith
    set y : ℝ := 3 * (|εtot| + 1) ^ 2 / (2 : ℝ) ^ ((ℓ : ℝ) - Hm) with hy
    obtain ⟨T0, hT0⟩ := pow_unbounded_of_one_lt y (by norm_num : (1 : ℝ) < 2)
    have hbig : ∀ t, T0 ≤ t → ENNReal.ofReal εtot + 1 ≤ g t := by
      intro t ht
      refine le_iInf₂ (fun ν hν => ?_)
      have h2t : y < (2 : ℝ) ^ t :=
        lt_of_lt_of_le hT0 (pow_le_pow_right₀ (by norm_num) ht)
      have hpos : 0 < (2 : ℝ) ^ ((ℓ : ℝ) - Hm) := Real.rpow_pos_of_pos (by norm_num) _
      have hexp : (2 : ℝ) ^ ((ℓ : ℝ) - Hm) * (2 : ℝ) ^ t ≤
          (2 : ℝ) ^ ((ℓ : ℝ) - hStar n Qtol leak ν t) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num)]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        linarith [hH ν t hν]
      have hlarge : 3 * (|εtot| + 1) ^ 2 ≤ (2 : ℝ) ^ ((ℓ : ℝ) - hStar n Qtol leak ν t) := by
        have : 3 * (|εtot| + 1) ^ 2 = (2 : ℝ) ^ ((ℓ : ℝ) - Hm) * y := by
          rw [hy]; field_simp
        rw [this]
        exact le_trans (mul_le_mul_of_nonneg_left h2t.le hpos.le) hexp
      have hsq : |εtot| + 1 ≤ Real.sqrt ((2 : ℝ) ^ ((ℓ : ℝ) - hStar n Qtol leak ν t) / 3) := by
        apply Real.le_sqrt_of_sq_le
        linarith
      calc ENNReal.ofReal εtot + 1 ≤ ENNReal.ofReal (|εtot| + 1) := by
            rw [ENNReal.ofReal_add (abs_nonneg _) zero_le_one, ENNReal.ofReal_one]
            exact add_le_add (ENNReal.ofReal_le_ofReal (le_abs_self _)) le_rfl
        _ ≤ ENNReal.ofReal (Real.sqrt ((2 : ℝ) ^ ((ℓ : ℝ) - hStar n Qtol leak ν t) / 3)) :=
            ENNReal.ofReal_le_ofReal hsq
        _ ≤ F ν t := by simp only [hFdef]; exact le_add_self
    by_contra hne
    push_neg at hne
    set mfin := (Finset.range T0).inf g with hmfin
    have hlow : ∀ t, min mfin (ENNReal.ofReal εtot + 1) ≤ g t := by
      intro t
      by_cases ht : t < T0
      · exact (min_le_left _ _).trans (Finset.inf_le (Finset.mem_range.mpr ht))
      · exact (min_le_right _ _).trans (hbig t (not_lt.mp ht))
    have hlt1 : ENNReal.ofReal εtot < mfin := by
      rw [hmfin, Finset.lt_inf_iff ENNReal.ofReal_lt_top]
      exact fun t _ => hne t
    have hlt2 : ENNReal.ofReal εtot < ENNReal.ofReal εtot + 1 :=
      ENNReal.lt_add_right ENNReal.ofReal_ne_top one_ne_zero
    have : ENNReal.ofReal εtot < ⨅ t, g t :=
      lt_of_lt_of_le (lt_min hlt1 hlt2) (le_iInf hlow)
    exact absurd hM (not_le.mpr this)
  obtain ⟨t, ht⟩ := hexists
  refine ⟨t, ?_⟩
  have hpos : 0 < εtot := ENNReal.ofReal_pos.mp (lt_of_lt_of_le (hgpos t) ht)
  exact (ENNReal.ofReal_le_ofReal_iff hpos.le).mp ((hbound t).trans ht)

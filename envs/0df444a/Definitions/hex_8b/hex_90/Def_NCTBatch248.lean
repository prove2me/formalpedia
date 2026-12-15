-- Prove2me | Definitions.hex_8b.hex_90.Def_NCTBatch248
-- name    : NCTBatch248
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T08:04:40.964578+00:00
-- url     : https://prove2.me/theorems/8b90e789-1d4b-5445-9bd6-8ab93afbe32e
-- title:
--   The answer reduction stage for tailored verifiers
-- statement:
--   The implemented answer reduction satisfies the running time, completeness, and soundness requirements for the level-five stage. This supplies the second component of the tailored compression construction.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Background/Tailored/AnswerReduction/ArContract.lean
--   Companion modules in the same revision include MIPRE.Background.Tailored.AnswerReduction.ArWithin, MIPRE.Background.Tailored.AnswerReduction.ArInstance.

import Definitions.hex_61.hex_46.Def_NCTBatch245
import Definitions.hex_23.hex_6a.Def_NCTBatch236
import Definitions.hex_cf.hex_19.Def_NCTBatch242
import Definitions.hex_b3.hex_1b.Def_NCTBatch246
import Definitions.hex_3e.hex_2b.Def_NCTCompose01

/- MIPRE.Background.Tailored.AnswerReduction.ArWithin -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/


section

/-!
# The complexity clause of the answer reduction

Slice P4h of `planning/aldous-lyons-track.md`, concluded: the output verifier of the answer
reduction (`ArRoutine.output`) is within the contract's output budget
(`TailoredAnswerReduction.within`): an input within `inBudget λ μ n` with `|𝒱| ≤ σ` gives an
output whose sampler, calculator and processor run within `outBound bound λ μ σ n` at degree
`outDegree deg μ`, whose questions have dimension and whose lengths are at most the same bound,
for a polynomial `bound` and a degree `deg` depending only on the routine (`output_within`), under
the one hypothesis that the routine's parameter program runs in polynomial time
(`ArRoutine.ParTime`). The calculator halting on every input, the contract's `len_total`, is
`ArRoutine.lenD_total`.
-/

noncomputable section

namespace MIPRE.Tailored.AnsRed.Typed

open Cost MIPRE.CL MIPRE.Pipeline

/-- A monomial bound below a larger one. -/
theorem pow_le_pow_of_le' {W K c m C M : ℕ} (hc : c ≤ C) (hm : m ≤ M) :
    (c * (W + 1) ^ m) ^ (K + 1) ≤ (C * (W + 1) ^ M) ^ (K + 1) :=
  Nat.pow_le_pow_left (Nat.mul_le_mul hc (Nat.pow_le_pow_right (by omega) hm)) _

namespace ArRoutine

variable {R : ArRoutine}

/-- **The complexity clause of the answer reduction** (`TailoredAnswerReduction.within`): an input
within `inBudget λ μ n` with `|𝒱| ≤ σ` gives an output within `outBound bound λ μ σ n` at degree
`outDegree deg μ`, for a polynomial `bound` and a degree `deg` depending only on the routine. -/
theorem output_within (hR : R.ParTime) (ℓ : ℕ) : ∃ (bound : Polynomial ℕ) (deg : ℕ),
    ∀ (V : TailoredVerifier (ℓ + 1)) (lam mu sigma n : ℕ),
      V.Within n (AnswerReduction.inBudget lam mu n) → V.size ≤ sigma →
      (R.output V lam mu sigma).Within n
        (Budget.uniform (AnswerReduction.outBound bound lam mu sigma n)
          (AnswerReduction.outDegree deg mu)) := by
  obtain ⟨cS, mS, eS, hS⟩ := arSampler_time hR ℓ
  obtain ⟨cm, mm, em, hdim⟩ := arSampler_dim_pdom hR ℓ
  obtain ⟨cL, mL, eL, hL⟩ := lenD_time hR
  obtain ⟨cP, mP, eP, hP⟩ := lpD_time ℓ hR
  obtain ⟨cB, mB, eB, hB⟩ := lenD_len_pdom hR
  set C := cS + cm + cL + cP + cB
  set M := mS + mm + mL + mP + mB
  refine ⟨Polynomial.C C * (Polynomial.X + 1) ^ M, eS + eL + eP,
    fun V lam mu sigma n hV hsz => ?_⟩
  set W := AnswerReduction.arg lam mu sigma n with hWdef
  have hW : AnswerReduction.arg lam mu sigma n ≤ W := le_rfl
  obtain ⟨hQ, hs, -, -⟩ := le_of_arg_le hW
  have hbd : AnswerReduction.outBound (Polynomial.C C * (Polynomial.X + 1) ^ M) lam mu sigma n =
      (C * (W + 1) ^ M) ^ (mu + 1) := by
    simp [AnswerReduction.outBound, hWdef]
  have hSz : esize V.sampler.prog ≤ W := ((le_max_left _ _).trans hsz).trans hs
  have hVS : V.sampler.TimeBoundAt n ((lam * n + 1) ^ mu) mu := hV.1
  have hVd : V.sampler.dim n ≤ W := hV.2.1.trans hQ
  -- a run dominated at `X = |d| + 1` is within the output bound
  have hrun : ∀ {c m e : ℕ} (p : Prog) (d : Data), c ≤ C → m ≤ M → e ≤ eS + eL + eP →
      (∃ r t, PDom W (d.size + 1) mu c m e t ∧ p.Runs (.cons (encode n) d) r t) →
      HaltsWithin p (.cons (encode n) d)
        ((C * (W + 1) ^ M) ^ (mu + 1) * (d.size + 1) ^ ((eS + eL + eP) * (mu + 1))) := by
    intro c m e p d hc hm he ⟨r, t, ht, hr⟩
    refine ⟨r, t, ht.le_final.trans ?_, hr⟩
    exact Nat.mul_le_mul (pow_le_pow_of_le' hc hm)
      (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right _ he))
  -- a dominated number at `X = 1` is below the output bound
  have hnum : ∀ {c m e v : ℕ}, c ≤ C → m ≤ M → PDom W 1 mu c m e v →
      v ≤ (C * (W + 1) ^ M) ^ (mu + 1) := by
    intro c m e v hc hm h
    have h' := h.le_final
    simp only [one_pow, Nat.mul_one] at h'
    exact h'.trans (pow_le_pow_of_le' hc hm)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- the sampler's time
    simp only [Budget.uniform_S, Budget.uniform_k, hbd, AnswerReduction.outDegree]
    exact (hS V.sampler lam mu sigma n hW hSz hVS).mono (pow_le_pow_of_le' (by omega) (by omega))
      (Nat.mul_le_mul_right _ (by omega))
  · -- the dimension
    simp only [Budget.uniform_d, hbd]
    exact hnum (by omega) (by omega) (hdim V.sampler lam mu sigma n le_rfl hW hVd)
  · -- the calculator's time
    simp only [Budget.uniform_D, Budget.uniform_k, hbd, AnswerReduction.outDegree]
    intro d
    exact hrun _ d (by omega) (by omega) (by omega)
      (hL lam mu sigma n d (by omega) hW le_rfl)
  · -- the processor's time
    simp only [Budget.uniform_D, Budget.uniform_k, hbd, AnswerReduction.outDegree]
    intro d
    exact hrun _ d (by omega) (by omega) (by omega)
      (hP V lam mu sigma n d (by omega) hW hsz hVS le_rfl)
  · -- the lengths
    simp only [Budget.uniform_B, hbd]
    intro x κ k hk
    exact hnum (by omega) (by omega) (hB lam mu sigma n le_rfl hW x κ k hk)

end ArRoutine

end MIPRE.Tailored.AnsRed.Typed

end
end

/- MIPRE.Background.Tailored.AnswerReduction.ArInstance -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/




section

/-!
# The routine of the answer reduction, fixed

Slice P4i of `planning/aldous-lyons-track.md`: the parameter routine of the answer-reduced
verifier (`ArRoutine`) at the parameters of `MIPRE/Tailored/AnsRed/ArParams.lean`, for constants
`κ` with `E₂ ≥ 1` (`arRoutine`): the field and selector widths `t, j`, the degree `17`, the
PCP's dimensions, the parameter program `arParCore` and the circuit function `arCircF` at the
builder `lstarProgF` of the output indicator's program. Its parameter program runs in polynomial
time (`arRoutine_parTime`), and its circuits are those of the honest PCPs' hypotheses
(`arRoutine_circ`), which hold for every input within the input budget (`honestHyp_arRoutine`).
-/

noncomputable section

namespace MIPRE.Tailored.AnsRed.Typed

open Cost Cost.PolyTimeFun MIPRE.CL MIPRE.SAT

variable (κ : Params.ArConsts) (hE : 1 ≤ κ.E₂)

/-- The field and selector widths at `(λ, μ, σ)`. -/
def arFam (lam mu sigma : ℕ) : LdFamily where
  t n := Params.pTw κ lam mu sigma n
  ht n := Params.one_le_pTw κ lam mu sigma n hE
  j n := Params.pJ κ lam mu sigma n
  hjt n := Params.pJ_le_pTw κ lam mu sigma n hE

set_option maxRecDepth 100000 in
/-- **The routine of the answer reduction.** -/
def arRoutine : ArRoutine where
  fam := arFam κ hE
  d _ _ _ _ := Params.pD
  L := Params.pL κ
  hLM lam mu sigma n := Params.pL_m_le κ lam mu sigma n
  extra := Params.pExtra κ
  parCore := arParCore κ
  closed := arParCore_closed κ
  runs := arParCore_runs κ
  circF := arCircF lstarProgF
  circ_wf := arCircF_wf
  circ_inputs V lam mu sigma n x y :=
    arCircF_inputs (fun L P p => lstarProgF_apply L P p) κ V lam mu sigma n x y
  circ_size V lam mu sigma n x y :=
    arCircF_size (fun L P p => lstarProgF_apply L P p) κ V lam mu sigma n x y

theorem arRoutine_params (lam mu sigma n : ℕ) :
    (arRoutine κ hE).params lam mu sigma n = arParams (Params.pTw κ lam mu sigma n)
      (Params.pJ κ lam mu sigma n) Params.pD (Params.pL κ lam mu sigma n)
      (Params.pExtra κ lam mu sigma n) := rfl

/-- **The routine's parameter program runs in polynomial time.** -/
theorem arRoutine_parTime : (arRoutine κ hE).ParTime := arParCore_time κ

set_option maxRecDepth 100000 in
/-- **The routine's circuits are those of the honest PCPs' hypotheses.** -/
theorem arRoutine_circ {ℓ : ℕ} (V : TailoredVerifier ℓ) (lam mu sigma n : ℕ) :
    (arRoutine κ hE).circ lam mu sigma n V =
      Params.arCc (κ := κ) (lam := lam) (mu := mu) (sigma := sigma) V := by
  funext z
  exact arCircF_apply (fun L P p => lstarProgF_apply L P p) κ V.progs lam mu sigma n _ _

/-- The constant of `L*`'s running time. -/
def lstarE : ℕ := Params.exists_lstarTime.choose

theorem one_le_lstarE : 1 ≤ lstarE := Params.exists_lstarTime.choose_spec.1

theorem lstarTime_lstarE : Params.LstarTime lstarE := Params.exists_lstarTime.choose_spec.2

/-- **The honest PCPs' hypotheses hold for the routine's circuits**, for an input within the
input budget with `|𝒱| ≤ σ` and `λ, μ ≥ 1`, once `E₁ ≥ 2E` and `c₀` is the size of `L*`'s
program. -/
theorem honestHyp_arRoutine (hE₁ : 2 * lstarE ≤ κ.E₁) (hc₀ : κ.c₀ = lstarProgSize₀) {ℓ : ℕ}
    (V : TailoredVerifier ℓ) {lam mu sigma n : ℕ} (hlam : 1 ≤ lam) (hmu : 1 ≤ mu)
    (hV : V.Within n (AnswerReduction.inBudget lam mu n)) (hsz : V.size ≤ sigma) :
    HonestHyp ((arRoutine κ hE).L lam mu sigma n) V n (Params.arPrm lam mu n)
      ((arRoutine κ hE).circ lam mu sigma n V) (Params.pT κ lam mu n) := by
  rw [arRoutine_circ]
  have hS : Params.LstarSize κ.c₀ := hc₀ ▸ Params.lstarSize_lstarProgSize₀
  exact Params.honestHyp_ar hE₁ one_le_lstarE lstarTime_lstarE hS V hlam hmu hV hsz

end MIPRE.Tailored.AnsRed.Typed

end

end

/- MIPRE.Background.Tailored.AnswerReduction.ArContract -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/




section

/-!
# The answer reduction's contract, from its routine

Slice P4i of `planning/aldous-lyons-track.md`: the output verifier of the routine `arRoutine`
inhabits `TailoredAnswerReduction 5` (`tailoredAnswerReductionOf`), given the two facts about the
field the soundness clause needs: the field-size conditions of `valStar_sound_output` and the
bound of its error `24 √(errAR (16⁹ ε))` by the contract's loss `AnswerReduction.delta`. Every
other clause is proved here:

* the programs and the output are the routine's (`arSamplerProg`, `lenPF`, `lpPF`, `output`);
* the complexity clause is `output_within` at the routine's `ParTime`, the calculator's totality
  `lenD_total`;
* completeness is `hasPerfectZPC_output` at the honest PCPs' hypotheses
  (`honestHyp_arRoutine`), for `λ, μ ≥ 1`;
* soundness is `valStar_sound_output` and the error bound for `μ ≥ 1`; for `μ = 0` the loss is
  at least `1` and there is nothing to prove.
-/

noncomputable section

namespace MIPRE.Tailored.AnsRed.Typed

open Cost MIPRE.CL MIPRE.SAT

/-- At `μ = 0` the loss is at least `1`. -/
theorem one_le_delta_mu_zero {a b : ℝ} (ha : 0 ≤ a) {lam sigma n : ℕ} (hs : 1 ≤ sigma)
    {ε : ℝ} (hε : 0 < ε) : 1 ≤ AnswerReduction.delta a b lam 0 sigma n ε := by
  unfold AnswerReduction.delta
  have hσ : (1 : ℝ) ≤ (sigma : ℝ) ^ a := Real.one_le_rpow (by exact_mod_cast hs) ha
  simp only [Nat.cast_zero, zero_mul, neg_zero, Real.rpow_zero, one_mul]
  have := Real.rpow_nonneg hε.le b
  nlinarith

/-- A verifier's description length is at least `1`. -/
theorem one_le_size {ℓ : ℕ} (V : TailoredVerifier ℓ) : 1 ≤ V.size :=
  (esize_pos V.sampler.prog).trans_le (le_max_left _ _)

variable (κ : Params.ArConsts) (hE : 1 ≤ κ.E₂)

/-- The output verifier of the routine, for a `5`-level input. -/
abbrev arOut (V : TailoredVerifier 5) (lam mu sigma : ℕ) : TailoredVerifier 7 :=
  (arRoutine κ hE).output (ℓ := 4) V lam mu sigma

/-- **The answer reduction's contract**, from the routine, given the field-size conditions and the
bound of the soundness error by the contract's loss, or the loss at least `1`. -/
def tailoredAnswerReductionOf (hE₁ : 2 * lstarE ≤ κ.E₁) (hc₀ : κ.c₀ = lstarProgSize₀)
    (a b : ℝ) (C : ℕ) (ha : 1 ≤ a) (hb0 : 0 < b) (hb1 : b ≤ 1)
    (hq : ∀ lam mu sigma n, 2 * ((2 ^ Params.pJ κ lam mu sigma n + 1) * Params.pD) ≤
      Fintype.card (Fq (Params.pTw κ lam mu sigma n) (Params.one_le_pTw κ lam mu sigma n hE)))
    (hτ : ∀ lam mu sigma n, 2 * ((Params.pL κ lam mu sigma n).m * chkDeg 5 Params.pD) ≤
      Fintype.card (Fq (Params.pTw κ lam mu sigma n) (Params.one_le_pTw κ lam mu sigma n hE)))
    (herr : ∀ (lam mu sigma n : ℕ) (ε : ℝ), C ≤ n → 2 ≤ n → 1 ≤ lam → 1 ≤ sigma → 0 < ε →
      24 * √(errAR (Params.pTw κ lam mu sigma n) (Params.one_le_pTw κ lam mu sigma n hE)
        (Params.pJ κ lam mu sigma n) Params.pD (Params.pL κ lam mu sigma n) (16 ^ 9 * ε)) ≤
        AnswerReduction.delta a b lam mu sigma n ε ∨ 1 ≤ AnswerReduction.delta a b lam mu sigma n ε) :
    TailoredAnswerReduction 5 where
  a := a
  b := b
  one_le_a := ha
  b_pos := hb0
  b_le_one := hb1
  C := C
  bound := (ArRoutine.output_within (arRoutine_parTime κ hE) 4).choose
  deg := (ArRoutine.output_within (arRoutine_parTime κ hE) 4).choose_spec.choose
  sampler S lam mu sigma := (arRoutine κ hE).toLd.arSampler lam mu sigma S
  samplerProg := (arRoutine κ hE).toLd.arSamplerProg 4
  samplerProg_eq _ _ _ _ := rfl
  len lam mu sigma := (arRoutine κ hE).lenD lam mu sigma
  lenProg := (arRoutine κ hE).lenPF
  lenProg_eq _ _ _ := rfl
  compute := (arRoutine κ hE).lpPF 4
  output V lam mu sigma := arOut κ hE V lam mu sigma
  output_sampler _ _ _ _ := rfl
  output_len _ _ _ _ := rfl
  output_lp _ _ _ _ := rfl
  within V lam mu sigma n hV hsz :=
    (ArRoutine.output_within (arRoutine_parTime κ hE) 4).choose_spec.choose_spec V lam mu sigma n
      hV hsz
  len_total V lam mu sigma n := (arRoutine κ hE).lenD_total lam mu sigma n _
  completeness V lam mu sigma n _ hlam hmu hV hsz h :=
    (arRoutine κ hE).hasPerfectZPC_output V lam mu sigma n
      (Finset.univ.sup fun u => len (Params.pTw κ lam mu sigma n) (Params.pJ κ lam mu sigma n)
        Params.pD (Params.pL κ lam mu sigma n) u)
      (honestHyp_arRoutine κ hE hE₁ hc₀ V hlam hmu hV hsz) (le_refl 17)
      (fun u => Finset.le_sup (f := fun u => len (Params.pTw κ lam mu sigma n)
        (Params.pJ κ lam mu sigma n) Params.pD (Params.pL κ lam mu sigma n) u)
        (Finset.mem_univ u)) h
  soundness V lam mu sigma n ε hC hn2 hlam hV hsz hε hv := by
    have hs : 1 ≤ sigma := (one_le_size V).trans hsz
    rcases Nat.eq_zero_or_pos mu with rfl | hmu
    · exact (sub_nonpos.mpr (one_le_delta_mu_zero (by linarith) hs hε)).trans
        (quantumValue_nonneg _)
    · have h := (arRoutine κ hE).valStar_sound_output V lam mu sigma n
        (Finset.univ.sup fun u => len (Params.pTw κ lam mu sigma n) (Params.pJ κ lam mu sigma n)
          Params.pD (Params.pL κ lam mu sigma n) u)
        (honestHyp_arRoutine κ hE hE₁ hc₀ V hlam hmu hV hsz) (show 1 ≤ 17 by norm_num)
        (fun u => Finset.le_sup (f := fun u => len (Params.pTw κ lam mu sigma n)
          (Params.pJ κ lam mu sigma n) Params.pD (Params.pL κ lam mu sigma n) u)
          (Finset.mem_univ u)) (hq lam mu sigma n) (hτ lam mu sigma n) hε hv
      rcases herr lam mu sigma n ε hC hn2 hlam hs hε with he | he
      · exact (sub_le_sub_left he 1).trans h
      · exact (sub_nonpos.mpr he).trans (quantumValue_nonneg _)

/-! ## The constants -/

/-- **The constants of the answer reduction**: `E₁ = 2E` for the running time of `L*`, `E₂` the
field width's threshold of the soundness error, `c₀` the size of `L*`'s program. -/
def arConsts : Params.ArConsts := ⟨2 * lstarE, e2Min, lstarProgSize₀⟩

theorem one_le_arConsts_E₂ : 1 ≤ arConsts.E₂ := by
  have := seven_le_e2Min; unfold arConsts; dsimp only; omega

/-- **Answer reduction for tailored verifiers** (`thm:tailored-ar`, II:6883): the contract
`TailoredAnswerReduction 5` is inhabited. -/
def tailoredAnswerReduction : TailoredAnswerReduction 5 :=
  tailoredAnswerReductionOf arConsts one_le_arConsts_E₂ le_rfl rfl (errA arConsts : ℝ)
    (LIDT.clB / 2) (errC arConsts) (by exact_mod_cast one_le_errA arConsts)
    (by have := LIDT.clB_pos; linarith) (by have := LIDT.clB_lt_one; linarith)
    (fun lam mu sigma n => (field_hyps arConsts (seven_le_e2Min.trans le_rfl) lam mu sigma n).1)
    (fun lam mu sigma n => (field_hyps arConsts (seven_le_e2Min.trans le_rfl) lam mu sigma n).2)
    (fun _ _ _ _ _ hC hn2 hlam hs hε => errAR_le_delta_or arConsts le_rfl hC hn2 hlam hs hε)

end MIPRE.Tailored.AnsRed.Typed

end

end



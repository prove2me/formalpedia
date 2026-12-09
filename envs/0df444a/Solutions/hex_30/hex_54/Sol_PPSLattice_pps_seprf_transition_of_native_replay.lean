-- Prove2me | solution 1 for PPSLattice.pps_seprf_transition_of_native_replay
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-09T00:50:52.477948+00:00
-- url     : https://prove2.me/submissions/4876c5e0-d3d5-4ca2-91b4-227431ff4670

import Definitions.hex_99.hex_a1.Def_PPSLattice_ComputationalHybridEndpoints
import Definitions.hex_3f.hex_04.Def_PPSLattice_EventApprox
import Definitions.hex_ea.hex_c0.Def_PPSLattice_SEPRF_IsSEPRF
import Definitions.hex_40.hex_ff.Def_PPSLattice_Garb_IsBlindGarb

open QAlgorithms.Complexity
open scoped ENNReal BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace BeyondDS

private theorem untupAux_consField (w cur rest : Str) :
    untupAux cur (selfDelim w ++ rest) = (cur.reverse ++ w) :: untupAux [] rest := by
  induction w generalizing cur with
  | nil => simp [selfDelim, untupAux]
  | cons b w ih =>
    change untupAux cur (b :: b :: (selfDelim w ++ rest)) = _
    simpa [untupAux, List.append_assoc] using ih (b :: cur)

@[simp] theorem untup_tup_checked (fields : List Str) : untup (tup fields) = fields := by
  unfold untup
  induction fields with
  | nil => rfl
  | cons w fields ih =>
    change untupAux [] (selfDelim w ++ tup fields) = w :: fields
    rw [untupAux_consField, ih]
    rfl

@[simp] theorem decNat_encNat_checked (n : ℕ) : decNat (encNat n) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [decNat, encNat]

end BeyondDS

namespace PPSLattice

theorem key_bind_eq_on_support {α β : Type} (p : PMF α) (f g : α → PMF β)
    (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  ext b
  rw [PMF.bind_apply, PMF.bind_apply]
  apply tsum_congr
  intro a
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · rw [(PMF.apply_eq_zero_iff p a).2 ha,zero_mul,zero_mul]

theorem uniformDist_support_length {n : ℕ} {w : Str} (hw : w ∈ (AvgPHETH.uniformDist n).support) :
    w.length = n := by
  unfold AvgPHETH.uniformDist at hw
  rw [PMF.support_map] at hw
  obtain ⟨f,_,h⟩ := hw
  rw [← h, List.length_ofFn]

/-- Turn the adversary's guess into a success bit for a fixed hidden bit. -/
def scoreGuess (bit : Bool) (guess : Bool) : Bool := decide (guess = bit)

/-- A random guess scores a random success bit for either challenge value. -/
theorem uniform_scoreGuess (bit : Bool) :
    (PMF.uniformOfFintype Bool).map (scoreGuess bit) = PMF.uniformOfFintype Bool := by
  apply PMF.ext
  intro b
  cases bit <;> cases b <;>
    simp [PMF.map_apply, tsum_fintype, scoreGuess]

private theorem bool_masses (p : PMF Bool) : p false + p true = 1 := by
  simpa [tsum_fintype, Fintype.sum_bool, add_comm] using p.tsum_coe

private theorem bool_masses_real (p : PMF Bool) : (p false).toReal + (p true).toReal = 1 := by
  rw [← ENNReal.toReal_add (p.apply_ne_top false) (p.apply_ne_top true), bool_masses]
  simp

/-- A uniform binary challenge has success advantage exactly half the difference in
acceptance probabilities of its two fixed-challenge experiments. -/
theorem guessAdvantage_eq_half (guesses : Bool → PMF Bool) :
    |(((PMF.uniformOfFintype Bool).bind (fun bit => (guesses bit).map (scoreGuess bit))) true).toReal -
        1 / 2| =
      |((guesses true) true).toReal - ((guesses false) true).toReal| / 2 := by
  have hfalse : ((guesses false).map (scoreGuess false)) true = guesses false false := by
    simp [PMF.map_apply, tsum_fintype, scoreGuess]
  have htrue : ((guesses true).map (scoreGuess true)) true = guesses true true := by
    simp [PMF.map_apply, tsum_fintype, scoreGuess]
  have hmix :
      ((PMF.uniformOfFintype Bool).bind (fun bit => (guesses bit).map (scoreGuess bit))) true =
        (2:ℝ≥0∞)⁻¹ * guesses false false + (2:ℝ≥0∞)⁻¹ * guesses true true := by
    rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool, hfalse, htrue]
    simp [add_comm]
  rw [hmix, ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_mul]
  · have hmass := bool_masses_real (guesses false)
    have htwo : ((2:ℝ≥0∞)⁻¹).toReal = 1/2 := by norm_num
    rw [htwo, show 1 / 2 * (guesses false false).toReal +
        1 / 2 * (guesses true true).toReal - 1 / 2 =
        ((guesses true true).toReal - (guesses false true).toReal) / 2 by linarith]
    rw [abs_div, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  · exact ENNReal.mul_ne_top (by norm_num) ((guesses false).apply_ne_top false)
  · exact ENNReal.mul_ne_top (by norm_num) ((guesses true).apply_ne_top true)

theorem negligible_of_three_bounds {f e₁ e₂ e₃ : ℕ → ℝ}
    (hf : ∀ lam, 0 ≤ f lam)
    (h₁ : NoisyOWMPC.Negligible e₁) (h₂ : NoisyOWMPC.Negligible e₂) (h₃ : NoisyOWMPC.Negligible e₃)
    (h : ∀ lam ≥ 1, f lam ≤ e₁ lam + e₂ lam + e₃ lam) : NoisyOWMPC.Negligible f := by
  refine ⟨hf,?_⟩
  intro c hc
  obtain ⟨s₁,hs₁⟩ := h₁.2 (c+1) (by linarith)
  obtain ⟨s₂,hs₂⟩ := h₂.2 (c+1) (by linarith)
  obtain ⟨s₃,hs₃⟩ := h₃.2 (c+1) (by linarith)
  refine ⟨max 3 (max (max s₁ s₂) s₃),?_⟩
  intro lam hLam
  have hlam : 3 ≤ lam := (le_max_left _ _).trans hLam
  have hl : (3 : ℝ) ≤ lam := by exact_mod_cast hlam
  have hlp : (0 : ℝ) < lam := by linarith
  have hts := (le_max_right 3 _).trans hLam
  have hts12 := (le_max_left (max s₁ s₂) s₃).trans hts
  have a := hs₁ lam ((le_max_left _ _).trans hts12)
  have b := hs₂ lam ((le_max_right _ _).trans hts12)
  have d := hs₃ lam ((le_max_right _ _).trans hts)
  calc
    f lam ≤ e₁ lam + e₂ lam + e₃ lam := h lam (by omega)
    _ ≤ 3 * (lam : ℝ)^(-(c+1)) := by linarith
    _ ≤ (lam : ℝ) * (lam : ℝ)^(-(c+1)) := mul_le_mul_of_nonneg_right hl (by positivity)
    _ = (lam : ℝ)^(-c) := by
      conv_lhs => lhs; rw [← Real.rpow_one (lam : ℝ)]
      rw [← Real.rpow_add hlp]
      congr 1
      ring

namespace EventApprox

theorem refl {α : Type} (p : PMF α) (ε : ℝ≥0∞) : EventApprox p p ε :=
  fun _ => ⟨le_self_add,le_self_add⟩

theorem symm {α : Type} {p q : PMF α} {ε : ℝ≥0∞} (h : EventApprox p q ε) :
    EventApprox q p ε := fun S => (h S).symm

theorem trans {α : Type} {p q r : PMF α} {ε δ : ℝ≥0∞}
    (h₁ : EventApprox p q ε) (h₂ : EventApprox q r δ) :
    EventApprox p r (ε+δ) := by
  intro S
  constructor
  · calc
      _ ≤ q.toOuterMeasure S+ε := (h₁ S).1
      _ ≤ r.toOuterMeasure S+δ+ε := add_le_add (h₂ S).1 le_rfl
      _ = _ := by ac_rfl
  · calc
      _ ≤ q.toOuterMeasure S+δ := (h₂ S).2
      _ ≤ p.toOuterMeasure S+ε+δ := add_le_add (h₁ S).2 le_rfl
      _ = _ := by rw [add_assoc]

theorem map {α β : Type} {p q : PMF α} {ε : ℝ≥0∞} (h : EventApprox p q ε)
    (f : α → β) : EventApprox (p.map f) (q.map f) ε := by
  intro S
  simpa only [PMF.toOuterMeasure_map_apply] using h (f ⁻¹' S)

private theorem pmf_event_finite {α : Type} (p : PMF α) (S : Set α) :
    p.toOuterMeasure S ≠ ⊤ := by
  rw [PMF.toOuterMeasure_apply]
  exact p.tsum_coe_indicator_ne_top S

/-- Convert an absolute error bound on real event probabilities to an additive
bound on the mission's ENNReal-valued events. -/
theorem ofReal_error {α : Type} {p q : PMF α} {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ S, |(p.toOuterMeasure S).toReal - (q.toOuterMeasure S).toReal| ≤ ε) :
    EventApprox p q (ENNReal.ofReal ε) := by
  intro S
  have hp := pmf_event_finite p S
  have hq := pmf_event_finite q S
  obtain ⟨h₁,h₂⟩ := abs_le.mp (h S)
  constructor
  · apply (ENNReal.toReal_le_toReal hp (ENNReal.add_ne_top.mpr ⟨hq,ENNReal.ofReal_ne_top⟩)).1
    rw [ENNReal.toReal_add hq ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hε]
    linarith
  · apply (ENNReal.toReal_le_toReal hq (ENNReal.add_ne_top.mpr ⟨hp,ENNReal.ofReal_ne_top⟩)).1
    rw [ENNReal.toReal_add hp ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hε]
    linarith

private theorem positive_mass_le {α : Type} {p q : PMF α} {ε : ℝ≥0∞}
    (h : ∀ S : Set α, p.toOuterMeasure S ≤ q.toOuterMeasure S + ε) :
    (∑' x, (p x-q x)) ≤ ε := by
  classical
  let A : Set α := {x | q x < p x}
  have he : q.toOuterMeasure A + (∑' x, (p x-q x)) = p.toOuterMeasure A := by
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← ENNReal.tsum_add]
    apply tsum_congr
    intro x
    by_cases hx : q x < p x
    · simp [A, hx, add_comm (q x), tsub_add_cancel_of_le hx.le]
    · have hle : p x ≤ q x := le_of_not_gt hx
      simp [A, hx, tsub_eq_zero_of_le hle]
  exact (ENNReal.add_le_add_iff_left (pmf_event_finite q A)).1 (by rw [he]; exact h A)

private theorem bind_input_le {α β : Type} {p q : PMF α} {ε : ℝ≥0∞}
    (h : ∀ S : Set α, p.toOuterMeasure S ≤ q.toOuterMeasure S + ε)
    (k : α → PMF β) (S : Set β) :
    (p.bind k).toOuterMeasure S ≤ (q.bind k).toOuterMeasure S + ε := by
  rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
  calc
    _ ≤ ∑' x, (q x + (p x-q x)) * (k x).toOuterMeasure S := by
      apply ENNReal.tsum_le_tsum
      intro x
      gcongr
      exact le_add_tsub
    _ = (∑' x, q x * (k x).toOuterMeasure S) + (∑' x, (p x-q x) * (k x).toOuterMeasure S) := by
      simp_rw [add_mul, ENNReal.tsum_add]
    _ ≤ _ := by
      refine add_le_add le_rfl ((ENNReal.tsum_le_tsum ?_).trans (positive_mass_le h))
      intro x
      calc
        _ ≤ (p x-q x) * (k x).toOuterMeasure Set.univ := by
          gcongr
          exact Set.subset_univ S
        _ = p x - q x := by
          rw [(PMF.toOuterMeasure_apply_eq_one_iff _ _).2 (Set.subset_univ _), mul_one]

/-- Applying the same randomized kernel to two laws cannot increase their
additive event error. -/
theorem bind_input {α β : Type} {p q : PMF α} {ε : ℝ≥0∞}
    (h : EventApprox p q ε) (k : α → PMF β) :
    EventApprox (p.bind k) (q.bind k) ε :=
  fun S => ⟨bind_input_le (fun T => (h T).1) k S,bind_input_le (fun T => (h T).2) k S⟩

private theorem bind_kernel_le {α β : Type} (p : PMF α) (f g : α → PMF β) (ε : ℝ≥0∞)
    (h : ∀ x S, (f x).toOuterMeasure S ≤ (g x).toOuterMeasure S + ε) (S : Set β) :
    (p.bind f).toOuterMeasure S ≤ (p.bind g).toOuterMeasure S + ε := by
  rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
  calc
    _ ≤ ∑' x, p x * ((g x).toOuterMeasure S + ε) := by
      apply ENNReal.tsum_le_tsum
      intro x
      gcongr
      exact h x S
    _ = _ := by simp_rw [mul_add, ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- A uniform error bound on each conditional kernel also bounds the error
after averaging over its initial state. -/
theorem bind_kernel {α β : Type} (p : PMF α) {f g : α → PMF β} {ε : ℝ≥0∞}
    (h : ∀ x, EventApprox (f x) (g x) ε) :
    EventApprox (p.bind f) (p.bind g) ε :=
  fun S => ⟨bind_kernel_le p f g ε (fun x T => (h x T).1) S,
    bind_kernel_le p g f ε (fun x T => (h x T).2) S⟩

/-- Sequential sampling adds the error in the input and the uniform error
of the conditional kernel. -/
theorem bind {α β : Type} {p q : PMF α} {f g : α → PMF β} {ε δ : ℝ≥0∞}
    (hpq : EventApprox p q ε) (hfg : ∀ x, EventApprox (f x) (g x) δ) :
    EventApprox (p.bind f) (q.bind g) (ε+δ) :=
  (hpq.bind_input f).trans (bind_kernel q hfg)

/-- Replacing a scalar distribution with an event approximation incurs at
most a linear loss for the mission's actual independent-vector law. -/
theorem iidVec_bound {α : Type} {p q : PMF α} {ε : ℝ≥0∞}
    (h : EventApprox p q ε) (n : ℕ) :
    EventApprox (PPSLattice.iidVec p n) (PPSLattice.iidVec q n) ((n : ℝ≥0∞)*ε) := by
  induction n with
  | zero => exact refl _ _
  | succ n ih =>
    have htail (a : α) : EventApprox
        ((PPSLattice.iidVec p n).map (Fin.cons (α:=fun _ : Fin (n+1) => α) a))
        ((PPSLattice.iidVec q n).map (Fin.cons (α:=fun _ : Fin (n+1) => α) a))
        ((n : ℝ≥0∞)*ε) :=
      EventApprox.map ih (Fin.cons (α:=fun _ : Fin (n+1) => α) a)
    simpa only [PPSLattice.iidVec, Nat.cast_succ, add_mul, one_mul, add_comm ε]
      using EventApprox.bind h htail

/-- A bounded event error entails the corresponding error for any one
outcome of a randomized test. -/
theorem bind_point {α β : Type} {p q : PMF α} {ε : ℝ≥0∞}
    (h : EventApprox p q ε) (test : α → PMF β) (b : β) :
    (p.bind test) b ≤ (q.bind test) b + ε := by
  simpa only [PMF.toOuterMeasure_apply_singleton] using (h.bind_input test {b}).1
end EventApprox

theorem real_abs_le_of_probability_bounds (p q : PMF Bool) {ε : ℝ} (hε : 0 ≤ ε)
    (h₁ : p true ≤ q true + ENNReal.ofReal ε)
    (h₂ : q true ≤ p true + ENNReal.ofReal ε) :
    |(p true).toReal - (q true).toReal| ≤ ε := by
  have hp := p.apply_ne_top true
  have hq := q.apply_ne_top true
  have h₁' := (ENNReal.toReal_le_toReal hp
    (ENNReal.add_ne_top.mpr ⟨hq, ENNReal.ofReal_ne_top⟩)).2 h₁
  have h₂' := (ENNReal.toReal_le_toReal hq
    (ENNReal.add_ne_top.mpr ⟨hp, ENNReal.ofReal_ne_top⟩)).2 h₂
  rw [ENNReal.toReal_add hq ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hε] at h₁'
  rw [ENNReal.toReal_add hp ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hε] at h₂'
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The two stages exactly recover the original key substitution experiment.
The adversary's population and target are chosen before the SEPRF nonce. -/
theorem ppsKeyChallenge_eq_seprfReplayExperiment (P : Params) (K : Str → RestrictedDec.Circuit)
    (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (H : HomEval) (F : SEPRF) (G : Garb)
    (payload secret : Bool) (A : RestrictedDec.Adversary) (lam : ℕ) (keys : ℕ → Str → PMF Str)
    (hWidth : ∀ N ≥ 1, 1 ≤ c46L P sC G lam N) :
    ppsKeyChallengeGame P K sC H F G payload secret A lam keys =
      seprfReplayExperiment lam keys (ppsSeprfReplayStart P sC G payload A lam)
        (ppsSeprfReplayFinish P K sC H F G payload secret A lam) := by
  unfold ppsKeyChallengeGame seprfReplayExperiment ppsSeprfReplayStart
  rw [PMF.bind_bind]
  congr 1
  funext r
  let fs := BeyondDS.untup r.2
  let N := decBin (fs.getD 0 [])
  let istar := decBin (fs.getD 1 [])
  let muA := fs.getD 2 []
  let L := c46L P sC G lam N
  by_cases hv : validReplay lam payload r.2
  · have hv' : istar ∈ Finset.Icc 1 N ∧ (payload = true → muA.length = lam) := hv
    have hN : 1 ≤ N := (Finset.mem_Icc.mp hv'.1).1.trans (Finset.mem_Icc.mp hv'.1).2
    simp only [N,istar,muA,fs] at hv'
    simp only [if_pos hv',if_pos hv,PMF.bind_map]
    apply key_bind_eq_on_support
    intro nonce hNonce
    have hLen := uniformDist_support_length hNonce
    have hWidth' := hWidth N hN
    simp only [Function.comp_def,BeyondDS.untup_tup_checked,List.getD_cons_zero,List.getD_cons_succ,
      BeyondDS.decNat_encNat_checked,show 1 ≤ c46L P sC G lam (decBin ((BeyondDS.untup r.2).getD 0 [])) from hWidth',
      hLen,and_self,if_true]
    unfold ppsSeprfReplayFinish
    simp only [BeyondDS.untup_tup_checked,List.getD_cons_zero,List.getD_cons_succ]
    let E := construction46 P K sC H F G
    let setup := G.setup lam (sC lam N (P.n lam N) (P.q lam N)) (c46InLen P lam N)
    rw [PMF.bind_comm (keys L nonce) (E.gsetup lam N)]
    congr 1
    funext crs
    rw [PMF.bind_comm (keys L nonce) setup]
  · have hv' : ¬ (istar ∈ Finset.Icc 1 N ∧ (payload = true → muA.length = lam)) := hv
    simp only [N,istar,muA,fs] at hv'
    simp only [if_neg hv',if_neg hv,PMF.pure_bind]
    rfl

private theorem seprfGame_guessMixture (F : SEPRF) (D : RestrictedDec.Adversary) (lam : ℕ) :
    seprfGame F D lam = (PMF.uniformOfFintype Bool).bind fun b =>
      (seprfGuess F D lam b).map (scoreGuess b) := by
  unfold seprfGuess
  simp only [PMF.map_bind]
  rw [← PMF.bind_comm]
  unfold seprfGame
  congr 1
  funext init
  dsimp only
  by_cases h : 1 ≤ BeyondDS.decNat ((BeyondDS.untup init.2).getD 0 []) ∧
      ((BeyondDS.untup init.2).getD 1 []).length = lam
  · simp only [if_pos h,PMF.map_bind,PMF.map_comp,Function.comp_def,equivocatedKeyLaw,scoreGuess]
  · simp only [if_neg h,uniform_scoreGuess,PMF.bind_const]

/-- The fixed-branch acceptance gap for any valid SEPRF distinguisher is
negligible under the mission's original SEPRF security condition. -/
theorem seprf_fixed_guess_gap_negligible (F : SEPRF) (hF : F.IsSEPRF)
    (D : RestrictedDec.Adversary) (hD : D.Valid) :
    NoisyOWMPC.Negligible fun lam =>
      |((seprfGuess F D lam true) true).toReal - ((seprfGuess F D lam false) true).toReal| := by
  refine ⟨fun _ => abs_nonneg _, ?_⟩
  intro c hc
  obtain ⟨start,hStart⟩ := (hF.2.2 D hD).2 (c+1) (by linarith)
  refine ⟨max 2 start, fun lam hlam => ?_⟩
  have hLam : (2 : ℝ) ≤ lam := by exact_mod_cast (le_max_left _ _).trans hlam
  have hBound := hStart lam ((le_max_right _ _).trans hlam)
  change |((seprfGame F D lam) true).toReal - 1/2| ≤ _ at hBound
  rw [seprfGame_guessMixture,guessAdvantage_eq_half] at hBound
  let gap := |((seprfGuess F D lam true) true).toReal - ((seprfGuess F D lam false) true).toReal|
  have h : gap / 2 ≤ (lam : ℝ)^(-(c+1)) := hBound
  change gap ≤ (lam : ℝ)^(-c)
  have hPos : (0 : ℝ) < lam := by linarith
  have hRate : (lam : ℝ)^(-c) = (lam : ℝ)^(-(c+1)) * lam := by
    calc
      _ = (lam : ℝ)^(-(c+1)+(1:ℝ)) := by congr 1; ring
      _ = _ := by rw [Real.rpow_add hPos,Real.rpow_one]
  rw [hRate]
  exact (show gap ≤ (lam : ℝ)^(-(c+1))*2 by linarith).trans
    (mul_le_mul_of_nonneg_left hLam (by positivity))

private theorem eventApprox_bind_support {α β : Type} (p : PMF α) (f g : α → PMF β)
    (ε : ℝ≥0∞) (h : ∀ a ∈ p.support, EventApprox (f a) (g a) ε) :
    EventApprox (p.bind f) (p.bind g) ε := by
  classical
  let onSupport (a : α) := if a ∈ p.support then f a else g a
  have hEq : p.bind f = p.bind onSupport := key_bind_eq_on_support _ _ _ fun a ha => if_pos ha |>.symm
  rw [hEq]
  apply EventApprox.bind_kernel
  intro a
  by_cases ha : a ∈ p.support
  · simpa only [onSupport,if_pos ha] using h a ha
  · simpa only [onSupport,if_neg ha] using EventApprox.refl (g a) ε

private theorem seprfGuess_eq_replay (F : SEPRF) (D : RestrictedDec.Adversary) (lam : ℕ) (branch : Bool) :
    seprfGuess F D lam branch =
      seprfReplayExperiment lam (replayKeys F lam branch) (D.activate lam [] (BeyondDS.tup []))
        (fun st key => (D.activate lam st key).map fun r => r.2.headD false) := by
  cases branch <;> rfl

/-- Converting the exact replay to a finite adversary loses only the guarded
second-stage error. The key law is retained exactly in both worlds. -/
theorem ppsSeprfReplay_finish_gap (P : Params) (K : Str → RestrictedDec.Circuit)
    (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (H : HomEval) (F : SEPRF) (G : Garb)
    (payload secret branch : Bool) (A D : RestrictedDec.Adversary) (lam : ℕ) (ε : ℝ≥0∞)
    (hWidth : ∀ N ≥ 1, 1 ≤ c46L P sC G lam N)
    (hFirst : D.activate lam [] (BeyondDS.tup []) = ppsSeprfReplayStart P sC G payload A lam)
    (hFinish : ∀ r ∈ (ppsSeprfReplayStart P sC G payload A lam).support,
      let fs := BeyondDS.untup r.2
      let width := BeyondDS.decNat (fs.getD 0 [])
      let nonce := fs.getD 1 []
      1 ≤ width → nonce.length = lam →
      ∀ key ∈ (replayKeys F lam branch width nonce).support,
      EventApprox ((D.activate lam r.1 key).map fun out => out.2.headD false)
        (ppsSeprfReplayFinish P K sC H F G payload secret A lam r.1 key) ε) :
    EventApprox (seprfGuess F D lam branch)
      (ppsKeyChallengeGame P K sC H F G payload secret A lam (replayKeys F lam branch)) ε := by
  rw [seprfGuess_eq_replay,hFirst,ppsKeyChallenge_eq_seprfReplayExperiment _ _ _ _ _ _ _ _ _ _ _ hWidth]
  unfold seprfReplayExperiment
  apply eventApprox_bind_support
  intro r hr
  dsimp only
  by_cases ha : 1 ≤ BeyondDS.decNat ((BeyondDS.untup r.2).getD 0 []) ∧
      ((BeyondDS.untup r.2).getD 1 []).length = lam
  · simp only [if_pos ha]
    apply eventApprox_bind_support
    exact fun key hk => hFinish r hr ha.1 ha.2 key hk
  · simp only [if_neg ha]
    exact EventApprox.refl _ _

/-- One valid native replay, with exact public setup stage and negligible
finishing error, proves the original PPS key substitution in both branches. -/
theorem _root_.solution (P : Params) (K : Str → RestrictedDec.Circuit)
    (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (H : HomEval) (F : SEPRF) (hF : F.IsSEPRF) (G : Garb)
    (payload secret : Bool) (A D : RestrictedDec.Adversary) (hD : D.Valid)
    (ε : ℕ → ℝ) (hε : NoisyOWMPC.Negligible ε)
    (hWidth : ∀ lam ≥ 1, ∀ N ≥ 1, 1 ≤ c46L P sC G lam N)
    (hFirst : ∀ lam ≥ 1, D.activate lam [] (BeyondDS.tup []) = ppsSeprfReplayStart P sC G payload A lam)
    (hFinish : ∀ lam ≥ 1, ∀ branch : Bool, ∀ r ∈ (ppsSeprfReplayStart P sC G payload A lam).support,
      let fs := BeyondDS.untup r.2
      let width := BeyondDS.decNat (fs.getD 0 [])
      let nonce := fs.getD 1 []
      1 ≤ width → nonce.length = lam →
      ∀ key ∈ (replayKeys F lam branch width nonce).support,
      EventApprox ((D.activate lam r.1 key).map fun out => out.2.headD false)
        (ppsSeprfReplayFinish P K sC H F G payload secret A lam r.1 key) (ENNReal.ofReal (ε lam))) :
    NoisyOWMPC.Negligible fun lam =>
      |((ppsKeyChallengeGame P K sC H F G payload secret A lam (equivocatedKeyLaw F lam)) true).toReal -
        ((ppsKeyChallengeGame P K sC H F G payload secret A lam (fun width _ => F.setup lam width)) true).toReal| := by
  apply negligible_of_three_bounds (fun _ => abs_nonneg _) hε (seprf_fixed_guess_gap_negligible F hF D hD) hε
  intro lam hlam
  let exactP (b : Bool) := ((ppsKeyChallengeGame P K sC H F G payload secret A lam (replayKeys F lam b)) true).toReal
  let replay (b : Bool) := ((seprfGuess F D lam b) true).toReal
  have hBound (b : Bool) : |replay b - exactP b| ≤ ε lam := by
    have h := ppsSeprfReplay_finish_gap P K sC H F G payload secret b A D lam (ENNReal.ofReal (ε lam))
      (hWidth lam hlam) (hFirst lam hlam) (hFinish lam hlam b)
    apply real_abs_le_of_probability_bounds _ _ (hε.1 lam)
    · simpa only [PMF.toOuterMeasure_apply_singleton] using (h {true}).1
    · simpa only [PMF.toOuterMeasure_apply_singleton] using (h {true}).2
  change |exactP true - exactP false| ≤ ε lam + |replay true - replay false| + ε lam
  calc
    _ ≤ |exactP true - replay true| + |replay true - replay false| + |replay false - exactP false| := by
      linarith [abs_sub_le (exactP true) (replay false) (exactP false),
        abs_sub_le (exactP true) (replay true) (replay false)]
    _ ≤ _ := by
      rw [abs_sub_comm (exactP true)]
      linarith [hBound true,hBound false]

end PPSLattice

#print axioms solution

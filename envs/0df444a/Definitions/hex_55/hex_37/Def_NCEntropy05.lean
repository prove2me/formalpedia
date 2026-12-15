-- Prove2me | Definitions.hex_55.hex_37.Def_NCEntropy05
-- name    : NCEntropy05
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:24:36.956059+00:00
-- url     : https://prove2.me/theorems/5537d79f-a8ca-551d-b9d0-0bf3128766d3
-- title:
--   From the comparison channel to the rejection channel
-- statement:
--   One comparison channel and the local replacement rule determine the final output at every blocklength. The public record can be reordered before deletion without changing its entropy. Bounds on the cost of repairing a mismatched assignment connect the rejection probability to the loss of a comparison. These data specify the two entropy estimates required of a family of channels.
-- source:
--   Jinzhao Wang, Noncomputability of quantum, private and classical capacities, manuscript of December 13, 2026, Theorem 1 and its Lean formalization. Lean modules include Noncomputability.ReplacementBridge, Noncomputability.RejectionChannel, Noncomputability.MeasuredReplacement, Noncomputability.SiteReplacement.

import Definitions.hex_f4.hex_ef.Def_NCEntropy04
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Computability.Primrec.List

/- Noncomputability.ReplacementBridge -/
section
/-! # Conditional replacement on a joint input -/

namespace Noncomputability.Sampling
open Sharing Finset
open scoped Classical Kronecker
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

/-- On the selected registers the old channel and the rejection test
act on the same input, which may be entangled with all surviving outputs. -/
theorem replacement_side {I A B D : Type} [Fintype I] [DecidableEq I]
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype D] [DecidableEq D]
    (W : ℕ) (χ : QIT.State (A × B)) (Φ : QIT.Channel A D)
    (Γ : QIT.Channel A (Finset I)) :
    let old := (Φ.prod (QIT.Channel.idChannel B)).applyState χ
    let η := (Γ.prod (QIT.Channel.idChannel B)).applyState χ
    let fresh := (QIT.Channel.prepare (fun R : Finset I => freshWords R W)).prod
      (QIT.Channel.idChannel B)
    ∃ E : QIT.Ensemble (Finset I) B,
      E.averageState = old.marginalB ∧
      (∀ R, (E.probs R : ℝ) = ((Γ.applyState χ.marginalA).matrix R R).re) ∧
      (fresh.applyState η).matrix = ∑ R, (E.probs R : ℝ) •
        ((freshWords R W).prod (E.states R)).matrix := by
  intro old η fresh
  have : Nonempty B := χ.marginalB.nonempty
  obtain ⟨E, avg, prob, blocks⟩ := ReferencePurity.coarse_blocks η id
  refine ⟨E, avg.trans ?_, ?_, ?_⟩
  · dsimp only [η, old]
    rw [QIT.State.marginalB_applyState_prod_id, QIT.State.marginalB_applyState_prod_id]
  · intro R
    rw [← QIT.State.marginalA_applyState_prod_id χ Γ]
    simpa using prob R
  · have state (R : Finset I) : (E.probs R : ℝ) • (E.states R).matrix =
        ReferencePurity.block η.matrix R R := by
      rw [blocks R, sum_eq_single_of_mem R (mem_univ _)]
      · exact if_pos rfl
      · exact fun i _ ne => if_neg ne
    rw [show (fresh.applyState η).matrix = _ from
      prepare_blocks η (fun R : Finset I => freshWords R W)]
    refine sum_congr rfl fun R _ => ?_
    rw [← state R]
    exact Matrix.kronecker_smul (E.probs R : ℝ) (freshWords R W).matrix (E.states R).matrix

/-- Rejection probabilities at different sites need not coincide. -/
theorem mean_rejection {Ω V : Type} [Fintype Ω] {m : ℕ}
    (T : PermutationTest) (reps : Fin T.queries → Option V) (q : Ω → ℝ)
    (read : Ω → Repair.Port m V → Bool) :
    (∑ i : Fin (m+1), ∑ z, q z * (1 - (T.table (Repair.readBits T reps (read z) i) : ℝ))) =
      (m+1:ℝ) * ∑ z, q z * Repair.rejection T reps (read z) := by
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [← mul_sum, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one, mul_one, Repair.rejection]
  field_simp

/-- Assemble the entropy comparison from the conditional output channels.
The measured marginal is the only input needed for the rejection rates. -/
theorem replacement_of_channels {m : ℕ} {ξ τ S₀ r S : ℝ}
    {D Z : Type} [Fintype D] [DecidableEq D] [Fintype Z] [DecidableEq Z]
    {A B : (Fin (m+1) → Bool) → Type}
    [∀ w, Fintype (A w)] [∀ w, DecidableEq (A w)]
    [∀ w, Fintype (B w)] [∀ w, DecidableEq (B w)]
    (W : ℕ) (E : QIT.Ensemble (Fin (m+1) → Bool) Z) (rates : Fin (m+1) → ℝ)
    (lo : 0 ≤ ξ) (hi : ξ ≤ 1) (scale : ξ * W = τ)
    (budget : ξ * (1 + QIT.log2 (Fintype.card D)) ≤ 1)
    (law : ∀ w, (E.probs w : ℝ) = ∏ i, if w i = true then ξ else 1 - ξ)
    (χ : ∀ w, QIT.State (A w × B w))
    (Φ : ∀ w, QIT.Channel (A w) (↥(selectedSites w) → D))
    (Γ : ∀ w, QIT.Channel (A w) (Finset ↥(selectedSites w)))
    (start : ∀ w, (((Φ w).prod (QIT.Channel.idChannel (B w))).applyState (χ w)).vonNeumann = S₀)
    (finish : ∀ w,
      let η := ((Γ w).prod (QIT.Channel.idChannel (B w))).applyState (χ w)
      let fresh := (QIT.Channel.prepare (fun R : Finset ↥(selectedSites w) => freshWords R W)).prod
        (QIT.Channel.idChannel (B w))
      (fresh.applyState η).vonNeumann = (E.states w).vonNeumann)
    (reject : ∀ w, ∀ i : ↥(selectedSites w),
      (∑ R, if i ∈ R then ((((Γ w).applyState (χ w).marginalA).matrix R R).re) else 0) =
        rates i.val)
    (sum_rates : ∑ i, rates i = (m+1:ℝ) * r)
    (entropy : S = E.cqState.vonNeumann) :
    Nonempty (ReplacementBlock m ξ τ S₀ r S) := by
  let old (w) := ((Φ w).prod (QIT.Channel.idChannel (B w))).applyState (χ w)
  let new (w) :=
    let η := ((Γ w).prod (QIT.Channel.idChannel (B w))).applyState (χ w)
    let fresh := (QIT.Channel.prepare (fun R : Finset ↥(selectedSites w) => freshWords R W)).prod
      (QIT.Channel.idChannel (B w))
    fresh.applyState η
  choose side data using fun w => replacement_side W (χ w) (Φ w) (Γ w)
  refine ⟨{ W := W, D := D, Z := Z, B := B, E := E, rates := rates
            lo := lo, hi := hi, scale := scale, budget := budget, law := law
            old := old, side := side, new := new, start := start, finish := finish
            before := fun w => (data w).1, after := fun w => (data w).2.2
            reject := ?_, sum_rates := sum_rates, entropy := entropy }⟩
  intro w i
  simp only [(data w).2.1]
  exact reject w i

end Noncomputability.Sampling
end

/- Noncomputability.RejectionChannel -/
section
/-! # The rejection channel on a selected set of sites -/

namespace Noncomputability.Sampling
open Control Finset
open scoped Classical NNReal
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

private def rejectSet (I : Type) [Fintype I] [DecidableEq I] :
    (I → Bool) ≃ Finset I where
  toFun u := univ.filter fun i => u i
  invFun S i := decide (i ∈ S)
  left_inv u := by funext i; simp
  right_inv S := by ext i; simp

private theorem reject_mass {I : Type} [Fintype I] [DecidableEq I] (a : I → ℝ) :
    let p := fun R : Finset I => ∏ i, if i ∈ R then 1 - a i else a i
    (∑ R, p R) = 1 ∧ ∀ i, (∑ R, if i ∈ R then p R else 0) = 1 - a i := by
  intro p
  have mem (u : I → Bool) (i : I) : i ∈ rejectSet I u ↔ u i = true := by simp [rejectSet]
  constructor
  · rw [← (rejectSet I).sum_comp p]
    simp only [p, mem]
    rw [← Fintype.prod_sum (fun i (b : Bool) => if b then 1 - a i else a i)]
    simp
  intro i
  let w (j : I) (b : Bool) := if b then 1 - a j else if i = j then 0 else a j
  have term (u : I → Bool) :
      (if i ∈ rejectSet I u then p (rejectSet I u) else 0) = ∏ j, w j (u j) := by
    simp only [mem]
    by_cases hi : u i = true
    · rw [if_pos hi]
      refine prod_congr rfl fun j _ => ?_
      by_cases h : i = j
      · subst j
        simp [mem, hi, w]
      · simp [mem, w, h]
    · rw [if_neg hi]
      exact (prod_eq_zero (mem_univ i) (by simp [w, hi])).symm
  have total (j) : ∑ b, w j b = if i = j then 1 - a i else 1 := by
    by_cases h : i = j
    · subst j
      simp [w]
    · simp [w,h]
  rw [← (rejectSet I).sum_comp (fun R => if i ∈ R then p R else 0)]
  simp_rw [term, ← Fintype.prod_sum w, total]
  simp

/-- Run the test independently at each selected site conditional on
one measurement. The output law is given on arbitrary matrices, and its
one-site rejection probabilities agree with any refinement of that
measurement, even when the reported bits at different sites are correlated. -/
theorem rejection_channel {A Ω I : Type} [Fintype A] [DecidableEq A]
    [Fintype Ω] [DecidableEq Ω] [Fintype I] [DecidableEq I]
    (T : PermutationTest) (M : QIT.Channel A Ω)
    (answers : Ω → I → Fin T.queries → Bool) :
    let a := fun x i => (T.table (answers x i) : ℝ)
    ∃ Γ : QIT.Channel A (Finset I),
      (∀ (X : QIT.CMatrix A) (R S : Finset I),
        Γ.map X R S =
          if R = S then ∑ x, M.map X x x *
            ((∏ i, if i ∈ R then 1 - a x i else a x i : ℝ) : ℂ)
          else 0) ∧
      ∀ (ρ : QIT.State A) {Z : Type} [Fintype Z] (q : Z → ℝ) (f : Z → Ω),
        (∀ x, ((M.applyState ρ).matrix x x).re = law q f x) →
        ∀ i, (∑ R, if i ∈ R then ((Γ.applyState ρ).matrix R R).re else 0) =
          ∑ z, q z * (1 - a (f z) i) := by
  intro a
  let p (x : Ω) (R : Finset I) := ∏ i, if i ∈ R then 1 - a x i else a x i
  have pos (x R) : 0 ≤ p x R := by
    refine prod_nonneg fun i _ => ite_nonneg (sub_nonneg.mpr ?_) ?_
    · dsimp only [a]
      exact_mod_cast T.table_le_one (answers x i)
    · dsimp only [a]
      exact_mod_cast T.table_nonneg (answers x i)
  let w (x : Ω) (R : Finset I) : ℝ≥0 := ⟨p x R, pos x R⟩
  have one (x) : ∑ R, w x R = 1 := by
    apply NNReal.eq
    rw [NNReal.coe_sum,NNReal.coe_one]
    exact (reject_mass (a x)).1
  let τ (x) := QIT.Classical.diagonalState (w x) (one x)
  let Γ := (QIT.Channel.prepare τ).comp M
  have entry (X : QIT.CMatrix A) (R S : Finset I) :
      Γ.map X R S = if R = S then ∑ x, M.map X x x * (p x R : ℂ) else 0 := by
    change (QIT.Channel.prepare τ).map (M.map X) R S = _
    rw [QIT.Channel.prepare_map, Matrix.sum_apply]
    by_cases h : R = S
    · subst S
      rw [if_pos rfl]
      refine sum_congr rfl fun x _ => ?_
      rw [Matrix.smul_apply, QIT.Classical.diagonalState_apply_self]
      rfl
    · simp [τ, h]
  refine ⟨Γ,entry,?_⟩
  intro ρ Z inst q f observed i
  have prob (R : Finset I) :
      ((Γ.applyState ρ).matrix R R).re = ∑ x, law q f x * p x R := by
    change (Γ.map ρ.matrix R R).re = _
    rw [entry, if_pos rfl, Complex.re_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [← observed]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    rfl
  simp only [prob]
  rw [← sum_filter, sum_comm]
  calc
    _ = ∑ x, law q f x * (1 - a x i) := by
      refine sum_congr rfl fun x _ => ?_
      rw [← (reject_mass (a x)).2 i, ← sum_filter, mul_sum]
    _ = _ := by
      simp only [law, sum_mul, ite_mul, zero_mul]
      rw [sum_comm]
      simp

end Noncomputability.Sampling
end

/- Noncomputability.MeasuredReplacement -/
section
/-! # Replacement from a measurement of the selected query bits -/

namespace Noncomputability.Sampling
open Control Sharing Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 3600000

/-- Choose all rejection channels before the input. The measurements on
the selected sites need only be marginals of a common law for the full
array. The surviving quantum output may remain entangled with the input
to the selected channels. -/
theorem measured_replacement {m : ℕ} {D Z : Type}
    [Fintype D] [DecidableEq D] [Fintype Z] [DecidableEq Z]
    {A B : (Fin (m+1) → Bool) → Type}
    [∀ w, Fintype (A w)] [∀ w, DecidableEq (A w)]
    [∀ w, Fintype (B w)] [∀ w, DecidableEq (B w)]
    (x : ℕ) (hx : 1 ≤ x) (T : PermutationTest)
    (M : ∀ w, QIT.Channel (A w) (↥(selectedSites w) → Fin T.queries → Bool)) :
    let ξ := replacementRate (Fintype.card D)
    let W := replacementWidth x (Fintype.card D)
    ∃ Γ : ∀ w, QIT.Channel (A w) (Finset ↥(selectedSites w)),
      (∀ w (X : QIT.CMatrix (A w)) R S,
        (Γ w).map X R S =
          if R = S then ∑ y, (M w).map X y y *
            ((∏ i, if i ∈ R then 1 - (T.table (y i) : ℝ) else (T.table (y i) : ℝ)) : ℂ)
          else 0) ∧
      ∀ {Ω V : Type} [Fintype Ω] (q : Ω → ℝ)
        (reps : Fin T.queries → Option V) (read : Ω → Repair.Port m V → Bool)
        (χ : ∀ w, QIT.State (A w × B w))
        (Φ : ∀ w, QIT.Channel (A w) (↥(selectedSites w) → D))
        (E : QIT.Ensemble (Fin (m+1) → Bool) Z) (S₀ : ℝ),
        (∀ w y, (((M w).applyState (χ w).marginalA).matrix y y).re =
          law q (fun z (i : ↥(selectedSites w)) => Repair.readBits T reps (read z) i.val) y) →
        (∀ w, (E.probs w : ℝ) = ∏ i, if w i = true then ξ else 1 - ξ) →
        (∀ w, (((Φ w).prod (QIT.Channel.idChannel (B w))).applyState (χ w)).vonNeumann = S₀) →
        (∀ w,
          let η := ((Γ w).prod (QIT.Channel.idChannel (B w))).applyState (χ w)
          let fresh := (QIT.Channel.prepare (fun R : Finset ↥(selectedSites w) =>
            freshWords R W)).prod (QIT.Channel.idChannel (B w))
          (fresh.applyState η).vonNeumann = (E.states w).vonNeumann) →
        Nonempty (ReplacementBlock m ξ (tau x) S₀
          (∑ z, q z * Repair.rejection T reps (read z)) E.cqState.vonNeumann) := by
  intro ξ W
  choose Γ spec using fun w =>
    rejection_channel (I := ↥(selectedSites w)) T (M w) (fun y i => y i)
  refine ⟨Γ, ?_, ?_⟩
  · intro w X R S
    simpa only [Complex.ofReal_prod, apply_ite Complex.ofReal, Complex.ofReal_sub,
      Complex.ofReal_one] using (spec w).1 X R S
  intro Ω V inst q reps read χ Φ E S₀ measured flags start finish
  let rates := fun i : Fin (m+1) =>
    ∑ z, q z * (1 - (T.table (Repair.readBits T reps (read z) i) : ℝ))
  obtain ⟨_,pos,unit,scale,_,budget⟩ := replacement_parameters x (Fintype.card D) hx
  refine replacement_of_channels W E rates pos.le unit scale budget flags χ Φ Γ
    start finish ?_ (mean_rejection T reps q read) rfl
  intro w i
  exact (spec w).2 (χ w).marginalA q
    (fun z j => Repair.readBits T reps (read z) j.val) (measured w) i

end Noncomputability.Sampling
end

/- Noncomputability.SiteReplacement -/
section
/-! # One replacement channel for all blocklengths -/

namespace Noncomputability.Sampling
open Control Sharing Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

variable {A D : Type} [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D]

theorem toss_law {ξ : ℝ} (lo : 0 ≤ ξ) (hi : ξ ≤ 1) :
    (∀ j, 0 ≤ toss ξ j) ∧ ∑ j, toss ξ j = 1 := by
  constructor
  · rintro (_|_)
    · exact sub_nonneg.mpr hi
    · exact lo
  · rw [Fintype.sum_bool]
    simp [toss]

/-- The channel is chosen before the blocklength and the input. -/
theorem replacement_site (x : ℕ) (hx : 1 ≤ x) (T : PermutationTest)
    (d : D) (Q : QIT.Channel A D) (M : QIT.Channel A (Fin T.queries → Bool)) :
    let W := replacementWidth x (Fintype.card D)
    ∃ (R : QIT.Channel A (Word W)), ∃ F N,
      WordRule T W M R ∧ Padded d Q R F ∧
      WithFlags (toss (replacementRate (Fintype.card D))) F N := by
  intro W
  obtain ⟨_,pos,unit,_⟩ := replacement_parameters x (Fintype.card D) hx
  obtain ⟨nn,one⟩ := toss_law pos.le unit
  obtain ⟨R,rule⟩ := word_rule_exists T W M
  obtain ⟨F,pad⟩ := padded_exists d Q R
  obtain ⟨N,flags⟩ := with_flags_exists _ nn one F
  exact ⟨R,F,N,rule,pad,flags⟩

/-- Only the joint measurement law is needed. The input state is arbitrary. -/
theorem replacement_across {m : ℕ} {Ω V : Type} [Fintype Ω]
    (x : ℕ) (hx : 1 ≤ x) (T : PermutationTest) (d : D)
    (Q : QIT.Channel A D) (M : QIT.Channel A (Fin T.queries → Bool)) :
    let ξ := replacementRate (Fintype.card D)
    let W := replacementWidth x (Fintype.card D)
    ∀ (R : QIT.Channel A (Word W)) F N, WordRule T W M R → Padded d Q R F →
    WithFlags (toss ξ) F N →
    ∀ (Q' : QIT.Channel (Fin (m+1) → A) (Fin (m+1) → D))
      (M' : QIT.Channel (Fin (m+1) → A) (Fin (m+1) → Fin T.queries → Bool))
      (N' : QIT.Channel (Fin (m+1) → A) (Fin (m+1) → Bool × D × Word W)),
      Across (fun _ => Q) Q' → Across (fun _ => M) M' → Across (fun _ => N) N' →
    ∀ (ρ : QIT.State (Fin (m+1) → A)) (q : Ω → ℝ)
      (reps : Fin T.queries → Option V) (read : Ω → Repair.Port m V → Bool),
      (∀ y, ((M'.applyState ρ).matrix y y).re =
        law q (fun z i => Repair.readBits T reps (read z) i) y) →
      Nonempty (ReplacementBlock m ξ (tau x) (Q'.applyState ρ).vonNeumann
        (∑ z, q z * Repair.rejection T reps (read z)) (N'.applyState ρ).vonNeumann) := by
  intro ξ W R F N rule pad flags Q' M' N' hQ hM hN ρ q reps read diag
  -- Open the public flags. The conditional state is the output of a product
  -- of the corresponding branches on the same joint input.
  obtain ⟨_,pos,unit,_⟩ := replacement_parameters x (Fintype.card D) hx
  obtain ⟨nn,one⟩ := toss_law pos.le unit
  let p (w : Fin (m+1) → Bool) := ∏ i, toss ξ (w i)
  have nonneg : ∀ w, 0 ≤ p w := fun _ => prod_nonneg fun _ _ => nn _
  have total : ∑ w, p w = 1 := by
    exact (Fintype.prod_sum (fun _ : Fin (m+1) => toss ξ)).symm.trans
      (prod_eq_one fun _ _ => one)
  choose L branches using fun w : Fin (m+1) → Bool =>
    across_exists (fun i => F (w i))
  obtain ⟨E,weights,states,out⟩ := flags_output p nonneg total L _
    (flags_across flags hN L branches) ρ
  have entropy : (N'.applyState ρ).vonNeumann = E.cqState.vonNeumann := by
    rw [← out, QIT.Channel.applyState_comp, QIT.Channel.reindex_applyState,
      QIT.State.vonNeumann_reindex]
  rw [entropy]
  -- Split each branch at its selected sites. Process the complement first
  -- and retain its whole output as side information.
  choose U hu using fun w : Fin (m+1) → Bool =>
    across_exists (fun _ : ↥(selectedSites w) => M)
  choose V' hv using fun w : Fin (m+1) → Bool =>
    across_exists (fun _ : ↥((selectedSites w)ᶜ) => M)
  choose X hx' using fun w : Fin (m+1) → Bool =>
    across_exists (fun _ : ↥(selectedSites w) => Q)
  choose Y hy using fun w : Fin (m+1) → Bool =>
    across_exists (fun _ : ↥((selectedSites w)ᶜ) => Q)
  let σ (w : Fin (m+1) → Bool) := ρ.reindex (Cyclic.cut A (selectedSites w))
  let χ (w : Fin (m+1) → Bool) :=
    ((QIT.Channel.idChannel (Cyclic.Words A (selectedSites w))).prod (Y w)).applyState (σ w)
  obtain ⟨Γ,reject,build⟩ := measured_replacement (D := D)
    (Z := Fin (m+1) → D × Word W) (B := fun w => Cyclic.Words D (selectedSites w)ᶜ)
    x hx T U
  refine build q reps read χ X E (Q'.applyState ρ).vonNeumann ?_ weights ?_ ?_
  · intro w y
    have h := cut_law (selectedSites w) (M'.applyState ρ) q _ diag y
    rw [across_split _ hM (hu w) (hv w), marginal_after _ _ (Y w)] at h
    exact h
  · intro w
    have h := congrArg QIT.State.vonNeumann
      (across_split (selectedSites w) hQ (hx' w) (hy w) ρ)
    rw [QIT.State.vonNeumann_reindex] at h
    unfold χ
    rw [left_after_right]
    exact h.symm
  · intro w
    have h := words_across T W M R rule (U w) (hu w) (Γ w) (reject w)
    dsimp only [χ]
    rw [states, left_comp, left_after_right]
    exact (padded_entropy pad w (L w) (branches w) _ h (Y w) (hy w) ρ).symm

end Noncomputability.Sampling
end

/- Noncomputability.DrawLossModel -/
section
/-! # The public choices hidden by the pair of report modes -/

noncomputable section
namespace Noncomputability.Sampling.Pivot.ReportDraw
open Control Graph Switching BellDraw
open scoped Classical

/-- The fair subset, upgrade, width, hash, activation and switch at one port. -/
abbrev PortTrial (b : ℕ) := (Finset Graph.Site × Bool × Bool × Hash b) × Bool × Bool

def portTrialMass {b : ℕ} (p : ℝ) (z : PortTrial b) :=
  (if z.1.2.1 then (3:ℝ)/5 else 1-3/5) / Fintype.card (Finset Graph.Site) /
    2 / Fintype.card (Hash b) * ((if z.2.1 then p else 1-p) * (if z.2.2 then p else 1-p))

def portTrialReport {b : ℕ} (z : PortTrial b) : (Mode × Mode) × Hash b :=
  let x := if z.1.2.1 = true ∨ .inr () ∈ z.1.1 then Sum.inr ()
    else Sum.inl (if z.2.1 = true ∧ z.1.2.1 = false ∧ z.1.1 = ∅ then some z.1.2.2.1 else none)
  let y := Sum.inl (if z.2.2 then some true else none)
  ((x,y),z.1.2.2.2)

/-- The entropy lost at one port when the tape retains only the modes and hash. -/
def drawLoss (b : ℕ) (p : ℝ) :=
  bits (portTrialMass p : PortTrial b → ℝ) - bits (law (portTrialMass p : PortTrial b → ℝ) portTrialReport)

end Noncomputability.Sampling.Pivot.ReportDraw
end
end

/- Noncomputability.SeparateDrawModel -/
section
/-! # Separating the two survival masks from the other random choices -/

noncomputable section
namespace Noncomputability.Sampling.Pivot.ReportDraw
open Control Survival Sharing Switching Nomination BellDraw Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

variable {m k Δ b n : ℕ} {p F : ℝ}

abbrev SeedDecision (n : ℕ) := Bool × Option (Fin n)

abbrev Skeleton (m k b n : ℕ) :=
  (BellDraw b n × ((Fin n → SeedDecision n) × (Fin n → SeedDecision n)) ×
    (Fin n → Hash b)) × Coins m k

def stripDecision (x : Fin n → Decision n) : Fin n → SeedDecision n :=
  fun i => ((x i).1, (x i).2.2)

def restoreDecision (K : Masks n) (v : Fin n → SeedDecision n) : Fin n → Decision n :=
  fun i => ((v i).1, decide (i ∈ K), (v i).2)

/-- The marks and proposals remain in their original order. -/
def splitFull : FullDraw m k b n ≃ Keeps n × Skeleton m k b n where
  toFun z := ((compress z).1,
    (z.1.1,(stripDecision z.1.2.1.1,stripDecision z.1.2.1.2),z.1.2.2),z.2)
  invFun z := ((z.2.1.1,
    (restoreDecision z.1.1 z.2.1.2.1.1,restoreDecision z.1.2 z.2.1.2.1.2),
    z.2.1.2.2),z.2.2)
  left_inv z := by
    refine Prod.ext (Prod.ext rfl (Prod.ext (Prod.ext ?_ ?_) rfl)) rfl <;>
      funext i <;> refine Prod.ext rfl (Prod.ext ?_ rfl) <;>
      apply Bool.eq_iff_iff.mpr <;> erw [decide_eq_true_eq, mem_filter] <;>
      simp [rowsOf, formRow]
  right_inv z := by
    refine Prod.ext (Prod.ext ?_ ?_) rfl <;> ext i <;>
      simp [compress, rowsOf, formRow, BellDraw.kept, restoreDecision]

def preRowMass (a d : ℝ) (t : Fin n → ℝ) (P : Fin n → Fin n → ℝ)
    (v : Fin n → SeedDecision n) :=
  ∏ i, (if (v i).1 then t i else 1-t i) * proposal (eligibleRate a (t i) d) (P i) (v i).2

def preMass (r : BellPlan m k Δ b p F) (h : OfferGraph r.n Δ)
    (up : Switching.Law r.n (3/5)) (act sw : Switching.Law r.n p)
    (v : Skeleton m k b r.n) :=
  BellDraw.mass up act sw v.1.1 *
    (preRowMass (rawRate p) (p^3) r.markRate (h.rate (p^5)) v.1.2.1.1 *
     preRowMass p (p^3) r.markRate (fun j i => h.rate (p^5) i j) v.1.2.1.2) *
    (Fintype.card (Fin r.n → Hash b) : ℝ)⁻¹ * coinMass r.V r.γ v.2

end Noncomputability.Sampling.Pivot.ReportDraw
end
end

/- Noncomputability.EarlyChoiceModel -/
section
/-! # A branch with its survival masks still to be drawn -/

noncomputable section
namespace Noncomputability.Sampling.Pivot.ReportDraw
open Control Survival Sharing Switching Nomination BellDraw Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

variable {m k Δ b n : ℕ} {p F : ℝ}

/-- Survival masks never change the provisional mask or the proposals. -/
def withKeeps (K : Keeps n) (a : BellChoice b n) : BellChoice b n :=
  { a with keepX := K.1, keepY := K.2 }

/-- Before deletion, all words are kept. Only the two survival fields
will be replaced after the provisional output is formed. -/
def earlyChoice (v : Skeleton m k b n) (R : Fin n → Mask.Flag (Graph.widths b))
    (hs : ∀ j ∈ switches v.1.1, ∃ t, ∀ i, Mask.retained (R j i) = Graph.switch b t i) :
    BellChoice b n where
  draw := v.1.1
  second := R
  switched := hs
  hash := v.1.2.2
  markX := univ.filter fun i => (v.1.2.1.1 i).1
  markY := univ.filter fun i => (v.1.2.1.2 i).1
  keepX := univ
  keepY := univ
  offerX := fun i => (v.1.2.1.1 i).2
  offerY := fun i => (v.1.2.1.2 i).2

end Noncomputability.Sampling.Pivot.ReportDraw
end
end

/- Noncomputability.ExtraModel -/
section
/-! # Independent choices for the second mask at each port -/

noncomputable section
namespace Noncomputability.Sampling.Pivot.ReportDraw
open Control Survival Sharing Switching Nomination BellDraw Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

variable {m k Δ b n : ℕ} {p F : ℝ}

abbrev Extra (b n : ℕ) := Fin n → Fin 3 × Mask.Flag (Graph.widths b)

def extraMass (u : Extra b n) := ∏ i, (1/3 : ℝ) * Mask.weight (Graph.widths b) (u i).2

/-- A switched port uses only the ternary draw. The other ports use only the mask. -/
def picked (C : Layout.Ports b) (ω : BellDraw b n) (u : Extra b n) (i : Fin n) :
    Mask.Flag (Graph.widths b) :=
  if i ∈ BellDraw.switches ω then C.R (u i).1 else (u i).2

abbrev Initial (m k b n : ℕ) := Skeleton m k b n × Extra b n

def initialMass (r : BellPlan m k Δ b p F) (h : OfferGraph r.n Δ)
    (up : Switching.Law r.n (3/5)) (act sw : Switching.Law r.n p)
    (z : Initial m k b r.n) :=
  preMass r h up act sw z.1 * extraMass z.2

def chosen (C : Layout.Ports b) (valid : C.Valid p) (z : Initial m k b n) : BellChoice b n :=
  earlyChoice z.1 (picked C z.1.1.1 z.2) (by
    intro j hj
    refine ⟨(z.2 j).1, fun i => ?_⟩
    rw [picked, if_pos hj]
    exact valid.retained _ _)

end Noncomputability.Sampling.Pivot.ReportDraw
end
end

/- Noncomputability.StageValueModel -/
section
/-! # Entropy of the provisional flags and the masked pair per use -/

noncomputable section
namespace Noncomputability.Sampling.Pivot.ReportDraw
open Control

/-- The graph, width and switch probability are chosen before the blocklength.
The first summand pays for the tape and survival sets. Each port also has
unused public choices and an independent second mask. -/
def stageValue {k Δ : ℕ} (b : ℕ) (g : OfferGraph k Δ) (p : ℝ) :=
  flagCost b g p + k * (drawLoss b p + bits (extraMass : Extra b 1 → ℝ)) +
    BellPlan.preliminaryTotal p b k

end Noncomputability.Sampling.Pivot.ReportDraw
end
end

/- Noncomputability.LocalMapsModel -/
section
/-! # The two channels at a port before the survival choices -/

noncomputable section
namespace Noncomputability.Sampling.Pivot.ReportDraw
open Control Survival Sharing Switching Nomination BellDraw Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

open Graph Layout ReferencePurity RealPauli
open scoped Matrix Kronecker

variable {b n : ℕ}

abbrev LocalMap (b : ℕ) := QIT.Channel (Atom b) (PortData b × Atom b)
abbrev Signs (b : ℕ) := Mask.Dual (widths b) → unitary (Register (total b) 1)
abbrev RawMap (b : ℕ) := Hash b → Bool → QIT.Channel (Atom b) (PortData b)

def quiet (U : Signs b) (H : AddSubgroup (Mask.Dual (widths b))) (N : LocalMap b) :=
  ∀ (X : QIT.CMatrix (Atom b)) (i j : PortData b),
    ReferencePurity.block (N.map X) i j = if i = 0 ∧ j = 0 then noiseMap U H X else 0

def firstOutput (U : Signs b) (Ψ : RawMap b) (χ : QIT.State (Atom b))
    (S : Finset Site) (s : Seed b n) (N : LocalMap b) : Prop :=
  match s.1 with
  | .inl (some t) => ∀ (X : QIT.CMatrix (Atom b)) (i j : PortData b),
      ReferencePurity.block (N.map X) i j = ((Ψ s.2.1 t).map X i j) • χ.matrix
  | _ => quiet U (Mask.forget (widths b) S) N

def secondOutput (V : Signs b) (Φ : QIT.Channel (Atom b) (Word b × Atom b))
    (R : Mask.Flag (widths b)) (t : Seed b n) (N : LocalMap b) : Prop :=
  if t.1 = .inl (some true) then
    ∀ (X : QIT.CMatrix (Atom b)) (i j : PortData b),
      ReferencePurity.block (N.map X) i j =
        if i.2 = 0 ∧ j.2 = 0 then
          ReferencePurity.block (Φ.map (noiseMap V (Mask.erase (widths b) R) X)) i.1 j.1
        else 0
  else quiet V (Mask.erase (widths b) R) N

def firstSymbol (s : Seed b n) (x : Word b) : PortData b × Word b :=
  let a := letter s x
  ((if s.1 = .inr () then 0 else a.1,a.2), if s.1 = .inr () then x else 0)

end Noncomputability.Sampling.Pivot.ReportDraw
end
end

/- Noncomputability.ParallelReadModel -/
section
/-! # Parallel readouts with their two residual registers -/

noncomputable section
namespace Noncomputability.Sampling
open scoped Kronecker

variable {A B C D Z Y W : Type}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
    [Fintype Z] [DecidableEq Z] [Fintype Y] [DecidableEq Y] [Fintype W] [DecidableEq W]

def parallelRead (Φ : QIT.Channel A (Z × B)) (Ψ : QIT.Channel C (Y × D)) :
    QIT.Channel (A × C) ((Z × Y) × B × D) :=
  (QIT.Channel.reindex (Equiv.prodProdProdComm Z B Y D)).comp (Φ.prod Ψ)

def parallelAux (Γ : QIT.Channel B W) (Δ : QIT.Channel D Unit) : QIT.Channel (B × D) W :=
  (QIT.Channel.reindex (Equiv.prodUnique W Unit)).comp (Γ.prod Δ)

end Noncomputability.Sampling
end
end

/- Noncomputability.GatesModel -/
section
/-! # Two fixed instruments, used in every branch and at every length -/

noncomputable section
namespace Noncomputability.Sampling.Pivot.ReportDraw
open Control Survival Sharing Switching Nomination BellDraw Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

open Graph Layout ReferencePurity RealPauli
open scoped Matrix Kronecker

variable {b n m k : ℕ} {C : Ports b}

structure Gates (C : Ports b) where
  U : Signs b
  V : Signs b
  first : Mask.ActsBySigns (widths b) (physical C.control C.helper) U
  second : Mask.ActsBySigns (widths b) (physical C.control C.helper) V
  Φ : QIT.Channel (Atom b) (Word b × Atom b)
  Ψ : RawMap b
  χ : QIT.State (Atom b)
  store : StoresOutcome (sectorOperator C.control C.helper V) Φ
  report : ∀ h t, ReportsLabel (payloadProjector C.control C.helper) (readWord (some t) h) (Ψ h t)
  pure : χ.vonNeumann = 0

abbrev PairMap (b : ℕ) := QIT.Channel (Pair b) (Letters b × Pair b)

/-- These equations specify the actual two output channels. No reference
measurement is used in their definition. -/
def AtPort (J : Gates C) (a : BellChoice b n) (c : Coins m k)
    (i : Fin n) (N : PairMap b) : Prop :=
  ∃ L R : LocalMap b,
    firstOutput J.U J.Ψ J.χ (BellDraw.mask a.draw i) ((tapeOf a c).1 i) L ∧
    secondOutput J.V J.Φ (a.second i) ((tapeOf a c).2.1 i) R ∧
    N = parallelRead L R

/-- The two sets of inputs retain the original order throughout.
No matching or permutation of the second input enters this channel. -/
def AtBlock (J : Gates C) (a : BellChoice b n) (c : Coins m k)
    (N : Branch b n (Pair b)) : Prop :=
  ∃ L : Fin n → PairMap b, (∀ i, AtPort J a c i (L i)) ∧
    Along (atoms b n) (pairRows (letters b n) (Equiv.refl _)) L N

variable {Ω Z : Type} [Fintype Ω] [DecidableEq Ω] [Fintype Z] [DecidableEq Z]

def portEnsemble (E : QIT.Ensemble Ω Z) (N : Ω → Branch b n (Pair b))
    (ρ : QIT.State (PortWord b n × PortWord b n)) :
    QIT.Ensemble Ω (PortReports b n × (Fin n → Pair b)) where
  probs := E.probs
  weights_sum := E.weights_sum
  states i := (N i).applyState ρ

def beforeDeletion (E : QIT.Ensemble Ω Z) (a : Ω → BellChoice b n) (c : Ω → Coins m k)
    (N : Ω → Branch b n (Pair b)) (ρ : QIT.State (PortWord b n × PortWord b n)) :=
  flaggedReports a c (portEnsemble E N ρ)

end Noncomputability.Sampling.Pivot.ReportDraw
end
end

/- Noncomputability.ProvisionalModel -/
section
/-! # The provisional channel selected before choosing the joint input -/

noncomputable section
namespace Noncomputability.Sampling.Pivot.ReportDraw
open Control Survival Sharing Switching Nomination BellDraw Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

open Graph Layout ReferencePurity RealPauli
open scoped Matrix Kronecker

variable {b n m k : ℕ} {C : Ports b}


variable {Δ : ℕ} {p F : ℝ}

abbrev Memory (m k b n : ℕ) := Initial m k b n × (Fin n → Pair b)

def initialCoins (ω : Initial m k b n) := ω.1.2

/-- The entropy charged per use, including every independent flag. -/
def initialValue (r : BellPlan m k Δ b p F) (h : OfferGraph r.n Δ)
    (up : Switching.Law r.n (3/5)) (act sw : Switching.Law r.n p) :=
  (bits (fullMass r h up act sw) + bits (extraMass : Extra b r.n → ℝ) +
    BellPlan.preliminaryTotal p b r.n) / (m+1:ℝ)

/-- Only the provisional output is included. Both survival masks and
the subsequent public comparison are applied to this same output. -/
structure Provisional (J : Gates C) (valid : C.Valid p)
    (r : BellPlan m k Δ b p F) (h : OfferGraph r.n Δ)
    (up : Switching.Law r.n (3/5)) (act sw : Switching.Law r.n p) where
  flags : QIT.Ensemble (Initial m k b r.n) Unit
  weights : ∀ i, (flags.probs i : ℝ) = initialMass r h up act sw i
  branch : Initial m k b r.n → Branch b r.n (Pair b)
  build : ∀ i, AtBlock J (chosen C valid i) (initialCoins i) (branch i)
  channel : QIT.Channel (PortWord b r.n × PortWord b r.n)
    (Record m k b r.n × Memory m k b r.n)
  output : ∀ ρ, channel.applyState ρ =
    beforeDeletion flags (chosen C valid) initialCoins branch ρ

end Noncomputability.Sampling.Pivot.ReportDraw
end
end

/- Noncomputability.FlagChoiceModel -/
section
/-! # A public random choice of record map -/

noncomputable section
namespace Noncomputability.Sampling
open Finset ReferencePurity Control

variable {F A B : Type} [Fintype F] [DecidableEq F] [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (p : F → ℝ) (nn : ∀ i, 0 ≤ p i) (one : ∑ i, p i = 1)
    (f : F → A → A) (ρ : QIT.State (A × B))

def choiceEnsemble : QIT.Ensemble F (A × B) where
  probs := fun i => ⟨p i, nn i⟩
  weights_sum := by
    apply NNReal.eq
    erw [NNReal.coe_sum, NNReal.coe_one]
    exact one
  states := fun i => encodeRecord (f i) ρ

def choiceOutput : QIT.State ((F × A) × B) :=
  flaggedOutput (choiceEnsemble p nn one f ρ)

end Noncomputability.Sampling
end
end

/- Noncomputability.DrawStateModel -/
section
/-! # Reversible bookkeeping before and after deletion -/

noncomputable section
namespace Noncomputability.Sampling.Pivot.ReportDraw
open Control Survival Sharing Switching Nomination BellDraw Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

variable {m k b n : ℕ} {B : Type} [Fintype B] [DecidableEq B]

/-- The unused random choices remain in the side register at both stages.
They contain no additional array symbols. -/
def startState (σ : QIT.State (Record m k b n × B)) :=
  splitOutput prior Prod.fst σ

def publicPart (z : Keeps n × Record m k b n) := posted z.1 z.2

def sidePart (z : Keeps n × Record m k b n) := (z.1,z.2.1)

/-- Sample the independent survival masks and delete only marked words.
The comparison rule has access to the public part alone. -/
def compareState (p : ℝ) (nn : ∀ K : Keeps n, 0 ≤ keepMass p K)
    (one : ∑ K : Keeps n, keepMass p K = 1)
    (σ : QIT.State (Record m k b n × B)) :=
  splitOutput publicPart sidePart (choiceOutput (keepMass p) nn one saved σ)

end Noncomputability.Sampling.Pivot.ReportDraw
end
end

/- Noncomputability.ComparisonEntropyModel -/
section
/-! # Entropy after the public comparison, with arbitrary retained memory -/

noncomputable section
namespace Noncomputability.Sampling.Pivot.ReportDraw
open Control Survival Sharing Switching Nomination BellDraw Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

variable {b n m k : ℕ}


def comparisonEntropy {Δ : ℕ} {p F : ℝ} (r : BellPlan m k Δ b p F)
    {D : Type} [Fintype D] [DecidableEq D]
    (σ : QIT.State (Record m k b r.n × D))
    (nn : ∀ K : Keeps r.n, 0 ≤ keepMass p K) (one : ∑ K : Keeps r.n, keepMass p K = 1) :=
  (PublicReport.run r.e r.V r.G (compareState p nn one σ)).vonNeumann

end Noncomputability.Sampling.Pivot.ReportDraw
end
end

/- Noncomputability.Repair -/
section
/-!
# Repair and the mismatch penalty

The pointwise estimate behind (9) concerns the deterministic cost of a
realized matching. It does not assume independence of the matching and
the reported bits. The conversion from this cost to an entropy estimate
is a separate step.
-/

namespace Noncomputability.Repair
open PermutationTest
noncomputable section

variable {n : ℕ} {V : Type} {π : Matching n V} {σ : V → Perm n}

/-! ### Complete each correctly typed partial matching to a permutation. -/

theorem exists_repair (π : Matching n V) : ∃ σ, Repairs π σ := by
  have extend (s : V) : ∃ ρ : Perm n, ∀ v : Site n,
      (π (v,s)).2 = s → ρ v = (π (v,s)).1 := by
    let A := {v : Site n // (π (v,s)).2 = s}
    let f : A → Site n := fun v ↦ (π (v.val,s)).1
    have hinj : Function.Injective f := by
      intro u v h
      have heq := π.injective (Prod.ext h (u.property.trans v.property.symm))
      exact Subtype.ext (congrArg Prod.fst heq)
    obtain ⟨ρ, hρ⟩ := Equiv.Perm.exists_extending_pair Subtype.val f
      Subtype.val_injective hinj
    exact ⟨ρ, fun v h ↦ hρ ⟨v,h⟩⟩
  choose ρ hρ using extend
  refine ⟨fun s ↦ (ρ s).symm, ?_⟩
  rintro ⟨v,s⟩ h
  exact Prod.ext (hρ s v h) h.symm

/-- A fixed choice as a function of the matching alone. -/
def repair (π : Matching n V) : V → Perm n := (exists_repair π).choose

theorem repair_spec (π : Matching n V) : Repairs π (repair π) :=
  (exists_repair π).choose_spec

theorem Repairs.unchanged (h : Repairs π σ) (i : Port n V) :
    typed σ i = π i ↔ (π i).2 = i.2 :=
  ⟨fun e ↦ (show (π i).2 = (typed σ i).2 from congrArg Prod.snd e.symm), h i⟩

theorem Repairs.unchanged_symm (h : Repairs π σ) (i : Port n V) :
    (typed σ).symm i = π.symm i ↔ (π.symm i).2 = i.2 := by
  have e := h.unchanged (π.symm i)
  rw [π.apply_symm_apply] at e
  rw [Equiv.symm_apply_eq, eq_comm, e, eq_comm]

theorem Repairs.preserves_fixed (h : Repairs π σ) {i : Port n V} (hi : π i = i) :
    fixed σ i = true := by
  have ht := (h i (congrArg Prod.snd hi)).trans hi
  have h' : (typed σ).symm i = i := (typed σ).symm_apply_eq.mpr ht.symm
  exact decide_eq_true (congrArg Prod.fst h')

theorem Repairs.false_positive (h : Repairs π σ) {E : Port n V → Bool} {U : Finset V}
    {i : Port n V} (hi : i ∈ extra U E (fixed σ)) : π.symm i ≠ i := by
  intro e
  have f := h.preserves_fixed (π.symm_apply_eq.mp e).symm
  exact Bool.noConfusion (f.symm.trans (Finset.mem_filter.mp hi).2.2)

section Finite

variable [Fintype V] [DecidableEq V]

theorem mismatches_symm (π : Matching n V) : mismatches π.symm = mismatches π := by
  have e := Equiv.sum_comp π (fun i ↦ if (π.symm i).2 ≠ i.2 then (1 : ℕ) else 0)
  simpa only [mismatches, Equiv.symm_apply_apply, ne_comm, Finset.sum_boole, Nat.cast_id] using e.symm

theorem Repairs.changed (h : Repairs π σ) :
    (Finset.univ.filter fun i ↦ typed σ i ≠ π i).card = mismatches π := by
  simp only [mismatches, Ne, h.unchanged]

theorem Repairs.changed_symm (h : Repairs π σ) :
    (Finset.univ.filter fun i ↦ (typed σ).symm i ≠ π.symm i).card = mismatches π := by
  rw [← mismatches_symm π]
  simp only [mismatches, Ne, h.unchanged_symm]

theorem Repairs.affected_le (h : Repairs π σ) :
    (Finset.univ.filter fun i ↦ typed σ i ≠ π i ∨
      (typed σ).symm i ≠ π.symm i).card ≤ 2 * mismatches π := by
  rw [Finset.filter_or, two_mul, ← h.changed]
  exact (Finset.card_union_le _ _).trans (by rw [h.changed, h.changed_symm])

end Finite

/-! ### Exact penalty for matching two lists of deletion rates. -/

theorem deletionCost_eq (x a p d e : ℝ) :
    deletionCost x a p d e =
      jointWidth x p - jointWidth (firstWidth x a d) (secondWidth p e) := by
  unfold deletionCost jointWidth firstWidth secondWidth
  ring

/-- The two lists need only be permutations of each other. -/
theorem penalty_identity {I : Type} [Fintype I] (x a p : ℝ) (d : I → ℝ)
    (π : Equiv.Perm I) :
    (∑ i, deletionCost x a p (d i) (d (π i))) =
      (∑ i, deletionCost x a p (d i) (d i)) -
        (a * p / 2) * ∑ i, (d i - d (π i)) ^ 2 := by
  let φ (i : I) := p * (1 - x) * d i + a * p / 2 * (d i) ^ 2
  have h (i : I) : deletionCost x a p (d i) (d (π i)) =
      deletionCost x a p (d i) (d i) - (a * p / 2) * (d i - d (π i)) ^ 2 +
        (φ (π i) - φ i) := by
    unfold φ deletionCost firstWidth
    ring
  simp_rw [h]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    Equiv.sum_comp π φ, sub_self, add_zero, Finset.mul_sum]

theorem totalCost_eq [Fintype V] (x a p : ℝ) (δ : V → ℝ) (π : Matching n V) :
    totalCost x a p δ π = (n + 1 : ℝ) * Tdel x a p δ -
      (a * p / 2) * ∑ i, (δ i.2 - δ (π i).2) ^ 2 := by
  refine (penalty_identity x a p (fun i : Port n V ↦ δ i.2) π).trans ?_
  congr 1
  rw [Fintype.sum_prod_type]
  simp [Tdel, deletionCost_eq, Site, nsmul_eq_mul, mul_sub]

/-- Squared separation of the rates at two distinct types. -/
theorem rate_gap {k : ℕ} (p : ℝ) {s t : Fin k} (h : s ≠ t) :
    p ^ 6 / (k : ℝ) ^ 2 ≤ (rate p s - rate p t) ^ 2 := by
  have hst : s.val ≠ t.val := fun e ↦ h (Fin.ext e)
  have hsq : 1 ≤ ((s.val : ℝ) - t.val) ^ 2 := by
    rcases lt_or_gt_of_ne hst with hlt | hgt
    · have he : (s.val : ℝ) + 1 ≤ t.val := by exact_mod_cast Nat.succ_le_of_lt hlt
      nlinarith [sq_nonneg ((s.val : ℝ) - t.val + 1)]
    · have he : (t.val : ℝ) + 1 ≤ s.val := by exact_mod_cast Nat.succ_le_of_lt hgt
      nlinarith [sq_nonneg ((t.val : ℝ) - s.val + 1)]
  calc
    _ ≤ (p ^ 6 / (k : ℝ) ^ 2) * ((s.val : ℝ) - t.val) ^ 2 :=
      le_mul_of_one_le_right (by positivity) hsq
    _ = _ := by unfold rate; ring

theorem mismatch_penalty {k : ℕ} (p : ℝ) (π : Matching n (Fin k)) :
    p ^ 6 / (k : ℝ) ^ 2 * mismatches π ≤
      ∑ i, (rate p i.2 - rate p (π i).2) ^ 2 := by
  unfold mismatches
  rw [← Finset.sum_boole, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  split
  · rename_i h
    rw [mul_one]
    exact rate_gap p (Ne.symm h)
  · rw [mul_zero]
    exact sq_nonneg _

/-- The deterministic inequality in (9), in bits, for every realized matching. -/
theorem totalCost_le {k : ℕ} (x a p b : ℝ) (ha : 0 ≤ a) (hp : 0 ≤ p) (hb : 0 ≤ b)
    (π : Matching n (Fin k)) :
    b * totalCost x a p (rate p) π ≤ (n + 1 : ℝ) * b * Tdel x a p (rate (k := k) p) -
      (a * p ^ 7 * b / (2 * (k : ℝ) ^ 2)) * mismatches π := by
  rw [totalCost_eq]
  refine le_trans (mul_le_mul_of_nonneg_left
    (sub_le_sub_left (mul_le_mul_of_nonneg_left (mismatch_penalty p π)
      (show 0 ≤ a * p / 2 by positivity)) ((n + 1 : ℝ) * Tdel x a p (rate (k := k) p))) hb) ?_
  apply le_of_eq
  ring

/-- Average over any distribution of matchings, including ones selected
after observing the arrays. -/
theorem expected_cost_le {k : ℕ} {Ω : Type*} [Fintype Ω] (x a p b : ℝ)
    (ha : 0 ≤ a) (hp : 0 ≤ p) (hb : 0 ≤ b)
    (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1)
    (π : Ω → Matching n (Fin k)) :
    (∑ ω, w ω * (b * totalCost x a p (rate p) (π ω))) ≤
      (n + 1 : ℝ) * b * Tdel x a p (rate (k := k) p) -
        (a * p ^ 7 * b / (2 * (k : ℝ) ^ 2)) * ∑ ω, w ω * mismatches (π ω) := by
  refine (Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left
    (totalCost_le x a p b ha hp hb (π ω)) (hw ω)).trans ?_
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [← Finset.sum_mul, hw1, one_mul, Finset.mul_sum (s := Finset.univ)
    (f := fun ω ↦ w ω * mismatches (π ω))]
  exact le_of_eq (congrArg (_ - ·) (Finset.sum_congr rfl fun ω _ ↦ mul_left_comm _ _ _))

/-- Substituting the scales of Section VI gives the coefficient used in (20). -/
theorem penalty_scale (ℓ : ℝ) (hℓ : 0 < ℓ) (k : ℕ) (hk : 0 < k) :
    ((1 / ℓ) / (5 * 2 ^ 60)) * (1 / ℓ) ^ 7 * (2 * ℓ ^ 40) / (2 * (k : ℝ) ^ 2) =
      ℓ ^ 32 / (5 * 2 ^ 60 * (k : ℝ) ^ 2) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  field_simp

/-! ### Selecting false positives for (13)

A deterministic greedy choice gives a factor three. At each step remove the
chosen index and its two neighbors in the matching. The construction applies
to any subset of moved points, without a global finiteness hypothesis.
-/

theorem select_moved {I : Type} (π : Equiv.Perm I) (S : Finset I)
    (h : ∀ i ∈ S, π.symm i ≠ i) :
    ∃ J ⊆ S, S.card ≤ 3 * J.card ∧ ∀ i ∈ J, π.symm i ∉ J := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨i,hi⟩
    · exact ⟨∅, Finset.Subset.refl _, by simp⟩
    let B : Finset I := {i, π i, π.symm i}
    have hB : i ∈ B := Finset.mem_insert_self _ _
    have hsub : S \ B ⊂ S := ⟨Finset.sdiff_subset,
      fun e ↦ (Finset.mem_sdiff.mp (e hi)).2 hB⟩
    obtain ⟨J,hJ,cJ,dJ⟩ := ih (S \ B) hsub (fun j hj ↦ h j (hsub.1 hj))
    have avoid {j : I} (hj : j ∈ J) : j ∉ B := (Finset.mem_sdiff.mp (hJ hj)).2
    have hiJ : i ∉ J := fun hj ↦ avoid hj hB
    refine ⟨insert i J, Finset.insert_subset hi (hJ.trans hsub.1), ?_, ?_⟩
    · have cB : B.card ≤ 3 := by
        have c₁ := Finset.card_insert_le (π i) {π.symm i}
        rw [Finset.card_singleton] at c₁
        exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right c₁ 1)
      have c := (Finset.card_le_card (show S ∩ B ⊆ B from Finset.inter_subset_right)).trans cB
      rw [Finset.card_insert_of_notMem hiJ]
      have t := Finset.card_sdiff_add_card_inter S B
      omega
    · intro j hj he
      rcases Finset.mem_insert.mp hj with rfl | hj
      · rcases Finset.mem_insert.mp he with e | e
        · exact h _ hi e
        · exact avoid e (by simp [B])
      · rcases Finset.mem_insert.mp he with e | e
        · exact avoid hj (by rw [π.symm_apply_eq.mp e]; simp [B])
        · exact dJ j hj e

theorem Repairs.select_false_positives [DecidableEq V] (h : Repairs π σ)
    (E : Port n V → Bool) (U : Finset V) :
    ∃ J ⊆ extra U E (fixed σ), (extra U E (fixed σ)).card ≤ 3 * J.card ∧
      Disjoint J (J.image π.symm) := by
  obtain ⟨J,hJ,cJ,dJ⟩ := select_moved π (extra U E (fixed σ))
    (fun _ hi ↦ h.false_positive hi)
  refine ⟨J,hJ,cJ,Finset.disjoint_left.mpr ?_⟩
  intro i hi he
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp he
  exact dJ j hj hi

/-! ### Compare measured equalities with the repaired permutations. -/

private def over (e f : Bool) : ℝ := if e = true ∧ f = false then 1 else 0

private theorem extra_card (U : Finset V) (E F : Port n V → Bool) :
    ((extra U E F).card : ℝ) = ∑ v, ∑ s ∈ U, over (E (v,s)) (F (v,s)) := by
  unfold extra
  rw [← Finset.sum_boole, Finset.sum_product]
  rfl

/-- The signed correction for equality checks in (15), before allowing
for interference or a change of matching. -/
theorem correction_le (U : Finset V) (E F : Port n V → Bool) (γ : V → ℝ)
    (hγ : ∀ s ∈ U, 1 / 12 ≤ γ s ∧ γ s ≤ 1) :
    (∑ i ∈ Finset.univ ×ˢ U, γ i.2 * ((E i).toNat - (F i).toNat : ℝ)) ≤
      ((extra U E F).card : ℝ) - 1 / 12 * (extra U F E).card := by
  rw [extra_card, extra_card, Finset.sum_product, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun v _ ↦ ?_
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun s hs ↦ ?_
  have ⟨h₁,h₂⟩ := hγ s hs
  cases E (v,s) <;> cases F (v,s) <;> norm_num [over] <;> linarith

variable (T : PermutationTest) (reps : Fin T.queries → Option V)

theorem readBits_fixed (σ : V → Perm n) (v : Site n) :
    readBits T reps (fixed σ) v = T.bits (Relations.read σ ∘ reps) v := by
  funext j
  cases e : reps j <;> simp [readBits, bits, fixed, Relations.read, e]

variable [DecidableEq V]

private theorem table_le (E F : Port n V → Bool) (v : Site n) :
    (T.table (readBits T reps E v) : ℝ) ≤ (T.table (readBits T reps F v) : ℝ) +
      ∑ s ∈ repSet T reps, (over (E (v,s)) (F (v,s)) + over (F (v,s)) (E (v,s))) := by
  have nonneg (s : V) (_ : s ∈ repSet T reps) :
      0 ≤ over (E (v,s)) (F (v,s)) + over (F (v,s)) (E (v,s)) := by
    unfold over
    split <;> split <;> norm_num
  by_cases h : ∀ s ∈ repSet T reps, E (v,s) = F (v,s)
  · have eq : readBits T reps E v = readBits T reps F v := by
      funext j
      unfold readBits
      cases e : reps j with
      | none => rfl
      | some s =>
        exact h s (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, by simp [e]⟩)
    rw [eq]
    exact le_add_of_nonneg_right (Finset.sum_nonneg nonneg)
  push Not at h
  obtain ⟨s,hs,hd⟩ := h
  have h0 : 0 ≤ (T.table (readBits T reps F v) : ℝ) := Rat.cast_nonneg.mpr (T.table_nonneg _)
  have h1 : (T.table (readBits T reps E v) : ℝ) ≤ 1 := by exact_mod_cast T.table_le_one _
  refine h1.trans (le_add_of_nonneg_of_le h0 ((le_of_eq ?_).trans (Finset.single_le_sum nonneg hs)))
  cases e : E (v,s) <;> cases f : F (v,s) <;> simp [e,f,over] at hd ⊢

/-- Pointwise over the arrays, with the uniform average over sites.
Counting distinct representatives avoids any multiplicity loss from repeated words. -/
theorem rejection_ge (R : Relations V) {g : Fin T.generators → V}
    (h : R.Covers T g reps) (σ : V → Perm n) (E : Port n V → Bool) :
    1 - T.blockScore n - (∑ i, 17 * ((T.words i).length : ℝ)) * (R.D₂ σ + R.D₃ σ) -
      meanExtra (repSet T reps) (fixed σ) E - meanExtra (repSet T reps) E (fixed σ) ≤
        rejection T reps E := by
  have hc := R.score_le_blockScore T σ h
  have ht := Finset.sum_le_sum (s := Finset.univ) (fun v _ ↦ table_le T reps E (fixed σ) v)
  simp only [readBits_fixed, Finset.sum_add_distrib] at ht
  have hd := div_le_div_of_nonneg_right ht (show (0 : ℝ) ≤ n + 1 by positivity)
  simp only [add_div] at hd
  unfold score at hc
  unfold rejection meanExtra
  rw [extra_card, extra_card]
  linarith only [hc, hd]

/-- Section VII with a finite law of the arrays. The matching and the bits
are allowed to depend on the very same outcome. -/
theorem expected_rejection_ge (R : Relations V) {g : Fin T.generators → V}
    (h : R.Covers T g reps) {Ω : Type*} [Fintype Ω] (w : Ω → ℝ)
    (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1)
    (π : Ω → Matching n V) (E : Ω → Port n V → Bool) :
    1 - T.blockScore n - (∑ i, 17 * ((T.words i).length : ℝ)) *
      (∑ ω, w ω * R.defect (repair (π ω))) -
      (∑ ω, w ω * meanExtra (repSet T reps) (fixed (repair (π ω))) (E ω)) -
      (∑ ω, w ω * meanExtra (repSet T reps) (E ω) (fixed (repair (π ω)))) ≤
      ∑ ω, w ω * rejection T reps (E ω) := by
  refine le_trans ?_ (Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left
    (rejection_ge T reps R h (repair (π ω)) (E ω)) (hw ω))
  simp only [Relations.defect, mul_sub, Finset.sum_sub_distrib, mul_one]
  rw [hw1, ← Finset.sum_mul, hw1, one_mul, Finset.mul_sum (s := Finset.univ)
    (f := fun ω ↦ w ω * (R.D₂ (repair (π ω)) + R.D₃ (repair (π ω))))]
  refine le_of_eq ?_
  congr 3
  exact Finset.sum_congr rfl fun ω _ ↦ mul_left_comm _ _ _

end
end Noncomputability.Repair
end

/- Noncomputability.RepairBell -/
section
/-!
# Rejection on independent uniform labels

This is the classical calculation just before (19). Each typed pair has
one common uniform label. Only representative types need labels, even when
the surrounding alphabet of formal words is infinite.
-/

namespace Noncomputability.Repair
open PermutationTest
noncomputable section

variable {n d : ℕ} {V : Type}

/-- A typed matching pays exactly the baseline deletion cost. -/
theorem totalCost_typed [Fintype V] (x a p : ℝ) (δ : V → ℝ) (σ : V → Perm n) :
    totalCost x a p δ (typed σ) = (n + 1 : ℝ) * Tdel x a p δ := by
  rw [totalCost_eq]
  simp [typed]

/-- Two distinct positions of a uniform array agree on exactly a `1 / d`
fraction of all arrays. Translate the label at one position in all d ways. -/
theorem collision_count {I : Type} [DecidableEq I] [Fintype I] (d : ℕ) [NeZero d]
    {i j : I} (h : i ≠ j) :
    (∑ X : I → Fin d, if X i = X j then (1 : ℝ) else 0) =
      (Fintype.card (I → Fin d) : ℝ) / d := by
  have shift (c : Fin d) :
      (∑ X : I → Fin d, if X i + c = X j then (1 : ℝ) else 0) =
        ∑ X : I → Fin d, if X i = X j then (1 : ℝ) else 0 := by
    have e := Equiv.sum_comp (Equiv.addRight (fun x : I ↦ if x = i then c else 0))
      (fun X ↦ if X i = X j then (1 : ℝ) else 0)
    simpa only [Equiv.coe_addRight, Pi.add_apply, if_true, if_neg (Ne.symm h), add_zero]
      using e
  have one (X : I → Fin d) :
      (∑ c : Fin d, if X i + c = X j then (1 : ℝ) else 0) = 1 := by
    have e := Equiv.sum_comp (Equiv.addLeft (X i)) (fun u ↦ if u = X j then (1 : ℝ) else 0)
    exact e.trans (by simp)
  have e := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun c _ ↦ shift c)
  rw [Finset.sum_comm] at e
  simp only [one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    Fintype.card_fin] at e
  exact (eq_div_iff (Nat.cast_ne_zero.mpr (NeZero.ne d))).mpr ((mul_comm _ _).trans e.symm)

abbrev Labels (n : ℕ) (U : Finset V) (d : ℕ) := (Site n × ↥U) → Fin d

variable [DecidableEq V]

/-- The second label at a port comes from its preimage in the matching. -/
def pairBits (U : Finset V) (σ : V → Perm n) (X : Labels n U d) (i : Port n V) : Bool :=
  if h : i.2 ∈ U then decide (X (i.1, ⟨i.2,h⟩) = X (σ i.2 i.1, ⟨i.2,h⟩))
  else true

theorem pair_error_le (U : Finset V) (σ : V → Perm n) (d : ℕ) [NeZero d]
    {i : Port n V} (hi : i.2 ∈ U) :
    (∑ X : Labels n U d, if pairBits U σ X i = fixed σ i then (0 : ℝ) else 1) ≤
      (Fintype.card (Labels n U d) : ℝ) / d := by
  by_cases e : σ i.2 i.1 = i.1
  · simp [pairBits, fixed, hi, e]
    positivity
  have ne : (i.1, (⟨i.2,hi⟩ : ↥U)) ≠ (σ i.2 i.1, ⟨i.2,hi⟩) :=
    fun he ↦ e (congrArg Prod.fst he.symm)
  simpa [pairBits, fixed, hi, e] using (collision_count d ne).le

variable (T : PermutationTest) (reps : Fin T.queries → Option V)

/-- Changing bits can increase rejection by at most the number of errors
per site. This direction does not require the short relations. -/
theorem rejection_le (σ : V → Perm n) (E : Port n V → Bool) :
    rejection T reps E ≤ 1 - T.score (Relations.read σ ∘ reps) +
      (∑ i ∈ Finset.univ ×ˢ repSet T reps, if E i = fixed σ i then (0 : ℝ) else 1) /
        (n + 1 : ℝ) := by
  have site (v : Site n) : (T.table (T.bits (Relations.read σ ∘ reps) v) : ℝ) ≤
      (T.table (readBits T reps E v) : ℝ) +
        ∑ s ∈ repSet T reps, if E (v,s) = fixed σ (v,s) then (0 : ℝ) else 1 := by
    rw [← readBits_fixed]
    have nonneg (s : V) (_ : s ∈ repSet T reps) :
        0 ≤ (if E (v,s) = fixed σ (v,s) then (0 : ℝ) else 1) := by split <;> norm_num
    by_cases h : ∀ s ∈ repSet T reps, E (v,s) = fixed σ (v,s)
    · have eq : readBits T reps E v = readBits T reps (fixed σ) v := by
        funext j
        unfold readBits
        cases e : reps j with
        | none => rfl
        | some s => exact h s (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, by simp [e]⟩)
      rw [eq]
      exact le_add_of_nonneg_right (Finset.sum_nonneg nonneg)
    push Not at h
    obtain ⟨s,hs,hd⟩ := h
    have h₀ : 0 ≤ (T.table (readBits T reps E v) : ℝ) := Rat.cast_nonneg.mpr (T.table_nonneg _)
    have h₁ : (T.table (readBits T reps (fixed σ) v) : ℝ) ≤ 1 := by exact_mod_cast T.table_le_one _
    refine h₁.trans (le_add_of_nonneg_of_le h₀ ?_)
    simpa only [if_neg hd] using Finset.single_le_sum nonneg hs
  have ht := Finset.sum_le_sum (s := Finset.univ) fun v _ ↦ site v
  rw [Finset.sum_add_distrib] at ht
  have hd := div_le_div_of_nonneg_right ht (show (0 : ℝ) ≤ n + 1 by positivity)
  rw [add_div] at hd
  unfold rejection score
  rw [Finset.sum_product]
  linarith only [hd]

/-- Rejection averaged over a uniform choice of all pair labels. -/
def pairRejection (σ : V → Perm n) (d : ℕ) : ℝ :=
  (∑ X : Labels n (repSet T reps) d, rejection T reps (pairBits (repSet T reps) σ X)) /
    Fintype.card (Labels n (repSet T reps) d)

theorem pairRejection_le (σ : V → Perm n) (d : ℕ) [NeZero d] :
    pairRejection T reps σ d ≤
      1 - T.score (Relations.read σ ∘ reps) + ((repSet T reps).card : ℝ) / d := by
  let U := repSet T reps
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have hΩ : (Fintype.card (Labels n U d) : ℝ) ≠ 0 := by positivity
  have err := Finset.sum_le_sum (s := Finset.univ ×ˢ U)
    (fun i hi ↦ pair_error_le U σ d (i := i) (Finset.mem_product.mp hi).2)
  refine (div_le_div_of_nonneg_right (Finset.sum_le_sum
    (s := (Finset.univ : Finset (Labels n U d)))
    (fun X _ ↦ rejection_le T reps σ (pairBits U σ X))) (Nat.cast_nonneg _)).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, add_div,
    mul_div_cancel_left₀ _ hΩ, ← Finset.sum_div, Finset.sum_comm]
  apply add_le_add le_rfl
  refine (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right err
    (show (0 : ℝ) ≤ n + 1 by positivity))
      (Nat.cast_nonneg (Fintype.card (Labels n U d)))).trans ?_
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_product, Finset.card_univ,
    Site, Fintype.card_fin, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  change (n + 1 : ℝ) * U.card * ((Fintype.card (Labels n U d) : ℝ) / d) / (n + 1 : ℝ) /
    Fintype.card (Labels n U d) ≤ (U.card : ℝ) / d
  apply le_of_eq
  field_simp

open Canonical

/-- For every test and every blocklength, there is a zero-defect assignment
whose uniform pair labels incur at most one `2⁻ᵇ` error per representative. -/
theorem optimal_pair_rejection (T : PermutationTest) (n b : ℕ) :
    ∃ σ : Vertex T → Perm n, (network T).D₂ σ = 0 ∧ (network T).D₃ σ = 0 ∧
      pairRejection T (Canonical.representatives T) σ (2 ^ b) ≤
        1 - T.blockScore n + ((repSet T (Canonical.representatives T)).card : ℝ) / 2 ^ b := by
  obtain ⟨σ,h₂,h₃,hσ⟩ := optimal_lift T n
  refine ⟨σ,h₂,h₃,?_⟩
  simpa only [hσ, Nat.cast_pow, Nat.cast_ofNat] using
    pairRejection_le T (Canonical.representatives T) σ (2 ^ b)

end
end Noncomputability.Repair
end

/- Noncomputability.IdentityLossModel -/
section
/-! # The one-site identity loss depends only on the graph and the rate -/

noncomputable section
namespace Noncomputability.Sampling.Pivot
open Nomination BellDraw

/-- Evaluate the identity assignment using just the two nomination laws.
The expression contains no choice of ancillary alphabet or hash tables. -/
def identityLoss {k Δ : ℕ} (g : OfferGraph k Δ) (p : ℝ) : ℝ :=
  ∑ z : Flags k,
    ((∏ i, portMass (4/5) (eligibleRate (rawRate p) (typeShare i) (p^3))
      (rawRate p) (g.rate (p^5) i) (z.1 i)) *
      ∏ j, portMass 0 (eligibleRate p (typeShare j) (p^3)) 0
        (fun i => g.rate (p^5) i j) (z.2 j)) *
    graphLoss 1 (fun i => width (z.1 i)) (fun j => width (z.2 j)) (g.ordinary z)

end Noncomputability.Sampling.Pivot
end
end

/- Noncomputability.ReadoutFamilyModel -/
section
/-! # A family of channels and its register identities

The number of types and the degree bound may depend on the test.
The scale and all terms of the baseline may also depend on the stage.
None of these parameters depends on the length or input. -/

noncomputable section
namespace Noncomputability
open Nat.Partrec Filter Sampling Sampling.Pivot PermutationTest
open Nonadditivity Entropy Channels StateEnsembles RegularizedHolevo
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

structure ReadoutFamily where
  N : Stage → Channel
  k : Code → ℕ
  Δ : Code → ℕ
  x : Stage → ℕ
  u : Stage → ℝ
  F : Stage → ℝ
  ξ : Stage → ℝ
  types : ∀ c, 0 < k c
  scale : ∀ i, 1 ≤ x i
  growth : ∀ c, Tendsto (fun j => (x (c,j):ℝ)) atTop atTop

namespace ReadoutFamily
variable (d : ReadoutFamily)

def b (i : Stage) := 2 * (d.x i)^40
def p (i : Stage) := (d.x i : ℝ)⁻¹
def B (i : Stage) := baseline (d.k i.1) (d.b i) (d.p i) (d.u i) (d.F i) (d.ξ i)
def tail (c : Code) := 2 * (d.k c:ℝ) * (d.Δ c:ℝ)^4
def slack (c : Code) (L : PermutationTest) :=
  d.tail c + 1 + (Repair.repSet L (Canonical.representatives L)).card
def threshold (T : Code → PermutationTest) (i : Stage) := d.B i + d.slack i.1 (T i.1)

/-- For every zero-defect assignment, the estimate (16) before the
replacement step and the branch data for that step refer to one input. -/
def Bell (T : Code → PermutationTest) : Prop :=
  ∀ (i : Stage) (m : ℕ) (σ : Canonical.Vertex (T i.1) → Perm m),
    (Canonical.network (T i.1)).D₂ σ = 0 → (Canonical.network (T i.1)).D₃ σ = 0 →
    ∃ ρ S₀, S₀ ≤ (m+1:ℝ) * (d.u i - d.b i *
        (deletionMean (d.k i.1) (d.p i) + d.F i) + d.tail i.1) ∧
      Nonempty (ReplacementBlock m (d.ξ i) (tau (d.x i)) S₀
        (Repair.pairRejection (T i.1) (Canonical.representatives (T i.1)) σ (2^(d.b i)))
        ((m+1:ℝ) * (d.N i).bits m ρ))

/-- For every test, all sufficiently late stages must allow the same
description of the registers on every joint pure input. -/
def Blocks (T : Code → PermutationTest) : Prop :=
  ∀ c, ∀ᶠ j in atTop, ∀ m (v : (d.N (c,j)).BlockInput m → ℂ)
    (hv : ∑ i, Complex.normSq (v i) = 1),
      Nonempty (ReadoutBlock (T c) m (d.k c) (d.Δ c) (d.b (c,j)) (d.p (c,j))
        (d.u (c,j)) (d.F (c,j)) (d.ξ (c,j))
        ((m+1:ℝ) * (d.N (c,j)).bits m (pureState v hv)))

end ReadoutFamily

/-- Remaining channel construction problem. Only the Choi descriptions
and a one-bit approximation of the threshold require uniform algorithms. -/
def ReadoutConstruction : Prop :=
  ∀ T : Code → PermutationTest, DescribedTests T → ∃ d : ReadoutFamily,
    Described d.N ∧ UnitApprox (d.threshold T) ∧ d.Bell T ∧ d.Blocks T

end Noncomputability
end
end

/- Noncomputability.RegisterFamilyModel -/
section
/-! # Register identities on both sides of the entropy estimate -/

namespace Noncomputability
open Asymptotics Filter Nat.Partrec Sampling Sampling.Pivot PermutationTest
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

/-- A Bell block and a replacement experiment share the same
pre-replacement entropy on one input. -/
def ReadoutFamily.BellRegisters (d : ReadoutFamily) (T : Code → PermutationTest) : Prop :=
  ∀ (i : Stage) (m : ℕ) (σ : Canonical.Vertex (T i.1) → Perm m),
    (Canonical.network (T i.1)).D₂ σ = 0 → (Canonical.network (T i.1)).D₃ σ = 0 →
    ∃ ρ S₀, Nonempty (BellBlock m (d.k i.1) (d.Δ i.1) (d.b i) (d.p i) (d.u i) (d.F i) S₀) ∧
      Nonempty (ReplacementBlock m (d.ξ i) (tau (d.x i)) S₀
        (Repair.pairRejection (T i.1) (Canonical.representatives (T i.1)) σ (2^(d.b i)))
        ((m+1:ℝ) * (d.N i).bits m ρ))

/-- The same effective family must satisfy the Bell and arbitrary-input
register identities. All four capacity estimates are conclusions. -/
def RegisterConstruction : Prop :=
  ∀ T : Code → PermutationTest, DescribedTests T → ∃ d : ReadoutFamily,
    Described d.N ∧ UnitApprox (d.threshold T) ∧ d.BellRegisters T ∧ d.Blocks T

end Noncomputability
end

/- Noncomputability.EffectiveScaleModel -/
section
/-! # An integer scale for every finite test and every stage -/

namespace Noncomputability.Sampling.Pivot

/-- The first offset controls the switch rate. The second pays for the
maximum number of offers, bounded by the number of types. -/
def stageScale (k j : ℕ) := j + 20*(1+17090328) + 10*2^60*k

end Noncomputability.Sampling.Pivot
end

/- Noncomputability.StageGraphsModel -/
section
/-! # One uniformly numbered graph for each input machine -/

noncomputable section
namespace Noncomputability.Layout.Ports
open Graph Control Sharing Switching ReferencePurity RealPauli Finset Nonadditivity Channels FlagEntropy
open Sampling.Pivot Sampling.Pivot.ReportDraw PermutationTest
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 7500000

/-- The two estimates on a specified graph, with both entropy parameters
fixed before the implementation, blocklength and input. -/
def GraphStages (L : PermutationTest) {k : ℕ} (G : OfferGraph k k)
    (reps : Fin L.queries → Option (Fin k)) : Prop :=
  0 < k ∧ G.S = Repair.repSet L reps ∧
  G.S.card = (Repair.repSet L (Canonical.representatives L)).card ∧
  ∀ (b : ℕ) (p : ℝ), 2 ∣ b → 0 < p → p ≤ 1/(20*(1+17090328)) →
    (k:ℝ) * p^5 ≤ rawRate p / 2 →
  let F := identityLoss G p
  ∀ (C : Ports b) (valid : C.Valid p) (J : Gates C),
  ∀ (m : ℕ) (σ : Canonical.Vertex L → Perm m),
    (Canonical.network L).D₂ σ = 0 → (Canonical.network L).D₃ σ = 0 →
  ∃ (r : BellPlan m k k b p F) (h : OfferGraph r.n k)
    (up : Switching.Law r.n (3/5)) (act : Switching.Law r.n p)
    (nn : ∀ K : Keeps r.n, 0 ≤ keepMass p K)
    (one : ∑ K : Keeps r.n, keepMass p K = 1)
    (ρ : QIT.State (PortWord b r.n × PortWord b r.n)),
    r.Uses h ∧ r.H = G.H ∧ r.V = G.S ∧
    (∀ d, Repair.pairRejection L reps r.σ d =
      Repair.pairRejection L (Canonical.representatives L) σ d) ∧
    (∀ S, up.mass S = ∏ j, if j ∈ S then (3:ℝ)/5 else 1-3/5) ∧
    (∀ S, act.mass S = ∏ j, if j ∈ S then p else 1-p) ∧
    initialValue r h up act act = stageValue b G p ∧
    Nonempty (Provisional J valid r h up act act) ∧
    (∃ E, C.Reads ρ E) ∧
    (∀ E, C.Reads ρ E →
      (∑ z, jointLaw C E z * Repair.rejection L reps (agrees r.e z)) =
        Repair.pairRejection L (Canonical.representatives L) σ (2^b)) ∧
    (∀ P : Provisional J valid r h up act act,
      Nonempty (BellBlock m k k b p (stageValue b G p) F
        (comparisonEntropy r (P.channel.applyState ρ) nn one))) ∧
    ∀ (P : Provisional J valid r h up act act)
      (v : Mask.PairRows (total b*r.n) 1 → ℂ) (hv : ∑ i, Complex.normSq (v i) = 1),
      let τ := toState (pureState v hv)
      (∃ E, C.Reads τ E) ∧
      ∀ E, C.Reads τ E → ∀ ξ S : ℝ,
      Nonempty (Sampling.ReplacementBlock m ξ (b*p^31)
        (comparisonEntropy r (P.channel.applyState τ) nn one)
        (∑ z, jointLaw C E z * Repair.rejection L reps (agrees r.e z)) S) →
      Nonempty (ReadoutBlock L m k k b p (stageValue b G p) F ξ S)

end Noncomputability.Layout.Ports

namespace Noncomputability
open Nat.Partrec Filter Sampling Sampling.Pivot

/-- The programs are total. Their specifications concern valid indices
of the graph or test only. -/
structure StageGraphs (T : Code → PermutationTest) where
  k : Code → ℕ
  G : ∀ c, OfferGraph (k c) (k c)
  reps : ∀ c, Fin (T c).queries → Option (Fin (k c))
  edge : (Code × ℕ) × ℕ → Bool
  site : Code × ℕ → Bool
  reference : Code × ℕ → Option ℕ
  size_comp : Computable k
  edge_comp : Computable edge
  site_comp : Computable site
  reference_comp : Computable reference
  edges : ∀ c (i j : Fin (k c)), edge ((c,i.val),j.val) = true ↔ (i,j) ∈ (G c).H
  sites : ∀ c (i : Fin (k c)), site (c,i.val) = true ↔ i ∈ (G c).S
  labels : ∀ c (j : Fin (T c).queries), reference (c,j.val) = (reps c j).map Fin.val
  stages : ∀ c, Layout.Ports.GraphStages (T c) (G c) (reps c)

namespace StageGraphs
variable {T : Code → PermutationTest} (a : StageGraphs T)

def scale (i : Stage) := stageScale (a.k i.1) i.2

/-- The graph and the comparison output dimension determine the threshold.
The channel still has to satisfy the two register identities. -/
def readout (N : Stage → Channel) (D : Stage → ℕ) (pos : ∀ i, 1 ≤ a.scale i)
    (lim : ∀ c, Tendsto (fun j => (a.scale (c,j) : ℝ)) atTop atTop) : ReadoutFamily where
  N := N
  k := a.k
  Δ := a.k
  x := a.scale
  u i := ReportDraw.stageValue (2 * (a.scale i)^40) (a.G i.1) (a.scale i : ℝ)⁻¹
  F i := identityLoss (a.G i.1) (a.scale i : ℝ)⁻¹
  ξ i := replacementRate (D i)
  types c := (a.stages c).1
  scale := pos
  growth := lim

end StageGraphs
end Noncomputability
end
end

/- Noncomputability.StageOutputModel -/
section
/-! # The tensor-power identity needed from a single channel -/

namespace Noncomputability
open Nat.Partrec Filter Graph Control Sharing Switching ReferencePurity RealPauli Finset
open Nonadditivity Entropy Channels StateEnsembles FlagEntropy RegularizedHolevo
open Layout Sampling Sampling.Pivot Sampling.Pivot.ReportDraw PermutationTest
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 7000000

/-- Compare the actual tensor-power output with the provisional experiment.
The same channel must work at every length. At each length the choice of
implementation and the numbering of inputs precede the whole joint state. -/
def StageOutput (L : PermutationTest) {k : ℕ} (G : OfferGraph k k)
    (reps : Fin L.queries → Option (Fin k)) (x D : ℕ) (N : Channel) : Prop :=
  let b := 2 * x^40
  let p := (x:ℝ)⁻¹
  let F := identityLoss G p
  ∃ (C : Ports b) (valid : C.Valid p) (J : Gates C),
  ∀ (m : ℕ) (r : BellPlan m k k b p F) (h : OfferGraph r.n k)
    (up : Switching.Law r.n (3/5)) (act : Switching.Law r.n p)
    (nn : ∀ K : Keeps r.n, 0 ≤ keepMass p K)
    (one : ∑ K : Keeps r.n, keepMass p K = 1),
    r.Uses h → r.H = G.H → r.V = G.S →
    (∀ S, up.mass S = ∏ j, if j ∈ S then (3:ℝ)/5 else 1-3/5) →
    (∀ S, act.mass S = ∏ j, if j ∈ S then p else 1-p) →
    Nonempty (Provisional J valid r h up act act) →
  ∃ (P : Provisional J valid r h up act act)
    (e : N.BlockInput m ≃ PortWord b r.n × PortWord b r.n),
  ∀ (τ : DensityMatrix (N.BlockInput m)),
    let ρ := (toState τ).reindex e
    ∀ E, C.Reads ρ E →
    Nonempty (ReplacementBlock m (replacementRate D) (tau x)
      (comparisonEntropy r (P.channel.applyState ρ) nn one)
      (∑ z, jointLaw C E z * Repair.rejection L reps (agrees r.e z))
      (toState ((positiveTensorPower N.kraus m).output τ)).vonNeumann)

/-- The dimension is the output dimension before replacement. A single
program must supply the rational channel descriptions over all stages. -/
def OutputConstruction : Prop :=
  ∀ T : Code → PermutationTest, DescribedTests T → ∀ a : StageGraphs T,
    ∃ (N : Stage → Channel) (D : Stage → ℕ), Described N ∧ Computable D ∧
    ∀ i : Stage, StageOutput (T i.1) (a.G i.1) (a.reps i.1) (a.scale i) (D i) (N i)

end Noncomputability
end

/- Noncomputability.StageComparisonModel -/
section
/-! # What remains before the final replacement step -/

noncomputable section
namespace Noncomputability
open Nat.Partrec Filter Graph Control Sharing Switching ReferencePurity RealPauli Finset
open Nonadditivity Entropy Channels StateEnsembles FlagEntropy RegularizedHolevo
open Layout Sampling Sampling.Pivot Sampling.Pivot.ReportDraw PermutationTest
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

/-- The public experiment must have the entropy of a power of one fixed
comparison channel. Both descriptions use the same input, grouped by use. -/
def StageComparison {k : ℕ} (G : OfferGraph k k) (x : ℕ)
    {D : Type} [Fintype D] [DecidableEq D] (C : Ports (2 * x^40))
    (Q : QIT.Channel (SiteInput (2 * x^40) k) D) : Prop :=
  let b := 2 * x^40
  let p := (x:ℝ)⁻¹
  let F := identityLoss G p
  ∃ (valid : C.Valid p) (J : Gates C),
  ∀ (m : ℕ) (r : BellPlan m k k b p F) (h : OfferGraph r.n k)
    (up : Switching.Law r.n (3/5)) (act : Switching.Law r.n p)
    (nn : ∀ K : Keeps r.n, 0 ≤ keepMass p K)
    (one : ∑ K : Keeps r.n, keepMass p K = 1),
    r.Uses h → r.H = G.H → r.V = G.S →
    (∀ S, up.mass S = ∏ j, if j ∈ S then (3:ℝ)/5 else 1-3/5) →
    (∀ S, act.mass S = ∏ j, if j ∈ S then p else 1-p) →
    Nonempty (Provisional J valid r h up act act) →
  ∃ P : Provisional J valid r h up act act,
  ∀ Q' : QIT.Channel (Fin (m+1) → SiteInput b k) (Fin (m+1) → D),
    Across (fun _ => Q) Q' → ∀ ρ,
    comparisonEntropy r (P.channel.applyState ρ) nn one =
      (Q'.applyState (ρ.reindex (groupInput r.e))).vonNeumann

/-- The test accepts with this matrix element on a single input unit.
Repeated occurrences of a type use a single pair of symbols. -/
def passEntry {k b : ℕ} (C : Ports b) (L : PermutationTest)
    (reps : Fin L.queries → Option (Fin k)) (i j : SiteInput b k) : ℂ :=
  ∑ z : Fin k → Symbols b, (∏ t, atomEffect C (z t) (j t) (i t)) *
    (L.table (queryBits L reps z) : ℂ)

namespace StageGraphs
variable {T : Code → PermutationTest} (a : StageGraphs T)
abbrev bitsAt (t : Stage) := 2 * (a.scale t)^40
abbrev inputAt (t : Stage) := SiteInput (a.bitsAt t) (a.k t.1)
end StageGraphs

/-- Only one-use entries are supplied to the compiler. No tensor powers,
Kraus decompositions or replacement channels occur in the programs. -/
structure ComparisonFamily {T : Code → PermutationTest} (a : StageGraphs T) where
  D : Stage → Type
  [fd : ∀ t, Fintype (D t)]
  [dd : ∀ t, DecidableEq (D t)]
  z : ∀ t, D t
  C : ∀ t, Ports (a.bitsAt t)
  Q : ∀ t, QIT.Channel (a.inputAt t) (D t)
  compare : ∀ t, StageComparison (a.G t.1) (a.scale t) (C t) (Q t)
  n : Stage → ℕ
  d : Stage → ℕ
  e : ∀ t, Fin (n t) ≃ a.inputAt t
  f : ∀ t, Fin (d t) ≃ D t
  zero : ∀ t, ((f t).symm (z t)).val = 0
  E : Stage × ℕ × ℕ × ℕ × ℕ → Fraction
  P : Stage × ℕ × ℕ → Fraction
  nc : Computable n
  dc : Computable d
  ec : Computable E
  pc : Computable P
  entries : ∀ t i j u v, (Q t).map (Matrix.single i j 1) u v =
    ((E (t, ((e t).symm i).val, ((f t).symm u).val,
      ((e t).symm j).val, ((f t).symm v).val)).rat : ℂ)
  pass : ∀ t i j, passEntry (C t) (T t.1) (a.reps t.1) i j =
    ((P (t, ((e t).symm i).val, ((e t).symm j).val)).rat : ℂ)

def ComparisonConstruction : Prop :=
  ∀ T : Code → PermutationTest, DescribedTests T → ∀ a : StageGraphs T,
    Nonempty (ComparisonFamily a)

end Noncomputability
end
end

/- Noncomputability.ComparisonOutput -/
section
/-! # The one-use comparison suffices before replacement -/

namespace Noncomputability
open Nat.Partrec Filter Graph Control Sharing Switching ReferencePurity RealPauli Finset
open Nonadditivity Entropy Channels StateEnsembles FlagEntropy RegularizedHolevo
open Layout Sampling Sampling.Pivot Sampling.Pivot.ReportDraw PermutationTest
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

theorem pass_entry {k b : ℕ} (C : Ports b) (L : PermutationTest)
    (reps : Fin L.queries → Option (Fin k))
    (M : QIT.Channel (SiteInput b k) (Fin L.queries → Bool))
    (rule : QueryRule C L reps M) (i j : SiteInput b k) :
    (∑ y, M.map (Matrix.single i j 1) y y * (L.table y : ℂ)) =
      passEntry C L reps i j := by
  simp only [rule i j, ↓reduceIte, sum_mul]
  rw [sum_comm]
  unfold passEntry
  refine sum_congr rfl fun z _ => ?_
  rw [sum_eq_single (queryBits L reps z)]
  · simp
  · intro y _ hy
    simp [Ne.symm hy]
  · simp

/-- The input numbering uses only the plan and the one-use coordinates.
In particular it precedes the joint state and its measurement. -/
theorem StageComparison.output {k x : ℕ} {D : Type} [Fintype D] [DecidableEq D]
    {G : OfferGraph k k} (L : PermutationTest)
    (reps : Fin L.queries → Option (Fin k)) (hx : 1 ≤ x)
    (d : D) (C : Ports (2 * x^40))
    (Q : QIT.Channel (SiteInput (2 * x^40) k) D) (comp : StageComparison G x C Q) :
    let A := SiteInput (2 * x^40) k
    let W := replacementWidth x (Fintype.card D)
    ∀ (M : QIT.Channel A (Fin L.queries → Bool))
      (R : QIT.Channel A (Word W)) (F : Bool → QIT.Channel A (D × Word W))
      (N : QIT.Channel A (Bool × D × Word W)),
      QueryRule C L reps M → WordRule L W M R → Padded d Q R F →
      WithFlags (toss (replacementRate (Fintype.card D))) F N →
    ∀ (Z : Channel) (e : Fin Z.input ≃ A) (f : Fin Z.output ≃ Bool × D × Word W),
      (∀ i j u v, Z.kraus.map (Matrix.single i j 1) u v =
        N.map (Matrix.single (e i) (e j) 1) (f u) (f v)) →
      StageOutput L G reps x (Fintype.card D) Z := by
  intro A W M R F N query word pad flags Z e f unit
  obtain ⟨valid,J,compare⟩ := comp
  refine ⟨C,valid,J,?_⟩
  intro m r h up act nn one uses edges sites upLaw actLaw available
  obtain ⟨P,before⟩ := compare m r h up act nn one uses edges sites upLaw actLaw available
  obtain ⟨g,power⟩ := across_power Z e f N unit m
  obtain ⟨Q',hQ⟩ := across_exists (fun _ : Fin (m+1) => Q)
  obtain ⟨M',hM⟩ := across_exists (fun _ : Fin (m+1) => M)
  obtain ⟨N',hN⟩ := across_exists (fun _ : Fin (m+1) => N)
  let a := groupInput (b := 2 * x^40) r.e
  refine ⟨P,g.trans a.symm,?_⟩
  intro τ ρ E read
  have regroup : ρ.reindex a = (toState τ).reindex g := by
    apply QIT.State.ext
    ext i j
    simp only [ρ, QIT.State.reindex_matrix, Matrix.submatrix_apply,
      Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
  have out := power N' hN τ
  rw [← regroup] at out
  rw [out, before Q' hQ ρ]
  exact replacement_across x hx L d Q M R F N word pad flags Q' M' N' hQ hM hN
    (ρ.reindex a) (jointLaw C E) reps (agrees r.e)
    (query_law C L reps r.e M query M' hM ρ E read)

end Noncomputability
end

/- Noncomputability.RelabelModel -/
section
/-! # Relabeling the finitely many types that occur in a test -/

namespace Noncomputability.PermutationTest.Relations
variable {V W : Type} (R : Relations V) (f : V → W)

/-- Replacement of every label in the lists of short relations. -/
def relabel [DecidableEq W] : Relations W :=
  ⟨R.pairs.image (fun e => (f e.1, f e.2)),
   R.triples.image (fun e => (f e.1, f e.2.1, f e.2.2))⟩

/-- Only labels used in a relation have to round-trip. -/
structure Recovers (g : W → V) : Prop where
  pair : ∀ e ∈ R.pairs, g (f e.1) = e.1 ∧ g (f e.2) = e.2
  triple : ∀ e ∈ R.triples, g (f e.1) = e.1 ∧ g (f e.2.1) = e.2.1 ∧
    g (f e.2.2) = e.2.2

end Noncomputability.PermutationTest.Relations
end



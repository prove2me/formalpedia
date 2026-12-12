-- Prove2me | Definitions.hex_1a.hex_2f.Def_HeilGiraudinValuation
-- name    : HeilGiraudinValuation
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T14:53:59.880953+00:00
-- url     : https://prove2.me/theorems/1a2f2da6-1a62-544b-92bd-a0e5e20a2ab0
-- title:
--   Heilbronn Giraudin module GiraudinValuation
-- statement:
--   Module `GiraudinValuation` of the Giraudin Heilbronn family construction (six-level digit design, lift box division by $r^3$), as part of the Heilbronn family theorem upload. Definitions and proved lemmas from mvp593/math heilbronn-triangle, retargeted to Lean v4.33.1 with minimal drift fixes documented in the branch.
-- source:
--   mvp593/math heilbronn-triangle/Submission/GiraudinValuation.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1 (ite/dite renames, prod_le_prod, isClosed_of_discrete, convert fixes).

import Definitions.hex_32.hex_b5.Def_HeilGiraudinGlobalProbability
import Definitions.hex_47.hex_3f.Def_HeilGiraudinMoment

/-!
Capped valuations of finite families of integer minors.  This provides a
non-circular bridge between the paper's divisibility tail predicates and
natural-number valuation levels, without assuming the target estimate.
-/
namespace Heilbronn.Giraudin

set_option linter.style.haveILetI false

/-- Largest exponent, up to `cap`, for which every member of an integer family
is divisible by the corresponding prime power. -/
noncomputable def integerFamilyDvdDepth {α : Type*} (p cap : ℕ)
    (minor : α → ℤ) : ℕ := by
  classical
  exact Nat.findGreatest (fun k => ∀ a, (p ^ k : ℤ) ∣ minor a) cap

theorem integerFamilyDvdDepth_le {α : Type*} (p cap : ℕ)
    (minor : α → ℤ) : integerFamilyDvdDepth p cap minor ≤ cap := by
  classical
  exact Nat.findGreatest_le cap

theorem integerFamilyDvdDepth_spec {α : Type*} (p cap : ℕ)
    (minor : α → ℤ) :
    ∀ a, (p ^ integerFamilyDvdDepth p cap minor : ℤ) ∣ minor a := by
  classical
  unfold integerFamilyDvdDepth
  have hzero : ∀ a, (p ^ 0 : ℤ) ∣ minor a := by
    intro a
    exact ⟨minor a, by simp⟩
  exact Nat.findGreatest_spec
    (P := fun k => ∀ a, (p ^ k : ℤ) ∣ minor a)
    (m := 0) (n := cap) (Nat.zero_le _) hzero

theorem integerFamilyDvdDepth_tail_iff {α : Type*} (p cap ell : ℕ)
    (minor : α → ℤ) (hell : ell ≤ cap) :
    (∀ a, (p ^ ell : ℤ) ∣ minor a) ↔
      ell ≤ integerFamilyDvdDepth p cap minor := by
  classical
  constructor
  · intro h
    by_contra hle
    have hlt : integerFamilyDvdDepth p cap minor < ell := Nat.lt_of_not_ge hle
    have hnot := Nat.findGreatest_is_greatest (P := fun k =>
      ∀ a, (p ^ k : ℤ) ∣ minor a) hlt hell
    exact hnot h
  · intro h a
    have hdepth := integerFamilyDvdDepth_spec p cap minor a
    have hpow : (p ^ ell : ℤ) ∣
        (p ^ integerFamilyDvdDepth p cap minor : ℤ) := by
      refine ⟨(p : ℤ) ^ (integerFamilyDvdDepth p cap minor - ell), ?_⟩
      calc
        (p : ℤ) ^ integerFamilyDvdDepth p cap minor =
            (p : ℤ) ^ (ell + (integerFamilyDvdDepth p cap minor - ell)) := by
              congr 1
              omega
        _ = (p : ℤ) ^ ell *
            (p : ℤ) ^ (integerFamilyDvdDepth p cap minor - ell) := pow_add _ _ _
    exact dvd_trans hpow hdepth

#print axioms Heilbronn.Giraudin.integerFamilyDvdDepth_tail_iff

/-- All ordered two-by-two minors of a 3-by-3 integer matrix, including the
zero minors from repeated row or column indices. -/
noncomputable def integerMatrixMinorFamily
    (A : Matrix (Fin 3) (Fin 3) ℤ) :
    (Fin 3 × Fin 3 × Fin 3 × Fin 3) → ℤ := fun z =>
  A z.1 z.2.2.1 * A z.2.1 z.2.2.2 - A z.1 z.2.2.2 * A z.2.1 z.2.2.1

/-- Capped common prime-power divisibility depth of the two-by-two minors of
an integer matrix. -/
noncomputable def integerMatrixMinorDepth (p cap : ℕ)
    (A : Matrix (Fin 3) (Fin 3) ℤ) : ℕ :=
  integerFamilyDvdDepth p cap (integerMatrixMinorFamily A)

theorem integerMatrixMinorDepth_tail_iff (p cap ell : ℕ)
    (A : Matrix (Fin 3) (Fin 3) ℤ) (hell : ell ≤ cap) :
    (∀ r s a b, r ≠ s → a ≠ b →
      (p ^ ell : ℤ) ∣ (A r a * A s b - A r b * A s a)) ↔
      ell ≤ integerMatrixMinorDepth p cap A := by
  have hgeneric := integerFamilyDvdDepth_tail_iff p cap ell
    (integerMatrixMinorFamily A) hell
  change (∀ z, (p ^ ell : ℤ) ∣ integerMatrixMinorFamily A z) ↔ _ at hgeneric
  change (∀ r s a b, r ≠ s → a ≠ b →
      (p ^ ell : ℤ) ∣ (A r a * A s b - A r b * A s a)) ↔ _
  rw [integerMatrixMinorDepth]
  constructor
  · intro h
    exact hgeneric.1 (fun z => by
      rcases z with ⟨r, s, a, b⟩
      by_cases hrs : r = s
      · subst s
        have hz : integerMatrixMinorFamily A (r, r, a, b) = 0 := by
          simp [integerMatrixMinorFamily]
          ring
        rw [hz]
        exact dvd_zero _
      by_cases hab : a = b
      · subst b
        have hz : integerMatrixMinorFamily A (r, s, a, a) = 0 := by
          simp [integerMatrixMinorFamily]
        rw [hz]
        exact dvd_zero _
      · simpa [integerMatrixMinorFamily] using h r s a b hrs hab)
  · intro h r s a b hrs hab
    have hall := hgeneric.2 h
    exact hall (r, s, a, b)

#print axioms Heilbronn.Giraudin.integerMatrixMinorDepth_tail_iff

/-- The simultaneous two-prime minor tail is exactly a pair of bounds on the
capped depths. This is the form needed to identify the Giraudin event with the
joint valuation tail (provided each level is within its cap). -/
theorem integerMatrixMinor_joint_tail_iff_depths
    (p q capP capQ k j : ℕ) (A B : Matrix (Fin 3) (Fin 3) ℤ)
    (hk : k ≤ capP) (hj : j ≤ capQ) :
    ((∀ r s a b, r ≠ s → a ≠ b →
        (p ^ k : ℤ) ∣ (A r a * A s b - A r b * A s a)) ∧
      (∀ r s a b, r ≠ s → a ≠ b →
        (q ^ j : ℤ) ∣ (B r a * B s b - B r b * B s a))) ↔
      k ≤ integerMatrixMinorDepth p capP A ∧
      j ≤ integerMatrixMinorDepth q capQ B := by
  rw [integerMatrixMinorDepth_tail_iff p capP k A hk,
    integerMatrixMinorDepth_tail_iff q capQ j B hj]

#print axioms Heilbronn.Giraudin.integerMatrixMinor_joint_tail_iff_depths

/-- The integer evaluation matrix used by the Giraudin sample, before
reducing its entries modulo either prime. -/
noncomputable def giraudinSampleIntegerMatrix {p M : ℕ}
    [Fact p.Prime] (x : Fin 3 → GaloisField p 3) (C : ℤ)
    (u : Fin 3 → Fin 1260 → Fin M) : Matrix (Fin 3) (Fin 3) ℤ :=
  integerDigitEvaluationMatrix 1260 C
    (giraudinSampleDigits x (giraudinJoinFirst (u 0) (fun i t => u i.succ t)))

/-- The actual mixed integer-minor event from `GiraudinGlobalProbability` is
exactly the joint capped-depth tail for the sampled evaluation matrices. This
makes the probability theorem's event a genuine valuation event, rather than
merely a generic divisibility predicate. -/
theorem giraudin_actual_integer_mixed_event_iff_depths
    {p q M K j capP capQ : ℕ} [Fact p.Prime] [Fact q.Prime]
    (x : Fin 3 → GaloisField p 3) (B₂ : ℕ)
    (u : Fin 3 → Fin 1260 → Fin M)
    (hK : K ≤ capP) (hj : j ≤ capQ) :
    giraudinActualIntegerMixedMinorEvent x B₂
        (p := p) (q := q) (M := M) (K := K) (j := j) u ↔
      K ≤ integerMatrixMinorDepth p capP
        (giraudinSampleIntegerMatrix x ((p : ℤ) * B₂) u) ∧
      j ≤ integerMatrixMinorDepth q capQ
        (giraudinSampleIntegerMatrix x ((p : ℤ) * q) u) := by
  simpa [giraudinActualIntegerMixedMinorEvent, giraudinSampleIntegerMatrix] using
    (integerMatrixMinor_joint_tail_iff_depths p q capP capQ K j
      (giraudinSampleIntegerMatrix x ((p : ℤ) * B₂) u)
      (giraudinSampleIntegerMatrix x ((p : ℤ) * q) u) hK hj)

#print axioms Heilbronn.Giraudin.giraudin_actual_integer_mixed_event_iff_depths

/-- A capped source-prime minor-depth tail supplies the local fresh-digit
congruence at every position covered by its exponent. Unlike the existing
full-adaptivity theorem, this bridge only requires `a + 2 ≤ K` at the queried
position, not `K ≥ 1262`. -/
theorem giraudin_source_depth_tail_implies_local_fresh_digit
    {p M K cap : ℕ} [Fact p.Prime]
    (x : Fin 3 → GaloisField p 3) (B₂ : ℤ)
    (first : Fin 1260 → Fin M) (rest : Fin 2 → Fin 1260 → Fin M)
    (pivotInv : ZMod (p ^ K)) (hM : 0 < M) (hKcap : K ≤ cap)
    (hinv : pivotInv * giraudinResidueMatrix (q := p ^ K) x
      ((p : ℤ) * B₂) first rest 0 0 = 1)
    (hdepth : K ≤ integerMatrixMinorDepth p cap
      (integerDigitEvaluationMatrix 1260 ((p : ℤ) * B₂)
        (giraudinSampleDigits x (giraudinJoinFirst first rest))))
    (i : Fin 2) (a : ℕ) (ha : a < 1260) (hscale : a + 2 ≤ K) :
    (∑ u ∈ Finset.range 1260,
      positiveSourceDigits x 2 i.succ u * ((p : ℤ) * B₂) ^ u) +
      (∑ u ∈ Finset.range a,
        (p : ℤ) ^ (u + 1) *
          ((if hu : u < 1260 then rest i ⟨u, hu⟩ else ⟨0, hM⟩).val : ℤ) * B₂ ^ u) +
      (rest i ⟨a, by omega⟩).val * (p : ℤ) ^ (a + 1) * B₂ ^ a ≡
      (((pivotInv * giraudinResidueMatrix (q := p ^ K) x
        ((p : ℤ) * B₂) first (fun _ _ => ⟨0, hM⟩) 2 0) *
        giraudinResidueMatrix (q := p ^ K) x ((p : ℤ) * B₂)
          first (fun _ _ => ⟨0, hM⟩) 0 i.succ).val : ℤ)
      [ZMOD (p : ℤ) ^ (a + 2)] := by
  have hdiv : ∀ r s u v, r ≠ s → u ≠ v →
      (p ^ K : ℤ) ∣
        (integerDigitEvaluationMatrix 1260 ((p : ℤ) * B₂)
          (giraudinSampleDigits x (giraudinJoinFirst first rest)) r u *
         integerDigitEvaluationMatrix 1260 ((p : ℤ) * B₂)
          (giraudinSampleDigits x (giraudinJoinFirst first rest)) s v -
         integerDigitEvaluationMatrix 1260 ((p : ℤ) * B₂)
          (giraudinSampleDigits x (giraudinJoinFirst first rest)) r v *
         integerDigitEvaluationMatrix 1260 ((p : ℤ) * B₂)
          (giraudinSampleDigits x (giraudinJoinFirst first rest)) s u) := by
    intro r s u v hrs huv
    have hminor := integerMatrixMinorDepth_tail_iff p cap K
      (integerDigitEvaluationMatrix 1260 ((p : ℤ) * B₂)
        (giraudinSampleDigits x (giraudinJoinFirst first rest))) hKcap
    have htail := hminor.mpr hdepth r s u v hrs huv
    simpa [giraudinSampleIntegerMatrix] using htail
  have hresidue := giraudin_auxiliary_event_of_minor_dvd
    x ((p : ℤ) * B₂) first rest hdiv
  exact giraudin_actual_minor_event_implies_uniform_fresh_digits
    x B₂ first rest pivotInv hinv hresidue hM i a ha hscale

#print axioms Heilbronn.Giraudin.giraudin_source_depth_tail_implies_local_fresh_digit

set_option maxRecDepth 10000 in
/-- A source-prime depth tail controls the whole initial segment of adaptive
fresh-digit constraints, up to the exponent supplied by the depth. -/
theorem giraudin_source_depth_tail_implies_partial_adaptive
    {p M K cap : ℕ} [Fact p.Prime]
    (x : Fin 3 → GaloisField p 3) (B₂ : ℤ)
    (first : Fin 1260 → Fin M) (rest : Fin 2 → Fin 1260 → Fin M)
    (pivotInv : ZMod (p ^ K)) (hM : 0 < M) (hKcap : K ≤ cap)
    (hinv : pivotInv * giraudinResidueMatrix (q := p ^ K) x
      ((p : ℤ) * B₂) first rest 0 0 = 1)
    (hdepth : K ≤ integerMatrixMinorDepth p cap
      (integerDigitEvaluationMatrix 1260 ((p : ℤ) * B₂)
        (giraudinSampleDigits x (giraudinJoinFirst first rest))))
    (cutoff : ℕ) (hcut : cutoff + 1 ≤ K) :
    let f : Fin 1260 → Fin 2 → Fin M := fun a i => rest i a
    let base : Fin 2 → ℤ := fun i =>
      ∑ u ∈ Finset.range 1260,
        positiveSourceDigits x 2 i.succ u * ((p : ℤ) * B₂) ^ u
    let target : Fin 2 → ℤ := fun i =>
      (((pivotInv * giraudinResidueMatrix (q := p ^ K) x
        ((p : ℤ) * B₂) first (fun _ _ => ⟨0, hM⟩) 2 0) *
        giraudinResidueMatrix (q := p ^ K) x ((p : ℤ) * B₂)
          first (fun _ _ => ⟨0, hM⟩) 0 i.succ).val : ℤ)
    let default : Fin 2 → Fin M := fun _ => ⟨0, hM⟩
    let ok : List (Fin 2 → Fin M) → (Fin 2 → Fin M) → Prop := fun history choice =>
      if history.length < cutoff then
        ∀ i, (base i + adaptiveHistoryWeightedSum (p : ℤ) B₂ history default i) +
          (choice i).val * (p : ℤ) ^ (history.length + 1) * B₂ ^ history.length ≡
            target i [ZMOD (p : ℤ) ^ (history.length + 2)]
      else True
    AdaptiveList ok ((List.ofFn f).reverse) := by
  classical
  let f : Fin 1260 → Fin 2 → Fin M := fun a i => rest i a
  let base : Fin 2 → ℤ := fun i =>
    ∑ u ∈ Finset.range 1260,
      positiveSourceDigits x 2 i.succ u * ((p : ℤ) * B₂) ^ u
  let target : Fin 2 → ℤ := fun i =>
    (((pivotInv * giraudinResidueMatrix (q := p ^ K) x
      ((p : ℤ) * B₂) first (fun _ _ => ⟨0, hM⟩) 2 0) *
      giraudinResidueMatrix (q := p ^ K) x ((p : ℤ) * B₂)
        first (fun _ _ => ⟨0, hM⟩) 0 i.succ).val : ℤ)
  let default : Fin 2 → Fin M := fun _ => ⟨0, hM⟩
  let ok : List (Fin 2 → Fin M) → (Fin 2 → Fin M) → Prop := fun history choice =>
    if history.length < cutoff then
      ∀ i, (base i + adaptiveHistoryWeightedSum (p : ℤ) B₂ history default i) +
        (choice i).val * (p : ℤ) ^ (history.length + 1) * B₂ ^ history.length ≡
          target i [ZMOD (p : ℤ) ^ (history.length + 2)]
    else True
  apply adaptiveList_reverse_ofFn_of_positional ok
  intro a
  by_cases hpos : a.val < cutoff
  · have hscale : a.val + 2 ≤ K := by omega
    have hlen : (adaptivePrefixRev f a).length = a.val := by
      simp [adaptivePrefixRev]
    change ok (adaptivePrefixRev f a) (f a)
    simp only [ok, hlen, hpos]
    intro i
    have hlocal := giraudin_source_depth_tail_implies_local_fresh_digit
      x B₂ first rest pivotInv hM hKcap hinv hdepth i a.val a.isLt hscale
    have hsum := sampled_prefix_sum_eq_range f a i default (p : ℤ) B₂
    rw [← hsum] at hlocal
    rw [adaptivePrefixRev_historyWeightedSum]
    simpa [f, base, target, default] using hlocal
  · have hlen : (adaptivePrefixRev f a).length = a.val := by
      simp [adaptivePrefixRev]
    change ok (adaptivePrefixRev f a) (f a)
    simp [ok, hlen, hpos]

#print axioms Heilbronn.Giraudin.giraudin_source_depth_tail_implies_partial_adaptive

/-- Combine an auxiliary-prefix adaptive condition with a source condition
that is only required up to a finite cutoff. -/
theorem adaptiveList_phase_combine_with_truncated_second {α : Type*}
    (j cutoff : ℕ) (okP okQ : List α → α → Prop) (xs : List α)
    (hP : AdaptiveList (fun history choice =>
      if history.length < cutoff then okP history choice else True) xs)
    (hQ : AdaptiveList okQ xs) :
    AdaptiveList (fun history choice =>
      if history.length < j then okQ history choice
      else if history.length < cutoff then okP history choice else True) xs := by
  exact adaptiveList_phase_combine j
    (fun history choice =>
      if history.length < cutoff then okP history choice else True)
    okQ xs hP hQ

#print axioms Heilbronn.Giraudin.adaptiveList_phase_combine_with_truncated_second

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
/-- A finite-cutoff source adaptive condition can be combined with the
auxiliary-prime prefix condition induced by a reference sample. -/
theorem giraudin_source_partial_with_auxiliary_prefix
    {p q M j cutoff : ℕ} [Fact p.Prime]
    (x : Fin 3 → GaloisField p 3) (labels : Fin 2 → Fin 3)
    (hj : j ≤ 1260) (rest reference : Fin 2 → Fin 1260 → Fin M)
    (hprefix : ∀ i a (ha : a < j),
      rest i ⟨a, Nat.lt_of_lt_of_le ha hj⟩ =
        reference i ⟨a, Nat.lt_of_lt_of_le ha hj⟩)
    (okP : List (Fin 2 → Fin M) → (Fin 2 → Fin M) → Prop)
    (hP : AdaptiveList (fun history choice =>
      if history.length < cutoff then okP history choice else True)
      ((List.ofFn (fun a i => rest i a)).reverse)) :
    let qTarget : List (Fin 2 → Fin M) → Fin 2 → ZMod q := fun history i =>
      if h : history.length < j then
        (p : ZMod q) ^ (history.length + 1) *
          (sourceThirdDigit x (labels i) history.length
            (reference i ⟨history.length,
              Nat.lt_of_lt_of_le h hj⟩) : ZMod q)
      else 0
    let okQ : List (Fin 2 → Fin M) → (Fin 2 → Fin M) → Prop := fun history choice =>
      if history.length < j then
        ∀ i, (p : ZMod q) ^ (history.length + 1) *
          (sourceThirdDigit x (labels i) history.length (choice i) : ZMod q) =
            qTarget history i
      else True
    AdaptiveList (fun history choice =>
      if history.length < j then okQ history choice
      else if history.length < cutoff then okP history choice else True)
      ((List.ofFn (fun a i => rest i a)).reverse) := by
  let f : Fin 1260 → Fin 2 → Fin M := fun a i => rest i a
  let qTarget : List (Fin 2 → Fin M) → Fin 2 → ZMod q := fun history i =>
    if h : history.length < j then
      (p : ZMod q) ^ (history.length + 1) *
        (sourceThirdDigit x (labels i) history.length
          (reference i ⟨history.length, Nat.lt_of_lt_of_le h hj⟩) : ZMod q)
    else 0
  let okQ : List (Fin 2 → Fin M) → (Fin 2 → Fin M) → Prop := fun history choice =>
    if history.length < j then
      ∀ i, (p : ZMod q) ^ (history.length + 1) *
        (sourceThirdDigit x (labels i) history.length (choice i) : ZMod q) =
          qTarget history i
    else True
  have hQ := sourceThirdDigit_fixed_prefix_implies_auxiliary_adaptive
    (p := p) (q := q) x labels hj rest reference hprefix
  change AdaptiveList okQ ((List.ofFn f).reverse) at hQ
  change AdaptiveList (fun history choice =>
    if history.length < cutoff then okP history choice else True)
    ((List.ofFn f).reverse) at hP
  change AdaptiveList (fun history choice =>
    if history.length < j then okQ history choice
    else if history.length < cutoff then okP history choice else True)
    ((List.ofFn f).reverse)
  exact adaptiveList_phase_combine_with_truncated_second j cutoff okP okQ
    ((List.ofFn f).reverse) hP hQ

#print axioms Heilbronn.Giraudin.giraudin_source_partial_with_auxiliary_prefix

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
/-- A source minor-depth tail and an auxiliary reference prefix jointly imply
both adaptive phases, with the source phase limited to the exponent's valid
range. -/
theorem giraudin_source_depth_and_auxiliary_prefix_adaptive
    {p q M K cap cutoff j : ℕ} [Fact p.Prime]
    (x : Fin 3 → GaloisField p 3) (B₂ : ℤ)
    (first : Fin 1260 → Fin M) (rest reference : Fin 2 → Fin 1260 → Fin M)
    (pivotInv : ZMod (p ^ K)) (hM : 0 < M) (hKcap : K ≤ cap)
    (hinv : pivotInv * giraudinResidueMatrix (q := p ^ K) x
      ((p : ℤ) * B₂) first rest 0 0 = 1)
    (hdepth : K ≤ integerMatrixMinorDepth p cap
      (integerDigitEvaluationMatrix 1260 ((p : ℤ) * B₂)
        (giraudinSampleDigits x (giraudinJoinFirst first rest))))
    (hcut : cutoff + 1 ≤ K) (hj : j ≤ 1260)
    (hprefix : ∀ i a (ha : a < j),
      rest i ⟨a, Nat.lt_of_lt_of_le ha hj⟩ =
        reference i ⟨a, Nat.lt_of_lt_of_le ha hj⟩) :
    let f : Fin 1260 → Fin 2 → Fin M := fun a i => rest i a
    let base : Fin 2 → ℤ := fun i =>
      ∑ u ∈ Finset.range 1260,
        positiveSourceDigits x 2 i.succ u * ((p : ℤ) * B₂) ^ u
    let target : Fin 2 → ℤ := fun i =>
      (((pivotInv * giraudinResidueMatrix (q := p ^ K) x
        ((p : ℤ) * B₂) first (fun _ _ => ⟨0, hM⟩) 2 0) *
        giraudinResidueMatrix (q := p ^ K) x ((p : ℤ) * B₂)
          first (fun _ _ => ⟨0, hM⟩) 0 i.succ).val : ℤ)
    let default : Fin 2 → Fin M := fun _ => ⟨0, hM⟩
    let okP : List (Fin 2 → Fin M) → (Fin 2 → Fin M) → Prop := fun history choice =>
      ∀ i, (base i + adaptiveHistoryWeightedSum (p : ℤ) B₂ history default i) +
        (choice i).val * (p : ℤ) ^ (history.length + 1) * B₂ ^ history.length ≡
          target i [ZMOD (p : ℤ) ^ (history.length + 2)]
    let qTarget : List (Fin 2 → Fin M) → Fin 2 → ZMod q := fun history i =>
      if h : history.length < j then
        (p : ZMod q) ^ (history.length + 1) *
          (sourceThirdDigit x i.succ history.length
            (reference i ⟨history.length, Nat.lt_of_lt_of_le h hj⟩) : ZMod q)
      else 0
    let okQ : List (Fin 2 → Fin M) → (Fin 2 → Fin M) → Prop := fun history choice =>
      if history.length < j then
        ∀ i, (p : ZMod q) ^ (history.length + 1) *
          (sourceThirdDigit x i.succ history.length (choice i) : ZMod q) = qTarget history i
      else True
    AdaptiveList (fun history choice =>
      if history.length < j then okQ history choice
      else if history.length < cutoff then okP history choice else True)
      ((List.ofFn f).reverse) := by
  let f : Fin 1260 → Fin 2 → Fin M := fun a i => rest i a
  let base : Fin 2 → ℤ := fun i =>
    ∑ u ∈ Finset.range 1260,
      positiveSourceDigits x 2 i.succ u * ((p : ℤ) * B₂) ^ u
  let target : Fin 2 → ℤ := fun i =>
    (((pivotInv * giraudinResidueMatrix (q := p ^ K) x
      ((p : ℤ) * B₂) first (fun _ _ => ⟨0, hM⟩) 2 0) *
      giraudinResidueMatrix (q := p ^ K) x ((p : ℤ) * B₂)
        first (fun _ _ => ⟨0, hM⟩) 0 i.succ).val : ℤ)
  let default : Fin 2 → Fin M := fun _ => ⟨0, hM⟩
  let okP : List (Fin 2 → Fin M) → (Fin 2 → Fin M) → Prop := fun history choice =>
    ∀ i, (base i + adaptiveHistoryWeightedSum (p : ℤ) B₂ history default i) +
      (choice i).val * (p : ℤ) ^ (history.length + 1) * B₂ ^ history.length ≡
        target i [ZMOD (p : ℤ) ^ (history.length + 2)]
  have hP := giraudin_source_depth_tail_implies_partial_adaptive
    x B₂ first rest pivotInv hM hKcap hinv hdepth cutoff hcut
  change AdaptiveList (fun history choice =>
    if history.length < cutoff then okP history choice else True)
    ((List.ofFn f).reverse) at hP
  exact giraudin_source_partial_with_auxiliary_prefix
    x Fin.succ hj rest reference hprefix okP hP

#print axioms Heilbronn.Giraudin.giraudin_source_depth_and_auxiliary_prefix_adaptive

set_option maxRecDepth 10000 in
/-- An auxiliary-prime capped minor-depth tail is the concrete residue
all-minors event used by the prefix rigidity lemma. -/
theorem giraudin_auxiliary_depth_tail_implies_event
    {p q M j cap : ℕ} [Fact p.Prime] [Fact q.Prime]
    (x : Fin 3 → GaloisField p 3) (first : Fin 1260 → Fin M)
    (rest : Fin 2 → Fin 1260 → Fin M) (hjcap : j ≤ cap)
    (hdepth : j ≤ integerMatrixMinorDepth q cap
      (integerDigitEvaluationMatrix 1260 ((p : ℤ) * q)
        (giraudinSampleDigits x (giraudinJoinFirst first rest)))) :
    giraudinAuxiliaryMinorEvent (p := p) (q := q) (M := M) (j := j)
      x first rest := by
  have htail := (integerMatrixMinorDepth_tail_iff q cap j
    (integerDigitEvaluationMatrix 1260 ((p : ℤ) * q)
      (giraudinSampleDigits x (giraudinJoinFirst first rest))) hjcap).2 hdepth
  exact giraudin_auxiliary_event_of_minor_dvd x ((p : ℤ) * q) first rest
    (by
      intro r s u v hrs huv
      simpa using htail r s u v hrs huv)

#print axioms Heilbronn.Giraudin.giraudin_auxiliary_depth_tail_implies_event

set_option maxRecDepth 10000 in
/-- Two auxiliary depth-tail samples sharing a first column agree on the
prefix needed to fix the adaptive q-phase. -/
theorem giraudin_auxiliary_depths_same_prefix
    {p q M j cap : ℕ} [Fact p.Prime] [Fact q.Prime]
    (x : Fin 3 → GaloisField p 3) (first : Fin 1260 → Fin M)
    (hM : 0 < M) (hwidth : p * M < q) (hj : j ≤ 1260)
    (pivotInv : ZMod (q ^ j))
    (hinv : pivotInv * giraudinResidueMatrix (q := q ^ j) x
      ((p : ℤ) * (q : ℤ)) first (fun _ _ => ⟨0, hM⟩) 0 0 = 1)
    (rest reference : Fin 2 → Fin 1260 → Fin M) (hjcap : j ≤ cap)
    (hdepthRest : j ≤ integerMatrixMinorDepth q cap
      (integerDigitEvaluationMatrix 1260 ((p : ℤ) * q)
        (giraudinSampleDigits x (giraudinJoinFirst first rest))))
    (hdepthReference : j ≤ integerMatrixMinorDepth q cap
      (integerDigitEvaluationMatrix 1260 ((p : ℤ) * q)
        (giraudinSampleDigits x (giraudinJoinFirst first reference)))) :
    ∀ i : Fin 2, ∀ v : Fin j,
      rest i ⟨v.val, by omega⟩ = reference i ⟨v.val, by omega⟩ := by
  have hrest := giraudin_auxiliary_depth_tail_implies_event
    x first rest hjcap hdepthRest
  have href := giraudin_auxiliary_depth_tail_implies_event
    x first reference hjcap hdepthReference
  exact giraudin_auxiliary_minor_event_same_prefix x first hM hwidth hj
    pivotInv hinv rest reference hrest href

#print axioms Heilbronn.Giraudin.giraudin_auxiliary_depths_same_prefix

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
/-- The joint capped-depth tails yield the source and auxiliary adaptive
phases on a fixed first-column fiber, provided the reference sample is also
in the auxiliary tail. -/
theorem giraudin_joint_depths_imply_adaptive
    {p q M K capP j capQ cutoff : ℕ} [Fact p.Prime] [Fact q.Prime]
    (x : Fin 3 → GaloisField p 3) (B₂ : ℤ)
    (first : Fin 1260 → Fin M) (rest reference : Fin 2 → Fin 1260 → Fin M)
    (hM : 0 < M) (hwidth : p * M < q) (hj : j ≤ 1260)
    (pivotInvP : ZMod (p ^ K))
    (hinvP : pivotInvP * giraudinResidueMatrix (q := p ^ K) x
      ((p : ℤ) * B₂) first rest 0 0 = 1)
    (hKcap : K ≤ capP)
    (hdepthP : K ≤ integerMatrixMinorDepth p capP
      (integerDigitEvaluationMatrix 1260 ((p : ℤ) * B₂)
        (giraudinSampleDigits x (giraudinJoinFirst first rest))))
    (pivotInvQ : ZMod (q ^ j))
    (hinvQ : pivotInvQ * giraudinResidueMatrix (q := q ^ j) x
      ((p : ℤ) * (q : ℤ)) first (fun _ _ => ⟨0, hM⟩) 0 0 = 1)
    (hjcap : j ≤ capQ)
    (hdepthQ : j ≤ integerMatrixMinorDepth q capQ
      (integerDigitEvaluationMatrix 1260 ((p : ℤ) * q)
        (giraudinSampleDigits x (giraudinJoinFirst first rest))))
    (hdepthQref : j ≤ integerMatrixMinorDepth q capQ
      (integerDigitEvaluationMatrix 1260 ((p : ℤ) * q)
        (giraudinSampleDigits x (giraudinJoinFirst first reference))))
    (hcut : cutoff + 1 ≤ K) :
    let f : Fin 1260 → Fin 2 → Fin M := fun a i => rest i a
    let base : Fin 2 → ℤ := fun i =>
      ∑ u ∈ Finset.range 1260,
        positiveSourceDigits x 2 i.succ u * ((p : ℤ) * B₂) ^ u
    let target : Fin 2 → ℤ := fun i =>
      (((pivotInvP * giraudinResidueMatrix (q := p ^ K) x
        ((p : ℤ) * B₂) first (fun _ _ => ⟨0, hM⟩) 2 0) *
        giraudinResidueMatrix (q := p ^ K) x ((p : ℤ) * B₂)
          first (fun _ _ => ⟨0, hM⟩) 0 i.succ).val : ℤ)
    let default : Fin 2 → Fin M := fun _ => ⟨0, hM⟩
    let okP : List (Fin 2 → Fin M) → (Fin 2 → Fin M) → Prop := fun history choice =>
      ∀ i, (base i + adaptiveHistoryWeightedSum (p : ℤ) B₂ history default i) +
        (choice i).val * (p : ℤ) ^ (history.length + 1) * B₂ ^ history.length ≡
          target i [ZMOD (p : ℤ) ^ (history.length + 2)]
    let qTarget : List (Fin 2 → Fin M) → Fin 2 → ZMod q := fun history i =>
      if h : history.length < j then
        (p : ZMod q) ^ (history.length + 1) *
          (sourceThirdDigit x i.succ history.length
            (reference i ⟨history.length, Nat.lt_of_lt_of_le h hj⟩) : ZMod q)
      else 0
    let okQ : List (Fin 2 → Fin M) → (Fin 2 → Fin M) → Prop := fun history choice =>
      if history.length < j then
        ∀ i, (p : ZMod q) ^ (history.length + 1) *
          (sourceThirdDigit x i.succ history.length (choice i) : ZMod q) = qTarget history i
      else True
    AdaptiveList (fun history choice =>
      if history.length < j then okQ history choice
      else if history.length < cutoff then okP history choice else True)
      ((List.ofFn f).reverse) := by
  have hprefix := giraudin_auxiliary_depths_same_prefix x first hM hwidth hj
    pivotInvQ hinvQ rest reference hjcap hdepthQ hdepthQref
  have hprefix' : ∀ i a (ha : a < j),
      rest i ⟨a, Nat.lt_of_lt_of_le ha hj⟩ =
        reference i ⟨a, Nat.lt_of_lt_of_le ha hj⟩ := by
    intro i a ha
    exact hprefix i ⟨a, ha⟩
  have hsource := giraudin_source_depth_and_auxiliary_prefix_adaptive
    (p := p) (q := q) x B₂ first rest reference pivotInvP hM hKcap hinvP
    hdepthP hcut hj hprefix'
  exact hsource

#print axioms Heilbronn.Giraudin.giraudin_joint_depths_imply_adaptive

/-- The adaptive encoding predicate attached to simultaneous actual
prime-power minor-depth tails on a fixed first-column fiber. -/
def giraudinJointDepthAdaptiveCondition
    {p q M K j cutoff : ℕ} [Fact p.Prime]
    (x : Fin 3 → GaloisField p 3) (B₂ : ℤ)
    (first : Fin 1260 → Fin M) (pivotInvP : ZMod (p ^ K))
    (hM : 0 < M) (hj : j ≤ 1260)
    (reference : Fin 2 → Fin 1260 → Fin M)
    (f : Fin 1260 → Fin 2 → Fin M) : Prop :=
  let base : Fin 2 → ℤ := fun i =>
    ∑ u ∈ Finset.range 1260,
      positiveSourceDigits x 2 i.succ u * ((p : ℤ) * B₂) ^ u
  let target : Fin 2 → ℤ := fun i =>
    (((pivotInvP * giraudinResidueMatrix (q := p ^ K) x
      ((p : ℤ) * B₂) first (fun _ _ => ⟨0, hM⟩) 2 0) *
      giraudinResidueMatrix (q := p ^ K) x ((p : ℤ) * B₂)
        first (fun _ _ => ⟨0, hM⟩) 0 i.succ).val : ℤ)
  let default : Fin 2 → Fin M := fun _ => ⟨0, hM⟩
  let qTarget : List (Fin 2 → Fin M) → Fin 2 → ZMod q := fun history i =>
    if h : history.length < j then
      (p : ZMod q) ^ (history.length + 1) *
        (sourceThirdDigit x i.succ history.length
          (reference i ⟨history.length, Nat.lt_of_lt_of_le h hj⟩) : ZMod q)
    else 0
  let okP : List (Fin 2 → Fin M) → (Fin 2 → Fin M) → Prop := fun history choice =>
    ∀ i, (base i + adaptiveHistoryWeightedSum (p : ℤ) B₂ history default i) +
      (choice i).val * (p : ℤ) ^ (history.length + 1) * B₂ ^ history.length ≡
        target i [ZMOD (p : ℤ) ^ (history.length + 2)]
  let okQ : List (Fin 2 → Fin M) → (Fin 2 → Fin M) → Prop := fun history choice =>
    if history.length < j then
      ∀ i, (p : ZMod q) ^ (history.length + 1) *
        (sourceThirdDigit x i.succ history.length (choice i) : ZMod q) = qTarget history i
    else True
  AdaptiveList (fun history choice =>
    if history.length < j then okQ history choice
    else if history.length < cutoff then okP history choice else True)
    ((List.ofFn f).reverse)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
/-- The capped joint-depth event on a nonempty fixed-first-column fiber
injects into the adaptive encoding family through the source cutoff. -/
theorem giraudin_joint_depth_fiber_card_le
    {p q M K capP capQ j ell : ℕ} [Fact p.Prime] [Fact q.Prime]
    (x : Fin 3 → GaloisField p 3) (B₂ : ℕ)
    (first : Fin 1260 → Fin M) (hM : 0 < M)
    (pivotInvP : ZMod (p ^ K))
    (hinvP₀ : pivotInvP * giraudinResidueMatrix (q := p ^ K) x
      ((p : ℤ) * B₂) first (fun _ _ => ⟨0, hM⟩) 0 0 = 1)
    (pivotInvQ : ZMod (q ^ j))
    (hinvQ : pivotInvQ * giraudinResidueMatrix (q := q ^ j) x
      ((p : ℤ) * (q : ℤ)) first (fun _ _ => ⟨0, hM⟩) 0 0 = 1)
    (hwidth : p * M < q) (hj : j ≤ 1260) (hKcap : K ≤ capP)
    (hjcap : j ≤ capQ) (hcut : j + ell + 1 ≤ K)
    (hne : ∃ rest,
      K ≤ integerMatrixMinorDepth p capP
        (integerDigitEvaluationMatrix 1260 ((p : ℤ) * B₂)
          (giraudinSampleDigits x (giraudinJoinFirst first rest))) ∧
      j ≤ integerMatrixMinorDepth q capQ
        (integerDigitEvaluationMatrix 1260 ((p : ℤ) * q)
          (giraudinSampleDigits x (giraudinJoinFirst first rest)))) :
    let Event : (Fin 2 → Fin 1260 → Fin M) → Prop := fun rest =>
      K ≤ integerMatrixMinorDepth p capP
        (integerDigitEvaluationMatrix 1260 ((p : ℤ) * B₂)
          (giraudinSampleDigits x (giraudinJoinFirst first rest))) ∧
      j ≤ integerMatrixMinorDepth q capQ
        (integerDigitEvaluationMatrix 1260 ((p : ℤ) * q)
          (giraudinSampleDigits x (giraudinJoinFirst first rest)))
    letI : DecidablePred Event := Classical.decPred _
    letI : DecidableRel (fun reference f =>
      giraudinJointDepthAdaptiveCondition (p := p) (q := q)
        (M := M) (K := K) (j := j) (cutoff := j + ell)
        x (B₂ : ℤ) first pivotInvP hM hj reference f) :=
      fun reference f => Classical.propDecidable
        (giraudinJointDepthAdaptiveCondition (p := p) (q := q)
          (M := M) (K := K) (j := j) (cutoff := j + ell)
          x (B₂ : ℤ) first pivotInvP hM hj reference f)
    ∃ reference, Fintype.card {rest // Event rest} ≤
      Fintype.card {f : Fin 1260 → Fin 2 → Fin M //
        giraudinJointDepthAdaptiveCondition (p := p) (q := q)
          (M := M) (K := K) (j := j) (cutoff := j + ell)
          x (B₂ : ℤ) first pivotInvP hM hj reference f} := by
  classical
  let Event : (Fin 2 → Fin 1260 → Fin M) → Prop := fun rest =>
    K ≤ integerMatrixMinorDepth p capP
      (integerDigitEvaluationMatrix 1260 ((p : ℤ) * B₂)
        (giraudinSampleDigits x (giraudinJoinFirst first rest))) ∧
    j ≤ integerMatrixMinorDepth q capQ
      (integerDigitEvaluationMatrix 1260 ((p : ℤ) * q)
        (giraudinSampleDigits x (giraudinJoinFirst first rest)))
  let admissible : (Fin 2 → Fin 1260 → Fin M) →
      (Fin 1260 → Fin 2 → Fin M) → Prop := fun reference f =>
    giraudinJointDepthAdaptiveCondition (p := p) (q := q)
      (M := M) (K := K) (j := j) (cutoff := j + ell)
      x (B₂ : ℤ) first pivotInvP hM hj reference f
  letI : DecidablePred Event := Classical.decPred _
  letI : DecidableRel (fun reference f => admissible reference f) :=
    fun reference f => Classical.propDecidable (admissible reference f)
  let encode : (Fin 2 → Fin 1260 → Fin M) → (Fin 1260 → Fin 2 → Fin M) :=
    fun rest a i => rest i a
  have hencode : Function.Injective encode := by
    intro rest₁ rest₂ heq
    funext i a
    exact congrFun (congrFun heq a) i
  apply subtype_card_le_of_nonempty_event_reference Event admissible
    encode hencode ?_ ?_
  · exact hne
  · intro reference href rest hevent
    obtain ⟨hdepthP, hdepthQ⟩ := hevent
    obtain ⟨_, hdepthQref⟩ := href
    have hinvP : pivotInvP * giraudinResidueMatrix (q := p ^ K) x
        ((p : ℤ) * B₂) first rest 0 0 = 1 := by
      rw [giraudin_pivot_entry_independent_rest x ((p : ℤ) * B₂)
        first rest (fun _ _ => ⟨0, hM⟩)]
      exact hinvP₀
    have hresult := giraudin_joint_depths_imply_adaptive
      (p := p) (q := q) (M := M) (K := K) (capP := capP)
      (j := j) (capQ := capQ) (cutoff := j + ell)
      x (B₂ : ℤ) first rest reference hM hwidth hj pivotInvP hinvP
      hKcap hdepthP pivotInvQ hinvQ hjcap hdepthQ hdepthQref (by omega)
    change admissible reference (encode rest)
    exact hresult

#print axioms Heilbronn.Giraudin.giraudin_joint_depth_fiber_card_le

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
/-- Joint integer minor-depth tails imply the concrete source and auxiliary
all-minors residue events used by the existing fixed-fiber estimate. -/
theorem giraudin_joint_depths_imply_residue_events
    {p q M K j capP capQ : ℕ} [Fact p.Prime] [Fact q.Prime]
    (x : Fin 3 → GaloisField p 3) (B₂ : ℕ)
    (first : Fin 1260 → Fin M) (rest : Fin 2 → Fin 1260 → Fin M)
    (hKcap : K ≤ capP) (hjcap : j ≤ capQ)
    (hdepthP : K ≤ integerMatrixMinorDepth p capP
      (integerDigitEvaluationMatrix 1260 ((p : ℤ) * B₂)
        (giraudinSampleDigits x (giraudinJoinFirst first rest))))
    (hdepthQ : j ≤ integerMatrixMinorDepth q capQ
      (integerDigitEvaluationMatrix 1260 ((p : ℤ) * q)
        (giraudinSampleDigits x (giraudinJoinFirst first rest)))) :
    giraudinSourceMinorEvent (p := p) (M := M) (K := K) x
      (B₂ : ℤ) first rest ∧
    giraudinAuxiliaryMinorEvent (p := p) (q := q) (M := M) (j := j)
      x first rest := by
  have hP := (integerMatrixMinorDepth_tail_iff p capP K _ hKcap).mpr hdepthP
  have hQ := (integerMatrixMinorDepth_tail_iff q capQ j _ hjcap).mpr hdepthQ
  constructor
  · simpa [giraudinSourceMinorEvent] using
      (giraudin_auxiliary_event_of_minor_dvd (q := p ^ K) x
        ((p : ℤ) * B₂) first rest hP)
  · exact giraudin_auxiliary_event_of_minor_dvd (q := q ^ j) x
      ((p : ℤ) * q) first rest hQ

#print axioms Heilbronn.Giraudin.giraudin_joint_depths_imply_residue_events

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
/-- The concrete source and auxiliary residue events are exactly the joint
integer minor-depth tails, not just consequences of them. -/
theorem giraudin_residue_events_imply_joint_depths
    {p q M K j capP capQ : ℕ} [Fact p.Prime] [Fact q.Prime]
    (x : Fin 3 → GaloisField p 3) (B₂ : ℕ)
    (first : Fin 1260 → Fin M) (rest : Fin 2 → Fin 1260 → Fin M)
    (hKcap : K ≤ capP) (hjcap : j ≤ capQ)
    (hsource : giraudinSourceMinorEvent (p := p) (M := M) (K := K) x
      (B₂ : ℤ) first rest)
    (haux : giraudinAuxiliaryMinorEvent (p := p) (q := q) (M := M) (j := j)
      x first rest) :
    K ≤ integerMatrixMinorDepth p capP
      (integerDigitEvaluationMatrix 1260 ((p : ℤ) * B₂)
        (giraudinSampleDigits x (giraudinJoinFirst first rest))) ∧
    j ≤ integerMatrixMinorDepth q capQ
      (integerDigitEvaluationMatrix 1260 ((p : ℤ) * q)
        (giraudinSampleDigits x (giraudinJoinFirst first rest))) := by
  have hP := giraudin_auxiliary_event_minor_dvd (q := p ^ K) x
    ((p : ℤ) * B₂) first rest hsource
  have hQ := giraudin_auxiliary_event_minor_dvd (q := q ^ j) x
    ((p : ℤ) * q) first rest haux
  exact ⟨(integerMatrixMinorDepth_tail_iff p capP K _ hKcap).mp hP,
    (integerMatrixMinorDepth_tail_iff q capQ j _ hjcap).mp hQ⟩

#print axioms Heilbronn.Giraudin.giraudin_residue_events_imply_joint_depths

/-- The fixed-fiber residue event and its capped integer-depth formulation
have the same outcomes whenever both caps include their requested levels. -/
theorem giraudin_residue_events_iff_joint_depths
    {p q M K j capP capQ : ℕ} [Fact p.Prime] [Fact q.Prime]
    (x : Fin 3 → GaloisField p 3) (B₂ : ℕ)
    (first : Fin 1260 → Fin M) (rest : Fin 2 → Fin 1260 → Fin M)
    (hKcap : K ≤ capP) (hjcap : j ≤ capQ) :
    (giraudinSourceMinorEvent (p := p) (M := M) (K := K) x
        (B₂ : ℤ) first rest ∧
      giraudinAuxiliaryMinorEvent (p := p) (q := q) (M := M) (j := j)
        x first rest) ↔
    (K ≤ integerMatrixMinorDepth p capP
        (integerDigitEvaluationMatrix 1260 ((p : ℤ) * B₂)
          (giraudinSampleDigits x (giraudinJoinFirst first rest))) ∧
      j ≤ integerMatrixMinorDepth q capQ
        (integerDigitEvaluationMatrix 1260 ((p : ℤ) * q)
          (giraudinSampleDigits x (giraudinJoinFirst first rest)))) := by
  constructor
  · rintro ⟨hP, hQ⟩
    exact giraudin_residue_events_imply_joint_depths x B₂ first rest
      hKcap hjcap hP hQ
  · rintro ⟨hP, hQ⟩
    exact giraudin_joint_depths_imply_residue_events x B₂ first rest
      hKcap hjcap hP hQ

#print axioms Heilbronn.Giraudin.giraudin_residue_events_iff_joint_depths

/-- The exact event equivalence transports finite counts on a fixed
first-column fiber without changing the sample space. -/
theorem giraudin_residue_depth_fiber_card_eq
    {p q M K j capP capQ : ℕ} [Fact p.Prime] [Fact q.Prime]
    (x : Fin 3 → GaloisField p 3) (B₂ : ℕ)
    (first : Fin 1260 → Fin M) (hKcap : K ≤ capP) (hjcap : j ≤ capQ) :
    let ResidueEvent : (Fin 2 → Fin 1260 → Fin M) → Prop := fun rest =>
      giraudinSourceMinorEvent (p := p) (M := M) (K := K) x
        (B₂ : ℤ) first rest ∧
      giraudinAuxiliaryMinorEvent (p := p) (q := q) (M := M) (j := j)
        x first rest
    let DepthEvent : (Fin 2 → Fin 1260 → Fin M) → Prop := fun rest =>
      K ≤ integerMatrixMinorDepth p capP
        (integerDigitEvaluationMatrix 1260 ((p : ℤ) * B₂)
          (giraudinSampleDigits x (giraudinJoinFirst first rest))) ∧
      j ≤ integerMatrixMinorDepth q capQ
        (integerDigitEvaluationMatrix 1260 ((p : ℤ) * q)
          (giraudinSampleDigits x (giraudinJoinFirst first rest)))
    letI : DecidablePred ResidueEvent := Classical.decPred _
    letI : DecidablePred DepthEvent := Classical.decPred _
    Fintype.card {rest // ResidueEvent rest} =
      Fintype.card {rest // DepthEvent rest} := by
  classical
  let ResidueEvent : (Fin 2 → Fin 1260 → Fin M) → Prop := fun rest =>
    giraudinSourceMinorEvent (p := p) (M := M) (K := K) x
      (B₂ : ℤ) first rest ∧
    giraudinAuxiliaryMinorEvent (p := p) (q := q) (M := M) (j := j)
      x first rest
  let DepthEvent : (Fin 2 → Fin 1260 → Fin M) → Prop := fun rest =>
    K ≤ integerMatrixMinorDepth p capP
      (integerDigitEvaluationMatrix 1260 ((p : ℤ) * B₂)
        (giraudinSampleDigits x (giraudinJoinFirst first rest))) ∧
    j ≤ integerMatrixMinorDepth q capQ
      (integerDigitEvaluationMatrix 1260 ((p : ℤ) * q)
        (giraudinSampleDigits x (giraudinJoinFirst first rest)))
  letI : DecidablePred ResidueEvent := Classical.decPred _
  letI : DecidablePred DepthEvent := Classical.decPred _
  have hevent : ∀ rest, ResidueEvent rest ↔ DepthEvent rest := by
    intro rest
    exact giraudin_residue_events_iff_joint_depths x B₂ first rest hKcap hjcap
  exact Fintype.card_congr
    (Equiv.subtypeEquiv (Equiv.refl _) fun rest => by
      change ResidueEvent rest ↔ DepthEvent rest
      exact hevent rest)

#print axioms Heilbronn.Giraudin.giraudin_residue_depth_fiber_card_eq

/-- Restate the established nonzero-first fixed-fiber estimate directly on
capped integer-depth events, using their exact residue-event equivalence. -/
theorem giraudin_depth_fiber_probability_le_of_nonzero_first
    {p q M K j ell capP capQ : ℕ} [Fact p.Prime] [Fact q.Prime]
    (x : Fin 3 → GaloisField p 3) (B₂ : ℕ)
    (first : Fin 1260 → Fin M) (hM : 0 < M) (hx : x 0 ≠ 0)
    (hwidth : p * M < q) (hjpos : 0 < j) (hphase : j + ell ≤ 1260)
    (hKlarge : 1262 ≤ K) (hdiv : p ∣ M) (hB : ¬ p ∣ B₂)
    (hKcap : K ≤ capP) (hjcap : j ≤ capQ) :
    let DepthEvent : (Fin 2 → Fin 1260 → Fin M) → Prop := fun rest =>
      K ≤ integerMatrixMinorDepth p capP
        (integerDigitEvaluationMatrix 1260 ((p : ℤ) * B₂)
          (giraudinSampleDigits x (giraudinJoinFirst first rest))) ∧
      j ≤ integerMatrixMinorDepth q capQ
        (integerDigitEvaluationMatrix 1260 ((p : ℤ) * q)
          (giraudinSampleDigits x (giraudinJoinFirst first rest)))
    letI : DecidablePred DepthEvent := Classical.decPred _
    (@Fintype.card {rest // DepthEvent rest}
      (@Subtype.fintype _ DepthEvent (Classical.decPred _) inferInstance) : ℚ) /
      (M : ℚ) ^ 2520 ≤
        (1 / (M : ℚ)) ^ (2 * j) * (1 / (p : ℚ)) ^ (2 * ell) := by
  classical
  let DepthEvent : (Fin 2 → Fin 1260 → Fin M) → Prop := fun rest =>
    K ≤ integerMatrixMinorDepth p capP
        (integerDigitEvaluationMatrix 1260 ((p : ℤ) * B₂)
          (giraudinSampleDigits x (giraudinJoinFirst first rest))) ∧
      j ≤ integerMatrixMinorDepth q capQ
        (integerDigitEvaluationMatrix 1260 ((p : ℤ) * q)
          (giraudinSampleDigits x (giraudinJoinFirst first rest)))
  letI : DecidablePred DepthEvent := Classical.decPred _
  have hcard := giraudin_residue_depth_fiber_card_eq
    (p := p) (q := q) (M := M) (K := K) (j := j)
    (capP := capP) (capQ := capQ) x B₂ first hKcap hjcap
  have hprob := giraudin_actual_mixed_fiber_probability_le_of_nonzero_first
    (p := p) (q := q) (M := M) (K := K) (j := j) (ell := ell)
    x first hM hx hwidth hjpos hphase hKlarge hdiv hB
  change (@Fintype.card {rest // DepthEvent rest}
      (@Subtype.fintype _ DepthEvent (Classical.decPred _) inferInstance) : ℚ) /
      (M : ℚ) ^ 2520 ≤ _
  rw [← hcard]
  exact hprob

#print axioms Heilbronn.Giraudin.giraudin_depth_fiber_probability_le_of_nonzero_first

/-- The checked global mixed probability estimate, expressed directly as a
tail bound for the sampled matrices' capped prime-power depths. This is the
strong source-prime tail currently available from the lift argument. -/
theorem giraudin_actual_mixed_depth_probability_le_of_nonzero_first
    {p q M K j ell B₂ capP capQ : ℕ} [Fact p.Prime] [Fact q.Prime]
    (x : Fin 3 → GaloisField p 3) (hM : 0 < M) (hx : x 0 ≠ 0)
    (hwidth : p * M < q) (hjpos : 0 < j) (hphase : j + ell ≤ 1260)
    (hKlarge : 1262 ≤ K) (hdiv : p ∣ M) (hB : ¬ p ∣ B₂)
    (hKcap : K ≤ capP) (hjcap : j ≤ capQ) :
    let Event : (Fin 3 → Fin 1260 → Fin M) → Prop := fun u =>
      K ≤ integerMatrixMinorDepth p capP
        (giraudinSampleIntegerMatrix x ((p : ℤ) * B₂) u) ∧
      j ≤ integerMatrixMinorDepth q capQ
        (giraudinSampleIntegerMatrix x ((p : ℤ) * q) u)
    letI : DecidablePred Event := Classical.decPred _
    (Fintype.card {u // Event u} : ℚ) / (M : ℚ)^3780 ≤
      (1 / (M : ℚ))^(2 * j) * (1 / (p : ℚ))^(2 * ell) := by
  classical
  let EventD : (Fin 3 → Fin 1260 → Fin M) → Prop := fun u =>
    K ≤ integerMatrixMinorDepth p capP
      (giraudinSampleIntegerMatrix x ((p : ℤ) * B₂) u) ∧
    j ≤ integerMatrixMinorDepth q capQ
      (giraudinSampleIntegerMatrix x ((p : ℤ) * q) u)
  let EventI : (Fin 3 → Fin 1260 → Fin M) → Prop :=
    giraudinActualIntegerMixedMinorEvent x B₂
      (p := p) (q := q) (M := M) (K := K) (j := j)
  letI : DecidablePred EventD := Classical.decPred _
  letI : DecidablePred EventI := Classical.decPred _
  have hequiv : ∀ u, EventI u ↔ EventD u := by
    intro u
    exact giraudin_actual_integer_mixed_event_iff_depths x B₂ u hKcap hjcap
  have hcard : Fintype.card {u // EventD u} = Fintype.card {u // EventI u} :=
    Fintype.card_congr (Equiv.subtypeEquiv (Equiv.refl _) fun u => (hequiv u).symm)
  have hprob := giraudin_actual_mixed_integer_minor_probability_le_of_nonzero_first
    x hM hx hwidth hjpos hphase hKlarge hdiv hB
  change (Fintype.card {u // EventD u} : ℚ) / (M : ℚ)^3780 ≤ _
  rw [hcard]
  exact hprob

#print axioms Heilbronn.Giraudin.giraudin_actual_mixed_depth_probability_le_of_nonzero_first

/-- Apply the generic finite joint-tail summation directly to the two capped
minor depths of the sampled Giraudin matrices. The hypothesis is deliberately
stated on those actual depth events, so this theorem isolates the remaining
probabilistic obligation without changing the random variables. -/
theorem giraudin_sample_depth_moment_le_of_joint_tails
    {p q M capP capQ : ℕ} [Fact p.Prime]
    (x : Fin 3 → GaloisField p 3) (B₂ : ℕ)
    (outcomes : Finset (Fin 3 → Fin 1260 → Fin M))
    (weight : (Fin 3 → Fin 1260 → Fin M) → ℝ)
    (k l Q R : ℕ) (tail : ℕ → ℕ → ℝ)
    (htail : ∀ i ∈ Finset.range k, ∀ j ∈ Finset.range l,
      (∑ u ∈ outcomes,
        if i ≤ integerMatrixMinorDepth p capP
            (giraudinSampleIntegerMatrix x ((p : ℤ) * B₂) u) ∧
           j ≤ integerMatrixMinorDepth q capQ
            (giraudinSampleIntegerMatrix x ((p : ℤ) * q) u)
        then weight u else 0) ≤ tail i j) :
    (∑ u ∈ outcomes, weight u *
      ((∑ i ∈ Finset.range k,
        if i ≤ integerMatrixMinorDepth p capP
          (giraudinSampleIntegerMatrix x ((p : ℤ) * B₂) u) then
          (Q : ℝ)^i else 0) *
       (∑ j ∈ Finset.range l,
        if j ≤ integerMatrixMinorDepth q capQ
          (giraudinSampleIntegerMatrix x ((p : ℤ) * q) u) then
          (R : ℝ)^j else 0))) ≤
      ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range l,
        ((Q : ℝ)^i * (R : ℝ)^j) * tail i j := by
  rw [← Heilbronn.Giraudin.Moment.truncated_joint_divisor_moment_eq_sum_products]
  exact Heilbronn.Giraudin.Moment.truncated_joint_divisor_moment_le_of_prop_tail
    outcomes weight
    (fun u => integerMatrixMinorDepth p capP
      (giraudinSampleIntegerMatrix x ((p : ℤ) * B₂) u))
    (fun u => integerMatrixMinorDepth q capQ
      (giraudinSampleIntegerMatrix x ((p : ℤ) * q) u))
    k l Q R tail htail

#print axioms Heilbronn.Giraudin.giraudin_sample_depth_moment_le_of_joint_tails

set_option exponentiation.threshold 5000 in
set_option maxRecDepth 10000 in
set_option linter.style.haveILetI false in
/-- Use normalized joint-depth cardinality estimates directly in the sampled
truncated divisor moment, with the uniform probability weight on the complete
three-column sample space. -/
theorem giraudin_sample_depth_moment_le_of_joint_probabilities
    {p q M capP capQ : ℕ} [Fact p.Prime]
    (x : Fin 3 → GaloisField p 3) (B₂ : ℕ)
    (N : ℕ) (hN : N = M^3780)
    (k l Q R : ℕ) (tail : ℕ → ℕ → ℚ)
    (hprob : ∀ i ∈ Finset.range k, ∀ j ∈ Finset.range l,
      (Fintype.card {u : Fin 3 → Fin 1260 → Fin M //
        i ≤ integerMatrixMinorDepth p capP
          (giraudinSampleIntegerMatrix x ((p : ℤ) * B₂) u) ∧
        j ≤ integerMatrixMinorDepth q capQ
          (giraudinSampleIntegerMatrix x ((p : ℤ) * q) u)} : ℚ) /
          (N : ℚ) ≤ tail i j) :
    (∑ u ∈ (Finset.univ : Finset (Fin 3 → Fin 1260 → Fin M)),
      (1 / (M : ℝ)^3780) *
        ((∑ i ∈ Finset.range k,
          if i ≤ integerMatrixMinorDepth p capP
            (giraudinSampleIntegerMatrix x ((p : ℤ) * B₂) u) then
            (Q : ℝ)^i else 0) *
         (∑ j ∈ Finset.range l,
          if j ≤ integerMatrixMinorDepth q capQ
            (giraudinSampleIntegerMatrix x ((p : ℤ) * q) u) then
            (R : ℝ)^j else 0))) ≤
      ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range l,
        ((Q : ℝ)^i * (R : ℝ)^j) * (tail i j : ℝ) := by
  classical
  apply giraudin_sample_depth_moment_le_of_joint_tails x B₂
    Finset.univ (fun _ => 1 / (M : ℝ)^3780) k l Q R
    (fun i j => (tail i j : ℝ))
  intro i hi j hj
  let Event : (Fin 3 → Fin 1260 → Fin M) → Prop := fun u =>
    i ≤ integerMatrixMinorDepth p capP
      (giraudinSampleIntegerMatrix x ((p : ℤ) * B₂) u) ∧
    j ≤ integerMatrixMinorDepth q capQ
      (giraudinSampleIntegerMatrix x ((p : ℤ) * q) u)
  have hprob' : (Fintype.card {u // Event u} : ℚ) / (N : ℚ) ≤ tail i j := by
    simpa only [Event] using hprob i hi j hj
  have h := Heilbronn.Giraudin.Moment.sum_univ_indicator_le_of_card_probability
    (Event := Event) (N := N) (tail := tail i j) hprob'
  have hNreal : (N : ℝ) = (M : ℝ)^3780 := by exact_mod_cast hN
  simpa only [Event, hNreal] using h

#print axioms Heilbronn.Giraudin.giraudin_sample_depth_moment_le_of_joint_probabilities

end Heilbronn.Giraudin



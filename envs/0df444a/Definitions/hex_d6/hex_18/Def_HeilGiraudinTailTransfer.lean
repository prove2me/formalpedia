-- Prove2me | Definitions.hex_d6.hex_18.Def_HeilGiraudinTailTransfer
-- name    : HeilGiraudinTailTransfer
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T14:57:38.587242+00:00
-- url     : https://prove2.me/theorems/d61896e9-fc05-538d-8642-9b07c233df16
-- title:
--   Heilbronn Giraudin module GiraudinTailTransfer
-- statement:
--   Module `GiraudinTailTransfer` of the Giraudin Heilbronn family construction (six-level digit design, lift box division by $r^3$), as part of the Heilbronn family theorem upload. Definitions and proved lemmas from mvp593/math heilbronn-triangle, retargeted to Lean v4.33.1 with minimal drift fixes documented in the branch.
-- source:
--   mvp593/math heilbronn-triangle/Submission/GiraudinTailTransfer.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1 (ite/dite renames, prod_le_prod, isClosed_of_discrete, convert fixes).

import Definitions.hex_1a.hex_2f.Def_HeilGiraudinValuation

/-!
The tail-predicate normalization used to transfer fixed-fiber joint-depth
counts to the existing adaptive digit estimate.
-/
namespace Heilbronn.Giraudin

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

/-- The joint-depth adaptive encoding is pointwise equivalent to the
left-associated truncated-tail predicate used by the counting lemma. -/
theorem giraudin_joint_depth_adaptive_iff_explicit_tail
    {p q M K j ell : ℕ} [Fact p.Prime] [Fact q.Prime]
    (x : Fin 3 → GaloisField p 3) (B₂ : ℕ)
    (first : Fin 1260 → Fin M) (pivotInvP : ZMod (p ^ K))
    (hM : 0 < M) (hj : j ≤ 1260)
    (reference : Fin 2 → Fin 1260 → Fin M)
    (f : Fin 1260 → Fin 2 → Fin M) :
    giraudinJointDepthAdaptiveCondition (p := p) (q := q)
        (M := M) (K := K) (j := j) (cutoff := j + ell)
        x (B₂ : ℤ) first pivotInvP hM hj reference f ↔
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
        if hlen : history.length < j then
          (p : ZMod q) ^ (history.length + 1) *
            (sourceThirdDigit x i.succ history.length
              (reference i ⟨history.length, Nat.lt_of_lt_of_le hlen hj⟩) : ZMod q)
        else 0
      let c : List (Fin 2 → Fin M) → Fin 2 → ℤ := fun history i =>
        base i + adaptiveHistoryWeightedSum (p : ℤ) B₂ history default i
      let y : List (Fin 2 → Fin M) → Fin 2 → ℤ := fun _ i => target i
      AdaptiveList (fun history choice =>
        if history.length < j then
          ∀ i, (p : ZMod q) ^ (history.length + 1) *
            (sourceThirdDigit x i.succ history.length (choice i) : ZMod q) = qTarget history i
        else if history.length < j + ell then
          ∀ i, c history i + (choice i).val *
            ((p : ℤ) ^ (history.length + 1) * B₂ ^ history.length) ≡
            y history i [ZMOD (p : ℤ) ^ (history.length + 2)]
        else True) ((List.ofFn f).reverse) := by
  classical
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
    if hlen : history.length < j then
      (p : ZMod q) ^ (history.length + 1) *
        (sourceThirdDigit x i.succ history.length
          (reference i ⟨history.length, Nat.lt_of_lt_of_le hlen hj⟩) : ZMod q)
    else 0
  let c : List (Fin 2 → Fin M) → Fin 2 → ℤ := fun history i =>
    base i + adaptiveHistoryWeightedSum (p : ℤ) B₂ history default i
  let y : List (Fin 2 → Fin M) → Fin 2 → ℤ := fun _ i => target i
  let ok₁ : List (Fin 2 → Fin M) → (Fin 2 → Fin M) → Prop := fun history choice =>
    if history.length < j then
      ∀ i, (p : ZMod q) ^ (history.length + 1) *
        (sourceThirdDigit x i.succ history.length (choice i) : ZMod q) = qTarget history i
    else if history.length < j + ell then
      ∀ i, c history i + (choice i).val *
        ((p : ℤ) ^ (history.length + 1) * B₂ ^ history.length) ≡
        y history i [ZMOD (p : ℤ) ^ (history.length + 2)]
    else True
  let ok₂ : List (Fin 2 → Fin M) → (Fin 2 → Fin M) → Prop := fun history choice =>
    if history.length < j then
      (if history.length < j then
        ∀ i, (p : ZMod q) ^ (history.length + 1) *
          (sourceThirdDigit x i.succ history.length (choice i) : ZMod q) = qTarget history i
      else True)
    else if history.length < j + ell then
      ∀ i, c history i + (choice i).val * (p : ℤ) ^ (history.length + 1) *
        B₂ ^ history.length ≡ y history i [ZMOD (p : ℤ) ^ (history.length + 2)]
    else True
  have hpoint : ∀ history choice, ok₁ history choice ↔ ok₂ history choice := by
    intro history choice
    by_cases hq : history.length < j
    · simp [ok₁, ok₂, hq]
    · by_cases hp : history.length < j + ell
      · simp only [ok₁, ok₂, hq, hp]
        constructor <;> intro h i
        · exact (intModEq_mul_assoc _ _ _ _ _ _).mpr (h i)
        · exact (intModEq_mul_assoc _ _ _ _ _ _).mp (h i)
      · simp [ok₁, ok₂, hq, hp]
  have hlist := adaptiveList_congr_pred ok₁ ok₂ ((List.ofFn f).reverse) hpoint
  dsimp only [giraudinJointDepthAdaptiveCondition]
  change AdaptiveList ok₂ ((List.ofFn f).reverse) ↔
    AdaptiveList ok₁ ((List.ofFn f).reverse)
  exact hlist.symm

#print axioms Heilbronn.Giraudin.giraudin_joint_depth_adaptive_iff_explicit_tail

/-- The checked adaptive-tail estimate transfers to the joint-depth encoding
by exact finite-cardinality equivalence. -/
theorem giraudin_joint_depth_adaptive_probability_le
    {p q M K j ell : ℕ} [Fact p.Prime] [Fact q.Prime]
    (x : Fin 3 → GaloisField p 3) (B₂ : ℕ)
    (first : Fin 1260 → Fin M) (pivotInvP : ZMod (p ^ K))
    (hM : 0 < M) (hj : j ≤ 1260) (hphase : j + ell ≤ 1260)
    (hwidth : p * M < q) (hdiv : p ∣ M) (hB : ¬ p ∣ B₂)
    (reference : Fin 2 → Fin 1260 → Fin M) :
    let Event : (Fin 1260 → Fin 2 → Fin M) → Prop := fun f =>
      giraudinJointDepthAdaptiveCondition (p := p) (q := q)
        (M := M) (K := K) (j := j) (cutoff := j + ell)
        x (B₂ : ℤ) first pivotInvP hM hj reference f
    letI : DecidablePred Event := Classical.decPred _
    (@Fintype.card {f // Event f}
      (@Subtype.fintype _ Event (Classical.decPred _) inferInstance) : ℚ) /
      (M : ℚ)^2520 ≤ (1 / (M : ℚ))^(2 * j) * (1 / (p : ℚ))^(2 * ell) := by
  classical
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
    if hlen : history.length < j then
      (p : ZMod q) ^ (history.length + 1) *
        (sourceThirdDigit x i.succ history.length
          (reference i ⟨history.length, Nat.lt_of_lt_of_le hlen hj⟩) : ZMod q)
    else 0
  let c : List (Fin 2 → Fin M) → Fin 2 → ℤ := fun history i =>
    base i + adaptiveHistoryWeightedSum (p : ℤ) B₂ history default i
  let y : List (Fin 2 → Fin M) → Fin 2 → ℤ := fun _ i => target i
  let Tail : (Fin 1260 → Fin 2 → Fin M) → Prop := fun f =>
    AdaptiveList (fun history choice =>
      if history.length < j then
        ∀ i, (p : ZMod q) ^ (history.length + 1) *
          (sourceThirdDigit x i.succ history.length (choice i) : ZMod q) = qTarget history i
      else if history.length < j + ell then
        ∀ i, c history i + (choice i).val *
          ((p : ℤ) ^ (history.length + 1) * B₂ ^ history.length) ≡
          y history i [ZMOD (p : ℤ) ^ (history.length + 2)]
      else True) ((List.ofFn f).reverse)
  let Event : (Fin 1260 → Fin 2 → Fin M) → Prop := fun f =>
    giraudinJointDepthAdaptiveCondition (p := p) (q := q)
      (M := M) (K := K) (j := j) (cutoff := j + ell)
      x (B₂ : ℤ) first pivotInvP hM hj reference f
  let : DecidablePred Event := Classical.decPred _
  let : DecidablePred Tail := Classical.decPred _
  have hiff : ∀ f, Event f ↔ Tail f := by
    intro f
    exact giraudin_joint_depth_adaptive_iff_explicit_tail
      (p := p) (q := q) (M := M) (K := K) (j := j) (ell := ell)
      x B₂ first pivotInvP hM hj reference f
  have hcard : @Fintype.card {f // Event f}
      (@Subtype.fintype _ Event (Classical.decPred _) inferInstance) =
      @Fintype.card {f // Tail f}
      (@Subtype.fintype _ Tail (Classical.decPred _) inferInstance) :=
    Fintype.card_congr (Equiv.subtypeEquiv (Equiv.refl _) hiff)
  have hprob := giraudin_mixed_actual_tail_function_probability_le
    (p := p) (q := q) (M := M) (K := K) (j := j) (ell := ell)
    x B₂ first pivotInvP hM hj hphase hwidth hdiv hB reference
  change (@Fintype.card {f // Event f}
      (@Subtype.fintype _ Event (Classical.decPred _) inferInstance) : ℚ) /
      (M : ℚ)^2520 ≤ _
  rw [hcard]
  exact hprob

#print axioms Heilbronn.Giraudin.giraudin_joint_depth_adaptive_probability_le

/-- Simultaneous capped source/auxiliary depth tails on a fixed first-column
fiber obey the mixed probability estimate, provided the requested source
cutoff lies within the actual source depth. -/
theorem giraudin_joint_depth_fiber_probability_le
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
    (hphase : j + ell ≤ 1260) (hdiv : p ∣ M) (hB : ¬ p ∣ B₂)
    (hne : ∃ rest : Fin 2 → Fin 1260 → Fin M,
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
    (@Fintype.card {rest // Event rest}
      (@Subtype.fintype _ Event (Classical.decPred _) inferInstance) : ℚ) /
      (M : ℚ)^2520 ≤ (1 / (M : ℚ))^(2 * j) * (1 / (p : ℚ))^(2 * ell) := by
  classical
  let Event : (Fin 2 → Fin 1260 → Fin M) → Prop := fun rest =>
    K ≤ integerMatrixMinorDepth p capP
        (integerDigitEvaluationMatrix 1260 ((p : ℤ) * B₂)
          (giraudinSampleDigits x (giraudinJoinFirst first rest))) ∧
      j ≤ integerMatrixMinorDepth q capQ
        (integerDigitEvaluationMatrix 1260 ((p : ℤ) * q)
          (giraudinSampleDigits x (giraudinJoinFirst first rest)))
  obtain ⟨reference, hcard⟩ := giraudin_joint_depth_fiber_card_le
    (p := p) (q := q) (M := M) (K := K) (capP := capP) (capQ := capQ)
    (j := j) (ell := ell) x B₂ first hM pivotInvP hinvP₀
    pivotInvQ hinvQ hwidth hj hKcap hjcap hcut
    (by simpa only [Event] using hne)
  have hprob := giraudin_joint_depth_adaptive_probability_le
    (p := p) (q := q) (M := M) (K := K) (j := j) (ell := ell)
    x B₂ first pivotInvP hM hj hphase hwidth hdiv hB reference
  have hcard' : @Fintype.card {rest // Event rest}
      (@Subtype.fintype _ Event (Classical.decPred _) inferInstance) ≤
      Fintype.card {f : Fin 1260 → Fin 2 → Fin M //
        giraudinJointDepthAdaptiveCondition (p := p) (q := q)
          (M := M) (K := K) (j := j) (cutoff := j + ell)
          x (B₂ : ℤ) first pivotInvP hM hj reference f} := by
    simpa only [Event] using hcard
  have hcardQ : (@Fintype.card {rest // Event rest}
      (@Subtype.fintype _ Event (Classical.decPred _) inferInstance) : ℚ) ≤
      (Fintype.card {f : Fin 1260 → Fin 2 → Fin M //
        giraudinJointDepthAdaptiveCondition (p := p) (q := q)
          (M := M) (K := K) (j := j) (cutoff := j + ell)
          x (B₂ : ℤ) first pivotInvP hM hj reference f} : ℚ) := by
    exact_mod_cast hcard'
  have hden : 0 < (M : ℚ)^2520 := by positivity
  change (@Fintype.card {rest // Event rest}
      (@Subtype.fintype _ Event (Classical.decPred _) inferInstance) : ℚ) /
      (M : ℚ)^2520 ≤ _
  rw [div_le_iff₀ hden]
  calc
    (@Fintype.card {rest // Event rest}
        (@Subtype.fintype _ Event (Classical.decPred _) inferInstance) : ℚ) ≤
        (Fintype.card {f : Fin 1260 → Fin 2 → Fin M //
          giraudinJointDepthAdaptiveCondition (p := p) (q := q)
            (M := M) (K := K) (j := j) (cutoff := j + ell)
            x (B₂ : ℤ) first pivotInvP hM hj reference f} : ℚ) := hcardQ
    _ ≤ ((1 / (M : ℚ))^(2 * j) * (1 / (p : ℚ))^(2 * ell)) *
        (M : ℚ)^2520 := (div_le_iff₀ hden).mp hprob

#print axioms Heilbronn.Giraudin.giraudin_joint_depth_fiber_probability_le

/-- The fixed-fiber estimate also holds without separately assuming that the
joint event is inhabited: an empty event has probability zero. -/
theorem giraudin_joint_depth_fiber_probability_le_of_pivots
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
    (hphase : j + ell ≤ 1260) (hdiv : p ∣ M) (hB : ¬ p ∣ B₂) :
    let Event : (Fin 2 → Fin 1260 → Fin M) → Prop := fun rest =>
      K ≤ integerMatrixMinorDepth p capP
        (integerDigitEvaluationMatrix 1260 ((p : ℤ) * B₂)
          (giraudinSampleDigits x (giraudinJoinFirst first rest))) ∧
      j ≤ integerMatrixMinorDepth q capQ
        (integerDigitEvaluationMatrix 1260 ((p : ℤ) * q)
          (giraudinSampleDigits x (giraudinJoinFirst first rest)))
    letI : DecidablePred Event := Classical.decPred _
    (@Fintype.card {rest // Event rest}
      (@Subtype.fintype _ Event (Classical.decPred _) inferInstance) : ℚ) /
      (M : ℚ)^2520 ≤ (1 / (M : ℚ))^(2 * j) * (1 / (p : ℚ))^(2 * ell) := by
  classical
  let Event : (Fin 2 → Fin 1260 → Fin M) → Prop := fun rest =>
    K ≤ integerMatrixMinorDepth p capP
        (integerDigitEvaluationMatrix 1260 ((p : ℤ) * B₂)
          (giraudinSampleDigits x (giraudinJoinFirst first rest))) ∧
      j ≤ integerMatrixMinorDepth q capQ
        (integerDigitEvaluationMatrix 1260 ((p : ℤ) * q)
          (giraudinSampleDigits x (giraudinJoinFirst first rest)))
  let : DecidablePred Event := Classical.decPred _
  by_cases hne : ∃ rest, Event rest
  · exact giraudin_joint_depth_fiber_probability_le
      x B₂ first hM pivotInvP hinvP₀ pivotInvQ hinvQ hwidth hj hKcap hjcap
      hcut hphase hdiv hB hne
  · have hempty : IsEmpty {rest : Fin 2 → Fin 1260 → Fin M // Event rest} :=
      ⟨fun z => hne ⟨z.val, z.property⟩⟩
    have hzero : Fintype.card {rest : Fin 2 → Fin 1260 → Fin M // Event rest} = 0 :=
      Fintype.card_eq_zero_iff.mpr hempty
    change (@Fintype.card {rest // Event rest}
      (@Subtype.fintype _ Event (Classical.decPred _) inferInstance) : ℚ) /
      (M : ℚ)^2520 ≤ _
    rw [hzero]
    norm_num
    positivity

#print axioms Heilbronn.Giraudin.giraudin_joint_depth_fiber_probability_le_of_pivots

/-- For a nonzero first projective coordinate, the pivot conditions needed by
fiber transfer follow from the deterministic source/auxiliary pivot lemma. -/
theorem giraudin_joint_depth_fiber_probability_le_of_nonzero_first
    {p q M K capP capQ j ell : ℕ} [Fact p.Prime] [Fact q.Prime]
    (x : Fin 3 → GaloisField p 3) (B₂ : ℕ)
    (first : Fin 1260 → Fin M) (hM : 0 < M) (hx : x 0 ≠ 0)
    (hwidth : p * M < q) (hjpos : 0 < j) (hj : j ≤ 1260)
    (hKcap : K ≤ capP) (hjcap : j ≤ capQ) (hcut : j + ell + 1 ≤ K)
    (hphase : j + ell ≤ 1260) (hdiv : p ∣ M) (hB : ¬ p ∣ B₂) :
    let Event : (Fin 2 → Fin 1260 → Fin M) → Prop := fun rest =>
      K ≤ integerMatrixMinorDepth p capP
        (integerDigitEvaluationMatrix 1260 ((p : ℤ) * B₂)
          (giraudinSampleDigits x (giraudinJoinFirst first rest))) ∧
      j ≤ integerMatrixMinorDepth q capQ
        (integerDigitEvaluationMatrix 1260 ((p : ℤ) * q)
          (giraudinSampleDigits x (giraudinJoinFirst first rest)))
    letI : DecidablePred Event := Classical.decPred _
    (@Fintype.card {rest // Event rest}
      (@Subtype.fintype _ Event (Classical.decPred _) inferInstance) : ℚ) /
      (M : ℚ)^2520 ≤ (1 / (M : ℚ))^(2 * j) * (1 / (p : ℚ))^(2 * ell) := by
  have hKpos : 0 < K := by omega
  have hpM : p ≤ p * M := by
    calc
      p = p * 1 := by simp
      _ ≤ p * M := Nat.mul_le_mul_left p hM
  have hpq : p < q := lt_of_le_of_lt hpM hwidth
  obtain ⟨pivotInvP, hinvP, pivotInvQ, hinvQ⟩ :=
    giraudin_source_auxiliary_pivots_for_nonzero_first
      (B₂ := B₂) x hM hKpos hjpos hpq hx first
  exact giraudin_joint_depth_fiber_probability_le_of_pivots
    x B₂ first hM pivotInvP hinvP pivotInvQ hinvQ hwidth hj hKcap hjcap
    hcut hphase hdiv hB

#print axioms Heilbronn.Giraudin.giraudin_joint_depth_fiber_probability_le_of_nonzero_first

/-- Convert the normalized fixed-fiber tail probability into the integer
prefix-count bound used by the global fiber-summing argument. -/
theorem giraudin_joint_depth_fiber_card_le_of_nonzero_first
    {p q M K capP capQ j ell : ℕ} [Fact p.Prime] [Fact q.Prime]
    (x : Fin 3 → GaloisField p 3) (B₂ : ℕ)
    (first : Fin 1260 → Fin M) (hM : 0 < M) (hx : x 0 ≠ 0)
    (hwidth : p * M < q) (hj : j ≤ 1260)
    (hKcap : K ≤ capP) (hjcap : j ≤ capQ) (hcut : j + ell + 1 ≤ K)
    (hphase : j + ell ≤ 1260) (hdiv : p ∣ M) (hB : ¬ p ∣ B₂) :
    let Event : (Fin 2 → Fin 1260 → Fin M) → Prop := fun rest =>
      K ≤ integerMatrixMinorDepth p capP
        (integerDigitEvaluationMatrix 1260 ((p : ℤ) * B₂)
          (giraudinSampleDigits x (giraudinJoinFirst first rest))) ∧
      j ≤ integerMatrixMinorDepth q capQ
        (integerDigitEvaluationMatrix 1260 ((p : ℤ) * q)
          (giraudinSampleDigits x (giraudinJoinFirst first rest)))
    letI : DecidablePred Event := Classical.decPred _
    Fintype.card {rest // Event rest} ≤
      (M / p)^(2 * ell) * M^(2 * (1260 - (j + ell))) := by
  classical
  let Event : (Fin 2 → Fin 1260 → Fin M) → Prop := fun rest =>
    K ≤ integerMatrixMinorDepth p capP
        (integerDigitEvaluationMatrix 1260 ((p : ℤ) * B₂)
          (giraudinSampleDigits x (giraudinJoinFirst first rest))) ∧
      j ≤ integerMatrixMinorDepth q capQ
        (integerDigitEvaluationMatrix 1260 ((p : ℤ) * q)
          (giraudinSampleDigits x (giraudinJoinFirst first rest)))
  let : DecidablePred Event := Classical.decPred _
  have hKpos : 0 < K := by omega
  obtain ⟨pivotInvP, hinvP⟩ :=
    (giraudin_source_pivot_isUnit (B₂ := B₂) x first 0 hM hKpos hx).exists_left_inv
  have hprob :
      (Fintype.card {rest // Event rest} : ℚ) / (M : ℚ)^2520 ≤
        (1 / (M : ℚ))^(2 * j) * (1 / (p : ℚ))^(2 * ell) := by
    by_cases hjpos : 0 < j
    · exact giraudin_joint_depth_fiber_probability_le_of_nonzero_first
        x B₂ first hM hx hwidth hjpos hj hKcap hjcap hcut hphase hdiv hB
    · have hj0 : j = 0 := by omega
      subst j
      have hinvQ : (1 : ZMod (q ^ 0)) *
          giraudinResidueMatrix (q := q ^ 0) x ((p : ℤ) * (q : ℤ)) first
            (fun _ _ => ⟨0, hM⟩) 0 0 = 1 := by
        have hsub : Subsingleton (ZMod (q ^ 0)) :=
          (ZMod.subsingleton_iff).2 (by simp)
        exact hsub.elim _ _
      exact giraudin_joint_depth_fiber_probability_le_of_pivots
        x B₂ first hM pivotInvP hinvP (1 : ZMod (q ^ 0)) hinvQ
        hwidth hj hKcap hjcap hcut hphase hdiv hB
  have hden : (0 : ℚ) < (M : ℚ)^2520 := by positivity
  have hboundQ : (Fintype.card {rest // Event rest} : ℚ) ≤
      ((1 / (M : ℚ))^(2 * j) * (1 / (p : ℚ))^(2 * ell)) *
        (M : ℚ)^2520 := (div_le_iff₀ hden).mp hprob
  have hdivQ : ((M / p : ℕ) : ℚ) * (p : ℚ) = (M : ℚ) := by
    exact_mod_cast (Nat.div_mul_cancel hdiv)
  have hpQ : (0 : ℚ) < p := Nat.cast_pos.mpr (Fact.out : Nat.Prime p).pos
  have hMdiv : (M : ℚ) / (p : ℚ) = ((M / p : ℕ) : ℚ) := by
    apply (div_eq_iff (by positivity : (p : ℚ) ≠ 0)).2
    nlinarith [hdivQ]
  have hscale : ((M / p : ℕ) : ℚ)^(2 * ell) *
      (M : ℚ)^(2 * (1260 - (j + ell))) =
      ((1 / (M : ℚ))^(2 * j) * (1 / (p : ℚ))^(2 * ell)) *
        (M : ℚ)^2520 := by
    rw [← hMdiv]
    rw [div_pow, div_pow]
    field_simp
    rw [← pow_add]
    have hexp : 2 * ell + 2 * (1260 - (j + ell)) + 2 * j = 2520 := by omega
    rw [← pow_add, hexp]
    have hpPow : (p : ℚ)^(2 * ell) ≠ 0 := by positivity
    have hcancel : (p : ℚ)^(2 * ell) * (1 / (p : ℚ))^(2 * ell) = 1 := by
      rw [div_pow, one_pow]
      exact mul_div_cancel₀ _ hpPow
    rw [one_pow, mul_one]
    rw [hcancel, one_mul]
  have hboundQ' : (Fintype.card {rest // Event rest} : ℚ) ≤
      ((M / p : ℕ) : ℚ)^(2 * ell) *
        (M : ℚ)^(2 * (1260 - (j + ell))) := hboundQ.trans_eq hscale.symm
  exact_mod_cast hboundQ'

#print axioms Heilbronn.Giraudin.giraudin_joint_depth_fiber_card_le_of_nonzero_first

/-- Sum the new variable-cutoff fixed-fiber estimate over the first sampled
column. This gives the three-column joint-depth count bound needed by the
truncated divisor-moment argument. -/
theorem giraudin_joint_depth_three_column_card_le_of_nonzero_first
    {p q M K capP capQ j ell : ℕ} [Fact p.Prime] [Fact q.Prime]
    (x : Fin 3 → GaloisField p 3) (B₂ : ℕ) (hM : 0 < M)
    (hx : x 0 ≠ 0) (hwidth : p * M < q)
    (hKcap : K ≤ capP) (hjcap : j ≤ capQ)
    (hcut : j + ell + 1 ≤ K) (hphase : j + ell ≤ 1260)
    (hdiv : p ∣ M) (hB : ¬ p ∣ B₂) :
    let Event : (Fin 3 → Fin 1260 → Fin M) → Prop := fun u =>
      K ≤ integerMatrixMinorDepth p capP
        (giraudinSampleIntegerMatrix x ((p : ℤ) * B₂) u) ∧
      j ≤ integerMatrixMinorDepth q capQ
        (giraudinSampleIntegerMatrix x ((p : ℤ) * q) u)
    letI : DecidablePred Event := Classical.decPred _
    Fintype.card {u // Event u} ≤
      M^1260 * ((M / p)^(2 * ell) * M^(2 * (1260 - (j + ell)))) := by
  classical
  let Event : (Fin 3 → Fin 1260 → Fin M) → Prop := fun u =>
    K ≤ integerMatrixMinorDepth p capP
      (giraudinSampleIntegerMatrix x ((p : ℤ) * B₂) u) ∧
    j ≤ integerMatrixMinorDepth q capQ
      (giraudinSampleIntegerMatrix x ((p : ℤ) * q) u)
  let : DecidablePred Event := Classical.decPred _
  let split := giraudin_split_first M
  let β := Fin 1260 → Fin M
  let γ := Fin 2 → Fin 1260 → Fin M
  let Fiber (first : β) := {rest : γ // Event (split.symm (first, rest))}
  have hfiber : ∀ first, Fintype.card (Fiber first) ≤
      (M / p)^(2 * ell) * M^(2 * (1260 - (j + ell))) := by
    intro first
    let P : γ → Prop := fun rest =>
      K ≤ integerMatrixMinorDepth p capP
        (integerDigitEvaluationMatrix 1260 ((p : ℤ) * B₂)
          (giraudinSampleDigits x (giraudinJoinFirst first rest))) ∧
      j ≤ integerMatrixMinorDepth q capQ
        (integerDigitEvaluationMatrix 1260 ((p : ℤ) * q)
          (giraudinSampleDigits x (giraudinJoinFirst first rest)))
    have hpred (rest : γ) : Event (split.symm (first, rest)) ↔ P rest := by
      have hfirst : giraudinJoinFirst first rest 0 = first := by
        funext v
        simp
      simp [Event, P, split, giraudin_split_first, giraudinSampleIntegerMatrix,
        hfirst]
    let ee : {rest // Event (split.symm (first, rest))} ≃ {rest // P rest} :=
      Equiv.subtypeEquiv (Equiv.refl γ) hpred
    have hcongr : Fintype.card (Fiber first) = Fintype.card {rest // P rest} :=
      Fintype.card_congr ee
    let dClassical : DecidablePred P := Classical.decPred _
    let dDefault : DecidablePred P := fun rest => instDecidableAnd
    have hdec := subtype_card_eq_of_decidable_pred P dClassical dDefault
    have hbound := giraudin_joint_depth_fiber_card_le_of_nonzero_first
      (p := p) (q := q) (M := M) (K := K) (capP := capP) (capQ := capQ)
      (j := j) (ell := ell) (B₂ := B₂) x first hM hx hwidth (by omega)
      hKcap hjcap hcut hphase hdiv hB
    calc
      Fintype.card (Fiber first) = Fintype.card {rest // P rest} := hcongr
      _ = @Fintype.card {rest // P rest}
        (@Subtype.fintype γ P dClassical inferInstance) := hdec.symm
      _ ≤ (M / p)^(2 * ell) * M^(2 * (1260 - (j + ell))) := by
        simpa [P] using hbound
  have hcount := card_subtype_le_card_base_mul_of_equiv_fibers
    split Event ((M / p)^(2 * ell) * M^(2 * (1260 - (j + ell)))) hfiber
  have hbase : Fintype.card β = M^1260 := by simp [β]
  change Fintype.card {u // Event u} ≤
    M^1260 * ((M / p)^(2 * ell) * M^(2 * (1260 - (j + ell))))
  calc
    _ ≤ Fintype.card β *
      ((M / p)^(2 * ell) * M^(2 * (1260 - (j + ell)))) := hcount
    _ = _ := by rw [hbase]

#print axioms Heilbronn.Giraudin.giraudin_joint_depth_three_column_card_le_of_nonzero_first

/-- Global normalized joint-depth probability bound at a variable source
cutoff. Unlike the older lift bound, it needs only the actual cutoff to lie
below `K`, not the fixed deep-source threshold. -/
theorem giraudin_joint_depth_probability_le_variable_cutoff
    {p q M K capP capQ j ell : ℕ} [Fact p.Prime] [Fact q.Prime]
    (x : Fin 3 → GaloisField p 3) (B₂ : ℕ) (hM : 0 < M)
    (hx : x 0 ≠ 0) (hwidth : p * M < q)
    (hKcap : K ≤ capP) (hjcap : j ≤ capQ)
    (hcut : j + ell + 1 ≤ K) (hphase : j + ell ≤ 1260)
    (hdiv : p ∣ M) (hB : ¬ p ∣ B₂) :
    let Event : (Fin 3 → Fin 1260 → Fin M) → Prop := fun u =>
      K ≤ integerMatrixMinorDepth p capP
        (giraudinSampleIntegerMatrix x ((p : ℤ) * B₂) u) ∧
      j ≤ integerMatrixMinorDepth q capQ
        (giraudinSampleIntegerMatrix x ((p : ℤ) * q) u)
    letI : DecidablePred Event := Classical.decPred _
    (Fintype.card {u // Event u} : ℚ) / (M : ℚ)^3780 ≤
      (1 / (M : ℚ))^(2 * j) * (1 / (p : ℚ))^(2 * ell) := by
  classical
  let Event : (Fin 3 → Fin 1260 → Fin M) → Prop := fun u =>
    K ≤ integerMatrixMinorDepth p capP
      (giraudinSampleIntegerMatrix x ((p : ℤ) * B₂) u) ∧
    j ≤ integerMatrixMinorDepth q capQ
      (giraudinSampleIntegerMatrix x ((p : ℤ) * q) u)
  let : DecidablePred Event := Classical.decPred _
  have hcount := giraudin_joint_depth_three_column_card_le_of_nonzero_first
    x B₂ hM hx hwidth hKcap hjcap hcut hphase hdiv hB
  have hcountQ : (Fintype.card {u // Event u} : ℚ) ≤
      (M : ℚ)^1260 * (((M / p : ℕ) : ℚ)^(2 * ell) *
        (M : ℚ)^(2 * (1260 - (j + ell)))) := by
    exact_mod_cast hcount
  have hden : 0 < (M : ℚ)^3780 := by positivity
  rw [div_le_iff₀ hden]
  calc
    (Fintype.card {u // Event u} : ℚ) ≤
        (M : ℚ)^1260 * (((M / p : ℕ) : ℚ)^(2 * ell) *
          (M : ℚ)^(2 * (1260 - (j + ell)))) := hcountQ
    _ = ((1 / (M : ℚ))^(2 * j) *
        (1 / (p : ℚ))^(2 * ell)) * (M : ℚ)^3780 := by
      have hpQ : (0 : ℚ) < p := Nat.cast_pos.mpr (Fact.out : Nat.Prime p).pos
      have hdivQ : ((M / p : ℕ) : ℚ) * (p : ℚ) = (M : ℚ) := by
        exact_mod_cast (Nat.div_mul_cancel hdiv)
      have hMdiv : (M : ℚ) / (p : ℚ) = ((M / p : ℕ) : ℚ) := by
        apply (div_eq_iff (by positivity : (p : ℚ) ≠ 0)).2
        nlinarith [hdivQ]
      rw [← hMdiv]
      rw [div_pow, div_pow]
      field_simp
      rw [← pow_add]
      have hexp : 2 * ell + 2 * (1260 - (j + ell)) + 2 * j = 2520 := by omega
      rw [← pow_add, hexp]
      have hpPow : (p : ℚ)^(2 * ell) ≠ 0 := by positivity
      have hcancel : (p : ℚ)^(2 * ell) * (1 / (p : ℚ))^(2 * ell) = 1 := by
        rw [div_pow, one_pow]
        exact mul_div_cancel₀ _ hpPow
      rw [one_pow, mul_one]
      rw [mul_assoc, hcancel, mul_one]

#print axioms Heilbronn.Giraudin.giraudin_joint_depth_probability_le_variable_cutoff

set_option maxHeartbeats 4000000 in
set_option linter.style.haveILetI false in
/-- The auxiliary-prime minor estimate transported to the capped depth of
our actual three-column sample. -/
theorem giraudin_auxiliary_depth_probability_le
    {p q M capQ j : ℕ} [Fact p.Prime] [Fact q.Prime]
    (x : Fin 3 → GaloisField p 3) (hM : 0 < M) (hwidth : p * M < q)
    (hj : j ≤ 1260) (hjpos : 0 < j) (hjcap : j ≤ capQ) :
    let Event : (Fin 3 → Fin 1260 → Fin M) → Prop := fun a =>
      j ≤ integerMatrixMinorDepth q capQ
        (giraudinSampleIntegerMatrix x ((p : ℤ) * q) a)
    letI : DecidablePred Event := Classical.decPred _
    (Fintype.card {a // Event a} : ℚ) / (M : ℚ)^3780 ≤
      1 / (M : ℚ)^(2 * j) := by
  classical
  let EventU : (Fin 3 → Fin 1260 → Fin M) → Prop := fun a =>
    j ≤ integerMatrixMinorDepth q capQ
      (giraudinSampleIntegerMatrix x ((p : ℤ) * q) a)
  letI : DecidablePred EventU := Classical.decPred _
  dsimp only
  change (Fintype.card {a // EventU a} : ℚ) / (M : ℚ)^3780 ≤ _
  let EventS : (Fin 1260 → Fin M) → (Fin 2 → Fin 1260 → Fin M) → Prop :=
    fun first rest =>
      ∀ r s u v, r ≠ s → u ≠ v →
        (q ^ j : ℤ) ∣ (integerDigitEvaluationMatrix 1260 ((p : ℤ) * q)
          (giraudinSampleDigits x (giraudinJoinFirst first rest)) r u *
         integerDigitEvaluationMatrix 1260 ((p : ℤ) * q)
          (giraudinSampleDigits x (giraudinJoinFirst first rest)) s v -
         integerDigitEvaluationMatrix 1260 ((p : ℤ) * q)
          (giraudinSampleDigits x (giraudinJoinFirst first rest)) r v *
         integerDigitEvaluationMatrix 1260 ((p : ℤ) * q)
          (giraudinSampleDigits x (giraudinJoinFirst first rest)) s u)
  let EventPair : (Fin 1260 → Fin M) × (Fin 2 → Fin 1260 → Fin M) → Prop :=
    fun z => EventS z.1 z.2
  letI : DecidablePred EventPair := Classical.decPred _
  let e : (Fin 3 → Fin 1260 → Fin M) ≃
      ((Fin 1260 → Fin M) × (Fin 2 → Fin 1260 → Fin M)) := {
    toFun := fun a => ⟨a 0, fun i t => a i.succ t⟩
    invFun := fun z => Fin.cases z.1 (fun i => z.2 i)
    left_inv := by intro a; funext i; fin_cases i <;> rfl
    right_inv := by intro z; cases z; rfl }
  have hevent : ∀ a, EventU a ↔ EventS (e a).1 (e a).2 := by
    intro a
    change j ≤ integerMatrixMinorDepth q capQ
      (integerDigitEvaluationMatrix 1260 ((p : ℤ) * q)
        (giraudinSampleDigits x (giraudinJoinFirst (a 0) (fun i t => a i.succ t)))) ↔ _
    have htail := integerMatrixMinorDepth_tail_iff q capQ j
      (integerDigitEvaluationMatrix 1260 ((p : ℤ) * q)
        (giraudinSampleDigits x (giraudinJoinFirst (a 0) (fun i t => a i.succ t))) )
      hjcap
    simpa [EventS, e] using htail.symm
  let es : {a // EventU a} ≃
      Σ first : Fin 1260 → Fin M, {rest : Fin 2 → Fin 1260 → Fin M // EventPair (first, rest)} := {
    toFun := fun a => ⟨(e a.1).1, ⟨(e a.1).2, (hevent a.1).mp a.2⟩⟩
    invFun := fun z => ⟨e.symm ⟨z.1, z.2.1⟩, (hevent _).mpr z.2.2⟩
    left_inv := by intro a; apply Subtype.ext; simp
    right_inv := by
      intro z
      cases z with
      | mk first rest =>
        cases rest with
        | mk rest hrest =>
          apply Sigma.ext
          · simp [e]
          · apply heq_of_eq
            apply Subtype.ext
            simp [e] }
  have hcard := Fintype.card_congr es
  have hprob := giraudin_integer_minor_event_global_probability_le
    (p := p) (q := q) (M := M) (j := j) x hM hwidth hj hjpos
    (lt_of_le_of_lt (Nat.le_mul_of_pos_right p hM) hwidth)
  change (Fintype.card {a // EventU a} : ℚ) / (M : ℚ)^3780 ≤ _
  rw [hcard]
  simpa [EventPair, EventS] using hprob

#print axioms Heilbronn.Giraudin.giraudin_auxiliary_depth_probability_le

set_option maxHeartbeats 1000000 in
set_option linter.style.haveILetI false in
/-- The joint-depth event is dominated by its auxiliary-only tail, without
any deep source-cutoff assumption. -/
theorem giraudin_joint_depth_probability_le_of_auxiliary
    {p q M capP capQ i j B₂ : ℕ} [Fact p.Prime] [Fact q.Prime]
    (x : Fin 3 → GaloisField p 3) (hM : 0 < M) (hwidth : p * M < q)
    (hj : j ≤ 1260) (hjpos : 0 < j) (hjcap : j ≤ capQ) :
    let Event : (Fin 3 → Fin 1260 → Fin M) → Prop := fun a =>
      i ≤ integerMatrixMinorDepth p capP
          (giraudinSampleIntegerMatrix x ((p : ℤ) * B₂) a) ∧
      j ≤ integerMatrixMinorDepth q capQ
          (giraudinSampleIntegerMatrix x ((p : ℤ) * q) a)
    letI : DecidablePred Event := Classical.decPred _
    (Fintype.card {a // Event a} : ℚ) / (M : ℚ)^3780 ≤
      1 / (M : ℚ)^(2 * j) := by
  classical
  let EventJ : (Fin 3 → Fin 1260 → Fin M) → Prop := fun a =>
    i ≤ integerMatrixMinorDepth p capP
        (giraudinSampleIntegerMatrix x ((p : ℤ) * B₂) a) ∧
      j ≤ integerMatrixMinorDepth q capQ
        (giraudinSampleIntegerMatrix x ((p : ℤ) * q) a)
  let EventA : (Fin 3 → Fin 1260 → Fin M) → Prop := fun a =>
    j ≤ integerMatrixMinorDepth q capQ
      (giraudinSampleIntegerMatrix x ((p : ℤ) * q) a)
  letI : DecidablePred EventJ := Classical.decPred _
  letI : DecidablePred EventA := Classical.decPred _
  have haux := giraudin_auxiliary_depth_probability_le
    (p := p) (q := q) (M := M) (capQ := capQ) (j := j)
    x hM hwidth hj hjpos hjcap
  have hcard : Fintype.card {a // EventJ a} ≤ Fintype.card {a // EventA a} := by
    apply Fintype.card_le_of_injective (fun z : {a // EventJ a} =>
      (⟨z.1, z.2.2⟩ : {a // EventA a}))
    intro z w h
    have hv : z.1 = w.1 := congrArg (fun t : {a // EventA a} => t.1) h
    exact Subtype.ext hv
  have hden : (0 : ℚ) < (M : ℚ)^3780 := by positivity
  have haux' : (Fintype.card {a // EventA a} : ℚ) ≤
      (1 / (M : ℚ)^(2 * j)) * (M : ℚ)^3780 := by
    rw [div_le_iff₀ hden] at haux
    exact haux
  change (Fintype.card {a // EventJ a} : ℚ) / (M : ℚ)^3780 ≤ _
  rw [div_le_iff₀ hden]
  calc
    (Fintype.card {a // EventJ a} : ℚ) ≤
        (Fintype.card {a // EventA a} : ℚ) := by exact_mod_cast hcard
    _ ≤ (1 / (M : ℚ)^(2 * j)) * (M : ℚ)^3780 := haux'

#print axioms Heilbronn.Giraudin.giraudin_joint_depth_probability_le_of_auxiliary

set_option linter.style.haveILetI false in
/-- The zero-auxiliary-level joint event has the trivial normalized
probability bound, recorded in the same cardinality format as the positive
level tail estimates. -/
theorem giraudin_joint_depth_probability_le_one
    {p q M capP capQ i B₂ : ℕ} [Fact p.Prime]
    (x : Fin 3 → GaloisField p 3) (hM : 0 < M) :
    let Event : (Fin 3 → Fin 1260 → Fin M) → Prop := fun a =>
      i ≤ integerMatrixMinorDepth p capP
          (giraudinSampleIntegerMatrix x ((p : ℤ) * B₂) a) ∧
      0 ≤ integerMatrixMinorDepth q capQ
          (giraudinSampleIntegerMatrix x ((p : ℤ) * q) a)
    letI : DecidablePred Event := Classical.decPred _
    (Fintype.card {a // Event a} : ℚ) / (M : ℚ)^3780 ≤ 1 := by
  classical
  let Event : (Fin 3 → Fin 1260 → Fin M) → Prop := fun a =>
    i ≤ integerMatrixMinorDepth p capP
        (giraudinSampleIntegerMatrix x ((p : ℤ) * B₂) a) ∧
      0 ≤ integerMatrixMinorDepth q capQ
        (giraudinSampleIntegerMatrix x ((p : ℤ) * q) a)
  letI : DecidablePred Event := Classical.decPred _
  have hcard : Fintype.card {a // Event a} ≤ Fintype.card (Fin 3 → Fin 1260 → Fin M) :=
    Fintype.card_le_of_injective (fun z : {a // Event a} => z.1) (by
      intro z w h
      exact Subtype.ext h)
  have hden : (0 : ℚ) < (M : ℚ)^3780 := by positivity
  rw [div_le_iff₀ hden]
  have hcardQ : (Fintype.card {a // Event a} : ℚ) ≤ (M : ℚ)^3780 := by
    calc
      (Fintype.card {a // Event a} : ℚ) ≤
          (Fintype.card (Fin 3 → Fin 1260 → Fin M) : ℚ) := by exact_mod_cast hcard
      _ = ((M ^ 1260) ^ 3 : ℕ) := by simp
      _ = (M : ℚ)^3780 := by
        exact_mod_cast (show (M ^ 1260) ^ 3 = M ^ 3780 by
          calc
            (M ^ 1260) ^ 3 = M ^ (1260 * 3) := (pow_mul M 1260 3).symm
            _ = M ^ 3780 := by norm_num)
  nlinarith

#print axioms Heilbronn.Giraudin.giraudin_joint_depth_probability_le_one

set_option maxRecDepth 10000 in
set_option exponentiation.threshold 5000 in
set_option linter.style.haveILetI false in
/-- Joint tails of the actual source and auxiliary sampled matrices: use the
auxiliary marginal when its level dominates, and the variable-cutoff lift when
the source level exceeds it. -/
theorem giraudin_actual_joint_depth_probability_le
    {p q M capP capQ i j B₂ : ℕ} [Fact p.Prime] [Fact q.Prime]
    (x : Fin 3 → GaloisField p 3) (hM : 0 < M) (hx : x 0 ≠ 0)
    (hwidth : p * M < q) (hi : i ≤ 1260) (hj : j ≤ 1260)
    (hicap : i ≤ capP) (hjcap : j ≤ capQ)
    (hdiv : p ∣ M) (hB : ¬ p ∣ B₂) :
    let Event : (Fin 3 → Fin 1260 → Fin M) → Prop := fun u =>
      i ≤ integerMatrixMinorDepth p capP
        (giraudinSampleIntegerMatrix x ((p : ℤ) * B₂) u) ∧
      j ≤ integerMatrixMinorDepth q capQ
        (giraudinSampleIntegerMatrix x ((p : ℤ) * q) u)
    (Fintype.card {u // Event u} : ℚ) / (M : ℚ)^3780 ≤
      (1 / (M : ℚ))^(2 * j) * (1 / (p : ℚ))^(2 * (i - j - 1)) := by
  classical
  let Event : (Fin 3 → Fin 1260 → Fin M) → Prop := fun u =>
    i ≤ integerMatrixMinorDepth p capP
      (giraudinSampleIntegerMatrix x ((p : ℤ) * B₂) u) ∧
    j ≤ integerMatrixMinorDepth q capQ
      (giraudinSampleIntegerMatrix x ((p : ℤ) * q) u)
  have hcard := Heilbronn.Giraudin.Moment.subtype_card_eq_of_decidable Event
    (Classical.decPred _) (by infer_instance)
  by_cases hij : j < i
  · have hcut : j + (i - j - 1) + 1 ≤ i := by omega
    have hphase : j + (i - j - 1) ≤ 1260 := by omega
    have h := giraudin_joint_depth_probability_le_variable_cutoff
      (p := p) (q := q) (M := M) (K := i) (capP := capP) (capQ := capQ)
      (j := j) (ell := i - j - 1) x B₂ hM hx hwidth hicap hjcap
      hcut hphase hdiv hB
    dsimp only
    rw [← hcard]
    simpa only [Event] using h
  · have hij' : i ≤ j := by omega
    by_cases hjpos : 0 < j
    · have h := giraudin_joint_depth_probability_le_of_auxiliary
        (p := p) (q := q) (M := M) (capP := capP) (capQ := capQ)
        (i := i) (j := j) (B₂ := B₂) x hM hwidth hj hjpos hjcap
      have hpow : (i - j - 1) = 0 := by omega
      have hEq : (1 / (M : ℚ))^(2 * j) *
          (1 / (p : ℚ))^(2 * (i - j - 1)) =
          1 / (M : ℚ)^(2 * j) := by
        rw [hpow, pow_zero, mul_one, div_pow]
        simp
      have h' : (Fintype.card {u // Event u} : ℚ) / (M : ℚ)^3780 ≤
          1 / (M : ℚ)^(2 * j) := by
        rw [← hcard]
        simpa only [Event] using h
      change (Fintype.card {u // Event u} : ℚ) / (M : ℚ)^3780 ≤ _
      rw [hEq]
      exact h'
    · have hjzero : j = 0 := by omega
      have hizero : i = 0 := by omega
      subst j
      subst i
      have h := giraudin_joint_depth_probability_le_one
        (p := p) (q := q) (M := M) (capP := capP) (capQ := capQ)
        (i := 0) (B₂ := B₂) x hM
      have h' : (Fintype.card {u // Event u} : ℚ) / (M : ℚ)^3780 ≤ 1 := by
        rw [← hcard]
        simpa only [Event] using h
      have hEq : (1 / (M : ℚ))^(2 * 0) *
          (1 / (p : ℚ))^(2 * (0 - 0 - 1)) = 1 := by norm_num
      change (Fintype.card {u // Event u} : ℚ) / (M : ℚ)^3780 ≤ _
      rw [hEq]
      exact h'

#print axioms Heilbronn.Giraudin.giraudin_actual_joint_depth_probability_le

set_option maxRecDepth 10000 in
set_option exponentiation.threshold 5000 in
set_option linter.style.haveILetI false in
/-- Actual joint tails give every probability estimate needed by the
uniform truncated sampled divisor moment. -/
theorem giraudin_sample_depth_moment_le_actual_joint_tails
    {p q M capP capQ : ℕ} [Fact p.Prime] [Fact q.Prime]
    (x : Fin 3 → GaloisField p 3) (B₂ : ℕ)
    (hM : 0 < M) (hx : x 0 ≠ 0) (hwidth : p * M < q)
    (hdiv : p ∣ M) (hB : ¬ p ∣ B₂)
    (k l Q R : ℕ) (hk : k ≤ 1261) (hl : l ≤ 1261)
    (hcapP : k ≤ capP + 1) (hcapQ : l ≤ capQ + 1) :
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
        ((Q : ℝ)^i * (R : ℝ)^j) *
          (((1 / (M : ℚ))^(2 * j) *
            (1 / (p : ℚ))^(2 * (i - j - 1)) : ℚ) : ℝ) := by
  classical
  let tailQ : ℕ → ℕ → ℚ := fun i j =>
    (1 / (M : ℚ))^(2 * j) * (1 / (p : ℚ))^(2 * (i - j - 1))
  apply giraudin_sample_depth_moment_le_of_joint_probabilities
    (p := p) (q := q) (M := M) (capP := capP) (capQ := capQ)
    x B₂ (N := M^3780) rfl k l Q R tailQ
  intro i hi j hj
  have hii : i ≤ 1260 := by have := Finset.mem_range.mp hi; omega
  have hjj : j ≤ 1260 := by have := Finset.mem_range.mp hj; omega
  have hici : i ≤ capP := by have := Finset.mem_range.mp hi; omega
  have hjcj : j ≤ capQ := by have := Finset.mem_range.mp hj; omega
  have hbound := giraudin_actual_joint_depth_probability_le
    (p := p) (q := q) (M := M) (capP := capP) (capQ := capQ)
    (i := i) (j := j) (B₂ := B₂) x hM hx hwidth hii hjj hici hjcj hdiv hB
  have hden : ((M^3780 : ℕ) : ℚ) = (M : ℚ)^3780 := by norm_cast
  have hbound' :
      (Fintype.card {u : Fin 3 → Fin 1260 → Fin M //
        i ≤ integerMatrixMinorDepth p capP
          (giraudinSampleIntegerMatrix x ((p : ℤ) * B₂) u) ∧
        j ≤ integerMatrixMinorDepth q capQ
          (giraudinSampleIntegerMatrix x ((p : ℤ) * q) u)} : ℚ) /
        ((M^3780 : ℕ) : ℚ) ≤ tailQ i j := by
    rw [hden]
    simpa only [tailQ] using hbound
  exact hbound'

#print axioms Heilbronn.Giraudin.giraudin_sample_depth_moment_le_actual_joint_tails

end Heilbronn.Giraudin



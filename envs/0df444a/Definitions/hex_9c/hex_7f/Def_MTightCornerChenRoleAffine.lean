-- Prove2me | Definitions.hex_9c.hex_7f.Def_MTightCornerChenRoleAffine
-- name    : MTightCornerChenRoleAffine
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T19:43:04.523157+00:00
-- url     : https://prove2.me/theorems/9c7fb831-4994-5a89-984f-53a379b9a65f
-- title:
--   Matroid prophet module Submission.TightCorner.ChenRoleAffine
-- statement:
--   Module `Submission.TightCorner.ChenRoleAffine` of the one-sample matroid prophet construction (mvp593/math matroid-prophet, crest package), retargeted to Lean v4.33.1.
-- source:
--   mvp593/math matroid-prophet/crest/package/Submission/TightCorner/ChenRoleAffine.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1.

import Definitions.hex_07.hex_a4.Def_MTightCornerChenFreezeSupports
import Definitions.hex_9d.hex_d7.Def_MTightCornerChenChronStreams
import Definitions.hex_1e.hex_12.Def_MTightCornerChenScoreSigns
import Definitions.hex_04.hex_22.Def_MTightCornerRecordSignPatterns
import Definitions.hex_3b.hex_5b.Def_MOAIProbabilityMatroidProphetResidualEncoding

/-! Chen's two affine tests for a *fixed* six-role assignment. The only real
coordinates are the active generators and phase witnesses. In particular an
omitted generator, whose parity need not be fixed, has no second-stream cost. -/

namespace TightCorner
open Set OAI.MatroidProphet OAI.MatroidProphet.Pivots

/-- The clock and the marks may vary with the realization. The linear forms
are chosen before those data, depending only on the labels, prefixes and roles. -/
theorem chen_role_affine {n : ℕ} {a : ℤ} {ε : Fin 2} {G Z I L : Type*}
    [Fintype G] [Fintype Z] [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
    (M : Matroid (Fin n)) (hE : M.E = univ) (fallback : Fin n)
    (F : ℤ → Set (Fin n)) (K : ParityWindow a ε → Set (Fin n))
    (label : L → Fin n) (hl : Function.Injective label)
    (gi : G → L) (zi : Z → L) (hmov : Function.Injective (Sum.elim gi zi))
    (test : I → Fin n) (role : L → Fin 6) (hz : ∀ j, role (zi j) = 5) :
    let g := label ∘ gi
    let z := label ∘ zi
    let d := recordSixRoleResidualDimension role
    let old₁ := fun k : IntWindow a => F k.val
    let old₂ := phaseOld (fun b : ParityWindow a ε => F b.val.val) K
    ∃ v : Fin 2 × I → (Fin d → ℝ) →ₗ[ℝ] ℝ, ∃ c : Fin 2 × I → ℝ,
      ∀ (ν : G → ℤ) (hν : ∀ i, a ≤ ν i ∧ ν i ≤ 0) (hgap : ∀ i, ν i ≠ a + 1)
        (β : Z → ParityWindow a ε) (kept : G → Bool),
        (∀ i, role (gi i) = if ν i = a then 1 else
          if kept i then (if ν i % 2 = (ε.val : ℤ) then 2 else 3) else 4) →
        let t₁ := chenFirstTime (F := F) (a := a) g ν
        let t₂ := chenPhaseTime (F := F) (K := K) g z ν β
        let m₁ := validBirthMark a ε ∘ blockStage old₁ (windowPlacement a ν hν)
        let m₂ := fun p => (ofLex (blockStage old₂
          (phasePlacement (parityPlacement a ε ν hν) β) p)).2
        (∀ i, Sum.inr i ∈ keptOccurrences M (blockLabel old₁ g) t₁) →
        (∀ i, Sum.inr (.inl i) ∈ keptOccurrences M (blockLabel old₂ (Sum.elim g z)) t₂ ↔
          role (gi i) ≠ 4) →
        (∀ j, Sum.inr (.inr j) ∈ keptOccurrences M (blockLabel old₂ (Sum.elim g z)) t₂) →
        ∀ (p₁ : I → ChenFirstOld F a ⊕ G) (p₂ : I → ChenPhaseOld F a ε K ⊕ (G ⊕ Z)),
          (∀ i, IsPivot M (blockLabel old₁ g) t₁ (test i) (p₁ i)) →
          (∀ i, IsPivot M (blockLabel old₂ (Sum.elim g z)) t₂ (test i) (p₂ i)) →
          ∃ x : Fin d → ℝ, ∀ i,
            (if m₁ (p₁ i) then 0 < v (0, i) x + c (0, i) else v (0, i) x + c (0, i) < 0) ∧
            (if m₂ (p₂ i) then 0 < v (1, i) x + c (1, i) else v (1, i) x + c (1, i) < 0) := by
  classical
  intro g z d old₁ old₂
  dsimp only [d]
  let A := recordSixRoleAssignmentClass role 2 ∪ recordSixRoleAssignmentClass role 3 ∪
    recordSixRoleAssignmentClass role 4 ∪ recordSixRoleAssignmentClass role 5
  let e : A ≃ Fin (recordSixRoleResidualDimension role) :=
    (Fintype.equivFin A).trans (finCongr (Fintype.card_coe A))
  let coord (j : L) := if h : j ∈ A then some (e ⟨j, h⟩) else none
  let t₁₀ := chenFirstTime (F := F) (a := a) g (fun _ => a)
  -- A constant second-stream clock is only used on old occurrences.
  let t₂₀ := chenPhaseTime (F := F) (K := K) g (fun _ : Empty => fallback)
    (fun _ => a) (fun x => x.elim)
  let i₁ : ChenFirstOld F a ⊕ G → Option (Fin (recordSixRoleResidualDimension role)) :=
    Sum.elim (fun _ => none) (coord ∘ gi)
  let i₂ : ChenPhaseOld F a ε K ⊕ (G ⊕ Z) → Option (Fin (recordSixRoleResidualDimension role)) :=
    Sum.elim (fun _ => none) (coord ∘ Sum.elim gi zi)
  let c₁ : ChenFirstOld F a ⊕ G → ℝ := Sum.elim
    (fun o => chenSignedPower (validBirthMark a ε (blockOldStage o)) (t₁₀ (.inl o)))
    (fun i => chenSignedPower false (t₁₀ (.inr i)))
  let c₂ : ChenPhaseOld F a ε K ⊕ (G ⊕ Z) → ℝ := Sum.elim
    (fun o => chenSignedPower (ofLex (blockOldStage o)).2 (t₂₀ (.inl o)))
    (Sum.elim (fun i => chenSignedPower true (t₂₀ (.inr (.inl i)))) (fun _ => 0))
  let b₁ : ChenFirstOld F a ⊕ G → ℝ := Sum.elim (fun _ => 0)
    (fun i => chenFirstActiveCoefficient (role (gi i)))
  let b₂ : ChenPhaseOld F a ε K ⊕ (G ⊕ Z) → ℝ := Sum.elim (fun _ => 0)
    (Sum.elim (fun i => chenSecondActiveCoefficient (8 * n) (role (gi i))) (fun _ => -1))
  let keep₂ : Finset (G ⊕ Z) := Finset.univ.filter (Sum.elim (fun i => role (gi i) ≠ 4) (fun _ => True))
  obtain ⟨v₁, k₁, hv₁⟩ := chen_frozen_stream_affine M fallback
    (blockOldLabel (F := fun k : IntWindow a => F k.val)) g test Finset.univ
    (fun _ => by simp [hE]) i₁ b₁ c₁
  obtain ⟨v₂, k₂, hv₂⟩ := chen_frozen_stream_affine M fallback
    (blockOldLabel (F := phaseOld (fun b : ParityWindow a ε => F b.val.val) K))
    (Sum.elim g z) test keep₂ (fun _ => by simp [hE]) i₂ b₂ c₂
  refine ⟨fun s => if s.1 = 0 then v₁ s.2 else v₂ s.2,
    fun s => if s.1 = 0 then k₁ s.2 else k₂ s.2, ?_⟩
  intro ν hν hgap β kept hrole hkeep₁ hkeepG hkeepZ p₁ p₂ hp₁ hp₂
  let t₁ := chenFirstTime (F := F) (a := a) g ν
  let t₂ := chenPhaseTime (F := F) (K := K) g z ν β
  let m₁ := validBirthMark a ε ∘ blockStage (fun k : IntWindow a => F k.val) (windowPlacement a ν hν)
  let m₂ := fun p => (ofLex (blockStage (phaseOld (fun b : ParityWindow a ε => F b.val.val) K)
    (phasePlacement (parityPlacement a ε ν hν) β) p)).2
  let pari (i : G) : Bool := decide (ν i % 2 = (ε.val : ℤ))
  let raw : G ⊕ Z → ℝ := Sum.elim
    (fun i => if kept i then (2 : ℝ) ^ t₁ (.inr i) else chenSignedPower (pari i) (t₁ (.inr i)))
    (fun j => (2 : ℝ) ^ t₂ (.inr (.inr j)))
  let x : Fin (recordSixRoleResidualDimension role) → ℝ :=
    fun u => Function.extend (Sum.elim gi zi) raw (fun _ => 0) (e.symm u).val
  have hex (b : G ⊕ Z) (h : Sum.elim gi zi b ∈ A) :
      x (e ⟨Sum.elim gi zi b, h⟩) = raw b := by
    simp [x, hmov.extend_apply]
  have hmem (j : L) : j ∈ A ↔ role j = 2 ∨ role j = 3 ∨ role j = 4 ∨ role j = 5 := by
    simp [A, recordSixRoleAssignmentClass]
  have hgA (i : G) : gi i ∈ A ↔ ν i ≠ a := by
    rw [hmem, hrole]
    by_cases h : ν i = a
    · simp [h] <;> decide
    · by_cases hp : ν i % 2 = (ε.val : ℤ) <;> by_cases hk : kept i = true <;>
        simp [h, hp, hk] <;> decide
  have hmark (i : G) : m₁ (.inr i) = if ν i = a then false else pari i := by
    change decide (a + 2 ≤ ν i ∧ ν i ≤ 0 ∧ ν i % 2 = (ε.val : ℤ)) = _
    by_cases hi : ν i = a
    · have hn : ¬ a + 2 ≤ ν i := by omega
      simp [hi, hn, show ¬ a + 2 ≤ a by omega]
    · have hs : a + 2 ≤ ν i := by have := (hν i).1; have := hgap i; omega
      simp [hi, hs, (hν i).2, pari]
  let score₁ := pairedPivotScore (fun _ => i₁) (fun _ => b₁) (fun _ => c₁) x 0
  let score₂ := pairedPivotScore (fun _ => i₂) (fun _ => b₂) (fun _ => c₂) x 0
  have hm₁ (o) : score₁ o = chenSignedPower (m₁ o) (t₁ o) := by
    cases o with
    | inl p => rfl
    | inr i =>
      unfold score₁ pairedPivotScore
      simp only [i₁, Sum.elim_inr, Function.comp_apply]
      rw [hmark]
      by_cases hai : ν i = a
      · rw [show coord (gi i) = none by simp [coord, hgA, hai]]
        simp [c₁, t₁₀, t₁, chenFirstTime, hai]
      · have hi := (hgA i).mpr hai
        rw [show coord (gi i) = some (e ⟨gi i, hi⟩) by simp [coord, hi]]
        dsimp only
        rw [show x (e ⟨gi i, hi⟩) = raw (.inl i) from hex (.inl i) hi]
        have h := (chen_active_shared_score (t₁ (.inr i)) (8 * n) (pari i) (kept i)).1
        simpa only [b₁, Sum.elim_inr, raw, Sum.elim_inl, hai, if_false,
          show role (gi i) = if kept i then (if pari i then 2 else 3) else 4 by
            simpa [hai, pari] using hrole i] using h
  have hm₂ (o) (ho : o ∈ keptOccurrences M (blockLabel
      (phaseOld (fun b : ParityWindow a ε => F b.val.val) K) (Sum.elim g z)) t₂) :
      score₂ o = chenSignedPower (m₂ o) (t₂ o) := by
    rcases o with p | (i | j)
    · rfl
    · unfold score₂ pairedPivotScore
      simp only [i₂, Sum.elim_inr, Function.comp_apply, Sum.elim_inl]
      change _ = chenSignedPower true (chenPhaseTime (F := F) (K := K) g z ν β (.inr (.inl i)))
      by_cases hai : ν i = a
      · rw [show coord (gi i) = none by simp [coord, hgA, hai]]
        simp [c₂, t₂₀, t₂, chenPhaseTime, hai]
      · have hi := (hgA i).mpr hai
        rw [show coord (gi i) = some (e ⟨gi i, hi⟩) by simp [coord, hi]]
        dsimp only
        rw [show x (e ⟨gi i, hi⟩) = raw (.inl i) from hex (.inl i) hi]
        have hr : role (gi i) = if kept i then (if pari i then 2 else 3) else 4 := by
          simpa [hai, pari] using hrole i
        have hk : kept i = true := by
          by_contra hn
          have he : role (gi i) = 4 := by simp [hr, hn]
          exact (hkeepG i).mp ho he
        have h := (chen_active_shared_score (t₁ (.inr i)) (8 * n) (pari i) (kept i)).2 hk
        rw [chenPhaseTime_generator_eq g z ν β i (hν i).1]
        simpa [b₂, raw, hr, pari, t₁] using h
    · unfold score₂ pairedPivotScore
      simp only [i₂, Sum.elim_inr, Function.comp_apply]
      change _ = chenSignedPower false (t₂ (.inr (.inr j)))
      have hj : zi j ∈ A := (hmem _).mpr (Or.inr (Or.inr (Or.inr (hz j))))
      rw [show coord (zi j) = some (e ⟨zi j, hj⟩) by simp [coord, hj]]
      dsimp only
      rw [show x (e ⟨zi j, hj⟩) = raw (.inr j) from hex (.inr j) hj]
      simp [b₂, raw, chenSignedPower]
  have hg : Function.Injective g := fun i j h => Sum.inl.inj (hmov (show
    Sum.elim gi zi (.inl i) = Sum.elim gi zi (.inl j) from hl h))
  have hzi : Function.Injective z := fun i j h => Sum.inr.inj (hmov (show
    Sum.elim gi zi (.inr i) = Sum.elim gi zi (.inr j) from hl h))
  have ht₂ := chenPhaseTime_injective (F := F) (K := K) g z ν β hg hzi
  have hkeep₂ (b : G ⊕ Z) : Sum.inr b ∈ keptOccurrences M
      (blockLabel (phaseOld (fun b : ParityWindow a ε => F b.val.val) K) (Sum.elim g z)) t₂ ↔
      b ∈ keep₂ := by
    cases b with
    | inl i => simpa [keep₂] using hkeepG i
    | inr j => simpa [keep₂] using hkeepZ j
  let R₁ : Finset I := Finset.univ.filter (fun i => m₁ (p₁ i) = true)
  let R₂ : Finset I := Finset.univ.filter (fun i => m₂ (p₂ i) = true)
  have ht₁ := chenFirstTime_injective (F := F) g ν hν hg
  have hh₁ := hv₁ t₁ ht₁ (chenFirstTime_strictMono_old g ν)
    (fun i => iff_of_true (hkeep₁ i) (Finset.mem_univ i)) R₁ x p₁ hp₁
    (fun o _ => by change |score₁ o| = _; rw [hm₁, chenSignedPower_abs])
    (fun i => by
      change (if i ∈ R₁ then 0 < score₁ (p₁ i) else score₁ (p₁ i) < 0)
      rw [hm₁]
      simpa [R₁] using chenSignedPower_sign (m₁ (p₁ i)) (t₁ (p₁ i)))
  have hh₂ := hv₂ t₂ ht₂ (chenPhaseTime_strictMono_old g z ν β) hkeep₂ R₂ x p₂ hp₂
    (fun o ho => by change |score₂ o| = _; rw [hm₂ o ho, chenSignedPower_abs])
    (fun i => by
      have hp := (pivot_mem_support_and_max M _ t₂ (fun _ => by simp [hE]) ht₂ (hp₂ i)).1
      change (if i ∈ R₂ then 0 < score₂ (p₂ i) else score₂ (p₂ i) < 0)
      rw [hm₂ _ (mem_occurrenceSupport.mp hp).1]
      simpa [R₂] using chenSignedPower_sign (m₂ (p₂ i)) (t₂ (p₂ i)))
  exact ⟨x, fun i => ⟨by simpa [R₁, m₁] using hh₁ i, by simpa [R₂, m₂] using hh₂ i⟩⟩

end TightCorner



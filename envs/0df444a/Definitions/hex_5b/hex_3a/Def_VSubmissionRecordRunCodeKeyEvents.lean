-- Prove2me | Definitions.hex_5b.hex_3a.Def_VSubmissionRecordRunCodeKeyEvents
-- name    : VSubmissionRecordRunCodeKeyEvents
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T09:04:39.9416+00:00
-- url     : https://prove2.me/theorems/5b3a1b80-a2e0-57f7-b2c9-79037d7fe660
-- title:
--   Van der Waerden module Submission.Record.RunCodeKeyEvents
-- statement:
--   Module `Submission.Record.RunCodeKeyEvents` of the uniform van der Waerden lower-bound construction (anchored repeats; every real coefficient c<1/8 works with a threshold uniform in the number of colors). Definitions and proved lemmas from mvp593/math van-der-waerden, retargeted to Lean v4.33.1.
-- source:
--   mvp593/math van-der-waerden/publish (Apache-2.0). Retargeted v4.34.1->v4.33.1 (Basic imports, ite/dite/prod renames incl. GroupWithZero import, convert and gcongr fixes).

import Definitions.hex_2b.hex_91.Def_VSubmissionRecordShortPeriodEvents
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

namespace OAI.QuantitativeVanDerWaerden

open FiniteProbability

/-- Positions named by any run in a code, independent of the word whose runs
were encoded. This is the local support for the key-only third-family event. -/
noncomputable def runCodePositions {h k M : ℕ} (code : ColoredRunDescriptions h k M) : Finset (Fin k) := by
  classical
  exact Finset.univ.filter fun i => ∃ b, HasRunColor code i b

noncomputable def runCodePositionKeySupport {Key : Type*} [DecidableEq Key] {h k M : ℕ}
    (key : Fin k → Key) (code : ColoredRunDescriptions h k M) : Finset Key := by
  classical
  exact (runCodePositions code).image key

/-- Every code position is prescribed the flip needed to obtain `target`. -/
noncomputable def runCodePositionFlipEvent {Key : Type*} [Fintype Key]
    [DecidableEq Key] {h k M : ℕ} (key : Fin k → Key)
    (code : ColoredRunDescriptions h k M) (target : Bool) : Finset (Key → Bool) := by
  classical
  exact Finset.univ.filter fun ξ =>
    ∀ i b, HasRunColor code i b → ξ (key i) = (if b = target then false else true)

/-- Each run-code flip event is measurable on precisely its used key set. -/
theorem runCodePositionFlipEvent_dependsOn {Key : Type*} [Fintype Key]
    [DecidableEq Key] {h k M : ℕ} (key : Fin k → Key)
    (code : ColoredRunDescriptions h k M) (target : Bool) :
    DependsOn (runCodePositionKeySupport key code)
      (runCodePositionFlipEvent key code target) := by
  classical
  intro ξ η hagree
  simp only [runCodePositionFlipEvent, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor <;> intro h i b hb
  · rw [← hagree (key i) (Finset.mem_image.mpr ⟨i,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨b, hb⟩⟩, rfl⟩)]
    exact h i b hb
  · rw [hagree (key i) (Finset.mem_image.mpr ⟨i,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨b, hb⟩⟩, rfl⟩)]
    exact h i b hb

/-- The key-only low-light cover ranges over run codes with a macroscopic
position support. It does not enumerate full label words or anchors. -/
noncomputable def runCodePositionFlipFamily {Key : Type*} [Fintype Key]
    [DecidableEq Key] {h k M : ℕ} (key : Fin k → Key) (target : Bool) :
    Finset (Key → Bool) := by
  classical
  exact (Finset.univ.filter fun code : ColoredRunDescriptions h k M =>
    2 * (runCodePositions code).card > k).biUnion
      (fun code => runCodePositionFlipEvent key code target)

/-- The position-flip family depends on its key word only through the
pointwise key values. -/
theorem runCodePositionFlipFamily_congr_key
    {Key : Type*} [Fintype Key] [DecidableEq Key] {h k M : ℕ}
    (key key' : Fin k → Key) (target : Bool)
    (hkey : ∀ i, key i = key' i) :
    runCodePositionFlipFamily (h := h) (k := k) (M := M) key target =
      runCodePositionFlipFamily (h := h) (k := k) (M := M) key' target := by
  classical
  ext ξ
  simp [runCodePositionFlipFamily, runCodePositionFlipEvent, hkey]

theorem runCodePositionFlipFamily_mem_of_pointwise_agree
    {Key : Type*} [Fintype Key] [DecidableEq Key] {h k M : ℕ}
    (key : Fin k → Key) (target : Bool) (ξ η : Key → Bool)
    (hag : ∀ i, ξ (key i) = η (key i))
    (hξ : ξ ∈ runCodePositionFlipFamily (h := h) (k := k) (M := M)
      key target) :
    η ∈ runCodePositionFlipFamily (h := h) (k := k) (M := M)
      key target := by
  classical
  change ξ ∈ (Finset.univ.filter fun c : ColoredRunDescriptions h k M =>
    2 * (runCodePositions c).card > k).biUnion
      (fun c => runCodePositionFlipEvent key c target) at hξ
  change η ∈ (Finset.univ.filter fun c : ColoredRunDescriptions h k M =>
    2 * (runCodePositions c).card > k).biUnion
      (fun c => runCodePositionFlipEvent key c target)
  obtain ⟨code, hcode, hevent⟩ := Finset.mem_biUnion.mp hξ
  refine Finset.mem_biUnion.mpr ⟨code, hcode, ?_⟩
  change ξ ∈ Finset.univ.filter _ at hevent
  change η ∈ Finset.univ.filter _
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hevent ⊢
  intro i b hb
  rw [← hag i]
  exact hevent i b hb

/-- A genuine heavy-label coloring and its exact run code place a bad
progression in the key-only family; the original label word disappears from
the event index after this membership step. -/
theorem exactRunCode_bad_mem_positionFlipFamily {L Key : Type*}
    [Fintype Key] [DecidableEq Key] [DecidableEq L]
    {h k M : ℕ} (word : Fin k → L) (key : Fin k → Key) (s : Finset L)
    (code : ColoredRunDescriptions h k M) (color : L → Bool)
    (hcode : ∀ i b, HasRunColor code i b ↔ word i ∈ s ∧ color (word i) = b)
    (target : Bool) (ξ : Key → Bool)
    (hmono : ∀ i, word i ∈ s →
      flipColor (color (word i)) (ξ (key i)) = target)
    (hlarge : 2 * (runCodeHeavyPositions word s).card > k) :
    ξ ∈ runCodePositionFlipFamily (h := h) (k := k) (M := M) key target := by
  classical
  have hpositions : runCodePositions code = runCodeHeavyPositions word s := by
    ext i
    simp only [runCodePositions, runCodeHeavyPositions, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨b, hb⟩
      exact (hcode i b).mp hb |>.1
    · intro hi
      exact ⟨color (word i), (hcode i (color (word i))).2 ⟨hi, rfl⟩⟩
  have hlarge' : 2 * (runCodePositions code).card > k := by
    simpa [hpositions] using hlarge
  have hevent : ξ ∈ runCodePositionFlipEvent key code target := by
    simp only [runCodePositionFlipEvent, Finset.mem_filter, Finset.mem_univ, true_and]
    intro i b hb
    have hcb := (hcode i b).mp hb
    have hflip := (flipColor_eq_target_iff (color (word i)) (ξ (key i)) target).mp
      (hmono i hcb.1)
    simpa [hcb.2] using hflip
  change ξ ∈ (runCodePositionFlipFamily (h := h) (k := k) (M := M) key target)
  change ξ ∈ (Finset.univ.filter fun c : ColoredRunDescriptions h k M =>
    2 * (runCodePositions c).card > k).biUnion
      (fun c => runCodePositionFlipEvent key c target)
  exact Finset.mem_biUnion.mpr ⟨code,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlarge'⟩, hevent⟩

/-- A code event fixes at least one flip bit on every key in its position
support, unless it is empty; conflicts only make the event smaller. -/
theorem runCodePositionFlipEvent_probability_le {Key : Type*} [Fintype Key]
    [DecidableEq Key] {h k M : ℕ} (key : Fin k → Key)
    (code : ColoredRunDescriptions h k M) (target : Bool) (p : ℝ)
    (hp : 0 ≤ p) (hpHalf : p ≤ 1 / 2) :
    prob (bernoulliWeight p) (runCodePositionFlipEvent key code target) ≤
      (1 - p) ^ (runCodePositionKeySupport key code).card := by
  classical
  let support := runCodePositionKeySupport key code
  have hchoose : ∀ a, a ∈ support →
      ∃ i b, HasRunColor code i b ∧ key i = a := by
    intro a ha
    obtain ⟨i, hi, hkey⟩ := Finset.mem_image.mp ha
    have hb : ∃ b, HasRunColor code i b := (Finset.mem_filter.mp hi).2
    exact ⟨i, Classical.choose hb, Classical.choose_spec hb, hkey⟩
  let prescribed : Key → Bool := fun a =>
    if ha : a ∈ support then
      let i := Classical.choose (hchoose a ha)
      let hb := Classical.choose_spec (hchoose a ha)
      let b := Classical.choose hb
      if b = target then false else true
    else false
  have hsub : runCodePositionFlipEvent key code target ⊆
      cylinder support prescribed := by
    intro ξ hξ
    have hξ' := (Finset.mem_filter.mp hξ).2
    rw [mem_cylinder]
    intro a ha
    let i := Classical.choose (hchoose a ha)
    have hi := Classical.choose_spec (hchoose a ha)
    let b := Classical.choose hi
    have hb := Classical.choose_spec hi
    have hkey := hb.2
    have heq := hξ' i b hb.1
    rw [hkey] at heq
    simpa [prescribed, ha, i, hi, b] using heq
  exact (prob_mono (bernoulliWeight_nonneg hp (by linarith)) hsub).trans
    (biased_color_cylinder_probability_le p hp hpHalf support prescribed)

/-- Multiplicity at most two turns a support on more than half the positions
into more than a quarter as many independent keys. -/
theorem runCodePositionKeySupport_gt_quarter {Key : Type*} [DecidableEq Key]
    {h k M : ℕ} (key : Fin k → Key)
    (hmult : ∀ a, (Finset.univ.filter fun i => key i = a).card ≤ 2)
    (code : ColoredRunDescriptions h k M)
    (hlarge : 2 * (runCodePositions code).card > k) :
    (k : ℝ) / 4 < (runCodePositionKeySupport key code).card := by
  have hpos := card_le_two_mul_keys key hmult (runCodePositions code)
  have hkeys : (runCodePositions code).card ≤
      2 * (runCodePositionKeySupport key code).card := by
    simpa [runCodePositionKeySupport] using hpos
  have hk : k < 4 * (runCodePositionKeySupport key code).card := by omega
  have hreal : (k : ℝ) < 4 * (runCodePositionKeySupport key code).card := by exact_mod_cast hk
  nlinarith

/-- Explicit tail for each code in the key-only low-light family. -/
theorem runCodePositionFlipEvent_exp_bound {Key : Type*} [Fintype Key]
    [DecidableEq Key] {h k M : ℕ} (key : Fin k → Key)
    (hmult : ∀ a, (Finset.univ.filter fun i => key i = a).card ≤ 2)
    (code : ColoredRunDescriptions h k M) (target : Bool) (p : ℝ)
    (hp : 0 ≤ p) (hpHalf : p ≤ 1 / 2)
    (hlarge : 2 * (runCodePositions code).card > k) :
    prob (bernoulliWeight p) (runCodePositionFlipEvent key code target) ≤
      Real.exp (-p * (k : ℝ) / 4) := by
  calc
    _ ≤ (1 - p) ^ (runCodePositionKeySupport key code).card :=
      runCodePositionFlipEvent_probability_le key code target p hp hpHalf
    _ ≤ Real.exp (-p * (runCodePositionKeySupport key code).card) :=
      one_sub_pow_le_exp_neg hpHalf _
    _ ≤ Real.exp (-p * (k : ℝ) / 4) := by
      apply Real.exp_le_exp.mpr
      have hs := runCodePositionKeySupport_gt_quarter key hmult code hlarge
      have hprod : 0 ≤ p * ((runCodePositionKeySupport key code).card - (k : ℝ) / 4) :=
        mul_nonneg hp (by exact_mod_cast (sub_nonneg.mpr hs.le))
      nlinarith

/-- Union bound for the key-only event family: its entropy is the run-code
count alone, with no factor for full-label words. -/
theorem runCodePositionFlipFamily_probability_le {Key : Type*} [Fintype Key]
    [DecidableEq Key] {h k M : ℕ} (key : Fin k → Key)
    (hmult : ∀ a, (Finset.univ.filter fun i => key i = a).card ≤ 2)
    (target : Bool) (p : ℝ) (hp : 0 ≤ p) (hpHalf : p ≤ 1 / 2) :
    prob (bernoulliWeight p) (runCodePositionFlipFamily (h := h) (k := k) (M := M) key target) ≤
      ((2 * h * k * k + 1 : ℕ) ^ M : ℝ) * Real.exp (-p * (k : ℝ) / 4) := by
  classical
  let codes := Finset.univ.filter fun code : ColoredRunDescriptions h k M =>
    2 * (runCodePositions code).card > k
  change prob (bernoulliWeight p)
    (codes.biUnion fun code => runCodePositionFlipEvent key code target) ≤ _
  have hunion := prob_biUnion_le (bernoulliWeight_nonneg hp (by linarith)) codes
    (fun code => runCodePositionFlipEvent key code target)
  have hterms : ∀ code ∈ codes,
      prob (bernoulliWeight p) (runCodePositionFlipEvent key code target) ≤
        Real.exp (-p * (k : ℝ) / 4) := by
    intro code hc
    exact runCodePositionFlipEvent_exp_bound key hmult code target p hp hpHalf
      (Finset.mem_filter.mp hc).2
  have hsum := Finset.sum_le_sum fun code hc => hterms code hc
  have hcard : (codes.card : ℝ) ≤ ((2 * h * k * k + 1 : ℕ) ^ M : ℝ) := by
    calc
      (codes.card : ℝ) ≤ Fintype.card (ColoredRunDescriptions h k M) := by
        exact_mod_cast (Finset.card_le_univ codes)
      _ = ((2 * h * k * k + 1 : ℕ) ^ M : ℝ) := by
        exact_mod_cast coloredRunDescriptions_card h k M
  calc
    _ ≤ ∑ code ∈ codes, prob (bernoulliWeight p)
        (runCodePositionFlipEvent key code target) := hunion
    _ ≤ ∑ _code ∈ codes, Real.exp (-p * (k : ℝ) / 4) := hsum
    _ = (codes.card : ℝ) * Real.exp (-p * (k : ℝ) / 4) := by simp
    _ ≤ ((2 * h * k * k + 1 : ℕ) ^ M : ℝ) * Real.exp (-p * (k : ℝ) / 4) :=
      mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le

/-- A union over a finite family of key words pays only the key-word
entropy and the run-code entropy; there is no full-label-word factor. -/
theorem runCodePositionFlip_keyWords_union_exp_bound {Key : Type*} [Fintype Key]
    [DecidableEq Key] {h k M : ℕ} (keyWords : Finset (Fin k → Key))
    (hmult : ∀ key ∈ keyWords, ∀ a,
      (Finset.univ.filter fun i => key i = a).card ≤ 2)
    (target : Bool) (p : ℝ) (hp : 0 ≤ p) (hpHalf : p ≤ 1 / 2)
    (hN : 0 < keyWords.card)
    (hmargin : Real.log (keyWords.card : ℝ) + (M : ℝ) *
      Real.log ((2 * h * k * k + 1 : ℕ) : ℝ) ≤ p * k / 8) :
    prob (bernoulliWeight p)
      (keyWords.biUnion fun key =>
        runCodePositionFlipFamily (h := h) (k := k) (M := M) key target) ≤
      Real.exp (-p * k / 8) := by
  classical
  have hunion := prob_biUnion_le (bernoulliWeight_nonneg hp (by linarith)) keyWords
    (fun key => runCodePositionFlipFamily (h := h) (k := k) (M := M) key target)
  have hterms : ∀ key ∈ keyWords,
      prob (bernoulliWeight p)
        (runCodePositionFlipFamily (h := h) (k := k) (M := M) key target) ≤
      ((2 * h * k * k + 1 : ℕ) ^ M : ℝ) * Real.exp (-p * k / 4) := by
    intro key hk
    exact runCodePositionFlipFamily_probability_le key (hmult key hk) target p hp hpHalf
  have hsum := Finset.sum_le_sum fun key hk => hterms key hk
  calc
    _ ≤ ∑ key ∈ keyWords, prob (bernoulliWeight p)
        (runCodePositionFlipFamily (h := h) (k := k) (M := M) key target) := hunion
    _ ≤ ∑ _key ∈ keyWords,
        ((2 * h * k * k + 1 : ℕ) ^ M : ℝ) * Real.exp (-p * k / 4) := hsum
    _ = (keyWords.card : ℝ) * ((2 * h * k * k + 1 : ℕ) ^ M : ℝ) *
        Real.exp (-p * k / 4) := by simp [mul_assoc]
    _ ≤ Real.exp (-p * k / 8) := by
      exact runCode_total_entropy_absorb keyWords.card h k M p hN hmargin

end OAI.QuantitativeVanDerWaerden



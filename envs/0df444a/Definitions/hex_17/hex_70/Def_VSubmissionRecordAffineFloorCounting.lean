-- Prove2me | Definitions.hex_17.hex_70.Def_VSubmissionRecordAffineFloorCounting
-- name    : VSubmissionRecordAffineFloorCounting
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T08:18:46.842047+00:00
-- url     : https://prove2.me/theorems/17702517-2fdf-5e2c-abcc-1112bf8a61a7
-- title:
--   Van der Waerden module Submission.Record.AffineFloorCounting
-- statement:
--   Module `Submission.Record.AffineFloorCounting` of the uniform van der Waerden lower-bound construction (anchored repeats; every real coefficient c<1/8 works with a threshold uniform in the number of colors). Definitions and proved lemmas from mvp593/math van-der-waerden, retargeted to Lean v4.33.1.
-- source:
--   mvp593/math van-der-waerden/publish (Apache-2.0). Retargeted v4.34.1->v4.33.1 (Basic imports, ite/dite/prod renames incl. GroupWithZero import, convert and gcongr fixes).

import Definitions.hex_31.hex_ee.Def_VSubmissionRecordQuadraticBandCounting
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

namespace OAI.QuantitativeVanDerWaerden

open Arrangement

def AffineForm.shiftBy {e : ℕ} (f : AffineForm e) (c : ℝ) : AffineForm e :=
  ⟨f.linear, f.constant + c⟩

def AffineForm.subForm {e : ℕ} (f g : AffineForm e) : AffineForm e :=
  ⟨fun i => f.linear i - g.linear i, f.constant - g.constant⟩

theorem AffineForm.eval_subForm {e : ℕ} (f g : AffineForm e) (x : Fin e → ℝ) :
    (f.subForm g).eval x = f.eval x - g.eval x := by
  simp only [AffineForm.subForm, AffineForm.eval, sub_mul]
  rw [Finset.sum_sub_distrib]
  ring

theorem AffineForm.eval_shiftBy {e : ℕ} (f : AffineForm e) (c : ℝ)
    (x : Fin e → ℝ) : (f.shiftBy c).eval x = f.eval x + c := by
  simp [AffineForm.shiftBy, AffineForm.eval]
  ring

/-- Homogeneous coefficients for the comparison `b + 1 - f(x) > 0` used to
recover the integer floor of an affine form. -/
def affineFloorThresholdCoefficients {e k B : ℕ}
    (f : Fin k → AffineForm e) (i : Fin k × Fin B) : Fin (e + 1) → ℝ :=
  Arrangement.liftedCoefficients
    { linear := fun n => -(f i.1).linear n
      constant := (i.2.val : ℝ) + 1 - (f i.1).constant }

theorem linearValue_affineFloorThresholdCoefficients {e k B : ℕ}
    (f : Fin k → AffineForm e) (j : Fin k) (b : Fin B) (x : Fin e → ℝ) :
    Arrangement.linearValue (affineFloorThresholdCoefficients f (j, b))
      (Arrangement.liftedPoint x) = (b.val : ℝ) + 1 - (f j).eval x := by
  dsimp [affineFloorThresholdCoefficients]
  rw [Arrangement.linearValue_lift]
  simp [AffineForm.eval]
  ring

/-- Affine floor words on an arbitrary parameter subset are counted by the
sign cells of their integer-threshold arrangement. The bound includes all
faces and is independent of whether the parameter subset is convex. -/
theorem exists_affineFloorWord_family {e k B : ℕ}
    (f : Fin k → AffineForm e) (D : Set (Fin e → ℝ))
    (hbound : ∀ x ∈ D, ∀ j, 0 ≤ (f j).eval x ∧ (f j).eval x ≤ (B : ℝ)) :
    ∃ W : Finset (Fin k → ℤ),
      (∀ x ∈ D, (fun j => Int.floor ((f j).eval x)) ∈ W) ∧
      W.card ≤ (e + 2) ^ 2 * (k * B + 1) ^ (2 * (e + 1)) := by
  classical
  let coeff : (Fin k × Fin B) → Fin (e + 1) → ℝ :=
    affineFloorThresholdCoefficients f
  let supports := Arrangement.thresholdFamily coeff
  let realized := supports.filter fun t =>
    ∃ x ∈ D, ∀ i, i ∈ t ↔
      0 < Arrangement.linearValue (coeff i) (Arrangement.liftedPoint x)
  have hrealized (t : realized) : ∃ x ∈ D, ∀ i,
      i ∈ t.val ↔ 0 < Arrangement.linearValue (coeff i) (Arrangement.liftedPoint x) :=
    (Finset.mem_filter.mp t.property).2
  choose x hx hs using hrealized
  let W := realized.attach.image (fun t =>
    fun j => Int.floor ((f j).eval (x t)))
  refine ⟨W, ?_, ?_⟩
  · intro y hy
    let support := Finset.univ.filter fun i : Fin k × Fin B =>
      0 < Arrangement.linearValue (coeff i) (Arrangement.liftedPoint y)
    have hsupportMem : support ∈ supports :=
      (Arrangement.mem_thresholdFamily coeff support).2
        ⟨Arrangement.liftedPoint y, fun i => by simp [support]⟩
    have hrealizedMem : support ∈ realized := by
      apply Finset.mem_filter.mpr
      refine ⟨hsupportMem, y, hy, ?_⟩
      intro i
      simp [support]
    let t : realized := ⟨support, hrealizedMem⟩
    have hword : (fun j => Int.floor ((f j).eval y)) =
        (fun j => Int.floor ((f j).eval (x t))) := by
      funext j
      apply floor_eq_of_strict_upper_thresholds (hbound y hy j) (hbound (x t) (hx t) j)
      intro b
      have hleft : (j, b) ∈ t.val ↔
          0 < Arrangement.linearValue (coeff (j, b))
            (Arrangement.liftedPoint (x t)) := hs t (j, b)
      have hright : (j, b) ∈ support ↔
          0 < Arrangement.linearValue (coeff (j, b)) (Arrangement.liftedPoint y) := by
        simp [support]
      have hsame : (j, b) ∈ t.val ↔ (j, b) ∈ support := Iff.rfl
      have hleft' : (j, b) ∈ t.val ↔
          0 < (b.val : ℝ) + 1 - (f j).eval (x t) := by
        simpa only [coeff, linearValue_affineFloorThresholdCoefficients] using hleft
      have hright' : (j, b) ∈ support ↔
          0 < (b.val : ℝ) + 1 - (f j).eval y := by
        simpa only [coeff, linearValue_affineFloorThresholdCoefficients] using hright
      have hcmp :
          (0 < (b.val : ℝ) + 1 - (f j).eval y) ↔
          (0 < (b.val : ℝ) + 1 - (f j).eval (x t)) :=
        hright'.symm.trans hsame.symm |>.trans hleft'
      exact hcmp
    change (fun j => Int.floor ((f j).eval y)) ∈
      realized.attach.image (fun t => fun j => Int.floor ((f j).eval (x t)))
    exact Finset.mem_image.mpr ⟨t, Finset.mem_attach _ _, hword.symm⟩
  · calc
      W.card ≤ realized.card := Finset.card_image_le.trans (by simp)
      _ ≤ supports.card := Finset.card_le_card (Finset.filter_subset _ _)
      _ ≤ (e + 2) ^ 2 * (k * B + 1) ^ (2 * (e + 1)) := by
        have hsupp := Arrangement.card_thresholdFamily_le coeff
        have hindex : Fintype.card (Fin k × Fin B) = k * B := by simp
        have hbase : 1 ≤ k * B + 1 := by omega
        have hdim : 1 ≤ e + 2 := by omega
        have hdim' : e + 2 ≤ (e + 2) ^ 2 := by nlinarith
        have hpow : (k * B + 1) ^ (e + 1) ≤
            (k * B + 1) ^ (2 * (e + 1)) := by
          calc
            _ = (k * B + 1) ^ (e + 1) * 1 := by simp
            _ ≤ (k * B + 1) ^ (e + 1) * (k * B + 1) ^ (e + 1) :=
              Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ hbase)
            _ = (k * B + 1) ^ (2 * (e + 1)) := by rw [← pow_add]; congr 1; omega
        calc
          _ ≤ (e + 2) * (k * B + 1) ^ (e + 1) := by simpa [hindex] using hsupp
          _ ≤ (e + 2) ^ 2 * (k * B + 1) ^ (2 * (e + 1)) := by
            exact Nat.mul_le_mul hdim' hpow

/-- The three-dimensional instance used for the first affine-arrangement
stage in the repeated-key certificate count. The numeric form makes the
polynomial threshold budget explicit while retaining every equality face. -/
theorem exists_threeDimensional_affineFloorWord_family {k B : ℕ}
    (f : Fin k → AffineForm 3) (D : Set (Fin 3 → ℝ))
    (hbound : ∀ x ∈ D, ∀ j, 0 ≤ (f j).eval x ∧ (f j).eval x ≤ (B : ℝ)) :
    ∃ W : Finset (Fin k → ℤ),
      (∀ x ∈ D, (fun j => Int.floor ((f j).eval x)) ∈ W) ∧
      W.card ≤ 25 * (k * B + 1) ^ 8 := by
  obtain ⟨W, hcover, hcard⟩ := exists_affineFloorWord_family f D hbound
  refine ⟨W, hcover, ?_⟩
  simpa using hcard

/-- A two-stage affine floor code: the second affine family may depend on
which first-stage floor word was realized. Restricting its parameter domain
to that first-stage cell and counting the cells separately gives the product
bound. This is the abstract first/second-stage interface for the repeated-key
certificate encoding. -/
theorem exists_twoStageAffineFloorWord_family {e k B : ℕ}
    (f : Fin k → AffineForm e) (g : (Fin k → ℤ) → Fin k → AffineForm e)
    (D : Set (Fin e → ℝ))
    (hboundF : ∀ x ∈ D, ∀ j, 0 ≤ (f j).eval x ∧ (f j).eval x ≤ (B : ℝ))
    (hboundG : ∀ x ∈ D, ∀ w j,
      0 ≤ (g w j).eval x ∧ (g w j).eval x ≤ (B : ℝ)) :
    ∃ W : Finset ((Fin k → ℤ) × (Fin k → ℤ)),
      (∀ x ∈ D,
        ((fun j => Int.floor ((f j).eval x)),
          (fun j => Int.floor ((g (fun j => Int.floor ((f j).eval x)) j).eval x))) ∈ W) ∧
      W.card ≤ ((e + 2) ^ 2 * (k * B + 1) ^ (2 * (e + 1))) ^ 2 := by
  classical
  obtain ⟨W₀, hcover₀, hcard₀⟩ := exists_affineFloorWord_family f D hboundF
  let first := fun x : Fin e → ℝ => fun j => Int.floor ((f j).eval x)
  let cell := fun w : Fin k → ℤ => {x | x ∈ D ∧ first x = w}
  let family := fun w : Fin k → ℤ =>
    Classical.choose (exists_affineFloorWord_family (g w) (cell w)
      (fun x hx j => hboundG x hx.1 w j))
  have hfamily (w : Fin k → ℤ) :
      (∀ x ∈ cell w, (fun j => Int.floor ((g w j).eval x)) ∈ family w) ∧
      (family w).card ≤ (e + 2) ^ 2 * (k * B + 1) ^ (2 * (e + 1)) :=
    Classical.choose_spec (exists_affineFloorWord_family (g w) (cell w)
      (fun x hx j => hboundG x hx.1 w j))
  let W := W₀.biUnion fun w => (family w).image fun v => (w, v)
  refine ⟨W, ?_, ?_⟩
  · intro x hx
    let w := first x
    have hw : w ∈ W₀ := hcover₀ x hx
    have hcell : x ∈ cell w := by simp [cell, w, first, hx]
    have hv := (hfamily w).1 x hcell
    change (w, fun j => Int.floor ((g w j).eval x)) ∈ W
    exact Finset.mem_biUnion.mpr ⟨w, hw,
      Finset.mem_image.mpr ⟨_, hv, rfl⟩⟩
  · have hbi := Finset.card_biUnion_le_card_mul W₀
      (fun w => (family w).image fun v => (w, v))
      ((e + 2) ^ 2 * (k * B + 1) ^ (2 * (e + 1)))
      (fun w hw => (Finset.card_image_le).trans (hfamily w).2)
    calc
      W.card ≤ W₀.card * ((e + 2) ^ 2 * (k * B + 1) ^ (2 * (e + 1))) := by
        exact hbi
      _ ≤ ((e + 2) ^ 2 * (k * B + 1) ^ (2 * (e + 1))) ^ 2 := by
        let C := (e + 2) ^ 2 * (k * B + 1) ^ (2 * (e + 1))
        calc
          W₀.card * C = C * W₀.card := Nat.mul_comm _ _
          _ ≤ C * C := Nat.mul_le_mul_left C hcard₀
          _ = C ^ 2 := by rw [pow_two]

def unshiftFloorWord {k : ℕ} (B : ℕ) (w : Fin k → ℤ) : Fin k → ℤ :=
  fun j => w j - (B : ℤ)

theorem floor_add_natCast_sub (x : ℝ) (B : ℕ) :
    Int.floor (x + (B : ℝ)) - (B : ℤ) = Int.floor x := by
  rw [show (B : ℝ) = ((B : ℤ) : ℝ) by norm_num]
  rw [Int.floor_add_intCast]
  simp

/-- The affine floor-word bound for forms whose values are in `[-B,B`.
Translate by the integral amount `B`; this preserves equality faces and gives
the same arrangement argument with threshold range `2B`. -/
theorem exists_affineFloorWord_family_signed {e k B : ℕ}
    (f : Fin k → AffineForm e) (D : Set (Fin e → ℝ))
    (hbound : ∀ x ∈ D, ∀ j, -(B : ℝ) ≤ (f j).eval x ∧ (f j).eval x ≤ (B : ℝ)) :
    ∃ W : Finset (Fin k → ℤ),
      (∀ x ∈ D, (fun j => Int.floor ((f j).eval x)) ∈ W) ∧
      W.card ≤ (e + 2) ^ 2 * (k * (2 * B) + 1) ^ (2 * (e + 1)) := by
  classical
  let shifted : Fin k → AffineForm e := fun j => (f j).shiftBy (B : ℝ)
  have hbound' : ∀ x ∈ D, ∀ j, 0 ≤ (shifted j).eval x ∧
      (shifted j).eval x ≤ ((2 * B : ℕ) : ℝ) := by
    intro x hx j
    rw [AffineForm.eval_shiftBy]
    constructor
    · linarith [hbound x hx j]
    · push_cast
      linarith [hbound x hx j]
  obtain ⟨W', hcover, hcard⟩ := exists_affineFloorWord_family shifted D hbound'
  let W := W'.image fun w j => w j - (B : ℤ)
  refine ⟨W, ?_, ?_⟩
  · intro x hx
    have hw := hcover x hx
    apply Finset.mem_image.mpr
    refine ⟨(fun j => Int.floor ((shifted j).eval x)), hw, ?_⟩
    funext j
    change Int.floor ((shifted j).eval x) - (B : ℤ) =
      Int.floor ((f j).eval x)
    rw [show (shifted j).eval x = (f j).eval x + (B : ℝ) by
      simp [shifted, AffineForm.eval_shiftBy]]
    rw [show (B : ℝ) = ((B : ℤ) : ℝ) by norm_num]
    rw [Int.floor_add_intCast]
    simp
  · calc
      W.card ≤ W'.card := Finset.card_image_le
      _ ≤ (e + 2) ^ 2 * (k * (2 * B) + 1) ^ (2 * (e + 1)) := hcard

/-- A bounded perturbation of an arbitrary fixed real word has only polynomially
many floor words, independent of the magnitudes of the fixed offsets. This is
the local per-collision-class count for the small `eta` parameter in the
anchored quadratic certificate. -/
theorem exists_bounded_slope_floor_word_family {k K : ℕ}
    (base : Fin k → ℝ) (slope : Fin k → ℕ)
    (hslope : ∀ j, slope j ≤ K) :
    ∃ W : Finset (Fin k → ℤ),
      (∀ eta : ℝ, |eta| ≤ 1 →
        (fun j => Int.floor (base j + (slope j : ℝ) * eta)) ∈ W) ∧
      W.card ≤ 9 * (k * (2 * (K + 1)) + 1) ^ 4 := by
  classical
  let residual : Fin k → ℝ := fun j => base j - (Int.floor (base j) : ℝ)
  let f : Fin k → AffineForm 1 := fun j =>
    ⟨fun _ => (slope j : ℝ), residual j⟩
  let domain : Set (Fin 1 → ℝ) := fun x => -1 ≤ x ⟨0, by omega⟩ ∧
    x ⟨0, by omega⟩ ≤ 1
  have hres0 (j : Fin k) : 0 ≤ residual j := by
    dsimp [residual]
    exact sub_nonneg.mpr (Int.floor_le (base j))
  have hres1 (j : Fin k) : residual j ≤ 1 := by
    dsimp [residual]
    have h := Int.lt_floor_add_one (base j)
    exact (sub_le_iff_le_add).2 (by linarith)
  have hbound : ∀ x ∈ domain, ∀ j,
      -((K + 1 : ℕ) : ℝ) ≤ (f j).eval x ∧
      (f j).eval x ≤ ((K + 1 : ℕ) : ℝ) := by
    intro x hx j
    have hslope' : 0 ≤ (slope j : ℝ) ∧ (slope j : ℝ) ≤ (K : ℝ) := by
      exact ⟨by positivity, by exact_mod_cast hslope j⟩
    have heval : (f j).eval x = residual j + (slope j : ℝ) * x ⟨0, by omega⟩ := by
      simp [f, AffineForm.eval]
      ring
    rw [heval]
    push_cast
    constructor
    · have hmul : -(K : ℝ) ≤ (slope j : ℝ) * x ⟨0, by omega⟩ := by
        calc
          -(K : ℝ) ≤ -((slope j : ℝ)) := by linarith [hslope'.2]
          _ ≤ (slope j : ℝ) * x ⟨0, by omega⟩ := by nlinarith [hx.1, hslope'.1]
      have hK : -((K : ℝ) + 1) ≤ -(K : ℝ) := by linarith
      have hsum : -(K : ℝ) ≤ residual j +
          (slope j : ℝ) * x ⟨0, by omega⟩ := by linarith [hres0 j, hmul]
      exact hK.trans hsum
    · have hmul : (slope j : ℝ) * x ⟨0, by omega⟩ ≤ (K : ℝ) := by
        calc
          (slope j : ℝ) * x ⟨0, by omega⟩ ≤ (slope j : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left hx.2 hslope'.1
          _ ≤ (K : ℝ) := by simpa using hslope'.2
      have hsum : residual j + (slope j : ℝ) * x ⟨0, by omega⟩ ≤
          (K : ℝ) + 1 := by nlinarith [hres1 j, hmul]
      exact hsum
  obtain ⟨W₀, hcover, hcard⟩ :=
    exists_affineFloorWord_family_signed f domain hbound
  let W := W₀.image fun w j => w j + Int.floor (base j)
  refine ⟨W, ?_, ?_⟩
  · intro eta heta
    let x : Fin 1 → ℝ := fun _ => eta
    have hx : x ∈ domain := by
      constructor
      · simpa [x] using (abs_le.mp heta).1
      · simpa [x] using (abs_le.mp heta).2
    have hword := hcover x hx
    apply Finset.mem_image.mpr
    refine ⟨(fun j => Int.floor ((f j).eval x)), hword, ?_⟩
    funext j
    have heval : (f j).eval x = residual j + (slope j : ℝ) * eta := by
      simp [f, AffineForm.eval, x]
      ring
    change Int.floor ((f j).eval x) + Int.floor (base j) = _
    rw [heval]
    have hbase : base j = residual j + (Int.floor (base j) : ℝ) := by
      change base j = base j - (Int.floor (base j) : ℝ) + (Int.floor (base j) : ℝ)
      ring
    have harg : base j + (slope j : ℝ) * eta =
        (residual j + (slope j : ℝ) * eta) + (Int.floor (base j) : ℝ) := by
      calc
        _ = (residual j + (Int.floor (base j) : ℝ)) + (slope j : ℝ) * eta :=
          congrArg (fun y : ℝ => y + (slope j : ℝ) * eta) hbase
        _ = _ := by ring
    have hfloor : Int.floor (base j + (slope j : ℝ) * eta) =
        Int.floor (residual j + (slope j : ℝ) * eta) + Int.floor (base j) := by
      rw [harg, Int.floor_add_intCast]
    rw [hfloor]
  · calc
      W.card ≤ W₀.card := Finset.card_image_le
      _ ≤ 9 * (k * (2 * (K + 1)) + 1) ^ 4 := by
        simpa using hcard

/-- The per-class band-word bound for the anchored quadratic identity: after
fixing its base, shared quadratic coefficient, and pair-sum, the remaining
class parameter has absolute value at most one and contributes linearly in the
position. The count is independent of the size of the base and coefficient. -/
theorem exists_anchoredQuadraticClassFloorWord_family {k : ℕ}
    (theta u : ℝ) (sigma : ℕ) :
    ∃ W : Finset (Fin k → ℤ),
      (∀ eta : ℝ, |eta| ≤ 1 →
        (fun j => Int.floor (theta + (j.val : ℝ) *
          ((j.val : ℝ) - (sigma : ℝ)) * u + (j.val : ℝ) * eta)) ∈ W) ∧
      W.card ≤ 9 * (k * (2 * (k + 1)) + 1) ^ 4 := by
  let base : Fin k → ℝ := fun j => theta + (j.val : ℝ) *
    ((j.val : ℝ) - (sigma : ℝ)) * u
  let slope : Fin k → ℕ := fun j => j.val
  have hslope : ∀ j, slope j ≤ k := by intro j; exact j.isLt.le
  obtain ⟨W, hW, hcard⟩ := exists_bounded_slope_floor_word_family base slope hslope
  refine ⟨W, ?_, hcard⟩
  intro eta heta
  have h := hW eta heta
  simpa [base, slope, mul_add, add_assoc, add_left_comm, add_comm] using h

/-- The two-stage affine floor encoding when both stages have signed bounded
ranges. Translating each stage by the integer `B` reduces to the nonnegative
composition theorem; the output words are then decoded back. -/
theorem exists_twoStageAffineFloorWord_family_signed {e k B : ℕ}
    (f : Fin k → AffineForm e) (g : (Fin k → ℤ) → Fin k → AffineForm e)
    (D : Set (Fin e → ℝ))
    (hboundF : ∀ x ∈ D, ∀ j, -(B : ℝ) ≤ (f j).eval x ∧ (f j).eval x ≤ (B : ℝ))
    (hboundG : ∀ x ∈ D, ∀ w j,
      -(B : ℝ) ≤ (g w j).eval x ∧ (g w j).eval x ≤ (B : ℝ)) :
    ∃ W : Finset ((Fin k → ℤ) × (Fin k → ℤ)),
      (∀ x ∈ D,
        ((fun j => Int.floor ((f j).eval x)),
          (fun j => Int.floor ((g (fun j => Int.floor ((f j).eval x)) j).eval x))) ∈ W) ∧
      W.card ≤ ((e + 2) ^ 2 * (k * (2 * B) + 1) ^ (2 * (e + 1))) ^ 2 := by
  classical
  let f' : Fin k → AffineForm e := fun j => (f j).shiftBy (B : ℝ)
  let g' : (Fin k → ℤ) → Fin k → AffineForm e := fun w j =>
    (g (unshiftFloorWord B w) j).shiftBy (B : ℝ)
  have hf' : ∀ x ∈ D, ∀ j, 0 ≤ (f' j).eval x ∧
      (f' j).eval x ≤ ((2 * B : ℕ) : ℝ) := by
    intro x hx j
    rw [AffineForm.eval_shiftBy]
    constructor
    · linarith [hboundF x hx j]
    · push_cast
      linarith [hboundF x hx j]
  have hg' : ∀ x ∈ D, ∀ w j, 0 ≤ (g' w j).eval x ∧
      (g' w j).eval x ≤ ((2 * B : ℕ) : ℝ) := by
    intro x hx w j
    rw [AffineForm.eval_shiftBy]
    constructor
    · linarith [hboundG x hx (unshiftFloorWord B w) j]
    · push_cast
      linarith [hboundG x hx (unshiftFloorWord B w) j]
  obtain ⟨W', hcover', hcard'⟩ :=
    exists_twoStageAffineFloorWord_family f' g' D hf' hg'
  let decode := fun p : (Fin k → ℤ) × (Fin k → ℤ) =>
    (unshiftFloorWord B p.1, unshiftFloorWord B p.2)
  let W := W'.image decode
  refine ⟨W, ?_, ?_⟩
  · intro x hx
    have hfirst : unshiftFloorWord B (fun j => Int.floor ((f' j).eval x)) =
        fun j => Int.floor ((f j).eval x) := by
      funext j
      change Int.floor ((f' j).eval x) - (B : ℤ) = _
      rw [show (f' j).eval x = (f j).eval x + (B : ℝ) by
        simp [f', AffineForm.eval_shiftBy]]
      exact floor_add_natCast_sub _ _
    have hsecond : unshiftFloorWord B
        (fun j => Int.floor ((g' (fun j => Int.floor ((f' j).eval x)) j).eval x)) =
        fun j => Int.floor ((g (fun j => Int.floor ((f j).eval x)) j).eval x) := by
      funext j
      change Int.floor ((g' (fun j => Int.floor ((f' j).eval x)) j).eval x) -
        (B : ℤ) = _
      rw [show (g' (fun j => Int.floor ((f' j).eval x)) j).eval x =
          (g (unshiftFloorWord B (fun j => Int.floor ((f' j).eval x))) j).eval x +
            (B : ℝ) by simp [g', AffineForm.eval_shiftBy]]
      rw [hfirst]
      exact floor_add_natCast_sub _ _
    have hmem := hcover' x hx
    apply Finset.mem_image.mpr
    refine ⟨_, hmem, ?_⟩
    exact Prod.ext hfirst hsecond
  · exact (Finset.card_image_le).trans hcard'

/-- Pairwise comparison signs of `k` affine thresholds encode their weak
order, with equalities recorded as zero signs. The arrangement bound counts
all such tie patterns over any restricted parameter domain. -/
theorem card_affinePairwiseOrderSigns_le {e k : ℕ}
    (f : Fin k → AffineForm e) (D : Set (Fin e → ℝ)) :
    (realizedSigns
      (fun i : Fin (k * k) =>
        (f (finProdFinEquiv.symm i).1).subForm (f (finProdFinEquiv.symm i).2)) D).card ≤
      (e + 2) ^ 2 * (k * k + 1) ^ (2 * (e + 1)) := by
  exact card_realizedSigns_le _ D

/-- Compose the first two signed floor stages with a third arrangement
stage of arbitrary affine signs depending on both earlier words. The ternary
sign code retains zero signs, hence all weak-order ties are counted. -/
theorem exists_threeStageFloorAndSign_family {e k s B : ℕ}
    (f : Fin k → AffineForm e)
    (g : (Fin k → ℤ) → Fin k → AffineForm e)
    (h : ((Fin k → ℤ) × (Fin k → ℤ)) → Fin s → AffineForm e)
    (D : Set (Fin e → ℝ))
    (hboundF : ∀ x ∈ D, ∀ j, -(B : ℝ) ≤ (f j).eval x ∧ (f j).eval x ≤ (B : ℝ))
    (hboundG : ∀ x ∈ D, ∀ w j,
      -(B : ℝ) ≤ (g w j).eval x ∧ (g w j).eval x ≤ (B : ℝ)) :
    ∃ W : Finset (((Fin k → ℤ) × (Fin k → ℤ)) × (Fin s → Fin 3)),
      (∀ x ∈ D,
        let p : (Fin k → ℤ) × (Fin k → ℤ) :=
          (fun j => Int.floor ((f j).eval x),
            fun j => Int.floor ((g (fun j => Int.floor ((f j).eval x)) j).eval x))
        (p, signVector (h p) x) ∈ W) ∧
      W.card ≤ ((e + 2) ^ 2 * (k * (2 * B) + 1) ^ (2 * (e + 1))) ^ 2 *
        ((e + 2) ^ 2 * (s + 1) ^ (2 * (e + 1))) := by
  classical
  obtain ⟨W₂, hcover₂, hcard₂⟩ :=
    exists_twoStageAffineFloorWord_family_signed f g D hboundF hboundG
  let first := fun x : Fin e → ℝ => fun j => Int.floor ((f j).eval x)
  let second := fun x : Fin e → ℝ => fun j => Int.floor ((g (first x) j).eval x)
  let cell := fun p : (Fin k → ℤ) × (Fin k → ℤ) =>
    {x | x ∈ D ∧ (first x, second x) = p}
  let W := W₂.biUnion fun p =>
    (realizedSigns (h p) (cell p)).image fun v => (p, v)
  refine ⟨W, ?_, ?_⟩
  · intro x hx
    let p := (first x, second x)
    have hp : p ∈ W₂ := hcover₂ x hx
    have hcell : x ∈ cell p := by simp [cell, p, hx]
    have hs : signVector (h p) x ∈ realizedSigns (h p) (cell p) :=
      (mem_realizedSigns (h p) (cell p) (signVector (h p) x)).mpr ⟨x, hcell, rfl⟩
    change (p, signVector (h p) x) ∈ W
    exact Finset.mem_biUnion.mpr ⟨p, hp,
      Finset.mem_image.mpr ⟨_, hs, rfl⟩⟩
  · let C₂ := ((e + 2) ^ 2 * (k * (2 * B) + 1) ^ (2 * (e + 1))) ^ 2
    let C₃ := (e + 2) ^ 2 * (s + 1) ^ (2 * (e + 1))
    have hbi := Finset.card_biUnion_le_card_mul W₂
      (fun p => (realizedSigns (h p) (cell p)).image fun v => (p, v)) C₃
      (fun p hp => (Finset.card_image_le).trans (card_realizedSigns_le (h p) (cell p)))
    calc
      W.card ≤ W₂.card * C₃ := hbi
      _ ≤ C₂ * C₃ := by
        calc
          W₂.card * C₃ = C₃ * W₂.card := Nat.mul_comm _ _
          _ ≤ C₃ * C₂ := Nat.mul_le_mul_left C₃ hcard₂
          _ = C₂ * C₃ := Nat.mul_comm _ _

/-- Compose a finite discrete prefix code with the three-stage affine-floor
and sign code. This isolates the product step needed when a bounded digit
projection code fixes the discrete data and the remaining carry-cell outcomes
are affine arrangements on a parameter domain. -/
theorem exists_prefix_threeStageFloorAndSign_family {α : Type*}
    [DecidableEq α] {e k s B : ℕ} (P : Finset α)
    (f : α → Fin k → AffineForm e)
    (g : α → (Fin k → ℤ) → Fin k → AffineForm e)
    (h : α → ((Fin k → ℤ) × (Fin k → ℤ)) → Fin s → AffineForm e)
    (D : α → Set (Fin e → ℝ))
    (hboundF : ∀ a ∈ P, ∀ x ∈ D a, ∀ j,
      -(B : ℝ) ≤ (f a j).eval x ∧ (f a j).eval x ≤ (B : ℝ))
    (hboundG : ∀ a ∈ P, ∀ x ∈ D a, ∀ w j,
      -(B : ℝ) ≤ (g a w j).eval x ∧ (g a w j).eval x ≤ (B : ℝ)) :
    ∃ W : Finset (α × (((Fin k → ℤ) × (Fin k → ℤ)) × (Fin s → Fin 3))),
      (∀ a ∈ P, ∀ x ∈ D a,
        let p : (Fin k → ℤ) × (Fin k → ℤ) :=
          (fun j => Int.floor ((f a j).eval x),
            fun j => Int.floor ((g a (fun j => Int.floor ((f a j).eval x)) j).eval x))
        (a, (p, signVector (h a p) x)) ∈ W) ∧
      W.card ≤ P.card *
        (((e + 2) ^ 2 * (k * (2 * B) + 1) ^ (2 * (e + 1))) ^ 2 *
          ((e + 2) ^ 2 * (s + 1) ^ (2 * (e + 1)))) := by
  classical
  let C := ((e + 2) ^ 2 * (k * (2 * B) + 1) ^ (2 * (e + 1))) ^ 2 *
    ((e + 2) ^ 2 * (s + 1) ^ (2 * (e + 1)))
  let F : {a // a ∈ P} →
      Finset (((Fin k → ℤ) × (Fin k → ℤ)) × (Fin s → Fin 3)) :=
    fun a => Classical.choose (exists_threeStageFloorAndSign_family
      (f a.val) (g a.val) (h a.val) (D a.val)
      (fun x hx j => hboundF a.val a.property x hx j)
      (fun x hx w j => hboundG a.val a.property x hx w j))
  have hF (a : {a // a ∈ P}) :
      (∀ x ∈ D a.val,
        let p : (Fin k → ℤ) × (Fin k → ℤ) :=
          (fun j => Int.floor ((f a.val j).eval x),
            fun j => Int.floor ((g a.val (fun j => Int.floor ((f a.val j).eval x)) j).eval x))
        (p, signVector (h a.val p) x) ∈ F a) ∧ (F a).card ≤ C := by
    simpa [C, F] using Classical.choose_spec (exists_threeStageFloorAndSign_family
      (f a.val) (g a.val) (h a.val) (D a.val)
      (fun x hx j => hboundF a.val a.property x hx j)
      (fun x hx w j => hboundG a.val a.property x hx w j))
  let W := P.attach.biUnion fun a => (F a).image fun z => (a.val, z)
  refine ⟨W, ?_, ?_⟩
  · intro a ha x hx
    let pa : {a // a ∈ P} := ⟨a, ha⟩
    let p : (Fin k → ℤ) × (Fin k → ℤ) :=
      (fun j => Int.floor ((f a j).eval x),
        fun j => Int.floor ((g a (fun j => Int.floor ((f a j).eval x)) j).eval x))
    have hp := (hF pa).1 x hx
    change (a, (p, signVector (h a p) x)) ∈ W
    exact Finset.mem_biUnion.mpr ⟨pa, Finset.mem_attach _ _,
      Finset.mem_image.mpr ⟨(p, signVector (h a p) x), hp, rfl⟩⟩
  · have hbi := Finset.card_biUnion_le_card_mul P.attach
      (fun a => (F a).image fun z => (a.val, z)) C
      (fun a ha => (Finset.card_image_le).trans (hF a).2)
    calc
      W.card ≤ P.attach.card * C := hbi
      _ = P.card * C := by simp
      _ = P.card * C := rfl

/-- Apply the prefix/arrangement product bound directly to a finite-range
code. This bridges a rank-sensitive `Set.ncard (Set.range code)` estimate
with the subsequent affine-floor/sign cell count. -/
theorem exists_rangePrefix_threeStageFloorAndSign_family
    {X α : Type*} [Fintype X] [DecidableEq α] {e k s B M : ℕ}
    (code : X → α) (hcode : Set.ncard (Set.range code) ≤ M)
    (f : α → Fin k → AffineForm e)
    (g : α → (Fin k → ℤ) → Fin k → AffineForm e)
    (h : α → ((Fin k → ℤ) × (Fin k → ℤ)) → Fin s → AffineForm e)
    (D : α → Set (Fin e → ℝ))
    (hboundF : ∀ a ∈ Set.range code, ∀ x ∈ D a, ∀ j,
      -(B : ℝ) ≤ (f a j).eval x ∧ (f a j).eval x ≤ (B : ℝ))
    (hboundG : ∀ a ∈ Set.range code, ∀ x ∈ D a, ∀ w j,
      -(B : ℝ) ≤ (g a w j).eval x ∧ (g a w j).eval x ≤ (B : ℝ)) :
    ∃ W : Finset (α × (((Fin k → ℤ) × (Fin k → ℤ)) × (Fin s → Fin 3))),
      (∀ x₀ : X, ∀ x ∈ D (code x₀),
        let p : (Fin k → ℤ) × (Fin k → ℤ) :=
          (fun j => Int.floor ((f (code x₀) j).eval x),
            fun j => Int.floor ((g (code x₀)
              (fun j => Int.floor ((f (code x₀) j).eval x)) j).eval x))
        (code x₀, (p, signVector (h (code x₀) p) x)) ∈ W) ∧
      W.card ≤ M *
        (((e + 2) ^ 2 * (k * (2 * B) + 1) ^ (2 * (e + 1))) ^ 2 *
          ((e + 2) ^ 2 * (s + 1) ^ (2 * (e + 1)))) := by
  classical
  let hfinite : (Set.range code).Finite := Set.finite_range code
  let P : Finset α := hfinite.toFinset
  have hPmem (a : α) : a ∈ P ↔ a ∈ Set.range code := by
    simp [P]
  have hPcard : P.card = Set.ncard (Set.range code) := by
    rw [Set.ncard_eq_toFinset_card (Set.range code) hfinite]
  have hboundF' : ∀ a ∈ P, ∀ x ∈ D a, ∀ j,
      -(B : ℝ) ≤ (f a j).eval x ∧ (f a j).eval x ≤ (B : ℝ) := by
    intro a ha
    exact hboundF a (hPmem a |>.mp ha)
  have hboundG' : ∀ a ∈ P, ∀ x ∈ D a, ∀ w j,
      -(B : ℝ) ≤ (g a w j).eval x ∧ (g a w j).eval x ≤ (B : ℝ) := by
    intro a ha
    exact hboundG a (hPmem a |>.mp ha)
  obtain ⟨W, hcover, hcard⟩ := exists_prefix_threeStageFloorAndSign_family
    P f g h D hboundF' hboundG'
  refine ⟨W, ?_, ?_⟩
  · intro x₀ x hx
    have hcodeMem : code x₀ ∈ P :=
      (hPmem (code x₀)).2 ⟨x₀, rfl⟩
    exact hcover (code x₀) hcodeMem x hx
  · calc
      W.card ≤ P.card *
          (((e + 2) ^ 2 * (k * (2 * B) + 1) ^ (2 * (e + 1))) ^ 2 *
            ((e + 2) ^ 2 * (s + 1) ^ (2 * (e + 1)))) := hcard
      _ ≤ M *
          (((e + 2) ^ 2 * (k * (2 * B) + 1) ^ (2 * (e + 1))) ^ 2 *
            ((e + 2) ^ 2 * (s + 1) ^ (2 * (e + 1)))) := by
        exact Nat.mul_le_mul_right _ (hPcard ▸ hcode)

theorem class_choice_factor_le_pow16 (n : ℕ) (hn : 1 ≤ n) :
    4 * n ^ 2 + 10 * n + 1 ≤ 16 ^ n := by
  induction n with
  | zero => omega
  | succ n ih =>
      by_cases hn0 : n = 0
      · subst n
        norm_num
      · have hn' : 1 ≤ n := by omega
        have hpoly : 4 * (n + 1) ^ 2 + 10 * (n + 1) + 1 ≤
            16 * (4 * n ^ 2 + 10 * n + 1) := by nlinarith
        calc
          _ ≤ 16 * (4 * n ^ 2 + 10 * n + 1) := hpoly
          _ ≤ 16 * 16 ^ n := Nat.mul_le_mul_left 16 (ih hn')
          _ = 16 ^ (n + 1) := by rw [pow_succ]; ring

/-- The fourth-stage independent choices, one per collision class, cost at
most `256^k` when the sum of class lengths is at most `2k`. -/
theorem product_class_choice_factors_le {k h K : ℕ} (hK : 1 ≤ K)
    (hHK : h * K ≤ 2 * k) (S : Finset (Fin h)) (Kclass : Fin h → ℕ)
    (hKclass : ∀ a ∈ S, Kclass a ≤ K) :
    (∏ a ∈ S, (2 * Kclass a * (2 * K + 5) + 1)) ≤ 256 ^ k := by
  have hfactor (a : Fin h) (ha : a ∈ S) :
      2 * Kclass a * (2 * K + 5) + 1 ≤ 16 ^ K := by
    have hpoly : 2 * Kclass a * (2 * K + 5) + 1 ≤ 4 * K ^ 2 + 10 * K + 1 := by
      have hca := hKclass a ha
      nlinarith
    exact hpoly.trans (class_choice_factor_le_pow16 K hK)
  have hprod := Finset.prod_le_pow_card S
    (fun a => 2 * Kclass a * (2 * K + 5) + 1) (16 ^ K) hfactor
  have hScard : S.card ≤ h := by simpa using Finset.card_le_univ S
  have hexp : K * S.card ≤ 2 * k := by
    calc
      K * S.card ≤ K * h := Nat.mul_le_mul_left K hScard
      _ = h * K := Nat.mul_comm _ _
      _ ≤ 2 * k := hHK
  calc
    (∏ a ∈ S, (2 * Kclass a * (2 * K + 5) + 1)) ≤ (16 ^ K) ^ S.card := by
      simpa [Finset.prod_mul_distrib] using hprod
    _ = 16 ^ (K * S.card) := by rw [← pow_mul]
    _ ≤ 16 ^ (2 * k) := Nat.pow_le_pow_right (by decide) hexp
    _ = 256 ^ k := by
      calc
        16 ^ (2 * k) = (16 ^ 2) ^ k := pow_mul 16 2 k
        _ = 256 ^ k := by norm_num

/-- The fourth-stage choices can be charged to the actual sum of collision
class sizes (rather than multiplying the number of classes by a uniform worst
case). If the class sizes total at most `2k`, the product is at most `256^k`. -/
theorem product_class_choice_factors_le_of_sum {k h : ℕ}
    (Kclass : Fin h → ℕ) (S : Finset (Fin h))
    (hsum : (∑ a ∈ S, Kclass a) ≤ 2 * k) :
    (∏ a ∈ S, (2 * Kclass a * (2 * Kclass a + 5) + 1)) ≤ 256 ^ k := by
  have hfactor (a : Fin h) (ha : a ∈ S) :
      2 * Kclass a * (2 * Kclass a + 5) + 1 ≤ 16 ^ Kclass a := by
    have hpoly : 2 * Kclass a * (2 * Kclass a + 5) + 1 =
        4 * (Kclass a) ^ 2 + 10 * (Kclass a) + 1 := by ring
    rw [hpoly]
    by_cases hzero : Kclass a = 0
    · rw [hzero]
      norm_num
    · exact class_choice_factor_le_pow16 (Kclass a) (by omega)
  have hprod : (∏ a ∈ S, (2 * Kclass a * (2 * Kclass a + 5) + 1)) ≤
      ∏ a ∈ S, 16 ^ Kclass a := by
    apply Finset.prod_le_prod
    · intro a _
      positivity
    · intro a ha
      exact hfactor a ha
  have hpow : (∏ a ∈ S, 16 ^ Kclass a) =
      16 ^ (∑ a ∈ S, Kclass a) := by
    exact Finset.prod_pow_eq_pow_sum S Kclass 16
  calc
    (∏ a ∈ S, (2 * Kclass a * (2 * Kclass a + 5) + 1)) ≤
        16 ^ (∑ a ∈ S, Kclass a) := hprod.trans_eq hpow
    _ ≤ 16 ^ (2 * k) := Nat.pow_le_pow_right (by decide) hsum
    _ = 256 ^ k := by
      calc
        16 ^ (2 * k) = (16 ^ 2) ^ k := pow_mul 16 2 k
        _ = 256 ^ k := by norm_num

/-- A uniform residue-class occupancy cap supplies the aggregate budget
needed by the fourth-stage choice estimate: for `h ≤ k`, every class of
indices modulo `h` has at most `k / h + 1` positions, and the total cap is
at most `2k`. -/
theorem residue_class_choice_budget {k h : ℕ} (h_le_k : h ≤ k) :
    h * (k / h + 1) ≤ 2 * k := by
  have hdiv : h * (k / h) ≤ k := Nat.mul_div_le k h
  calc
    h * (k / h + 1) = h * (k / h) + h := by ring
    _ ≤ k + h := Nat.add_le_add_right hdiv h
    _ ≤ 2 * k := by omega

/-- A residue class among the first `k` indices has at most `k / h + 1`
positions. The quotient map is injective on a fixed residue class. -/
theorem residue_class_occupancy_le {k h : ℕ} (r : ℕ) :
    (Finset.univ.filter fun i : Fin k => i.val % h = r).card ≤ k / h + 1 := by
  classical
  let J : Finset (Fin k) := Finset.univ.filter fun i => i.val % h = r
  let encode : Fin k → Fin (k / h + 1) := fun i =>
    ⟨i.val / h, Nat.lt_succ_of_le (Nat.div_le_div_right i.isLt.le)⟩
  have hinj : (J : Set (Fin k)).InjOn encode := by
    intro i hi j hj heq
    have hmod : i.val % h = j.val % h := by
      exact (Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm
    have hdiv : i.val / h = j.val / h := congrArg Fin.val heq
    apply Fin.ext
    calc
      i.val = i.val % h + h * (i.val / h) := (Nat.mod_add_div i.val h).symm
      _ = j.val % h + h * (j.val / h) := by rw [hmod, hdiv]
      _ = j.val := Nat.mod_add_div j.val h
  have hcard := Finset.card_le_card_of_injOn encode
    (by intro i hi; exact Finset.mem_univ _) hinj
  simpa [J] using hcard

/-- Stage-four choice bound specialized to residue classes with their natural
uniform occupancy cap. The caller only needs to verify the classwise bound. -/
theorem product_residue_class_choice_factors_le {k h : ℕ}
    (h_le_k : h ≤ k) (S : Finset (Fin h))
    (Kclass : Fin h → ℕ)
    (hKclass : ∀ a ∈ S, Kclass a ≤ k / h + 1) :
    (∏ a ∈ S, (2 * Kclass a * (2 * (k / h + 1) + 5) + 1)) ≤ 256 ^ k := by
  have hHK := residue_class_choice_budget h_le_k
  exact product_class_choice_factors_le (K := k / h + 1)
    (by simp) hHK S Kclass hKclass

/-- The residue-class product estimate with the actual occupancy of each
class as its local size. This packages the quotient-injection occupancy proof
with the fourth-stage polynomial choice count. -/
theorem product_residue_occupancy_choice_factors_le {k h : ℕ}
    (h_le_k : h ≤ k) (S : Finset (Fin h)) :
    (∏ a ∈ S,
      (2 * (Finset.univ.filter fun i : Fin k => i.val % h = a.val).card *
        (2 * (k / h + 1) + 5) + 1)) ≤ 256 ^ k := by
  apply product_residue_class_choice_factors_le h_le_k S
    (fun a => (Finset.univ.filter fun i : Fin k => i.val % h = a.val).card)
  intro a ha
  exact residue_class_occupancy_le a.val

end OAI.QuantitativeVanDerWaerden



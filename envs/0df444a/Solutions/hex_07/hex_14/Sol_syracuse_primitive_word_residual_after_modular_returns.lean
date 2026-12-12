-- Prove2me | solution 1 for syracuse_primitive_word_residual_after_modular_returns
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-12T03:39:04.329744+00:00
-- url     : https://prove2.me/submissions/79ef25d8-a4d5-4dd1-be2f-ad1a31be1e19
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_86.hex_45.Def_syracuseOffsetMod
import Theorems.hex_54.hex_d7.Thm_syracuse_primitive_word_four_change_rotation
import Theorems.hex_6c.hex_c5.Thm_syracuse_primitive_word_exceptional_columns
import Theorems.hex_c0.hex_a1.Thm_syracuse_primitive_word_low_windows
import Theorems.hex_c5.hex_16.Thm_syracuse_primitive_word_residual_after_columns_and_windows

/-!
# Word tests at reduced denominator one

Each family of tests uses a single centered origin throughout that
family. The two origins are quantified independently. None of the
tests requires divisibility or the value of an orbit numerator.
-/

set_option autoImplicit false

namespace SyracusePanelDomain

/-- Apply the exceptional-column bounds at one centered cut. -/
def passes_columns (w : List ℕ) : Prop :=
    let p := w.length
    let H := w.sum
    let q := Nat.log 2 p
    let B := (if p < 2^23 then q+25 else if p < 2^39 then q+43 else 177+76*q)
    ∃ a < p,
      let S := fun j : ℕ => ((w.rotate a).take j).sum
      (∀ j ≤ p, p*S j ≤ j*H) ∧
      ∀ g : ℕ, 0 < g → g < p → g ∣ p →
        let J := (Finset.range g).filter fun i =>
          ∃ k ∈ Finset.range p, i+k*g < p ∧
            w.getD ((a+(i+k*g))%p) 0 ≠ w.getD ((a+i)%p) 0
        let r := J.card
        J.Nonempty ∧
        (∀ t : ℕ, t < p → Nat.gcd t p = g →
          2*r ≤ ((Finset.range p).filter fun i =>
            w.getD (i%p) 0 ≠ w.getD ((i+t)%p) 0).card) ∧
        (∀ m L : ℕ, 200 ≤ m → m ≤ 316 →
          (∀ i ∈ J, ∃ k l : ℕ, k ≠ l ∧ i+k*g < p ∧ i+l*g < p ∧
            317*(k*g) + m*i ≤ 200*S (i+k*g) + L ∧
            317*(l*g) + m*i ≤ 200*S (i+l*g) + L) →
          (317-m)*g*m^r ≤ (317^r-m^r)*(200*B+L+m-200)) ∧
        (∀ W : ℕ, r ≤ 12 →
          (∀ i ∈ J, 300*i ≤ 200*S i + W ∧ 300*(i+g) ≤ 200*S (i+g) + W) →
          g < 200*B+W+100) ∧
        (∀ v : ℕ, v ≤ g → (∃ i < g, ∀ j < g-v, (i+g-(g-v)+j)%g ∉ J) →
          83*g+317 ≤ 200*B+317*v) ∧
        (∀ i n k l Z : ℕ, i < g → n ≤ g → i+k*g < p → i+l*g < p → k ≠ l →
          (∀ j < n, (i+g-n+j)%g ∉ J) →
          (i+k*g)*H ≤ p*(S (i+k*g)+Z) → (i+l*g)*H ≤ p*(S (i+l*g)+Z) →
          2 * 3^n ≤ 2^(B+Z))

/-- Apply both window bounds to all lengths, all permitted floors and all ranks. -/
def passes_windows (w : List ℕ) : Prop :=
    let p := w.length
    let H := w.sum
    let I := Finset.range p
    let count := fun V : ℕ → Prop => (@Finset.filter ℕ V (fun i => Classical.propDecidable (V i)) I).card
    let A := fun L b : ℕ => (w.rotate b).take L
    let P := fun L : ℕ => (I.image (A L)).card
    let E := fun b j : ℕ => ∑ i ∈ Finset.range j, w.getD ((b+i)%p) 0
    let Z := fun L b j : ℕ => 2^(E b L - E b j + 1) * 3^j
    let l := Nat.log 2 p
    let B := (if p < 2^23 then l+25 else if p < 2^39 then l+43 else 177+76*l)
    ∃ a < p,
      let S := fun r : ℕ => ((w.rotate a).take r).sum
      (∀ r ≤ p, p*S r ≤ r*H) ∧
      ∀ L ≤ p,
        (∀ F q : ℕ, F ≤ 6148849664 →
          count (fun b => ∃ j ∈ Finset.range (L+1),
            let r := (b+j+p-a)%p
            2^B * 3^r < 2^S r * (F + q * Z L b j)) ≤ q * P L) ∧
        (I.filter (fun r => 2^B * 3^r < 2^(S r+1) * 3^L)).card ≤ P L

/-- Bound the gcd at every non-half rotation with at most four changed letters. -/
def passes_four (w : List ℕ) : Prop :=
    ∀ t : ℕ, 0 < t → t < w.length → 2*t ≠ w.length →
      let p := w.length
      let q := Nat.log 2 p
      let B := (if p < 2^23 then q+25 else if p < 2^39 then q+43 else 177+76*q)
      let d := ((Finset.range p).filter (fun i =>
        w.getD (i % p) 0 ≠ w.getD ((i+t) % p) 0)).card
      d ≤ 4 → 2911*Nat.gcd t p < 63400*B

end SyracusePanelDomain

/-!
# Three necessary tests for an integral word

Use the logarithmic strip to compare the two powers. Divisibility
sets the reduced denominator to one, and every rotated affine bound
then supplies the same floor for the rank test. Each implication
takes the corresponding rotation result as a parameter.
-/

set_option autoImplicit false

namespace SyracusePanelDomain

/-- The upper end of the logarithmic strip lies below one extra factor of two. -/
theorem power_strip (w : List ℕ)
    (hs : (w.sum : ℝ) * Real.log 2 - (w.length : ℝ) * Real.log 3 < 2/3) :
    2^w.sum ≤ 2 * 3^w.length := by
  have h : Real.log ((2 : ℝ)^w.sum) ≤ Real.log (2*(3 : ℝ)^w.length) := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow]
    linarith only [hs, Real.log_two_gt_d9]
  exact_mod_cast (Real.log_le_log_iff (by positivity) (by positivity)).mp h

/-- The common gcd is the power gap when the word gives an integer. -/
private theorem gcd_gap (w : List ℕ)
    (hd : (2^w.sum - 3^w.length) ∣ syracuseAffineConstant w) :
    Nat.gcd (2^w.sum - 3^w.length) (syracuseAffineConstant w) = 2^w.sum - 3^w.length :=
  Nat.dvd_antisymm (Nat.gcd_dvd_left _ _) (Nat.dvd_gcd (dvd_refl _) hd)

/-- No denominator charge is needed for an integer. -/
private theorem no_charge (w : List ℕ) (hg : 3^w.length < 2^w.sum)
    (hd : (2^w.sum - 3^w.length) ∣ syracuseAffineConstant w) :
    let D := 2^w.sum - 3^w.length
    Nat.clog 2 (D / Nat.gcd D (syracuseAffineConstant w)) = 0 := by
  dsimp only
  rw [gcd_gap w hd, Nat.div_self (Nat.sub_pos_of_lt hg)]
  decide

/-- The proved simultaneous column bounds imply all column tests. -/
theorem to_columns (w : List ℕ) (hg : 3^w.length < 2^w.sum)
    (hd : (2^w.sum - 3^w.length) ∣ syracuseAffineConstant w)
    (hu : 2^w.sum ≤ 2 * 3^w.length)
    (h : 2^w.sum ≤ 2 * 3^w.length →
      let p := w.length
    let H := w.sum
    let D := 2^H - 3^p
    let K := D / Nat.gcd D (syracuseAffineConstant w)
    let q := Nat.log 2 p
    let B := Nat.clog 2 K + (if p < 2^23 then q+25 else if p < 2^39 then q+43 else 177+76*q)
    ∃ a < p,
      let S := fun j : ℕ => ((w.rotate a).take j).sum
      (∀ j ≤ p, p*S j ≤ j*H) ∧
      ∀ g : ℕ, 0 < g → g < p → g ∣ p →
        let J := (Finset.range g).filter fun i =>
          ∃ k ∈ Finset.range p, i+k*g < p ∧
            w.getD ((a+(i+k*g))%p) 0 ≠ w.getD ((a+i)%p) 0
        let r := J.card
        J.Nonempty ∧
        (∀ t : ℕ, t < p → Nat.gcd t p = g →
          2*r ≤ ((Finset.range p).filter fun i =>
            w.getD (i%p) 0 ≠ w.getD ((i+t)%p) 0).card) ∧
        (∀ m L : ℕ, 200 ≤ m → m ≤ 316 →
          (∀ i ∈ J, ∃ k l : ℕ, k ≠ l ∧ i+k*g < p ∧ i+l*g < p ∧
            317*(k*g) + m*i ≤ 200*S (i+k*g) + L ∧
            317*(l*g) + m*i ≤ 200*S (i+l*g) + L) →
          (317-m)*g*m^r ≤ (317^r-m^r)*(200*B+L+m-200)) ∧
        (∀ W : ℕ, r ≤ 12 →
          (∀ i ∈ J, 300*i ≤ 200*S i + W ∧ 300*(i+g) ≤ 200*S (i+g) + W) →
          g < 200*B+W+100) ∧
        (∀ v : ℕ, v ≤ g → (∃ i < g, ∀ j < g-v, (i+g-(g-v)+j)%g ∉ J) →
          83*g+317 ≤ 200*B+317*v) ∧
        (∀ i n k l Z : ℕ, i < g → n ≤ g → i+k*g < p → i+l*g < p → k ≠ l →
          (∀ j < n, (i+g-n+j)%g ∉ J) →
          (i+k*g)*H ≤ p*(S (i+k*g)+Z) → (i+l*g)*H ≤ p*(S (i+l*g)+Z) →
          2 * 3^n ≤ 2^(B+Z))) :
    passes_columns w := by
  have h' := h hu
  dsimp only at h'
  rw [no_charge w hg hd, Nat.zero_add] at h'
  exact h'

/-- Passing to every nonnegative rotation preserves the lower bound for the quotient. -/
private theorem rotated_floor (w : List ℕ) (hg : 3^w.length < 2^w.sum)
    (hd : (2^w.sum - 3^w.length) ∣ syracuseAffineConstant w)
    (hf : ∀ i : ℕ, i < w.length →
      6148849664 * (2^w.sum - 3^w.length) ≤ syracuseAffineConstant (w.rotate i)) :
    ∀ i, 6148849664 ≤ syracuseAffineConstant (w.rotate i) /
      Nat.gcd (2^w.sum - 3^w.length) (syracuseAffineConstant w) := by
  have hp : 0 < w.length := by
    apply List.length_pos_iff.mpr
    rintro rfl
    simp at hg
  intro i
  rw [gcd_gap w hd, Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt hg)]
  have h := hf (i%w.length) (Nat.mod_lt _ hp)
  rwa [List.rotate_mod] at h

/-- The window projection permits every rank with every floor below the common one. -/
theorem to_windows (w : List ℕ) (hg : 3^w.length < 2^w.sum)
    (hd : (2^w.sum - 3^w.length) ∣ syracuseAffineConstant w)
    (hf : ∀ i : ℕ, i < w.length →
      6148849664 * (2^w.sum - 3^w.length) ≤ syracuseAffineConstant (w.rotate i))
    (hu : 2^w.sum ≤ 2 * 3^w.length)
    (h : let p := w.length
    let H := w.sum
    let D := 2^H - 3^p
    let G := Nat.gcd D (syracuseAffineConstant w)
    let K := D / G
    let X := fun i : ℕ => syracuseAffineConstant (w.rotate i) / G
    let I := Finset.range p
    let count := fun V : ℕ → Prop => (@Finset.filter ℕ V (fun i => Classical.propDecidable (V i)) I).card
    let A := fun L b : ℕ => (w.rotate b).take L
    let P := fun L : ℕ => (I.image (A L)).card
    let E := fun b j : ℕ => ∑ i ∈ Finset.range j, w.getD ((b+i)%p) 0
    let Z := fun L b j : ℕ => 2^(E b L - E b j + 1) * 3^j
    (2^H ≤ 2 * 3^p →
      let l := Nat.log 2 p
      let B := Nat.clog 2 K + (if p < 2^23 then l+25 else if p < 2^39 then l+43 else 177+76*l)
      ∃ a < p,
        let S := fun r : ℕ => ((w.rotate a).take r).sum
        (∀ r ≤ p, p*S r ≤ r*H) ∧
        ∀ L ≤ p,
          (∀ F q : ℕ, (∀ i, F ≤ X i) →
            count (fun b => ∃ j ∈ Finset.range (L+1),
              let r := (b+j+p-a)%p
              2^B * 3^r < 2^S r * (F + q * Z L b j)) ≤ q * P L) ∧
          (I.filter (fun r => 2^B * 3^r < 2^(S r+1) * 3^L)).card ≤ P L)) :
    passes_windows w := by
  have h' := h hu
  dsimp only at h'
  rw [no_charge w hg hd, Nat.zero_add] at h'
  obtain ⟨a, ha, hs, hw⟩ := h'
  refine ⟨a, ha, hs, ?_⟩
  intro L hL
  refine ⟨?_, (hw L hL).2⟩
  intro F q hF
  exact (hw L hL).1 F q (fun i => hF.trans (rotated_floor w hg hd hf i))

/-- Keep the explicit gcd estimate, which needs no period threshold. -/
theorem to_four (w : List ℕ) (hg : 3^w.length < 2^w.sum)
    (hd : (2^w.sum - 3^w.length) ∣ syracuseAffineConstant w)
    (h : ∀ t : ℕ, 0 < t → t < w.length → 2*t ≠ w.length →
        let p := w.length
        let D := 2 ^ w.sum - 3 ^ p
        let K := D / Nat.gcd D (syracuseAffineConstant w)
        let q := Nat.log 2 p
        let B := Nat.clog 2 K + (if p < 2^23 then q+25 else if p < 2^39 then q+43 else 177+76*q)
        let d := ((Finset.range p).filter (fun i =>
          w.getD (i % p) 0 ≠ w.getD ((i+t) % p) 0)).card
        d ≤ 4 → 2911*Nat.gcd t p < 63400*B) :
    passes_four w := by
  intro t ht hl hh
  have h' := h t ht hl hh
  dsimp only at h'
  rw [no_charge w hg hd, Nat.zero_add] at h'
  exact h'

end SyracusePanelDomain

open SyracusePanelDomain

theorem solution (w : List ℕ)
    (hpositive : ∀ a ∈ w, 0 < a)
    (hprimitive : ∀ d : ℕ, 0 < d → d < w.length → w.rotate d ≠ w)
    (hgap : 3 ^ w.length < 2 ^ w.sum)
    (hrotated : ∀ i : ℕ, i < w.length →
      6148849664 * (2 ^ w.sum - 3 ^ w.length) ≤ syracuseAffineConstant (w.rotate i))
    (hcoords : ∃ a b : ℕ, 0 < a ∧ 0 < b ∧
      w.length = 111202*a + 79335*b ∧ w.sum = 176251*a + 125743*b)
    (hruns : 44 ≤ (w.filter (fun a => 2 ≤ a)).length)
    (hperiod : w.length * 3^(w.filter (fun a => 2 ≤ a)).length <
      5^(w.filter (fun a => 2 ≤ a)).length)
    (hcharge : (6148849664 : ℝ) * ((w.sum : ℝ) * Real.log 2 - (w.length : ℝ) * Real.log 3) <
      (w.filter (fun a => 2 ≤ a)).length)
    (hstrip : (w.sum : ℝ) * Real.log 2 - (w.length : ℝ) * Real.log 3 < 2/3)
    (hedits : ∀ d : ℕ, 36 * w.length < 25 *
      ((Finset.range w.length).filter (fun i =>
        (w.rotate d).getD i 0 ≠ (i+1)*w.sum/w.length - i*w.sum/w.length)).card ^ 2)
    (hreturns : ∀ t : ℕ, 0 < t → t < w.length →
      let p := w.length
      let q := Nat.log 2 p
      let B := (if p < 2^23 then q+25 else if p < 2^39 then q+43 else 177+76*q)
      let d := ((Finset.range p).filter (fun i =>
        w.getD (i % p) 0 ≠ w.getD ((i+t) % p) 0)).card
      let E := ∑ i ∈ Finset.range p, (w.getD ((i+t) % p) 0 - w.getD (i % p) 0)
      let r := min t (p-t)
      117*p*200^d ≤ (317^d-200^d)*(200*B + min (117*r) (200*E)) ∧
      (4 ≤ d ∧ 9 ≤ E ∧ (r ≤ 48 → 17 ≤ d)) ∧
      (∀ k N : ℕ, 0 < k → N ≤ p →
        let ρ := fun j : ℕ => min ((j*t)%p) (p-(j*t)%p)
        let b := ρ k
        let E' := ∑ i ∈ Finset.range p, (w.getD ((i+b) % p) 0 - w.getD (i % p) 0)
        0 < b → (∀ j : ℕ, 0 < j → j < k → N ≤ ρ j) →
          117*(N+1)*200^(d+1) ≤ (317^(d+1)-200^(d+1))*(200*B + min (117*b) (200*E')))) :
    ¬(2 ^ w.sum - 3 ^ w.length) ∣ syracuseAffineConstant w := by
  intro hd
  have hu := power_strip w hstrip
  obtain ⟨_, _, _, _, hfour⟩ := syracuse_primitive_word_four_change_rotation
  have hf := to_four w hgap hd (fun t ht hl hh hc =>
    (hfour w hpositive hprimitive hgap t ht hl hh hc).1)
  have hc := to_columns w hgap hd hu
    (syracuse_primitive_word_exceptional_columns w hpositive hprimitive hgap)
  have hw := to_windows w hgap hd hrotated hu
    (syracuse_primitive_word_low_windows w hpositive hprimitive hgap).2.2
  exact syracuse_primitive_word_residual_after_columns_and_windows w hpositive hprimitive hgap hrotated hcoords
    hruns hperiod hcharge hstrip hedits hreturns hf hc hw hd

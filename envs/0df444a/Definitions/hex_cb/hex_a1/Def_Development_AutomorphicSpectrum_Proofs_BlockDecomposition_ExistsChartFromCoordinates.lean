-- Prove2me | Definitions.hex_cb.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsChartFromCoordinates
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsChartFromCoordinates
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T19:30:22.906111+00:00
-- url     : https://prove2.me/theorems/cba1762d-a188-5aca-9ea0-266ed00f6c39
-- title:
--   Exists Chart From Coordinates
-- statement:
--   Definitions and structural lemmas for Exists Chart From Coordinates, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsChartFromCoordinates.lean

import Mathlib
import Definitions.hex_4a.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_InclStd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
noncomputable section
namespace GlobalTheory.CompanionTheory.ChartAlg
section DP
variable {B : Type} [CommRing B]
def HasDP (J : Ideal B) (x : B) : Prop :=
  ∃ y : ℕ → B, y 0 = 1 ∧ (∀ n, n ≠ 0 → y n ∈ J) ∧ ∀ n, (n.factorial : B) * y n = x ^ n
theorem fact_sum (x x' : B) (y y' : ℕ → B) (h : ∀ n, (n.factorial : B) * y n = x ^ n)
    (h' : ∀ n, (n.factorial : B) * y' n = x' ^ n) (n : ℕ) :
    (n.factorial : B) * ∑ k ∈ Finset.HasAntidiagonal.antidiagonal n, y k.1 * y' k.2 = (x + x') ^ n := by
  rw [(Commute.all x x').add_pow' n, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  obtain rfl : k.1 + k.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.1 hk
  rw [← h k.1, ← h' k.2, nsmul_eq_mul]
  have e : ((k.1 + k.2).factorial : B) = ((k.1 + k.2).choose k.1 : B) * k.1.factorial * k.2.factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k.1 k.2)
    rw [Nat.add_sub_cancel_left] at this
    have := congrArg (Nat.cast : ℕ → B) this
    push_cast at this
    exact this.symm
  rw [e]
  ring
variable (J : Ideal B) (h : ∀ x ∈ J, HasDP J x)
open Classical in

def dpOf (n : ℕ) (x : B) : B := if hx : x ∈ J then (h x hx).choose n else 0
variable {J h}
theorem dpOf_zero {x : B} (hx : x ∈ J) : dpOf J h 0 x = 1 := by
  rw [dpOf, dif_pos hx]
  exact (h x hx).choose_spec.1
theorem dpOf_mem {n : ℕ} {x : B} (hn : n ≠ 0) (hx : x ∈ J) : dpOf J h n x ∈ J := by
  rw [dpOf, dif_pos hx]
  exact (h x hx).choose_spec.2.1 n hn
theorem dpOf_spec (n : ℕ) {x : B} (hx : x ∈ J) : (n.factorial : B) * dpOf J h n x = x ^ n := by
  rw [dpOf, dif_pos hx]
  exact (h x hx).choose_spec.2.2 n
theorem cancel (hn : ∀ n : ℕ, n ≠ 0 → ∀ x : B, (n : B) * x = 0 → x = 0) {m : ℕ} (hm : m ≠ 0) {a b : B}
    (e : (m : B) * a = (m : B) * b) : a = b :=
  sub_eq_zero.1 (hn m hm _ (by rw [mul_sub, e, sub_self]))
theorem dpOf_eq (hn : ∀ n : ℕ, n ≠ 0 → ∀ x : B, (n : B) * x = 0 → x = 0) {n : ℕ} {x z : B} (hx : x ∈ J)
    (e : (n.factorial : B) * z = x ^ n) : dpOf J h n x = z :=
  cancel hn n.factorial_ne_zero ((dpOf_spec n hx).trans e.symm)
variable (J h) in

def dpExt (hn : ∀ n : ℕ, n ≠ 0 → ∀ x : B, (n : B) * x = 0 → x = 0) : DividedPowers J where
  dpow := dpOf J h
  dpow_null {n x} hx := by rw [dpOf, dif_neg hx]
  dpow_zero hx := dpOf_zero hx
  dpow_one {x} hx := by
    have := dpOf_spec (h := h) 1 hx
    simpa using this
  dpow_mem hn hx := dpOf_mem hn hx
  dpow_add {n x y} hx hy := dpOf_eq hn (J.add_mem hx hy)
    (fact_sum x y _ _ (fun k => dpOf_spec k hx) (fun k => dpOf_spec k hy) n)
  dpow_mul {n a x} hx := dpOf_eq hn (J.mul_mem_left a hx) (by
    rw [mul_pow, ← dpOf_spec (h := h) n hx]
    ring)
  mul_dpow {m n x} hx := by
    have hne : m.factorial * n.factorial ≠ 0 := Nat.mul_ne_zero m.factorial_ne_zero n.factorial_ne_zero
    refine cancel hn hne ?_
    have e : (((m + n).choose m : ℕ) : B) * m.factorial * n.factorial = ((m + n).factorial : B) := by
      have := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right m n)
      rw [Nat.add_sub_cancel_left] at this
      have := congrArg (Nat.cast : ℕ → B) this
      push_cast at this
      exact this
    calc ((m.factorial * n.factorial : ℕ) : B) * (dpOf J h m x * dpOf J h n x)
        = ((m.factorial : B) * dpOf J h m x) * ((n.factorial : B) * dpOf J h n x) := by push_cast; ring
      _ = x ^ (m + n) := by rw [dpOf_spec m hx, dpOf_spec n hx, pow_add]
      _ = ((m + n).factorial : B) * dpOf J h (m + n) x := (dpOf_spec _ hx).symm
      _ = ((m.factorial * n.factorial : ℕ) : B) * (((m + n).choose m : ℕ) * dpOf J h (m + n) x) := by
        rw [← e]; push_cast; ring
  dpow_comp {m n x} hn0 hx := by
    have hy := dpOf_mem (h := h) hn0 hx
    have hne : m.factorial * n.factorial ^ m ≠ 0 :=
      Nat.mul_ne_zero m.factorial_ne_zero (pow_ne_zero _ n.factorial_ne_zero)
    refine cancel hn hne ?_
    have e : ((m.uniformBell n : ℕ) : B) * (n.factorial : B) ^ m * m.factorial = ((m * n).factorial : B) := by
      have := congrArg (Nat.cast : ℕ → B) (Nat.uniformBell_mul_eq m hn0)
      push_cast at this
      exact this
    calc ((m.factorial * n.factorial ^ m : ℕ) : B) * dpOf J h m (dpOf J h n x)
        = (n.factorial : B) ^ m * ((m.factorial : B) * dpOf J h m (dpOf J h n x)) := by push_cast; ring
      _ = ((n.factorial : B) * dpOf J h n x) ^ m := by rw [dpOf_spec m hy, mul_pow]
      _ = x ^ (m * n) := by rw [dpOf_spec n hx, ← pow_mul, mul_comm]
      _ = ((m * n).factorial : B) * dpOf J h (m * n) x := (dpOf_spec _ hx).symm
      _ = ((m.factorial * n.factorial ^ m : ℕ) : B) * ((m.uniformBell n : ℕ) * dpOf J h (m * n) x) := by
        rw [← e]; push_cast; ring
end DP
section P
variable {B : Type} [CommRing B] {J : Ideal B} (δ : DividedPowers J)
variable {R : Type} [CommRing R] {I : Ideal R} (γ : DividedPowers I)
end P
section Alg
variable {O R G : Type} [CommRing O] [CommRing R] [CommRing G] [Algebra O R] [Algebra O G]
end Alg
section Sch
variable {O : Type} [CommRing O] {X : Scheme.{0}} {V : X.Opens}
end Sch
section Rep
variable {O R : Type} [CommRing O] [CommRing R] [Algebra O R] {I : Ideal R} {X : Scheme.{0}}
  {q : X ⟶ Spec (CommRingCat.of O)} {κ : O →+* R ⧸ I} {V : X.Opens} [Algebra O Γ(X, V)]
end Rep
end GlobalTheory.CompanionTheory.ChartAlg



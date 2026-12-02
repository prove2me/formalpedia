-- Prove2me | solution 1 for LefebvreVariations.fiducial_d8
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-01T15:34:57.908348+00:00
-- url     : https://prove2.me/submissions/345847a9-ee49-4529-a818-2d2fbb9d2f07

import Mathlib

set_option autoImplicit false

section FiducialD8Helpers

private structure G1 where
  a : ℤ
  b : ℤ
  deriving DecidableEq

private structure G2 where
  a : G1
  b : G1
  deriving DecidableEq

private structure G3 where
  a : G2
  b : G2
  deriving DecidableEq

private structure G4 where
  a : G3
  b : G3
  deriving DecidableEq

private structure G5 where
  a : G4
  b : G4
  deriving DecidableEq

private def G1.add (x y : G1) : G1 := ⟨x.a + y.a, x.b + y.b⟩
private def G1.sub (x y : G1) : G1 := ⟨x.a - y.a, x.b - y.b⟩
private def G1.neg (x : G1) : G1 := ⟨-x.a, -x.b⟩
private def G1.mul (x y : G1) : G1 := ⟨x.a * y.a + 2 * (x.b * y.b), x.a * y.b + x.b * y.a⟩
private def G1.smul (k : ℤ) (x : G1) : G1 := ⟨k * x.a, k * x.b⟩
private def G1.mulW2 (x : G1) : G1 := ⟨2 * x.b, x.a⟩

private def G2.add (x y : G2) : G2 := ⟨x.a.add y.a, x.b.add y.b⟩
private def G2.sub (x y : G2) : G2 := ⟨x.a.sub y.a, x.b.sub y.b⟩
private def G2.neg (x : G2) : G2 := ⟨x.a.neg, x.b.neg⟩
private def G2.mul (x y : G2) : G2 :=
  let p1 := x.a.mul y.a; let p2 := x.b.mul y.b
  ⟨p1.add (p2.smul 5), ((x.a.add x.b).mul (y.a.add y.b)).sub (p1.add p2)⟩
private def G2.smul (k : ℤ) (x : G2) : G2 := ⟨x.a.smul k, x.b.smul k⟩
private def G2.mulW2 (x : G2) : G2 := ⟨x.a.mulW2, x.b.mulW2⟩

private def G3.add (x y : G3) : G3 := ⟨x.a.add y.a, x.b.add y.b⟩
private def G3.sub (x y : G3) : G3 := ⟨x.a.sub y.a, x.b.sub y.b⟩
private def G3.neg (x : G3) : G3 := ⟨x.a.neg, x.b.neg⟩
private def G3.mul (x y : G3) : G3 :=
  let p1 := x.a.mul y.a; let p2 := x.b.mul y.b
  ⟨p1.add (G2.mul ⟨⟨2, 1⟩, ⟨0, 0⟩⟩ p2), ((x.a.add x.b).mul (y.a.add y.b)).sub (p1.add p2)⟩
private def G3.smul (k : ℤ) (x : G3) : G3 := ⟨x.a.smul k, x.b.smul k⟩
private def G3.mulW2 (x : G3) : G3 := ⟨x.a.mulW2, x.b.mulW2⟩

private def G4.zero : G4 := ⟨⟨⟨⟨0,0⟩,⟨0,0⟩⟩,⟨⟨0,0⟩,⟨0,0⟩⟩⟩, ⟨⟨⟨0,0⟩,⟨0,0⟩⟩,⟨⟨0,0⟩,⟨0,0⟩⟩⟩⟩
private def G4.add (x y : G4) : G4 := ⟨x.a.add y.a, x.b.add y.b⟩
private def G4.sub (x y : G4) : G4 := ⟨x.a.sub y.a, x.b.sub y.b⟩
private def G4.neg (x : G4) : G4 := ⟨x.a.neg, x.b.neg⟩
private def G4.mul (x y : G4) : G4 :=
  let p1 := x.a.mul y.a; let p2 := x.b.mul y.b
  ⟨p1.add (G3.mul ⟨⟨⟨-1, 0⟩, ⟨1, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩ p2), ((x.a.add x.b).mul (y.a.add y.b)).sub (p1.add p2)⟩
private def G4.smul (k : ℤ) (x : G4) : G4 := ⟨x.a.smul k, x.b.smul k⟩
private def G4.mulW2 (x : G4) : G4 := ⟨x.a.mulW2, x.b.mulW2⟩

private def G5.zero : G5 := ⟨G4.zero, G4.zero⟩
private def G5.add (x y : G5) : G5 := ⟨x.a.add y.a, x.b.add y.b⟩
private def G5.conj (x : G5) : G5 := ⟨x.a, x.b.neg⟩
private def G5.mul (x y : G5) : G5 :=
  let p1 := x.a.mul y.a; let p2 := x.b.mul y.b
  ⟨p1.sub p2, ((x.a.add x.b).mul (y.a.add y.b)).sub (p1.add p2)⟩
private def G5.normSq (x : G5) : G4 := (x.a.mul x.a).add (x.b.mul x.b)
private def G5.mulZ8 (k : ℕ) (x : G5) : G5 :=
  match k with
  | 0 => ⟨x.a.smul 2, x.b.smul 2⟩
  | 1 => ⟨(x.a.sub x.b).mulW2, (x.a.add x.b).mulW2⟩
  | 2 => ⟨x.b.neg.smul 2, x.a.smul 2⟩
  | 3 => ⟨(x.a.add x.b).neg.mulW2, (x.a.sub x.b).mulW2⟩
  | 4 => ⟨x.a.neg.smul 2, x.b.neg.smul 2⟩
  | 5 => ⟨(x.b.sub x.a).mulW2, (x.a.add x.b).neg.mulW2⟩
  | 6 => ⟨x.b.smul 2, x.a.neg.smul 2⟩
  | _ => ⟨(x.a.add x.b).mulW2, (x.b.sub x.a).mulW2⟩

private def phi8 : ℕ → G5
  | 0 => ⟨⟨⟨⟨⟨(8 : ℤ), (0 : ℤ)⟩, ⟨(0 : ℤ), (0 : ℤ)⟩⟩, ⟨⟨(0 : ℤ), (0 : ℤ)⟩, ⟨(0 : ℤ), (0 : ℤ)⟩⟩⟩, ⟨⟨⟨(0 : ℤ), (0 : ℤ)⟩, ⟨(0 : ℤ), (0 : ℤ)⟩⟩, ⟨⟨(0 : ℤ), (0 : ℤ)⟩, ⟨(0 : ℤ), (0 : ℤ)⟩⟩⟩⟩, ⟨⟨⟨⟨(0 : ℤ), (0 : ℤ)⟩, ⟨(0 : ℤ), (0 : ℤ)⟩⟩, ⟨⟨(0 : ℤ), (0 : ℤ)⟩, ⟨(0 : ℤ), (0 : ℤ)⟩⟩⟩, ⟨⟨⟨(0 : ℤ), (0 : ℤ)⟩, ⟨(0 : ℤ), (0 : ℤ)⟩⟩, ⟨⟨(0 : ℤ), (0 : ℤ)⟩, ⟨(0 : ℤ), (0 : ℤ)⟩⟩⟩⟩⟩
  | 1 => ⟨⟨⟨⟨⟨(0 : ℤ), (-4 : ℤ)⟩, ⟨(0 : ℤ), (0 : ℤ)⟩⟩, ⟨⟨(4 : ℤ), (-2 : ℤ)⟩, ⟨(0 : ℤ), (0 : ℤ)⟩⟩⟩, ⟨⟨⟨(6 : ℤ), (0 : ℤ)⟩, ⟨(2 : ℤ), (0 : ℤ)⟩⟩, ⟨⟨(3 : ℤ), (0 : ℤ)⟩, ⟨(1 : ℤ), (0 : ℤ)⟩⟩⟩⟩, ⟨⟨⟨⟨(0 : ℤ), (0 : ℤ)⟩, ⟨(0 : ℤ), (0 : ℤ)⟩⟩, ⟨⟨(0 : ℤ), (2 : ℤ)⟩, ⟨(0 : ℤ), (0 : ℤ)⟩⟩⟩, ⟨⟨⟨(0 : ℤ), (0 : ℤ)⟩, ⟨(0 : ℤ), (0 : ℤ)⟩⟩, ⟨⟨(3 : ℤ), (-3 : ℤ)⟩, ⟨(1 : ℤ), (-1 : ℤ)⟩⟩⟩⟩⟩
  | 2 => ⟨⟨⟨⟨⟨(0 : ℤ), (0 : ℤ)⟩, ⟨(0 : ℤ), (0 : ℤ)⟩⟩, ⟨⟨(0 : ℤ), (0 : ℤ)⟩, ⟨(0 : ℤ), (0 : ℤ)⟩⟩⟩, ⟨⟨⟨(0 : ℤ), (-6 : ℤ)⟩, ⟨(0 : ℤ), (-2 : ℤ)⟩⟩, ⟨⟨(0 : ℤ), (0 : ℤ)⟩, ⟨(0 : ℤ), (0 : ℤ)⟩⟩⟩⟩, ⟨⟨⟨⟨(0 : ℤ), (0 : ℤ)⟩, ⟨(0 : ℤ), (0 : ℤ)⟩⟩, ⟨⟨(0 : ℤ), (0 : ℤ)⟩, ⟨(0 : ℤ), (0 : ℤ)⟩⟩⟩, ⟨⟨⟨(0 : ℤ), (0 : ℤ)⟩, ⟨(0 : ℤ), (0 : ℤ)⟩⟩, ⟨⟨(0 : ℤ), (0 : ℤ)⟩, ⟨(0 : ℤ), (0 : ℤ)⟩⟩⟩⟩⟩
  | 3 => ⟨⟨⟨⟨⟨(0 : ℤ), (-4 : ℤ)⟩, ⟨(0 : ℤ), (0 : ℤ)⟩⟩, ⟨⟨(-4 : ℤ), (2 : ℤ)⟩, ⟨(0 : ℤ), (0 : ℤ)⟩⟩⟩, ⟨⟨⟨(-6 : ℤ), (0 : ℤ)⟩, ⟨(-2 : ℤ), (0 : ℤ)⟩⟩, ⟨⟨(3 : ℤ), (0 : ℤ)⟩, ⟨(1 : ℤ), (0 : ℤ)⟩⟩⟩⟩, ⟨⟨⟨⟨(0 : ℤ), (0 : ℤ)⟩, ⟨(0 : ℤ), (0 : ℤ)⟩⟩, ⟨⟨(0 : ℤ), (-2 : ℤ)⟩, ⟨(0 : ℤ), (0 : ℤ)⟩⟩⟩, ⟨⟨⟨(0 : ℤ), (0 : ℤ)⟩, ⟨(0 : ℤ), (0 : ℤ)⟩⟩, ⟨⟨(3 : ℤ), (-3 : ℤ)⟩, ⟨(1 : ℤ), (-1 : ℤ)⟩⟩⟩⟩⟩
  | 4 => ⟨⟨⟨⟨⟨(-8 : ℤ), (0 : ℤ)⟩, ⟨(0 : ℤ), (0 : ℤ)⟩⟩, ⟨⟨(0 : ℤ), (0 : ℤ)⟩, ⟨(0 : ℤ), (0 : ℤ)⟩⟩⟩, ⟨⟨⟨(0 : ℤ), (0 : ℤ)⟩, ⟨(0 : ℤ), (0 : ℤ)⟩⟩, ⟨⟨(0 : ℤ), (0 : ℤ)⟩, ⟨(0 : ℤ), (0 : ℤ)⟩⟩⟩⟩, ⟨⟨⟨⟨(0 : ℤ), (0 : ℤ)⟩, ⟨(0 : ℤ), (0 : ℤ)⟩⟩, ⟨⟨(0 : ℤ), (0 : ℤ)⟩, ⟨(0 : ℤ), (0 : ℤ)⟩⟩⟩, ⟨⟨⟨(0 : ℤ), (0 : ℤ)⟩, ⟨(0 : ℤ), (0 : ℤ)⟩⟩, ⟨⟨(0 : ℤ), (0 : ℤ)⟩, ⟨(0 : ℤ), (0 : ℤ)⟩⟩⟩⟩⟩
  | 5 => ⟨⟨⟨⟨⟨(0 : ℤ), (-4 : ℤ)⟩, ⟨(0 : ℤ), (0 : ℤ)⟩⟩, ⟨⟨(-4 : ℤ), (2 : ℤ)⟩, ⟨(0 : ℤ), (0 : ℤ)⟩⟩⟩, ⟨⟨⟨(6 : ℤ), (0 : ℤ)⟩, ⟨(2 : ℤ), (0 : ℤ)⟩⟩, ⟨⟨(-3 : ℤ), (0 : ℤ)⟩, ⟨(-1 : ℤ), (0 : ℤ)⟩⟩⟩⟩, ⟨⟨⟨⟨(0 : ℤ), (0 : ℤ)⟩, ⟨(0 : ℤ), (0 : ℤ)⟩⟩, ⟨⟨(0 : ℤ), (-2 : ℤ)⟩, ⟨(0 : ℤ), (0 : ℤ)⟩⟩⟩, ⟨⟨⟨(0 : ℤ), (0 : ℤ)⟩, ⟨(0 : ℤ), (0 : ℤ)⟩⟩, ⟨⟨(-3 : ℤ), (3 : ℤ)⟩, ⟨(-1 : ℤ), (1 : ℤ)⟩⟩⟩⟩⟩
  | 6 => ⟨⟨⟨⟨⟨(0 : ℤ), (0 : ℤ)⟩, ⟨(0 : ℤ), (0 : ℤ)⟩⟩, ⟨⟨(0 : ℤ), (0 : ℤ)⟩, ⟨(0 : ℤ), (0 : ℤ)⟩⟩⟩, ⟨⟨⟨(0 : ℤ), (6 : ℤ)⟩, ⟨(0 : ℤ), (2 : ℤ)⟩⟩, ⟨⟨(0 : ℤ), (0 : ℤ)⟩, ⟨(0 : ℤ), (0 : ℤ)⟩⟩⟩⟩, ⟨⟨⟨⟨(0 : ℤ), (0 : ℤ)⟩, ⟨(0 : ℤ), (0 : ℤ)⟩⟩, ⟨⟨(0 : ℤ), (0 : ℤ)⟩, ⟨(0 : ℤ), (0 : ℤ)⟩⟩⟩, ⟨⟨⟨(0 : ℤ), (0 : ℤ)⟩, ⟨(0 : ℤ), (0 : ℤ)⟩⟩, ⟨⟨(0 : ℤ), (0 : ℤ)⟩, ⟨(0 : ℤ), (0 : ℤ)⟩⟩⟩⟩⟩
  | _ => ⟨⟨⟨⟨⟨(0 : ℤ), (-4 : ℤ)⟩, ⟨(0 : ℤ), (0 : ℤ)⟩⟩, ⟨⟨(4 : ℤ), (-2 : ℤ)⟩, ⟨(0 : ℤ), (0 : ℤ)⟩⟩⟩, ⟨⟨⟨(-6 : ℤ), (0 : ℤ)⟩, ⟨(-2 : ℤ), (0 : ℤ)⟩⟩, ⟨⟨(-3 : ℤ), (0 : ℤ)⟩, ⟨(-1 : ℤ), (0 : ℤ)⟩⟩⟩⟩, ⟨⟨⟨⟨(0 : ℤ), (0 : ℤ)⟩, ⟨(0 : ℤ), (0 : ℤ)⟩⟩, ⟨⟨(0 : ℤ), (2 : ℤ)⟩, ⟨(0 : ℤ), (0 : ℤ)⟩⟩⟩, ⟨⟨⟨(0 : ℤ), (0 : ℤ)⟩, ⟨(0 : ℤ), (0 : ℤ)⟩⟩, ⟨⟨(-3 : ℤ), (3 : ℤ)⟩, ⟨(-1 : ℤ), (1 : ℤ)⟩⟩⟩⟩⟩

private def norm8 : G4 :=
  (List.range 8).foldl (fun acc x => acc.add (phi8 x).normSq) G4.zero

private def check8Pair (a b : ℕ) : Bool :=
  let rhs := (norm8.mul norm8).smul 4
  let s := (List.range 8).foldl (fun acc x =>
    acc.add (G5.mulZ8 ((b * x) % 8) ((phi8 x).conj.mul (phi8 ((x + a) % 8))))) G5.zero
  s.normSq.smul 9 == rhs

private def check8All : Bool :=
  (List.range 8).all fun a => (List.range 8).all fun b =>
    if a == 0 && b == 0 then true else check8Pair a b

private lemma check8_ok : check8All = true := by decide +kernel

private lemma fiducial_of_unnormalized {d : ℕ} [NeZero d]
    (φ : ZMod d → ℂ) (c : ℝ) (hc : 0 < c) (hN : 0 < ∑ x : ZMod d, Complex.normSq (φ x))
    (h : ∀ a b : ZMod d, (a, b) ≠ (0, 0) →
      ((d : ℝ) + 1) * Complex.normSq (∑ x : ZMod d,
        star (φ x) * (((c : ℂ) * ZMod.stdAddChar (b * x)) * φ (x + a))) =
      c ^ 2 * (∑ x : ZMod d, Complex.normSq (φ x)) ^ 2) :
    ∃ ψ : ZMod d → ℂ,
      (∑ x : ZMod d, Complex.normSq (ψ x)) = 1 ∧
      ∀ a b : ZMod d, (a, b) ≠ (0, 0) →
        Complex.normSq (∑ x : ZMod d, star (ψ x) *
          (ZMod.stdAddChar (b * x) * ψ (x + a))) = (((d : ℕ) : ℝ) + 1)⁻¹ := by
  let N : ℝ := ∑ x : ZMod d, Complex.normSq (φ x)
  let s : ℝ := Real.sqrt N
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hN
  have hs_sq : s ^ 2 = N := Real.sq_sqrt hN.le
  refine ⟨fun x => ((s : ℂ)⁻¹) * φ x, ?_, ?_⟩
  · have hsum : ∑ x : ZMod d, Complex.normSq ((s : ℂ)⁻¹ * φ x) = (s ^ 2)⁻¹ * N := by
      simp only [map_mul, map_inv₀, Complex.normSq_ofReal, ← Finset.mul_sum, sq, N]
    rw [hsum, hs_sq, inv_mul_cancel₀ hN.ne']
  · intro a b hab
    have h1 := h a b hab
    have hfac : ∑ x : ZMod d, star ((s : ℂ)⁻¹ * φ x) * (ZMod.stdAddChar (b * x) * ((s : ℂ)⁻¹ * φ (x + a))) =
        ((s ^ 2 * c : ℝ) : ℂ)⁻¹ * ∑ x : ZMod d, star (φ x) * (((c : ℂ) * ZMod.stdAddChar (b * x)) * φ (x + a)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hsc : star ((s : ℂ)⁻¹) = (s : ℂ)⁻¹ := by simp
      rw [star_mul', hsc]
      have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
      have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
      push_cast
      field_simp [hc0, hs0]
    rw [hfac, map_mul, map_inv₀, Complex.normSq_ofReal]
    have hnc : (N * c) ^ 2 ≠ 0 := by positivity
    have hmul_eq : ((d : ℝ) + 1) * (((s ^ 2 * c) ^ 2)⁻¹ *
        Complex.normSq (∑ x : ZMod d, star (φ x) * (((c : ℂ) * ZMod.stdAddChar (b * x)) * φ (x + a)))) = 1 := by
      calc ((d : ℝ) + 1) * (((s ^ 2 * c) ^ 2)⁻¹ * Complex.normSq _)
          = ((s ^ 2 * c) ^ 2)⁻¹ * (((d : ℝ) + 1) * Complex.normSq _) := by ring
        _ = ((s ^ 2 * c) ^ 2)⁻¹ * (c ^ 2 * N ^ 2) := by rw [h1]
        _ = ((N * c) ^ 2)⁻¹ * (N * c) ^ 2 := by rw [hs_sq]; ring
        _ = 1 := inv_mul_cancel₀ hnc
    have hns_sq : ((s ^ 2 * c) * (s ^ 2 * c))⁻¹ = ((s ^ 2 * c) ^ 2)⁻¹ := by ring
    rw [hns_sq]
    exact eq_inv_of_mul_eq_one_right hmul_eq

private lemma stdAddChar_val_pow {d : ℕ} [NeZero d] (u : ZMod d) :
    ZMod.stdAddChar u = (ZMod.stdAddChar (1 : ZMod d)) ^ u.val := by
  have hu : u = u.val • (1 : ZMod d) := by simp
  conv_lhs => rw [hu]
  exact AddChar.map_nsmul_eq_pow _ _ _

private lemma stdAddChar_pow_d {d : ℕ} [NeZero d] :
    (ZMod.stdAddChar (1 : ZMod d)) ^ d = 1 := by
  rw [← AddChar.map_nsmul_eq_pow]
  have hd : d • (1 : ZMod d) = 0 := by simp
  rw [hd, AddChar.map_zero_eq_one]

private lemma stdAddChar_mul_star {d : ℕ} [NeZero d] (u : ZMod d) :
    ZMod.stdAddChar u * star (ZMod.stdAddChar u) = 1 := by
  have hu : u = ((u.val : ℤ) : ZMod d) := by simp
  rw [hu, ZMod.stdAddChar_coe]
  set t : ℝ := 2 * Real.pi * (u.val : ℝ) / (d : ℝ)
  have harg : (2 * Real.pi * Complex.I * ((u.val : ℤ) : ℂ) / (d : ℕ) : ℂ) = (t : ℂ) * Complex.I := by
    dsimp [t]; push_cast; ring
  rw [harg]
  have hconj : star (Complex.exp ((t : ℂ) * Complex.I)) = Complex.exp (-((t : ℂ) * Complex.I)) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    simp [Complex.conj_ofReal]
  rw [hconj, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]

private lemma foldl_range_eval {α β : Type*} [AddCommMonoid β]
    (addA : α → α → α) (ev : α → β) (hadd : ∀ u v, ev (addA u v) = ev u + ev v)
    (f : ℕ → α) (n : ℕ) (init : α) :
    ev ((List.range n).foldl (fun acc x => addA acc (f x)) init) =
      ev init + ∑ i ∈ Finset.range n, ev (f i) := by
  induction n generalizing init with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      hadd, ih, Finset.sum_range_succ, add_assoc]

private lemma zmod_sum_eq_range {d : ℕ} [NeZero d] {β : Type*} [AddCommMonoid β]
    (f : ℕ → β) :
    (∑ x : ZMod d, f x.val) = ∑ i ∈ Finset.range d, f i := by
  cases d with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ m =>
    change (∑ x : Fin (m + 1), f x.val) = ∑ i ∈ Finset.range (m + 1), f i
    exact Fin.sum_univ_eq_sum_range f (m + 1)

private lemma zeta8_val :
    (2 : ℂ) * ZMod.stdAddChar (1 : ZMod 8) = (Real.sqrt 2 : ℂ) + (Real.sqrt 2 : ℂ) * Complex.I := by
  have h1 : ZMod.stdAddChar (1 : ZMod 8) = Complex.exp (2 * Real.pi * Complex.I * ((1 : ℤ) : ℂ) / (8 : ℕ)) :=
    ZMod.stdAddChar_coe (N := 8) 1
  have harg : (2 * Real.pi * Complex.I * ((1 : ℤ) : ℂ) / (8 : ℕ) : ℂ) = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h1, harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_four, Real.sin_pi_div_four]
  push_cast; ring

private noncomputable def evalG1 (x : G1) : ℝ := (x.a : ℝ) + (x.b : ℝ) * Real.sqrt 2
private noncomputable def evalG2 (x : G2) : ℝ := evalG1 x.a + evalG1 x.b * Real.sqrt 5
private noncomputable def evalG3 (x : G3) : ℝ := evalG2 x.a + evalG2 x.b * Real.sqrt (2 + Real.sqrt 2)
private noncomputable def evalG4 (x : G4) : ℝ := evalG3 x.a + evalG3 x.b * Real.sqrt (Real.sqrt 5 - 1)
private noncomputable def evalG5 (x : G5) : ℂ := (evalG4 x.a : ℂ) + (evalG4 x.b : ℂ) * Complex.I

private lemma evalG1_add (x y : G1) : evalG1 (x.add y) = evalG1 x + evalG1 y := by
  simp only [evalG1, G1.add, Int.cast_add]; ring
private lemma evalG1_sub (x y : G1) : evalG1 (x.sub y) = evalG1 x - evalG1 y := by
  simp only [evalG1, G1.sub, Int.cast_sub]; ring
private lemma evalG1_neg (x : G1) : evalG1 x.neg = -evalG1 x := by
  simp only [evalG1, G1.neg, Int.cast_neg]; ring
private lemma evalG1_smul (k : ℤ) (x : G1) : evalG1 (x.smul k) = (k : ℝ) * evalG1 x := by
  simp only [evalG1, G1.smul, Int.cast_mul]; ring
private lemma evalG1_mulW2 (x : G1) : evalG1 x.mulW2 = evalG1 x * Real.sqrt 2 := by
  have hw2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [evalG1, G1.mulW2, Int.cast_mul, Int.cast_ofNat]
  linear_combination -(x.b : ℝ) * hw2
private lemma evalG1_mul (x y : G1) : evalG1 (x.mul y) = evalG1 x * evalG1 y := by
  have hw2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [evalG1, G1.mul, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
  linear_combination -(x.b : ℝ) * (y.b : ℝ) * hw2

private lemma evalG2_add (x y : G2) : evalG2 (x.add y) = evalG2 x + evalG2 y := by
  simp only [evalG2, G2.add, evalG1_add]; ring
private lemma evalG2_sub (x y : G2) : evalG2 (x.sub y) = evalG2 x - evalG2 y := by
  simp only [evalG2, G2.sub, evalG1_sub]; ring
private lemma evalG2_neg (x : G2) : evalG2 x.neg = -evalG2 x := by
  simp only [evalG2, G2.neg, evalG1_neg]; ring
private lemma evalG2_smul (k : ℤ) (x : G2) : evalG2 (x.smul k) = (k : ℝ) * evalG2 x := by
  simp only [evalG2, G2.smul, evalG1_smul]; ring
private lemma evalG2_mulW2 (x : G2) : evalG2 x.mulW2 = evalG2 x * Real.sqrt 2 := by
  simp only [evalG2, G2.mulW2, evalG1_mulW2]; ring
private lemma evalG2_mul (x y : G2) : evalG2 (x.mul y) = evalG2 x * evalG2 y := by
  have hw5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  simp only [evalG2, G2.mul, evalG1_add, evalG1_sub, evalG1_smul, evalG1_mul, Int.cast_ofNat]
  linear_combination -(evalG1 x.b * evalG1 y.b) * hw5

private lemma evalG3_add (x y : G3) : evalG3 (x.add y) = evalG3 x + evalG3 y := by
  simp only [evalG3, G3.add, evalG2_add]; ring
private lemma evalG3_sub (x y : G3) : evalG3 (x.sub y) = evalG3 x - evalG3 y := by
  simp only [evalG3, G3.sub, evalG2_sub]; ring
private lemma evalG3_neg (x : G3) : evalG3 x.neg = -evalG3 x := by
  simp only [evalG3, G3.neg, evalG2_neg]; ring
private lemma evalG3_smul (k : ℤ) (x : G3) : evalG3 (x.smul k) = (k : ℝ) * evalG3 x := by
  simp only [evalG3, G3.smul, evalG2_smul]; ring
private lemma evalG3_mulW2 (x : G3) : evalG3 x.mulW2 = evalG3 x * Real.sqrt 2 := by
  simp only [evalG3, G3.mulW2, evalG2_mulW2]; ring
private lemma evalG3_mul (x y : G3) : evalG3 (x.mul y) = evalG3 x * evalG3 y := by
  have hs1 : Real.sqrt (2 + Real.sqrt 2) ^ 2 = 2 + Real.sqrt 2 := Real.sq_sqrt (by positivity)
  have hd : evalG2 ⟨⟨2, 1⟩, ⟨0, 0⟩⟩ = 2 + Real.sqrt 2 := by simp [evalG2, evalG1]
  simp only [evalG3, G3.mul, evalG2_add, evalG2_sub, evalG2_mul, hd]
  linear_combination -(evalG2 x.b * evalG2 y.b) * hs1

private lemma evalG4_zero : evalG4 G4.zero = 0 := by simp [evalG4, G4.zero, evalG3, evalG2, evalG1]
private lemma evalG4_add (x y : G4) : evalG4 (x.add y) = evalG4 x + evalG4 y := by
  simp only [evalG4, G4.add, evalG3_add]; ring
private lemma evalG4_sub (x y : G4) : evalG4 (x.sub y) = evalG4 x - evalG4 y := by
  simp only [evalG4, G4.sub, evalG3_sub]; ring
private lemma evalG4_neg (x : G4) : evalG4 x.neg = -evalG4 x := by
  simp only [evalG4, G4.neg, evalG3_neg]; ring
private lemma evalG4_smul (k : ℤ) (x : G4) : evalG4 (x.smul k) = (k : ℝ) * evalG4 x := by
  simp only [evalG4, G4.smul, evalG3_smul]; ring
private lemma evalG4_mulW2 (x : G4) : evalG4 x.mulW2 = evalG4 x * Real.sqrt 2 := by
  simp only [evalG4, G4.mulW2, evalG3_mulW2]; ring
private lemma evalG4_mul (x y : G4) : evalG4 (x.mul y) = evalG4 x * evalG4 y := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5_ge : 1 ≤ Real.sqrt 5 := by nlinarith [Real.sqrt_nonneg 5]
  have hs2 : Real.sqrt (Real.sqrt 5 - 1) ^ 2 = Real.sqrt 5 - 1 := Real.sq_sqrt (by linarith)
  have hd : evalG3 ⟨⟨⟨-1, 0⟩, ⟨1, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩ = Real.sqrt 5 - 1 := by
    simp [evalG3, evalG2, evalG1]; ring
  simp only [evalG4, G4.mul, evalG3_add, evalG3_sub, evalG3_mul, hd]
  linear_combination -(evalG3 x.b * evalG3 y.b) * hs2

private lemma evalG5_zero : evalG5 G5.zero = 0 := by simp [evalG5, G5.zero, evalG4_zero]
private lemma evalG5_add (x y : G5) : evalG5 (x.add y) = evalG5 x + evalG5 y := by
  simp only [evalG5, G5.add, evalG4_add, Complex.ofReal_add]; ring
private lemma evalG5_conj (x : G5) : evalG5 x.conj = starRingEnd ℂ (evalG5 x) := by
  simp only [evalG5, G5.conj, evalG4_neg, Complex.ofReal_neg, map_add, map_mul,
    Complex.conj_ofReal, Complex.conj_I]
  ring
private lemma evalG5_mul (x y : G5) : evalG5 (x.mul y) = evalG5 x * evalG5 y := by
  simp only [evalG5, G5.mul, evalG4_add, evalG4_sub, evalG4_mul, Complex.ofReal_add,
    Complex.ofReal_sub, Complex.ofReal_mul]
  linear_combination -(evalG4 x.b : ℂ) * (evalG4 y.b : ℂ) * Complex.I_sq
private lemma evalG5_normSq (x : G5) : evalG4 x.normSq = Complex.normSq (evalG5 x) := by
  have hre : (evalG5 x).re = evalG4 x.a := by simp [evalG5]
  have him : (evalG5 x).im = evalG4 x.b := by simp [evalG5]
  rw [Complex.normSq_apply, hre, him, G5.normSq, evalG4_add, evalG4_mul, evalG4_mul]
private lemma evalG5_mulZ8 {k : ℕ} (hk : k < 8) (x : G5) :
    evalG5 (G5.mulZ8 k x) = ((2 : ℂ) * (ZMod.stdAddChar (1 : ZMod 8)) ^ k) * evalG5 x := by
  set ζ := ZMod.stdAddChar (1 : ZMod 8)
  have hz : (2 : ℂ) * ζ = (Real.sqrt 2 : ℂ) + (Real.sqrt 2 : ℂ) * Complex.I := zeta8_val
  have hw2 : ((Real.sqrt 2 : ℂ)) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hpow2 : (2 : ℂ) * ζ ^ 2 = 2 * Complex.I := by
    have hs : ((2 : ℂ) * ζ) ^ 2 = ((Real.sqrt 2 : ℂ) + (Real.sqrt 2 : ℂ) * Complex.I) ^ 2 := congrArg (· ^ 2) hz
    have h4 : (2 * ζ) ^ 2 = 2 * (2 * ζ ^ 2) := by ring
    have h4r : ((Real.sqrt 2 : ℂ) + (Real.sqrt 2 : ℂ) * Complex.I) ^ 2 =
        (Real.sqrt 2 : ℂ) ^ 2 + (Real.sqrt 2 : ℂ) ^ 2 * Complex.I ^ 2 + 2 * (Real.sqrt 2 : ℂ) ^ 2 * Complex.I := by ring
    rw [h4, h4r, hw2, hI2] at hs
    exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) (by linear_combination hs)
  have hpow3 : (2 : ℂ) * ζ ^ 3 = -(Real.sqrt 2 : ℂ) + (Real.sqrt 2 : ℂ) * Complex.I := by
    have h' : (2 : ℂ) * ζ ^ 3 = ((2 : ℂ) * ζ ^ 2) * ζ := by ring
    rw [h', hpow2]
    calc (2 * Complex.I) * ζ = ((2 : ℂ) * ζ) * Complex.I := by ring
      _ = ((Real.sqrt 2 : ℂ) + (Real.sqrt 2 : ℂ) * Complex.I) * Complex.I := by rw [hz]
      _ = (Real.sqrt 2 : ℂ) * Complex.I + (Real.sqrt 2 : ℂ) * Complex.I ^ 2 := by ring
      _ = -(Real.sqrt 2 : ℂ) + (Real.sqrt 2 : ℂ) * Complex.I := by rw [hI2]; ring
  have hpow4 : (2 : ℂ) * ζ ^ 4 = -2 := by
    have h' : 4 * ((2 : ℂ) * ζ ^ 4) = 2 * (2 * ζ ^ 2) ^ 2 := by ring
    rw [hpow2] at h'
    have h4I : (2 * Complex.I) ^ 2 = 4 * Complex.I ^ 2 := by ring
    rw [h4I, hI2] at h'
    exact mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0) (by linear_combination h')
  have hpow5 : (2 : ℂ) * ζ ^ 5 = -(Real.sqrt 2 : ℂ) - (Real.sqrt 2 : ℂ) * Complex.I := by
    have h' : 2 * ((2 : ℂ) * ζ ^ 5) = ((2 : ℂ) * ζ ^ 4) * ((2 : ℂ) * ζ) := by ring
    rw [hpow4, hz] at h'
    exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) (by linear_combination h')
  have hpow6 : (2 : ℂ) * ζ ^ 6 = -2 * Complex.I := by
    have h' : 2 * ((2 : ℂ) * ζ ^ 6) = ((2 : ℂ) * ζ ^ 4) * ((2 : ℂ) * ζ ^ 2) := by ring
    rw [hpow4, hpow2] at h'
    exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) (by linear_combination h')
  have hpow7 : (2 : ℂ) * ζ ^ 7 = (Real.sqrt 2 : ℂ) - (Real.sqrt 2 : ℂ) * Complex.I := by
    have h' : (2 : ℂ) * ζ ^ 7 = ((2 : ℂ) * ζ ^ 6) * ζ := by ring
    rw [h', hpow6]
    calc (-2 * Complex.I) * ζ = -(((2 : ℂ) * ζ) * Complex.I) := by ring
      _ = -(((Real.sqrt 2 : ℂ) + (Real.sqrt 2 : ℂ) * Complex.I) * Complex.I) := by rw [hz]
      _ = -((Real.sqrt 2 : ℂ) * Complex.I + (Real.sqrt 2 : ℂ) * Complex.I ^ 2) := by ring
      _ = (Real.sqrt 2 : ℂ) - (Real.sqrt 2 : ℂ) * Complex.I := by rw [hI2]; ring
  interval_cases k
  · simp only [G5.mulZ8, evalG5, evalG4_smul, Int.cast_ofNat, Complex.ofReal_mul, Complex.ofReal_ofNat, pow_zero, mul_one]; ring
  · simp only [G5.mulZ8, evalG5, evalG4_mulW2, evalG4_sub, evalG4_add, Complex.ofReal_mul, Complex.ofReal_sub,
      Complex.ofReal_add, pow_one]
    rw [hz]
    linear_combination -(evalG4 x.b : ℂ) * (Real.sqrt 2 : ℂ) * hI2
  · simp only [G5.mulZ8, evalG5, evalG4_smul, evalG4_neg, Int.cast_ofNat, Complex.ofReal_mul,
      Complex.ofReal_neg, Complex.ofReal_ofNat]
    rw [hpow2]
    linear_combination -2 * (evalG4 x.b : ℂ) * hI2
  · simp only [G5.mulZ8, evalG5, evalG4_mulW2, evalG4_neg, evalG4_sub, evalG4_add, Complex.ofReal_mul,
      Complex.ofReal_neg, Complex.ofReal_sub, Complex.ofReal_add]
    rw [hpow3]
    linear_combination -(evalG4 x.b : ℂ) * (Real.sqrt 2 : ℂ) * hI2
  · simp only [G5.mulZ8, evalG5, evalG4_smul, evalG4_neg, Int.cast_ofNat, Complex.ofReal_mul,
      Complex.ofReal_neg, Complex.ofReal_ofNat]
    rw [hpow4]; ring
  · simp only [G5.mulZ8, evalG5, evalG4_mulW2, evalG4_neg, evalG4_sub, evalG4_add, Complex.ofReal_mul,
      Complex.ofReal_neg, Complex.ofReal_sub, Complex.ofReal_add]
    rw [hpow5]
    linear_combination (evalG4 x.b : ℂ) * (Real.sqrt 2 : ℂ) * hI2
  · simp only [G5.mulZ8, evalG5, evalG4_smul, evalG4_neg, Int.cast_ofNat, Complex.ofReal_mul,
      Complex.ofReal_neg, Complex.ofReal_ofNat]
    rw [hpow6]
    linear_combination 2 * (evalG4 x.b : ℂ) * hI2
  · simp only [G5.mulZ8, evalG5, evalG4_mulW2, evalG4_sub, evalG4_add, Complex.ofReal_mul,
      Complex.ofReal_sub, Complex.ofReal_add]
    rw [hpow7]
    linear_combination (evalG4 x.b : ℂ) * (Real.sqrt 2 : ℂ) * hI2

end FiducialD8Helpers

theorem solution :
    ∃ ψ : ZMod 8 → ℂ,
      (∑ x : ZMod 8, Complex.normSq (ψ x)) = 1 ∧
      ∀ a b : ZMod 8, (a,b) ≠ (0,0) →
        Complex.normSq (∑ x : ZMod 8, star (ψ x) *
          (ZMod.stdAddChar (b*x) * ψ (x+a))) = (((8 : ℕ) : ℝ) + 1)⁻¹ := by
  let φ : ZMod 8 → ℂ := fun x => evalG5 (phi8 x.val)
  have hnorm8 : evalG4 norm8 = ∑ x : ZMod 8, Complex.normSq (φ x) := by
    dsimp [norm8]
    rw [foldl_range_eval G4.add evalG4 evalG4_add, evalG4_zero, zero_add]
    simp_rw [evalG5_normSq]
    exact (zmod_sum_eq_range (fun i => Complex.normSq (evalG5 (phi8 i)))).symm
  have h0_pos : 0 < Complex.normSq (φ 0) := by
    have hval : (0 : ZMod 8).val = 0 := ZMod.val_zero
    simp only [φ, hval, phi8, evalG5, evalG4, evalG3, evalG2, evalG1, Int.cast_ofNat]
    norm_num
  have hN_pos : 0 < ∑ x : ZMod 8, Complex.normSq (φ x) :=
    lt_of_lt_of_le h0_pos (Finset.single_le_sum (fun x _ => Complex.normSq_nonneg (φ x)) (Finset.mem_univ (0 : ZMod 8)))
  refine fiducial_of_unnormalized φ 2 (by norm_num) hN_pos fun a b hab => ?_
  have hnot : (a.val == 0 && b.val == 0) = false := by
    rw [Bool.eq_false_iff]
    intro h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact hab (Prod.ext ((ZMod.val_eq_zero a).mp h.1) ((ZMod.val_eq_zero b).mp h.2))
  have hall := List.all_eq_true.mp check8_ok a.val (List.mem_range.mpr a.val_lt)
  have hpair := List.all_eq_true.mp hall b.val (List.mem_range.mpr b.val_lt)
  simp only [hnot, Bool.false_eq_true, ↓reduceIte, check8Pair, beq_iff_eq] at hpair
  set s := (List.range 8).foldl (fun acc x =>
    acc.add (G5.mulZ8 ((b.val * x) % 8) ((phi8 x).conj.mul (phi8 ((x + a.val) % 8))))) G5.zero
  have heval_eq : evalG4 (s.normSq.smul 9) = evalG4 ((norm8.mul norm8).smul 4) := congrArg evalG4 hpair
  have hs_eval : evalG5 s = ∑ x : ZMod 8, star (φ x) * (((2 : ℝ) : ℂ) * ZMod.stdAddChar (b * x) * φ (x + a)) := by
    dsimp [s]
    rw [foldl_range_eval G5.add evalG5 evalG5_add, evalG5_zero, zero_add]
    symm
    rw [← zmod_sum_eq_range (fun x => evalG5 (G5.mulZ8 ((b.val * x) % 8) ((phi8 x).conj.mul (phi8 ((x + a.val) % 8)))))]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [evalG5_mulZ8 (Nat.mod_lt _ (by decide)), evalG5_mul, evalG5_conj, ← ZMod.val_add, ← ZMod.val_mul,
      ← stdAddChar_val_pow]
    dsimp only [φ]
    ring
  rw [evalG4_smul, evalG5_normSq, hs_eval, evalG4_smul, evalG4_mul, hnorm8] at heval_eq
  calc (((8 : ℕ) : ℝ) + 1) * Complex.normSq (∑ x : ZMod 8, star (φ x) * (↑(2 : ℝ) * ZMod.stdAddChar (b * x) * φ (x + a)))
      = (9 : ℤ) * Complex.normSq (∑ x : ZMod 8, star (φ x) * (↑(2 : ℝ) * ZMod.stdAddChar (b * x) * φ (x + a))) := by norm_num
    _ = (4 : ℤ) * ((∑ x : ZMod 8, Complex.normSq (φ x)) * ∑ x : ZMod 8, Complex.normSq (φ x)) := heval_eq
    _ = 2 ^ 2 * (∑ x : ZMod 8, Complex.normSq (φ x)) ^ 2 := by norm_num; ring

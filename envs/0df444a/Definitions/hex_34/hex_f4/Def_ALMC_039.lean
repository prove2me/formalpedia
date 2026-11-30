-- Prove2me | Definitions.hex_34.hex_f4.Def_ALMC_039
-- name    : ALMC_039
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T16:47:49.928405+00:00
-- url     : https://prove2.me/theorems/34f48f1a-707c-5063-81bd-553ac5c7b77c
-- title:
--   Almost-linear modular composition library, part 039
-- statement:
--   Part `ALMC_039` of the formal library behind the uniform almost-linear modular-composition circuits (Zhou--Wang, Almost-Linear Modular Composition over Arbitrary Commutative Rings, Theorem 1.1): the authors' division-free arithmetic and almost-linear modular-composition Lean developments (ported to this Mathlib), flat platform circuits, postfix circuit programs and their polynomial-time generation, and computable mirrors of the circuit builders. It contains the modules `Solutions.AL.BasisCoordinateAsymptotic` in dependency order, each wrapped in its own section; it imports `Definitions.Def_ALMC_031`.
-- source:
--   Y. Zhou and M. Wang, Almost-Linear Modular Composition over Arbitrary Commutative Rings (Theorem 1.1); authors' Lean repositories almost-linear-modular-composition-lean and division-free-arithmetic-lean (Apache-2.0); modules listed in the description

import Definitions.hex_1b.hex_e5.Def_ALMC_031

section
namespace AlmostLinear
open DivisionFree DivisionFree.PolynomialArithmetic Hensel
universe u
def basisLogOne (n : ℕ) : ℕ := Nat.log 2 (2 * n) + 1
def basisLogTwo (n : ℕ) : ℕ := Nat.log 2 (Nat.log 2 (2 * n) + 1) + 2
def basisCoordinateLogFactor (L W : ℕ) : ℕ :=
  basisLogOne L * basisLogTwo L * basisLogOne W * basisLogTwo W
theorem basisLogOne_pos (n : ℕ) : 1 ≤ basisLogOne n := by
  simp [basisLogOne]
theorem basisLogTwo_ge_two (n : ℕ) : 2 ≤ basisLogTwo n := by
  simp [basisLogTwo]
theorem fastMultiplier_cost_le_widthLogs (m W : ℕ) (hmw : m ≤ W) :
    (fastMultiplier.{u} m).cost ≤
      893 * m * basisLogOne W * basisLogTwo W := by
  have hlog₁ : Nat.log 2 (2 * m) ≤ Nat.log 2 (2 * W) :=
    Nat.log_mono_right (Nat.mul_le_mul_left 2 hmw)
  have hlog₂ : Nat.log 2 (Nat.log 2 (2 * m) + 1) ≤
      Nat.log 2 (Nat.log 2 (2 * W) + 1) :=
    Nat.log_mono_right (Nat.add_le_add_right hlog₁ 1)
  have hc := fastMultiplier_cantor_cost_le.{u} m
  unfold basisLogOne basisLogTwo
  calc
    _ ≤ 893 * m * (Nat.log 2 (2 * m) + 1) *
        (Nat.log 2 (Nat.log 2 (2 * m) + 1) + 2) := hc
    _ ≤ _ := by gcongr
theorem basisActionSlope_le_explicit (R : Type u) [CommRing R]
    (L : ℕ) (es : List ℕ) (h : ℕ) (hh : h < es.sum) :
    basisActionSlope.{u} L es h ≤
      799_236 * basisMomentWidth es h *
        basisCoordinateLogFactor L (basisMomentWidth es h) := by
  let W := basisMomentWidth es h
  let M := 2 ^ es.sum
  let aL := basisLogOne L
  let bL := basisLogTwo L
  let aW := basisLogOne W
  let bW := basisLogTwo W
  have hW : W = 3 * 2 ^ es.length * M := by
    simpa [W, M] using basisMomentWidth_eq es h hh
  have hp : 0 < 2 ^ es.length := Nat.pow_pos (by decide)
  have hc : 1 ≤ 3 * 2 ^ es.length := by omega
  have hMW : M ≤ W := by
    rw [hW]
    calc
      M = 1 * M := by simp
      _ ≤ (3 * 2 ^ es.length) * M := Nat.mul_le_mul_right M hc
  have hWcost := fastFullMultiplier_cantor_log_cost_le.{u} W
  have hlogsW : 2 ≤ aW * bW := by
    have ha := basisLogOne_pos W
    have hb := basisLogTwo_ge_two W
    calc
      2 = 1 * 2 := by simp
      _ ≤ aW * bW := Nat.mul_le_mul ha hb
  have hlogsL : 1 ≤ aL * bL := by
    have ha := basisLogOne_pos L
    have hb := basisLogTwo_ge_two L
    calc
      1 = 1 * 1 := by simp
      _ ≤ aL * bL := Nat.mul_le_mul ha (by omega)
  have hfactor : momentActionCostFactor L ≤ 894 * aL * bL := by
    change 1 + 893 * aL * bL ≤ 894 * aL * bL
    nlinarith [hlogsL]
  have hsum : W + M + (fastFullMultiplier.{u} W).cost ≤
      894 * W * aW * bW := by
    have hcost : (fastFullMultiplier.{u} W).cost ≤ 893 * W * aW * bW := by
      simpa [aW, bW, basisLogOne, basisLogTwo] using hWcost
    have hM : M ≤ W := hMW
    have hprod := Nat.mul_le_mul_left W hlogsW
    calc
      _ ≤ W + W + (fastFullMultiplier.{u} W).cost :=
        Nat.add_le_add (Nat.add_le_add_left hMW W) le_rfl
      _ ≤ W + W + 893 * W * aW * bW := Nat.add_le_add_left hcost _
      _ = 2 * W + 893 * W * aW * bW := by ring
      _ ≤ W * (aW * bW) + 893 * W * aW * bW := by
        have hp' : 2 * W ≤ W * (aW * bW) := by
          simpa [Nat.mul_comm] using hprod
        exact Nat.add_le_add_right hp' _
      _ = 894 * W * aW * bW := by ring
  have hprod := Nat.mul_le_mul hfactor hsum
  change momentActionCostFactor L * (W + M + (fastFullMultiplier.{u} W).cost) ≤ _
  calc
    _ ≤ (894 * aL * bL) * (894 * W * aW * bW) := hprod
    _ = 799_236 * W * (aL * bL * aW * bW) := by ring
    _ = _ := by simp [basisCoordinateLogFactor, W, aL, bL, aW, bW]
theorem basisCoordinateCircuit_cost_explicit (R : Type u) [CommRing R]
    (L : ℕ) (es : List ℕ) (h : ℕ) (hh : h < es.sum) :
    (basisCoordinateCircuit R L es h hh).cost ≤
      800_129 * L * basisMomentWidth es h *
        basisCoordinateLogFactor L (basisMomentWidth es h) *
        (Nat.clog 2 L + 1) := by
  let W := basisMomentWidth es h
  let M := 2 ^ es.sum
  let H := basisCoordinateLogFactor L W
  let S := basisActionSlope.{u} L es h
  have hMW : M ≤ W := by
    change M ≤ basisMomentWidth es h
    rw [basisMomentWidth_eq es h hh]
    have hcoef : 1 ≤ 3 * 2 ^ es.length := by
      have hp : 0 < 2 ^ es.length := Nat.pow_pos (by decide)
      omega
    calc
      M = 1 * M := by simp [M]
      _ ≤ (3 * 2 ^ es.length) * M := Nat.mul_le_mul_right M hcoef
  have hS : S ≤ 799_236 * W * H := by
    simpa [S, H, W] using basisActionSlope_le_explicit R L es h hh
  have hfast := fastMultiplier_cost_le_widthLogs.{u} M W hMW
  have hLlogs : 1 ≤ basisLogOne L * basisLogTwo L := by
    have hb : 1 ≤ basisLogTwo L := by have h := basisLogTwo_ge_two L; omega
    calc
      1 = 1 * 1 := by simp
      _ ≤ basisLogOne L * basisLogTwo L :=
        Nat.mul_le_mul (basisLogOne_pos L) hb
  have hWlogs : 1 ≤ basisLogOne W * basisLogTwo W := by
    have hb : 1 ≤ basisLogTwo W := by have h := basisLogTwo_ge_two W; omega
    calc
      1 = 1 * 1 := by simp
      _ ≤ basisLogOne W * basisLogTwo W :=
        Nat.mul_le_mul (basisLogOne_pos W) hb
  have hHW : basisLogOne W * basisLogTwo W ≤ H := by
    dsimp [H, basisCoordinateLogFactor]
    calc
      _ = 1 * (basisLogOne W * basisLogTwo W) := by simp
      _ ≤ (basisLogOne L * basisLogTwo L) *
          (basisLogOne W * basisLogTwo W) := Nat.mul_le_mul_right _ hLlogs
      _ = _ := by ring
  have hfast' : (fastMultiplier.{u} M).cost ≤ 893 * W * H := by
    calc
      _ ≤ 893 * M * basisLogOne W * basisLogTwo W := hfast
      _ ≤ 893 * W * (basisLogOne W * basisLogTwo W) := by
        calc
          _ = (893 * M) * (basisLogOne W * basisLogTwo W) := by ring
          _ ≤ (893 * W) * (basisLogOne W * basisLogTwo W) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 893 hMW)
          _ = _ := by ring
      _ ≤ _ := Nat.mul_le_mul_left (893 * W) hHW
  have hmh : 1 ≤ H := by
    dsimp [H, basisCoordinateLogFactor]
    calc
      1 = 1 * 1 := by simp
      _ ≤ (basisLogOne L * basisLogTwo L) *
          (basisLogOne W * basisLogTwo W) := by
        exact Nat.mul_le_mul hLlogs hWlogs
      _ = _ := by ring
  have hSplus : S + 2 * M ≤ (799_236 + 2) * W * H := by
    have hWH : W ≤ W * H := by
      calc
        W = W * 1 := by simp
        _ ≤ W * H := Nat.mul_le_mul_left W hmh
    calc
      _ ≤ 799_236 * W * H + 2 * W := Nat.add_le_add hS (Nat.mul_le_mul_left 2 hMW)
      _ ≤ 799_236 * W * H + 2 * (W * H) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left 2 hWH) _
      _ = (799_236 + 2) * W * H := by ring
  have hinner :
      (fastMultiplier.{u} M).cost + S + (S + 2 * M) * Nat.clog 2 L ≤
        800_129 * W * H * (Nat.clog 2 L + 1) := by
    let X := W * H
    have hfastX : (fastMultiplier.{u} M).cost ≤ 893 * X := by
      simpa [X, Nat.mul_assoc] using hfast'
    have hSX : S ≤ 799_236 * X := by
      simpa [X, Nat.mul_assoc] using hS
    have hSplusX : S + 2 * M ≤ (799_238) * X := by
      simpa [X, Nat.mul_assoc, Nat.add_assoc] using hSplus
    calc
      _ ≤ 893 * X + 799_236 * X + 799_238 * X * Nat.clog 2 L := by
        exact Nat.add_le_add (Nat.add_le_add hfastX hSX)
          (Nat.mul_le_mul_right (Nat.clog 2 L) hSplusX)
      _ ≤ 800_129 * X * (Nat.clog 2 L + 1) := by nlinarith
      _ = 800_129 * W * H * (Nat.clog 2 L + 1) := by simp [X, Nat.mul_assoc]
  have hcost := basisCoordinateCircuit_cost_le R L es h hh
  change (basisCoordinateCircuit R L es h hh).cost ≤
    L * ((fastMultiplier.{u} M).cost + S + (S + 2 * M) * Nat.clog 2 L) at hcost
  calc
    (basisCoordinateCircuit R L es h hh).cost ≤
        L * ((fastMultiplier.{u} M).cost + S + (S + 2 * M) * Nat.clog 2 L) := hcost
    _ ≤ 800_129 * L * W * H * (Nat.clog 2 L + 1) := by
      calc
        _ ≤ L * (800_129 * W * H * (Nat.clog 2 L + 1)) :=
          Nat.mul_le_mul_left L hinner
        _ = _ := by ring
theorem basisCoordinateCircuit_cost_explicit_width (R : Type u) [CommRing R]
    (L : ℕ) (es : List ℕ) (h : ℕ) (hh : h < es.sum) :
    (basisCoordinateCircuit R L es h hh).cost ≤
      2_400_387 * L * 2 ^ es.sum * 2 ^ es.length *
        basisCoordinateLogFactor L (3 * 2 ^ es.length * 2 ^ es.sum) *
        (Nat.clog 2 L + 1) := by
  have hc := basisCoordinateCircuit_cost_explicit R L es h hh
  rw [basisMomentWidth_eq es h hh] at hc
  calc
    _ ≤ 800_129 * L * (3 * 2 ^ es.length * 2 ^ es.sum) *
        basisCoordinateLogFactor L (3 * 2 ^ es.length * 2 ^ es.sum) *
          (Nat.clog 2 L + 1) := by simpa only [basisMomentWidth_eq es h hh] using hc
    _ = _ := by ring
end AlmostLinear
end



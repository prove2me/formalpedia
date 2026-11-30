-- Prove2me | Definitions.hex_da.hex_03.Def_B66P0503
-- name    : B66P0503
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T05:31:33.643031+00:00
-- url     : https://prove2.me/theorems/da03c377-cc81-5863-a878-05412bcbc606
-- title:
--   Finite sequences with two zero boundary values
-- statement:
--   The score is any real linear form. This includes weighted successive differences by summation by parts, and imposes no monotonicity on the weights.
-- source:
--   Formalized research result, inventory entry P05-03.

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
namespace PlatformVariation
def atPos {n : ℕ} {α : Type} (zero : α) (x : Fin n → α) (i : ℕ) : α := if h : i<n then x ⟨i,h⟩ else zero
def before {n : ℕ} {α : Type} (zero : α) (x : Fin n → α) (i : ℕ) : α := if i=0 then zero else atPos zero x (i-1)
def changeAt {n : ℕ} (b : Fin n → Bool) (i : ℕ) := if atPos false b i=before false b i then (0 : ℕ) else 1
def turns {n : ℕ} (b : Fin n → Bool) (t : ℕ) := ∑ i∈Finset.range t, changeAt b i
def runs {n : ℕ} (b : Fin n → Bool) := turns b (n+1)/2
def bits {n : ℕ} (b : Fin n → Bool) : Fin n → ℝ := fun i => if b i then 1 else 0
noncomputable def variation {n : ℕ} (x : Fin n → ℝ) : ℝ := ∑ i∈Finset.range (n+1), |atPos 0 x i-before 0 x i|
noncomputable def score {n : ℕ} (w x : Fin n → ℝ) : ℝ := ∑ i,w i*x i
noncomputable def best {n : ℕ} (w : Fin n → ℝ) (k : ℕ) : ℝ := by
  classical
  exact ((Finset.univ.filter (fun b : Fin n → Bool => runs b≤k)).image (fun b => score w (bits b))).max' (by
    have H (i : ℕ) : changeAt (fun _ : Fin n => false) i=0 := by simp [changeAt,before,atPos]
    exact ⟨score w (bits (fun _ => false)),Finset.mem_image.mpr ⟨fun _ => false,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [runs,turns,H]⟩,rfl⟩⟩)
def feasible {n : ℕ} (x : Fin n → ℝ) (v : ℝ) := (∀ i,0≤x i ∧ x i≤1) ∧ variation x≤2*v
end PlatformVariation



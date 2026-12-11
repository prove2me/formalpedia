-- Prove2me | Definitions.hex_89.hex_68.Def_V2Q_CGridA6
-- name    : V2Q_CGridA6
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-11T14:24:58.15137+00:00
-- url     : https://prove2.me/theorems/8968b24f-90a9-515f-bfa5-07cad4f4fc96
-- title:
--   V2Q_CGridA6
-- statement:
--   [H] v2 chain with c0 = 31.521: V2Q_CGridA6

import Mathlib
import Definitions.hex_91.hex_5b.Def_V2N_CGridA0
import Definitions.hex_1a.hex_52.Def_V2O_CGridA2
import Definitions.hex_b8.hex_8a.Def_V2P_CGridA5
open scoped BigOperators
open Finset Real
open scoped ArithmeticFunction.Moebius

namespace TernaryGoldbach.Prelim
namespace CGrid
open TernaryGoldbach.Prelim.LogWalk
def GA : List ℕ := [2800, 2868, 2973, 3124, 3320, 3546, 3780, 3999, 4290, 4691, 5328, 6252, 7824, 10766, 16787, 28807, 51009]

structure CS where
  Lh : ℕ
  acc : List ℕ
deriving DecidableEq

def cstep (u : ℕ) (s : CS) : CS :=
  let Lh := s.Lh + incrHi u
  { Lh := Lh, acc := List.zipWith (fun A x => x + tm A Lh (u + 1)) GA s.acc }

def walkC : ℕ → ℕ → CS → Option CS
  | _, 0, s => some s
  | u, len + 1, s =>
    if s.Lh + s.acc.sum < 10 ^ 200 then walkC (u + 1) len (cstep u s) else none

noncomputable def Gsum (a : ℝ) (u : ℕ) : ℝ := ∑ v ∈ Icc 1 u, |(μ v : ℝ)| / (v * v : ℕ) * betaf a v

def Inv (u : ℕ) (s : CS) : Prop :=
  10 ^ 30 * Real.log u ≤ s.Lh ∧
    List.Forall₂ (fun (A x : ℕ) => 10 ^ 15 * Gsum ((A : ℝ) / 1000) u ≤ (x : ℝ)) GA s.acc

theorem forall₂_zipWith {R R' : ℕ → ℕ → Prop} {f : ℕ → ℕ} (hf : ∀ a x, R a x → R' a (x + f a)) :
    ∀ {l1 l2 : List ℕ}, List.Forall₂ R l1 l2 →
      List.Forall₂ R' l1 (List.zipWith (fun a x => x + f a) l1 l2)
  | _, _, List.Forall₂.nil => List.Forall₂.nil
  | _, _, List.Forall₂.cons h t => List.Forall₂.cons (hf _ _ h) (forall₂_zipWith hf t)

theorem Inv_step {u : ℕ} (hu : 1 ≤ u) {s : CS} (h : Inv u s) : Inv (u + 1) (cstep u s) := by
  obtain ⟨hL, hacc⟩ := h
  have hu0 : (0 : ℝ) < u := by exact_mod_cast hu
  have i2 := (incr_bounds hu).2
  have hlog : Real.log ((u + 1 : ℕ) : ℝ) = Real.log u + Real.log (1 + (u : ℝ)⁻¹) := by
    rw [← Real.log_mul hu0.ne' (by positivity)]; congr 1; push_cast; field_simp
  have hL' : 10 ^ 30 * Real.log ((u + 1 : ℕ) : ℝ) ≤ ((s.Lh + incrHi u : ℕ) : ℝ) := by
    rw [hlog]; push_cast; linarith
  refine ⟨hL', forall₂_zipWith (fun A x hx => ?_) hacc⟩
  have hG : Gsum ((A : ℝ) / 1000) (u + 1) = Gsum ((A : ℝ) / 1000) u +
      |(μ (u + 1) : ℝ)| / ((u + 1) * (u + 1) : ℕ) * betaf ((A : ℝ) / 1000) (u + 1) := by
    rw [Gsum, Gsum, sum_Icc_succ_top (by omega)]
  have ht := tm_spec (A := A) (v := u + 1) (by omega) hL'
  rw [hG, mul_add, Nat.cast_add]
  linarith

theorem walkC_spec : ∀ (len u : ℕ) (s s' : CS), 1 ≤ u → u + len ≤ 3000 → Inv u s →
    walkC u len s = some s' → Inv (u + len) s' := by
  intro len
  induction len with
  | zero => intro u s s' _ _ h hw; simp only [walkC, Option.some.injEq] at hw; subst hw; simpa using h
  | succ len ih =>
    intro u s s' hu hl h hw
    rw [walkC] at hw
    split_ifs at hw
    rw [show u + (len + 1) = u + 1 + len by ring]
    exact ih (u + 1) _ _ (by omega) (by omega) (Inv_step hu h) hw

theorem forall₂_map_self {R : ℕ → ℕ → Prop} {f : ℕ → ℕ} (hf : ∀ a, R a (f a)) :
    ∀ l : List ℕ, List.Forall₂ R l (l.map f)
  | [] => List.Forall₂.nil
  | a :: l => List.Forall₂.cons (hf a) (forall₂_map_self hf l)

theorem Inv_one (l : List ℕ) (hl : GA.map (fun A => tm A 0 1) = l) : Inv 1 ⟨0, l⟩ := by
  subst hl
  refine ⟨by simp, ?_⟩
  show List.Forall₂ _ GA (GA.map (fun A => tm A 0 1))
  refine forall₂_map_self (fun A => ?_) GA
  have := tm_spec (A := A) (Lh := 0) (v := 1) le_rfl (by simp)
  simpa [Gsum] using this

end CGrid
end TernaryGoldbach.Prelim



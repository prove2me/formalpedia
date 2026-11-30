-- Prove2me | solution 1 for Auto.finset_selected_energy_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:01:24.183955+00:00
-- url     : https://prove2.me/submissions/2146a5f6-9f5a-48e3-ade0-d95fa9cdafda

module
public import Definitions.hex_0a.hex_fb.Def_LeanNct_Defs
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_c1.hex_9f.Def_LeanNct_Auto_CalderonTransference
public import Definitions.hex_48.hex_21.Def_LeanNct_Auto_MultilinearInterpolation
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Data.Fin.Tuple.Sort
public import Definitions.hex_a2.hex_9a.Def_LeanNct_Auto_RealToErgodic
public import Theorems.hex_eb.hex_73.Thm_Auto_sum_orderEmbOfFin
public import Theorems.hex_e9.hex_26.Thm_Auto_selected_energy_bound
public import Theorems.hex_76.hex_3c.Thm_Auto_aux_packLpCMLM_apply
attribute [local simp] Auto.aux_packLpCMLM_apply



set_option autoImplicit true
@[expose] public section
public section
open Auto
universe u
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution {B : Type*} [SeminormedAddCommGroup B]
    {J : ℕ} (a : ℕ → B) (N : Fin (J + 1) → ℕ)
    (hN : StrictMono N) (hNpos : ∀ j, 0 < N j)
    {r0 D : ℝ} (hr0 : 2 ≤ r0) (hD : 0 ≤ D)
    (hjump : ∀ (L : ℕ), 1 ≤ L → ∀ (M : Fin (L + 1) → ℕ),
      StrictMono M → (∀ q, 0 < M q) →
      (∑ q : Fin L, ‖a (M q.succ) - a (M q.castSucc)‖ ^ (2 : ℕ)) ≤
        D * (L : ℝ) ^ (1 - 2 / r0))
    (s : Finset (Fin J))
    (hgap : ∀ i j : Fin s.card, i < j →
      (s.orderEmbOfFin rfl i).val + 1 < (s.orderEmbOfFin rfl j).val) :
    (∑ j ∈ s, ‖a (N j.succ) - a (N j.castSucc)‖ ^ (2 : ℕ)) ≤
      D * ((s.card * 2 : ℕ) : ℝ) ^ (1 - 2 / r0) := by
  by_cases hs : s.card = 0
  · have hs' : s = ∅ := Finset.card_eq_zero.mp hs
    subst s
    simpa using (mul_nonneg hD (Real.rpow_nonneg (by positivity) _))
  have hk : 0 < s.card := Nat.pos_of_ne_zero hs
  calc
    (∑ j ∈ s, ‖a (N j.succ) - a (N j.castSucc)‖ ^ (2 : ℕ)) =
        ∑ i, ‖a (N (s.orderEmbOfFin rfl i).succ) -
          a (N (s.orderEmbOfFin rfl i).castSucc)‖ ^ (2 : ℕ) := by
      symm
      exact sum_orderEmbOfFin s (fun j ↦
        ‖a (N j.succ) - a (N j.castSucc)‖ ^ (2 : ℕ))
    _ ≤ D * ((s.card * 2 : ℕ) : ℝ) ^ (1 - 2 / r0) :=
      selected_energy_bound a N hN hNpos hr0 hD hjump
        (s.orderEmbOfFin rfl) hk hgap
end Auto

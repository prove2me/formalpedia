-- Prove2me | solution 1 for Auto.aux_prismPoint_eq_prismPullbackCoordinates
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:00:49.047974+00:00
-- url     : https://prove2.me/submissions/0d70be86-78e4-47ca-a9ba-8288a4794674

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_fe.hex_82.Thm_Auto_aux_concatVectorEquiv_apply
public import Theorems.hex_07.hex_b1.Thm_Auto_aux_prismPoint_eq_prismPullback
public import Theorems.hex_b3.hex_15.Thm_Auto_aux_prismCoordinates_apply

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (n k : ℕ) (hk : 1 ≤ k)
    (hkn : k ≤ n) (u : RealVector k) (s : ℝ) (z : RealVector n)
    (h : Fin k → Fin 2) (i : Fin (n - k + 1)) :
    prismPoint hk hkn (aux_prismCoordinates n k hkn (u, (s, z))).1
      (aux_prismCoordinates n k hkn (u, (s, z))).2 h i =
        aux_prismPullback n k hkn h i u s z := by
  let e := aux_concatVectorEquiv n k hkn
  obtain ⟨p, rfl⟩ := e.surjective z
  rcases p with ⟨a, t⟩
  have hcoords : aux_prismCoordinates n k hkn (u, (s, e (a, t))) =
      ((a, a + u), aux_prismFiber s a t) := by
    change aux_prismCoordinates n k hkn
      (u, (s, (aux_concatVectorEquiv n k hkn) (a, t))) =
        ((a, a + u), aux_prismFiber s a t)
    rw [aux_concatVectorEquiv_apply]
    exact aux_prismCoordinates_apply n k hkn u a s t
  rw [hcoords]
  change prismPoint hk hkn (a, a + u) (aux_prismFiber s a t) h i =
    aux_prismPullback n k hkn h i u s (e (a, t))
  change prismPoint hk hkn (a, a + u) (aux_prismFiber s a t) h i =
    aux_prismPullback n k hkn h i u s (aux_concatVectorEquiv n k hkn (a, t))
  rw [aux_concatVectorEquiv_apply]
  exact aux_prismPoint_eq_prismPullback n k hk hkn a t u s h i
end Auto

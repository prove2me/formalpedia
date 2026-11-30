-- Prove2me | solution 1 for Auto.aux_singlyCancellative_a2CornerProduct
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T15:18:55.712333+00:00
-- url     : https://prove2.me/submissions/d9662908-8944-4c00-94bf-fe1dff85e257

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_8f.hex_f6.Thm_Auto_aux_prod_cubeCorners_snoc_two
public import Theorems.hex_01.hex_98.Thm_Auto_aux_prismPoint_succ_bridge_cast

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (k d : ℕ) (hk : 1 ≤ k)
    (F : Fin (k + 1 + d) → RealVector (k + 1 + d) → ℝ)
    (y : RealVector k × RealVector k) (r0 r1 : ℝ) (x : RealVector (d + 1)) :
    (∏ h : Fin (k + 1) → Fin 2, ∏ i : Fin (d + 1),
      F (prismIndex (show 1 ≤ k + 1 by omega) (by omega) (Fin.cast (by omega) i))
        (prismPoint (n := k + 1 + d) (k := k + 1) (by omega) (by omega)
          (Fin.lastCases r0 (fun l => y.1 l), Fin.lastCases r1 (fun l => y.2 l))
          (aux_newPrismFiber k d x) h (Fin.cast (by omega) i))) =
      (∏ h : Fin k → Fin 2, ∏ i : Fin (d + 1),
        F (prismIndex hk (by omega) (Fin.cast (by omega) i.succ))
          (prismPoint (n := k + 1 + d) (k := k) hk (by omega) y
            (Fin.cons r0 (aux_oldPrismTail k d x)) h (Fin.cast (by omega) i.succ))) *
      (∏ h : Fin k → Fin 2, ∏ i : Fin (d + 1),
        F (prismIndex hk (by omega) (Fin.cast (by omega) i.succ))
          (prismPoint (n := k + 1 + d) (k := k) hk (by omega) y
            (Fin.cons r1 (aux_oldPrismTail k d x)) h (Fin.cast (by omega) i.succ))) := by
  rw [aux_prod_cubeCorners_snoc_two]
  rw [Finset.prod_mul_distrib]
  congr 1
  · apply Finset.prod_congr rfl
    intro h _
    apply Finset.prod_congr rfl
    intro i _
    have hidx :
        prismIndex (n := k + 1 + d) (k := k + 1) (show 1 ≤ k + 1 by omega)
          (by omega) (Fin.cast (by omega) i) =
          prismIndex (n := k + 1 + d) (k := k) hk (by omega)
            (Fin.cast (by omega) i.succ) := by
      apply Fin.ext
      simp [prismIndex]
      omega
    have hpt :
        prismPoint (n := k + 1 + d) (k := k + 1) (by omega) (by omega)
          (Fin.lastCases r0 (fun l => y.1 l), Fin.lastCases r1 (fun l => y.2 l))
          (aux_newPrismFiber k d x) (Fin.snoc h 0) (Fin.cast (by omega) i) =
        prismPoint (n := k + 1 + d) (k := k) hk (by omega) y
          (Fin.cons r0 (aux_oldPrismTail k d x)) h (Fin.cast (by omega) i.succ) := by
      simpa using aux_prismPoint_succ_bridge_cast k d hk y r0 r1 x (Fin.snoc h 0) i
    rw [hidx]
    exact congrArg (F _) hpt
  · apply Finset.prod_congr rfl
    intro h _
    apply Finset.prod_congr rfl
    intro i _
    have hidx :
        prismIndex (n := k + 1 + d) (k := k + 1) (show 1 ≤ k + 1 by omega)
          (by omega) (Fin.cast (by omega) i) =
          prismIndex (n := k + 1 + d) (k := k) hk (by omega)
            (Fin.cast (by omega) i.succ) := by
      apply Fin.ext
      simp [prismIndex]
      omega
    have hpt :
        prismPoint (n := k + 1 + d) (k := k + 1) (by omega) (by omega)
          (Fin.lastCases r0 (fun l => y.1 l), Fin.lastCases r1 (fun l => y.2 l))
          (aux_newPrismFiber k d x) (Fin.snoc h 1) (Fin.cast (by omega) i) =
        prismPoint (n := k + 1 + d) (k := k) hk (by omega) y
          (Fin.cons r1 (aux_oldPrismTail k d x)) h (Fin.cast (by omega) i.succ) := by
      simpa using aux_prismPoint_succ_bridge_cast k d hk y r0 r1 x (Fin.snoc h 1) i
    rw [hidx]
    exact congrArg (F _) hpt
end Auto

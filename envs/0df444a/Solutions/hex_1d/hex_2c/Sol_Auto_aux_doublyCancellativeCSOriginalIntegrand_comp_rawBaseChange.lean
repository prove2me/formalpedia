-- Prove2me | solution 1 for Auto.aux_doublyCancellativeCSOriginalIntegrand_comp_rawBaseChange
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:41:06.369895+00:00
-- url     : https://prove2.me/submissions/cf0134ec-84a8-4281-90fc-de7d44c2c629

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (k : ℕ)
    (rho : KKernel (k + 1)) (phi : ℝ → ℝ)
    (F : Fin (k + 1 + 1) → SchwartzMap (RealVector (k + 1 + 1)) ℝ) :
    aux_doublyCancellativeCSOriginalIntegrand (k + 1 + 1) (k + 1)
      (by omega) (by omega) rho phi F ∘
        aux_doublyCancellativeCSRawBaseChange k =
      aux_doublyCancellativeCSRawBaseIntegrand k rho phi F := by
  funext p
  rcases p with ⟨⟨y, t, r, x⟩, q⟩
  unfold aux_doublyCancellativeCSOriginalIntegrand
    aux_doublyCancellativeCSRawBaseChange aux_doublyCancellativeCSRawBaseIntegrand
    Function.comp
  change rho (y.2 - y.1,
      coordinateSum y.1 + coordinateSum (Fin.cons r x) - (r - t) - q) *
      phi (r - t) * phi q *
        (∏ h : Fin (k + 1) → Fin 2,
          ∏ i : Fin ((k + 1 + 1) - (k + 1) + 1),
            F (prismIndex (by omega) (by omega) i)
              (prismPoint (by omega) (by omega) y (Fin.cons r x) h i)) = _
  have hsum : coordinateSum (Fin.cons r x : RealVector
      ((k + 1 + 1) - (k + 1) + 1)) = r + coordinateSum x := by
    simp [coordinateSum, Fin.sum_univ_succ]
  rw [hsum]
  have hscalar : coordinateSum y.1 + (r + coordinateSum x) - (r - t) - q =
      coordinateSum y.1 + t + coordinateSum x - q := by ring
  rw [hscalar]
end Auto

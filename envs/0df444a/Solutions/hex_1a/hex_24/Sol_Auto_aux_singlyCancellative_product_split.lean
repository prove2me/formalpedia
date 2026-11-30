-- Prove2me | solution 1 for Auto.aux_singlyCancellative_product_split
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T03:34:12.143719+00:00
-- url     : https://prove2.me/submissions/a958db6d-892f-4222-ae09-2a816a4c1280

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
theorem _root_.solution (n k : ℕ) (hk : 1 ≤ k)
    (hkn : k ≤ n) (F : Fin n → SchwartzMap (RealVector n) ℝ)
    (y : RealVector k × RealVector k) (r : ℝ) (x : RealVector (n - k)) :
    (∏ h : Fin k → Fin 2, ∏ i : Fin (n - k + 1),
      F (prismIndex hk hkn i) (prismPoint hk hkn y (Fin.cons r x) h i)) =
    aux_singlyCancellativeBProduct n k hk hkn F y x *
      aux_singlyCancellativeAProduct n k hk hkn F y r x := by
  rw [show (∏ h : Fin k → Fin 2, ∏ i : Fin (n - k + 1),
      F (prismIndex hk hkn i) (prismPoint hk hkn y (Fin.cons r x) h i)) =
      ∏ h : Fin k → Fin 2,
        F (prismIndex hk hkn (0 : Fin (n - k + 1)))
          (prismPoint hk hkn y (Fin.cons r x) h 0) *
        ∏ i : Fin (n - k), F (prismIndex hk hkn i.succ)
          (prismPoint hk hkn y (Fin.cons r x) h i.succ) by
    apply Finset.prod_congr rfl
    intro h _
    exact Fin.prod_univ_succ _]
  rw [Finset.prod_mul_distrib]
  unfold aux_singlyCancellativeBProduct aux_singlyCancellativeAProduct
  congr 1
end Auto

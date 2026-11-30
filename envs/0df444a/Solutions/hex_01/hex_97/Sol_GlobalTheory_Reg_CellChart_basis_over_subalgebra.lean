-- Prove2me | solution 1 for GlobalTheory.Reg.CellChart.basis_over_subalgebra
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T09:13:01.286051+00:00
-- url     : https://prove2.me/submissions/25cb32f9-9671-4741-8bcb-fe7ee6b6085c

import Mathlib
import Definitions.hex_25.hex_da.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_RankOfQuasiIdem
import Definitions.hex_c7.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsFractionField
import Theorems.hex_ef.hex_02.Thm_GlobalTheory_Reg_CellChart_det_of_inCell
import Theorems.hex_ee.hex_dd.Thm_GlobalTheory_Reg_CellChart_eq_of_rows


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.Reg GlobalTheory.Reg.CellChart
namespace GlobalTheory.Reg.CellChart
theorem _root_.solution {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (R : Subalgebra K Ω) {n r : ℕ}
    (ix : Fin r ↪ Fin n) (κ : Fin r → Fin n) (P : Matrix (Fin n) (Fin n) R) (N : R) (hN : N ≠ 0)
    (hr : (P.map R.val).rank = r) (hd : ((P.map R.val).submatrix ix κ).det ≠ 0)
    (u : Matrix (Fin n) (Fin r) R) (hu : P * u = N • u) (hc : InCell ix u) (x : Fin n → R)
    (hx : P.mulVec x = N • x) : ∃! a, u.mulVec a = x := by
  have hdet : IsUnit (u.submatrix ix id).det := by rw [det_of_inCell ix u hc]; exact isUnit_one
  have hrow : ∀ a, (u.submatrix ix id).mulVec a = u.mulVec a ∘ ix := fun a => rfl
  refine ⟨(u.submatrix ix id)⁻¹.mulVec (x ∘ ix), ?_, fun a ha => ?_⟩
  · set a := (u.submatrix ix id)⁻¹.mulVec (x ∘ ix) with ha
    have h1 : u.mulVec a ∘ ix = x ∘ ix := by
      rw [← hrow, ha, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
    have h2 : P.mulVec (u.mulVec a) = N • u.mulVec a := by
      rw [Matrix.mulVec_mulVec, hu, Matrix.smul_mulVec]
    have hN' : (N : Ω) ≠ 0 := fun h => hN (Subtype.ext h)
    have key : ∀ y : Fin n → R, P.mulVec y = N • y →
        P.map R.val * (Matrix.of fun i (_ : Fin 1) => (y i : Ω)) = (N : Ω) • Matrix.of fun i (_ : Fin 1) => (y i : Ω) := by
      intro y hy
      ext i j
      have := congrArg Subtype.val (congrFun hy i)
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
    have e1 := eq_of_rows _ hr (N : Ω) hN' ix κ hd _ (key _ h2)
    have e2 := eq_of_rows _ hr (N : Ω) hN' ix κ hd _ (key _ hx)
    have e3 : (Matrix.of fun i (_ : Fin 1) => (u.mulVec a i : Ω)).submatrix ix id =
        (Matrix.of fun i (_ : Fin 1) => (x i : Ω)).submatrix ix id := by
      ext i j
      exact congrArg Subtype.val (congrFun h1 i)
    rw [e3, ← e2] at e1
    funext i
    exact Subtype.ext (congrFun (congrFun e1 i) 0)
  · rw [← ha, ← hrow, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
end GlobalTheory.Reg.CellChart

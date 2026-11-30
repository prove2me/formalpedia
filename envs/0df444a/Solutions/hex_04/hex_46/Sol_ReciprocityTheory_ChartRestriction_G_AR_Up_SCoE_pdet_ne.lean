-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.SCoE.pdet_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T04:47:59.094303+00:00
-- url     : https://prove2.me/submissions/42292ace-654d-477c-af3e-d5bf4f870ade

import Definitions.hex_2a.hex_76.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_SCoordStatementPfB
import Definitions.hex_b2.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_SCoordStatementPfE

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.SCoE
open MvPolynomial
noncomputable section
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.SCoE
theorem _root_.solution {Ω : Type} [Field Ω] {n N : ℕ} {j0 : Fin (N + 1)} {B : Set {j // j ≠ j0}} (e : Fin n ≃ B)
    (a : {j // j ≠ j0} → B → Ω) (ha : ∀ b : B, a b.1 = Pi.single b 1) : pdet e a ≠ 0 := by
  classical
  intro h0
  have h1 := congrArg (eval (fun q : Fin n × {j // j ≠ j0} => if q.2 = (e q.1).1 then (1 : Ω) else 0)) h0
  rw [map_zero, pdet, RingHom.map_det] at h1
  have h2 : (eval (fun q : Fin n × {j // j ≠ j0} => if q.2 = (e q.1).1 then (1 : Ω) else 0)).mapMatrix
      (Matrix.of fun i k : Fin n => ∑ j : {j // j ≠ j0}, X (i, j) * C (a j (e k))) = 1 := by
    ext i k
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_sum, map_mul,
      eval_X, eval_C, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, ha,
      Matrix.one_apply]
    rw [Pi.single_apply]
    simp [e.apply_eq_iff_eq, eq_comm]
  rw [h2, Matrix.det_one] at h1
  exact one_ne_zero h1
end ReciprocityTheory.ChartRestriction.G.AR.Up.SCoE

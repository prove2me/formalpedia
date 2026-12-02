-- Prove2me | Definitions.hex_fa.hex_3c.Def_HKOT23Verified_HKOT23BHHMomentVectorization
-- name    : HKOT23Verified_HKOT23BHHMomentVectorization
-- status  : Definition
-- author  : @stockfish-soup
-- created : 2026-12-02T09:42:21.642143+00:00
-- url     : https://prove2.me/theorems/fa3cb06d-146a-5cf4-a166-6b639b03ea26
-- statement:
--   For dimension $d$ and moment index $k$, put $r=k+1$. The paired moment index is identified with a pair of words of length $r$ over $\{0,\ldots,d-1\}$. A matrix on these words is then vectorized into the Euclidean moment space using this explicit order. These coordinates connect operator commutants with fixed vectors of the moment representation.
-- source:
--   HKOT23 Appendix C and its BHH16, Schur-Weyl, and exact gate-synthesis dependencies. Source-aligned local formalization: HKOT23BHHMomentVectorization.lean. https://arxiv.org/pdf/1208.0692v4

import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Mathlib
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace HKOT23.BHH
open IncoherentPurity.Adaptive (tensorPower)

/-- Join the distinguished tensor coordinate to the remaining k
coordinates, so the source tensor order is r=k+1. -/
def momentPairEquiv (d k : ℕ) : HKOT23.MomentIndex d k ≃
    ((Fin (k+1) → Fin d) × (Fin (k+1) → Fin d)) where
  toFun x := (Fin.cons x.1.1 x.2.1,Fin.cons x.1.2 x.2.2)
  invFun y := ((y.1 0,y.2 0),(Fin.tail y.1,Fin.tail y.2))
  left_inv x := by ext <;> simp
  right_inv y := by ext <;> simp





noncomputable def momentVectorization (d k : ℕ)
    (M : Matrix (Fin (k+1) → Fin d) (Fin (k+1) → Fin d) ℂ) :
    EuclideanSpace ℂ (HKOT23.MomentIndex d k) :=
  WithLp.toLp 2 (fun x => M (momentPairEquiv d k x).1 (momentPairEquiv d k x).2)











end HKOT23.BHH

end



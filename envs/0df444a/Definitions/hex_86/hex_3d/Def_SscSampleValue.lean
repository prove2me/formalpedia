-- Prove2me | Definitions.hex_86.hex_3d.Def_SscSampleValue
-- name    : SscSampleValue
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:36.975232+00:00
-- url     : https://prove2.me/theorems/863dbccf-a3eb-5ab4-ba7c-67200155c74d
-- title:
--   Finite-ring evaluation of a shifted contraction matrix
-- statement:
--   The unique integral lift of each port shift and the sampled deformation computed directly in the finite coefficient ring at the current interpolation node.

import Definitions.hex_f0.hex_38.Def_SscCallRecovery

namespace Ssc.D1

noncomputable def shiftAt {a : ℕ} (b t : Grid a) : Polynomial ℚ :=
  Polynomial.C (centeredGridRep b t:ℚ) + Polynomial.C ((2:ℚ)^(a+1))*Polynomial.X

noncomputable def scalarPortShift {a : ℕ} (b t : Grid a) : Option (Grid a) → Polynomial ℚ
  | none => 0
  | some r => (kernelPolynomial b r).comp (shiftAt b t)

/-- The rational grid shift has a unique coefficientwise lift to the dyadic integers. -/
noncomputable def integralPortShift {a : ℕ} (b t : Grid a) (r : Option (Grid a)) :
    Polynomial dyadicIntegers := by
  classical
  exact if h : ∃ P : Polynomial dyadicIntegers, P.map dyadicIntegers.subtype=scalarPortShift b t r
    then h.choose else 0

/-- Evaluate one sample using its actual matrix, in the finite ring of that node. -/
noncomputable def sampleValue {a M : ℕ} (u p ell : ℕ) (f : Polynomial ℤ)
    (b : Grid a) (slot : Fin M → Fin M → Option (Grid a))
    (left right : (Fin M → Bool) → integralTower f ell) (t : Grid a)
    (z : modularTower f ell (nodePrecision u M p t)) : modularTower f ell (nodePrecision u M p t) :=
  let v := nodePrecision u M p t
  let toMod := towerTransfer (residueHom v) f ell
  let scalar := (algebraMap (ZMod (2^v)) (modularTower f ell v)).comp (residueHom v)
  deformation (toMod ∘ left) (toMod ∘ right)
    (fun i j => (integralPortShift b t (slot i j)).eval₂ scalar z)

end Ssc.D1



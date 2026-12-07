-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Trace.Curve.zmod_raised_reduction_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-07T14:24:28.845482+00:00
-- url     : https://prove2.me/submissions/5bbb5ea0-8312-40ba-85da-4e103f7b8106

import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Group.Conj
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Algebra.Module.Equiv.Opposite
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.DirectSum.Finite
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.Finiteness.Projective
import Definitions.hex_4d.hex_b8.Def_WeilConjectures_CurveTrace_TraceCurveCancellation
set_option autoImplicit false

section

noncomputable section

namespace WeilConjectures.CurveTrace.Trace.Curve

set_option Elab.async false

set_option maxHeartbeats 400000

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

theorem _root_.solution
    (p d n : ℕ) [Fact p.Prime] [NeZero n] (hd : d ≠ 0) (hn : n.Coprime p)
    (x : ZMod (WeilConjectures.CurveTrace.Trace.Curve.raisedLevel p d n)) (hx : d • x = 0) :
    ZMod.castHom (dvd_mul_right n (ordCompl[p] d)) (ZMod n) x = 0 := by
  let b := ordCompl[p] d
  have hb : b ≠ 0 := (Nat.ordCompl_pos p hd).ne'
  letI : NeZero (WeilConjectures.CurveTrace.Trace.Curve.raisedLevel p d n) := ⟨Nat.mul_ne_zero (NeZero.ne n) hb⟩
  have hmul : n * b ∣ d * x.val := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    simpa only [Nat.cast_mul, ZMod.natCast_zmod_val, nsmul_eq_mul] using hx
  have hcancel : n * b ∣ b * (ordProj[p] d * x.val) := by
    calc
      n * b ∣ d * x.val := hmul
      _ = b * (ordProj[p] d * x.val) := by
        calc
          d * x.val = (ordProj[p] d * ordCompl[p] d) * x.val :=
            congrArg (fun a : ℕ => a * x.val) (Nat.ordProj_mul_ordCompl_eq_self d p).symm
          _ = b * (ordProj[p] d * x.val) := by dsimp only [b]; ac_rfl
  have hdiv : n ∣ ordProj[p] d * x.val :=
    (mul_dvd_mul_iff_left hb).mp (by simpa only [Nat.mul_comm n b] using hcancel)
  have hval : n ∣ x.val := (hn.pow_right _).dvd_of_dvd_mul_left hdiv
  rw [← ZMod.natCast_zmod_val x, map_natCast]
  exact (ZMod.natCast_eq_zero_iff _ _).mpr hval

end WeilConjectures.CurveTrace.Trace.Curve

end

end

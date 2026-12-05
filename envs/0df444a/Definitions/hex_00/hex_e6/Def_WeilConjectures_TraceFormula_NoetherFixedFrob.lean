-- Prove2me | Definitions.hex_00.hex_e6.Def_WeilConjectures_TraceFormula_NoetherFixedFrob
-- name    : WeilConjectures_TraceFormula_NoetherFixedFrob
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T21:01:35.70516+00:00
-- url     : https://prove2.me/theorems/00e641e4-c287-586a-944e-989d3da276de
-- title:
--   Frobenius on geometric points of a scheme over a finite field
-- statement:
--   For a $k$-scheme $c$ with $k$ finite: `sigmaPow m` is the $m$-th power of the Frobenius of $\bar k$, `frobAut` the Frobenius automorphism of $c_{\bar k}$ and `frobBase` that of $\operatorname{Spec}\bar k$; the induced permutation of $\bar k$-points and its iterates act on coordinates by powers of Frobenius.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_0a.hex_05.Def_WeilConjectures_CurveTrace_PerfectFinitePointDescendedFrobenius
import Definitions.hex_74.hex_17.Def_WeilConjectures_CurveTrace_PerfectFinitePointPermutationPowers

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Frobenius on geometric points of a scheme over a finite field -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.TraceFormula.Noether

open WeilConjectures.CurveTrace (finitePointPermutation descendedPointFieldIso descendedPointFrobenius_base)

set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] [Finite k] (p : ℕ) [Fact p.Prime] [CharP k p]
  (e : ℕ) (he : Nat.card k = p ^ e)

/-- The `m`-th power of the Frobenius of `k̄`. -/
abbrev sigmaPow (m : ℕ) : AlgebraicClosure k →+* AlgebraicClosure k :=
  (sigmaK (k := k) p e).toRingHom ^ m

omit [Finite k] in
lemma sigmaPow_apply (m : ℕ) (a : AlgebraicClosure k) :
    sigmaPow (k := k) p e m a = a ^ p ^ (e * m) := by
  rw [sigmaPow, RingHom.coe_pow]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih]
    change (iterateFrobeniusEquiv (AlgebraicClosure k) p e) (a ^ p ^ (e * m)) = _
    rw [iterateFrobeniusEquiv_apply, iterateFrobenius_def, ← pow_mul, ← pow_add, mul_add,
      mul_one]

variable {X : Scheme.{0}} (c : X ⟶ Spec (.of k))

/-- The Frobenius automorphism of the base change of `c` to `k̄`. -/
abbrev frobAut : Aut (geom c) := asIso (inv (tauSigma p c))

/-- The Frobenius automorphism of `Spec k̄`. -/
abbrev frobBase : Aut (Spec (.of (AlgebraicClosure k))) := descendedPointFieldIso (k := k) p e

lemma tauSigma_fst : tauSigma p c ≫ pullback.fst c (toBase k) = pullback.fst c (toBase k) := by
  unfold tauSigma
  rw [pullback.lift_fst, Category.comp_id]

lemma inv_tauSigma_fst :
    inv (tauSigma p c) ≫ pullback.fst c (toBase k) = pullback.fst c (toBase k) := by
  rw [IsIso.inv_comp_eq, tauSigma_fst]

lemma frobPerm_fst (t : FibPt (geomToSpec c) (𝟙 (Spec (.of (AlgebraicClosure k))))) :
    (finitePointPermutation (geomToSpec c) (frobAut p c) (frobBase p e)
        (descendedPointFrobenius_base p c e he) t).1 ≫ pullback.fst c (toBase k) =
      Spec.map (CommRingCat.ofHom (sigmaK (k := k) p e).toRingHom) ≫
        t.1 ≫ pullback.fst c (toBase k) := by
  change ((frobBase p e).inv ≫ (t.1 ≫ inv (tauSigma p c))) ≫ pullback.fst c (toBase k) = _
  rw [Category.assoc, Category.assoc, inv_tauSigma_fst]
  rfl

lemma frobPerm_iterate_fst (r : ℕ)
    (t : FibPt (geomToSpec c) (𝟙 (Spec (.of (AlgebraicClosure k))))) :
    ((finitePointPermutation (geomToSpec c) (frobAut p c) (frobBase p e)
        (descendedPointFrobenius_base p c e he) : _ → _)^[r] t).1 ≫
          pullback.fst c (toBase k) =
      Spec.map (CommRingCat.ofHom (sigmaPow (k := k) p e r)) ≫
        t.1 ≫ pullback.fst c (toBase k) := by
  induction r generalizing t with
  | zero =>
    simp only [Function.iterate_zero, id_eq, sigmaPow, pow_zero]
    rw [show (1 : AlgebraicClosure k →+* AlgebraicClosure k) = RingHom.id _ from rfl,
      CommRingCat.ofHom_id, Spec.map_id, Category.id_comp]
  | succ r ih =>
    rw [Function.iterate_succ_apply, ih, frobPerm_fst p e he c, ← Category.assoc, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp]
    have hc : (sigmaPow (k := k) p e r).comp (sigmaK (k := k) p e).toRingHom =
        sigmaPow (k := k) p e (r + 1) := by
      change _ = (sigmaK (k := k) p e).toRingHom ^ (r + 1)
      rw [pow_succ, RingHom.mul_def]
    rw [hc]

variable [LocallyOfFiniteType c] [QuasiCompact c]

end WeilConjectures.TraceFormula.Noether



-- Prove2me | Definitions.hex_c9.hex_52.Def_WeilConjectures_Curve_WeilPairingLevels
-- name    : WeilConjectures_Curve_WeilPairingLevels
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T14:39:44.841311+00:00
-- url     : https://prove2.me/theorems/c9527ef1-4921-573e-82e9-a3d72e5149d4
-- title:
--   Weil pairings between levels n and nc, and the discrete logarithm on n-th roots of unity
-- statement:
--   Let $F/K$ be a function field with principal divisors (`HasPrincipalDivisors`), $\operatorname{Pic}^0$ its degree-zero Picard group and $n,c\ne0$.
--   - `WeilDatum.reduce`: from a Weil datum of level $nc$ for $(x,y)$, multiplying the divisors by $c$ gives a datum of level $n$ for $(cx,cy)$, whose pairing value is the $c$-th power; hence for any divisorial Weil pairings $e_n$, $e_{nc}$: $e_n(cx,cy)=e_{nc}(x,y)^c$, and $e_n$ takes values in $n$-th roots of unity.
--   - For a primitive $n$-th root of unity $\zeta$ in a field $L$, `zlog ζ a` $\in\mathbb Z/n$ is the discrete logarithm of an $n$-th root of unity $a$ ($\zeta^{\mathrm{zlog}\,a}=a$); it is additive, normalized, and compatible with primitive $nc$-th roots $\zeta'$ with $\zeta'^c=\zeta$.
-- source:
--   Auxiliary material of this formalization (algebraic curves), with no single counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Algebra.Ring.Subring.Pointwise
import Mathlib.Data.Finsupp.SMul
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.RingTheory.Bezout
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Valuation.Discrete.Basic
import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
import Definitions.hex_10.hex_00.Def_AlgebraicCurve_DivisorClassGroup
import Definitions.hex_23.hex_e2.Def_AlgebraicCurve_FunctionFieldWeilPairingDivisorial
import Definitions.hex_ea.hex_35.Def_AlgebraicCurve_JacobianH1Autoduality
import Definitions.hex_d5.hex_fc.Def_AlgebraicCurve_PlaceEvaluation
import Definitions.hex_4b.hex_ca.Def_AlgebraicCurve_PlaceEvaluationAlgebra
import Definitions.hex_04.hex_67.Def_AlgebraicCurve_WeilDatum

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Weil pairings between levels n and nc, and the discrete logarithm on n-th roots of unity -/

noncomputable section

open AlgebraicCurve

namespace WeilConjectures.Curve

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

lemma evalFun_nsmul (f : F) (D : Divisor K F) {c : ℕ} (hc : c ≠ 0) :
    Divisor.evalFun f (c • D) = Divisor.evalFun f D ^ c := by
  rw [Divisor.evalFun_def, Divisor.evalFun_def, Finsupp.support_smul_eq hc, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  rw [Finsupp.smul_apply, nsmul_eq_mul, mul_comm, zpow_mul, zpow_natCast]

end WeilConjectures.Curve

namespace AlgebraicCurve.WeilDatum

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable {n c : ℕ} (hc : c ≠ 0) (d : WeilDatum K F (n * c))

/-- The Weil datum of level `n` for `(c x, c y)` obtained from one of level `n c` by multiplying the divisors by `c`. -/
def reduce : WeilDatum K F n where
  D₁ := c • d.D₁
  D₂ := c • d.D₂
  f₁ := d.f₁
  f₂ := d.f₂
  f₁_ne_zero := d.f₁_ne_zero
  f₂_ne_zero := d.f₂_ne_zero
  ord_f₁ v := by
    rw [d.ord_f₁ v, Finsupp.smul_apply, nsmul_eq_mul]
    push_cast
    ring
  ord_f₂ v := by
    rw [d.ord_f₂ v, Finsupp.smul_apply, nsmul_eq_mul]
    push_cast
    ring
  disjoint v := (d.disjoint v).imp (fun h ↦ by simp [h]) (fun h ↦ by simp [h])
  rational v hv := d.rational v (hv.imp (fun h h' ↦ h (by simp [h'])) (fun h h' ↦ h (by simp [h'])))

include hc in
lemma pairing_reduce : (d.reduce).pairing = d.pairing ^ c := by
  simp only [pairing, reduce]
  rw [WeilConjectures.Curve.evalFun_nsmul _ _ hc,
    WeilConjectures.Curve.evalFun_nsmul _ _ hc, div_pow]

variable [NeZero n] [NeZero (n * c)] [HasPrincipalDivisors K F]

lemma coe_classLeft_reduce : ((d.reduce).classLeft : Pic0 K F) = c • (d.classLeft : Pic0 K F) := by
  rw [coe_classLeft, coe_classLeft]
  change QuotientAddGroup.mk _ = c • QuotientAddGroup.mk _
  rw [← QuotientAddGroup.mk_nsmul]
  rfl

lemma coe_classRight_reduce :
    ((d.reduce).classRight : Pic0 K F) = c • (d.classRight : Pic0 K F) := by
  rw [coe_classRight, coe_classRight]
  change QuotientAddGroup.mk _ = c • QuotientAddGroup.mk _
  rw [← QuotientAddGroup.mk_nsmul]
  rfl

end AlgebraicCurve.WeilDatum

namespace WeilConjectures.Curve

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

lemma nsmul_mem_torsion {n c : ℕ} {x : Pic0 K F} (hx : x ∈ Pic0.torsion K F (n * c)) :
    c • x ∈ Pic0.torsion K F n := by
  rw [Pic0.mem_torsion] at hx ⊢
  rw [← natCast_zsmul, smul_smul, ← Nat.cast_mul]
  exact hx

theorem pair_reduce {n c : ℕ} [NeZero n] [NeZero (n * c)] [HasPrincipalDivisors K F]
    (hc : c ≠ 0) (e : DivisorialWeilPairingData K F n)
    (e' : DivisorialWeilPairingData K F (n * c)) (x y : Pic0.torsion K F (n * c)) :
    e.pair ⟨c • (x : Pic0 K F), nsmul_mem_torsion x.2⟩ ⟨c • (y : Pic0 K F), nsmul_mem_torsion y.2⟩ =
      e'.pair x y ^ c := by
  obtain ⟨d, rfl, rfl⟩ := e'.exists_datum x y
  have h1 : (⟨c • (d.classLeft : Pic0 K F), nsmul_mem_torsion d.classLeft.2⟩ :
      Pic0.torsion K F n) = (d.reduce).classLeft :=
    Subtype.ext (WeilDatum.coe_classLeft_reduce d).symm
  have h2 : (⟨c • (d.classRight : Pic0 K F), nsmul_mem_torsion d.classRight.2⟩ :
      Pic0.torsion K F n) = (d.reduce).classRight :=
    Subtype.ext (WeilDatum.coe_classRight_reduce d).symm
  rw [h1, h2, e.compatible, e'.compatible, WeilDatum.pairing_reduce hc]

lemma pair_pow_eq_one' {n : ℕ} [NeZero n] [HasPrincipalDivisors K F]
    (e : DivisorialWeilPairingData K F n) (x y : Pic0.torsion K F n) : e.pair x y ^ n = 1 :=
  HomPic0Gm.apply_pow_eq_one (e.toChar x) y

section Log

variable {L : Type*} [Field L] {n : ℕ} [NeZero n] {ζ : L} (hζ : IsPrimitiveRoot ζ n)

omit [NeZero n] in
include hζ in
lemma pow_mod_of_primitive (m : ℕ) : ζ ^ (m % n) = ζ ^ m := by
  conv_rhs => rw [← Nat.div_add_mod m n, pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]

open Classical in

/-- The discrete logarithm in `ℤ/n` of an `n`-th root of unity, with respect to a primitive root `ζ`. -/
def zlog (a : L) : ZMod n :=
  if h : a ^ n = 1 then ((hζ.eq_pow_of_pow_eq_one h).choose : ZMod n) else 0

lemma pow_zlog {a : L} (h : a ^ n = 1) : ζ ^ (zlog hζ a).val = a := by
  rw [zlog, dif_pos h, ZMod.val_natCast_of_lt (hζ.eq_pow_of_pow_eq_one h).choose_spec.1]
  exact (hζ.eq_pow_of_pow_eq_one h).choose_spec.2

lemma zlog_eq_iff {a : L} (h : a ^ n = 1) (k : ZMod n) : zlog hζ a = k ↔ ζ ^ k.val = a := by
  refine ⟨fun hk ↦ hk ▸ pow_zlog hζ h, fun hk ↦ ?_⟩
  apply ZMod.val_injective
  exact hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) ((pow_zlog hζ h).trans hk.symm)

lemma zlog_mul {a b : L} (ha : a ^ n = 1) (hb : b ^ n = 1) :
    zlog hζ (a * b) = zlog hζ a + zlog hζ b := by
  rw [zlog_eq_iff hζ (by rw [mul_pow, ha, hb, one_mul]), ZMod.val_add, pow_mod_of_primitive hζ,
    pow_add, pow_zlog hζ ha, pow_zlog hζ hb]

lemma zlog_one : zlog hζ (1 : L) = 0 := by
  rw [zlog_eq_iff hζ (one_pow n), ZMod.val_zero, pow_zero]

lemma zlog_pow_self (k : ℕ) : zlog hζ (ζ ^ k) = k := by
  rw [zlog_eq_iff hζ (by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]),
    ZMod.val_natCast, pow_mod_of_primitive hζ]

lemma zlog_pow_of {c : ℕ} [NeZero (n * c)] {ζ' : L} (hζ' : IsPrimitiveRoot ζ' (n * c))
    (hc : ζ' ^ c = ζ) {a : L} (ha : a ^ (n * c) = 1) :
    zlog hζ (a ^ c) = ZMod.castHom (dvd_mul_right n c) (ZMod n) (zlog hζ' a) := by
  conv_lhs => rw [← pow_zlog hζ' ha, ← pow_mul, mul_comm, pow_mul, hc]
  rw [zlog_pow_self, ZMod.castHom_apply, ZMod.cast_eq_val]

end Log

end WeilConjectures.Curve



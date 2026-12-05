-- Prove2me | Definitions.hex_3e.hex_62.Def_WeilConjectures_Curve_PicPic0
-- name    : WeilConjectures_Curve_PicPic0
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T18:45:29.601239+00:00
-- url     : https://prove2.me/theorems/3e620dad-df76-5be0-9a63-00c830e7a45a
-- title:
--   Picard group, degree and torsion of Pic⁰ of a function field
-- statement:
--   Let $F/K$ be a function field whose principal divisors have degree $0$.
--   - `picDeg`: the degree $\operatorname{Pic}(F)\to\mathbb Z$; `toPic`: the inclusion $\operatorname{Pic}^0\to\operatorname{Pic}$, injective with image $\ker(\deg)$.
--   - `torsPicEquiv`: for $n\neq0$, $\operatorname{Pic}^0[n]\simeq\operatorname{Pic}[n]$.
--   - `placeClass P`: the class of a place $P$, of degree $\deg P$.
--   - `picQuotEquiv`: if $\operatorname{Pic}^0$ is divisible by $n$ and there is a place of degree $1$, then $\operatorname{Pic}/n\operatorname{Pic}\simeq\mathbb Z/n$ via the degree.
-- source:
--   Standard (e.g. Rosen, Number Theory in Function Fields, Ch. 5); formulation of this project. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Algebra.Ring.Subring.Pointwise
import Mathlib.Data.Finsupp.SMul
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.RingTheory.Bezout
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Valuation.Discrete.Basic
import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
import Definitions.hex_10.hex_00.Def_AlgebraicCurve_DivisorClassGroup
import Definitions.hex_61.hex_f3.Def_WeilConjectures_Etale_PadicSystems
import Definitions.hex_4e.hex_65.Def_WeilConjectures_Etale_PadicSystemsComplement
import Definitions.hex_b5.hex_dd.Def_WeilConjectures_Etale_TateBases

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Picard group, degree and torsion of Pic⁰ of a function field -/

noncomputable section

open AlgebraicCurve

namespace WeilConjectures.Curve

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

lemma degree_of_isPrincipal [HasPrincipalDivisors K F] {D : Divisor K F} (hD : D.IsPrincipal) :
    Divisor.degree D = 0 := by
  obtain ⟨f, hf, hDf⟩ := hD
  obtain ⟨D', hD', hdeg⟩ := HasPrincipalDivisors.exists_divisor (K := K) f hf
  have : D = D' := Finsupp.ext fun v ↦ by rw [hDf, hD']
  rw [this, hdeg]

variable (K F) in

def picDeg [HasPrincipalDivisors K F] : Pic K F →+ ℤ :=
  QuotientAddGroup.lift _ Divisor.degree fun _ hD ↦ degree_of_isPrincipal hD

@[simp] lemma picDeg_mk [HasPrincipalDivisors K F] (D : Divisor K F) :
    picDeg K F (QuotientAddGroup.mk D) = Divisor.degree D :=
  rfl

variable (K F) in

def toPic : Pic0 K F →+ Pic K F :=
  QuotientAddGroup.map _ _ (Divisor.degZero (K := K) (F := F)).subtype fun _ hD ↦ hD

@[simp] lemma toPic_mk (D : Divisor.degZero (K := K) (F := F)) :
    toPic K F (Pic0.mk D) = QuotientAddGroup.mk (D : Divisor K F) :=
  rfl

lemma toPic_injective : Function.Injective (toPic K F) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨D, rfl⟩ := Pic0.mk_surjective x
  rw [toPic_mk, QuotientAddGroup.eq_zero_iff] at hx
  exact (QuotientAddGroup.eq_zero_iff _).2 hx

lemma mem_range_toPic [HasPrincipalDivisors K F] (x : Pic K F) :
    x ∈ (toPic K F).range ↔ picDeg K F x = 0 := by
  obtain ⟨D, rfl⟩ := QuotientAddGroup.mk_surjective x
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨E, rfl⟩ := Pic0.mk_surjective y
    rw [toPic_mk, QuotientAddGroup.eq] at hy
    rw [picDeg_mk]
    have h1 := degree_of_isPrincipal hy
    have h2 : Divisor.degree (E : Divisor K F) = 0 := E.2
    rw [map_add, map_neg, h2, neg_zero, zero_add] at h1
    exact h1
  · intro h
    exact ⟨Pic0.mk ⟨D, h⟩, rfl⟩

lemma picDeg_toPic [HasPrincipalDivisors K F] (x : Pic0 K F) : picDeg K F (toPic K F x) = 0 :=
  (mem_range_toPic _).1 ⟨x, rfl⟩

open WeilConjectures.Etale

def torsPicEquiv [HasPrincipalDivisors K F] (n : ℕ) (hn : n ≠ 0) :
    tors (Pic0 K F) n ≃+ tors (Pic K F) n :=
  AddEquiv.ofBijective
    ({ toFun := fun x ↦ ⟨toPic K F x, by rw [mem_tors, ← map_nsmul, mem_tors.1 x.2, map_zero]⟩
       map_zero' := by ext; simp
       map_add' := fun x y ↦ by ext; simp } : tors (Pic0 K F) n →+ tors (Pic K F) n)
    ⟨fun x y h ↦ Subtype.ext (toPic_injective (congrArg Subtype.val h)), fun y ↦ by
      have hdeg : picDeg K F y = 0 := by
        have h := congrArg (picDeg K F) (mem_tors.1 y.2)
        rw [map_nsmul, map_zero, nsmul_eq_mul] at h
        exact (mul_eq_zero.1 h).resolve_left (by exact_mod_cast hn)
      obtain ⟨x, hx⟩ := (mem_range_toPic (y : Pic K F)).2 hdeg
      refine ⟨⟨x, mem_tors.2 (toPic_injective ?_)⟩, Subtype.ext hx⟩
      rw [map_nsmul, hx, mem_tors.1 y.2, map_zero]⟩

@[simp] lemma coe_torsPicEquiv [HasPrincipalDivisors K F] (n : ℕ) (hn : n ≠ 0)
    (x : tors (Pic0 K F) n) : (torsPicEquiv n hn x : Pic K F) = toPic K F x :=
  rfl

lemma tors_eq_torsion (n : ℕ) : tors (Pic0 K F) n = Pic0.torsion K F n := by
  ext x
  rw [mem_tors, Pic0.mem_torsion, natCast_zsmul]

def placeClass (P : Place K F) : Pic K F := QuotientAddGroup.mk (Finsupp.single P 1)

lemma picDeg_placeClass [HasPrincipalDivisors K F] (P : Place K F) (hP : P.deg = 1) :
    picDeg K F (placeClass P) = 1 := by
  rw [placeClass, picDeg_mk, Divisor.degree_single, hP]
  simp

instance pic_isAddCommutative : IsAddCommutative (Pic K F) := ⟨⟨add_comm⟩⟩

def picQuotDeg [HasPrincipalDivisors K F] (n : ℕ) :
    (Pic K F ⧸ (nsmulAddMonoidHom (α := Pic K F) n).range) →+ ZMod n :=
  QuotientAddGroup.lift _ ((Int.castAddHom (ZMod n)).comp (picDeg K F)) (by
    rintro _ ⟨x, rfl⟩
    simp [nsmulAddMonoidHom_apply, map_nsmul])

lemma picQuotDeg_mk [HasPrincipalDivisors K F] (n : ℕ) (x : Pic K F) :
    picQuotDeg n (QuotientAddGroup.mk x) = (picDeg K F x : ZMod n) :=
  rfl

def picQuotEquiv [HasPrincipalDivisors K F] (n : ℕ) [NeZero n] (hdiv : ∀ x : Pic0 K F, ∃ y, n • y = x)
    (P : Place K F) (hP : P.deg = 1) :
    (Pic K F ⧸ (nsmulAddMonoidHom (α := Pic K F) n).range) ≃+ ZMod n :=
  AddEquiv.ofBijective (picQuotDeg n) ⟨by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
    rw [picQuotDeg_mk, ZMod.intCast_zmod_eq_zero_iff_dvd] at hx
    obtain ⟨m, hm⟩ := hx
    have hz : picDeg K F (y - (n : ℤ) • m • placeClass P) = 0 := by
      rw [map_sub, map_zsmul, map_zsmul, picDeg_placeClass P hP, hm]
      simp
    obtain ⟨w, hw⟩ := (mem_range_toPic _).2 hz
    obtain ⟨w', rfl⟩ := hdiv w
    rw [QuotientAddGroup.eq_zero_iff]
    refine ⟨toPic K F w' + m • placeClass P, ?_⟩
    rw [nsmulAddMonoidHom_apply, nsmul_add, ← map_nsmul, hw, ← natCast_zsmul, sub_add_cancel],
  fun c ↦ ⟨QuotientAddGroup.mk (((c.val : ℕ) : ℤ) • placeClass P), by
    rw [picQuotDeg_mk, map_zsmul, picDeg_placeClass P hP]
    simpa using ZMod.natCast_zmod_val c⟩⟩

lemma picQuotEquiv_mk [HasPrincipalDivisors K F] (n : ℕ) [NeZero n] (hdiv : ∀ x : Pic0 K F, ∃ y, n • y = x)
    (P : Place K F) (hP : P.deg = 1) (x : Pic K F) :
    picQuotEquiv n hdiv P hP (QuotientAddGroup.mk x) = (picDeg K F x : ZMod n) :=
  rfl

end WeilConjectures.Curve



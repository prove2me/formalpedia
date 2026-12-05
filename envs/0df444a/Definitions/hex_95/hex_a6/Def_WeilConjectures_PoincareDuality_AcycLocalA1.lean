-- Prove2me | Definitions.hex_95.hex_a6.Def_WeilConjectures_PoincareDuality_AcycLocalA1
-- name    : WeilConjectures_PoincareDuality_AcycLocalA1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T08:59:17.687764+00:00
-- url     : https://prove2.me/theorems/95a6019f-0ce0-5c9b-928c-62759fc327a9
-- title:
--   Residue fields of points of the affine line over a local ring
-- statement:
--   For a local ring $A$ and a prime $P$ of $A[X]$ over the maximal ideal: `Kx P` $=A[X]/P$ is a field over the residue field (`resMap`, `kxAlg`), `xbar` the class of $X$; for $g$ monic in $P$, `A1 g` $=A[X]/(g)$ and `resA1` its map to `Kx P`.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_1d.hex_c0.Def_WeilConjectures_Etale_HenselianIdemFinite
import Definitions.hex_27.hex_6d.Def_WeilConjectures_Etale_PairHenselizationLiftOut
import Definitions.hex_1e.hex_d6.Def_WeilConjectures_PoincareDuality_AcycLocalOrigin

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Residue fields of points of the affine line over a local ring -/

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false

open Polynomial IsLocalRing
open scoped TensorProduct

namespace WeilConjectures.PoincareDuality.AcycLocal

section Residue

variable {A : Type} [CommRing A] [IsLocalRing A] (P : Ideal A[X]) [hPm : P.IsMaximal]
  (hP : P.comap C = maximalIdeal A)

include hP in
lemma maximalIdeal_le_comap : maximalIdeal A ≤ P.comap C := hP.ge

/-- The map from the residue field of `A` to `A[X] ⧸ P`. -/
def resMap : ResidueField A →+* A[X] ⧸ P :=
  Ideal.Quotient.lift (maximalIdeal A) ((Ideal.Quotient.mk P).comp C) fun c hc ↦
    Ideal.Quotient.eq_zero_iff_mem.mpr (maximalIdeal_le_comap P hP hc)

lemma resMap_residue (c : A) :
    resMap P hP (residue A c) = Ideal.Quotient.mk P (C c) := rfl

lemma mk_eq_eval₂ (p : A[X]) :
    Ideal.Quotient.mk P p =
      (p.map (residue A)).eval₂ (resMap P hP) (Ideal.Quotient.mk P X) := by
  have h : (Ideal.Quotient.mk P) = (eval₂RingHom (resMap P hP) (Ideal.Quotient.mk P X)).comp
      (mapRingHom (residue A)) := by
    refine Polynomial.ringHom_ext (fun c ↦ ?_) ?_
    · simp [resMap_residue]
    · simp
  exact RingHom.congr_fun h p

end Residue

section A1

variable {A : Type} [CommRing A] [IsLocalRing A] [IsSepClosed (ResidueField A)]
  (P : Ideal A[X]) [hPm : P.IsMaximal] (hP : P.comap C = maximalIdeal A)

/-- The field `A[X] ⧸ P`. -/
abbrev Kx : Type := A[X] ⧸ P

/-- `A[X] ⧸ P` is a field. Registered as an instance. -/
instance instFieldKx : Field (Kx P) := Ideal.Quotient.field P

/-- `Kx P` as an algebra over the residue field of `A`. -/
def kxAlg : Algebra (ResidueField A) (Kx P) := (resMap P hP).toAlgebra

/-- The class of `X` in `Kx P`. -/
abbrev xbar : Kx P := Ideal.Quotient.mk P X

include hP in
lemma adjoin_xbar_eq_top :
    letI := kxAlg P hP
    Algebra.adjoin (ResidueField A) {xbar P} = ⊤ := by
  letI := kxAlg P hP
  rw [eq_top_iff]
  rintro z -
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [mk_eq_eval₂ P hP]
  change aeval (xbar P) (p.map (residue A)) ∈ _
  exact Polynomial.aeval_mem_adjoin_singleton _ _

include hP in
lemma kx_finite :
    letI := kxAlg P hP
    Module.Finite (ResidueField A) (Kx P) := by
  letI := kxAlg P hP
  haveI : Algebra.FiniteType (ResidueField A) (Kx P) :=
    ⟨⟨{xbar P}, by rw [Finset.coe_singleton]; exact adjoin_xbar_eq_top P hP⟩⟩
  exact finite_of_finite_type_of_isJacobsonRing _ _

variable (g : A[X]) (hg : g.Monic)
  (hgm : letI := kxAlg P hP; g.map (residue A) = minpoly (ResidueField A) (xbar P))

include hgm in
lemma g_mem : g ∈ P := by
  letI := kxAlg P hP
  haveI := kx_finite P hP
  rw [← Ideal.Quotient.eq_zero_iff_mem, mk_eq_eval₂ P hP, hgm]
  exact minpoly.aeval _ _

/-- The ring `A[X] ⧸ (g)`. -/
abbrev A1 : Type := AdjoinRoot g

/-- The map `A[X] ⧸ (g) ⟶ Kx P`. -/
def resA1 : A1 g →+* Kx P :=
  AdjoinRoot.lift (algebraMap A (Kx P)) (xbar P) (by
    have := Ideal.Quotient.eq_zero_iff_mem.mpr (g_mem P hP g hgm)
    rw [← this]
    have h : (Ideal.Quotient.mk P) = (eval₂RingHom (algebraMap A (Kx P)) (xbar P)) := by
      refine Polynomial.ringHom_ext (fun c ↦ ?_) ?_ <;> simp [xbar]; rfl
    exact (RingHom.congr_fun h g).symm)

end A1

end WeilConjectures.PoincareDuality.AcycLocal



-- Prove2me | Definitions.hex_74.hex_9a.Def_WeilConjectures_Etale_CurveMu
-- name    : WeilConjectures_Etale_CurveMu
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T14:50:41.838006+00:00
-- url     : https://prove2.me/theorems/749a840d-aaef-507d-8b8f-fc92de19eb67
-- title:
--   $H^1(X,\mu_n)$ of a proper smooth curve as the $n$-torsion of $H^1(X,\mathbb G_m)$
-- statement:
--   Throughout, $k$ is a field, $X$ an integral scheme (universe $0$) and $c:X\to\operatorname{Spec}k$ smooth of relative dimension $1$, with $k$ algebraically closed and $c$ proper.
--   - $k\to\Gamma(X,\mathcal O_X)$ is bijective (`bijective_appTop`); every global unit has an $n$-th root for $n\ne 0$ (`exists_pow_eq_unit`), so $n:H^0(\mathbb G_m)\to H^0(\mathbb G_m)$ is surjective when $n$ is invertible in $k$ (`surjective_H0_nsmul`).
--   - `H1mu_equiv`: for $n\ne 0$ invertible in $k$, $X$ quasi-compact and $K(X)$ finite over $k(T)$, the Kummer sequence $0\to\mu_n\to\mathbb G_m\xrightarrow{n}\mathbb G_m\to 0$ gives an additive isomorphism $H^1(X_{ét},\mu_n)\cong H^1(X_{ét},\mathbb G_m)[n]$.
--   - $H^1(X_{ét},\mathbb G_m)$ is commutative (instance), and additive isomorphisms carry $n$-torsion and $n$-multiples to $n$-torsion and $n$-multiples.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Section 28 (Kummer theory), p. 30. E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Ergebnisse 3. Folge 13, Springer, 1988, Chapter I, §5, Proposition 5.1 (cohomology of $\mu_n$ on a complete smooth curve: $H^1=\,_n\mathrm{Pic}\,X$, $H^2=\mathbb Z/n$, $H^q=0$ for $q>2$), p. 53 (PDF p. 69). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_b9.hex_ea.Def_WeilConjectures_Etale_CurvePic
import Definitions.hex_e7.hex_8f.Def_WeilConjectures_Etale_Kummer
import Definitions.hex_03.hex_b2.Def_WeilConjectures_Etale_LongExact

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # $H^1(X,\mu_n)$ of a proper smooth curve as the $n$-torsion of $H^1(X,\mathbb G_m)$ -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite FiniteFields.Etale

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{0}} [IsIntegral X] {k : Type} [Field k] [IsAlgClosed k]
  (c : X ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c]

include c in

theorem bijective_appTop :
    Function.Bijective ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ c.appTop).hom := by
  let F := (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ c.appTop
  have hF : F.hom.IsIntegral := by
    apply RingHom.isIntegral_respectsIso.2
      (e := (Scheme.ΓSpecIso _).symm.commRingCatIsoToRingEquiv)
    exact isIntegral_appTop_of_universallyClosed c
  let : Field Γ(X, ⊤) := (isField_of_universallyClosed k c).toField
  let := F.hom.toAlgebra
  haveI : Algebra.IsIntegral k Γ(X, ⊤) := ⟨hF⟩
  have h := IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := Γ(X, ⊤))
  exact h

include c in

lemma exists_pow_eq_unit (n : ℕ) (hn : n ≠ 0) (u : Γ(X, ⊤)ˣ) : ∃ v : Γ(X, ⊤)ˣ, v ^ n = u := by
  obtain ⟨a, ha⟩ := (bijective_appTop c).2 u
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq a (Nat.pos_of_ne_zero hn)
  let F := ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ c.appTop).hom
  have h : IsUnit (F b) := (isUnit_pow_iff hn).1 (by rw [← map_pow, hb, ha]; exact u.isUnit)
  exact ⟨h.unit, Units.ext (by rw [Units.val_pow_eq_pow_val, IsUnit.unit_spec, ← map_pow, hb, ha])⟩

omit [IsIntegral X] [IsAlgClosed k] [SmoothOfRelativeDimension 1 c] [IsProper c] in
include c in
lemma isUnit_natCast (n : ℕ) (hn : (n : k) ≠ 0) : IsUnit (n : Γ(X, ⊤)) := by
  have := (isUnit_iff_ne_zero.2 hn).map ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ c.appTop).hom
  rwa [map_natCast] at this

variable (n : ℕ) [NeZero n] (hn : (n : k) ≠ 0)

include c hn in

lemma surjective_H0_nsmul : Function.Surjective (Sheaf.H.map (n • 𝟙 (Gm X)) 0) := by
  intro x
  let e := Sheaf.H.equiv₀ (Gm X) (termIsTerminal X)
  obtain ⟨v, hv⟩ := exists_pow_eq_unit c n (NeZero.ne n) (Gm.unit X (e x))
  refine ⟨e.symm (Gm.mk X v), ?_⟩
  rw [H_map_nsmul_id, ← map_nsmul, AddEquiv.symm_apply_eq]
  apply Gm.unit_injective
  rw [Gm.unit_nsmul, Gm.unit_mk]
  exact hv

variable [CompactSpace X] [Algebra (RatFunc k) X.functionField]
  [FiniteDimensional (RatFunc k) X.functionField]

/-- The Kummer isomorphism between `H^1(X, μ_n)` and the `n`-torsion of `H^1(X, 𝔾_m)`. -/
def H1mu_equiv : (mu X n).H 1 ≃+ (nsmulAddMonoidHom (α := (Gm X).H 1) n).ker :=
  (kerEquiv (Kummer.shortExact n (isUnit_natCast c n hn)) 0 (surjective_H0_nsmul c n hn)).trans
    (AddEquiv.addSubgroupCongr (by
      ext x
      simp only [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply]
      change Sheaf.H.map (n • 𝟙 (Gm X)) 1 x = 0 ↔ _
      rw [H_map_nsmul_id]))

omit [IsIntegral X] in
lemma range_H_nsmul :
    (nsmulAddMonoidHom (α := (Gm X).H 1) n).range = (Sheaf.H.map (n • 𝟙 (Gm X)) 1).range := by
  ext x
  simp only [AddMonoidHom.mem_range, nsmulAddMonoidHom_apply, H_map_nsmul_id]

/-- The group `H^1(X, 𝔾_m)` is commutative. Registered as an instance. -/
instance instIsAddCommutativeHSmallEtaleSiteGmOfNatNat : IsAddCommutative ((Gm X).H 1) := ⟨⟨add_comm⟩⟩

lemma map_ker_nsmul {A B : Type*} [AddCommGroup A] [AddCommGroup B] (e : A ≃+ B) (m : ℕ) :
    (nsmulAddMonoidHom (α := A) m).ker.map e.toAddMonoidHom = (nsmulAddMonoidHom (α := B) m).ker := by
  ext y
  simp only [AddSubgroup.mem_map, AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply]
  refine ⟨?_, fun h ↦ ⟨e.symm y, by rw [← map_nsmul, h, map_zero], by simp⟩⟩
  rintro ⟨x, hx, rfl⟩
  simp [← map_nsmul, hx]

lemma map_range_nsmul {A B : Type*} [AddCommGroup A] [AddCommGroup B] (e : A ≃+ B) (m : ℕ) :
    (nsmulAddMonoidHom (α := A) m).range.map e.toAddMonoidHom =
      (nsmulAddMonoidHom (α := B) m).range := by
  ext y
  simp only [AddSubgroup.mem_map, AddMonoidHom.mem_range, nsmulAddMonoidHom_apply]
  refine ⟨?_, fun ⟨z, hz⟩ ↦ ⟨e.symm y, ⟨e.symm z, by rw [← map_nsmul, hz]⟩, by simp⟩⟩
  rintro ⟨x, ⟨z, rfl⟩, rfl⟩
  exact ⟨e z, by simp⟩

end WeilConjectures.Etale



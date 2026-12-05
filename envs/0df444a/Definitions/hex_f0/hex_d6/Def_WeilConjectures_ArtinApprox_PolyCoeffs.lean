-- Prove2me | Definitions.hex_f0.hex_d6.Def_WeilConjectures_ArtinApprox_PolyCoeffs
-- name    : WeilConjectures_ArtinApprox_PolyCoeffs
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T06:57:00.183989+00:00
-- url     : https://prove2.me/theorems/f0d65fb7-915e-5acc-942a-58efcbd4b322
-- title:
--   Approximation for systems with coefficients in a base ring
-- statement:
--   For an $A$-algebra $R$ (local), `APIdealBaseCoeffs A R` says: every solution in $\hat R$ (completion at $\mathfrak m_R$) of a finite system of polynomial equations with coefficients in $A$ is, for every $c$, congruent modulo $\mathfrak m_R^c\hat R$ to a solution in $R$. The file also proves: a solution congruent modulo $\mathfrak m^c$ ($c\ge1$) has the same residue; if every finite family in $R$ comes from one $B_j$ of a family of $A$-algebras, then so do finitely many polynomials; and finitely many elements of a henselization come from one étale neighbourhood.
-- source:
--   M. Artin, Algebraic approximation of structures over complete local rings, Publ. Math. IHÉS 36 (1969), 23–58, Lemma 5.2, p. 44 (Numdam PDF p. 23). Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Lemma 12.1 (tag 0A02), p. 34. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_a7.hex_97.Def_WeilConjectures_ArtinApprox_AlgPSCompletion

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Approximation for systems with coefficients in a base ring -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits IsLocalRing MvPolynomial
open WeilConjectures.Etale WeilConjectures.Etale.Henselization

namespace WeilConjectures.ArtinApprox

universe u v w

section BaseCoeffs

variable (A : Type u) [CommRing A] (R : Type u) [CommRing R] [IsLocalRing R] [Algebra A R]

/-- Approximation in `R` for polynomial systems with coefficients in `A`. -/
def APIdealBaseCoeffs : Prop :=
  ∀ (N r : ℕ) (f : Fin r → MvPolynomial (Fin N) A)
    (ŷ : Fin N → AdicCompletion (maximalIdeal R) R),
    (∀ i, aeval ŷ ((f i).map (algebraMap A R)) = 0) →
    ∀ c : ℕ, ∃ y : Fin N → R,
      (∀ i, aeval y ((f i).map (algebraMap A R)) = 0) ∧
      ∀ j, algebraMap R (AdicCompletion (maximalIdeal R) R) (y j) - ŷ j ∈
        (maximalIdeal R ^ c).map (algebraMap R (AdicCompletion (maximalIdeal R) R))

variable {A R}

end BaseCoeffs

section Morphisms

variable {A : Type u} [CommRing A] {R : Type u} [CommRing R] [IsLocalRing R] [Algebra A R]

local notation "R̂" => AdicCompletion (maximalIdeal R) R

theorem mk_eq_evalOneₐ_of_sub_mem {c : ℕ} (hc : 1 ≤ c) {a : R} {z : R̂}
    (h : algebraMap R R̂ a - z ∈ (maximalIdeal R ^ c).map (algebraMap R R̂)) :
    Ideal.Quotient.mk (maximalIdeal R) a = AdicCompletion.evalOneₐ (maximalIdeal R) z := by
  have hle : (maximalIdeal R ^ c).map (algebraMap R R̂) ≤
      RingHom.ker (AdicCompletion.evalOneₐ (maximalIdeal R)).toRingHom := by
    rw [Ideal.map_le_iff_le_comap]
    intro b hb
    rw [Ideal.mem_comap, RingHom.mem_ker, ← RingHom.comp_apply,
      AdicCompletion.evalOneₐ_comp_algebraMap_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.pow_le_self (by omega) hb
  have h' := hle h
  rw [RingHom.mem_ker, map_sub, sub_eq_zero, ← RingHom.comp_apply,
    AdicCompletion.evalOneₐ_comp_algebraMap_eq_mk] at h'
  exact h'

end Morphisms

section Main

variable {A : Type u} [CommRing A] {R : Type u} [CommRing R] [HenselianLocalRing R] [Algebra A R]


variable {ι : Type w} {B : ι → Type u} [∀ j, CommRing (B j)] [∀ j, Algebra A (B j)]
  [∀ j, Algebra.Etale A (B j)] (φ : ∀ j, B j →ₐ[A] R)

omit [HenselianLocalRing R] [∀ j, Algebra.Etale A (B j)] in

theorem exists_map_eq_of_cover
    (hcov : ∀ (l : ℕ) (s : Fin l → R), ∃ (j : ι) (b : Fin l → B j), ∀ k, φ j (b k) = s k)
    {N r : ℕ} (f : Fin r → MvPolynomial (Fin N) R) :
    ∃ (j : ι) (g : Fin r → MvPolynomial (Fin N) (B j)),
      ∀ i, (g i).map (φ j : B j →+* R) = f i := by
  classical
  let T : Finset R := Finset.univ.biUnion fun i ↦ (f i).coeffs
  obtain ⟨j, b, hb⟩ := hcov T.card fun k ↦ (T.equivFin.symm k : R)
  have hsub : ∀ i, ((f i).coeffs : Set R) ⊆ Set.range (φ j : B j →+* R) := by
    intro i a ha
    have haT : a ∈ T := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ha⟩
    refine ⟨b (T.equivFin ⟨a, haT⟩), ?_⟩
    change φ j _ = a
    rw [hb, Equiv.symm_apply_apply]
  choose g hg using fun i ↦ (mem_range_map_iff_coeffs_subset (f := (φ j : B j →+* R))).mpr
    (hsub i)
  exact ⟨j, g, hg⟩

variable {φ}

end Main

section PairHenselization

variable {A : Type u} [CommRing A] (I : Ideal A)

theorem pairHenselization_exists_fin (l : ℕ) (s : Fin l → pairHenselization I) :
    ∃ (j : PairNbhd I) (b : Fin l → (pairAlg I).obj j),
      ∀ k, (colimit.ι (pairAlg I) j).hom (b k) = s k := by
  classical
  have : PreservesColimit (pairRing I) (forget CommRingCat.{u}) :=
    have : PreservesFilteredColimits (forget CommRingCat.{u}) :=
      CommRingCat.FilteredColimits.forget_preservesFilteredColimits
    PreservesFilteredColimitsOfSize.preserves_filtered_colimits (PairNbhd I) |>.preservesColimit
  have hcol := isColimitOfPreserves (forget CommRingCat.{u}) (isColimitPairRingCocone I)
  choose j xj hxj using fun i ↦ Types.jointly_surjective_of_isColimit hcol (s i)
  let fs : Finset (PairNbhd I) := Finset.univ.image j
  let q : PairNbhd I := IsFiltered.sup fs ∅
  let mq (i : Fin l) : j i ⟶ q := IsFiltered.toSup fs ∅ (by simp [fs])
  refine ⟨q, fun i ↦ (pairRing I).map (mq i) (xj i), fun i ↦ ?_⟩
  exact (ConcreteCategory.congr_hom ((pairRingCocone I).w (mq i)) (xj i)).trans (hxj i)

end PairHenselization

end WeilConjectures.ArtinApprox



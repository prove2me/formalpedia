-- Prove2me | solution 1 for WeilConjectures.Etale.exists_prime_tHens_over_gt
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T07:29:17.227628+00:00
-- url     : https://prove2.me/submissions/1df39b47-1256-4d39-93b9-30007a3f3e31

import Mathlib
import Definitions.hex_02.hex_d0.Def_WeilConjectures_PoincareDuality_AcycLocalNormalCaseHeavy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.exists_prime_tHens_over_gt`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace WeilConjectures.Etale.Henselization

open WeilConjectures.Etale

section EtaleHom

variable {R : Type} [CommRing R] {C : Type} [CommRing C] [Algebra R C] (J : Ideal C)
  [HenselianRing C J]

end EtaleHom

section LiftOut

variable {R : Type} [CommRing R] (I : Ideal R) {C : Type} [CommRing C] [Algebra R C]
  (J : Ideal C) [HenselianRing C J] (hIJ : I.map (algebraMap R C) ≤ J)

lemma liftOut_ι (j : PairNbhd I) (b : (pairAlg I).obj j) :
    liftOut I J hIJ ((colimit.ι (pairAlg I) j).hom b) = stageLift I J hIJ j b := by
  have h := (isColimitPairRingCocone I).fac (liftCocone I J hIJ) j
  exact congrArg (fun q ↦ (CommRingCat.Hom.hom q) b) h

lemma liftOut_algebraMap (r : R) :
    liftOut I J hIJ (algebraMap R (pairHenselization I) r) = algebraMap R C r := by
  obtain ⟨j⟩ : Nonempty (PairNbhd I) := IsFiltered.nonempty
  have h : algebraMap R (pairHenselization I) r =
      (colimit.ι (pairAlg I) j).hom (algebraMap R ((pairAlg I).obj j) r) :=
    ((colimit.ι (pairAlg I) j).hom.commutes r).symm
  rw [h, liftOut_ι, AlgHom.commutes]

end LiftOut

end WeilConjectures.Etale.Henselization
end

end

section

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false

open Polynomial IsLocalRing
open scoped TensorProduct

namespace WeilConjectures.PoincareDuality.AcycLocal

open WeilConjectures.Etale.Henselization WeilConjectures.Etale WeilConjectures.PoincareDuality.Normalization

section THensTools

variable (A : Type) [CommRing A] (I : Ideal A)

lemma tEval_tBase [HenselianRing A I] (a : A) : tEval A I (tBase A I a) = a := by
  letI : Algebra A[X] A := (Polynomial.evalRingHom 0).toAlgebra
  change liftOut (tIdeal A I) I (tIdeal_map_le A I) (algebraMap A[X] (THens A I) (C a)) = a
  rw [liftOut_algebraMap]
  exact eval_C

end THensTools

end WeilConjectures.PoincareDuality.AcycLocal
end

end

section

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section

open Polynomial
open WeilConjectures.Etale.Henselization WeilConjectures.Etale
open WeilConjectures.PoincareDuality.AcycLocal

namespace WeilConjectures.Etale

/-- $\mathfrak pA\{t\}$ is not maximal among primes over $\mathfrak p$ -/
theorem _root_.solution (A : Type) [CommRing A] (I : Ideal A) [HenselianRing A I]
    (hI : I ≠ ⊤) (p : Ideal A) [p.IsPrime] (hpI : p ≤ I) :
    ∃ Q₀ : Ideal (THens A I), Q₀.IsPrime ∧ Q₀.comap (tBase A I) = p ∧
      p.map (tBase A I) < Q₀ := by
  let φ : A[X] →+* THens A I := algebraMap A[X] (THens A I)
  let Q₀ : Ideal (THens A I) := p.comap (tEval A I)
  have hQ₀ : Q₀.comap (tBase A I) = p := by
    ext a
    simp only [Q₀, Ideal.mem_comap, tEval_tBase]
  have hle : p.map (tBase A I) ≤ Q₀ := Ideal.map_le_iff_le_comap.mpr hQ₀.ge
  have htQ : φ X ∈ Q₀ := by
    letI : Algebra A[X] A := (Polynomial.evalRingHom 0).toAlgebra
    change liftOut (tIdeal A I) I (tIdeal_map_le A I) (algebraMap A[X] (THens A I) X) ∈ p
    rw [liftOut_algebraMap]
    change (X : A[X]).eval 0 ∈ p
    rw [eval_X]
    exact p.zero_mem

  haveI : Nontrivial (A ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI
  let ψ : A[X] →+* PowerSeries (A ⧸ I) :=
    (Polynomial.coeToPowerSeries.ringHom).comp (mapRingHom (Ideal.Quotient.mk I))
  letI : Algebra A[X] (PowerSeries (A ⧸ I)) := ψ.toAlgebra
  have hIJ : (tIdeal A I).map (algebraMap A[X] (PowerSeries (A ⧸ I))) ≤
      Ideal.span {(PowerSeries.X : PowerSeries (A ⧸ I))} := by
    rw [Ideal.map_le_iff_le_comap]
    refine sup_le ?_ ?_
    · rw [Ideal.map_le_iff_le_comap]
      intro i hi
      change ψ (C i) ∈ Ideal.span {(PowerSeries.X : PowerSeries (A ⧸ I))}
      have : ψ (C i) = 0 := by
        simp [ψ, Ideal.Quotient.eq_zero_iff_mem.mpr hi]
      rw [this]
      exact Ideal.zero_mem _
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      rw [SetLike.mem_coe, Ideal.mem_comap]
      change ψ X ∈ Ideal.span {(PowerSeries.X : PowerSeries (A ⧸ I))}
      have : ψ X = PowerSeries.X := by simp [ψ]
      rw [this]
      exact Ideal.mem_span_singleton_self _
  let σ : THens A I →+* PowerSeries (A ⧸ I) :=
    liftOut (tIdeal A I) (Ideal.span {(PowerSeries.X : PowerSeries (A ⧸ I))}) hIJ
  have hσX : σ (φ X) = PowerSeries.X := by
    change liftOut _ _ hIJ (algebraMap A[X] (THens A I) X) = _
    rw [liftOut_algebraMap]
    change ψ X = _
    simp [ψ]
  have hσp : ∀ a ∈ p, σ (tBase A I a) = 0 := by
    intro a ha
    change liftOut _ _ hIJ (algebraMap A[X] (THens A I) (C a)) = _
    rw [liftOut_algebraMap]
    change ψ (C a) = 0
    simp [ψ, Ideal.Quotient.eq_zero_iff_mem.mpr (hpI ha)]
  have htP : φ X ∉ p.map (tBase A I) := by
    intro h
    have h1 : σ (φ X) ∈ (p.map (tBase A I)).map σ := Ideal.mem_map_of_mem σ h
    have h2 : (p.map (tBase A I)).map σ = ⊥ := by
      rw [Ideal.map_map, eq_bot_iff, Ideal.map_le_iff_le_comap]
      intro a ha
      exact hσp a ha
    rw [h2, Ideal.mem_bot, hσX] at h1
    exact PowerSeries.X_ne_zero h1
  refine ⟨Q₀, Ideal.comap_isPrime _ _, hQ₀, lt_of_le_of_ne hle fun h ↦ htP (h ▸ htQ)⟩

end WeilConjectures.Etale
end

end

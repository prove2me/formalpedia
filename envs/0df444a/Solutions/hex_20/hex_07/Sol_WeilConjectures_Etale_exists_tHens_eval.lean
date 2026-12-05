-- Prove2me | solution 1 for WeilConjectures.Etale.exists_tHens_eval
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T07:26:52.529058+00:00
-- url     : https://prove2.me/submissions/22686a46-3d4a-4ed2-a164-f453a91d2c79

import Mathlib
import Definitions.hex_1e.hex_d6.Def_WeilConjectures_PoincareDuality_AcycLocalOrigin
import Definitions.hex_71.hex_0c.Def_WeilConjectures_Etale_PairHenselizationLiftOutHeavy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.exists_tHens_eval`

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

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section

open Polynomial IsLocalRing AlgebraicGeometry
open scoped TensorProduct nonZeroDivisors
open WeilConjectures.PoincareDuality.AcycLocal WeilConjectures.Etale.Henselization

namespace WeilConjectures.Etale

/-- Evaluation at $t=0$ extends to $A\{t\}$ -/
theorem _root_.solution (A : Type) [CommRing A] [HenselianLocalRing A] :
    ∃ ev : THens A (maximalIdeal A) →+* A,
      ∀ p : A[X], ev (algebraMap A[X] (THens A (maximalIdeal A)) p) = p.eval 0 := by
  letI : Algebra A[X] A := (Polynomial.evalRingHom 0).toAlgebra
  have h : (tIdeal A (maximalIdeal A)).map (algebraMap A[X] A) ≤ maximalIdeal A := by
    rw [Ideal.map_le_iff_le_comap]
    unfold tIdeal
    refine sup_le ?_ ?_
    · rw [Ideal.map_le_iff_le_comap]
      intro a ha
      change (C a).eval 0 ∈ maximalIdeal A
      rwa [eval_C]
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      change (X : A[X]).eval 0 ∈ maximalIdeal A
      rw [eval_X]
      exact zero_mem _
  exact ⟨liftOut (tIdeal A (maximalIdeal A)) (maximalIdeal A) h,
    fun p ↦ liftOut_algebraMap _ _ h p⟩

end WeilConjectures.Etale
end

end

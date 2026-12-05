-- Prove2me | solution 1 for WeilConjectures.Etale.Henselization.eq_liftOut
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T07:26:44.589872+00:00
-- url     : https://prove2.me/submissions/bc6998de-521b-4e14-8051-8bb937191971

import Mathlib
import Definitions.hex_71.hex_0c.Def_WeilConjectures_Etale_PairHenselizationLiftOutHeavy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.Henselization.eq_liftOut`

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

lemma quotMapRC_mk (r : R) :
    quotMapRC I J hIJ (Ideal.Quotient.mk I r) = Ideal.Quotient.mk J (algebraMap R C r) := rfl

lemma liftOut_ι (j : PairNbhd I) (b : (pairAlg I).obj j) :
    liftOut I J hIJ ((colimit.ι (pairAlg I) j).hom b) = stageLift I J hIJ j b := by
  have h := (isColimitPairRingCocone I).fac (liftCocone I J hIJ) j
  exact congrArg (fun q ↦ (CommRingCat.Hom.hom q) b) h

lemma exists_ι_eq (x : pairHenselization I) :
    ∃ (j : PairNbhd I) (b : (pairAlg I).obj j), (colimit.ι (pairAlg I) j).hom b = x := by
  haveI : PreservesColimit (pairRing I) (forget CommRingCat.{0}) :=
    (preservesColimitsOfShape_forget_pairNbhd I).preservesColimit
  exact Concrete.isColimit_exists_rep (pairRing I) (isColimitPairRingCocone I) x

/-- Uniqueness of maps from the henselization of a pair -/
theorem _root_.solution (Λ : pairHenselization I →+* C)
    (hΛ : ∀ r : R, Λ (algebraMap R (pairHenselization I) r) = algebraMap R C r) :
    Λ = liftOut I J hIJ := by
  have hker0 : RingHom.ker (algebraicHenselizationCounit (henselizationQuotientMap I)) =
      I.map (algebraMap R (pairHenselization I)) := algebraicHenselizationCounit_quotient_ker I
  have hc : ∀ r : R, algebraicHenselizationCounit (henselizationQuotientMap I)
      (algebraMap R (pairHenselization I) r) = Ideal.Quotient.mk I r := fun r ↦
    RingHom.congr_fun (algebraicHenselizationCounit_comp_algebraMap (henselizationQuotientMap I)) r
  have hΛc : Λ.comp (algebraMap R (pairHenselization I)) = algebraMap R C := RingHom.ext hΛ
  have hmk : ∀ x, Ideal.Quotient.mk J (Λ x) =
      quotMapRC I J hIJ (algebraicHenselizationCounit (henselizationQuotientMap I) x) := by
    intro x
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective
      (algebraicHenselizationCounit (henselizationQuotientMap I) x)
    have hk : x - algebraMap R (pairHenselization I) r ∈ I.map (algebraMap R (pairHenselization I)) := by
      rw [← hker0, RingHom.mem_ker, map_sub, hc, hr, sub_self]
    have hJ : Λ (x - algebraMap R (pairHenselization I) r) ∈ J := by
      apply hIJ
      have := Ideal.mem_map_of_mem Λ hk
      rwa [Ideal.map_map, hΛc] at this
    have e : Ideal.Quotient.mk J (Λ x) = Ideal.Quotient.mk J (algebraMap R C r) := by
      rw [Ideal.Quotient.eq, ← hΛ, ← map_sub]; exact hJ
    rw [e, ← hr, quotMapRC_mk]
  refine RingHom.ext fun x ↦ ?_
  obtain ⟨j, b, rfl⟩ := exists_ι_eq I x
  rw [liftOut_ι]
  let ψ : (pairAlg I).obj j →ₐ[R] C :=
    { Λ.comp (colimit.ι (pairAlg I) j).hom.toRingHom with
      commutes' := fun r ↦ by
        change Λ ((colimit.ι (pairAlg I) j).hom (algebraMap R _ r)) = _
        rw [AlgHom.commutes]; exact hΛ r }
  have hψ : ψ = stageLift I J hIJ j := by
    apply (etaleHomEquivQuot J).injective
    ext b'
    rw [etaleHomEquivQuot_apply, etaleHomEquivQuot_apply, mk_stageLift, stageSec_eq_counit]
    exact hmk _
  exact DFunLike.congr_fun hψ b

end LiftOut

end WeilConjectures.Etale.Henselization
end

end

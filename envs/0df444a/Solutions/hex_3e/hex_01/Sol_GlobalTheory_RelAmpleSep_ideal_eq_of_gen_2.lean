-- Prove2me | solution 2 for GlobalTheory.RelAmpleSep.ideal_eq_of_gen
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T11:24:35.736363+00:00
-- url     : https://prove2.me/submissions/5f45feec-8640-447a-a92d-d9953c988a38

import Mathlib
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_ce.hex_b7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PullCub
import Definitions.hex_24.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAmpleSectionsVanishingOriginSeparating
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.HTLat GlobalTheory.Published.AbVarRed GlobalTheory.CechPic GlobalTheory.AV GlobalTheory.AV.AbVar
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.RelAmpleSep
theorem _root_.solution {A R : Type} [CommRing A] [CommRing R] (φ : A →+* R) {κ : Type} (r : κ → R) (c : κ → A)
    (hs : Function.Surjective (MvPolynomial.eval₂Hom φ r)) (P Q : Ideal R)
    (hP : ∀ j, r j - φ (c j) ∈ P) (hQ : ∀ j, r j - φ (c j) ∈ Q) (hPQ : ∀ x, φ x ∈ P ↔ φ x ∈ Q) : P = Q := by
  have key : ∀ (I : Ideal R), (∀ j, r j - φ (c j) ∈ I) → ∀ p : MvPolynomial κ A,
      MvPolynomial.eval₂Hom φ r p - φ (MvPolynomial.eval c p) ∈ I := by
    intro I hI p
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq =>
      have := I.add_mem hp hq
      rw [map_add, map_add, map_add]; convert this using 1; ring
    | mul_X p i hp =>
      have e : MvPolynomial.eval₂Hom φ r (p * MvPolynomial.X i) - φ (MvPolynomial.eval c (p * MvPolynomial.X i)) =
          (MvPolynomial.eval₂Hom φ r p - φ (MvPolynomial.eval c p)) * r i + φ (MvPolynomial.eval c p) * (r i - φ (c i)) := by
        simp only [map_mul, MvPolynomial.eval₂Hom_X', MvPolynomial.eval_X]; ring
      rw [e]; exact I.add_mem (I.mul_mem_right _ hp) (I.mul_mem_left _ (hI i))
  have iff : ∀ (I : Ideal R), (∀ j, r j - φ (c j) ∈ I) → ∀ p : MvPolynomial κ A,
      MvPolynomial.eval₂Hom φ r p ∈ I ↔ φ (MvPolynomial.eval c p) ∈ I := by
    intro I hI p
    constructor
    · intro hx; have := I.sub_mem hx (key I hI p); rwa [sub_sub_cancel] at this
    · intro hy; have := I.add_mem (key I hI p) hy; rwa [sub_add_cancel] at this
  ext x
  obtain ⟨p, rfl⟩ := hs x
  rw [iff P hP, iff Q hQ, hPQ]

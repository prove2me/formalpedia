-- Prove2me | solution 1 for GlobalTheory.Mean4O.finite_of_specializes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T08:57:14.640084+00:00
-- url     : https://prove2.me/submissions/41f4d1c0-bc82-46b3-ad5e-9cf7b821d38e

import Mathlib
import Definitions.hex_e8.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NefFibOfIsNef
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_28.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqOfSpecializesOfFinite
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.WeightThresholdDefs GlobalTheory.ArInt GlobalTheory.Mean4
noncomputable section
open GlobalTheory GlobalTheory.Mean4O
attribute [instance] ArMod.ring ArMod.int
variable {X Y : Scheme.{0}}
namespace GlobalTheory.Mean4O
theorem _root_.solution (t : X ⟶ Sp ℤ) [LocallyOfFiniteType t] {x a : X} (h : x ⤳ a)
    [CharZero (X.residueField x)] [Algebra.IsAlgebraic ℚ (X.residueField x)] : (t.residueFieldMap a).hom.Finite := by
  let := (t.residueFieldMap a).hom.toAlgebra
  have : Algebra.EssFiniteType ((Sp ℤ).residueField (t a)) (X.residueField a) :=
    RingHom.EssFiniteType.residueFieldMap (LocallyOfFiniteType.stalkMap t a)
  have : Algebra.IsAlgebraic ((Sp ℤ).residueField (t a)) (X.residueField a) := ⟨fun b => by
    obtain ⟨s, rfl⟩ := X.residue_surjective a b
    let φ := (X.presheaf.stalkSpecializes h ≫ X.residue x).hom
    obtain ⟨g, hg, hs⟩ : IsAlgebraic ℤ (φ s) :=
      (IsFractionRing.isAlgebraic_iff ℤ ℚ _).2 (Algebra.IsAlgebraic.isAlgebraic _)
    have h₁ : Polynomial.aeval (φ s) g.primPart = 0 := Polynomial.aeval_primPart_eq_zero hg hs
    have h₂ : X.residue a (Polynomial.aeval s g.primPart) = 0 := by
      refine (IsLocalRing.residue_eq_zero_iff _).2 fun hu => (hu.map φ).ne_zero ?_
      rw [← h₁]
      exact (Polynomial.aeval_algHom_apply φ.toIntAlgHom s _).symm
    refine ⟨g.primPart.map (algebraMap ℤ _), fun h0 => ?_, ?_⟩
    · obtain ⟨n, hn⟩ := (IsPrincipalIdealRing.principal
        (RingHom.ker (algebraMap ℤ ((Sp ℤ).residueField (t a))))).principal
      have hd : Polynomial.C n ∣ g.primPart := (Polynomial.C_dvd_iff_dvd_coeff _ _).2 fun i => by
        rw [← Ideal.mem_span_singleton]
        refine hn.le ?_
        rw [RingHom.mem_ker, ← Polynomial.coeff_map, h0, Polynomial.coeff_zero]
      exact ((g.isPrimitive_primPart n hd).map (algebraMap ℤ ((Sp ℤ).residueField (t a)))).ne_zero
        (hn.ge (Ideal.mem_span_singleton_self n))
    · rw [Polynomial.aeval_map_algebraMap, ← h₂]
      exact Polynomial.aeval_algHom_apply (X.residue a).hom.toIntAlgHom s _⟩
  exact Algebra.finite_of_essFiniteType_of_isAlgebraic
end GlobalTheory.Mean4O

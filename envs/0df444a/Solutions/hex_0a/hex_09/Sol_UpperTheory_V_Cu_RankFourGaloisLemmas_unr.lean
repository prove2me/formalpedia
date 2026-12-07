-- Prove2me | solution 1 for UpperTheory.V.Cu.RankFourGaloisLemmas.unr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:08:22.267213+00:00
-- url     : https://prove2.me/submissions/c3a7e294-7b11-472a-9bfe-56681b084eab

import Definitions.hex_5a.hex_56.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CuspidalTwists_PromodularityCaseThree
import Definitions.hex_71.hex_a7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_CompactIntegralFields_MkTower
import Definitions.hex_52.hex_6f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_ExistsStrictHenselianAbsolutelyClosedLocalRing
import Definitions.hex_ce.hex_70.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_DirichletGroupPowers_RedOne
import Definitions.hex_f0.hex_bb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_DirichletGroupPowers_DirGPowOne
import Definitions.hex_00.hex_ca.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_DirichletGroupPowers_EltTwo
import Definitions.hex_a9.hex_6d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_DirichletGroupPowers_EltOdd
import Definitions.hex_89.hex_3a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_FrobeniusFields_QuadEx
import Definitions.hex_65.hex_b8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_FrobeniusFields_FixAb
import Definitions.hex_4f.hex_be.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_FrobeniusFields_FixInf
import Definitions.hex_ea.hex_07.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_SplittingFieldIsoQuadratic
import Definitions.hex_21.hex_11.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_ClassFieldRamification_ExistsQuadraticGaussSum
import Definitions.hex_cc.hex_c8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CyclotomicInertiaSpan_OnePrimeOfTop
import Definitions.hex_6b.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_NearSplit
import Definitions.hex_82.hex_09.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_ClsFacts
import Definitions.hex_a7.hex_8e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_ClsOnto
import Definitions.hex_86.hex_64.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_RootVal
import Definitions.hex_43.hex_39.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_BchiFacts
import Definitions.hex_bd.hex_6a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_HostOdd
import Definitions.hex_ec.hex_7a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_CompIne
import Definitions.hex_95.hex_e3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PrimitiveFrobeniusFixed_PlaceBasic
import Definitions.hex_29.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_DirichletGroupPowers_ClsIndep
import Definitions.hex_b6.hex_88.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_DirichletGroupPowers_ImgRoots
import Definitions.hex_d8.hex_47.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_UpperTriangularPlaces_BigOm
import Definitions.hex_d1.hex_6e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CuspidalTwists_ComplexConjugationsConjugateCaseThree
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_28.hex_c3.Thm_GlobalTheory_AdelicU_ModerateGrowth_mul_right
import Theorems.hex_b7.hex_b6.Thm_GlobalTheory_IndefiniteRowSideFullHecke_IsotypicSignedParameters_IsFdegPar_pos
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_9f.hex_e8.Thm_UpperTheory_V_Chr_clsFacts
import Theorems.hex_05.hex_86.Thm_UpperTheory_V_HV_omT
import Theorems.hex_64.hex_d5.Thm_UpperTheory_V_ML_placeBasic
import Theorems.hex_ce.hex_3d.Thm_UpperTheory_V_pK_pOne_prime_conditions

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal IsLocalRing Polynomial UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws
noncomputable section SlopeTestRemainingChoices
variable {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {l : ℕ} [Fact l.Prime] {c : Coef l}
end SlopeTestRemainingChoices
private theorem dirichlet_galois_char_unramified {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {O : Type} [CommRing O] {N : ℕ} [NeZero N]
    (χ : DirichletCharacter O N) {A : ValuationSubring Ω} {v : ℕ} (hA : A.valuation (v : Ω) < 1) (hN : v.Coprime N)
    {g : G ℚ Ω} (hg : g ∈ Ine (F := ℚ) A) : UpperTheory.V.Chr.dirG ℚ Ω χ g = 1 := by
  have h1 : ¬ A.valuation (N : Ω) < 1 := (UpperTheory.V.ML.placeBasic Ω).2.2.2.1 A v N hN hA
  rw [UpperTheory.V.Chr.dirG, MonoidHom.comp_apply, MonoidHom.mem_ker.1 ((UpperTheory.V.Chr.clsFacts ℚ Ω N).2.2.2.2 A h1 hg), map_one]
end

set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal IsLocalRing Polynomial UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws
namespace UpperTheory.V.Cu.RankFourGaloisLemmas
theorem _root_.solution :
    ∀ {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {l : ℕ} [Fact l.Prime] {c : Coef l} (D : Raw Ω c), Ctx3 D →
      ∃ B : ℕ, ∀ q : ℕ, q.Prime → B < q → ∀ A : ValuationSubring Ω, A.valuation (q : Ω) < 1 → ∀ g ∈ Ine (F := ℚ) A,
        D.ξ g = 1 ∧ D.ψ g = 1 ∧ D.om g = 1 := by
  rintro Ω _ _ _ l hl c D ⟨hG, h, t, e, ψ, hB, he0, het, hX, ⟨c1, c2, c3, c4⟩, he, hψ, hS, _, ξ', ξ₀, -, -, -, hξ⟩
  have hlp : l.Prime := hl.out
  obtain ⟨-, ⟨p1, -, -⟩, -⟩ := UpperTheory.V.pK_pOne_prime_conditions h.chi
  have hom : IsOmT c D.om := ⟨hG.om_pow, fun g => (Ideal.Quotient.eq).1 (hG.om_bar g)⟩
  obtain ⟨-, -, -, -, -, o6, -, -⟩ := (omT Ω l c).2 D.om hom
  have hpos : 0 < h.N * l * UpperTheory.V.pOne h.chi * 2 :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne h.N)) hlp.pos) p1.pos) two_pos
  refine ⟨h.N * l * UpperTheory.V.pOne h.chi * 2, fun q hq hBq A hA g hg => ?_⟩
  have key : ∀ x : ℕ, x ∣ h.N * l * UpperTheory.V.pOne h.chi * 2 → q.Coprime x := fun x hx =>
    (Nat.Prime.coprime_iff_not_dvd hq).2 fun hd => absurd (Nat.le_of_dvd hpos (hd.trans hx)) (by omega)
  have kN : q.Coprime h.N := key _ (((dvd_mul_right _ _).mul_right _).mul_right _)
  have kl : q.Coprime l := key _ (((dvd_mul_left _ _).mul_right _).mul_right _)
  have kp : q.Coprime (UpperTheory.V.pOne h.chi) := key _ ((dvd_mul_left _ _).mul_right _)
  have k2 : q.Coprime 2 := key _ (dvd_mul_left _ _)
  refine ⟨?_, ?_, ?_⟩
  · rw [hξ, MonoidHom.mul_apply, dirichlet_galois_char_unramified ξ₀ hA kp hg, dirichlet_galois_char_unramified ξ' hA (k2.pow_right _) hg, mul_one]
  · rw [hψ]
    exact dirichlet_galois_char_unramified ψ hA kN hg
  · exact o6 A ((UpperTheory.V.ML.placeBasic Ω).2.2.2.1 A q l kl hA) hg
end UpperTheory.V.Cu.RankFourGaloisLemmas

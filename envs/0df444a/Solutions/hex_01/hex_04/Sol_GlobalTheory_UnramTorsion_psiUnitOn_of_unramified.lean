-- Prove2me | solution 1 for GlobalTheory.UnramTorsion.psiUnitOn_of_unramified
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T06:03:19.685199+00:00
-- url     : https://prove2.me/submissions/6c40223a-9685-4672-aa13-2451a38020d9

import Mathlib
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_ea.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_RegVert
import Definitions.hex_63.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RelationsAreFunctions
import Definitions.hex_0e.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPowEqOfBaseChange
import Definitions.hex_33.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueFactorOfIsAlgClosed
import Definitions.hex_93.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_BiextensionSecondLawCommutativityValue
import Definitions.hex_57.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PsiUnitOnOfFixedOverUnramifiedExtension
import Theorems.hex_8b.hex_9d.Thm_GlobalTheory_UnramTorsion_psiUnitOn_near
import Theorems.hex_56.hex_94.Thm_GlobalTheory_UnramTorsion_level_step
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_4a.hex_4a.Thm_ReciprocityTheory_ChartRestriction_G_T0_regVert_valuationRing


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.UnramTorsion
open IsLocalRing GlobalTheory.TorusExt GlobalTheory.BXOf
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {F : Type} [Field F] [Algebra (FractionRing R) F]
attribute [local instance] gtGroup
namespace GlobalTheory.UnramTorsion
theorem _root_.solution : Laws → Laws2 → ∀ (R : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R] [CharZero R] (D : DegPre R), D.TauBimult → D.PsiEven → ∀ (P : PrimeSpectrum R), P.asIdeal.height = 1 → ∀ (n : ℕ), 2 ≤ n → (∀ (j : ℕ), ∃ (T' : Subring (AlgebraicClosure (FractionRing R))) (_ : IsDiscreteValuationRing T') (f : Localization.AtPrime P.asIdeal →+* T'), (∀ r : R, (f (algebraMap R _ r) : AlgebraicClosure (FractionRing R)) = algebraMap (FractionRing R) _ (algebraMap R _ r)) ∧ (∀ π, Irreducible π → Irreducible (f π)) ∧ ∀ (σ : AlgebraicClosure (FractionRing R) ≃+* AlgebraicClosure (FractionRing R)), (∀ x ∈ T', σ x = x) → ∀ p q : QkPt D (AlgebraicClosure (FractionRing R)) (n ^ j), QkExt σ.toRingHom p q → QkPt.Equiv D _ p q) → ∀ y, ∃ V : (Sp R).Opens, P ∈ V ∧ PsiUnitOn D y V := by
  intro hL _ R _ _ _ _ _ D hB hE P hP n hn H y
  choose J₀ h₀ using fun x : D.P.A.left => exists_chart D.P.isLB x
  have := ReciprocityTheory.ChartRestriction.G.T0.regVert_valuationRing P.asIdeal hP
  have hP0 : P.asIdeal ≠ ⊥ := fun e => by rw [e, Ideal.height_bot] at hP; exact zero_ne_one hP
  have : IsDiscreteValuationRing (Localization.AtPrime P.asIdeal) :=
    ((IsDiscreteValuationRing.TFAE (Localization.AtPrime P.asIdeal)
      (IsLocalization.AtPrime.not_isField R hP0 _)).out 0 1).2 this
  have : IsFractionRing (Localization.AtPrime P.asIdeal) (FractionRing R) :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization P.asIdeal.primeCompl _ _
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (Localization.AtPrime P.asIdeal)
  choose m u hu using fun χ => IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible hπ
    (psiLoc D χ (J₀ ((D.c χ).left P))).ne_zero
  have key : ∀ j : ℕ, (∀ y χ, ((n ^ j : ℕ) : ℤ) ∣ m (y + χ) - m y - m χ) ∧ ∀ χ, m (-χ) = m χ := fun j => by
    obtain ⟨T, _, f, hf, hi, hfix⟩ := H j
    have hf' : T.subtype.comp f = (algebraMap (FractionRing R) (AlgebraicClosure (FractionRing R))).comp
        (algebraMap (Localization.AtPrime P.asIdeal) (FractionRing R)) :=
      IsLocalization.ringHom_ext P.asIdeal.primeCompl (RingHom.ext fun r => (hf r).trans
        (congrArg _ (IsScalarTower.algebraMap_apply R (Localization.AtPrime P.asIdeal) (FractionRing R) r)))
    have hf'' : ∀ x, (f x : AlgebraicClosure (FractionRing R)) =
        algebraMap (FractionRing R) _ (algebraMap _ (FractionRing R) x) := RingHom.congr_fun hf'
    refine level_step hL.mulN hB hE P J₀ h₀ (n ^ j) (pow_ne_zero _ (by omega)) T (f.comp (algebraMap R _)) hf
      (fun r => ?_) (f π) (hi π hπ) m (fun χ => ⟨Units.map f.toMonoidHom (u χ), ?_⟩) hfix
    · rw [← IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime P.asIdeal) P.asIdeal r]
      refine ⟨fun h e => ?_, fun h e => h (e.map f)⟩
      rw [hπ.maximalIdeal_eq, Ideal.mem_span_singleton] at h
      exact (hi π hπ).not_isUnit (isUnit_of_dvd_unit (map_dvd f h) e)
    · rw [hu, Units.smul_def, Algebra.smul_def, map_mul, map_zpow₀, ← hf'', ← hf'']
      rfl
  have add : ∀ y χ, m (y + χ) = m y + m χ := fun y χ => by
    have : m (y + χ) - m y - m χ = 0 := by
      refine Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ((key (m (y + χ) - m y - m χ).natAbs).1 y χ) ?_
      rw [Int.natAbs_natCast]
      exact Nat.lt_pow_self (by omega)
    omega
  have m0 : m y = 0 := by
    have a := add 0 0
    have b := add y (-y)
    rw [add_zero] at a
    rw [add_neg_cancel, (key 0).2] at b
    omega
  have e := hu y
  rw [m0, zpow_zero, Units.smul_def, Algebra.smul_def, _root_.mul_one] at e
  obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.surj P.asIdeal.primeCompl (u y : Localization.AtPrime P.asIdeal)
  refine psiUnitOn_near y P _ (h₀ _) r s ?_ s.2 ?_
  · exact (IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime P.asIdeal) P.asIdeal r).1
      (hrs ▸ (u y).isUnit.mul (IsLocalization.map_units _ s))
  · rw [e, IsScalarTower.algebraMap_apply R (Localization.AtPrime P.asIdeal) (FractionRing R),
      IsScalarTower.algebraMap_apply R (Localization.AtPrime P.asIdeal) (FractionRing R) r, ← map_mul]
    exact congrArg _ hrs
end GlobalTheory.UnramTorsion

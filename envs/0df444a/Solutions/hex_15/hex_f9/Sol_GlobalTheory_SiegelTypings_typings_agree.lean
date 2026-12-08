-- Prove2me | solution 1 for GlobalTheory.SiegelTypings.typings_agree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T02:43:17.623383+00:00
-- url     : https://prove2.me/submissions/2574ea9b-c78d-45d2-a36f-df90fd47e384

import Mathlib
import Definitions.hex_67.hex_de.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Clauses
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_6d.hex_2e.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_SiegelFamilyZetaUnit
import Definitions.hex_c1.hex_95.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelObjectPullbackExistsAndPrincipal
import Definitions.hex_f5.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelPullbackIdCompCancel
import Definitions.hex_14.hex_96.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsSharpAndPrim
import Definitions.hex_1e.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_GeneratorExtendsFromGenericFibreValuationRing
import Definitions.hex_e3.hex_99.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ImportsBis
import Definitions.hex_21.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CardTorsionAbelianVariety
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_e5.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ForallGeometricallyIntegralOfSmoothOfGeometrical
import Definitions.hex_b4.hex_32.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueWeilIs
import Definitions.hex_af.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsCommVOfLe
import Definitions.hex_90.hex_42.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsAlternatingSkewNatural
import Definitions.hex_29.hex_29.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsSymplecticOfTranslFixed
import Theorems.hex_b9.hex_3e.Thm_GlobalTheory_SiegelTypings_siegPB_iff
import Theorems.hex_2b.hex_5a.Thm_GlobalTheory_SiegelTypings_principal_iff
import Theorems.hex_76.hex_ce.Thm_GlobalTheory_SiegelTypings_isLevel_lvOf
import Theorems.hex_d6.hex_0e.Thm_GlobalTheory_SiegelTypings_isSymmetricPair
import Theorems.hex_8e.hex_f5.Thm_GlobalTheory_SiegelTypings_lvOf_ofTriple
import Theorems.hex_f8.hex_36.Thm_GlobalTheory_SiegelTypings_translFixed_of_ample
import Theorems.hex_a4.hex_db.Thm_GlobalTheory_SiegelTypings_isSymplectic_of_translFixed
import Theorems.hex_0b.hex_6a.Thm_GlobalTheory_SiegelTypings_principal_iff_along
import Theorems.hex_e7.hex_a2.Thm_GlobalTheory_SiegelTypings_unram_iff
import Theorems.hex_19.hex_c0.Thm_GlobalTheory_SiegelTypings_isUnitBall_intRing
import Theorems.hex_54.hex_bb.Thm_GlobalTheory_SiegelTypings_exists_ringEquiv
import Theorems.hex_07.hex_8f.Thm_GlobalTheory_SiegelTypings_points_iff
import Theorems.hex_e7.hex_1c.Thm_GlobalTheory_SiegelTypings_isSiegelFamily_iff
import Theorems.hex_db.hex_be.Thm_GlobalTheory_SiegelTypings_existence_iff
import Theorems.hex_51.hex_44.Thm_GlobalTheory_AbLaw_CechOne_IsCocycle_diag
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelFamilyZetaUnit GlobalTheory.CechPic GlobalTheory.MatrixBundle GlobalTheory.SiegelPull GlobalTheory.SiegelPullComp GlobalTheory.EighthPower GlobalTheory.ZM
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.SiegelTypings
variable {h p M : ℕ}
namespace GlobalTheory.SiegelTypings
theorem _root_.solution :
    (∀ p M : ℕ, p.Prime → ZP p M = cycloLocal p M) ∧
    (∀ (C : Type) [NormedField C] [IsUltrametricDist C], IsUnitBall (intRing C) C ∧
      ∀ (O : Type) [CommRing O] [Algebra O C], IsUnitBall O C →
        ∃ e : O ≃+* intRing C, (intRing C).subtype.comp (e : O →+* intRing C) = algebraMap O C) ∧
    (∀ (h M : ℕ) (a b : Fin h ⊕ Fin h → ℤ), stdForm (red M a) (red M b) = (omegaStd a b : ZMod M)) ∧
    (∀ (h M : ℕ) (B : Type) [CommRing B] (ζ : Bˣ) (S : Scheme.{0}) (s : S ⟶ Sp B), 2 ≤ M → ζ ^ M = 1 →
      IsUnit (M : B) →
      (∀ o : SiegPre h M (ζ : B) s, (∀ a, lvOf o (red M a) = o.lev a) ∧ IsSymmetricPair h o.A o.P ∧
        IsLevel o.A (lvOf o) ∧ (Out.RelAmple o.A o.diag → IsSymplectic ζ s o.A o.P (lvOf o)) ∧
        (o.Principal ↔ IsPrincipal o.A o.P) ∧
        (∀ (B' : Type) [CommRing B'] (ζ' : B') (S' : Scheme.{0}) (s' : S' ⟶ Sp B') (o' : SiegPre h M ζ' s')
          (t : S' ⟶ S), (SiegPB o' o t ↔ IsPullbackTriple o'.A o'.P (lvOf o') o.A o.P (lvOf o) t) ∧
          (SiegPB o' o t → (o'.Principal ↔ IsPrincipalAlong o.A o.P t))) ∧
        (∀ p : ℕ, p ≠ 0 → (PointsObj p o ↔ PointsTriple p ζ s o.A o.P (lvOf o))) ∧
        (UnramObj o ↔ UnramTriple o.A o.P (lvOf o))) ∧
      ∀ (A : Over S) [g : GrpObj A] (P : LB (A ⊗ A).left) (lv : Std h M → (𝟙_ (Over S) ⟶ A)),
        IsSymmetricPair h A P → IsLevel A lv → IsSymplectic ζ s A P lv →
        ∃ o : SiegPre h M (ζ : B) s, (⟨o.A, o.grp, o.P, lvOf o⟩ :
          Σ (A : Over S) (_ : GrpObj A), LB (A ⊗ A).left × (Std h M → (𝟙_ (Over S) ⟶ A))) = ⟨A, g, P, lv⟩) ∧
    (∀ (h p M : ℕ) (hp : p.Prime) (hM : 2 ≤ M), M.Coprime p → ∀ (X : Scheme.{0}) (s : X ⟶ Sp (cycloLocal p M))
      (A : Over X) [g : GrpObj A] (P : LB (A ⊗ A).left) (lv : Std h M → (𝟙_ (Over X) ⟶ A)),
      IsSiegelFamily h p (M := M) (by omega) X s A P lv ↔
        ∃ F : SiegelFamily h p M, dataOf hp F = ⟨X, s, A, g, P, lv⟩) ∧
    (N0 ↔ SiegelFamilyExists) := by
  refine ⟨fun p M hp => zp_eq_cycloLocal hp M,
    fun C _ _ => ⟨isUnitBall_intRing C, fun O _ _ H => exists_ringEquiv H (isUnitBall_intRing C)⟩,
    fun h M a b => stdForm_red a b, fun h M B _ ζ S s hM hζ hu => ⟨fun o => ⟨lvOf_red o, isSymmetricPair hM hu o,
      isLevel_lvOf o, fun ha => isSymplectic_of_translFixed (by omega) hζ hu o (translFixed_of_ample o ha),
      principal_iff o, fun B' _ ζ' S' s' o' t => ⟨siegPB_iff o' o t, principal_iff_along⟩,
      fun p hp => points_iff p hp hM hζ hu o, unram_iff o⟩, fun A g P lv h₁ h₂ h₃ => ?_⟩,
    fun h p M hp hM hc X s A _ P lv => isSiegelFamily_iff hp hM hc X s A P lv, existence_iff⟩
  exact ⟨ofTriple (by omega) hζ A P lv h₁ h₂ h₃, congrArg (fun l => (⟨A, g, P, l⟩ :
    Σ (A : Over S) (_ : GrpObj A), LB (A ⊗ A).left × (Std h M → (𝟙_ (Over S) ⟶ A)))) (lvOf_ofTriple _ _ _ _ _ _ _ _)⟩
end GlobalTheory.SiegelTypings

-- Prove2me | solution 1 for GlobalTheory.KeyGalDesc.exists_descent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T11:08:34.706961+00:00
-- url     : https://prove2.me/submissions/fc80359f-8a96-4739-8063-11f332ea74d0

import Mathlib
import Definitions.hex_21.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_KaRuleK
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_46.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_IsPluriharmonicSiegel
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_ba.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KeyPBId
import Definitions.hex_7e.hex_68.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_StalkOfAppLEEq
import Definitions.hex_41.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_DualNumberRingHomExt
import Definitions.hex_ee.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyPBRing
import Definitions.hex_09.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_LieCombBaseChange
import Definitions.hex_6b.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyPBPair
import Theorems.hex_51.hex_0e.Thm_GlobalTheory_KeyGalDesc_g_eq
import Theorems.hex_63.hex_ad.Thm_GlobalTheory_KeyCancel_keyPB_cancel
import Theorems.hex_ae.hex_31.Thm_GlobalTheory_KeyPow_exists_keyPB_ring
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_b3.hex_85.Thm_GlobalTheory_SqZero_IsAway_swap
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.KeyGalDesc
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.KeyPow GlobalTheory.KeyKa
namespace GlobalTheory.KeyGalDesc
theorem _root_.solution (g : ℕ) (ka : ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K], KeyIn K → Kˣ)
    (hF : ∀ (K K' : Type) [Field K] [CharZero K] [IsAlgClosed K] [Field K'] [CharZero K'] [IsAlgClosed K'] (f : K →+* K')
      (x : KeyIn K) (x' : KeyIn K'), x.P.g = g → KeyPB x' x f → (ka K' x' : K') = f (ka K x))
    (K : Type) [Field K] [CharZero K] (x : KeyIn K) :
    ∃ y : Kˣ, x.P.g = g → ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (f : K →+* L) (xL : KeyIn L),
      KeyPB xL x f → (ka L xL : L) = f y := by
  classical
  by_cases hx : x.P.g = g
  swap
  · exact ⟨1, fun h => absurd h hx⟩
  have : CharZero (AlgebraicClosure K) :=
    charZero_of_injective_algebraMap (algebraMap K (AlgebraicClosure K)).injective
  obtain ⟨xb, hxb⟩ := exists_keyPB_ring x (algebraMap K (AlgebraicClosure K))
  have hgb : xb.P.g = g := (g_eq hxb).trans hx

  have key : ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (e : AlgebraicClosure K →+* L) (xL : KeyIn L),
      KeyPB xL x (e.comp (algebraMap K (AlgebraicClosure K))) →
        (ka L xL : L) = e (ka (AlgebraicClosure K) xb) := by
    intro L _ _ _ e xL hL
    exact hF _ _ e xb xL hgb (GlobalTheory.KeyCancel.keyPB_cancel _ _ _ x xb xL _ e hxb hL)

  have hfix : ∀ σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K,
      σ (ka (AlgebraicClosure K) xb : AlgebraicClosure K) = ka (AlgebraicClosure K) xb := by
    intro σ
    have hc : ((σ.symm : AlgebraicClosure K →ₐ[K] AlgebraicClosure K) : AlgebraicClosure K →+* AlgebraicClosure K).comp
        (algebraMap K (AlgebraicClosure K)) = algebraMap K (AlgebraicClosure K) := by
      ext a
      simp
    have h2 := key _ ((σ.symm : AlgebraicClosure K →ₐ[K] AlgebraicClosure K) : AlgebraicClosure K →+* AlgebraicClosure K)
      xb (by rw [hc]; exact hxb)
    have h3 := congrArg σ h2
    simpa using h3
  obtain ⟨y₀, hy₀⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K)
    (ka (AlgebraicClosure K) xb : AlgebraicClosure K)).mpr hfix
  have h0 : y₀ ≠ 0 := by
    rintro rfl
    simp only [map_zero] at hy₀
    exact (ka (AlgebraicClosure K) xb).ne_zero hy₀.symm
  refine ⟨Units.mk0 y₀ h0, fun _ L _ _ _ f xL hL => ?_⟩
  let _ : Algebra K L := f.toAlgebra
  let e : AlgebraicClosure K →ₐ[K] L := IsAlgClosed.lift
  have hc : (e : AlgebraicClosure K →+* L).comp (algebraMap K (AlgebraicClosure K)) = f := by
    ext a
    show e (algebraMap K _ a) = f a
    rw [e.commutes]
    rfl
  have h1 := key L (e : AlgebraicClosure K →+* L) xL (by rw [hc]; exact hL)
  rw [h1, ← hy₀, Units.val_mk0]
  show e (algebraMap K _ y₀) = f y₀
  rw [e.commutes]
  rfl
end GlobalTheory.KeyGalDesc

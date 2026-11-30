-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HtPull.exists_linear_snd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:34:33.425282+00:00
-- url     : https://prove2.me/submissions/6fc161a0-93e7-4724-b8f2-a6b99dd9fbd3

import Mathlib
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_a5.hex_7b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GenWeil
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_03.hex_1c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHTFormOver
import Definitions.hex_b2.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsVBOneOfChartGenerators
import Definitions.hex_9f.hex_63.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeDominantCompat
import Definitions.hex_08.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TangentSectionAdditiveStatement
import Definitions.hex_9e.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DualMapSnd
import Definitions.hex_f9.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DualNumberSectionDerivation
import Theorems.hex_dd.hex_2a.Thm_GlobalTheory_CompanionTheory_Ar_HtPull_secVal_congr
import Theorems.hex_4b.hex_22.Thm_GlobalTheory_CompanionTheory_Ar_HtPull_epsMul_snd
import Theorems.hex_7e.hex_bc.Thm_GlobalTheory_CompanionTheory_Ar_HtPull_pt_zero
import Theorems.hex_2e.hex_38.Thm_GlobalTheory_CompanionTheory_Ar_HtPull_one_snd
import Theorems.hex_cd.hex_03.Thm_GlobalTheory_CompanionTheory_Ar_HtPull_secring
import Theorems.hex_4e.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_Extends_add
import Theorems.hex_92.hex_8d.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_Extends_smul
import Theorems.hex_05.hex_4b.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_ValAt_add
import Theorems.hex_84.hex_93.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_ValAt_smul
import Theorems.hex_2d.hex_6e.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_pt_zero
import Theorems.hex_c2.hex_20.Thm_GlobalTheory_T_tangent_section_additive


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HtPull
namespace GlobalTheory.CompanionTheory.Ar.HtPull
theorem _root_.solution : ∀ (S : Scheme.{0}) (G : Over S) [GrpObj G] (C : Type) [CommRing C] (y : Sp C ⟶ S) (L : Type) [AddCommGroup L] [Module C L] (M : LieModel G y L) (W : G.left.Opens) (h : ∀ l, ⊤ ≤ (M.pt l).left ⁻¹ᵁ W) (s : Γ(G.left, W)), ∃ D : L →ₗ[C] C, ∀ l, D l = (secVal (B := DualNumber C) (M.pt l).left W (h l) s).snd := by
  intro S G _ C _ y L _ _ M W h s
  have p0 := pt_zero M
  have h1 : ⊤ ≤ (1 : GlobalTheory.CompanionTheory.Ar.epsAt y ⟶ G).left ⁻¹ᵁ W := p0 ▸ h 0
  have h0 : ⊤ ≤ (1 : Over.mk y ⟶ G).left ⁻¹ᵁ W := by
    intro z _
    have t : spMap (TrivSqZeroExt.fstHom C C C).toRingHom ≫ (M.pt 0).left = (1 : Over.mk y ⟶ G).left := M.tan 0
    show (1 : Over.mk y ⟶ G).left z ∈ W
    rw [← t]
    exact h 0 (show spMap (TrivSqZeroExt.fstHom C C C).toRingHom z ∈ (⊤ : Scheme.Opens _) from trivial)
  refine ⟨{ toFun := fun l => (secVal (B := DualNumber C) (M.pt l).left W (h l) s).snd, map_add' := ?_, map_smul' := ?_ },
    fun l => rfl⟩
  · intro l l'
    have e : (M.pt (l + l')).left = (M.pt l * M.pt l').left := by rw [M.add]
    have hvw : ⊤ ≤ (M.pt l * M.pt l').left ⁻¹ᵁ W := e ▸ h (l + l')
    have key := GlobalTheory.T.tangent_section_additive S G C y (M.pt l) (M.pt l') (M.tan l) (M.tan l') W (h l) (h l') hvw h1 s
    have key' := congrArg (fun t => (Scheme.ΓSpecIso (CommRingCat.of (DualNumber C))).hom.hom t) key
    simp only [map_add] at key'
    have key'' : secVal (B := DualNumber C) (M.pt l * M.pt l').left W hvw s +
        secVal (B := DualNumber C) (1 : GlobalTheory.CompanionTheory.Ar.epsAt y ⟶ G).left W h1 s =
        secVal (B := DualNumber C) (M.pt l).left W (h l) s + secVal (B := DualNumber C) (M.pt l').left W (h l') s := key'
    have key3 := congrArg TrivSqZeroExt.snd key''
    rw [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_add, one_snd G y W h0 h1 s, add_zero] at key3
    show (secVal (B := DualNumber C) (M.pt (l + l')).left W (h (l + l')) s).snd = _
    rw [secVal_congr e W (h (l + l')) hvw s]
    exact key3
  · intro c l
    have e := M.smul c l
    have h2 : ⊤ ≤ (spMap (GlobalTheory.CompanionTheory.Ar.epsMul c) ≫ (M.pt l).left) ⁻¹ᵁ W := e ▸ h (c • l)
    show (secVal (B := DualNumber C) (M.pt (c • l)).left W (h (c • l)) s).snd = c • _
    rw [secVal_congr e W (h (c • l)) h2 s, secring _ _ _ G.left _ W (h l) h2 s, epsMul_snd]
    rfl
end GlobalTheory.CompanionTheory.Ar.HtPull

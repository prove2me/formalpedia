-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HtLink.exists_dualBC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T18:33:41.435824+00:00
-- url     : https://prove2.me/submissions/b462f10a-e13b-4e2e-aa1c-be26e48e0c7f

import Mathlib
import Definitions.hex_51.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StalkLoc
import Definitions.hex_ec.hex_52.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatLie
import Definitions.hex_22.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelExistsUniqueSemilinearStatement
import Definitions.hex_a1.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsDualBC
import Theorems.hex_32.hex_79.Thm_GlobalTheory_CompanionTheory_HtLink_clear_denom
import Theorems.hex_65.hex_ab.Thm_GlobalTheory_CompanionTheory_Ar_HTChart_dual_comp
import Theorems.hex_12.hex_e9.Thm_GlobalTheory_CompanionTheory_Ar_HTChart_snd_epsMul
import Theorems.hex_0f.hex_77.Thm_GlobalTheory_finitePartMap_id
import Theorems.hex_a9.hex_03.Thm_GroundTheory_PAdicHodge_FiniteFlatGroupScheme_Hom_mapPoints_apply
import Theorems.hex_cb.hex_bd.Thm_GroundTheory_PAdicHodge_FiniteFlatGroupScheme_Hom_mapPoints_id
import Theorems.hex_01.hex_30.Thm_GroundTheory_PAdicHodge_FiniteFlatGroupScheme_pointsFunctor_obj
import Theorems.hex_2e.hex_6b.Thm_P2M_GlobalTheory_finitePartOver__left_d5a1e4157cb7
import Theorems.hex_b6.hex_8b.Thm_PositivityTheory_HtPt_Htat_QuotientDualMap_snd_epsMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.finitePartMap_id
attribute [local simp] GroundTheory.PAdicHodge.FiniteFlatGroupScheme.Hom.mapPoints_apply
attribute [local simp] GroundTheory.PAdicHodge.FiniteFlatGroupScheme.Hom.mapPoints_id
attribute [local simp] GroundTheory.PAdicHodge.FiniteFlatGroupScheme.pointsFunctor_obj
attribute [local simp] P2M_GlobalTheory_finitePartOver__left_d5a1e4157cb7



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HtLink
open PositivityTheory.HtPt.Htat
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open GlobalTheory.CompanionTheory.Ar.BT hiding genPt
open GlobalTheory.CompanionTheory.Ar.HTTie
open GlobalTheory.CompanionTheory.Ar.HTChart (dual_comp snd_epsMul)
variable {A Ω : Type} [CommRing A] [Field Ω] [Algebra A Ω] {L₀ : Type} [AddCommGroup L₀] [Module A L₀]
variable {Li : Type} [AddCommGroup Li] [Module Ω Li] [Module A Li] [IsScalarTower A Ω Li]
namespace GlobalTheory.CompanionTheory.HtLink
theorem _root_.solution [IsDomain A] [IsFractionRing A Ω] [Module.Finite A L₀] (j₀ : L₀ →ₗ[A] Li)
    (hj₀ : IsBaseChange Ω j₀) :
    ∃ j : Module.Dual A L₀ →ₗ[A] Module.Dual Ω Li, IsBaseChange Ω j ∧
      ∀ w b, j w (j₀ b) = algebraMap A Ω (w b) := by
  have hinj := IsFractionRing.injective A Ω
  let J : Module.Dual A L₀ → Module.Dual Ω Li := fun w => hj₀.lift (Algebra.linearMap A Ω ∘ₗ w)
  have hJ : ∀ w b, J w (j₀ b) = algebraMap A Ω (w b) := fun w b => hj₀.lift_eq _ b
  have hext : ∀ w w' : Module.Dual Ω Li, (∀ b, w (j₀ b) = w' (j₀ b)) → w = w' := fun w w' h => hj₀.algHom_ext _ _ h
  have hsm : ∀ (a : A) (w : Module.Dual Ω Li) e, (a • w) e = algebraMap A Ω a * w e := fun a w e => by
    rw [← algebraMap_smul Ω a w]; rfl
  let j : Module.Dual A L₀ →ₗ[A] Module.Dual Ω Li :=
    { toFun := J
      map_add' := fun w w' => hext _ _ fun b => by simp [hJ]
      map_smul' := fun a w => hext _ _ fun b => by simp [hJ, hsm] }
  refine ⟨j, (isLocalizedModule_iff_isBaseChange (nonZeroDivisors A) Ω j).1 ⟨fun s => ?_, fun w => ?_, ?_⟩, hJ⟩
  · have hs : algebraMap A Ω s ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors s.2
    rw [Module.End.isUnit_iff]
    refine ⟨fun w w' h => ?_, fun w => ⟨(algebraMap A Ω s)⁻¹ • w, ?_⟩⟩
    · have h' : (s : A) • w = (s : A) • w' := h
      rw [← algebraMap_smul Ω, ← algebraMap_smul Ω (s : A) w'] at h'
      exact smul_right_injective _ hs h'
    · show (s : A) • ((algebraMap A Ω s)⁻¹ • w) = w
      rw [← algebraMap_smul Ω, smul_smul, mul_inv_cancel₀ hs, one_smul]
  · obtain ⟨u, w₀, h1, -, h3⟩ := clear_denom hinj ⊤ (fun b _ => by
      obtain ⟨a, u, hu, rfl⟩ := IsFractionRing.div_surjective (A := A) b
      have := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (K := Ω) hu
      exact ⟨u, a, this, trivial, by field_simp⟩) ((w.restrictScalars A) ∘ₗ j₀) (fun _ => trivial)
    refine ⟨⟨w₀, ⟨u, mem_nonZeroDivisors_of_ne_zero fun h => h1 (by rw [h, map_zero])⟩⟩, hext _ _ fun b => ?_⟩
    show ((u : A) • w) (j₀ b) = J w₀ (j₀ b)
    rw [hsm, hJ, h3]; rfl
  · intro w w' h
    refine ⟨1, ?_⟩
    have : w = w' := LinearMap.ext fun b => hinj (by rw [← hJ, ← hJ]; exact LinearMap.congr_fun h _)
    rw [this]
end GlobalTheory.CompanionTheory.HtLink

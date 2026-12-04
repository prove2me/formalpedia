-- Prove2me | solution 1 for PositivityTheory.ThKEst.CuspR.line_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:51:09.092076+00:00
-- url     : https://prove2.me/submissions/9f215c68-5f5b-429b-a0df-d717339d9c6d

import Definitions.hex_1b.hex_47.Def_Development_WeilBound_ThetaLifts_FrameEstimates_TowerRallisLemma
import Definitions.hex_85.hex_45.Def_Development_WeilBound_ThetaLifts_FrameEstimates_LatMeas
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_8a.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonarchimedeanGroupOfIsCompactIsOpen
import Definitions.hex_eb.hex_b5.Def_Development_WeilBound_ThetaLifts_FrameEstimates_CuspRapidOf
import Theorems.hex_18.hex_4d.Thm_PositivityTheory_ThKEst_CuspR_at_of_projFin
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_ff.hex_1a.Thm_GlobalTheory_AdelicU_IsModerate_smul
import Theorems.hex_5a.hex_08.Thm_GlobalTheory_AdelicU_IsRestrictedProd_smul
import Theorems.hex_f7.hex_ab.Thm_GlobalTheory_AdelicU_continuous_embArch
import Theorems.hex_ea.hex_2c.Thm_GlobalTheory_Grow_IsQuotIntL1_smul
import Theorems.hex_af.hex_f2.Thm_GlobalTheory_Grow_RapidDec_smul
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_60.hex_67.Thm_GlobalTheory_OpTrace_IsHilbertSchmidt_smul
import Theorems.hex_8b.hex_4f.Thm_GlobalTheory_OpTrace_IsTraceClass_smul
import Theorems.hex_68.hex_12.Thm_GlobalTheory_Orb_HasOrbInt_smul
import Theorems.hex_f1.hex_27.Thm_GlobalTheory_Orb_IsQuotMeasure_smul_left
import Theorems.hex_2f.hex_78.Thm_GlobalTheory_Orb_IsQuotMeasure_smul_right
import Theorems.hex_d7.hex_7b.Thm_GlobalTheory_Orb_isEmbedding_archMat
import Theorems.hex_7a.hex_50.Thm_GlobalTheory_RestrMeas_IsCylProd_smul
import Theorems.hex_6b.hex_8a.Thm_GlobalTheory_RestrMeas_IsHaarProd_smul
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_1c.hex_61.Thm_UpperTheory_MU_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKEst
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.SiegelSet GlobalTheory.Orb Matrix
open Formalism.UG (cT)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {n r : ℕ} {J : Matrix (Fin n) (Fin n) E}
open PositivityTheory.ThKEst.CuspR
open LatticeQuotientMeasure
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
namespace PositivityTheory.ThKEst.CuspR
theorem _root_.solution (h : IsCMExt F E σ) {γ : ℝ → GAd σ J} (hγ : IsRealLine σ J γ) :
    ∃ δ ∈ lines (HR (AF F) σ J), ∀ t, δ (Multiplicative.ofAdd t) = γ t := by
  obtain ⟨w, τ, Z, -, hZ⟩ := hγ
  choose y e1 e2 using hZ
  have hE := isEmbedding_archMat J h τ
  have hi : ∀ a b, archMat σ J τ a = archMat σ J τ b → a = b := fun a b e => hE.injective e
  have h0 : y 0 = 1 := hi _ _ (by rw [e2, zero_smul, NormedSpace.exp_zero, map_one])
  have h1 : ∀ s t, y (s + t) = y s * y t := fun s t => hi _ _ (by
    rw [map_mul, e2, e2, e2, add_smul]
    exact Matrix.exp_add_of_commute _ _ (((Commute.refl Z).smul_left s).smul_right t))
  have hc : Continuous y := hE.continuous_iff.2 (by
    have : (matCoord (archMat σ J τ) ∘ y) = fun t : ℝ => NormedSpace.exp (t • Z) := funext e2
    rw [this]
    haveI : CompleteSpace (Matrix (Fin n) (Fin n) ℂ) := FiniteDimensional.complete ℝ _
    have hz : Continuous fun t : ℝ => t • Z := continuous_id.smul continuous_const
    exact (NormedSpace.exp_continuous (𝔸 := Matrix (Fin n) (Fin n) ℂ)).comp hz)
  let δ : Multiplicative ℝ →* GAd σ J :=
    { toFun := fun t => embArch σ J w (y t.toAdd)
      map_one' := by rw [toAdd_one, h0, map_one]
      map_mul' := fun s t => by rw [toAdd_mul, h1, map_mul] }
  exact ⟨δ, ⟨(continuous_embArch σ J w).comp (hc.comp continuous_toAdd),
    fun t => at_of_projFin (projFin_embArch σ J w _)⟩, fun t => (e1 t).symm⟩
end PositivityTheory.ThKEst.CuspR

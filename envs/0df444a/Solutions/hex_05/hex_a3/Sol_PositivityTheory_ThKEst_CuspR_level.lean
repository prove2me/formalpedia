-- Prove2me | solution 1 for PositivityTheory.ThKEst.CuspR.level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T10:14:54.471861+00:00
-- url     : https://prove2.me/submissions/a9220144-4a3f-447f-9c78-6f48a005bd12

import Definitions.hex_1b.hex_47.Def_Development_WeilBound_ThetaLifts_FrameEstimates_TowerRallisLemma
import Definitions.hex_85.hex_45.Def_Development_WeilBound_ThetaLifts_FrameEstimates_LatMeas
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_8a.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonarchimedeanGroupOfIsCompactIsOpen
import Definitions.hex_eb.hex_b5.Def_Development_WeilBound_ThetaLifts_FrameEstimates_CuspRapidOf
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_9d.hex_3e.Thm_GlobalTheory_AutFunCompare_continuous_ofFin
import Theorems.hex_78.hex_20.Thm_GlobalTheory_AutFunCompare_continuous_projFin
import Theorems.hex_93.hex_9a.Thm_GlobalTheory_Doubling_nonarchimedeanGroup_GFin
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map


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
namespace PositivityTheory.ThKEst.CuspR
theorem _root_.solution (τ : ∀ w : InfinitePlace F, EmbOver E w) {f : GAd σ J → ℂ} {U : Set (GAd σ J)} (hU : U ∈ 𝓝 1)
    (hf : ∀ u ∈ U, (∀ w, (matHom _ σ J u).1.map (piInf (τ w)) = 1) → ∀ h, f (h * u) = f h) :
    ∃ U : Subgroup (GAd σ J), IsOpen (U : Set (GAd σ J)) ∧ ∀ k ∈ U, k ∈ finPts σ J → ∀ g, f (g * k) = f g := by
  haveI := GlobalTheory.Doubling.nonarchimedeanGroup_GFin σ J
  obtain ⟨V, hV⟩ := NonarchimedeanGroup.is_nonarchimedean (ofFin σ J ⁻¹' U)
    ((continuous_ofFin σ J).continuousAt.preimage_mem_nhds (by rwa [map_one]))
  refine ⟨V.1.comap (GlobalTheory.AdelicU.projFin σ J), V.isOpen.preimage (continuous_projFin σ J), fun k hk hk' => hf k ?_ fun w => ?_⟩
  · have := ofInf_projInf_mul_ofFin_projFin σ J k
    rw [mem_finPts.1 hk', map_one, one_mul] at this
    rw [← this]
    exact hV hk
  · change archMat σ J (τ w) (projArch σ J w k) = 1
    rw [← projInfArch_projInf, mem_finPts.1 hk', map_one, map_one]
end PositivityTheory.ThKEst.CuspR

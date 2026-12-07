-- Prove2me | solution 1 for PositivityTheory.ThKR.isClosed_siegelSet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:29:54.798363+00:00
-- url     : https://prove2.me/submissions/55ed24f1-2f2f-4774-8df1-ecf4ed02368e

import Definitions.hex_f8.hex_9b.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelPar
import Definitions.hex_60.hex_18.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelHaar
import Definitions.hex_d7.hex_9c.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelOfCore
import Theorems.hex_e6.hex_49.Thm_PositivityTheory_ThKR_isClosed_logCone
import Theorems.hex_a3.hex_ac.Thm_PositivityTheory_ThKR_siegelSet_eq
import Theorems.hex_a0.hex_5e.Thm_Formalism_L2_Col_IsFrameMod_sub
import Theorems.hex_b4.hex_e7.Thm_GlobalTheory_SplitHecke_IntM_sub
import Theorems.hex_6a.hex_83.Thm_PositivityTheory_ThKR_Sieg_isClosed_image_section
import Theorems.hex_cf.hex_c4.Thm_PositivityTheory_ThKR_exists_isTorus
import Theorems.hex_d7.hex_32.Thm_PositivityTheory_ThKR_exists_tau
import Theorems.hex_95.hex_52.Thm_PositivityTheory_ThKR_isClosed_minPar
import Theorems.hex_c4.hex_5d.Thm_ReciprocityTheory_L2DbarEstimates_Ck_sub
import Theorems.hex_73.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Holo_sub
import Theorems.hex_9e.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_sub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.SiegelSet GlobalTheory.Orb Matrix
open Formalism.UG (cT)
open PositivityTheory.ThKEst PositivityTheory.ThKEst.Sieg
open PositivityTheory PositivityTheory.ThKR
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n r : ℕ} {J : Matrix (Fin n) (Fin n) E} {X Y : Matrix (Fin n) (Fin r) E}
namespace PositivityTheory.ThKR
theorem _root_.solution (h : IsCMExt F E σ) (hJ : IsHermND σ J) (hW : IsWittFrame σ J X Y) {K : Subgroup (GAd σ J)}
    {Ω : Set (GAd σ J)} {c : ℝ} (hK : IsCompact (K : Set (GAd σ J))) (hΩ : IsCompact Ω) (hΩP : Ω ⊆ minParOne σ J X)
    (hc : 0 < c) : IsClosed (siegelSet σ J X Y Ω c K) := by
  obtain ⟨a, ha⟩ := exists_isTorus h hJ hW
  obtain ⟨τ, hτc, -, hτa, -, -⟩ := exists_tau h hJ hW ha
  have hP : IsClosed ((minParSub X h hJ hW : Subgroup (GAd σ J)) : Set (GAd σ J)) := isClosed_minPar h hJ hW
  have hsc : Continuous (ha.sub h hJ hW) := ha.cont.subtype_mk _
  have h1 : IsClosed (ha.sub h hJ hW '' {s : Fin r → ℝ | (fun i => Real.exp (s i)) ∈ cone r c}) :=
    PositivityTheory.ThKR.Sieg.isClosed_image_section τ hτc _ hsc hτa (isClosed_logCone c)
  have h2 : IsClosed (a '' {s : Fin r → ℝ | (fun i => Real.exp (s i)) ∈ cone r c}) := by
    have := hP.isClosedEmbedding_subtypeVal.isClosedMap _ h1
    rwa [← Set.image_comp] at this
  rw [siegelSet_eq h hJ hW ha]
  exact (h2.mul_left_of_isCompact hΩ).mul_right_of_isCompact hK
end PositivityTheory.ThKR

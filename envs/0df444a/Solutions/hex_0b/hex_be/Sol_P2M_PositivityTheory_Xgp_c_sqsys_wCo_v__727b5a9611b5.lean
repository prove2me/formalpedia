-- Prove2me | solution 1 for P2M_PositivityTheory_Xgp_c_sqsys_wCo_v__727b5a9611b5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T01:00:49.06076+00:00
-- url     : https://prove2.me/submissions/2046616f-4c84-45c2-b3d4-ed027e0180d0

import Mathlib
import Definitions.hex_49.hex_23.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverArithmeticNinth
import Definitions.hex_21.hex_64.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverTransferIdealEq
import Definitions.hex_91.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverArithmeticEighth
import Definitions.hex_1e.hex_55.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_LocalAnalyticSectionCoords
import Definitions.hex_49.hex_95.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_BlockFnFieldCompLe
import Theorems.hex_90.hex_38.Thm_GlobalTheory_CompanionTheory_Ar_PB_CPts_minorIJ_map
import Theorems.hex_b2.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovGraph_FrameExt_minorIJ_map
import Theorems.hex_71.hex_fd.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovMap_LocImg_minorIJ_map
import Theorems.hex_19.hex_f7.Thm_GlobalTheory_CompanionTheory_Ar_PB_MinorAny_minorIJ_map
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_e5.hex_19.Thm_GroundTheory_Automorphic_HermitianForm_Isometric_trans
import Theorems.hex_93.hex_5b.Thm_PositivityTheory_Xgp_W_IsPt_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.CovMap GlobalTheory.CompanionTheory.Ar.PB.CovGraph PositivityTheory.Xgp.c_algsq
noncomputable section
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.c_sqsys
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {y : (Σ k, ι k) → Φ}
  {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N j : ℕ}
variable {M : FlagModel y Ψ N j} {τ : Ψ} {a b : Fin N} {k₀ : K} {ca cb : Fin N}
namespace PositivityTheory.Xgp.c_sqsys
theorem _root_.solution (M : FlagModel y Ψ N j) (p : Ψ × Fin N) (k₀ : K) (ca cb : Fin N) :
    M.wCo p k₀ ca cb RatFunc.X ∘ v₀ k₀ =
      ptOf M ((algebraMap Φ (RatFunc Φ)).comp (algebraMap M.Ω Φ)) (flag₀ M.g) := by
  funext ⟨k, m⟩
  show algebraMap Φ (RatFunc Φ) (y ⟨k, m⟩) = _
  by_cases hk : ∀ p, M.blk p ≠ some k
  · exact (congrArg _ (M.y_base ⟨⟨k, hk⟩, m⟩)).trans
      (ptOf_base M ((algebraMap Φ (RatFunc Φ)).comp (algebraMap M.Ω Φ)) (flag₀ M.g) ⟨⟨k, hk⟩, m⟩).symm
  · push_neg at hk
    obtain ⟨p, hp⟩ := hk
    rw [ptOf_step M _ _ p k hp, M.y_step p k hp, map_sum]
    exact Finset.sum_congr rfl fun I _ => by rw [map_mul, ← CPts.minorIJ_map]; rfl
end PositivityTheory.Xgp.c_sqsys

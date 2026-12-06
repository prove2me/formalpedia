-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GodementH.absE_mul_vecHt_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:39:31.703119+00:00
-- url     : https://prove2.me/submissions/d4b00e33-fd46-4053-9478-c34e079c14d4

import Mathlib
import Definitions.hex_53.hex_b3.Def_Development_WeilBound_ThetaLifts_LatticeBasics_HypothesesE
import Definitions.hex_ef.hex_5f.Def_Development_WeilBound_ThetaLifts_LatticeBasics_UnfoldC
import Definitions.hex_e6.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EmbBar
import Definitions.hex_56.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegersBoundedEmbeddingsCountStatement
import Definitions.hex_e9.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DenominatorBoundByHeightStatement
import Definitions.hex_01.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuadraticIntegralCoefficientsBoundStatement
import Definitions.hex_c6.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SummableHeightPowOfPolynomialCountStatement
import Definitions.hex_9e.hex_03.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeftInvertibleExistsNonzeroMinorStatement
import Definitions.hex_51.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PluckerMinorsDetermineColumnSpaceStatement
import Definitions.hex_de.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinitePlaceMinorHeightBoundStatement
import Definitions.hex_40.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanMinorHeightBoundStatement
import Definitions.hex_ac.hex_24.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StandardCompactEntriesIntegralStatement
import Definitions.hex_e7.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalNormFinitePlaceBoundStatement
import Definitions.hex_9f.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalNormInfinitePlaceBoundStatement
import Definitions.hex_3f.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinSeriesConvergent
import Theorems.hex_3f.hex_ac.Thm_GlobalTheory_CompanionTheory_GodementH_compFin_inclR
import Theorems.hex_d8.hex_ad.Thm_GlobalTheory_CompanionTheory_GodementH_finite_mulSupport_locFin
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_03.hex_3d.Thm_GlobalTheory_Doubling_absE_apply
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_4d.hex_22.Thm_GlobalTheory_T_local_norm_finite_place_bound
import Theorems.hex_8d.hex_3d.Thm_GlobalTheory_T_local_norm_infinite_place_bound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl
open GlobalTheory.Doubling (absE)
open GlobalTheory.CompanionTheory.GodementH
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GodementH
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ} {Y : Spc F E n}
  {J : Type} [Fintype J]
namespace GlobalTheory.CompanionTheory.GodementH
theorem _root_.solution (hcm : IsCMExt F E σ) (e : ∀ w : InfinitePlace F, EmbOver E w) {u : J → E} {f₀ : J} (hu : u f₀ = 1)
    (δ : (AE F E)ˣ) (z : J → AE F E) (hz : ∀ f, z f = inclR (F := F) (AF F) (u f) * δ.1)
    (Bi : InfinitePlace F → ℝ≥0) (Bf : Pl F → ℝ≥0) (hB : (Function.mulSupport Bf).Finite)
    (hi : ∀ w f, ‖piInf (e w) (z f)‖₊ ≤ Bi w) (hf : ∀ v f, absFin F v (compFin F E v (z f)) ≤ Bf v) :
    absE F E δ * vecHt σ u ≤ (∏ w, Bi w ^ 2) * ∏ᶠ v, Bf v ^ 2 := by
  have hs := finite_mulSupport_locFin σ hu
  have hs2 := GlobalTheory.Doubling.finite_mulSupport_absEv δ
  rw [GlobalTheory.Doubling.absE_apply, vecHt, mul_mul_mul_comm, ← Finset.prod_mul_distrib, ← finprod_mul_distrib hs2 hs]
  refine mul_le_mul' (Finset.prod_le_prod' fun w _ => ?_) (finprod_le_finprod' (hs2.union hs |>.subset (Function.mulSupport_mul _ _))
    (hB.subset (Function.mulSupport_pow _ _)) fun v => ?_)
  · refine GlobalTheory.T.local_norm_infinite_place_bound F E σ hcm J w (e w) u _ (fun f => compInf F E w (z f)) (Bi w) (fun f => ?_) (fun f => hi w f)
    rw [hz, map_mul]
    congr 1
  · refine GlobalTheory.T.local_norm_finite_place_bound F E σ hcm J v u _ (fun f => compFin F E v (z f)) (Bf v) (fun f => ?_) (fun f => hf v f)
    rw [hz, map_mul, compFin_inclR]
    rfl
end GlobalTheory.CompanionTheory.GodementH

-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.BoxF.cinf_cpt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T00:14:38.106993+00:00
-- url     : https://prove2.me/submissions/cd7ac802-5212-440c-903a-de318af4c13f

import Mathlib
import Definitions.hex_3a.hex_c5.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_HypJ
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_af.hex_09.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicTupleLocalGlobalProperties
import Definitions.hex_ef.hex_df.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ContDiffOnChartGlobalWhittakerCoefficient
import Definitions.hex_fe.hex_56.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TotallyRealContinuousEmbeddingInfiniteAdeles
import Definitions.hex_36.hex_c6.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicBoxesCompactExhaust
import Theorems.hex_fd.hex_7f.Thm_GlobalTheory_CompanionTheory_SW_BoxF_ainf_ball_cpt
import Theorems.hex_60.hex_3e.Thm_GlobalTheory_CompanionTheory_SW_BoxF_cont_norm_w

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.BoxF
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] [FiniteDimensional F E]
  {d : ℕ} (b : Module.Basis (Fin d) F E) {n M : ℕ}
namespace GlobalTheory.CompanionTheory.SW.BoxF
theorem _root_.solution (r : ℝ) :
    IsCompact {Y : Fin n → Fin M → Ainf F ⊗[F] E | sizeTup b Y ≤ r} := by
  let H : (Fin n → Fin M → Ainf F ⊗[F] E) ≃ₜ (Fin n → Fin M → Fin d → Ainf F) :=
    Homeomorph.piCongrRight fun _ => Homeomorph.piCongrRight fun _ => coordH (Ainf F) b
  let S : Set (Fin n → Fin M → Fin d → Ainf F) :=
    {c | ∑ a, ∑ i, ∑ k, ∑ w : InfinitePlace F, ‖c a i k w‖ ≤ r}
  have hcl : IsClosed S := by
    refine isClosed_le ?_ continuous_const
    refine continuous_finset_sum _ fun a _ => continuous_finset_sum _ fun i _ =>
      continuous_finset_sum _ fun k _ => continuous_finset_sum _ fun w _ => ?_
    exact (cont_norm_w w).comp ((continuous_apply k).comp ((continuous_apply i).comp (continuous_apply a)))
  have hB : IsCompact (Set.pi Set.univ fun _ : Fin n => Set.pi Set.univ fun _ : Fin M =>
      Set.pi Set.univ fun _ : Fin d => {y : Ainf F | ∀ w, ‖y w‖ ≤ r}) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => ainf_ball_cpt r
  have hS : IsCompact S := by
    refine hB.of_isClosed_subset hcl ?_
    intro c hc a _ i _ k _ w
    refine le_trans ?_ hc
    have t1 : ‖c a i k w‖ ≤ ∑ w : InfinitePlace F, ‖c a i k w‖ :=
      Finset.single_le_sum (f := fun w : InfinitePlace F => ‖c a i k w‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_univ w)
    have t2 : ∑ w : InfinitePlace F, ‖c a i k w‖ ≤ ∑ k, ∑ w : InfinitePlace F, ‖c a i k w‖ :=
      Finset.single_le_sum (f := fun k => ∑ w : InfinitePlace F, ‖c a i k w‖)
        (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ k)
    have t3 : ∑ k, ∑ w : InfinitePlace F, ‖c a i k w‖ ≤ ∑ i, ∑ k, ∑ w : InfinitePlace F, ‖c a i k w‖ :=
      Finset.single_le_sum (f := fun i => ∑ k, ∑ w : InfinitePlace F, ‖c a i k w‖)
        (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
        (Finset.mem_univ i)
    have t4 : ∑ i, ∑ k, ∑ w : InfinitePlace F, ‖c a i k w‖ ≤
        ∑ a, ∑ i, ∑ k, ∑ w : InfinitePlace F, ‖c a i k w‖ :=
      Finset.single_le_sum (f := fun a => ∑ i, ∑ k, ∑ w : InfinitePlace F, ‖c a i k w‖)
        (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ a)
    exact t1.trans (t2.trans (t3.trans t4))
  have e : {Y : Fin n → Fin M → Ainf F ⊗[F] E | sizeTup b Y ≤ r} = H ⁻¹' S := rfl
  rw [e]
  exact H.isCompact_preimage.2 hS
end GlobalTheory.CompanionTheory.SW.BoxF

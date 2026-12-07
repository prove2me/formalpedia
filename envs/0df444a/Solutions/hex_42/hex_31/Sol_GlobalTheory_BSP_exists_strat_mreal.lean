-- Prove2me | solution 1 for GlobalTheory.BSP.exists_strat_mreal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T02:19:51.72771+00:00
-- url     : https://prove2.me/submissions/674f7bce-4ceb-4a28-9f6c-b5064e4abee4

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_fc.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_Imports
import Definitions.hex_4e.hex_08.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyBreuilKisinPrismCoproductStatement
import Definitions.hex_bf.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StratifiedPhiModuleOfCoproductCocycleStatement
import Definitions.hex_65.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinComparisonUnitCocycleEveryPrismStatement
import Definitions.hex_96.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsComparisonMatrixPrismCoproductStatement
import Definitions.hex_bc.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsOrientedPrismUniformizerFrameBreuilKisinHomStatement
import Definitions.hex_3c.hex_81.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsRealizationMatrixStratifiedPhiModuleStatement
import Definitions.hex_ed.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusEqOfPowSmulComparisonMatrixStatement
import Definitions.hex_60.hex_69.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DiscPeriodComparisonRelationMapPrismHomStatement
import Definitions.hex_14.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinEnvelopesAdicTopologicalBasisStatement
import Definitions.hex_a7.hex_72.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsStratifiedPhiModuleCrystallineLattice
import Theorems.hex_c2.hex_97.Thm_GlobalTheory_BSP_rel_gal_of_env
import Theorems.hex_67.hex_d2.Thm_GlobalTheory_T_breuilKisinEnvelopes_adicTopologicalBasis
import Theorems.hex_3a.hex_b7.Thm_GlobalTheory_T_breuilKisin_comparison_unit_cocycle_every_prism
import Theorems.hex_89.hex_13.Thm_GlobalTheory_T_exists_comparison_matrix_prismCoproduct
import Theorems.hex_22.hex_35.Thm_GlobalTheory_T_exists_realization_matrix_stratifiedPhiModule
import Theorems.hex_7b.hex_2d.Thm_GlobalTheory_T_frobenius_eq_of_pow_smul_comparisonMatrix
import Theorems.hex_8a.hex_d7.Thm_GlobalTheory_T_isOrientedPrismUniformizerFrame_breuilKisinHom
import Theorems.hex_ec.hex_b4.Thm_GlobalTheory_T_nonempty_breuilKisinPrismCoproduct
import Theorems.hex_bc.hex_90.Thm_GlobalTheory_T_stratifiedPhiModule_of_coproduct_cocycle


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
open GlobalTheory GlobalTheory.BSP
namespace GlobalTheory.BSP
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (bk : BK K) (τ : Ainf l), bk.IsPer τ →
    ∀ (d : ℕ) (ρ : ↥(GK K) → Matrix (Fin d) (Fin d) ℤ_[l]), (∀ g, IsUnit (ρ g)) → ∀ (s : Seed bk d ρ τ),
    Height s → ∃ (S : Strat bk d) (T : Matrix (Fin d) (Fin d) (WCb l)), MReal S ρ T := by
  intro l _ K bk τ hτ d ρ hρ s ht

  obtain ⟨En⟩ := GlobalTheory.T.nonempty_breuilKisinPrismCoproduct l K bk bk.prism (bk.toP bk.E) (bk.toP X)
    (GlobalTheory.T.isOrientedPrismUniformizerFrame_breuilKisinHom l K bk bk.prism (Hom.id bk.prism))

  obtain ⟨En₂⟩ := GlobalTheory.T.nonempty_breuilKisinPrismCoproduct l K bk En.Q (BK.hf En.inl bk.E) (BK.hf En.inl X)
    (GlobalTheory.T.isOrientedPrismUniformizerFrame_breuilKisinHom l K bk En.Q En.inl)
  obtain ⟨⟨tb⟩, -⟩ := GlobalTheory.T.breuilKisinEnvelopes_adicTopologicalBasis l K bk En En₂

  obtain ⟨ε, hε⟩ := GlobalTheory.T.exists_comparison_matrix_prismCoproduct l K bk d ρ τ s ht hτ hρ En
  have hφ := GlobalTheory.T.frobenius_eq_of_pow_smul_comparisonMatrix l K bk d ρ τ s ht hτ En.Q En.inl En.inr (Digits l) tb 0 ε
    (ε.map (toDisc l (BK.hf En.inl X) bk.ρ₀)) hε
    ((congrArg (fun c => c • ε.map (toDisc l (BK.hf En.inl X) bk.ρ₀))
      (pow_zero ((l : ℕ) : Disc l (BK.hf En.inl X) bk.ρ₀))).trans (one_smul _ _)).symm
  have hc := GlobalTheory.T.breuilKisin_comparison_unit_cocycle_every_prism l K bk d ρ τ s ht En ε hε
  obtain ⟨S, hSa, hSA, hSε⟩ := GlobalTheory.T.stratifiedPhiModule_of_coproduct_cocycle l K bk En d (ht.a + s.N) ht.b ht.A ht.A' ht.A_mul ε hφ hc
  obtain ⟨T, hT⟩ := GlobalTheory.T.exists_realization_matrix_stratifiedPhiModule l K bk d ρ τ s ht hτ S hSa hSA (rel_gal_of_env ht En ε hε S hSε)
  exact ⟨S, T, hT⟩
end GlobalTheory.BSP

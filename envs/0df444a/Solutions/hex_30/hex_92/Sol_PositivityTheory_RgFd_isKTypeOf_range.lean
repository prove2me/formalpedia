-- Prove2me | solution 1 for PositivityTheory.RgFd.isKTypeOf_range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T14:00:59.700563+00:00
-- url     : https://prove2.me/submissions/ff651164-9b2b-4c9d-9516-53fc2657b866

import Definitions.hex_ab.hex_62.Def_Development_WeilBound_RepresentationTheoryGL_FormalDegree_FormalDegreeHilbert_HlamStable
import Definitions.hex_17.hex_ab.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_DiscreteSeriesSU_GapInv
import Definitions.hex_61.hex_5e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_DatumEmbeddingMemHlam
import Definitions.hex_1a.hex_93.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_DatumInj
import Definitions.hex_5b.hex_bb.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_DatumA
import Definitions.hex_08.hex_99.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_MeasurePreservingMulRight
import Definitions.hex_d0.hex_44.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_ContinuousTorepK
import Definitions.hex_32.hex_9c.Def_Development_WeilBound_RepresentationTheoryGL_FormalDegree_FormalDegreeHilbert_KTypeRanges_KmapZero
import Theorems.hex_d4.hex_f0.Thm_CompanionTheory_LimBd_URep_UnitaryRep_IsEquivalent_symm
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_cb.hex_c1.Thm_Formalism_HC_D7_exists_rep
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_38.hex_dc.Thm_ReciprocityTheory_ChartRestriction_DS_HW_KType_exists_rep
import Theorems.hex_8b.hex_63.Thm_ReciprocityTheory_ChartRestriction_DS_isKTypeOf_map_iff
import Theorems.hex_e1.hex_62.Thm_ReciprocityTheory_ChartRestriction_DS_pdA_toMK_kg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.RgFd
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
namespace PositivityTheory.RgFd
theorem _root_.solution {n : ℕ} {ε : Fin n → Bool} {lam : Fin n → ℝ} {T : KType ε (lowK ε lam)}
    {Ψ : Matrix (Fin n) (Fin n) ℂ → (T.V →L[ℂ] T.V)} (φ : T.V →ₗ[ℂ] Hlam ε Ψ T.w) (hφ : Function.Injective φ)
    (hint : ∀ (k : KG ε) (v : T.V), φ (T.op k v) = sigLam ε Ψ T.w (toMK k) (φ v)) :
    Formalism.MainNotions.S.IsKTypeOf ε (sigLam ε Ψ T.w) (Formalism.QuantumDeterminants.lowK ε lam) ((⊤ : Submodule ℂ T.V).map φ) := by
  obtain ⟨σ, hσk, -, hKT⟩ := HW.KType.exists_rep T
  have hint' : ∀ g ∈ Formalism.REAL.Kset ε, ∀ x, φ (σ g x) = sigLam ε Ψ T.w g (φ x) := by
    intro g hg x
    have e : g = toMK (pdA_kg g hg) := (pdA_toMK_kg g hg).symm
    rw [e, hσk, hint]
  exact (isKTypeOf_map_iff φ hφ hint' (Formalism.QuantumDeterminants.lowK ε lam) ⊤).1 hKT
end PositivityTheory.RgFd

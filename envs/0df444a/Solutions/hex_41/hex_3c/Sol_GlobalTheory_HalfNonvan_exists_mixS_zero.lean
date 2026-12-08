-- Prove2me | solution 1 for GlobalTheory.HalfNonvan.exists_mixS_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-08T01:31:49.3339+00:00
-- url     : https://prove2.me/submissions/4efa2cff-9353-494e-b8a6-4f4ba70bda38

import Mathlib
import Definitions.hex_7b.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsQuasiFam
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_61.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergOperatorThetaFunctionalMixedSourceMode
import Definitions.hex_90.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WittSourceMixedCoordHeisenbergRestriction
import Definitions.hex_21.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_InfPartEqZero
import Definitions.hex_51.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilDatumTransportSourceRationalIsometry
import Definitions.hex_5e.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WittDecompositionMixedCoordsRankZero
import Definitions.hex_1f.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaRestrictionDownWittTowerSurjective
import Definitions.hex_88.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FourierUniquenessOfOpenSubgroup
import Definitions.hex_5c.hex_18.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsOpenSubgroupHalfCharactersSeparate
import Definitions.hex_49.hex_de.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HalfSymplZeroRight
import Definitions.hex_77.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InfPartOneSubEInfSmul
import Definitions.hex_0b.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SymplOExtXExtY
import Theorems.hex_a8.hex_51.Thm_P2M_GlobalTheory_HalfNonvan_heisO_zero__ce9aa8e97757
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_10.hex_6f.Thm_GlobalTheory_Bridge_heis_bridge
import Theorems.hex_3f.hex_66.Thm_GlobalTheory_TowerSurj_res_surjective
import Theorems.hex_9e.hex_20.Thm_GlobalTheory_Unf_mixRankZero
import Theorems.hex_89.hex_3e.Thm_GlobalTheory_WeilSrc_om0_ext0_eq_om_emb0_of_isWeilDatumO
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Unf
open GlobalTheory GlobalTheory.HalfNonvan
open GlobalTheory.HalfAverage
variable {D : D7}
namespace GlobalTheory.HalfNonvan
theorem _root_.solution {ψ : AddChar (AF D.host.F) ℂ} (hψ : IsStdChar D ψ (-1)) {S S₀ T : HSp D} {ρ : ℕ}
    (d : HypDec S S₀ ρ) {μ : Measure (Mx D T.rank ρ)} {𝓕 : Set (Mx D T.rank ρ)}
    (hμ : IsCovolOne (ratMx D T.rank ρ) μ 𝓕) {f₀ : WO S₀ T → ℂ} (hf₀ : IsThetaFunO ψ S₀ T f₀) :
    ∃ f, IsThetaFunO ψ S T f ∧ d.mixS T ψ μ 𝓕 f 0 = f₀ := by
  rcases Nat.eq_zero_or_pos ρ with rfl | hρ
  · obtain ⟨-, hb, hth, -⟩ := GlobalTheory.WeilSrc.om0_ext0_eq_om_emb0_of_isWeilDatumO D ψ S S₀ T d hψ
    have hc : (fun w => (f₀ ∘ (Equiv.ofBijective _ hb).symm) (d.ext0 T w)) = f₀ := by
      funext w
      exact congrArg f₀ ((Equiv.ofBijective _ hb).symm_apply_apply w)
    refine ⟨f₀ ∘ (Equiv.ofBijective _ hb).symm, (hth _).1 (by rw [hc]; exact hf₀), ?_⟩
    rw [(GlobalTheory.Unf.mixRankZero D ψ).1 S S₀ T d μ 𝓕 hμ, hc]
  · obtain ⟨h1, h2, -, -, -, h6, -⟩ := GlobalTheory.Bridge.heis_bridge D ψ S S₀ T ρ d
    obtain ⟨f, hf, hff⟩ := GlobalTheory.TowerSurj.res_surjective D S S₀ T ρ d.e d.i₀ (h1 hρ) ψ hψ μ 𝓕 (h2 ▸ hμ) f₀ hf₀
    refine ⟨f, hf, ?_⟩
    rw [h6, map_zero, heisO_zero', hff]
end GlobalTheory.HalfNonvan

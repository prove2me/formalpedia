-- Prove2me | solution 1 for GlobalTheory.DegCnt.FixedSpaceCount.isLattice_of_idx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T03:36:12.978478+00:00
-- url     : https://prove2.me/submissions/4782fe68-6a5a-4a7a-aee2-a9f4cfb19c16

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_81.hex_54.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianLatticeDiscriminantOrderNeZeroUnimodula
import Definitions.hex_77.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PrimitiveSublatticeMeanCountBound
import Definitions.hex_6d.hex_59.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardEmbeddedDataWithGivenFixedLatticeStatement
import Definitions.hex_63.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FixedLatticeInfEqAndPairingOfIsometryStatement
import Definitions.hex_ce.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DiscriminantOrderCommonFixedLatticeEmbeddedDataStatement
import Definitions.hex_71.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardIsometriesFixingSubspaceDefiniteLatticesLeStatement
import Definitions.hex_d2.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EncardSublatticesIndexFixedTraceLeStatement
import Definitions.hex_57.hex_ac.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_MinkowskiNumberDvdFactorial
import Definitions.hex_a1.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CountIsometryPairsWithGivenFixedSpace

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt
open scoped Pointwise ENNReal Classical nonZeroDivisors
open GlobalTheory GlobalTheory.DegCnt GlobalTheory.DegCnt.FixedSpaceCount
variable {K V : Type} [Field K] [NumberField K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
omit [FiniteDimensional K V]
namespace GlobalTheory.DegCnt.FixedSpaceCount
theorem _root_.solution {L M : Submodule (𝓞 K) V} (hL : Submodule.IsLattice K L) (hM : M ≤ L)
    (h : idx L M ≠ 0) : Submodule.IsLattice K M := by
  refine ⟨?_, ?_⟩
  · haveI : IsNoetherian (𝓞 K) L := isNoetherian_of_fg_of_noetherian L hL.fg
    exact Submodule.FG.of_le_of_isNoetherian hM
  · rw [eq_top_iff, ← hL.span_eq_top, Submodule.span_le]
    intro v hv
    have h1 : idx L M • v ∈ M := AddSubgroup.nsmul_relIndex_mem M.toAddSubgroup (K := L.toAddSubgroup) hv
    have h2 : ((idx L M : K)⁻¹) • (idx L M • v) = v := by
      rw [← Nat.cast_smul_eq_nsmul K, smul_smul, inv_mul_cancel₀ (by exact_mod_cast h), one_smul]
    rw [← h2]
    exact Submodule.smul_mem _ _ (Submodule.subset_span h1)
end GlobalTheory.DegCnt.FixedSpaceCount

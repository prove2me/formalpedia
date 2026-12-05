-- Prove2me | solution 1 for GlobalTheory.RowsMean.sameGenus_refl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T22:52:45.859982+00:00
-- url     : https://prove2.me/submissions/b6f6b2f1-dd2a-4e2d-88a1-e4594dd84f09

import Mathlib
import Definitions.hex_e7.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowsMeanC
import Definitions.hex_c7.hex_df.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowsGenusWeightedSumComparisonStatement
import Definitions.hex_1c.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BaseLatticeConstructionHoldsStatement
import Definitions.hex_5c.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LatsDiscStable
import Definitions.hex_e8.hex_1f.Def_Formalism_HermitianLattices_HermitianLatticesProofs_GenusBasic
import Definitions.hex_5a.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowsMeanBoundOfGenusMean
import Theorems.hex_42.hex_47.Thm_Formalism_HermitianLatticesTheory_genusBasic_gmap_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal
open NumberField Formalism.HermitianLatticesTheory GlobalTheory.Mass
open GlobalTheory GlobalTheory.RowsMean
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
namespace GlobalTheory.RowsMean
theorem _root_.solution (h : V →ₗ⋆[K] V →ₗ[K] K) (L : Submodule (𝓞 K) V) : SameGenus h L L :=
  fun _ _ => ⟨1, one_mem _, genusBasic_gmap_one _⟩
end GlobalTheory.RowsMean

-- Prove2me | Definitions.hex_cf.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LineLatticeMeanSinglePairOrbitContribution
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_LineLatticeMeanSinglePairOrbitContribution
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T10:18:13.726237+00:00
-- url     : https://prove2.me/theorems/cfd840ee-56e9-5a21-aa51-95327146c384
-- title:
--   Line Lattice Mean Single Pair Orbit Contribution
-- statement:
--   Definitions and structural lemmas for Line Lattice Mean Single Pair Orbit Contribution, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LineLatticeMeanSinglePairOrbitContribution.lean

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_34.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolEqOfAedisjoint
import Definitions.hex_aa.hex_66.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MapInfiniteGLHaarMeasureMulLeftStatement
import Definitions.hex_20.hex_54.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DetNormSqEqOneOfMemLatticeAutStatement
import Definitions.hex_6b.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasureInterTranslateEqZeroOfCovolumeStatement
import Definitions.hex_11.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsCoordinatesInverseFirstColumnInfiniteGLStatement
import Definitions.hex_59.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InfiniteLatticeCovolumeSplitLatticeProdStatement
import Definitions.hex_a1.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsLatticeCovolumeInverseIdealStatement
import Definitions.hex_9f.hex_93.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFundamentalDomainEmbeddedRowsLatticeStatement
import Definitions.hex_41.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralIoiCompConstDivChangeOfVarStatement
import Definitions.hex_5f.hex_96.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemLatticeAutSplitIffFirstColSingleStatement
import Definitions.hex_92.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsScalarStableLatticeAutomorphismFundamentalStatement
import Definitions.hex_33.hex_04.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TranslatedLatticeAtInfinityFullCovolumeDualStatement
import Definitions.hex_6f.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeftQuotientCovolumeWithDensityDetNormSqStatement
import Definitions.hex_89.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LatticeNonzeroVectorPairNormalFormsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
noncomputable section
namespace GlobalTheory.OrbitTerm
variable {E : Type} [Field E] [NumberField E]
def FixesFirst {k : ℕ} (x : MatInf E (k + 1)) : Prop := ∀ w a, x w a 0 = if a = 0 then 1 else 0
def blk {k : ℕ} (τ : VecInf E k) (β : MatInf E k) : MatInf E (k + 1) :=
  fun w => Fin.cons (Fin.cons 1 (τ w)) fun a => Fin.cons 0 (β w a)
end GlobalTheory.OrbitTerm



-- Prove2me | solution 1 for P2M_PositivityTheory_RgHe_FrameA_hs_nonneg__b4708c7a05ae
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T17:06:13.075646+00:00
-- url     : https://prove2.me/submissions/7b990ee2-d245-45eb-8b2e-80a2c8fe070e

import Definitions.hex_1a.hex_52.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_WeightOccurrence_OccSome
import Definitions.hex_03.hex_28.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_EmbeddedFrames_PfD
import Definitions.hex_5f.hex_f8.Def_Development_WeilBound_CoreStatements_BranchingTraces_ContinuousEmb
import Definitions.hex_82.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HilbertSchmidtNormSubmultiplicativeStatement
import Definitions.hex_94.hex_89.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CommutatorCoerciveOnAnnihilatorStatement
import Definitions.hex_eb.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CommutantAnnihilatingVectorZeroStatement
import Definitions.hex_65.hex_38.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PartialFractionCoefficientSignsStatement
import Definitions.hex_8c.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InterlacingSignatureParityStatement
import Definitions.hex_ab.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUnitaryInterlacingRealizationStatement
import Definitions.hex_30.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TraceDiagonalBlockConjugateFormulaStatement
import Definitions.hex_e0.hex_1f.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_EmbeddedFrames_Assembly

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix Formalism.REAL
open PositivityTheory PositivityTheory.RgHe PositivityTheory.RgHe.FrameA
open PositivityTheory.RgHe.Frame PositivityTheory.UnitaryDecomposition
variable {n : ℕ} {e : Fin n ⊕ Unit ≃ Fin (n + 1)}
namespace PositivityTheory.RgHe.FrameA
theorem _root_.solution {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) : 0 ≤ hs A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
end PositivityTheory.RgHe.FrameA

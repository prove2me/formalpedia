-- Prove2me | Definitions.hex_05.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CuspidalOfUnipotentFibreIntegralsVanish
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_CuspidalOfUnipotentFibreIntegralsVanish
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T17:06:17.034259+00:00
-- url     : https://prove2.me/theorems/054aab46-1279-524b-95fd-056cd12dbb22
-- title:
--   Cuspidal Of Unipotent Fibre Integrals Vanish
-- statement:
--   Definitions and structural lemmas for Cuspidal Of Unipotent Fibre Integrals Vanish, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CuspidalOfUnipotentFibreIntegralsVanish.lean

import Mathlib
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_fe.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteAdelicUnitaryCongruenceTopology
import Definitions.hex_f1.hex_34.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowsAutIdemElementary
import Definitions.hex_82.hex_58.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExtAeEqContRep
import Definitions.hex_18.hex_37.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegrablePhStatement
import Definitions.hex_e9.hex_96.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RealUnipotentRadicalEmbedsAdelicRadicalStatement
import Definitions.hex_c0.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_WeilIntegralVanishingOfFibreIntegralsStatement
import Definitions.hex_75.hex_96.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ReproducingFormulaDiscreteSeriesTestGrowthStatement
import Definitions.hex_20.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TruncatedLeastLatticeSizeBoundedBelowUnipotentRaStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.DSId
open scoped InnerProductSpace ComplexOrder ContDiff
namespace GlobalTheory.CuspCore
open Classical in

noncomputable def incl (I : AutInst) (v : InfinitePlace I.F) : UJ (I.ε v) →* I.GA :=
  (MonoidHom.inl I.Ginf I.Gf).comp (MonoidHom.mulSingle (fun v => UJ (I.ε v)) v)
end GlobalTheory.CuspCore



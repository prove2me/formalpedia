-- Prove2me | Definitions.hex_4b.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SeesawWeilArchimedeanFactor
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_SeesawWeilArchimedeanFactor
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T02:50:06.673715+00:00
-- url     : https://prove2.me/theorems/4b4acdb5-dc48-55ed-a7e6-073bd88e96d4
-- title:
--   Seesaw Weil Archimedean Factor
-- statement:
--   Definitions and structural lemmas for Seesaw Weil Archimedean Factor, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SeesawWeilArchimedeanFactor.lean

import Mathlib
import Definitions.hex_3b.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRtensOp
import Definitions.hex_0b.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SeesawFramesWeilEquivalenceStatement
import Definitions.hex_93.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilModelProjectionFactorisation
import Definitions.hex_2e.hex_90.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DarbouxModelAlgebraicVectorsLeAdelicSchwartz
import Definitions.hex_52.hex_10.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLocalOperatorThetaQuotientFinitePlaceStatement
import Definitions.hex_3b.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MatchedMapsDoublingFrameStatement
import Definitions.hex_08.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SeesawWeilZetaResidueStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open GlobalTheory.Grid GlobalTheory.Doubling GlobalTheory.ChainFr GlobalTheory.IndefiniteRowSideFullHecke.MatchingAdjoints
open scoped TensorProduct ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SquareComm
open scoped GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
namespace GlobalTheory.TripleAssembly.EqFin
end GlobalTheory.TripleAssembly.EqFin
namespace GlobalTheory.TripleAssembly.EqFin
end GlobalTheory.TripleAssembly.EqFin
end



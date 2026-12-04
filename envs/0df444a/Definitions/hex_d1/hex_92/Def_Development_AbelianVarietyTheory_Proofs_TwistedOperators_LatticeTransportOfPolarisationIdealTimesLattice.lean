-- Prove2me | Definitions.hex_d1.hex_92.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatticeTransportOfPolarisationIdealTimesLattice
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatticeTransportOfPolarisationIdealTimesLattice
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T02:38:10.902485+00:00
-- url     : https://prove2.me/theorems/d1926d22-9ef9-592b-8a26-162ffab54354
-- title:
--   Lattice Transport Of Polarisation Ideal Times Lattice
-- statement:
--   Definitions and structural lemmas for Lattice Transport Of Polarisation Ideal Times Lattice, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LatticeTransportOfPolarisationIdealTimesLattice.lean

import Mathlib
import Definitions.hex_73.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThPDatumEq
import Definitions.hex_52.hex_75.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CmHostFractionalIdealPartitionOfUnityStatement
import Definitions.hex_12.hex_da.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SmulMemHermitianLatticeAdelicCompletionOfSmulLeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker GlobalTheory.AdSpan
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.LevMoveAA
end GlobalTheory.LevMoveAA
end



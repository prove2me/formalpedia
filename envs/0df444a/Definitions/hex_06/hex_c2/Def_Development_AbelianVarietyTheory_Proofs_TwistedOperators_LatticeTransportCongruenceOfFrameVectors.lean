-- Prove2me | Definitions.hex_06.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatticeTransportCongruenceOfFrameVectors
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatticeTransportCongruenceOfFrameVectors
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T14:25:08.407621+00:00
-- url     : https://prove2.me/theorems/06c22c96-07dd-5a67-8d91-7dc146e5e1ea
-- title:
--   Lattice Transport Congruence Of Frame Vectors
-- statement:
--   Definitions and structural lemmas for Lattice Transport Congruence Of Frame Vectors, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LatticeTransportCongruenceOfFrameVectors.lean

import Mathlib
import Definitions.hex_73.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThPDatumEq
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
namespace GlobalTheory.LevCong
variable {D : D7}
section
variable {r : ℕ} (m : Matrix (Fin r) (Fin r) (AfE D))
end
end GlobalTheory.LevCong
end



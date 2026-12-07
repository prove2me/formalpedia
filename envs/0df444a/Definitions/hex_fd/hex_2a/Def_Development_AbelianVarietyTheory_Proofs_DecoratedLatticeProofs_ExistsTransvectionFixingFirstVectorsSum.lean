-- Prove2me | Definitions.hex_fd.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsTransvectionFixingFirstVectorsSum
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsTransvectionFixingFirstVectorsSum
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-07T20:57:09.957223+00:00
-- url     : https://prove2.me/theorems/fd2a1d69-8fe8-5e49-a416-232a241b6ce1
-- title:
--   Exists Transvection Fixing First Vectors Sum
-- statement:
--   Definitions and structural lemmas for Exists Transvection Fixing First Vectors Sum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsTransvectionFixingFirstVectorsSum.lean

import Definitions.hex_97.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_KerBF
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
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
noncomputable section
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.TransvMid
open GlobalTheory.IndefiniteRowSideFullHecke.TransvectionAction
variable {D : D7}
section Mid
variable {V V₀ : HSp D} {ρ : ℕ} (d : HypDec V V₀ ρ)
variable {w v : VA V} {u : GA D V} {J : Fin ρ} {s : AE D} {c : Fin ρ → AE D}
end Mid
end GlobalTheory.TransvMid



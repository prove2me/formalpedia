-- Prove2me | Definitions.hex_7f.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsFiniteAdelicConjSelfDualDoublingCompact
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsFiniteAdelicConjSelfDualDoublingCompact
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T17:18:45.562704+00:00
-- url     : https://prove2.me/theorems/7f5ec242-362d-5a49-a9b9-a37d4b1c4471
-- title:
--   Exists Finite Adelic Conj Self Dual Doubling Compact
-- statement:
--   Definitions and structural lemmas for Exists Finite Adelic Conj Self Dual Doubling Compact, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsFiniteAdelicConjSelfDualDoublingCompact.lean

import Mathlib
import Definitions.hex_1b.hex_df.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IntegrandSZero
import Definitions.hex_68.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsUnitaryFiniteAdelicMapSelfDualCompletionsStatement
import Definitions.hex_ec.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemLocalLatticeIffOfFiniteAdelicCompletionMapStatement
import Definitions.hex_19.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoubledCompactSubgroupConjHermitianSpaceStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexConjugate Matrix NNReal
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Cusp GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (FinPl RealMat Lat IsFockVec IsSphOff HidaSetting volQ)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (ip delta swSec sZero IsKFinVec ThetaClause SectionClause CoefClause)
open GlobalTheory.Mem.Th (CptF)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Core.Rk.IP
namespace GlobalTheory.Core.Rk.LatMove
end GlobalTheory.Core.Rk.LatMove



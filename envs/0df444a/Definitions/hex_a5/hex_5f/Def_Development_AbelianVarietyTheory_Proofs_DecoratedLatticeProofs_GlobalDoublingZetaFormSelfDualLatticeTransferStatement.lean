-- Prove2me | Definitions.hex_a5.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_GlobalDoublingZetaFormSelfDualLatticeTransferStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_GlobalDoublingZetaFormSelfDualLatticeTransferStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T03:49:15.593532+00:00
-- url     : https://prove2.me/theorems/a55f08f1-151f-5052-b206-bf79b8e67702
-- title:
--   Global Doubling Zeta Form Self Dual Lattice Transfer Statement
-- statement:
--   Definitions and structural lemmas for Global Doubling Zeta Form Self Dual Lattice Transfer Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/GlobalDoublingZetaFormSelfDualLatticeTransferStatement.lean

import Mathlib
import Definitions.hex_89.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_GlobalDoublingZetaFormSelfDualLatticeTransfer
import Definitions.hex_1b.hex_df.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IntegrandSZero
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



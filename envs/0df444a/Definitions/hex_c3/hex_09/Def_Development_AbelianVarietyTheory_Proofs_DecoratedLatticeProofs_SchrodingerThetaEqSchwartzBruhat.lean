-- Prove2me | Definitions.hex_c3.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SchrodingerThetaEqSchwartzBruhat
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SchrodingerThetaEqSchwartzBruhat
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-09T00:19:13.01406+00:00
-- url     : https://prove2.me/theorems/c309daf1-4e0f-5642-8e6a-f0ec80257188
-- title:
--   Schrodinger Theta Eq Schwartz Bruhat
-- statement:
--   Definitions and structural lemmas for Schrodinger Theta Eq Schwartz Bruhat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SchrodingerThetaEqSchwartzBruhat.lean

import Mathlib
import Definitions.hex_24.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HeckeFormNSOfHeckeForm
import Definitions.hex_07.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsSchwartzBruhatDoubledPairSchrodingerFunctionStatement
import Definitions.hex_71.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsSchwartzBruhatIffMemAdelicMatrixSchwartzSpaceStatement
import Definitions.hex_c3.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsThetaFunctionSchrodingerFunctionEqStatement
import Definitions.hex_e4.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoubledPairThetaFunctionEqZeroOfSchrodingerEqZerStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ComplexConjugate Matrix NNReal ENNReal
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Cusp GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (FinPl RealMat Lat IsFockVec IsSphOff HidaSetting volQ)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (ip delta swSec sZero IsKFinVec ThetaClause SectionClause CoefClause)
open GlobalTheory.Mem.Th (CptF)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Core.Rk.IP GlobalTheory.Core.Rk.SWLaw
open GlobalTheory.Core.Rk.SW
namespace GlobalTheory.SchSchwartzAll
end GlobalTheory.SchSchwartzAll
end



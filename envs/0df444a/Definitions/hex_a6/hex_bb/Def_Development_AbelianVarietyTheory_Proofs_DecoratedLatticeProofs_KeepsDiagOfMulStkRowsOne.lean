-- Prove2me | Definitions.hex_a6.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_KeepsDiagOfMulStkRowsOne
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_KeepsDiagOfMulStkRowsOne
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T17:01:28.05743+00:00
-- url     : https://prove2.me/theorems/a6bb8672-763a-53e7-a2ce-979f52ff9c93
-- title:
--   Keeps Diag Of Mul Stk Rows One
-- statement:
--   Definitions and structural lemmas for Keeps Diag Of Mul Stk Rows One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/KeepsDiagOfMulStkRowsOne.lean

import Definitions.hex_24.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HeckeFormNSOfHeckeForm
import Definitions.hex_00.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoublingSiegelEqLeviMulUnipotent
import Definitions.hex_db.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoublingSiegelLeviDetHomLeviMulUnipotent
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexConjugate Matrix NNReal ENNReal
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Cusp GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (FinPl RealMat Lat IsFockVec IsSphOff HidaSetting volQ)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (ip delta swSec sZero IsKFinVec ThetaClause SectionClause CoefClause)
open GlobalTheory.Mem.Th (CptF)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Core.Rk.IP GlobalTheory.Core.Rk.SWLaw
open GlobalTheory.Core.Rk.SW
open GlobalTheory.MixModel Matrix
noncomputable section
namespace GlobalTheory.Core.Rk.SW
variable {D : D7}
section Core
variable {S S₀ : HSp D} {ρ : ℕ} (d : HypDec S S₀ ρ)
end Core
end GlobalTheory.Core.Rk.SW



-- Prove2me | Definitions.hex_e8.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoublingClassOffOpenOrbitFixedByUnipotentRadical
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoublingClassOffOpenOrbitFixedByUnipotentRadical
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T21:02:56.884721+00:00
-- url     : https://prove2.me/theorems/e8bfb0ff-7cf1-58c0-9352-12a240464283
-- title:
--   Doubling Class Off Open Orbit Fixed By Unipotent Radical
-- statement:
--   Definitions and structural lemmas for Doubling Class Off Open Orbit Fixed By Unipotent Radical, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/DoublingClassOffOpenOrbitFixedByUnipotentRadical.lean

import Definitions.hex_1b.hex_df.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IntegrandSZero
import Definitions.hex_c5.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MulVecPairVecDiag
import Definitions.hex_8a.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoubledLagrangianTransverseInOpenOrbitStatement
import Definitions.hex_a3.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ConjDoublingIsotropicUnipotentMemSiegelStatement
import Definitions.hex_6b.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RationalIsometryNormalisesIsotropicUnipotentRadiStatement
import Definitions.hex_eb.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RationalIsometryKeepsIsotropicFrameOfSiegelStatement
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
open GlobalTheory.Core.Rk.IP GlobalTheory.Core.Rk.Dich
open Matrix
noncomputable section
namespace GlobalTheory.Core.Rk.Dich
end GlobalTheory.Core.Rk.Dich
end



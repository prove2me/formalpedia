-- Prove2me | Definitions.hex_ad.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RationalIsometryKeepsIsotropicFrameOfSiegel
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RationalIsometryKeepsIsotropicFrameOfSiegel
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T16:28:53.471513+00:00
-- url     : https://prove2.me/theorems/ad9d50ee-3023-5ed9-ba92-e47fb41950c1
-- title:
--   Rational Isometry Keeps Isotropic Frame Of Siegel
-- statement:
--   Definitions and structural lemmas for Rational Isometry Keeps Isotropic Frame Of Siegel, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/RationalIsometryKeepsIsotropicFrameOfSiegel.lean

import Definitions.hex_c5.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MulVecPairVecDiag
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
namespace GlobalTheory.Core.Rk.Dich
end GlobalTheory.Core.Rk.Dich



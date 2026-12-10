-- Prove2me | Definitions.hex_cb.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelWeilAnisotropicGlobalFormOfDoublingStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelWeilAnisotropicGlobalFormOfDoublingStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-10T15:42:37.783751+00:00
-- url     : https://prove2.me/theorems/cbf0593b-859c-57a3-a58e-55a3da12f7a2
-- title:
--   Siegel Weil Anisotropic Global Form Of Doubling Statement
-- statement:
--   Definitions and structural lemmas for Siegel Weil Anisotropic Global Form Of Doubling Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelWeilAnisotropicGlobalFormOfDoublingStatement.lean

import Mathlib
import Definitions.hex_47.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelWeilAnisotropicGlobalFormOfDoubling
import Definitions.hex_1d.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlobalFormAniso
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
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



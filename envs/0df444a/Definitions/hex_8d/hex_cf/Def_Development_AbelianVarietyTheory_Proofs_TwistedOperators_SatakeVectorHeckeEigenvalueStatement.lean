-- Prove2me | Definitions.hex_8d.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SatakeVectorHeckeEigenvalueStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_SatakeVectorHeckeEigenvalueStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T16:10:26.07201+00:00
-- url     : https://prove2.me/theorems/8dcf9281-0622-53d8-a94f-a771073a10e1
-- title:
--   Satake Vector Hecke Eigenvalue Statement
-- statement:
--   Definitions and structural lemmas for Satake Vector Hecke Eigenvalue Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SatakeVectorHeckeEigenvalueStatement.lean

import Mathlib
import Definitions.hex_b9.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SatakeVectorHeckeEigenvalue
import Mathlib
import Definitions.hex_3a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConstMemBddAut
import Definitions.hex_19.hex_d0.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PairwiseDisjointCell
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum GlobalTheory.LFun GlobalTheory.AdelicU GlobalTheory.PRep GlobalTheory.FinZeta GlobalTheory.AdelicScalar GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues GlobalTheory.LiftRows
open Formalism.IndefR.Lev (levG levChi IsBaseFrame)
open Formalism.UG (IsUnifV qV IsUnramInv GU KU IsInertAt Hecke dosetInd IsCommensurated)
open Formalism.MainNotions.SchurIrreducible (IsSplit)
open GlobalTheory.LGrp (IsUnitarisable IsIrrSmooth bcParam)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar



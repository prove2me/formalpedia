-- Prove2me | Definitions.hex_f7.hex_95.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IndexMovedHomLatticeInertPlaceStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_IndexMovedHomLatticeInertPlaceStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T00:46:15.393611+00:00
-- url     : https://prove2.me/theorems/f7952544-c2e9-5d19-bce9-88f0c1e0c983
-- title:
--   Index Moved Hom Lattice Inert Place Statement
-- statement:
--   Definitions and structural lemmas for Index Moved Hom Lattice Inert Place Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IndexMovedHomLatticeInertPlaceStatement.lean

import Mathlib
import Definitions.hex_e0.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IndexMovedHomLatticeInertPlace
import Definitions.hex_3a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConstMemBddAut
import Definitions.hex_23.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsFinWeil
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



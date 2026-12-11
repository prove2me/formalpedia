-- Prove2me | Definitions.hex_8a.hex_72.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompactChainTopRowRealPointInOrthonormalBasisStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompactChainTopRowRealPointInOrthonormalBasisStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-11T06:28:21.208365+00:00
-- url     : https://prove2.me/theorems/8a724338-14f5-54b6-b604-a80cccc5b978
-- title:
--   Compact Chain Top Row Real Point In Orthonormal Basis Statement
-- statement:
--   Definitions and structural lemmas for Compact Chain Top Row Real Point In Orthonormal Basis Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CompactChainTopRowRealPointInOrthonormalBasisStatement.lean

import Mathlib
import Definitions.hex_8c.hex_35.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompactChainTopRowRealPointInOrthonormalBasis
import Mathlib
import Definitions.hex_ca.hex_42.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqConjOfInFrame
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim
open GlobalTheory.IndefiniteRowSideFullHecke.MinorOrderedEntries
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar



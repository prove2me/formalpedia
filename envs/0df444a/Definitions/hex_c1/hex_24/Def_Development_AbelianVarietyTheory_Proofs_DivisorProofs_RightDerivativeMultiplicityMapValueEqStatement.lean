-- Prove2me | Definitions.hex_c1.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RightDerivativeMultiplicityMapValueEqStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RightDerivativeMultiplicityMapValueEqStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T10:33:41.622806+00:00
-- url     : https://prove2.me/theorems/c12465a1-eb7f-59aa-9325-f718480c9e8b
-- title:
--   Right Derivative Multiplicity Map Value Eq Statement
-- statement:
--   Definitions and structural lemmas for Right Derivative Multiplicity Map Value Eq Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RightDerivativeMultiplicityMapValueEqStatement.lean

import Mathlib
import Definitions.hex_82.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RightDerivativeMultiplicityMapValueEq
import Definitions.hex_36.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothReal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Pj Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT GlobalTheory.HolRead
open scoped TensorProduct InnerProductSpace Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar



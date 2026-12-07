-- Prove2me | Definitions.hex_32.hex_12.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RepresentationOfIntegralMatricesEqInvTwistedCharStatement
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RepresentationOfIntegralMatricesEqInvTwistedCharStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T02:41:37.373475+00:00
-- url     : https://prove2.me/theorems/32124251-5400-5853-b9dd-f5540d771f9d
-- title:
--   Representation Of Integral Matrices Eq Inv Twisted Char Statement
-- statement:
--   Definitions and structural lemmas for Representation Of Integral Matrices Eq Inv Twisted Char Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RepresentationOfIntegralMatricesEqInvTwistedCharStatement.lean

import Mathlib
import Definitions.hex_3c.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RepresentationOfIntegralMatricesEqInvTwistedChar
import Mathlib
import Definitions.hex_ab.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LiftQMk
import Definitions.hex_18.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConstOneMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pass GlobalTheory.Cut GlobalTheory.UseLoc Module TensorProduct GlobalTheory.UseLoc.Cases



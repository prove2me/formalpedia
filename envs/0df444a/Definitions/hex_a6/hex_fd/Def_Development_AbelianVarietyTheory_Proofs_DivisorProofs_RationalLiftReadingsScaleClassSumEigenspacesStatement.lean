-- Prove2me | Definitions.hex_a6.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalLiftReadingsScaleClassSumEigenspacesStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalLiftReadingsScaleClassSumEigenspacesStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T09:19:06.471868+00:00
-- url     : https://prove2.me/theorems/a6fd7370-79e2-571c-ba8b-8b3d9fa6db12
-- title:
--   Rational Lift Readings Scale Class Sum Eigenspaces Statement
-- statement:
--   Definitions and structural lemmas for Rational Lift Readings Scale Class Sum Eigenspaces Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalLiftReadingsScaleClassSumEigenspacesStatement.lean

import Mathlib
import Definitions.hex_f2.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalLiftReadingsScaleClassSumEigenspaces
import Definitions.hex_c5.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalDegreeUpperC
import Definitions.hex_26.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ConjScalarAtOf
import Definitions.hex_ee.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReadingsExistRow
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar



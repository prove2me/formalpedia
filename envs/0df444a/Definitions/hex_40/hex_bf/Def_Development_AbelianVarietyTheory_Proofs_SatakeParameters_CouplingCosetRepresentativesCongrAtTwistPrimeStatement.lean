-- Prove2me | Definitions.hex_40.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CouplingCosetRepresentativesCongrAtTwistPrimeStatement
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_CouplingCosetRepresentativesCongrAtTwistPrimeStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T10:59:50.472436+00:00
-- url     : https://prove2.me/theorems/40bf0e8d-8e9a-5bbd-b460-b1581212ecd9
-- title:
--   Coupling Coset Representatives Congr At Twist Prime Statement
-- statement:
--   Definitions and structural lemmas for Coupling Coset Representatives Congr At Twist Prime Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CouplingCosetRepresentativesCongrAtTwistPrimeStatement.lean

import Mathlib
import Definitions.hex_33.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CouplingCosetRepresentativesCongrAtTwistPrime
import Mathlib
import Definitions.hex_68.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_XiTopEqProd
import Definitions.hex_ae.hex_09.Def_Formalism_LocalToGlobal_Columns_XtPhiTopGCongr
import Definitions.hex_f5.hex_f3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_TopLawQ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.MainNotions Formalism.L2.Ker GlobalTheory.TwU GlobalTheory.TwV GlobalTheory.TwTop
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar



-- Prove2me | Definitions.hex_ac.hex_bd.Def_Formalism_LocalToGlobal_Columns_InputsWeyl
-- name    : Formalism_LocalToGlobal_Columns_InputsWeyl
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T10:17:52.596149+00:00
-- url     : https://prove2.me/theorems/acbd34ee-1ae9-55ac-9e93-6a9d78d67cf2
-- title:
--   Inputs Weyl
-- statement:
--   Definitions and structural lemmas for Inputs Weyl, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/InputsWeyl.lean

import Mathlib
import Definitions.hex_a0.hex_80.Def_Formalism_PeriodIntegrals_WeylProd
import Definitions.hex_84.hex_f6.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_WeylProd
import Definitions.hex_0d.hex_22.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_WeylDim
import Definitions.hex_c0.hex_d7.Def_Formalism_LocalToGlobal_Columns_Inputs
import Definitions.hex_bc.hex_1b.Def_Formalism_LocalToGlobal_Columns_CmUnramifiedOfFieldConditions
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
section Inst
open Finset Formalism.LogVandermondeBounds.StandardLattice
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
end Inst
end Formalism.L2.Col



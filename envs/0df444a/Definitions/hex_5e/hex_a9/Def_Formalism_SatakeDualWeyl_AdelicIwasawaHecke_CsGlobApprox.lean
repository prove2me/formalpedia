-- Prove2me | Definitions.hex_5e.hex_a9.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlobApprox
-- name    : Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlobApprox
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-22T17:50:45.966312+00:00
-- url     : https://prove2.me/theorems/5ea97112-ace0-4622-af13-8cb800385d70
-- title:
--   Cs Glob Approx
-- statement:
--   Definitions and structural lemmas for Cs Glob Approx, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SatakeDualWeyl/AdelicIwasawaHecke/CsGlobApprox.lean

import Definitions.hex_7e.hex_41.Def_Formalism_SatakeDualWeyl_DefsCS
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
namespace Formalism.UG.P
open Formalism.UG
section
variable {F : Type} [Field F] [NumberField F]
end
end Formalism.UG.P



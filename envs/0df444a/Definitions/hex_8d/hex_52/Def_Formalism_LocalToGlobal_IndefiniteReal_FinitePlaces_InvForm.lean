-- Prove2me | Definitions.hex_8d.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_InvForm
-- name    : Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_InvForm
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T01:16:21.72861+00:00
-- url     : https://prove2.me/theorems/8d52789d-d420-5ccd-b276-91eefe0f9f96
-- title:
--   Inv Form
-- statement:
--   Definitions and structural lemmas for Inv Form, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/InvForm.lean

import Definitions.hex_de.hex_73.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceAt
import Definitions.hex_87.hex_91.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FourVac
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Matrix
open scoped TensorProduct
namespace Formalism.IndefR.Fin
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D)
end Formalism.IndefR.Fin
end



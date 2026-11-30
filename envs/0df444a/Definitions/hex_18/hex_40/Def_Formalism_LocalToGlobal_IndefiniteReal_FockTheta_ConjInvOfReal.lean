-- Prove2me | Definitions.hex_18.hex_40.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_ConjInvOfReal
-- name    : Formalism_LocalToGlobal_IndefiniteReal_FockTheta_ConjInvOfReal
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T15:56:09.847777+00:00
-- url     : https://prove2.me/theorems/18404789-6832-5498-a43d-337f215a6bd6
-- title:
--   Conj Inv Of Real
-- statement:
--   Definitions and structural lemmas for Conj Inv Of Real, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/ConjInvOfReal.lean

import Definitions.hex_53.hex_a1.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_RealPlaceImaginaryGeneratorReEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Matrix MeasureTheory
open scoped ComplexOrder
namespace Formalism.IndefR.Fock.Norm
open Formalism.IndefR.Fock.Sk Formalism.IndefR.Fock.CCR
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
end Formalism.IndefR.Fock.Norm
end



-- Prove2me | Definitions.hex_e1.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_IntegralTranslate
-- name    : Formalism_LocalToGlobal_IndefiniteReal_FockTheta_IntegralTranslate
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T21:57:15.554459+00:00
-- url     : https://prove2.me/theorems/e1743447-345a-5c77-ab78-dc6f941d2ddd
-- title:
--   Integral Translate
-- statement:
--   Definitions and structural lemmas for Integral Translate, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/IntegralTranslate.lean

import Definitions.hex_53.hex_a1.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_RealPlaceImaginaryGeneratorReEqZero
import Definitions.hex_5a.hex_12.Def_Formalism_LocalToGlobal_IndefiniteReal_PHeisFC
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
open scoped ComplexOrder Pointwise
namespace Formalism.IndefR.Fock.Skew
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
end Formalism.IndefR.Fock.Skew
end



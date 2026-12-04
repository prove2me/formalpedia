-- Prove2me | Definitions.hex_d3.hex_93.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_InfPartSplitIdem
-- name    : Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_InfPartSplitIdem
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T01:34:35.6068+00:00
-- url     : https://prove2.me/theorems/d3936e03-d6ca-5265-bf77-490503437d74
-- title:
--   Inf Part Split Idem
-- statement:
--   Definitions and structural lemmas for Inf Part Split Idem, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/InfPartSplitIdem.lean

import Definitions.hex_62.hex_0c.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FrameInt
import Definitions.hex_ad.hex_d7.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemFin
import Definitions.hex_c3.hex_09.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_ConjPurelyImaginaryGenerator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Matrix NumberField
open scoped TensorProduct
namespace Formalism.IndefR.Fin
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
def finInc (D : D7) : Formalism.L2.Herm.Af D.host.F →ₗ[D.host.F] AF D.host.F where
  toFun a := pairA D.host.F 0 a
  map_add' a b := Prod.ext (show (0 : Ainf D.host.F) = 0 + 0 from (add_zero 0).symm) rfl
  map_smul' c a := Prod.ext (show (0 : Ainf D.host.F) = c • 0 from (smul_zero c).symm) rfl
def liftF (D : D7) : (Formalism.L2.Herm.Af D.host.F ⊗[D.host.F] D.host.E) →ₗ[D.host.F] AE D :=
  TensorProduct.map (finInc D) LinearMap.id
end Formalism.IndefR.Fin
end



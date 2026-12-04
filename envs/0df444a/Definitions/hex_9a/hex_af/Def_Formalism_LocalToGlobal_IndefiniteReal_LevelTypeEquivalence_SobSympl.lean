-- Prove2me | Definitions.hex_9a.hex_af.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_SobSympl
-- name    : Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_SobSympl
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T00:05:56.488698+00:00
-- url     : https://prove2.me/theorems/9aaf5a26-8999-55da-a2ac-d721f1cb414c
-- title:
--   Sob Sympl
-- statement:
--   Definitions and structural lemmas for Sob Sympl, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/SobSympl.lean

import Definitions.hex_3a.hex_20.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_SymplOHSmulRight
import Theorems.hex_4f.hex_ae.Thm_Formalism_IndefR_Eqv_cA_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
  IsDedekindDomain NumberField
open scoped TensorProduct
namespace Formalism.IndefR.Eqv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {S T : HSp D}
def cAlin (D : D7) : AE D →ₗ[AF D.host.F] AE D where
  toFun := cA D
  map_add' := fun x y => RingHom.map_add _ x y
  map_smul' := fun c z => cA_smul c z
end Formalism.IndefR.Eqv
end



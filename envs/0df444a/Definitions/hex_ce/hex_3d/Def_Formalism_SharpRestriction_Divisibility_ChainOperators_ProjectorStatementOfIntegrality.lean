-- Prove2me | Definitions.hex_ce.hex_3d.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_ProjectorStatementOfIntegrality
-- name    : Formalism_SharpRestriction_Divisibility_ChainOperators_ProjectorStatementOfIntegrality
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T11:47:59.686121+00:00
-- url     : https://prove2.me/theorems/ce3d6bc2-8850-53fa-a3f9-8355609c0a38
-- title:
--   Projector Statement Of Integrality
-- statement:
--   Definitions and structural lemmas for Projector Statement Of Integrality, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/ChainOperators/ProjectorStatementOfIntegrality.lean

import Definitions.hex_51.hex_44.Def_Formalism_SharpRestriction_Divisibility_ThetaNormsAndLinks
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions
namespace Formalism.MainNotions.DIV
def AIntO (D : D7) : Prop :=
  ∀ (i : D.ntw.Tw) (b : Bool), ∃ c : MonoidAlgebra (D.ntw.O i) (G0g D.nd),
    MonoidAlgebra.map (algebraMap (D.ntw.O i) (FractionRing (D.ntw.O i))).toAddMonoidHom c =
      ((D.what₂.restRowsFiniteGroupCard : ℕ) : FractionRing (D.ntw.O i)) • D.nexp.eAlg i b
end Formalism.MainNotions.DIV
end



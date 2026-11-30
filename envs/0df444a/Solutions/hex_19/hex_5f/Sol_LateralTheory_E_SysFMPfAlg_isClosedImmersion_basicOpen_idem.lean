-- Prove2me | solution 1 for LateralTheory.E.SysFMPfAlg.isClosedImmersion_basicOpen_idem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:13:56.198504+00:00
-- url     : https://prove2.me/submissions/9dd1fd33-2f90-4ad3-8abf-d7ce57c8021f

import Definitions.hex_9d.hex_7c.Def_Development_EtaleCohomology_EtaleSheaves_SysFMPf
import Definitions.hex_0e.hex_f1.Def_Development_EtaleCohomology_EtaleSheaves_SysFMPfAlg
import Theorems.hex_77.hex_62.Thm_LateralTheory_E_SysFMPfAlg_isClosed_basicOpen_idem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.E LateralTheory.E.SysFMPfAlg
open LateralTheory.E.BuildCut
open AlgebraicGeometry
namespace LateralTheory.E.SysFMPfAlg
theorem _root_.solution {X : Scheme.{0}} {s : Γ(X, ⊤)} (hs : IsIdempotentElem s) :
    IsClosedImmersion (X.basicOpen s).ι :=
  IsClosedImmersion.of_isPreimmersion _ (by rw [Scheme.Opens.range_ι]; exact isClosed_basicOpen_idem hs)
end LateralTheory.E.SysFMPfAlg

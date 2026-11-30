-- Prove2me | Definitions.hex_33.hex_4e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_HkEsymmSmul
-- name    : Formalism_SharpRestriction_GrowthBounds_MultisetValuation_HkEsymmSmul
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T14:35:36.962825+00:00
-- url     : https://prove2.me/theorems/334e6deb-580c-5f74-9c37-2121efb68efe
-- title:
--   Hk Esymm Smul
-- statement:
--   Definitions and structural lemmas for Hk Esymm Smul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/HkEsymmSmul.lean

import Definitions.hex_24.hex_5b.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_CoupledSumOfEntries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
variable {p : ℕ} [Fact p.Prime] (X : Sys p)
def eBe (v : X.Pl) (l : ℕ) : X.G.Kf :=
  MvPolynomial.eval (fun x : Fin (X.t + 1) => X.qh v x.val) (MvPolynomial.esymm (Fin (X.t + 1)) X.G.Kf l)
end Formalism.MainNotions.FormalGroupSystem.Pf



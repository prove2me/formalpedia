-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln03.Pf.zpEquiv_apply_symm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:25:36.685123+00:00
-- url     : https://prove2.me/submissions/afabbba9-f9b5-43a0-be2a-5a56120927fd

import Definitions.hex_7f.hex_94.Def_Formalism_SharpRestriction_LevelLetterCocycles_TeichOnto
import Definitions.hex_ad.hex_24.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfUTieRec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln03 Formalism.MainNotions.N.Ln03.Pf
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br Module IsLocalRing Formalism.MainNotions.N.Ln03
namespace Formalism.MainNotions.N.Ln03.Pf
theorem _root_.solution {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (h : p = q) (x : ℤ_[q]) :
    zpEquiv h (zpEquiv h.symm x) = x := by
  subst h
  rfl
end Formalism.MainNotions.N.Ln03.Pf

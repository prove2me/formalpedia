-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.tgTop_bij
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-09T18:41:09.7304+00:00
-- url     : https://prove2.me/submissions/65ee7822-88fd-4f07-a17e-be5c815f29da

import Definitions.hex_dc.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_RestSegCore
import Definitions.hex_60.hex_a9.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_TgProdPlaces
import Theorems.hex_1a.hex_e7.Thm_Formalism_MainNotions_ColumnSystems_Pf_tgTop_inj
import Theorems.hex_bf.hex_b0.Thm_Formalism_MainNotions_ColumnSystems_Pf_tgTop_surj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (X : Loc) (h2 : 2 ≤ numSeg X.TT) : Function.Bijective (tgTop X) :=
  ⟨tgTop_inj X, tgTop_surj X h2⟩
end Formalism.MainNotions.ColumnSystems.Pf

-- Prove2me | solution 1 for Formalism.L2.DIV.lc_iInf_locP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T08:12:38.45605+00:00
-- url     : https://prove2.me/submissions/b896e474-fe63-408e-b839-cfdc45d69a68

import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_2f.hex_54.Def_Formalism_LocalToGlobal_Columns_LocWLemmas
import Definitions.hex_4b.hex_36.Def_Lemmata_GeneralBFactSecondBisAlt_Imports
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
import Theorems.hex_67.hex_5f.Thm_Formalism_L2_DIV_lc_le_locP
import Theorems.hex_98.hex_79.Thm_Formalism_L2_DIV_lc_le_of_le_locP

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions Formalism.L2.Col
variable {K : Type} [Field K] [NumberField K] {W : Type} [AddCommGroup W] [Module (𝓞 K) W]
namespace Formalism.L2.DIV
theorem _root_.solution (T : Submodule (𝓞 K) W) :
    ⨅ w : HeightOneSpectrum (𝓞 K), Formalism.HermitianLatticesTheory.localization₂ w.asIdeal T = T :=
  le_antisymm (lc_le_of_le_locP fun w => iInf_le _ w) (le_iInf fun w => lc_le_locP w T)
end Formalism.L2.DIV

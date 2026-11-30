-- Prove2me | solution 1 for Formalism.L2.DIV.lc_ne_zero_of_notMem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T06:03:36.344578+00:00
-- url     : https://prove2.me/submissions/5499a710-2346-4615-8d57-361726ff8af3

import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_2f.hex_54.Def_Formalism_LocalToGlobal_Columns_LocWLemmas
import Definitions.hex_4b.hex_36.Def_Lemmata_GeneralBFactSecondBisAlt_Imports
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds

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
theorem _root_.solution (w : HeightOneSpectrum (𝓞 K)) {s : 𝓞 K} (hs : s ∉ w.asIdeal) : s ≠ 0 :=
  fun h => hs (h ▸ w.asIdeal.zero_mem)
end Formalism.L2.DIV

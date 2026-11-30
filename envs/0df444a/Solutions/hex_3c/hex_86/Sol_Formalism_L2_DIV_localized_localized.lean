-- Prove2me | solution 1 for Formalism.L2.DIV.localized_localized
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T08:48:01.176182+00:00
-- url     : https://prove2.me/submissions/b8462030-5dad-4759-9411-685cdc0bf8b6

import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_2f.hex_54.Def_Formalism_LocalToGlobal_Columns_LocWLemmas
import Definitions.hex_4b.hex_36.Def_Lemmata_GeneralBFactSecondBisAlt_Imports
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
import Theorems.hex_5b.hex_97.Thm_Formalism_L2_DIV_lc_mul_notMem
import Theorems.hex_67.hex_5f.Thm_Formalism_L2_DIV_lc_le_locP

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
theorem _root_.solution (w : HeightOneSpectrum (𝓞 K)) (L : Submodule (𝓞 K) W) :
    Formalism.HermitianLatticesTheory.localization₂ w.asIdeal (Formalism.HermitianLatticesTheory.localization₂ w.asIdeal L) = Formalism.HermitianLatticesTheory.localization₂ w.asIdeal L := by
  refine le_antisymm ?_ (lc_le_locP w _)
  rintro x ⟨s, hs, t, ht, hx⟩
  exact ⟨t * s, lc_mul_notMem w ht hs, by rwa [mul_smul]⟩
end Formalism.L2.DIV

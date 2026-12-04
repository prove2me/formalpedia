-- Prove2me | solution 1 for GlobalTheory.CobDefect.formalGroupLawCoboundaryOne_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T02:01:26.535522+00:00
-- url     : https://prove2.me/submissions/282eafe3-62de-4f4d-a348-9ba69a8db98a

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_24.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHomNmulOfIsLawStatement
import Definitions.hex_85.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupLawCoboundaryOneSubstOfEndomorphism
import Theorems.hex_0d.hex_da.Thm_GlobalTheory_CobDefect_hasSubst_cc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog
open GlobalTheory GlobalTheory.CobDefect
variable {R S : Type} [CommRing R] [CommRing S] {d : ℕ}
namespace GlobalTheory.CobDefect
theorem _root_.solution (μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) R) (hμ : ∀ i, constantCoeff (μ i) = 0)
    (f g : MvPowerSeries (Fin d) R) : cob1 μ (f - g) = cob1 μ f - cob1 μ g := by
  unfold cob1 inL inR
  rw [subst_sub (hasSubst_cc hμ), subst_sub (hasSubst_cc fun _ => constantCoeff_X _),
    subst_sub (hasSubst_cc fun _ => constantCoeff_X _)]
  abel
end GlobalTheory.CobDefect

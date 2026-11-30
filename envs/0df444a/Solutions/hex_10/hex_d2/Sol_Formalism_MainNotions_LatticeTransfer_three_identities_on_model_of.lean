-- Prove2me | solution 1 for Formalism.MainNotions.LatticeTransfer.three_identities_on_model_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:07:43.775137+00:00
-- url     : https://prove2.me/submissions/14f91849-81fa-4a8d-8086-15845f7d6ac4

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_52.hex_7f.Def_Formalism_DegreeFormula_FlagDegFormula
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_99.hex_c7.Def_Formalism_SharpRestriction_Divisibility_PrinLevClass
import Definitions.hex_c9.hex_08.Def_Formalism_SharpRestriction_Divisibility_LatticeTransfer

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MvPolynomial Finset
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.LatticeTransfer
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.DegreeFormula
variable (D : D7) (XD : DivX D) (T : Loc D XD)
  (S : letI := D.host.cmStar; HSpace D.host.E) (κ : XD.Lev)
namespace Formalism.MainNotions.LatticeTransfer
theorem _root_.solution (h : adm6 D XD T S κ) : ThreeIdentitiesOnModel D XD T S κ := by
  intro p _
  refine ⟨fun la => XD.htMdl S κ p la, ?_, ?_, ?_⟩
  · intro Sx R τ0 τ' hτ i i' hi G hG
    exact h.1 Sx R p _ τ0 τ' hτ i i' hi G hG
  · intro Sx R τ0 τ' hτ i i' hi G hG
    exact h.2.1 Sx R p _ τ0 τ' hτ i i' hi G hG
  · intro Sx R k m hk hm G hG
    exact h.2.2 Sx R p _ k m hk hm G hG
end Formalism.MainNotions.LatticeTransfer

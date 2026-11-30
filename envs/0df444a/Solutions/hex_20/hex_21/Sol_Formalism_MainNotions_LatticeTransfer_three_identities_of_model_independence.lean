-- Prove2me | solution 1 for Formalism.MainNotions.LatticeTransfer.three_identities_of_model_independence
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:07:41.135622+00:00
-- url     : https://prove2.me/submissions/7324d357-0cd4-4f3b-8163-cc1b063392fa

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
theorem _root_.solution (h : ThreeIdentitiesOnModel D XD T S κ) (ht : ModInd D XD T S κ) : adm6 D XD T S κ := by
  refine ⟨?_, ?_, ?_⟩
  · intro Sx R p _ z τ0 τ' hτ i i' hi G hG
    obtain ⟨z0, h1, -, -⟩ := h p
    rw [h1 Sx R τ0 τ' hτ i i' hi G hG]
    congr 1
    refine Finset.sum_congr rfl (fun la _ => ?_)
    rw [(ht p la (z0 la) (z la)).1 τ0 (τ' la) (hτ la) (i la) G hG]
    rfl
  · intro Sx R p _ z τ0 τ' hτ i i' hi G hG
    obtain ⟨z0, -, h2, -⟩ := h p
    rw [h2 Sx R τ0 τ' hτ i i' hi G hG]
    congr 1
    refine Finset.sum_congr rfl (fun la _ => ?_)
    rw [(ht p la (z0 la) (z la)).2.1 τ0 (τ' la) (hτ la) (i la) G hG]
    rfl
  · intro Sx R p _ z k m hk hm G hG
    obtain ⟨z0, -, -, h3⟩ := h p
    rw [h3 Sx R k m hk hm G hG]
    congr 1
    refine Finset.sum_congr rfl (fun la _ => ?_)
    rw [(ht p la (z0 la) (z la)).2.2 k m hk hm G hG]
    rfl
end Formalism.MainNotions.LatticeTransfer

-- Prove2me | solution 1 for UpperTheory.V.Loc.contAction_redRep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T01:16:11.323058+00:00
-- url     : https://prove2.me/submissions/ce361298-72f1-483f-b4c8-df675b5371e2

import Definitions.hex_29.hex_cc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_LocalPublishedTheorems
import Definitions.hex_7d.hex_b3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_TateDefs
import Theorems.hex_9e.hex_44.Thm_UpperTheory_V_Loc_redRep_mk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.Loc
open ReciprocityTheory.Gal
namespace UpperTheory.V.Loc
theorem _root_.solution {l : ℕ} [Fact l.Prime] {G : Type} [Group G] [TopologicalSpace G] {n : ℕ}
    {ρ : Representation ℤ_[l] G (Fin n → ℤ_[l])} (h : ContAction ρ) (m : ℕ) : ContAction (redRep ρ m) := by
  unfold ReciprocityTheory.Gal.ContAction at h ⊢
  rw [← (IsOpenQuotientMap.id.prodMap (lSub l (Fin n → ℤ_[l]) m).isOpenQuotientMap_mkQ).continuous_comp_iff]
  refine ((lSub l (Fin n → ℤ_[l]) m).continuous_mkQ.comp h).congr ?_
  intro p
  exact (redRep_mk ρ m p.1 p.2).symm
end UpperTheory.V.Loc

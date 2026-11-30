-- Prove2me | solution 1 for GlobalTheory.Ggeo.WpKInv.H0_weight_part_eq_bot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T16:37:30.450225+00:00
-- url     : https://prove2.me/submissions/e6e22b0c-4178-4c5d-8682-321ae6c62507

import Mathlib
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_54.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeightRegularOfExt
import Definitions.hex_e6.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_H0WeightPartNoInvariants
import Theorems.hex_23.hex_a4.Thm_GlobalTheory_Ggeo_WpKInv_toPi_WpK

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.Ggeo GlobalTheory.Ggeo.WpKInv
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂)
namespace GlobalTheory.Ggeo.WpKInv
theorem _root_.solution :
    ∀ (R : Ranks) (H : Host R) (what₂ : Rows.Data R) (N : NData R H what₂) (i : N.Loc)
      (ρ : G H.E N.Om →* GL (Fin R.r) (N.O i)) (Dg : Subgroup (G H.E N.Om)),
      GlobalTheory.IndefiniteRowSideFullHecke.NoLocalInvariantsRankParts.NoInv Dg (GlobalTheory.IndefiniteRowSideFullHecke.NoLocalInvariantsRankParts.matW N i ρ) →
        H0 ((Formalism.MainNotions.N.Glob.WpK N i ρ).comp Dg.subtype) = ⊥ := by
  intro R H what₂ N i ρ Dg h
  rw [eq_bot_iff]
  intro t ht
  rw [Submodule.mem_bot]
  have ht' : ∀ g ∈ Dg, Glob.WpK N i ρ g t = t := fun g hg =>
    (Representation.mem_invariants _ t).1 ht ⟨g, hg⟩
  have h0 : toPi N i t = 0 := h _ fun g hg => by rw [← toPi_WpK, ht' g hg]
  exact (toPi N i).map_eq_zero_iff.1 h0
end GlobalTheory.Ggeo.WpKInv

-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZeroCocycleSection_val_step_ebe59d7121bf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T07:56:32.4222+00:00
-- url     : https://prove2.me/submissions/4c847247-d877-4b95-9d86-7e3fa3649db3

import Mathlib
import Definitions.hex_70.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsZeroCocycleSection
import Definitions.hex_93.hex_cd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PZeroCocycleSection
import Theorems.hex_12.hex_29.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZeroCocycleSection_chartCell_good_3e91037a10cd
import Theorems.hex_7e.hex_98.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZeroCocycleSection_val_eq_of_isRep_f97263fd6052
import Theorems.hex_cf.hex_76.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZeroCocycleSection_val_step_lt_de790d204175

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.ZeroCocycleSection
set_option linter.unusedSectionVars false
open GenOnFibres
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {Ω : Type} [Field Ω] {y : (Σ k, ι k) → Ω}
variable [LinearOrder K] [∀ k, LinearOrder (ι k)]
variable {a : K → ℤ} {v : KH.CechC ℤ ι (MRing ι ⧸ idealOver y ℤ) 0}
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.ZeroCocycleSection
theorem _root_.solution (hz : KH.cechD ℤ ι _ 0 v = 0) {c d : ∀ k, ι k}
    (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) (hd : ∀ k, y ⟨k, d k⟩ ≠ 0) (k0 : K) (hcd : ∀ k ≠ k0, c k = d k) {s t : Ω}
    (hs : IsRep y ℤ (KH.cellMon ℤ (chartCell c).1) (v (chartCell c)) c s a)
    (ht : IsRep y ℤ (KH.cellMon ℤ (chartCell d).1) (v (chartCell d)) d t a) : s = t := by
  rcases lt_trichotomy (c k0) (d k0) with h | h | h
  · exact val_step_lt hz hc hd k0 hcd h hs ht
  · have e : c = d := funext fun k => by
      by_cases hk : k = k0
      · subst hk; exact h
      · exact hcd k hk
    subst e
    exact val_eq_of_isRep (chartCell_good hc) hc hc hs ht
  · exact (val_step_lt hz hd hc k0 (fun k hk => (hcd k hk).symm) h ht hs).symm
end GroundTheory.Heights₂.Heights.HilbertSamuel.ZeroCocycleSection

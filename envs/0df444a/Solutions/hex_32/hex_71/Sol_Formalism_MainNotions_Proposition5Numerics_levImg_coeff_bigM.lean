-- Prove2me | solution 1 for Formalism.MainNotions.Proposition5Numerics.levImg_coeff_bigM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T21:00:34.47202+00:00
-- url     : https://prove2.me/submissions/187327ce-be03-4510-bdae-ed4b82d06f56

import Definitions.hex_ec.hex_d2.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_NoMonMultideg
import Definitions.hex_3f.hex_8c.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_LevImgCoeffBigM
import Theorems.hex_1c.hex_3d.Thm_Formalism_MainNotions_Proposition5Numerics_levImg_coeff
import Theorems.hex_a5.hex_87.Thm_Formalism_MainNotions_Proposition5Numerics_bigM_inBlock
import Theorems.hex_36.hex_d7.Thm_Formalism_MainNotions_Proposition5Numerics_bigM_inLow
import Theorems.hex_92.hex_cb.Thm_Formalism_MainNotions_Proposition5Numerics_bigM_noMon
import Theorems.hex_6a.hex_9a.Thm_Formalism_MainNotions_Proposition5Numerics_bigM_plMon
import Theorems.hex_a4.hex_65.Thm_Formalism_MainNotions_Proposition5Numerics_eq_bigM


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords
variable {n' r K m : ℕ} [NeZero n'] (Fr : Frames n' r) (p : ℕ) (O : Type) [CommRing O] [IsDomain O]
  (hk : m + 1 = r + K) {J : ℕ} [NeZero J] (nL : ZMod J → ℕ)
variable {Fr p O hk nL}
namespace Formalism.MainNotions.Proposition5Numerics
theorem _root_.solution (hp : 0 < p) (hinj : Function.Injective fun x : TL J nL r => posOf n' (posTL Fr x))
    (G : MvPolynomial (TV n' (m + 1)) (KK O))
    (hz : ∀ mo ∈ G.support, ∀ w, w ∉ Set.range (tvar Fr hk nL) → mo w = 0)
    (rho : TL J nL r × Fin (r + K) → ℕ) (hrho : ∀ x c, rho (x, c) < lowP Fr p x) (dPl dNo : TL J nL r → ℕ)
    (bp : TL J nL r × Fin r →₀ ℕ) (bn : TL J nL r × Fin K →₀ ℕ)
    (h1 : ∀ x, multideg bp x = dPl x) (h2 : ∀ x, multideg bn x = dNo x) :
    ((levImg Fr p hk nL rho dPl dNo G).coeff bp).coeff bn = G.coeff (bigM Fr p hk nL rho bp bn) := by
  have hpl := bigM_plMon (hk := hk) hp hinj rho hrho bp bn
  have hno := bigM_noMon (hk := hk) hp hinj rho hrho bp bn
  rw [levImg_coeff]
  refine (Finset.sum_eq_single (bigM Fr p hk nL rho bp bn) ?_ ?_).trans ?_
  · intro mo hmo hne
    rw [if_neg]
    rintro ⟨e1, e2⟩
    apply hne
    obtain ⟨hmo1, hlow, -⟩ := Finset.mem_filter.mp hmo
    rw [eq_bigM hinj rho mo (hz mo hmo1) hlow, e1, e2]
  · intro hnot
    rw [if_pos ⟨hpl, hno⟩]
    by_contra hc
    exact hnot (Finset.mem_filter.mpr ⟨mem_support_iff.mpr hc, bigM_inLow (hk := hk) hinj rho hrho bp bn,
      bigM_inBlock (hk := hk) hp hinj rho hrho bp bn dPl dNo h1 h2⟩)
  · rw [if_pos ⟨hpl, hno⟩]
end Formalism.MainNotions.Proposition5Numerics

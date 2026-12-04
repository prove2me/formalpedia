-- Prove2me | solution 1 for Formalism.MainNotions.TestSideCounting.one_sided_lemma4_realisable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T15:13:10.998154+00:00
-- url     : https://prove2.me/submissions/2480b3b9-dd5f-4ed3-ad0e-1526c2cfb75c

import Definitions.hex_a5.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_TestSideExplicitIdentification
import Definitions.hex_a4.hex_cb.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_OneSidedLemma4OfAdmittedTheoremII
import Definitions.hex_84.hex_54.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_OneSidedLemma4Realisable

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
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14
open Formalism.L2.G.Model (kapR)
namespace Formalism.MainNotions.TestSideCounting
theorem _root_.solution (D : Formalism.BasicNotions.D7) (CLa CD Csz : ℝ) (h6 : OneSidedLemma4 D CLa CD Csz) {p n' r K : ℕ} [Fact p.Prime] [NeZero n']
    [NeZero r] [NeZero K] (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra (WF p n') O]
    (S : UniformizedDVR p O) (hO : OHyp p n' O S) {k : ℕ} (hk : k = r + K) (hH : CommonHypotheses p n' r k) (Fr : Frames n' r)
    (L₁ N₁ G' : ℕ) (hV : Fr.Valid L₁ N₁) (hT : TwistBound p Fr (p ^ G')) (deg : Fin n' → ℕ) (a : ℕ) (Y : ℝ)
    (c0 c'' cStar : ℕ) (Dd : ℝ) (hII : HypII CLa CD Csz p Fr k L₁ N₁ G' deg a Y c0 c'' cStar Dd)
    (g : Matrix (Fin k) (Fin k) (WF p n')) (hg : IsGLW g) (o : ℕ) (sig : MvPolynomial (TV n' k) (KK O))
    (hs : OneSidedLemma4Element p K O Fr N₁ G' (cPrime n' r Fr.TT.card c0 c'' cStar) deg Y hk o sig) :
    Realisable p n' S.w n' r g (cPrime n' r Fr.TT.card c0 c'' cStar) o sig := by
  subst hk
  obtain ⟨n, obd, xi, dd, mon, h1, h2, h3, h4, h5, rfl⟩ := hs
  have hren : rename (castVK (n' := n') (rfl : r + K = r + K)) (monPh O K p Fr mon xi) = monPh O K p Fr mon xi := by
    have : (castVK (n' := n') (rfl : r + K = r + K)) = id := by
      funext v
      rfl
    rw [this, rename_id_apply]
  rw [hren]
  exact h6 p n' r K O S hO hH Fr L₁ N₁ G' hV hT deg a Y c0 c'' cStar Dd hII g hg n obd xi dd h1 h2 mon h3 h4 o h5
end Formalism.MainNotions.TestSideCounting

-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.normSq_U_of_fd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T12:13:24.383799+00:00
-- url     : https://prove2.me/submissions/1534078d-2336-4c9f-b7d4-d337eda51763

import Mathlib
import Definitions.hex_da.hex_9a.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_Statement
import Definitions.hex_28.hex_28.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_OrderOfSignGroupDvdTwo
import Definitions.hex_aa.hex_5a.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_CardTrivialFirstComponent
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_5a.hex_b3.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PLinkThU
import Theorems.hex_91.hex_16.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_dens_U
import Theorems.hex_c1.hex_71.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_dens_periodic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric MeasureTheory
open scoped Pointwise
variable {D : D7} {N N' : ℕ}
namespace Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
theorem _root_.solution (T : Tor D) (La' : AddSubgroup (VC D N N')) [Countable La']
    (hfd : ∃ Fd : Set (VC D N N'), IsAddFundamentalDomain La' Fd volume)
    (G : VC D N N' → ℂ) (hG : G ∈ ThSp D T La') (x : VC D N N') :
    normSq D T La' (U D T x G) = normSq D T La' G := by
  have hF := Classical.epsilon_spec hfd
  show (⨍ z in _, dens D T (U D T x G) z) = ⨍ z in _, dens D T G z
  simp_rw [dens_U]
  set F := Classical.epsilon fun Fd : Set (VC D N N') => IsAddFundamentalDomain La' Fd volume
  have hper : ∀ (g : La') (z : VC D N N'), dens D T G ((g +ᵥ z) + x) = dens D T G (z + x) := by
    intro g z
    show dens D T G ((g : VC D N N') + z + x) = dens D T G (z + x)
    rw [show (g : VC D N N') + z + x = z + x + g by abel]
    exact dens_periodic T La' G hG g g.2 (z + x)
  have h1 : ∫ z in F, dens D T G (z + x) = ∫ z in (-x) +ᵥ F, dens D T G (z + x) :=
    hF.setIntegral_eq (hF.vadd_of_comm (-x)) hper
  have h2 : ∫ z in (-x) +ᵥ F, dens D T G (z + x) = ∫ z in F, dens D T G z := by
    rw [← Set.preimage_vadd]
    simp_rw [add_comm _ x]
    exact (measurePreserving_vadd x volume).setIntegral_preimage_emb
      (MeasurableEquiv.vadd x).measurableEmbedding (dens D T G) F
  rw [setAverage_eq, setAverage_eq, h1, h2]
end Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity

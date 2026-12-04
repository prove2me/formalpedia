-- Prove2me | solution 1 for GlobalTheory.DerivExt.good_sSup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:58:02.644063+00:00
-- url     : https://prove2.me/submissions/11e2a995-3a2a-4de7-97d3-b65ae5dd6cd8

import Mathlib
import Definitions.hex_a1.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEulerContraction
import Definitions.hex_80.hex_b1.Def_Development_WeilBound_CoreStatements_PublishedTheorems_NadelVanishingPairs_NadelVanishingLemmas_ExistsDerivationNonPthPower
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_f0.hex_44.Thm_GlobalTheory_Cris_Thick_Hom_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.LogDR
open GlobalTheory GlobalTheory.DerivExt
open TrivSqZeroExt
variable {K : Type} [Field K]
namespace GlobalTheory.DerivExt
theorem _root_.solution (p : ℕ) (f : K) (c : Set (Subring (TrivSqZeroExt K K)))
    (hc : c ⊆ {R | Good p f R}) (hch : IsChain (· ≤ ·) c) (y : Subring (TrivSqZeroExt K K))
    (hy : y ∈ c) : Good p f (sSup c) ∧ ∀ z ∈ c, z ≤ sSup c := by
  have hne : c.Nonempty := ⟨y, hy⟩
  have hdir : DirectedOn (· ≤ ·) c := hch.directedOn
  have mem : ∀ x, x ∈ sSup c ↔ ∃ s ∈ c, x ∈ s := fun x => Subring.mem_sSup_of_directedOn hne hdir
  have le : ∀ z ∈ c, z ≤ sSup c := fun z hz => le_sSup hz
  refine ⟨⟨?_, ?_, ?_, ?_⟩, le⟩
  · intro r hr h
    obtain ⟨s, hs, hrs⟩ := (mem r).1 hr
    exact (show Good p f s from hc hs).1 r hrs h
  · intro g
    exact le y hy ((show Good p f y from hc hy).2.1 g)
  · intro r hr h
    obtain ⟨s, hs, hrs⟩ := (mem r).1 hr
    obtain ⟨t, ht, hrt⟩ := (show Good p f s from hc hs).2.2.1 r hrs h
    exact ⟨t, le s hs ht, hrt⟩
  · exact le y hy (show Good p f y from hc hy).2.2.2
end GlobalTheory.DerivExt

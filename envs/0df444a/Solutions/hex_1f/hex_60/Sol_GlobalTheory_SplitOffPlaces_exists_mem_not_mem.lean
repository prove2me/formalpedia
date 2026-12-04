-- Prove2me | solution 1 for GlobalTheory.SplitOffPlaces.exists_mem_not_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T11:43:26.227195+00:00
-- url     : https://prove2.me/submissions/b660284b-e212-4931-9f09-002ffc39bcc5

import Mathlib
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_ad.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMemNotMem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S IsDedekindDomain NumberField Formalism.L2.Theta Formalism.L2.NTheta Formalism.IndefR.Mult
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory
open GlobalTheory.SplitOffPlaces
open Formalism.L2.Col Formalism.HermitianLatticesTheory
namespace GlobalTheory.SplitOffPlaces
theorem _root_.solution {A : Type} [CommRing A] [IsDedekindDomain A] {Q P P' : HeightOneSpectrum A}
    (h : Q ≠ P) (h' : Q ≠ P') : ∃ x ∈ Q.asIdeal, x ∉ P.asIdeal ∧ x ∉ P'.asIdeal := by
  by_contra hc
  have hs : (Q.asIdeal : Set A) ⊆ (P.asIdeal : Set A) ∪ (P'.asIdeal : Set A) := by
    intro x hx
    by_contra hx'
    exact hc ⟨x, hx, fun h1 => hx' (Or.inl h1), fun h1 => hx' (Or.inr h1)⟩
  rcases Ideal.subset_union.1 hs with h1 | h1
  · exact h (HeightOneSpectrum.ext (Q.isMaximal.eq_of_le P.isPrime.ne_top h1))
  · exact h' (HeightOneSpectrum.ext (Q.isMaximal.eq_of_le P'.isPrime.ne_top h1))
end GlobalTheory.SplitOffPlaces

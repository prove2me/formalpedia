-- Prove2me | solution 1 for GlobalTheory.IndEtaleUnion.isIndEtale_of_forall_finset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T01:08:54.689897+00:00
-- url     : https://prove2.me/submissions/6e47e83b-d2d0-43f8-aead-47ffe7488ff9

import Mathlib
import Definitions.hex_60.hex_57.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_ProjectiveSpaceOverSpec
import Definitions.hex_d0.hex_92.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsIndEtaleOfForallFinset
import Theorems.hex_90.hex_53.Thm_GlobalTheory_IndEtaleUnion_isDirected

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits
noncomputable section
open GlobalTheory GlobalTheory.IndEtaleUnion
variable (A S : Type) [CommRing A] [CommRing S] [Algebra A S]
variable {A S}
namespace GlobalTheory.IndEtaleUnion
theorem _root_.solution (A S : Type) [CommRing A] [CommRing S] [Algebra A S]
    (h : ∀ s : Finset S, ∃ T : Subalgebra A S, Algebra.Etale A T ∧ (s : Set S) ⊆ T) :
    GlobalTheory.IndefiniteRowSideFullHecke.ProjectiveSpaceOverSpec.IsIndEtale (algebraMap A S) := by
  haveI := isDirected h
  haveI : Nonempty (EtaleSub A S) := by
    obtain ⟨T, hT, -⟩ := h ∅
    exact ⟨⟨T, hT⟩⟩
  haveI : IsFiltered (EtaleSub A S) := inferInstance
  refine ⟨EtaleSub A S, inferInstance, inferInstance, diagram A S, fromBase A S, toTop A S,
    ?_, fun T => ⟨RingHom.etale_algebraMap.2 T.2, rfl⟩⟩
  haveI : ReflectsColimit (diagram A S) (forget CommRingCat.{0}) :=
    reflectsColimit_of_reflectsIsomorphisms _ _
  refine isColimitOfReflects (forget CommRingCat.{0}) ?_
  refine Types.FilteredColimit.isColimitOf' _ _ (fun x => ?_) (fun T x y hxy => ?_)
  · obtain ⟨T, hT, hx⟩ := h {(x : S)}
    exact ⟨⟨T, hT⟩, ⟨x, hx (by simp)⟩, rfl⟩
  · have : x = y := Subtype.ext hxy
    exact ⟨T, 𝟙 T, by rw [this]⟩
end GlobalTheory.IndEtaleUnion

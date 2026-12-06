-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.GE.ArtinRees.le_of_secs_basicOpen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T18:46:16.302544+00:00
-- url     : https://prove2.me/submissions/5cff3c64-7c0b-4347-a599-e3e5c52ee5be

import Mathlib
import Definitions.hex_b2.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowSubSuccLe
import Definitions.hex_1b.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubobjectLeIffAffineSections
import Definitions.hex_e0.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecsMapArrow
import Definitions.hex_ce.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdealPowerSubobjectSections
import Definitions.hex_d7.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubobjectPullbackSections
import Definitions.hex_0c.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArtinReesSubobject
import Theorems.hex_ae.hex_27.Thm_GlobalTheory_CompanionTheory_GE_ArtinRees_hom_eq_zero_of_basis

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.ArtinRees
variable {X : Scheme.{0}}
namespace GlobalTheory.CompanionTheory.GE.ArtinRees
theorem _root_.solution {E : X.Modules} (S T : Subobject E) (t : Set X.affineOpens)
    (ht : ∀ x : X, ∃ U ∈ t, x ∈ (U : X.Opens))
    (h : ∀ U ∈ t, ∀ f : Γ(X, (U : X.Opens)), secs S (X.basicOpen f) ⊆ secs T (X.basicOpen f)) :
    S ≤ T := by
  have h0 : S.arrow ≫ cokernel.π T.arrow = 0 := by
    refine hom_eq_zero_of_basis _
      (fun B ↦ ∃ U ∈ t, ∃ f : Γ(X, (U : X.Opens)), B = X.basicOpen f) ?_ ?_
    · intro W x hx
      obtain ⟨U, hU, hxU⟩ := ht x
      obtain ⟨f, hfW, hxf⟩ := U.2.exists_basicOpen_le (V := W) ⟨x, hx⟩ hxU
      exact ⟨X.basicOpen f, ⟨U, hU, f, rfl⟩, hfW, hxf⟩
    · rintro B ⟨U, hU, f, rfl⟩ s
      obtain ⟨y, hy⟩ := h U hU f ⟨s, rfl⟩
      have hz : (T.arrow ≫ cokernel.π T.arrow).app (X.basicOpen f) y = 0 := by
        rw [cokernel.condition]; rfl
      change (cokernel.π T.arrow).app _ (S.arrow.app _ s) = 0
      rw [← hy]
      exact hz
  refine Subobject.le_of_comm (Abelian.monoLift T.arrow S.arrow h0) ?_
  exact Abelian.monoLift_comp _ _ _
end GlobalTheory.CompanionTheory.GE.ArtinRees

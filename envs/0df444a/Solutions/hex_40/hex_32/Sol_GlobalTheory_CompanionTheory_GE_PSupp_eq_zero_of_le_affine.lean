-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GE.PSupp.eq_zero_of_le_affine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T19:46:47.242709+00:00
-- url     : https://prove2.me/submissions/b48edde4-0e80-4803-8327-0fdfbee7bdb4

import Mathlib
import Definitions.hex_e1.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformVanishing
import Definitions.hex_61.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubsetOfClosedFibre
import Definitions.hex_94.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArtinReesClosedSystem
import Definitions.hex_c5.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SectionsEqUnivOffBadSupport
import Theorems.hex_cf.hex_a4.Thm_GlobalTheory_CompanionTheory_GE_PSupp_eq_zero_basicOpen_of_affine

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
set_option maxSynthPendingDepth 1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.PSupp
noncomputable section
variable {X : Scheme.{0}}
namespace GlobalTheory.CompanionTheory.GE.PSupp
theorem _root_.solution (F : X.Modules) [F.IsQuasicoherent] {V W : X.Opens}
    (hV : IsAffineOpen V) (h0 : ∀ s : Γ(F, V), s = 0) (hW : W ≤ V) (m : Γ(F, W)) : m = 0 := by
  refine TopCat.Sheaf.eq_of_locally_eq' (⟨F.presheaf, F.isSheaf⟩ : TopCat.Sheaf Ab X)
    (fun i : {f : Γ(X, V) // X.basicOpen f ≤ W} => X.basicOpen i.1) W
    (fun i => homOfLE i.2) ?_ m 0 ?_
  · intro x hx
    obtain ⟨f, hfW, hxf⟩ := hV.exists_basicOpen_le (V := W) ⟨x, hx⟩ (hW hx)
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨f, hfW⟩, hxf⟩
  · intro i
    rw [map_zero]
    exact eq_zero_basicOpen_of_affine F hV h0 i.1 _
end GlobalTheory.CompanionTheory.GE.PSupp

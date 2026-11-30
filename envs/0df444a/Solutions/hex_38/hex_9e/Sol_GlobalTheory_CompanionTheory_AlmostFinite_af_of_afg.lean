-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.AlmostFinite.af_of_afg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:59:18.716539+00:00
-- url     : https://prove2.me/submissions/491be119-0993-401d-b66f-17120bc9467f

import Mathlib
import Definitions.hex_4a.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_InclStd
import Definitions.hex_35.hex_62.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlmostFinitelyGeneratedSerreClass
import Theorems.hex_b0.hex_9d.Thm_GlobalTheory_CompanionTheory_AlmostFinite_AN_of_fg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AlmostFinite
variable {R : Type} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
namespace GlobalTheory.CompanionTheory.AlmostFinite
theorem _root_.solution {I : Ideal R} {c : R} (hI : I.FG) (hnil : IsNilpotent I)
    (hc : ∀ x : R, x ∉ I → ∃ n : ℕ, c ^ n ∈ Ideal.span {x} ⊔ I)
    (hM : AFG c M) (N : Submodule R M) : AF c N := by
  obtain ⟨n, F, hF, hn⟩ := hM
  obtain ⟨m, G, hG, hGle, hm⟩ := AN.of_fg hI hnil hc hF (N ⊓ F) inf_le_right
  refine ⟨m + n, G, hG, hGle.trans inf_le_left, fun x hx => ?_⟩
  have h := hm _ (⟨N.smul_mem _ hx, hn x⟩ : c ^ n • x ∈ N ⊓ F)
  rwa [← mul_smul, ← pow_add] at h
end GlobalTheory.CompanionTheory.AlmostFinite

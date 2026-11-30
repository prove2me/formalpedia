-- Prove2me | solution 1 for GlobalTheory.Published.PoitouTate.Model.exists_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:21:22.294026+00:00
-- url     : https://prove2.me/submissions/f83408f5-c258-439e-b89e-449af018e88c

import Mathlib
import Definitions.hex_27.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNineTermTransgressionZeroApply_433ca0b5d42a991a
import Definitions.hex_0a.hex_f3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CardH2GaussianField_d26bba19cb1ae273
import Theorems.hex_31.hex_b1.Thm_GlobalTheory_Published_PoitouTate_Model_exists_kummer
import Theorems.hex_a1.hex_68.Thm_GlobalTheory_Published_PoitouTate_Model_exists_unramified

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.PoitouTate GlobalTheory.Published.PoitouTate.Model
namespace GlobalTheory.Published.PoitouTate.Model
theorem _root_.solution {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω]
    [IsAlgClosure F Ω] {l : ℕ} [hl : Fact l.Prime] {r : ℕ} (hr : 0 < r) {ζ : Ω}
    (hζ : IsPrimitiveRoot ζ (l ^ r)) {A : ValuationSubring Ω} {v : HeightOneSpectrum (𝓞 F)}
    (hA : IsPlaceOver A v) :
    ∃ x : H2 (muLoc F l r A), ∀ inv, IsNormalised ζ A v inv → inv x = 1 := by
  obtain ⟨χ, h1, h2, h3, h4⟩ := exists_unramified hA (n := l ^ r) (Nat.one_lt_pow hr.ne' hl.out.one_lt)
  obtain ⟨ϖ, y, κ, z, a, b, c, d, e⟩ := exists_kummer hζ A v χ h1 h2
  exact ⟨Submodule.Quotient.mk z, fun inv h => h ϖ y κ χ z a b c d h1 h3 h4 e⟩
end GlobalTheory.Published.PoitouTate.Model

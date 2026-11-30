-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.N2.homKillsB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T10:12:08.504235+00:00
-- url     : https://prove2.me/submissions/2a633f4a-7faf-45a6-847c-d395e3d92396

import Definitions.hex_e8.hex_18.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_ExtensionCocycleProofs_GrothendieckTopDegree
import Definitions.hex_32.hex_23.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_ExtensionCocycleProofs_PhiOnto
import Definitions.hex_4b.hex_28.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_ExtensionCocycleProofs_LiftExistsSecondCase
import Theorems.hex_d2.hex_7e.Thm_Formalism_RepresentationBoundsCohomology_N2_kills_iff
import Theorems.hex_7c.hex_64.Thm_Formalism_RepresentationBoundsCohomology_N2_natCast_pow_smul
import Theorems.hex_fb.hex_8a.Thm_Formalism_RepresentationBoundsCohomology_N2_unit_lemma_case_b_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.N2
open Polynomial Formalism.CoboundaryTransfers
variable {ℓ : ℕ} [Fact ℓ.Prime] {A : Type} [CommRing A] [Algebra ℤ_[ℓ] A] {B : Base ℤ_[ℓ] A} {M : ℕ}
  {D D' : Type} [AddCommGroup D] [Module A D] [Module ℤ_[ℓ] D] [IsScalarTower ℤ_[ℓ] A D]
  [AddCommGroup D'] [Module A D'] [Module ℤ_[ℓ] D'] [IsScalarTower ℤ_[ℓ] A D']
namespace Formalism.RepresentationBoundsCohomology.N2
theorem _root_.solution {W : WachMod B M D} {W' : WachMod B M D'} (F : Hom W W') (u : ℤ_[ℓ]ˣ)
    (h : B.GammaX (u : ℤ_[ℓ])) (s a : ℕ) (hs : 1 ≤ s) (h2 : ℓ = 2 → 2 ≤ s)
    (hv : PadicInt.valuation ((u : ℤ_[ℓ]) - 1) = s) (hK : XKills F a) :
    ∀ n ∈ W'.N, ∃ n₁ ∈ W.N, F.f n₁ = ((ℓ : ℤ_[ℓ]) ^ eWB ℓ a s) • n := by
  have := unit_lemma_case_b_holds ℓ A (gbase B u h) D' (pairOfHom F u h) s a hs h2 hv ((kills_iff F u h _).2 hK)
  intro n hn
  obtain ⟨n₁, hn₁, e⟩ := (kills_iff F u h _).1 this n hn
  exact ⟨n₁, hn₁, by rw [e, natCast_pow_smul]⟩
end Formalism.RepresentationBoundsCohomology.N2

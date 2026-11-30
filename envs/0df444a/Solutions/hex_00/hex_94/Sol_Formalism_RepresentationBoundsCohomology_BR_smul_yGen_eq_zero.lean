-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.BR.smul_yGen_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:12:49.340016+00:00
-- url     : https://prove2.me/submissions/2295ddbe-36c3-4ce9-afc7-3f9a2e36d407

import Definitions.hex_74.hex_62.Def_Formalism_WachLatticeTwists_CoprimeLiftBounds_CoprimeLiftProofs_ImportsAlt
import Definitions.hex_59.hex_d7.Def_Formalism_WachLatticeTwists_CoprimeLiftBounds_CoprimeLiftProofs_SmulYGenEqZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.BR
open Formalism.NG
variable {A T' G : Type*} [Ring A] [CommRing T'] [Algebra T' A] [Group G]
namespace Formalism.RepresentationBoundsCohomology.BR
theorem _root_.solution (r : G →* A) (χ : G →* T'ˣ) (E e₁ : A) (δ : T') {ι : Type*} [DecidableEq ι]
    (D : ι → Subgroup G) (j : ι → ℕ) (Kc : ∀ l, Fin (j l) → G → A) (k0 : ι → G → A) (a : A) (g : G)
    (h : a * ycoc r χ E g = 0) : a • yGen r χ E e₁ δ D j Kc k0 g = 0 := by
  unfold yGen
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  convert Submodule.zero_mem _ using 1
  exact Prod.ext (Subtype.ext h) (smul_zero _)
end Formalism.RepresentationBoundsCohomology.BR

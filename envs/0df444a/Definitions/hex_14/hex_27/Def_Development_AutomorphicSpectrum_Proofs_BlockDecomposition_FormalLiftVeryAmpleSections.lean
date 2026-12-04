-- Prove2me | Definitions.hex_14.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormalLiftVeryAmpleSections
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormalLiftVeryAmpleSections
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T21:01:17.116354+00:00
-- url     : https://prove2.me/theorems/1427a616-7321-5656-b493-4423833fc81d
-- title:
--   Formal Lift Very Ample Sections
-- statement:
--   Definitions and structural lemmas for Formal Lift Very Ample Sections, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FormalLiftVeryAmpleSections.lean

import Mathlib
import Definitions.hex_2e.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubPairRight
import Definitions.hex_ea.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThickeningAffinePreimage
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.AbLaw PositivityTheory.FormalThickening
open GlobalTheory.ProjSpace GlobalTheory.QCoh.Qcqs GlobalTheory.Cartier GlobalTheory.CompanionTheory.FormalAlg GlobalTheory.CompanionTheory.FormalAlg.Lift
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.FormalAlg.Lift
variable {X X' : Scheme.{0}}
variable {R : Type} [CommRing R] (I : Ideal R)
variable (Y : ∀ e : ℕ, Over (Spec (CommRingCat.of (R ⧸ I ^ (e + 1)))))
  (β : ∀ e, (Y e).left ⟶ (Y (e + 1)).left)
  (hβ : ∀ e, IsPullback (β e) (Y e).hom (Y (e + 1)).hom (thickTrans R I e))
end GlobalTheory.CompanionTheory.FormalAlg.Lift



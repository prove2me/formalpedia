-- Prove2me | Definitions.hex_bc.hex_a8.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_TieDefs
-- name    : Formalism_SharpRestriction_GrowthBounds_HermitianTensor_TieDefs
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T13:46:09.270892+00:00
-- url     : https://prove2.me/theorems/bca83403-4ef3-5d2c-9bb9-23159736910a
-- title:
--   Tie Defs
-- statement:
--   Definitions and structural lemmas for Tie Defs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/TieDefs.lean

import Definitions.hex_6e.hex_d8.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_ModelIdentificationOfExplicitMap
import Definitions.hex_d9.hex_e1.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_ShapeCovering_CovWeyl
import Definitions.hex_1f.hex_ed.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_ShapeCovering_CovDet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames Formalism.GradedWeylDivisibility MvPolynomial
def ExplicitMapInjective : Prop := ∀ (K : Type) [Field K] (m : ℕ), 1 ≤ m → Function.Injective (PsiXY K m)
def ExplicitMapOntoTwoLetters : Prop :=
  ∀ (K : Type) [Field K] (m : ℕ), 1 ≤ m → ∀ (P Q : ℕ) x,
    x ∈ twoSp K m P Q ↔ ∃ f ∈ PolAB K (m + 1) P Q, PsiXY K m f = x
def TwoLetterLatticeGaussInverse : Prop :=
  ∀ (p n' : ℕ) (R : RS p n') (m : ℕ), 1 ≤ m → ∀ (g : Matrix (Fin (m + 1)) (Fin (m + 1)) R.Kf), IsUnit g.det →
    ∀ g' : GL (Fin (m + 1)) R.Kf, (g' : Matrix (Fin (m + 1)) (Fin (m + 1)) R.Kf) = g⁻¹ →
      ∀ (P Q : ℕ), ∀ f ∈ PolAB R.Kf (m + 1) P Q,
        PsiXY R.Kf m f ∈ twoLat R.O m P Q (colSpan R.O g) ↔ f ∈ latOf g' (GaussLat R.Ov.toSubring)
end Formalism.MainNotions.flipOneThree.Pf
end



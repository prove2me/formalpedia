-- Prove2me | Definitions.hex_49.hex_71.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PMonomialDegree
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PMonomialDegree
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T12:49:23.392867+00:00
-- url     : https://prove2.me/theorems/4971c2f9-f1ed-50fd-81b1-28470be397ed
-- title:
--   PMonomial Degree
-- statement:
--   Definitions and structural lemmas for PMonomial Degree, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PMonomialDegree.lean

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_dd.hex_c0.Def_ReciprocityTheory_GeometryOfNumbers_SphericalMonomials_ChiPSt
import Definitions.hex_89.hex_86.Def_ReciprocityTheory_GeometryOfNumbers_SphericalMonomials_SupStMonoNormSqPos
import Definitions.hex_bd.hex_ad.Def_ReciprocityTheory_GeometryOfNumbers_SphericalMonomials_GaussSt
import Definitions.hex_8d.hex_fb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ABridgeSt
import Definitions.hex_76.hex_29.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_CSandwichStE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory MeasureTheory Module
noncomputable section
namespace MonomialDegree
def blockEquiv (D : ℕ) : Fin (D + 1) ≃ Ix (Fin (D + 1)) where
  toFun i := ⟨(), i⟩
  invFun p := p.2
  left_inv _ := rfl
  right_inv _ := rfl
def monoForm (D n : ℕ) (i : Fin (Finset.Nat.antidiagonalTuple (D + 1) n).card) :
    MvPolynomial (Ix (Fin (D + 1))) ℚ :=
  map (Int.castRingHom ℚ) (rename (blockEquiv D) (monoZ (adtEnum D n i)))
def ptEquiv (D : ℕ) : (Fin (D + 1) → ℂ) ≃ᵐ (Ix (Fin (D + 1)) → ℂ) :=
  MeasurableEquiv.piCongrLeft (fun _ => ℂ) (blockEquiv D)
variable {Ω : Type} [Field Ω] {D : ℕ}
variable [CharZero Ω]
end MonomialDegree
end
end GroundTheory.Heights₂.Heights.HilbertSamuel



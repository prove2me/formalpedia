-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.EisSec.tri_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T20:26:29.480339+00:00
-- url     : https://prove2.me/submissions/32ce363b-b63b-47dd-b526-066c695dcf04

import Definitions.hex_f5.hex_78.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SiegelOneDescent_Descend2
import Definitions.hex_57.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TriangularLowerRightDiag

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField
open scoped NumberField.AdeleRing
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisSec
open PositivityTheory.RgEis PositivityTheory.RgEis.So GroundTheory.Global
variable {F E R : Type} [Field F] [NumberField F] [Field E] [Algebra F E] [CommRing R]
  {ι : Type} [Fintype ι] [DecidableEq ι] {A : Ad E R} {ε : ℤˣ}
variable [TopologicalSpace R] {ν : 𝔸[F] →+* R} {r : R → 𝔸[F]} {δ : Eˣ} {α : IdeleGroup F} {ω : HeckeCharacter F}
namespace GlobalTheory.CompanionTheory.EisSec
theorem _root_.solution {K : Type} [CommRing K] (S : Subring K) {a b : K} (ha : a ∈ S) (hb : b ∈ S) (x y : ι ⊕ ι) :
    (tri a b : Matrix (ι ⊕ ι) (ι ⊕ ι) K) x y ∈ S := by
  rcases x with x | x <;> rcases y with y | y
  · exact ha
  · exact hb
  · exact S.zero_mem
  · by_cases h : x = y
    · subst h
      rw [triangular_lower_right_diag]
      exact S.one_mem
    · show (1 : Matrix ι ι K) x y ∈ S
      rw [Matrix.one_apply_ne h]
      exact S.zero_mem
end GlobalTheory.CompanionTheory.EisSec

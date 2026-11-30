-- Prove2me | solution 1 for UpperTheory.V.B5.algebraMap_signedInvolutionQuotientDet_mem_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T01:33:38.097614+00:00
-- url     : https://prove2.me/submissions/45691015-69c1-46d7-9f0d-46c9377953fb

import Definitions.hex_7b.hex_89.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerCharacterEval_MemZpowersIff
import Definitions.hex_08.hex_41.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerCharacterEval_MemSpanOrderTwoRelationIffCoordsEqZero
import Definitions.hex_e3.hex_35.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerCharacterEval_Mulvec
import Definitions.hex_c6.hex_05.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerCharacterEval_ExistsLinearEquivQuotientByOrderTwoCoords
import Definitions.hex_e5.hex_73.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerCharacterEval_AlgebraMapSignedInvolutionQuotientDetMemSpan
import Theorems.hex_b9.hex_b0.Thm_UpperTheory_V_B5_coords_mul_eq_quotientMatrix_mulVec
import Theorems.hex_87.hex_db.Thm_UpperTheory_V_B5_dirOf_unit
import Theorems.hex_d4.hex_48.Thm_UpperTheory_V_B5_ev_single
import Theorems.hex_c1.hex_02.Thm_UpperTheory_V_B5_exists_linearEquiv_quotientByOrderTwo_coords
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] UpperTheory.V.B5.dirOf_unit
attribute [local simp] UpperTheory.V.B5.ev_single



set_option autoImplicit false
open Finset UpperTheory.V.Bern UpperTheory.V.B4 UpperTheory.V.B5
namespace UpperTheory.V.B5
theorem _root_.solution :
    ∀ {A : Type} [CommRing A] {Γ : Type} [CommGroup Γ] [Finite Γ] (c : Γ) (ε : ℤ), c * c = 1 → c ≠ 1 → ε * ε = 1 → ∀ z : MonoidAlgebra A Γ, algebraMap A (MonoidAlgebra A Γ) (detR c ε z) ∈ Ideal.span {rel A c ε, z} := by
  intro A _ Γ _ _ c ε h1 h2 h3 z
  obtain ⟨e, he⟩ := UpperTheory.V.B5.exists_linearEquiv_quotientByOrderTwo_coords (A := A) c ε h1 h2 h3
  have hsc : ∀ (d : A) (w : MonoidAlgebra A Γ),
      coord c ε (algebraMap A (MonoidAlgebra A Γ) d * w) = d • coord c ε w := by
    intro d w
    funext i
    simp [coord, Algebra.algebraMap_eq_smul_one]
    ring
  obtain ⟨y, hy⟩ := e.surjective ((mat c ε z).adjugate.mulVec (coord c ε 1))
  obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective y
  have hu : coord c ε u = (mat c ε z).adjugate.mulVec (coord c ε 1) := by
    rw [← he]
    exact hy
  have hcoord : coord c ε (z * u) = coord c ε (algebraMap A _ (detR c ε z) * 1) := by
    rw [UpperTheory.V.B5.coords_mul_eq_quotientMatrix_mulVec c ε h1 h2 h3, hu, Matrix.mulVec_mulVec, Matrix.mul_adjugate, hsc,
      Matrix.smul_mulVec, Matrix.one_mulVec]
    rfl
  rw [mul_one] at hcoord
  have hcls : cls A c ε (algebraMap A _ (detR c ε z)) = cls A c ε (z * u) := by
    apply e.injective
    rw [he, he, hcoord]
  have hmem : algebraMap A _ (detR c ε z) - z * u ∈ Ideal.span {rel A c ε} :=
    Ideal.Quotient.eq.mp hcls
  have hsub : Ideal.span {rel A c ε} ≤ Ideal.span {rel A c ε, z} :=
    Ideal.span_mono (by simp)
  have hz : z * u ∈ Ideal.span {rel A c ε, z} :=
    Ideal.mul_mem_right u _ (Ideal.subset_span (by simp))
  have := Ideal.add_mem _ (hsub hmem) hz
  simpa using this
end UpperTheory.V.B5

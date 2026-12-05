-- Prove2me | solution 1 for GlobalTheory.FlagZ.exists_det_eq_sign_mul_minor
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:00:08.016712+00:00
-- url     : https://prove2.me/submissions/209f5030-a6b9-4ecf-8f7b-2b11f848a8ae

import Mathlib
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSqColGrLineOfOrthogonal
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_2f.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchubertCellPointImmersion
import Theorems.hex_a8.hex_3e.Thm_GlobalTheory_range_subsetEnum
import Theorems.hex_09.hex_6e.Thm_GlobalTheory_subsetEnum_injective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.FlagZ GlobalTheory.FlagPoly Formalism.DegreeFormula
open GlobalTheory.ProjSpace
open GlobalTheory GlobalTheory.FlagZ
variable {N : ℕ} {A : Type} [CommRing A]
theorem solution (g : Matrix (Fin N) (Fin N) A) (l : Fin (N + 1)) (e : Fin l → Fin N)
    (he : Function.Injective e) :
    ∃ (I : Rows N l) (ε : ℤˣ), (g.submatrix e (Fin.castLE l.is_le)).det = ((ε : ℤ) : A) * minor g l I := by
  let I : Rows N l := ⟨Finset.univ.map ⟨e, he⟩, by simp [Set.powersetCard.mem_iff]⟩
  have hr : Set.range e = Set.range (subsetEnum I) := by
    rw [range_subsetEnum]
    simp [I]
  let p : Equiv.Perm (Fin l) := (Equiv.ofInjective e he).trans
    ((Equiv.setCongr hr).trans (Equiv.ofInjective _ (subsetEnum_injective I)).symm)
  have hp : subsetEnum I ∘ p = e := funext fun x => Equiv.apply_ofInjective_symm (subsetEnum_injective I) _
  refine ⟨I, Equiv.Perm.sign p, ?_⟩
  rw [minor, ← det_permute, submatrix_submatrix, hp]
  rfl

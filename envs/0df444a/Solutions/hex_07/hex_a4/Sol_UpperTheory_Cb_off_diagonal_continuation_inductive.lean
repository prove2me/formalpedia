-- Prove2me | solution 1 for UpperTheory.Cb.off_diagonal_continuation_inductive
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T12:00:08.725587+00:00
-- url     : https://prove2.me/submissions/650d5538-50f6-4fba-8d11-6c2494e12eda

import Mathlib
import Definitions.hex_cf.hex_5e.Def_Development_EtaleCohomology_CohomologicalPurity_LeafOffContPf
import Definitions.hex_b5.hex_c0.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHsContPfFive
import Definitions.hex_e0.hex_a7.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHtpyMVPf
import Definitions.hex_ee.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMayerVietorisConnectingExact
import Definitions.hex_11.hex_1e.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtalePurityFreeCover
import Definitions.hex_e9.hex_59.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_OffDiagonalContinuationInductive
import Theorems.hex_62.hex_5d.Thm_UpperTheory_Cb_OffDiagonalContinuation_step
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_c9.hex_c9.Thm_LateralTheory_CohomologicalPurity_off_map
import Theorems.hex_9e.hex_8f.Thm_LateralTheory_CohomologicalPurity_off_span_union
import Theorems.hex_e3.hex_4e.Thm_LateralTheory_CohomologicalPurity_range_fin_succ
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6


section
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.CohomologicalPurity
namespace UpperTheory.Cb.OffDiagonalContinuation
universe u
attribute [instance] Sys.g Sys.l
variable {J : Type} [SmallCategory J]
section Sq
variable {X : Scheme.{0}} {U V W P : X.Opens}
end Sq
section ex
variable {q : ℕ} {i n : ℤ} {X : Scheme.{0}} {U V W P : X.Opens} (c : Sq U V W P)
end ex
section sys
variable {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) {J : Type} [SmallCategory J]
  (D : J ⥤ CommRingCat.{0}) (s : (Functor.const J).obj (CommRingCat.of A) ⟶ D)
  (t : D ⟶ (Functor.const J).obj (CommRingCat.of B))
end sys
section final
variable {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) {J : Type} [SmallCategory J]
  (D : J ⥤ CommRingCat.{0}) (s : (Functor.const J).obj (CommRingCat.of A) ⟶ D)
  (t : D ⟶ (Functor.const J).obj (CommRingCat.of B))
private theorem mem_off {R : Type} [CommRing R] (K : Ideal R) (p : Spec (CommRingCat.of R)) :
    p ∈ off R K ↔ ¬ K ≤ (p : PrimeSpectrum R).asIdeal := Iff.rfl
private theorem off_inf {r : ℕ} (y : Fin r → A) (f : A) :
    off A (Ideal.span (Set.range fun k => y k * f)) = off A (Ideal.span (Set.range y)) ⊓ off A (Ideal.span {f}) := by
  ext p
  change p ∈ off A _ ↔ p ∈ off A _ ∧ p ∈ off A _
  simp only [mem_off, Ideal.span_le, Set.range_subset_iff, Ideal.span_singleton_le_iff_mem, SetLike.mem_coe]
  have hp := (p : PrimeSpectrum A).isPrime
  by_cases hf : f ∈ (p : PrimeSpectrum A).asIdeal
  · simp [hf, Ideal.mul_mem_left]
  · simp [hf, hp.mul_mem_iff_mem_or_mem]
private theorem sq_of {r : ℕ} (x : Fin (r + 1) → A) (R : Type) [CommRing R] (ψ : A →+* R) :
    Sq (off R ((Ideal.span (Set.range fun k : Fin r => x k.castSucc)).map ψ))
      (off R ((Ideal.span {x (Fin.last r)}).map ψ)) (off R ((Ideal.span (Set.range x)).map ψ))
      (off R ((Ideal.span (Set.range fun k : Fin r => x k.castSucc * x (Fin.last r))).map ψ)) := by
  rw [off_map, off_map, off_map, off_map, off_inf]
  refine ⟨?_, rfl⟩
  rw [range_fin_succ x, off_span_union]
  rfl
end final
end UpperTheory.Cb.OffDiagonalContinuation
end
end

set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.CohomologicalPurity
namespace UpperTheory.Cb
theorem _root_.solution :
    LateralTheory.CohomologicalPurity.LeafBd → LateralTheory.CohomologicalPurity.LeafExc → LateralTheory.CohomologicalPurity.OffContBasic → LateralTheory.CohomologicalPurity.OffContStep := by
  intro _ _ hb a1 a4 b1 _ _ _ r ih q A B _ _ φ x hq J _ _ D s t hc he n i
  exact UpperTheory.Cb.OffDiagonalContinuation.step φ D s t q i he _ _ _ _ (UpperTheory.Cb.OffDiagonalContinuation.sq_of x)
    (fun m => ih q φ _ hq J D s t hc he m i)
    (fun m => hb a1 a4 b1 q φ _ hq J D s t hc he m i)
    (fun m => ih q φ (fun k => x k.castSucc * x (Fin.last r)) hq J D s t hc he m i) n
end UpperTheory.Cb

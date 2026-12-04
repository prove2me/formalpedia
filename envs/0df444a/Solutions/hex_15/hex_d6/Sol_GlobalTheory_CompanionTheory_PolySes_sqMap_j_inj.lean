-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PolySes.sqMap_j_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T18:33:59.98167+00:00
-- url     : https://prove2.me/submissions/082201c8-404e-4b85-b68c-edb8a3227c15

import Mathlib
import Definitions.hex_cd.hex_3d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalisationLadders_CriterionTruncation
import Definitions.hex_6d.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiltrationCriticalComparisonMap
import Theorems.hex_4d.hex_8b.Thm_GlobalTheory_CompanionTheory_PolySes_sqMap_val
import Theorems.hex_77.hex_00.Thm_GlobalTheory_CompanionTheory_PolySes_ev_single_zero
import Theorems.hex_63.hex_f6.Thm_CrystallineSemistableComparison_Pb_Cut_frame_shift_domain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] CrystallineSemistableComparison.Pb.Cut.frame_shift_domain



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
noncomputable section
open CategoryTheory CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PolySes
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {Φ : PDF R C}
variable (Q : Poly Φ) {a b : ℤ → IdF Φ.A} {r : ℤ}
namespace GlobalTheory.CompanionTheory.PolySes
theorem _root_.solution (h₃ : Q.Crit b r) (a' : IdF Φ.A) (T : C) :
    Function.Injective (sqMap a' (b r) (Q.j T)) := by
  refine (injective_iff_map_eq_zero (sqMap a' (b r) (Q.j T))).2 fun x hx => ?_
  obtain ⟨x, hxm⟩ := x
  obtain ⟨w, hw, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 hxm
  have h0 := sqMap_val a' (b r) (Q.j T) ⟨_, hxm⟩ w rfl
  rw [hx] at h0
  have h1 : (Φ.A.map (Q.j T)).hom w ∈ (b r).S (Q.P T) := Ideal.Quotient.eq_zero_iff_mem.1 h0.symm
  rw [← ev_single_zero] at h1
  have h2 := (h₃ T (Finsupp.single 0 w)).1 h1 0
  simp only [Finsupp.single_eq_same, Nat.cast_zero, sub_zero] at h2
  exact Subtype.ext (Ideal.Quotient.eq_zero_iff_mem.2 h2)
end GlobalTheory.CompanionTheory.PolySes

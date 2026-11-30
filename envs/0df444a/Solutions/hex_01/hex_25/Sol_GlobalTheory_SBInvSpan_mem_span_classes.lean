-- Prove2me | solution 1 for GlobalTheory.SBInvSpan.mem_span_classes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:39:05.791614+00:00
-- url     : https://prove2.me/submissions/d5a49cc4-d269-45da-a6ec-cd34b874dadc

import Mathlib
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MatrixMeasurableSpace
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_9d.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralCombinationGlLattice

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel
open scoped Matrix
open Filter Topology GlobalTheory.SplitWeil GlobalTheory.SplitFlip
noncomputable section
open GlobalTheory GlobalTheory.SBInvSpan
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
open Classical
namespace GlobalTheory.SBInvSpan
theorem _root_.solution {T : Type} [TopologicalSpace T] (R : T → T → Prop) (hR : Equivalence R)
    (hopen : ∀ x, IsOpen {y | R x y}) (f : T → ℂ) (hf : HasCompactSupport f)
    (hconst : ∀ x y, R x y → f y = f x) :
    f ∈ Submodule.span ℂ {g : T → ℂ | ∃ x, g = fun y => if R x y then 1 else 0} := by
  let r : Setoid T := ⟨R, hR⟩
  obtain ⟨S, hS⟩ := (hf : IsCompact (tsupport f)).elim_finite_subcover (fun x : T => {y | R x y}) hopen
    (fun y _ => Set.mem_iUnion.2 ⟨y, hR.refl y⟩)
  let Q : Finset (Quotient r) := S.image (Quotient.mk r)
  have hQ : ∀ y, y ∈ tsupport f → Quotient.mk r y ∈ Q := fun y hy => by
    obtain ⟨x, hx, hxy⟩ := Set.mem_iUnion₂.1 (hS hy)
    exact Finset.mem_image.2 ⟨x, hx, Quotient.sound hxy⟩
  have hiff : ∀ (q : Quotient r) (y : T), R q.out y ↔ q = Quotient.mk r y := fun q y => by
    conv_rhs => rw [← Quotient.out_eq q]
    exact (Quotient.eq (r := r)).symm
  have e : f = ∑ q ∈ Q, f q.out • (fun y => if R q.out y then (1 : ℂ) else 0) := by
    funext y
    rw [Finset.sum_apply]
    have : ∀ q ∈ Q, (f q.out • (fun y => if R q.out y then (1 : ℂ) else 0)) y =
        if q = Quotient.mk r y then f y else 0 := fun q _ => by
      simp only [Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
      by_cases hq : q = Quotient.mk r y
      · rw [if_pos ((hiff q y).2 hq), if_pos hq, hconst _ _ ((hiff q y).2 hq)]
      · rw [if_neg (fun h' => hq ((hiff q y).1 h')), if_neg hq]
    rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']
    split_ifs with hy
    · rfl
    · exact image_eq_zero_of_notMem_tsupport fun h' => hy (hQ y h')
  rw [e]
  exact Submodule.sum_mem _ fun q _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨q.out, rfl⟩)
end GlobalTheory.SBInvSpan

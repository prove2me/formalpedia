-- Prove2me | solution 1 for GlobalTheory.LagrFrame.exists_extend
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:43:47.196714+00:00
-- url     : https://prove2.me/submissions/64022b05-d202-4791-8322-429d09a1f3ce

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_0d.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SchwartzBruhatMatrixTranslationModulationIrreduc
import Definitions.hex_68.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagrangianCombinedIsotropic
import Theorems.hex_a1.hex_55.Thm_GlobalTheory_LagrFrame_exists_extend_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel
open scoped Matrix Topology
open GlobalTheory
open GlobalTheory.LagrFrame
variable {k : Type} [Field k] {κ : Type} [Fintype κ]
namespace GlobalTheory.LagrFrame
theorem _root_.solution (d : ℕ) : ∀ (m : ℕ) (g : Fin m → (κ → k) × (κ → k)),
    LinearIndependent k g → Iso g → ∀ hmd : m + d = Fintype.card κ,
    ∃ f : Fin (Fintype.card κ) → (κ → k) × (κ → k), LinearIndependent k f ∧ Iso f ∧
      ∀ i : Fin m, f ⟨i, by omega⟩ = g i := by
  induction d with
  | zero =>
    intro m g hg hi hm
    refine ⟨g ∘ Fin.cast (by omega), hg.comp _ (Fin.cast_injective _), fun i j => hi _ _,
      fun i => rfl⟩
  | succ d ih =>
    intro m g hg hi hm
    obtain ⟨v, hv1, hv2⟩ := exists_extend_one g hg hi (by omega)
    obtain ⟨f, hf1, hf2, hf3⟩ := ih (m + 1) _ hv1 hv2 (by omega)
    refine ⟨f, hf1, hf2, fun i => ?_⟩
    have := hf3 (Fin.castSucc i)
    simpa using this
end GlobalTheory.LagrFrame

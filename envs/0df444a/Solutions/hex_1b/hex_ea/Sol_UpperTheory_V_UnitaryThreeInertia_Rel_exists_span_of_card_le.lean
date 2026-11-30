-- Prove2me | solution 1 for UpperTheory.V.UnitaryThreeInertia.Rel.exists_span_of_card_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T00:28:50.341714+00:00
-- url     : https://prove2.me/submissions/30210e49-4431-4bc3-8f3e-4623af012c5c

import Definitions.hex_37.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ResMapBijective
import Definitions.hex_57.hex_96.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_RelAlg
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom



set_option autoImplicit false
open IsLocalRing MvPowerSeries UpperTheory.V.Alg
open UpperTheory UpperTheory.V UpperTheory.V.UnitaryThreeInertia UpperTheory.V.UnitaryThreeInertia.Rel
namespace UpperTheory.V.UnitaryThreeInertia.Rel
theorem _root_.solution {O M : Type} [CommRing O] [IsLocalRing O] [Finite (ResidueField O)] [AddCommGroup M]
    [Module O M] [Finite M] (hk : ∀ c ∈ maximalIdeal O, ∀ x : M, c • x = 0) (n : ℕ)
    (hc : Nat.card M ≤ Nat.card (ResidueField O) ^ n) :
    ∃ f : Fin n → M, Submodule.span O (Set.range f) = ⊤ := by
  have ht : Module.IsTorsionBySet O M (maximalIdeal O) := fun x a => hk a.1 a.2 x
  letI : Module (ResidueField O) M := ht.module
  haveI : IsScalarTower O (ResidueField O) M := ht.isScalarTower
  rw [Module.natCard_eq_pow_finrank (K := ResidueField O)] at hc
  have hd := (Nat.pow_le_pow_iff_right Finite.one_lt_card).1 hc
  let b := Module.finBasis (ResidueField O) M
  refine ⟨fun i => if h : i.1 < Module.finrank (ResidueField O) M then b ⟨i, h⟩ else 0, ?_⟩
  rw [eq_top_iff]
  intro x _
  rw [← b.sum_repr x]
  refine Submodule.sum_mem _ fun i _ => ?_
  obtain ⟨c, hc⟩ := residue_surjective (b.repr x i)
  rw [← hc, show residue O c = algebraMap O (ResidueField O) c from rfl, algebraMap_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i.1, lt_of_lt_of_le i.2 hd⟩, by simp⟩)
end UpperTheory.V.UnitaryThreeInertia.Rel

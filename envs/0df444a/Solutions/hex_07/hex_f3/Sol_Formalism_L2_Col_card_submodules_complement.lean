-- Prove2me | solution 1 for Formalism.L2.Col.card_submodules_complement
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T09:33:10.258142+00:00
-- url     : https://prove2.me/submissions/951a0200-e808-46c8-a6a9-5292851360fd

import Definitions.hex_52.hex_a7.Def_Formalism_LocalToGlobal_Columns_CardFilterNeighboursEqPaths
import Definitions.hex_b7.hex_6e.Def_Formalism_LocalToGlobal_Columns_CardPathsEqSubmodulePairs
import Theorems.hex_ee.hex_4e.Thm_Formalism_L2_Col_card_subspaces_cofinrank
import Theorems.hex_88.hex_f2.Thm_Formalism_L2_Col_card_subspaces_finrank
import Theorems.hex_98.hex_42.Thm_Formalism_L2_Col_card_wmpToK


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Module
variable {E : Type} [Field E] [NumberField E] [StarRing E] (Q : HeightOneSpectrum (𝓞 E))
namespace Formalism.L2.Col
theorem _root_.solution {U : Type} [AddCommGroup U] [Module (𝓞 E) U] [Finite U]
    (hU : ∀ p ∈ Q.asIdeal, ∀ x : U, p • x = 0) {a b : ℕ}
    (hab : Nat.card U = Nat.card (𝓞 E ⧸ Q.asIdeal) ^ (a + b)) :
    Nat.card {W : Submodule (𝓞 E) U // Nat.card W = Nat.card (𝓞 E ⧸ Q.asIdeal) ^ a} =
      Nat.card {W : Submodule (𝓞 E) U // Nat.card W = Nat.card (𝓞 E ⧸ Q.asIdeal) ^ b} := by
  have := Q.isMaximal
  let _ : Field (𝓞 E ⧸ Q.asIdeal) := Ideal.Quotient.field Q.asIdeal
  have : Finite (𝓞 E ⧸ Q.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ Q.ne_bot
  have hq : 1 < Nat.card (𝓞 E ⧸ Q.asIdeal) := Finite.one_lt_card
  have ht : Module.IsTorsionBySet (𝓞 E) U (Q.asIdeal : Set (𝓞 E)) := fun x p => hU p.1 p.2 x
  let _ : Module (𝓞 E ⧸ Q.asIdeal) U := ht.module
  have : IsScalarTower (𝓞 E) (𝓞 E ⧸ Q.asIdeal) U := ht.isScalarTower
  have : FiniteDimensional (𝓞 E ⧸ Q.asIdeal) U := Module.Finite.of_finite
  let _ : Fintype (𝓞 E ⧸ Q.asIdeal) := Fintype.ofFinite _
  let eS : Submodule (𝓞 E ⧸ Q.asIdeal) U ≃ Submodule (𝓞 E) U :=
    { toFun := fun W => W.restrictScalars (𝓞 E)
      invFun := fun W => wmpToK Q W
      left_inv := fun W => Submodule.ext fun x => Iff.rfl
      right_inv := fun W => Submodule.ext fun x => Iff.rfl }
  have hcardW : ∀ W : Submodule (𝓞 E ⧸ Q.asIdeal) U,
      Nat.card W = Nat.card (𝓞 E ⧸ Q.asIdeal) ^ finrank (𝓞 E ⧸ Q.asIdeal) W := by
    intro W
    let _ : Fintype W := Fintype.ofFinite W
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Module.card_eq_pow_finrank
  have hfin : finrank (𝓞 E ⧸ Q.asIdeal) U = a + b := by
    have h1 : Nat.card U = Nat.card (𝓞 E ⧸ Q.asIdeal) ^ finrank (𝓞 E ⧸ Q.asIdeal) U := by
      let _ : Fintype U := Fintype.ofFinite U
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      exact Module.card_eq_pow_finrank
    rw [h1] at hab
    exact Nat.pow_right_injective hq hab
  have hc : ∀ m, Nat.card {W : Submodule (𝓞 E) U // Nat.card W = Nat.card (𝓞 E ⧸ Q.asIdeal) ^ m} =
      Nat.card {W : Submodule (𝓞 E ⧸ Q.asIdeal) U // finrank (𝓞 E ⧸ Q.asIdeal) W = m} := by
    intro m
    refine Nat.card_congr (eS.symm.subtypeEquiv fun W => ?_)
    change Nat.card W = _ ↔ finrank (𝓞 E ⧸ Q.asIdeal) (wmpToK Q W) = m
    rw [← card_wmpToK (P := Q) W, hcardW]
    exact ⟨fun h => Nat.pow_right_injective hq h, fun h => by rw [h]⟩
  rw [hc a, hc b, card_subspaces_finrank, ← card_subspaces_cofinrank]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun W => ?_)
  have := Submodule.finrank_quotient_add_finrank W
  rw [hfin] at this
  omega
end Formalism.L2.Col

-- Prove2me | solution 1 for GlobalTheory.T.divisible_group_tower_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:28:26.849475+00:00
-- url     : https://prove2.me/submissions/59c807ba-3ae0-4992-b499-e1aff8f6cada

import Mathlib
import Definitions.hex_c8.hex_77.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DivisibleGroupTowerDual
import Definitions.hex_ad.hex_a8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_IsPolLatticePlane
import Definitions.hex_ea.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DivisibleGroupTowerDualStatement
import Theorems.hex_2e.hex_99.Thm_GlobalTheory_CompanionTheory_Ar_HT_exists_hom_dual_of_pairingExtends


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct NumberField GlobalTheory GlobalTheory.PDivGroup GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.HT ReciprocityTheory.ChartRestriction.G.Semi
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (O : Type) [CommRing O] [IsDomain O] [Algebra O C] (hv : v.Integers O) (hp : v (p : C) < 1) (hO : IsAdicComplete (Ideal.span {(p : O)}) O) (La : Type) [AddCommGroup La] [Module.Free ℤ La] [Module.Finite ℤ La] (L : Type) [AddCommGroup L] [Module O L] (X : OrdTower p O La L) (G : PDivGroup p O) (e : ∀ n, G.A n ≃ₐ[O] X.A n) (τ : La →+ G.Tate) (hre : X.Realises G e τ) (B : La →ₗ[ℤ] La →ₗ[ℤ] ℤ) (ζ : ℕ → Oˣ), (∀ n, IsPrimitiveRoot (ζ n) (p ^ n)) → (∀ n, ζ (n + 1) ^ p = ζ n) → X.PairingExtends B ζ → ∃ lam : G ⟶ G.dual, ∀ (a b : La) n, (e n (charElem (tateMap G G.dual O lam (τ a)) n)).1 (lev p n b) = ((ζ n ^ B a b : Oˣ) : O) := by
  first | exact @GlobalTheory.CompanionTheory.Ar.HT.exists_hom_dual_of_pairingExtends | exact GlobalTheory.CompanionTheory.Ar.HT.exists_hom_dual_of_pairingExtends | (intros; apply GlobalTheory.CompanionTheory.Ar.HT.exists_hom_dual_of_pairingExtends <;> assumption)
end _root_.GlobalTheory.T

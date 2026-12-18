-- Prove2me | solution 1 for GlobalTheory.T.torsion_pairing_functorial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T01:25:28.682561+00:00
-- url     : https://prove2.me/submissions/56eb758c-6d37-4eef-9ac2-e36487e95afd

import Mathlib
import Definitions.hex_4c.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionPairingFunctorial
import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_a2.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionPairingFunctorialStatement
import Theorems.hex_a7.hex_02.Thm_GlobalTheory_GroupBplus_Aff_natFn_pair_eq_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField WithConv
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.PerfdLat GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff
open Coalgebra Bialgebra
open GlobalTheory.DeRham (spOver spOver_comp)
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R K : Type) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Field K] [IsAlgClosed K] [CharZero K] [Algebra R K] [IsFractionRing R K] (G : Over (Sp R)) [GrpObj G] [IsCommMonObj G], IsSemiAbelian G → ∀ (N N' : ℕ), N ≠ 0 → N' ≠ 0 → ∀ σ : ∀ (B : Type) [CommRing B] [Algebra R B], Tors G N B → Tors G N' B → B, (∀ (B C : Type) [CommRing B] [Algebra R B] [CommRing C] [Algebra R C] (φ : B →ₐ[R] C) (x : Tors G N B) (y : Tors G N' B), σ C (torsMap φ x) (torsMap φ y) = φ (σ B x y)) → (∀ x y, σ K x y = 0) → ∀ (B : Type) [CommRing B] [Algebra R B] (x : Tors G N B) (y : Tors G N' B), σ B x y = 0 := by
  first | exact @GlobalTheory.GroupBplus.Aff.natFn_pair_eq_zero | exact GlobalTheory.GroupBplus.Aff.natFn_pair_eq_zero | (intros; apply GlobalTheory.GroupBplus.Aff.natFn_pair_eq_zero <;> assumption)
end _root_.GlobalTheory.T

-- Prove2me | solution 1 for GlobalTheory.T.weil_pairing_level_structure_finite_flat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T00:34:32.539491+00:00
-- url     : https://prove2.me/submissions/541a97ef-bd49-40c9-a481-f9b5f1be97f8

import Mathlib
import Definitions.hex_1d.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilPairingLevelStructureFiniteFlat
import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_58.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilPairingLevelStructureFiniteFlatStatement
import Theorems.hex_b5.hex_6c.Thm_Formalism_L2_Geo_FormsPkg_MjSat_all
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_7e.hex_a2.Thm_GlobalTheory_GroupBplus_Aff_exists_tensor_of_bicharacter
import Theorems.hex_c0.hex_b0.Thm_GlobalTheory_GroupBplus_GroupSt_all
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift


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
theorem _root_.solution : ∀ (R K : Type) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Field K] [IsAlgClosed K] [CharZero K] [Algebra R K] [IsFractionRing R K] (G : Over (Sp R)) [GrpObj G] [IsCommMonObj G], IsSemiAbelian G → ∀ (N : ℕ), N ≠ 0 → ∀ (A : Type) [CommRing A] [HopfAlgebra R A] [IsCocomm R A] [Module.Finite R A] [Module.Projective R A] (θ : TorsPt G N A), IsLevel K θ → ∀ e : (A →ₐ[R] K) → (A →ₐ[R] K) → K, (∀ x y z w : A →ₐ[R] K, toConv z = toConv x * toConv y → e z w = e x w * e y w ∧ e w z = e w x * e w y) → (∀ x y, e x y ≠ 0) → (∀ (B : Type) [CommRing B] [Algebra R B] (z z' : Tors G N B), ∃ c : B, ∀ ψ : B →ₐ[R] K, ψ c = e (θ.pt K (torsMap ψ z)) (θ.pt K (torsMap ψ z'))) → ∃ T : A ⊗[R] A, ∀ x y : A →ₐ[R] K, Algebra.TensorProduct.lift x y (fun _ _ => .all _ _) T = e x y := by
  first | exact @GlobalTheory.GroupBplus.Aff.exists_tensor_of_bicharacter | exact GlobalTheory.GroupBplus.Aff.exists_tensor_of_bicharacter | (intros; apply GlobalTheory.GroupBplus.Aff.exists_tensor_of_bicharacter <;> assumption)
end _root_.GlobalTheory.T

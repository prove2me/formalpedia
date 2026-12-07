-- Prove2me | solution 1 for GlobalTheory.T.induced_function_from_compact_data
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:52:56.910042+00:00
-- url     : https://prove2.me/submissions/6b15ff76-a9ff-4076-9c03-2848b05039ea

import Mathlib
import Definitions.hex_c3.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InducedFunctionFromCompactData
import Definitions.hex_c7.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EGPgTrueEqLastIff
import Definitions.hex_a4.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InducedFunctionFromCompactDataStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_ff.hex_05.Thm_GlobalTheory_CompanionTheory_BZRes_TwoOrbit_exists_equivariant_extension
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.BZRes Topology
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {G : Type} [Group G] {W₁ : Type} [AddCommGroup W₁] [Module ℂ W₁] {Q P : Subgroup G} {x : G} (σ : Representation ℂ Q W₁) (φ : P → W₁) (C : Set P) (K : Subgroup G), (∀ c ∈ C, ∀ κ ∈ K, ∀ (q : Q) (p' : P), (q : G) * x * (c : G) * κ = x * (p' : G) → φ p' = σ q (φ c)) → (∀ p : P, φ p ≠ 0 → ∃ c ∈ C, ∃ q : Q, x * (p : G) = (q : G) * x * (c : G)) → ∃ f : G → W₁, (∀ (q : Q) (g : G), f ((q : G) * g) = σ q (f g)) ∧ (∀ (g : G), ∀ κ ∈ K, f (g * κ) = f g) ∧ (∀ p : P, f (x * (p : G)) = φ p) ∧ ∀ g : G, f g ≠ 0 → ∃ q : Q, ∃ c ∈ C, ∃ κ ∈ K, g = (q : G) * x * (c : G) * κ := by
  first | exact @GlobalTheory.CompanionTheory.BZRes.TwoOrbit.exists_equivariant_extension | exact GlobalTheory.CompanionTheory.BZRes.TwoOrbit.exists_equivariant_extension | (intros; apply GlobalTheory.CompanionTheory.BZRes.TwoOrbit.exists_equivariant_extension <;> assumption)
end _root_.GlobalTheory.T

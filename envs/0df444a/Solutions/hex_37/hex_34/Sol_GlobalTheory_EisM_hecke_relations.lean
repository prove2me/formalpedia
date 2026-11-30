-- Prove2me | solution 1 for GlobalTheory.EisM.hecke_relations
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:44:56.54839+00:00
-- url     : https://prove2.me/submissions/affe968c-20a8-44ef-858b-70875bab3075

import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_a9.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DepletedCuspEigenformHeckeRelations
import Theorems.hex_41.hex_4c.Thm_GlobalTheory_EisM_HeckeRel_pow_rec
import Theorems.hex_a4.hex_bd.Thm_GlobalTheory_EisM_HeckeRel_mul_coprime
import Theorems.hex_63.hex_d3.Thm_GlobalTheory_EisM_HeckeRel_pp
import Theorems.hex_6d.hex_57.Thm_GlobalTheory_EisM_HeckeRel_gen
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
open UpperHalfPlane Complex MeasureTheory CongruenceSubgroup GlobalTheory.EisM UpperTheory.V.Af Filter Topology
open scoped MatrixGroups Real ComplexConjugate Manifold ModularForm
noncomputable section
namespace GlobalTheory.EisM
theorem _root_.solution : ∀ (k N : ℕ) (χ : DirichletCharacter ℂ N) (g : ℕ → ℂ), 1 ≤ k → 0 < N → Prim k N χ g → (∀ m n : ℕ, m.Coprime n → g (m * n) = g m * g n) ∧ (∀ p r : ℕ, p.Prime → ¬ p ∣ N → g (p ^ (r + 2)) = g p * g (p ^ (r + 1)) - χ p * (p : ℂ) ^ (k - 1) * g (p ^ r)) ∧ ∀ m n : ℕ, 0 < m → 0 < n → g m * g n = ∑ δ ∈ (Nat.gcd m n).divisors, χ δ * (δ : ℂ) ^ (k - 1) * g (m * n / δ ^ 2) := by
  intro k N χ g _ _ h
  refine ⟨GlobalTheory.EisM.HeckeRel.mul_coprime h, fun p r hp hpN => GlobalTheory.EisM.HeckeRel.pow_rec h hp hpN r, ?_⟩
  refine GlobalTheory.EisM.HeckeRel.gen (fun δ : ℕ => χ δ * (δ : ℂ) ^ (k - 1)) g ?_ (GlobalTheory.EisM.HeckeRel.mul_coprime h) ?_
  · intro a b
    simp only [Nat.cast_mul, map_mul, mul_pow]
    ring
  · intro p a b hp
    exact GlobalTheory.EisM.HeckeRel.pp h p a b hp
end GlobalTheory.EisM

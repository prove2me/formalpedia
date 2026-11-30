-- Prove2me | Definitions.hex_68.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagrangianCombinedIsotropic
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagrangianCombinedIsotropic
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T09:50:26.497504+00:00
-- url     : https://prove2.me/theorems/684b9d46-c2f2-40d6-a99a-89367c8e939d
-- title:
--   Lagrangian Combined Isotropic
-- statement:
--   Definitions and structural lemmas for Lagrangian Combined Isotropic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LagrangianCombinedIsotropic.lean

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_0d.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SchwartzBruhatMatrixTranslationModulationIrreduc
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
namespace GlobalTheory
namespace LagrFrame
variable {k : Type} [Field k] {κ : Type} [Fintype κ]
def form : ((κ → k) × (κ → k)) →ₗ[k] ((κ → k) × (κ → k)) →ₗ[k] k :=
  LinearMap.mk₂ k (fun w w' => w.1 ⬝ᵥ w'.2 - w'.1 ⬝ᵥ w.2)
    (by intro a b c; simp only [Prod.fst_add, Prod.snd_add, add_dotProduct, dotProduct_add]; ring)
    (by intro c a b; simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul,
      smul_eq_mul]; ring)
    (by intro a b c; simp only [Prod.fst_add, Prod.snd_add, add_dotProduct, dotProduct_add]; ring)
    (by intro c a b; simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul,
      smul_eq_mul]; ring)
def pairMap {m : ℕ} (g : Fin m → (κ → k) × (κ → k)) :
    ((κ → k) × (κ → k)) →ₗ[k] (Fin m → k) :=
  LinearMap.pi (fun j => (form (k := k) (κ := κ)).flip (g j))
def Iso {m : ℕ} (g : Fin m → (κ → k) × (κ → k)) : Prop := ∀ i j, form (g i) (g j) = 0
end LagrFrame
end GlobalTheory
namespace GlobalTheory
namespace LagrFrame
variable {k : Type} [Field k] {κ : Type} [Fintype κ]
end LagrFrame
end GlobalTheory



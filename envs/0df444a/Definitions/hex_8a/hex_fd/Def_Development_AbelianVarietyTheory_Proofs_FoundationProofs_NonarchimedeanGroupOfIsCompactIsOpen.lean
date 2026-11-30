-- Prove2me | Definitions.hex_8a.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonarchimedeanGroupOfIsCompactIsOpen
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonarchimedeanGroupOfIsCompactIsOpen
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T19:07:40.918971+00:00
-- url     : https://prove2.me/theorems/8afd34ce-c8f2-5908-8ee4-b8a03ee6af47
-- title:
--   Nonarchimedean Group Of Is Compact Is Open
-- statement:
--   Definitions and structural lemmas for Nonarchimedean Group Of Is Compact Is Open, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NonarchimedeanGroupOfIsCompactIsOpen.lean

import Mathlib
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.Doubling
open scoped TensorProduct NNReal Topology
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU
section General
variable {G : Type} [Group G] {K : Subgroup G} {Φ : G → ℂ}
theorem translate_mem_kSpan {Ψ : G → ℂ} (h : Ψ ∈ kSpan K Φ) {k : G} (hk : k ∈ K) :
    (fun g => Ψ (g * k)) ∈ kSpan K Φ := by
  have : kSpan K Φ ≤ (kSpan K Φ).comap (LinearMap.funLeft ℂ ℂ fun g => g * k) := Submodule.span_le.2 (by
    rintro _ ⟨k', hk', rfl⟩
    exact Submodule.subset_span ⟨k * k', mul_mem hk hk', funext fun g => congrArg Φ (mul_assoc g k k')⟩)
  exact this h
variable (K Φ) in

def kSpanRep : K →* Module.End ℂ (kSpan K Φ) where
  toFun k := (LinearMap.funLeft ℂ ℂ fun g : G => g * k.1).restrict (p := kSpan K Φ) (q := kSpan K Φ)
    fun _ h => translate_mem_kSpan h k.2
  map_one' := by ext Ψ g; exact congrArg Ψ.1 (mul_one g)
  map_mul' a b := by ext Ψ g; exact congrArg Ψ.1 (mul_assoc g a b).symm
variable [TopologicalSpace G] [ContinuousMul G]
end General
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
section Groups
variable {m : ℕ} (J : Matrix (Fin m) (Fin m) E)
variable {σ J}
end Groups
variable {σ} {n : ℕ} {Q : Matrix (Fin (n + n)) (Fin (n + n)) E} {L : Submodule (𝓞 E) (Fin n → E)}
  [Submodule.IsLattice E L]
section Record
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end Record
end GlobalTheory.Doubling
end



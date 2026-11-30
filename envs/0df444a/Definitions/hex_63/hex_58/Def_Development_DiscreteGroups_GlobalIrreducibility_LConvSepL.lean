-- Prove2me | Definitions.hex_63.hex_58.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvSepL
-- name    : Development_DiscreteGroups_GlobalIrreducibility_LConvSepL
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T07:05:24.751458+00:00
-- url     : https://prove2.me/theorems/635857d2-6a2d-585a-8455-0de7611c755e
-- title:
--   LConv Sep L
-- statement:
--   Definitions and structural lemmas for LConv Sep L, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvSepL.lean

import Mathlib
import Definitions.hex_5a.hex_b8.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvSepB
import Theorems.hex_ba.hex_6c.Thm_DiscreteGroups_sglob_LConv_exists_fix
import Theorems.hex_8a.hex_3b.Thm_DiscreteGroups_sglob_LConv_exists_good

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.LocLanglands GlobalTheory.Whittaker Topology
namespace DiscreteGroups.sglob.LConv
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {m : ℕ}
  {ψ : AddChar k Circle}
theorem exists_good_fix (hψ : Continuous ψ) (y z : WT (m := m) ψ) : ∃ K : Subgroup (GL (Fin m) k), Good ψ K ∧
    ∀ κ ∈ K, rhoW ψ κ y = y ∧ rhoW ψ κ z = z := by
  obtain ⟨K₁, h1o, -, h1⟩ := exists_fix y
  obtain ⟨K₂, h2o, -, h2⟩ := exists_fix z
  obtain ⟨K, hK, hsub⟩ := exists_good hψ (Filter.inter_mem (h1o.mem_nhds K₁.one_mem) (h2o.mem_nhds K₂.one_mem))
  exact ⟨K, hK, fun κ hκ => ⟨h1 κ (hsub hκ).1, h2 κ (hsub hκ).2⟩⟩
variable (ψ) in

def lamK (I : (GL (Fin m) k → ℂ) →ₗ[ℂ] ℂ) (B : WT (m := m) ψ →ₗ⋆[ℂ] WT (m := m) ψ →ₗ[ℂ] ℂ)
    (K : Subgroup (GL (Fin m) k)) (y : WT (m := m) ψ) : ℂ :=
  B y (delta ψ K) / cK ψ I K
variable (ψ) in

def lam (hψ : Continuous ψ) (I : (GL (Fin m) k → ℂ) →ₗ[ℂ] ℂ)
    (B : WT (m := m) ψ →ₗ⋆[ℂ] WT (m := m) ψ →ₗ[ℂ] ℂ) (y : WT (m := m) ψ) : ℂ :=
  lamK ψ I B (Classical.choose (exists_good_fix hψ y y)) y
end DiscreteGroups.sglob.LConv
end



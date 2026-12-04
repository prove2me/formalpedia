-- Prove2me | Definitions.hex_6d.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SupportTermSubset
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SupportTermSubset
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T10:08:50.55487+00:00
-- url     : https://prove2.me/theorems/6d65a812-149e-5c69-9836-112b5ba7e7c5
-- title:
--   Support Term Subset
-- statement:
--   Definitions and structural lemmas for Support Term Subset, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SupportTermSubset.lean

import Mathlib
import Definitions.hex_0a.hex_11.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdmissibleEmptyOfGood
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.IndefR
namespace GlobalTheory.LawTrace
variable {G Γ W : Type} [Group G] [Group Γ] [AddCommGroup W] [Module ℂ W]
  (ι : Γ →* G) (ρ : Γ →* Module.End ℂ W) (J : Subgroup G) (χ : J →* ℂˣ)
open Classical in

def term (y x : G) (P : W) (γ : Γ) : W :=
  if h : (ι γ * y)⁻¹ * x ∈ J then ((χ ⟨_, h⟩ : ℂˣ) : ℂ) • ρ γ P else 0
def tr (y : G) (P : W) : G → W := fun x => ∑ᶠ γ, term ι ρ J χ y x P γ
variable {ι ρ J χ}
end GlobalTheory.LawTrace
end



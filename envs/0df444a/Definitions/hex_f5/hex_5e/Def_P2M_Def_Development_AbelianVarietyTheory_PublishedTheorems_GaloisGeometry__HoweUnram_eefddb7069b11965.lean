-- Prove2me | Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
-- name    : P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T11:41:52.057483+00:00
-- url     : https://prove2.me/theorems/f55ecea2-0db8-50a1-963e-69e33b382bca
-- title:
--   Howe Unram
-- statement:
--   Definitions and structural lemmas for Howe Unram, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisGeometry₂/HoweUnram.lean

import Mathlib
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.Hk3
def HoweUnram : Prop :=
  ∀ (L : Type) [Field L] [CharZero L] [Valued L (WithZero (Multiplicative ℤ))] [CompleteSpace L] (ϖ : L) (σ : L →+* L) (q : ℕ) (δ : L)
    (n n' : ℕ) (JS : GL (Fin n) L) (JT : GL (Fin n') L) (ψ : AddChar L ℂ) (M : Type) [AddCommGroup M] [Module ℂ M]
    (ρ : Matrix (Fin n') (Fin n) L → Module.End ℂ M)
    (ω : Formalism.UG.UJ σ (JS : Matrix (Fin n) (Fin n) L) × Formalism.UG.UJ σ (JT : Matrix (Fin n') (Fin n') L) →* Module.End ℂ M),
    LocPair ϖ σ q δ JS JT ψ ρ ω → ∀ s : M, s ≠ 0 → LocVac ρ s → Submodule.span ℂ (Set.range fun x => ρ x s) = ⊤ →
      (∀ w : M, (∀ g : Formalism.UG.UJ σ (JS : Matrix (Fin n) (Fin n) L),
          (g : GL (Fin n) L) ∈ Formalism.UG.GLint (Fin n) (Formalism.UG.intL L) → ω (g, 1) w = w) →
        w ∈ Submodule.span ℂ (Set.range fun h => ω (1, h) s)) ∧
      ∀ w : M, (∀ h : Formalism.UG.UJ σ (JT : Matrix (Fin n') (Fin n') L),
          (h : GL (Fin n') L) ∈ Formalism.UG.GLint (Fin n') (Formalism.UG.intL L) → ω (1, h) w = w) →
        w ∈ Submodule.span ℂ (Set.range fun g => ω (g, 1) s)
end GlobalTheory.Hk3
end



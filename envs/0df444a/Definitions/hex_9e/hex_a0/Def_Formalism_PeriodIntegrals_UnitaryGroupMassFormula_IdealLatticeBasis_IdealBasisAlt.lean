-- Prove2me | Definitions.hex_9e.hex_a0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdealLatticeBasis_IdealBasisAlt
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdealLatticeBasis_IdealBasisAlt
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-23T02:24:41.704805+00:00
-- url     : https://prove2.me/theorems/9ea003e2-3101-4718-a55f-c3756c421026
-- title:
--   Ideal Basis Alt
-- statement:
--   Definitions and structural lemmas for Ideal Basis Alt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IdealLatticeBasis/IdealBasisAlt.lean

import Mathlib
import Definitions.hex_0a.hex_c0.Def_Formalism_PeriodIntegrals_IdealLattice
import Definitions.hex_d1.hex_b0.Def_Formalism_PeriodIntegrals_AreaLat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
namespace PI.IdealLatticeWork
def OKArea : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (φ : K →+* ℂ), Module.finrank ℚ K = 2 → IsEmpty (K →+* ℝ) →
    ∀ b : Module.Basis (Fin 2) ℤ (𝓞 K),
      |((starRingEnd ℂ) (φ (b 0 : K)) * φ (b 1 : K)).im| = Real.sqrt |(NumberField.discr K : ℝ)| / 2
def IdealBasis : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (b : Module.Basis (Fin 2) ℤ (𝓞 K)) (cc : Ideal (𝓞 K)), cc ≠ ⊥ →
    ∃ c₁ ∈ cc, ∃ c₂ ∈ cc, (∀ c ∈ cc, ∃ m n : ℤ, c = m • c₁ + n • c₂) ∧
      ∃ p q r s : ℤ, c₁ = p • b 0 + q • b 1 ∧ c₂ = r • b 0 + s • b 1 ∧
        (p * s - q * r).natAbs = Ideal.absNorm cc
def OKBasis : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = 2 → Nonempty (Module.Basis (Fin 2) ℤ (𝓞 K))
def Assemble : Prop := OKArea → IdealBasis → OKBasis → PI.AreaLat → PI.IdealLattice
end PI.IdealLatticeWork



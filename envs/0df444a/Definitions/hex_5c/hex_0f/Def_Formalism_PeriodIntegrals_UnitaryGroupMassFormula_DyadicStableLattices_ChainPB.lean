-- Prove2me | Definitions.hex_5c.hex_0f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicStableLattices_ChainPB
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicStableLattices_ChainPB
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T07:58:26.75885+00:00
-- url     : https://prove2.me/theorems/5c0f03ea-ef1c-5d52-9938-49d5d7421bea
-- title:
--   Chain PB
-- statement:
--   Definitions and structural lemmas for Chain PB, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/DyadicStableLattices/ChainPB.lean

import Definitions.hex_71.hex_f3.Def_Formalism_PeriodIntegrals_GoodTwo
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_f8.hex_c3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicStableLattices_ChainPA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ComplexConjugate
namespace PI.GoodTwo.ChainBetweenPairs
open Formalism.L2.Th1.CM (HasCMBy omegaK)
open Formalism.L2.Th1.F (scalePair MulStable)
def S (L : PeriodPair) (π : ℂ) (i : ℕ) : Submodule ℤ ℂ where
  carrier := {z | π * z ∈ L.lattice ∧ (2 : ℂ) ^ i * z ∈ L.lattice}
  add_mem' := by
    rintro a b ⟨h1, h2⟩ ⟨h3, h4⟩
    exact ⟨by rw [mul_add]; exact add_mem h1 h3, by rw [mul_add]; exact add_mem h2 h4⟩
  zero_mem' := by
    show π * 0 ∈ L.lattice ∧ (2 : ℂ) ^ i * 0 ∈ L.lattice
    simp
  smul_mem' := by
    rintro c z ⟨h1, h2⟩
    exact ⟨by rw [mul_smul_comm]; exact Submodule.smul_mem _ c h1,
      by rw [mul_smul_comm]; exact Submodule.smul_mem _ c h2⟩
end PI.GoodTwo.ChainBetweenPairs



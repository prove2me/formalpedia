-- Prove2me | Definitions.hex_53.hex_52.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SelfDualLatticeEqUnitaryMulIntegralGL
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_SelfDualLatticeEqUnitaryMulIntegralGL
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T23:53:33.028583+00:00
-- url     : https://prove2.me/theorems/5352fcec-69ee-5e8a-9854-a64a82123722
-- title:
--   Self Dual Lattice Eq Unitary Mul Integral GL
-- statement:
--   Definitions and structural lemmas for Self Dual Lattice Eq Unitary Mul Integral GL, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SelfDualLatticeEqUnitaryMulIntegralGL.lean

import Mathlib
import Definitions.hex_1e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SelfDualOne
import Definitions.hex_83.hex_93.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeModelVacuumTranslateClassesIndependent
import Definitions.hex_31.hex_97.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormalSubgroupContainingHyperspecialEqTopUnramif
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
namespace GlobalTheory.Hk3.HoweG
def cTGL {L : Type} [Field L] (σ : L →+* L) {n : ℕ} (a : GL (Fin n) L) : GL (Fin n) L :=
  ⟨Formalism.UG.cT σ (a : Matrix (Fin n) (Fin n) L), Formalism.UG.cT σ ((a⁻¹ : GL (Fin n) L) : Matrix (Fin n) (Fin n) L),
    by rw [← Formalism.UG.cT_mul, Units.inv_mul, Formalism.UG.cT_one],
    by rw [← Formalism.UG.cT_mul, Units.mul_inv, Formalism.UG.cT_one]⟩
end GlobalTheory.Hk3.HoweG
end



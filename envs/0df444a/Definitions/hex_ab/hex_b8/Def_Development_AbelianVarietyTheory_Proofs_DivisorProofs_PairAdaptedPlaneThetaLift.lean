-- Prove2me | Definitions.hex_ab.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairAdaptedPlaneThetaLift
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairAdaptedPlaneThetaLift
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T07:19:06.475825+00:00
-- url     : https://prove2.me/theorems/abb88498-c11c-5c77-bb83-9dea5b4e6d6c
-- title:
--   Pair Adapted Plane Theta Lift
-- statement:
--   Definitions and structural lemmas for Pair Adapted Plane Theta Lift, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairAdaptedPlaneThetaLift.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_48.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenRelationModelsMatrixSet
import Definitions.hex_5d.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzFixedBySmallHeisenbergLattice
import Definitions.hex_c3.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsScaleMovedHeisenbergLatticePolynomialHeigh
import Definitions.hex_6d.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceDualUniformDenominator
import Definitions.hex_1d.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepRationalSupportCommonDenominator
import Definitions.hex_43.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdelicCharacterNontrivialAtPlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
noncomputable section
namespace GlobalTheory.KernelDenomUnif
theorem finDiv_add {F : Type} [Field F] [NumberField F] {N : ℕ} {a b : AF F} (ha : GlobalTheory.FinSupp.FinDiv F N a)
    (hb : GlobalTheory.FinSupp.FinDiv F N b) : GlobalTheory.FinSupp.FinDiv F N (a + b) := by
  intro v
  obtain ⟨x, hx, ex⟩ := ha v
  obtain ⟨y, hy, ey⟩ := hb v
  exact ⟨x + y, add_mem hx hy, by rw [map_add, ex, ey, mul_add]⟩
theorem finDiv_zero {F : Type} [Field F] [NumberField F] (N : ℕ) : GlobalTheory.FinSupp.FinDiv F N 0 :=
  fun v => ⟨0, zero_mem _, by rw [map_zero, mul_zero]⟩
def finDivSub (F : Type) [Field F] [NumberField F] (N : ℕ) : AddSubmonoid (AF F) where
  carrier := {a | a.1 = 0 ∧ GlobalTheory.FinSupp.FinDiv F N a}
  add_mem' := fun {a b} ha hb => ⟨by
    have h1 : a.1 = 0 := ha.1
    have h2 : b.1 = 0 := hb.1
    show a.1 + b.1 = 0
    rw [h1, h2, add_zero], finDiv_add ha.2 hb.2⟩
  zero_mem' := ⟨rfl, finDiv_zero N⟩
end GlobalTheory.KernelDenomUnif
namespace GlobalTheory.KernelDenomUnif
end GlobalTheory.KernelDenomUnif



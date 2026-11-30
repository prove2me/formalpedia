-- Prove2me | Definitions.hex_ce.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralUnipotentMiddleRowMemHomLattice
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralUnipotentMiddleRowMemHomLattice
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T08:03:34.742696+00:00
-- url     : https://prove2.me/theorems/ce435544-1306-479c-b4fb-e999bad230a1
-- title:
--   Integral Unipotent Middle Row Mem Hom Lattice
-- statement:
--   Definitions and structural lemmas for Integral Unipotent Middle Row Mem Hom Lattice, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IntegralUnipotentMiddleRowMemHomLattice.lean

import Mathlib
import Definitions.hex_68.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsVolData
import Definitions.hex_21.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameDualTupleIdealsCastAdd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.SnMass GlobalTheory.SnMass.VolN
open scoped TensorProduct ENNReal nonZeroDivisors
namespace GlobalTheory.SnMass.VolN
section FormAlg
variable {E : Type} [Field E] {n : ℕ} (σ : E →+* E) (J : Matrix (Fin n) (Fin n) E)
def projF {r : ℕ} (e g : Fin r → Fin n → E) (u : Fin n → E) : Fin n → E :=
  u - ∑ c, form σ J u (g c) • e c - ∑ c, form σ J u (e c) • g c
end FormAlg
section Lat
variable {E : Type} [Field E] [NumberField E] {n : ℕ} (σ : E →+* E) (J : Matrix (Fin n) (Fin n) E)
end Lat
section Cx
variable {E : Type} [Field E] {n : ℕ}
def mv (φ : E →+* ℂ) (x : Fin n → E) : Fin n → ℂ := fun i => φ (x i)
end Cx
section Model
end Model
section Main
variable {E : Type} [Field E] [NumberField E]
end Main
end GlobalTheory.SnMass.VolN



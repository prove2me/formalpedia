-- Prove2me | Definitions.hex_ae.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralTateInertiaCyclotomicTwistTorsion
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralTateInertiaCyclotomicTwistTorsion
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T16:16:36.537139+00:00
-- url     : https://prove2.me/theorems/ae487f67-54a6-519b-abab-93433076fd58
-- title:
--   Integral Tate Inertia Cyclotomic Twist Torsion
-- statement:
--   Definitions and structural lemmas for Integral Tate Inertia Cyclotomic Twist Torsion, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IntegralTateInertiaCyclotomicTwistTorsion.lean

import Mathlib
import Definitions.hex_ea.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EeProd
import Definitions.hex_38.hex_d9.Def_ReciprocityTheory_GaloisValuations_Global
import Definitions.hex_d7.hex_81.Def_ReciprocityTheory_NeutralLocalFields_LocalFieldComparison_LocalFieldAutomorphisms_Inertia
import Definitions.hex_34.hex_e6.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsDvdQKPowSubOne
import Definitions.hex_66.hex_0c.Def_GroundTheory_PAdicHodge_AxLemma
import Definitions.hex_28.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormSubOnePowTotient
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.KZ GlobalTheory.Glue
noncomputable section
namespace GlobalTheory.IntTate
open Polynomial GlobalTheory.CycTrace
variable {l : ℕ} [hl : Fact l.Prime] {W : IntermediateField ℚ_[l] (PadicAlgCl l)}
def IntVal (W : IntermediateField ℚ_[l] (PadicAlgCl l)) : Prop :=
  ∀ a : W, a ≠ 0 → ∃ v : ℤ, ‖(a : PadicAlgCl l)‖ = ((l : ℝ)⁻¹) ^ v
def sp (W : IntermediateField ℚ_[l] (PadicAlgCl l)) (z : PadicAlgCl l) (A : ℕ → Prop) : Submodule W (PadicAlgCl l) :=
  Submodule.span W {w | ∃ k, A k ∧ w = z ^ k}
def chi (W : IntermediateField ℚ_[l] (PadicAlgCl l)) : (PadicAlgCl l ≃ₐ[W] PadicAlgCl l) →* ℤ_[l] :=
  (Units.coeHom ℤ_[l]).comp ((cyclotomicCharacter (PadicAlgCl l) l).comp
    (MulSemiringAction.toRingAut (PadicAlgCl l ≃ₐ[W] PadicAlgCl l) (PadicAlgCl l)))
def emb (l : ℕ) [Fact l.Prime] : ℤ_[l] →+* PadicAlgCl l :=
  (algebraMap ℚ_[l] (PadicAlgCl l)).comp PadicInt.Coe.ringHom
def Small (j : ℕ) (H : Subgroup (PadicAlgCl l ≃ₐ[W] PadicAlgCl l)) : Prop :=
  ∃ C : ℝ, ∀ (x : PadicAlgCl l) (ε : ℝ), (∀ σ ∈ H, ‖σ x - emb l (chi W σ ^ j) * x‖ ≤ ε) → ‖x‖ ≤ C * ε
end GlobalTheory.IntTate



-- Prove2me | Definitions.hex_2f.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ConstantCoeffJetLSubR
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_ConstantCoeffJetLSubR
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T21:42:34.352061+00:00
-- url     : https://prove2.me/theorems/2ff8624a-614e-5f1e-b650-e13b9a7b5175
-- title:
--   Constant Coeff Jet LSub R
-- statement:
--   Definitions and structural lemmas for Constant Coeff Jet LSub R, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ConstantCoeffJetLSubR.lean

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker NumberField IsDedekindDomain
noncomputable section
namespace GlobalTheory.KFormCore
section Generic
variable {K : Type} [Field K] {σ σ' δ δ' : Type}
def jetL (J : (δ →₀ ℕ) → K) : MvPolynomial (σ ⊕ δ) K →ₗ[K] MvPolynomial σ K :=
  (basisMonomials (σ ⊕ δ) K).constr K fun m =>
    monomial (m.comapDomain Sum.inl Sum.inl_injective.injOn) (J (m.comapDomain Sum.inr Sum.inr_injective.injOn))
def subR [Fintype σ'] (K : Type) [Field K] (r : σ → σ' → Prop) [∀ v u, Decidable (r v u)] (d : σ → σ' → δ) :
    MvPolynomial σ K →ₐ[K] MvPolynomial (σ' ⊕ δ) K :=
  aeval fun v => ∑ u, if r v u then X (Sum.inl u) * X (Sum.inr (d v u)) else 0
end Generic
section Main
variable {ι : Type} [Fintype ι] [DecidableEq ι]
abbrev sameFrame {a b : ℕ} (v : ι × Fin a × Fin a) (u : ι × Fin b × Fin b) : Prop :=
  u.1 = v.1 ∧ u.2.2.1 = v.2.2.1
def trVar (ι : Type) (a b : ℕ) : DVar ι a b ≃ ι × Fin a × Fin b where
  toFun v := (v.1, v.2.2, v.2.1)
  invFun v := (v.1, v.2.2, v.2.1)
  left_inv _ := rfl
  right_inv _ := rfl
end Main
end GlobalTheory.KFormCore



-- Prove2me | Definitions.hex_ca.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsHomogeneousOfMemWeyl
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsHomogeneousOfMemWeyl
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T11:38:32.392254+00:00
-- url     : https://prove2.me/theorems/caa4a452-9a75-53a1-8127-a6ec0a4d56eb
-- title:
--   Is Homogeneous Of Mem Weyl
-- statement:
--   Definitions and structural lemmas for Is Homogeneous Of Mem Weyl, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsHomogeneousOfMemWeyl.lean

import Mathlib
import Definitions.hex_f0.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelJets
import Definitions.hex_bd.hex_27.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RenameUpperLeftCornerMemWeylLatticeStatement
import Definitions.hex_54.hex_44.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeylRowActionMemWeylLatticeSquareStatement
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_42.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DualWeylEqSpanColProd
import Definitions.hex_d6.hex_19.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPowEqSpanNormOne
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.LiftTypePrime
open NumberField MvPolynomial Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta GlobalTheory.IndefiniteRowSideFullHecke.IntegralityWeylConditions
section Generic
open Formalism.GradedWeylDivisibility
variable {a b : ℕ} (hab : a ≤ b)
def subGen : MvPolynomial (Fin a × Fin a) ℤ →ₐ[ℤ] MvPolynomial (Fin b × Fin a) (MvPolynomial (Fin b × Fin b) ℤ) :=
  aeval fun v => ∑ β : Fin b, C (X (β, Fin.castLE hab v.2)) * X (β, v.1)
end Generic
section Integral
variable {p : ℕ} [Fact p.Prime] {lam : Qbar →+* ℂ_[p]}
variable {D : D7} {N : ℕ} {wt : D.what₂.Tau → DomWeight N}
variable {Tw : TwForms D} {u : D.what₂.Word} {μ : D.what₂.Tup} {O : LiftObj D (D.chTw u μ)} {i : ℕ}
def pureVal (Tw : TwForms D) (O : LiftObj D (D.chTw u μ)) (i : ℕ)
    (f : D.what₂.Tau → MvPolynomial (Fin (D.R.N i) × Fin (D.R.N i)) ℤ) : (D.chTw u μ).Y i → ℂ :=
  fun y => (∏ τ, aeval (fun v : Fin (D.R.N i) × Fin (D.R.N i) => O.frm i y τ v.1 v.2) (f τ)) *
    ∏ τ, (O.frm i y τ).det ^ lastTrue Tw u μ i τ
end Integral
section Subst
variable {D : D7} {N N' : ℕ}
def monoT (R : Type) [CommRing R] (α : D.what₂.Tau → (Fin N' × Fin N →₀ ℕ)) : MvPolynomial (Idx D N N') R :=
  ∏ τ, ∏ v ∈ (α τ).support, X (τ, v) ^ α τ v
end Subst
section Lift
variable {D : D7} {Tw : TwForms D} {u : D.what₂.Word} {μ : D.what₂.Tup}
end Lift
end GlobalTheory.LiftTypePrime
end



-- Prove2me | Definitions.hex_22.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormProdCmEmbeddingsEqOneOfInert
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormProdCmEmbeddingsEqOneOfInert
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T07:03:03.788655+00:00
-- url     : https://prove2.me/theorems/224d334a-0bff-5608-94ff-c84265bcb199
-- title:
--   Norm Prod Cm Embeddings Eq One Of Inert
-- statement:
--   Definitions and structural lemmas for Norm Prod Cm Embeddings Eq One Of Inert, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NormProdCmEmbeddingsEqOneOfInert.lean

import Mathlib
import Definitions.hex_31.hex_31.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_SameOffRefl
import Definitions.hex_24.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NatCastMemOfPlace
import Definitions.hex_97.hex_22.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_NormNatCoprime
import Definitions.hex_b4.hex_02.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_EqOfLeOfAbsNormEq
import Definitions.hex_b6.hex_7d.Def_Formalism_LocalRingCardinality_ConjSqrtMinusD
import Theorems.hex_f1.hex_ac.Thm_Formalism_ELL_CubeTwoAlt_main
import Theorems.hex_5f.hex_6e.Thm_Formalism_ELL_Lemma2Aux_main
import Theorems.hex_2f.hex_4d.Thm_Formalism_FG_CoefficientBoundsFormalGroupWitt_main
import Theorems.hex_01.hex_32.Thm_Formalism_FG_FunctionalEquationHom_main
import Theorems.hex_57.hex_87.Thm_Formalism_FG_HeightVAux_main
import Theorems.hex_75.hex_6d.Thm_Formalism_FG_InjVAux_main
import Theorems.hex_d2.hex_e0.Thm_Formalism_FG_InvIntVAux_main
import Theorems.hex_fa.hex_ff.Thm_Formalism_FG_KeyVAux_main
import Theorems.hex_95.hex_11.Thm_Formalism_FG_ShiftFEAux_main
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_e6.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_frob
import Theorems.hex_d7.hex_70.Thm_Formalism_G0_LengthLayersP_main
import Theorems.hex_93.hex_1f.Thm_Formalism_G0_TopsWeightFunctionBounds_main
import Theorems.hex_23.hex_9b.Thm_Formalism_G0_TypeIIUpP_arith
import Theorems.hex_81.hex_d6.Thm_Formalism_G0_WalkSharpP_main
import Theorems.hex_be.hex_bf.Thm_Formalism_LT_FrobP_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
section arith
open NumberField IsLocalization
open scoped nonZeroDivisors
namespace GlobalTheory.NormUnitInert.Arith
variable {K : Type*} [Field K] [NumberField K]
section main
variable (c : K ≃+* K) (p : ℕ) [hp : Fact p.Prime] (𝔞 𝔟 : Submodule (𝓞 K) K)
def Cnd (I : Ideal (𝓞 K)) : Prop :=
  I ≠ ⊥ ∧ coeSubmodule K I * 𝔞 = coeSubmodule K (I.map (RingOfIntegers.mapRingEquiv c))
def Goal : Prop :=
  ∃ s : ℕ, Nat.Coprime s p ∧ (∀ x ∈ 𝔞, (s : K) * x ∈ (1 : Submodule (𝓞 K) K)) ∧ (s : K) ∈ 𝔞
variable {c p 𝔞 𝔟}
end main
end GlobalTheory.NormUnitInert.Arith
end arith
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.L2.Ker Formalism.FrobeniusOrbits
open scoped TensorProduct
namespace GlobalTheory.NormUnitInert
attribute [local instance] Formalism.BasicNotions.Host.cmStar
def NormUnitK (D : D7) (p : ℕ) [Fact p.Prime] (lam : TaylorLogMetric.Qbar →+* ℂ_[p]) : Prop :=
  ∀ z : D.host.E, z * D.host.conj z = 1 → ‖TaylorLogMetric.lamC lam (∏ τ : D.what₂.Tau, TaylorLogMetric.embT D τ z)‖ = 1
def FrobOut (D : D7) (p : ℕ) : Prop :=
  ∃ g : D.R.GG, g ∉ D.R.Psi ∧ ∀ P : Ideal (𝓞 D.host.E), P.IsPrime → P ≠ ⊥ → ((p : ℕ) : 𝓞 D.host.E) ∈ P →

    P.map (RingOfIntegers.mapRingEquiv (D.host.sigmaOf g : D.host.E ≃+* D.host.E)) = P
section nu
variable {D : D7}
def nPsi (D : D7) (z : D.host.E) : D.host.E := ∏ τ : D.what₂.Tau, D.host.sigmaOf (D.eTau τ : D.R.GG) z
end nu
section frob
open scoped Pointwise
variable {D : D7}
end frob
end GlobalTheory.NormUnitInert



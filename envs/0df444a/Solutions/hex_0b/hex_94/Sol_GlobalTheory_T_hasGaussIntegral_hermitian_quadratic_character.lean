-- Prove2me | solution 1 for GlobalTheory.T.hasGaussIntegral_hermitian_quadratic_character
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T03:00:58.254215+00:00
-- url     : https://prove2.me/submissions/1b404a28-c1f4-43d9-8334-89bdfcda4ac1

import Mathlib
import Definitions.hex_d9.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasGaussIntegralHermitianQuadraticCharacter
import Definitions.hex_34.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnipVal
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_ba.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasGaussIntegralHermitianQuadraticCharacterStatement
import Theorems.hex_94.hex_fe.Thm_GlobalTheory_KSp_GaussMain_hasGauss_herm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GlobalTheory.KSp GlobalTheory.SplitUnitary
open GlobalTheory.WeilM (UG IsQuad IsHerm ResEtaPow)
open GlobalTheory.SplitWeil (SB nabs)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] (E : Type) [Field E] [Algebra F E] [TopologicalSpace E] [IsModuleTopology F E] (c : E →ₐ[F] E) (δ : E) (hE : IsQuad c δ) (α : Type) [Fintype α] [DecidableEq α] (ν : Type) [Fintype ν] [DecidableEq ν] (Q : Matrix α α E) (_ : IsHerm c Q) (ψ : AddChar F ℂ) (hψ : Continuous ψ) (_ : ∀ t, ‖ψ t‖ = 1) (_ : ψ ≠ 1) (χ : Eˣ →* Circle) (_ : Continuous χ) (_ : ResEtaPow (R := F) ⊥ χ (Fintype.card α)) [MeasurableSpace (Matrix α ν E)] [BorelSpace (Matrix α ν E)] (μ : Measure (Matrix α ν E)) [μ.IsAddHaarMeasure], ∃ γ₀ : ℂ, ∀ b : Matrix ν ν E, (b.map c)ᵀ = b → b.det ≠ 0 → HasGauss μ (fun x => ψ (2⁻¹ * pr c Q x (x * b))) (γ₀ * sc F χ (Fintype.card α) b.det⁻¹) := by
  first | exact @GlobalTheory.KSp.GaussMain.hasGauss_herm | exact GlobalTheory.KSp.GaussMain.hasGauss_herm | (intros; apply GlobalTheory.KSp.GaussMain.hasGauss_herm <;> assumption)
end _root_.GlobalTheory.T

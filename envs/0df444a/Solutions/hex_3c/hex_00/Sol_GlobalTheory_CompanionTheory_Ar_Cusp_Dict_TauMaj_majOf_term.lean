-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.Dict.TauMaj.majOf_term
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T17:35:59.080778+00:00
-- url     : https://prove2.me/submissions/d9e9fbc6-8f09-4732-b06f-3463706b9230

import Mathlib
import Definitions.hex_ff.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GroupDict
import Definitions.hex_88.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSheetCover
import Definitions.hex_98.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsProved
import Definitions.hex_eb.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_CountingLowerBound_Assembly
import Definitions.hex_ef.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IntEmbInjective
import Definitions.hex_e1.hex_46.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsMajorantOfPositiveFrame
import Theorems.hex_31.hex_da.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_Dict_TauMaj_re_term_cj
import Theorems.hex_7a.hex_7f.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_Dict_TauMaj_vecAt_of_eq
import Theorems.hex_4a.hex_92.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_Dict_TauMaj_vecAt_of_ne
import Theorems.hex_35.hex_77.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_Dict_TauMaj_tm_of_eq
import Theorems.hex_1d.hex_a1.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_Dict_TauMaj_tm_of_ne
import Theorems.hex_30.hex_8c.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_Dict_TauMaj_majOf_P

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.Dict GlobalTheory.CompanionTheory.Ar.Cusp.Dict.TauMaj
open NumberField Matrix GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.FiniteCovolume GroundTheory.Automorphic GlobalTheory.CompanionTheory.Ar.Cusp.Dict
open scoped ComplexOrder
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Ψ : Type} [Fintype Ψ] {j j' n g : ℕ} {Λ : Type}
  [AddCommGroup Λ] [Module (𝓞 E) Λ]
variable {F : UnivFam E Ψ j j' n g Λ} (C : LatEmb F)
namespace GlobalTheory.CompanionTheory.Ar.Cusp.Dict.TauMaj
theorem _root_.solution (Pt : Ψ → Matrix (Fin (j + j')) (Fin (j + j')) ℂ) (hP : ∀ τ, (Pt τ).PosDef)
    (hS : ∀ τ, Pt τ * (C.gr τ)⁻¹ * Pt τ = C.gr τ) (a : C.Arch) (x : Λ) (τ : Ψ) :
    (star (invApply a (vecAt (Pi.basisFun E (Fin (j + j'))) (C.e x)) (plc F τ)) ⬝ᵥ
      ((majOf C Pt hP hS).P (plc F τ) *ᵥ invApply a (vecAt (Pi.basisFun E (Fin (j + j'))) (C.e x)) (plc F τ))).re =
    (star (C.tm a⁻¹ τ *ᵥ C.vec x τ) ⬝ᵥ (Pt τ *ᵥ (C.tm a⁻¹ τ *ᵥ C.vec x τ))).re := by
  rw [majOf_P]
  by_cases h : (plc F τ).embedding = embOf (F.σ τ)
  · rw [atPlc_of_eq Pt h, tm_of_eq C _ h, ← vecAt_of_eq C x h]
    rfl
  · rw [atPlc_of_ne Pt h, tm_of_ne C _ h, ← re_term_cj, ← vecAt_of_ne C x h]
    rfl
end GlobalTheory.CompanionTheory.Ar.Cusp.Dict.TauMaj

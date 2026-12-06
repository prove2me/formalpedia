-- Prove2me | solution 1 for GlobalTheory.KFiniteDense.eq_zero_of_kFin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T06:38:22.995083+00:00
-- url     : https://prove2.me/submissions/e84de3b4-2d14-4511-ae0e-ffa375e25fd7

import Mathlib
import Definitions.hex_d1.hex_5e.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_KTypeExtension
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_89.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemKFinOfMemLowT
import Definitions.hex_cc.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsSmoothCuspFormFrechetModerateGrowthRepStatement
import Definitions.hex_9c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsVacFOfIsVacVec
import Definitions.hex_c5.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsKFinDRep
import Definitions.hex_89.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousWordTranslate
import Definitions.hex_8a.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SobolevFormEqZeroOnSmoothOfKFiniteDiscreteSeries
import Theorems.hex_41.hex_80.Thm_GlobalTheory_KFiniteDense_orbit_eq_zero
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_c2.Thm_GlobalTheory_FockCompare_Chart_sm
import Theorems.hex_a2.hex_f3.Thm_GlobalTheory_IndefiniteRowSideFullHecke_KTypeExtension_kFin_ne_bot
import Theorems.hex_fb.hex_ef.Thm_GlobalTheory_RealWeil_Good_sm
import Theorems.hex_79.hex_01.Thm_GlobalTheory_SmoothCyclic_sm_eq
import Theorems.hex_18.hex_9e.Thm_GlobalTheory_SmoothCyclic_sobCont_transport
import Theorems.hex_bd.hex_db.Thm_GlobalTheory_TypeSum_Std_eq_zero_of_orbit
import Theorems.hex_99.hex_a4.Thm_GlobalTheory_TypeSum_std_of_isDS


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Classical Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.KFiniteDense
open Formalism.REAL Formalism.MainNotions.S GlobalTheory.SmoothGlob GlobalTheory.TypeSum
namespace GlobalTheory.KFiniteDense
theorem _root_.solution : GlobalTheory.Published.HarishChandraModules → ∀ (D : D7) (V : HSp D) (S : D.what₂.Tau → SPar) (M : DSModel V S) (τ : D.what₂.Tau) (ℓ : M.H τ →ₗ[ℂ] ℂ), Sobolev₂ (lieAt V τ) (M.rep τ) ℓ → (∀ w ∈ GlobalTheory.IndefiniteRowSideFullHecke.KTypeExtension.kFin M τ, ℓ w = 0) → ∀ w ∈ M.sm τ, ℓ w = 0 := by
  intro hHC D V S M τ ℓ hℓ h0 w hw
  haveI : CompleteSpace (M.H τ) := (M.ds τ).1
  have h := std_of_isDS hHC (M.ds τ)
  have hℓ' : Sobolev₂ (lieSet (M.ε τ)) (M.σ τ) ℓ :=
    GlobalTheory.SmoothCyclic.sobCont_transport (M.fr_unit τ) (M.fr_gram τ) hℓ
  obtain ⟨a, ha, ha0⟩ := (Submodule.ne_bot_iff _).1 (GlobalTheory.IndefiniteRowSideFullHecke.KTypeExtension.kFin_ne_bot M τ)
  have hw' : Sm (M.ε τ) (M.σ τ) w := (GlobalTheory.SmoothCyclic.sm_eq M τ).le hw
  exact h.eq_zero_of_orbit hℓ' (h.2.2.1 a ha) ha0
    (fun g hg => orbit_eq_zero hHC h hℓ' (fun u hu => h0 u hu) ha hg) hw'
end GlobalTheory.KFiniteDense

-- Prove2me | solution 1 for GlobalTheory.MassConst.chern_form_add_arakelov_function
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T08:21:48.909486+00:00
-- url     : https://prove2.me/submissions/9e81b4af-7f15-4001-89bb-c6a057d22830

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_c7.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MIntEqOfLeviEq
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_61.hex_6a.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Stokes
import Definitions.hex_36.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralChernFormsInvariantUnderMetricChange
import Theorems.hex_ce.hex_9b.Thm_GlobalTheory_MassConst_leviAt_add
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_e5.hex_2a.Thm_ReciprocityTheory_AnForm_M_isPotential_ofFun
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_14.hex_72.Thm_ReciprocityTheory_L2DbarEstimates_Y_leviAt_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.Mean4O
noncomputable section
open GlobalTheory GlobalTheory.MassConst
variable {e : ℕ} {X : Type} [TopologicalSpace X]
namespace GlobalTheory.MassConst
theorem _root_.solution {M : Man e} (K : Calc M) (w : K.V) (f : M.Fun) (hf : M.Smooth f) (σ : Fin (M.n + 1)) :
    LeviEq (M.A σ) (K.c1 (w + K.ar f) σ) (K.c1 w σ + LocPot.ofFun (f σ)) := by
  intro j y hy v
  rw [K.isOneCochain_add w (K.ar f) σ j y hy v, leviAt_add (K.firstChern_isPotential _ σ) (K.firstChern_isPotential _ σ) j hy,
    leviAt_add (K.firstChern_isPotential _ σ) (isPotential_ofFun _ _ (hf σ)) j hy, K.c1_ar f hf σ j y hy v]
end GlobalTheory.MassConst

-- Prove2me | solution 1 for GlobalTheory.MassConst.integral_chern_forms_family_invariant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T09:15:15.58791+00:00
-- url     : https://prove2.me/submissions/1c00bf7d-ef79-4e43-980b-a01dd29ca513

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_c7.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MIntEqOfLeviEq
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_61.hex_6a.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Stokes
import Definitions.hex_36.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralChernFormsInvariantUnderMetricChange
import Theorems.hex_05.hex_a8.Thm_GlobalTheory_MassConst_mInt_const
import Theorems.hex_24.hex_48.Thm_GlobalTheory_MassConst_chern_form_add_arakelov_function
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_cf.hex_42.Thm_GlobalTheory_LeviOnly_mInt_eq_of_leviEq
import Theorems.hex_44.hex_8f.Thm_GlobalTheory_Serre_IsLinearHom_int
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_54.hex_87.Thm_P2M_Formalism_L2_PjFree_regular__int_f20b464cd2c4
import Theorems.hex_4f.hex_b3.Thm_P2M_Formalism_L2_Pj_regular__int_b2f6c2b2cf1a
import Theorems.hex_ff.hex_38.Thm_ReciprocityTheory_AnForm_M_isPotentialAdd
import Theorems.hex_e5.hex_2a.Thm_ReciprocityTheory_AnForm_M_isPotential_ofFun
import Theorems.hex_1c.hex_32.Thm_ReciprocityTheory_AnForm_M_massIndep
import Theorems.hex_9f.hex_53.Thm_ReciprocityTheory_PGsh_Up_U3_IsTeich_int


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
theorem _root_.solution {M : Man e} (K : Calc M) (w : Fin e → K.V) (f : Fin e → M.Fun) (a : ℝ)
    (hf : ∀ i, M.Smooth (f i)) :
    M.int (fun i => K.c1 (w i + K.ar (f i))) (fun _ _ => a) = M.int (fun i => K.c1 (w i)) (fun _ _ => a) := by
  refine congrArg (M.κ * ·) (Finset.sum_congr rfl fun σ _ => ?_)
  show mInt (M.A σ) (fun i => K.c1 (w i + K.ar (f i)) σ) (fun _ => a) =
    mInt (M.A σ) (fun i => K.c1 (w i) σ) (fun _ => a)
  rw [(LeviOnly.mInt_eq_of_leviEq e (M.X σ) (M.A σ) (fun i => K.c1 (w i + K.ar (f i)) σ)
    (fun i => K.c1 (w i) σ + LocPot.ofFun (f i σ)) (fun _ => a) (fun _ => K.firstChern_isPotential _ σ)
    (fun i => isPotentialAdd _ _ _ (K.firstChern_isPotential _ σ) (isPotential_ofFun _ _ (hf i σ)))
    (fun i => chern_form_add_arakelov_function K (w i) (f i) (hf i) σ)).1, mInt_const, mInt_const (M.A σ) (fun i => K.c1 (w i) σ),
    massIndep (M.A σ) (fun i => K.c1 (w i) σ) (fun i => f i σ) (fun _ => K.firstChern_isPotential _ σ) (fun i => hf i σ)]
end GlobalTheory.MassConst

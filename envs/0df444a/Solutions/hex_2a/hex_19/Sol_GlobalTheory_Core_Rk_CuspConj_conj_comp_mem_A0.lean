-- Prove2me | solution 1 for GlobalTheory.Core.Rk.CuspConj.conj_comp_mem_A0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T17:02:47.53336+00:00
-- url     : https://prove2.me/submissions/ac856964-67b0-4e54-9b96-f51c85754008

import Mathlib
import Definitions.hex_1b.hex_df.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IntegrandSZero
import Definitions.hex_72.hex_42.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSmoothAutomorphicFunctionStar
import Definitions.hex_11.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CuspFormsArchimedeanKFiniteStarCompMem
import Theorems.hex_a2.hex_4d.Thm_GlobalTheory_Core_Rk_CuspConj_isKFinite_conj
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_79.hex_24.Thm_GlobalTheory_Cusp_conj_mem_cuspCont
import Theorems.hex_34.hex_07.Thm_GlobalTheory_Cusp_mem_autForms
import Theorems.hex_ef.hex_ac.Thm_GlobalTheory_Grow_IsQuotIntL1_conj
import Theorems.hex_3a.hex_81.Thm_GlobalTheory_Grow_RapidDec_conj
import Theorems.hex_e6.hex_65.Thm_GlobalTheory_Mem_AutConj_isAutFunSm_star
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ComplexConjugate Matrix NNReal
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Cusp GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (FinPl RealMat Lat IsFockVec IsSphOff HidaSetting volQ)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (ip delta swSec sZero IsKFinVec ThetaClause SectionClause CoefClause)
open GlobalTheory.Mem.Th (CptF)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Core.Rk.IP
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk GlobalTheory.Core.Rk.CuspConj
namespace GlobalTheory.Core.Rk.CuspConj
theorem _root_.solution : ∀ (D : D7) (θ : InfFam D) (A : HSp D) (cA : CptF A), IsInfFam θ → ∀ u ∈ A0 θ A cA, (fun g => conj (u g)) ∈ A0 θ A cA := by
  intro D θ A cA hθ u hu
  have hu' : u ∈ autForms θ A (Kinf θ A cA) ⊓ cuspCont A := hu
  show (fun g => conj (u g)) ∈ autForms θ A (Kinf θ A cA) ⊓ cuspCont A
  obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 hu'
  obtain ⟨hs, hk⟩ := mem_autForms.1 h1
  refine Submodule.mem_inf.2 ⟨mem_autForms.2 ⟨?_, isKFinite_conj hk⟩, conj_mem_cuspCont h2⟩
  exact GlobalTheory.Mem.AutConj.isAutFunSm_star D θ hθ A u hs
end GlobalTheory.Core.Rk.CuspConj

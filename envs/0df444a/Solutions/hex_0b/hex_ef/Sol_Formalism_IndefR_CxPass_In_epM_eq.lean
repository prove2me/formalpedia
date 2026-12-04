-- Prove2me | solution 1 for Formalism.IndefR.CxPass.In.epM_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T12:08:52.212922+00:00
-- url     : https://prove2.me/submissions/9fcb3cea-305b-4cd0-b595-0fae137c8a34

import Mathlib
import Definitions.hex_15.hex_fc.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassSk
import Definitions.hex_bb.hex_8e.Def_Formalism_LocalToGlobal_IndefiniteReal_TraceOfDiag
import Definitions.hex_92.hex_d3.Def_Formalism_LocalToGlobal_GlobalTheory_DivPassageP
import Definitions.hex_44.hex_31.Def_Formalism_LocalToGlobal_GlobalTheory_PassageBaseSymmetricLevels
import Definitions.hex_94.hex_1f.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassA
import Theorems.hex_09.hex_37.Thm_Formalism_IndefR_CxPass_epOp_eq_epP
import Theorems.hex_63.hex_73.Thm_Formalism_IndefR_CxPass_In_rep_apply
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.CxPass
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx Formalism.L2.GlobalTheoryTheory.DivPassage
open Formalism.IndefR.CxPass.In
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {m : ℕ}
  (I : In K G Pl0 T m)
namespace Formalism.IndefR.CxPass.In
theorem _root_.solution (h1 : I.ρf 1 = 1) (hm : ∀ g h, I.ρf (g * h) = I.ρf g * I.ρf h) (P : Subgroup G) (ψ : P →* Kˣ)
    (χ : P →* (𝓞 K)ˣ) (hχ : ∀ h, (((χ h : (𝓞 K)ˣ) : 𝓞 K) : K) = ((ψ h : Kˣ) : K)) :
    (I.epM P ψ).mulVecLin = Formalism.IndefR.TransferLatticeStatement.epP P χ (I.rep h1 hm) := by
  classical
  rw [← epOp_eq_epP (I.rep h1 hm) P ψ χ hχ]
  apply LinearMap.ext
  intro x
  unfold epM Formalism.IndefR.IndefiniteEpsilonOperator.epOp
  rw [Matrix.mulVecLin_apply, Matrix.smul_mulVec, Matrix.sum_mulVec, LinearMap.smul_apply, LinearMap.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Matrix.smul_mulVec, LinearMap.smul_apply, rep_apply, map_inv]
end Formalism.IndefR.CxPass.In

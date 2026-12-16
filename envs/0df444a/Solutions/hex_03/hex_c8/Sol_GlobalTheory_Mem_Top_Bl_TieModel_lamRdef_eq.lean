-- Prove2me | solution 1 for GlobalTheory.Mem.Top.Bl.TieModel.lamRdef_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T17:00:59.390783+00:00
-- url     : https://prove2.me/submissions/daa77958-542a-46b4-bf58-7000d6a99266

import Mathlib
import Definitions.hex_d7.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MovedReadingSameMapsBaseReadingAgrees
import Definitions.hex_ba.hex_1d.Def_Formalism_LocalToGlobal_Columns_InvariantSubspaceCoordsX
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_2c.hex_16.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EventuallyCongOne
import Definitions.hex_63.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HcParameterEAddHalfShiftLeBSucc
import Definitions.hex_b8.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsUniqueIsCrd
import Theorems.hex_bc.hex_d6.Thm_GlobalTheory_Mem_Top_Bl_TieModel_isWtOfPar_unique
import Theorems.hex_69.hex_c0.Thm_GlobalTheory_Mem_Top_Bl_TieModel_isWtOfPar_sgTrue
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_af.hex_05.Thm_GlobalTheory_ForcedWeights_dpar_eq
import Theorems.hex_08.hex_34.Thm_GlobalTheory_ForcedWeights_lamRForced
import Theorems.hex_c5.hex_80.Thm_GlobalTheory_SignedHC_GridData_dpar_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.Top.Bl.TieModel
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.Mem GlobalTheory.Mem.Col2 NumberField IsDedekindDomain Formalism.L2.DIV Formalism.L2.Col
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links
namespace GlobalTheory.Mem.Top.Bl.TieModel
theorem _root_.solution (X : Stages) (τ) (i : Fin X.toD7.sp.X'.rank) (i' : Fin (X.B.R.N X.B.R.m - 1)) (e : (i : ℕ) = i') :
    (Bridge.lamRdef (Ptw X.toD7) τ).w i = (X.B.wts.sgTrue τ).w i' := by
  refine isWtOfPar_unique ?_ (GlobalTheory.ForcedWeights.lamRForced X.toD7 τ) (isWtOfPar_sgTrue X.toD7 τ) i i' e
  rw [GlobalTheory.ForcedWeights.dpar_eq]
  intro x hx
  obtain ⟨_, -, rfl⟩ := Finset.mem_image.1 hx
  rfl
end GlobalTheory.Mem.Top.Bl.TieModel

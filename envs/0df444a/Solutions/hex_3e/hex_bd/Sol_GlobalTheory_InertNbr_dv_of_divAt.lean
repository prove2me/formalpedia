-- Prove2me | solution 1 for GlobalTheory.InertNbr.dv_of_divAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T15:09:00.63956+00:00
-- url     : https://prove2.me/submissions/d4096f53-5902-4ccc-9d6a-e4077c7f3e35

import Mathlib
import Definitions.hex_c2.hex_87.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NVNeZero
import Definitions.hex_b9.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemIdSZpowIff
import Definitions.hex_6d.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CardKilledByInType
import Definitions.hex_2f.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DecoRawMulIdem
import Definitions.hex_ed.hex_78.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InvMulIntAway
import Definitions.hex_65.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RealizationFamilyNormalOperators
import Definitions.hex_8c.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsSphericalDoubleCosetLabelIffDecreasing
import Definitions.hex_a2.hex_80.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsUnitaryElementaryDivisorsInertPrime
import Definitions.hex_27.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CorrectionOfTransport
import Definitions.hex_a3.hex_25.Def_Formalism_LocalToGlobal_Columns_InputsGenus
import Definitions.hex_bb.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InertNeighboursLiftsDoubleCosetTranslates
import Theorems.hex_d7.hex_38.Thm_GlobalTheory_InertNbr_dv_map
import Theorems.hex_bc.hex_64.Thm_GlobalTheory_InertNbr_mem_lamHat
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_34.hex_5d.Thm_GlobalTheory_DivDual_divAt_iff
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_c8.hex_83.Thm_GlobalTheory_IdemSupport_mem_intAE_iff
import Theorems.hex_1e.hex_fe.Thm_GlobalTheory_LevSplit_finSw_incA
import Theorems.hex_53.hex_71.Thm_GlobalTheory_LevSplit_swp_bij
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.Col2
set_option maxHeartbeats 1000000
noncomputable section
open GlobalTheory GlobalTheory.InertNbr
open Formalism.L2.Col GlobalTheory.LevSplit GlobalTheory.IdemSupport
variable {D : D7} {V : HSp D} {Λ : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E)} {Q : Pl D.host.E} {e : AE D}
namespace GlobalTheory.InertNbr
theorem _root_.solution (hβ : IsBaseFrame V 1 Λ 1) {ϖ : D.host.E} {d : List ℤ} {g : GA D V} (h : DivAt V e ϖ d g) :
    GlobalTheory.DivDual.Dv (fun z => ∀ i, z i ∈ Formalism.L2.Herm.intAf D.host.F D.host.E) (· ∈ Formalism.L2.Herm.intAf D.host.F D.host.E)
      (finSw D e) (fun i : Fin V.rank => iA D.host.F D.host.E (ϖ ^ d.getD i.1 0)) (finE V g).1 := by
  have hs : Function.Surjective (swapAE D) := (swp_bij (F := D.host.F) (E := D.host.E)).2
  have h1 := dv_map (swapAE D) hs (Λ := fun y => y ∈ Formalism.L2.NTheta.LamHat V) (O := fun x => x ∈ intAE D)
    (O' := fun x => x ∈ Formalism.L2.Herm.intAf D.host.F D.host.E) (mem_lamHat hβ) (fun x => mem_intAE_iff x)
    ((GlobalTheory.DivDual.divAt_iff V e ϖ d g).1 h).2
  have e1 : (finMat D.sp.cm.sig V.gram g).map (swapAE D) = (finE V g).1 := rfl
  have e2 : swapAE D (finPart D e) = finSw D e := rfl
  have e3 : (fun i : Fin V.rank => swapAE D (finPart D (incA D (ϖ ^ d.getD i.1 0)))) =
      fun i : Fin V.rank => iA D.host.F D.host.E (ϖ ^ d.getD i.1 0) := funext fun i => finSw_incA _
  rw [e1, e2, e3] at h1
  exact h1
end GlobalTheory.InertNbr

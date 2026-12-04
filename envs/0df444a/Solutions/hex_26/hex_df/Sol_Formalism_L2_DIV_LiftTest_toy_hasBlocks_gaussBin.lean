-- Prove2me | solution 1 for Formalism.L2.DIV.LiftTest.toy_hasBlocks_gaussBin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T09:47:50.307753+00:00
-- url     : https://prove2.me/submissions/19cabab4-10a1-4e63-8dd6-7efad859cf20

import Mathlib
import Definitions.hex_dd.hex_d9.Def_Formalism_LocalToGlobal_Divisibility_LiftLat
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_a1.hex_60.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ConjugateWeightLatticeOfGeneral
import Definitions.hex_33.hex_5b.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_CommutingTwist
import Definitions.hex_dc.hex_f7.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ClassSumDualGeOfFamily
import Definitions.hex_78.hex_6c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IndexBasic
import Definitions.hex_ae.hex_d2.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualLattice
import Definitions.hex_4e.hex_83.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_RamBasic
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_40.hex_95.Thm_Formalism_L2_Col_heckePolyOf_gaussBin
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_88.hex_94.Thm_P2M_Formalism_L2_Col_blockPoly_succ__2e9c7e6e0caf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply



set_option autoImplicit false
open Module NumberField IsDedekindDomain Polynomial
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV Formalism.L2.DIV.LiftTest
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.Col Formalism.L2.DIV.Test
variable (G : Type) [Group G] [Fintype G]
namespace Formalism.L2.DIV.LiftTest
theorem _root_.solution : HasBlocks (1 + 1) (fun _ : (Set.univ : Set Unit) => 2) 1
    [fun P : (Set.univ : Set Unit) => firstValA (fun _ : Unit => (1 : ℚˣ)) (fun _ => 1) (fun _ => 2) 1 (P : Unit)]
    (fun i => (gaussBin 2 2 i.2 : ℚ)) := by
  intro P
  have h := heckePolyOf_gaussBin (L := ℚ) 2 2 1
  simp only [one_pow, one_mul] at h
  show ([fun P : (Set.univ : Set Unit) => firstValA (fun _ : Unit => (1 : ℚˣ)) (fun _ => 1) (fun _ => 2) 1 (P : Unit)].map
    fun ν => blockPoly (ν P) 2 1).prod ∣ heckePolyOf (1 + 1) 2 fun i => (gaussBin 2 2 i : ℚ)
  rw [show (1 + 1 : ℕ) = 2 from rfl, h]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  have e : firstValA (fun _ : Unit => (1 : ℚˣ)) (fun _ => 1) (fun _ => 2) 1 (P : Unit) = 2 := by
    simp [firstValA]
  rw [e, blockPoly_succ' (1 : ℚ) 2 1]
  have e2 : (1 : ℚ) * ((2 : ℕ) : ℚ) = 2 := by norm_num
  rw [e2]
  exact Dvd.intro_left _ rfl
end Formalism.L2.DIV.LiftTest

-- Prove2me | solution 1 for Formalism.L2.DIV.lift_lattices
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T10:13:20.33597+00:00
-- url     : https://prove2.me/submissions/4aeb4d6c-201f-47e5-823a-869bb57c1054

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
import Theorems.hex_e7.hex_16.Thm_Formalism_L2_DIV_BlockDat_lf_Tl_isLattice
import Theorems.hex_1e.hex_d5.Thm_Formalism_L2_DIV_BlockDat_lf_cutZ_isLattice
import Theorems.hex_39.hex_e0.Thm_Formalism_L2_DIV_BlockDat_lf_delZ_isLattice
import Theorems.hex_70.hex_67.Thm_Formalism_L2_DIV_BlockDat_lf_delZ_le
import Theorems.hex_09.hex_15.Thm_Formalism_L2_DIV_BlockDat_lf_cutZ_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Polynomial
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.DivisionValues Formalism.L2.Indef
namespace Formalism.L2.DIV
theorem _root_.solution : LiftLattices := by
  intro K _ _ _ G _ _ Pl0 B ℓ Z v0 s h
  exact ⟨BlockDat.lf_Tl_isLattice (Z := Z) h, BlockDat.lf_cutZ_isLattice (Z := Z) h, BlockDat.lf_delZ_isLattice (Z := Z) h, BlockDat.lf_delZ_le (Z := Z) h,
    BlockDat.lf_cutZ_le (Z := Z) h⟩
end Formalism.L2.DIV

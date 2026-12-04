-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LocUnramB.inv_int_loU
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:58:16.413486+00:00
-- url     : https://prove2.me/submissions/0b52b598-2cfe-44b6-a2d9-686c911ebb9f

import Mathlib
import Definitions.hex_69.hex_43.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocModel
import Definitions.hex_83.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LsDatumBCut
import Definitions.hex_eb.hex_c7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalSplitTypeMixedSecond
import Definitions.hex_0b.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocUnramB
import Theorems.hex_3d.hex_a8.Thm_Formalism_L2_SG_Pf_LocUnramB_det_loU
import Theorems.hex_98.hex_5c.Thm_Formalism_MainNotions_LocalModelPeriodLattices_isInt_inv_of
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LocUnramB
open NumberField IsDedekindDomain ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups MeasureTheory
open Classical
variable {B : Type} [CommRing B] (R : Subring B) {n : ℕ}
theorem solution {A : Matrix (Fin n) (Fin n) B} (h : IsLoU A) (hi : ∀ i j, A i j ∈ R) : ∀ i j, A⁻¹ i j ∈ R := by
  exact Formalism.MainNotions.LocalModelPeriodLattices.isInt_inv_of R A hi 1 R.one_mem (by rw [det_loU h, mul_one])

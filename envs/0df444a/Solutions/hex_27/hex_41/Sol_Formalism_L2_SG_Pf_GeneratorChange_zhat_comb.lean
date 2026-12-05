-- Prove2me | solution 1 for Formalism.L2.SG.Pf.GeneratorChange.zhat_comb
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:40:31.666929+00:00
-- url     : https://prove2.me/submissions/8ef081fd-c230-4f99-97d9-73823be040d9

import Mathlib
import Definitions.hex_05.hex_b4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LastCoordMem
import Definitions.hex_62.hex_1a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalDiscriminantIsUnit
import Definitions.hex_a2.hex_ce.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocRealAtOrd
import Definitions.hex_bd.hex_97.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_GeneratorChange
import Theorems.hex_b3.hex_21.Thm_Formalism_L2_SG_Pf_GeneratorChange_h_sum_left
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.GeneratorChange
open Formalism.MainNotions.S Formalism.MainNotions.S.Loc Formalism.L2.SG.Pf.AtPt
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V)
open Formalism.L2.SG.Pf.BBTie
variable {r : ℕ}
theorem solution (f f' : Fin (r + 1) → V) (C : Matrix (Fin (r + 1)) (Fin (r + 1)) E) :
    H.Zhat f (comb C f') = H.Zhat f f' * C := by
  ext a b
  simp only [HermSp.Zhat, Matrix.of_apply, Matrix.mul_apply, comb]
  rw [h_sum_left]
  exact Finset.sum_congr rfl fun c _ => by rw [H.h_smul_left, mul_comm]

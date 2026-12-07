-- Prove2me | solution 1 for GlobalTheory.HorizPole.EN_xiExt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T11:17:28.65174+00:00
-- url     : https://prove2.me/submissions/d8ef109a-6769-458e-abda-f71826f131f1

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_bc.hex_00.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinXiExtMemRigidTensorIffStatement
import Definitions.hex_99.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HorizontalModBreuilKisinOfEulerNoPole
import Theorems.hex_26.hex_b9.Thm_GlobalTheory_BK_PhiMod_EN_apply
import Theorems.hex_04.hex_6a.Thm_GlobalTheory_BK_PhiMod_conn_xiExt
import Theorems.hex_b5.hex_8f.Thm_GlobalTheory_BK_PhiMod_xiExt_smul_tot


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.HorizPole
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [Algebra O K]
  [IsUnitBall O K] {l e a : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] [Fact l.Prime] [NormedAlgebra ℚ_[l] K]
  [NeZero e] [NeZero a] [TameDescentExponentData K l e a] {η H : ℕ}
namespace GlobalTheory.HorizPole
theorem _root_.solution (D : BKDat O K l e a ι η H) (w : Vec K a ι) :
    D.EN (D.xiExt w) = D.xiExt (fun τ i => E K l e * N K (w τ i)) := by
  rw [PhiMod.EN_apply, PhiMod.conn_xiExt]
  exact (D.xiExt_smul_tot (fun _ => E K l e) _).symm
end GlobalTheory.HorizPole

-- Prove2me | solution 1 for GlobalTheory.PullbackComparison.rset_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:04:21.050489+00:00
-- url     : https://prove2.me/submissions/27a3dfe5-3841-4195-bb20-49a43e4fef02

import Mathlib
import Definitions.hex_9c.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ConstC
import Definitions.hex_2f.hex_7b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocJEqMeas
import Definitions.hex_7a.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierJointQuotMeas
import Definitions.hex_b6.hex_f0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_RowsBij
import Definitions.hex_70.hex_95.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_BesselFrame
import Definitions.hex_ce.hex_76.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BaseOfCore
import Definitions.hex_a9.hex_14.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_Choice
import Definitions.hex_28.hex_9f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_EquivPf
import Definitions.hex_ea.hex_21.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_WuDecayAll
import Definitions.hex_d4.hex_58.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalHaarMeasuresPullbackRealGroup
import Theorems.hex_87.hex_6b.Thm_GlobalTheory_PullbackComparison_eM_mul
import Theorems.hex_58.hex_d9.Thm_GlobalTheory_PullbackComparison_eM_inv
import Theorems.hex_1f.hex_20.Thm_GlobalTheory_PullbackComparison_nDict

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf
open GlobalTheory GlobalTheory.PullbackComparison
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D} (C : Choice X 1)
namespace GlobalTheory.PullbackComparison
theorem _root_.solution {Y : Full X} {u : D.what₂.Word} (t : GlobalTheory.TypeAsm.GT Y u) (x : X.B.I.Ginf) (τ : D.what₂.Tau) :
    Matrix.of (eM C τ (x (vOf X τ))) ∈ Rset D.R.k D.R.rS (GlobalTheory.TypeAsm.gamT C t τ)⁻¹ ↔
      (x (vOf X τ) ∈ Formalism.L2.SG.Pf.WuDec.Nloc X u (vOf X τ) ∧
        (t.pt.1⁻¹ * x * t.pt.1) (vOf X τ) ∈ Formalism.L2.SG.Pf.WuDec.Nloc X u (vOf X τ)) := by
  have hg : GlobalTheory.TypeAsm.gamT C t τ = Matrix.of (eM C τ (t.pt.1 (vOf X τ))) := rfl
  have hc : (GlobalTheory.TypeAsm.gamT C t τ)⁻¹ * Matrix.of (eM C τ (x (vOf X τ))) * ((GlobalTheory.TypeAsm.gamT C t τ)⁻¹)⁻¹ =
      Matrix.of (eM C τ ((t.pt.1⁻¹ * x * t.pt.1) (vOf X τ))) := by
    rw [hg, eM_inv, eM_inv, inv_inv]
    show _ = Matrix.of (eM C τ ((t.pt.1 (vOf X τ))⁻¹ * x (vOf X τ) * t.pt.1 (vOf X τ)))
    rw [eM_mul, eM_mul]
    rfl
  show (_ ∈ Formalism.QuantumDeterminants.Nset D.R.k D.R.rS ∧ _ ∈ Formalism.QuantumDeterminants.Nset D.R.k D.R.rS) ↔ _
  rw [hc, nDict C u, nDict C u]
end GlobalTheory.PullbackComparison

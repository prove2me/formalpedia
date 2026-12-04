-- Prove2me | Definitions.hex_d4.hex_58.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalHaarMeasuresPullbackRealGroup
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalHaarMeasuresPullbackRealGroup
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T00:53:18.888253+00:00
-- url     : https://prove2.me/theorems/d458be07-c9b8-58ce-89d6-7e194b3e9fda
-- title:
--   Local Haar Measures Pullback Real Group
-- statement:
--   Definitions and structural lemmas for Local Haar Measures Pullback Real Group, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LocalHaarMeasuresPullbackRealGroup.lean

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
import Theorems.hex_0e.hex_3f.Thm_Formalism_HermitianLatticeCounting_P_S4aux_y_facts
import Theorems.hex_e6.hex_0a.Thm_Formalism_L2_SG_Pf_LocJEq_y_facts
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm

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
namespace GlobalTheory.PullbackComparison
end GlobalTheory.PullbackComparison
namespace GlobalTheory.PullbackComparison
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D} {θ : ℝ} (C : Choice X θ)
def eM (τ : D.what₂.Tau) : Formalism.REAL.UJ (X.B.I.ε (vOf X τ)) → Formalism.QuantumDeterminants.Mt D.R.k D.R.rS :=
  fun γ => Matrix.of.symm (Formalism.L2.SG.RealObj.trG (C.Q τ) (C.Qi τ) γ)
end GlobalTheory.PullbackComparison
namespace GlobalTheory.PullbackComparison
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Smap
variable {D : D7} {X : HidaSetting D} {θ : ℝ} (C : Choice X θ)
def cY (τ : D.what₂.Tau) : Formalism.REAL.UJ (X.B.I.ε (vOf X τ)) :=
  Formalism.L2.SG.Pf.LocJEq.ujOf' (C.Q τ * C.y τ * C.Qi τ) (Formalism.L2.SG.Pf.LocJEq.y_facts C τ).2.1
end Smap
section Rs
variable {D : D7} {X : HidaSetting D} (C : Choice X 1)
end Rs
end GlobalTheory.PullbackComparison
namespace GlobalTheory.PullbackComparison
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Place
variable {D : D7} {X : HidaSetting D} (C : Choice X 1) {Y : Full X} {u : D.what₂.Word} (t : GlobalTheory.TypeAsm.GT Y u)
  (τ : D.what₂.Tau)
end Place
end GlobalTheory.PullbackComparison
namespace GlobalTheory.PullbackComparison
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Weil
variable {D : D7} {X : HidaSetting D} (C : Choice X 1) {Y : Full X} {u : D.what₂.Word} (t : GlobalTheory.TypeAsm.GT Y u)
  (τ : D.what₂.Tau)
end Weil
end GlobalTheory.PullbackComparison
namespace GlobalTheory.PullbackComparison
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end GlobalTheory.PullbackComparison



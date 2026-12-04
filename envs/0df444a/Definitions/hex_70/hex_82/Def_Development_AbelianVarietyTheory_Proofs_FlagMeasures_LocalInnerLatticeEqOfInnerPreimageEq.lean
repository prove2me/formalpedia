-- Prove2me | Definitions.hex_70.hex_82.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalInnerLatticeEqOfInnerPreimageEq
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalInnerLatticeEqOfInnerPreimageEq
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T18:44:36.60893+00:00
-- url     : https://prove2.me/theorems/708228e8-8e6c-578c-8c4f-58b062bfc488
-- title:
--   Local Inner Lattice Eq Of Inner Preimage Eq
-- statement:
--   Definitions and structural lemmas for Local Inner Lattice Eq Of Inner Preimage Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LocalInnerLatticeEqOfInnerPreimageEq.lean

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_42.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NumberFieldLatticeDeterminedByLocalLattices
import Definitions.hex_6a.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalOrthogonalProjCommComplementUnitary
import Definitions.hex_e5.hex_c4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ScalarFramePfA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.Unfold.InnerLoc
variable {D : D7}
def phiG {T : D.host.E} (G : LFlag (VS D) D.R.rS T) : (VS D).V →ₗ[D.host.E] (Fin D.R.rS → D.host.E) :=
  LinearMap.pi fun a => (VS D).hT (G.fl.e a)
section Loc
variable (Z : LocDat D) (p : PlF D)
def sigP {T : D.host.E} (G : LFlag (VS D) D.R.rS T) {m : ℕ} (l : Fin m → (VS D).V)
    (c : Fin m → Fin D.R.rS → D.host.E) : Vp D p →ₗ[(D.s.atP p).Ep] Vp D p :=
  ∑ i, (∑ k, (D.s.atP p).ιE (c i k) • GlobalTheory.FrameProj.hR Z p (baseChange₂ D p (G.fl.e k))).smulRight (baseChange₂ D p (l i))
end Loc
end GlobalTheory.Unfold.InnerLoc
end



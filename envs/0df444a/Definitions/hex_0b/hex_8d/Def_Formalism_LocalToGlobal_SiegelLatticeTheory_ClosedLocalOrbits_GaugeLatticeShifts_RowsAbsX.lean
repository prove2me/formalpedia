-- Prove2me | Definitions.hex_0b.hex_8d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RowsAbsX
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RowsAbsX
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T11:18:07.783273+00:00
-- url     : https://prove2.me/theorems/0b8d531d-4f38-572d-bd34-ca39cd33d8a0
-- title:
--   Rows Abs X
-- statement:
--   Definitions and structural lemmas for Rows Abs X, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/RowsAbsX.lean

import Mathlib
import Definitions.hex_4b.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_PoincareConstantEq
import Definitions.hex_08.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_RealObj
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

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
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.FourierDecayAlt Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full
open Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups
namespace Formalism.L2.SG.RowsAbsX
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Gen
end Gen
section Inputs
variable {D : D7} (X : HidaSetting D) (Y : Full X) (u u' : D.what₂.Word)
def PtUniq : Prop :=
  ∀ (t : TermDef.Term D u u' (X.Fu u) (Y.what₂ u)) (w w' : Point D.host.E (D.R.rS + 1)), t.atPt w → t.atPt w' → w = w'
def OONormLe (δ : ∀ p : PlF D, (D.s.atP p).Fp) (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep)
    (sc : ℝ) (i0 i0' : ∀ _ : InfinitePlace X.B.I.F, Fin D.R.k) (νq : X.B.I.Ginf → Measure X.B.I.Ginf) : Prop :=
  ∀ (s : TermOp.GTerm X u u' (X.Fu u) (X.Fu u') (Y.what₂ u) (Y.what₂ u')) (w : Point D.host.E (D.R.rS + 1)),
    s.toTerm.generic → s.toTerm.G ≠ 0 → s.toTerm.atPt w →
      |PairVal.vRdef D u u' (X.Fu u) (Y.what₂ u) δ M s.toTerm| *
          ‖PackageTie.hsEmb (RealObj.unscaledOperatorAtPointRepresentative X u u' sc i0 i0' νq w)‖ ≤
        ‖PackageTie.hsEmb (TermOp.OOt s)‖
def AmpLower : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ s : TermOp.GTerm X u u' (X.Fu u) (X.Fu u') (Y.what₂ u) (Y.what₂ u'),
    c * ‖PackageTie.hsEmb (TermOp.OOt s)‖ ≤ ‖(Y.tO u u').vec s‖
def WeightBound (nc : ℝ) : Prop :=
  ∃ C : ℝ, ∀ (p : TB.Pt D.host.E) (w : Point D.host.E (D.R.rS + 1)), DataInst.ptOfList (D.R.rS + 1) p = some w →
    (∃ γ, RealObj.IsPtRep X u u' w γ) → (∃ t : TermDef.Term D u u' (X.Fu u) (Y.what₂ u), t.G ≠ 0 ∧ t.atPt w) →
      Real.sqrt (RealObj.nW X u u' w) ≤
        C * |Real.sqrt (n0 nc (D.mem u).A.T (D.mem u').A.T w) * DataInst.phi (D.R.rS + 1) p|
end Inputs
section Main
variable {D : D7} {X : HidaSetting D} {Y : Full X} {u u' : D.what₂.Word}
end Main
end Formalism.L2.SG.RowsAbsX



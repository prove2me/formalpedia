-- Prove2me | Definitions.hex_b9.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GoodLoc
-- name    : Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GoodLoc
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T00:02:45.927807+00:00
-- url     : https://prove2.me/theorems/b9d0fcf9-cc1f-5c55-8164-d6ea2b1901df
-- title:
--   Good Loc
-- statement:
--   Definitions and structural lemmas for Good Loc, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/GoodLoc.lean

import Mathlib
import Definitions.hex_4b.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_PoincareConstantEq
import Definitions.hex_cc.hex_64.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_LocWSOf
import Definitions.hex_3d.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_Vanish
import Definitions.hex_a5.hex_a9.Def_Formalism_PeriodIntegrals_BesselMapUniq
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_d9.hex_95.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsFundOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf
namespace GlobalTheory.TypeAsm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D}
abbrev GT (Y : Full X) (u : D.what₂.Word) : Type := GTerm X u u (X.Fu u) (X.Fu u) (Y.what₂ u) (Y.what₂ u)
def trI (C : Choice X 1) (x : X.B.I.Ginf) : D.what₂.Tau → Formalism.QuantumDeterminants.Mt D.R.k D.R.rS :=
  fun τ => Matrix.of.symm (Formalism.L2.SG.RealObj.trG (C.Q τ) (C.Qi τ) (x (vOf X τ)))
def gamT (C : Choice X 1) {Y : Full X} {u : D.what₂.Word} (t : GT Y u) (τ : D.what₂.Tau) : MatKR D.R.k D.R.rS :=
  Formalism.L2.SG.RealObj.trG (C.Q τ) (C.Qi τ) (t.pt.1 (vOf X τ))
def covN (C : Choice X 1) (Y : Full X) (u : D.what₂.Word) : ℝ≥0∞ :=
  Measure.pi (fun _ : D.what₂.Tau => muNB D 1) (trI C '' Y.FN u)
def FundR {Y : Full X} {u : D.what₂.Word} (t : GT Y u) (K : Set X.B.I.Ginf) : Prop :=
  MeasurableSet K ∧ ∀ x ∈ Formalism.L2.SG.TermOp.Vanish.Rset t, ∃! q, q ∈ ROinf t ∧ q * x ∈ K
def phiV (C : Choice X 1) (τ : D.what₂.Tau) (y : (VS D).V) : Fin (2 * D.R.rS + D.R.k + 1) → ℂ :=
  C.Qi τ *ᵥ rv X.B.I (vOf X τ) (X.crd y)
def GoodLoc (C : Choice X 1) (hB : WuBessel C) : Prop :=
  LocFactor C ∧ ∀ u τ, GoodW D τ u u 1 (locW C u u τ) ∧ GoodS D (lamD D τ) (locS hB u u τ)
def LocDatC : Prop :=
  ∀ (D : D7) (X : HidaSetting D), Nonempty D.what₂.Word → Formalism.L2.SG.ConcreteSettingExists.GapHyp D → Formalism.BasicNotions.dsigTie D →
    ∃ (C : Choice X 1) (hB : WuBessel C), GoodLoc C hB
end GlobalTheory.TypeAsm



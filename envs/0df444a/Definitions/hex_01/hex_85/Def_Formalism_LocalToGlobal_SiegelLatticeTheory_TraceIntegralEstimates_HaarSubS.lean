-- Prove2me | Definitions.hex_01.hex_85.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_HaarSubS
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_HaarSubS
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T17:51:39.989724+00:00
-- url     : https://prove2.me/theorems/018545bf-c604-5b83-b0b3-e80a8910fb66
-- title:
--   Haar Sub S
-- statement:
--   Definitions and structural lemmas for Haar Sub S, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/TraceIntegralEstimates/HaarSubS.lean

import Mathlib
import Definitions.hex_75.hex_4e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_EnergyInst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S
namespace Formalism.L2.S.Pv.HaarSubS
open Formalism.L2.SG.HidaSetting
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
def Hu (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (u : D.what₂.Word) : Set X.B.I.Ginf :=
  Hset X.B.I (Set.range (fun a => X.eR a) ∪ Set.range (fun a => X.fR a) ∪ {X.zR u})
def SDecomp : Prop :=
  ∀ (D : D7) (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (u : D.what₂.Word),
    IsClosed (X.SinfU u) ∧ (1 : X.B.I.Ginf) ∈ X.SinfU u ∧
    (∀ a ∈ X.SinfU u, ∀ b ∈ X.SinfU u, a * b ∈ X.SinfU u) ∧ (∀ a ∈ X.SinfU u, a⁻¹ ∈ X.SinfU u) ∧
    (1 : X.B.I.Ginf) ∈ X.NinfU u ∧ (∀ a ∈ X.NinfU u, ∀ b ∈ X.NinfU u, a * b ∈ X.NinfU u) ∧
    (∀ a ∈ X.NinfU u, a⁻¹ ∈ X.NinfU u) ∧
    IsCompact (Hu X u) ∧ (1 : X.B.I.Ginf) ∈ Hu X u ∧ (∀ a ∈ Hu X u, ∀ b ∈ Hu X u, a * b ∈ Hu X u) ∧
    (∀ a ∈ Hu X u, a⁻¹ ∈ Hu X u) ∧
    (∀ h ∈ Hu X u, ∀ n ∈ X.NinfU u, h * n * h⁻¹ ∈ X.NinfU u) ∧
    (∀ n ∈ X.NinfU u, ∀ h ∈ Hu X u, n * h ∈ X.SinfU u) ∧
    (∀ s ∈ X.SinfU u, ∃ n ∈ X.NinfU u, ∃ h ∈ Hu X u, s = n * h)
def MeasN : Prop :=
  ∀ (D : D7) (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (u : D.what₂.Word),
    (∀ K : Set X.B.I.Ginf, IsCompact K → X.muN u K < ⊤) ∧
    (∀ n ∈ X.NinfU u, (X.muN u).map (fun x => x * n) = X.muN u) ∧
    (X.muN u).map (fun x => x⁻¹) = X.muN u ∧
    ∀ h ∈ Hu X u, (X.muN u).map (fun x => h * x * h⁻¹) = X.muN u
def MeasH : Prop :=
  ∀ (D : D7) (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (u : D.what₂.Word),
    IsFiniteMeasure (X.muH u) ∧ (∀ h ∈ Hu X u, (X.muH u).map (fun x => x * h) = X.muH u) ∧
    (X.muH u).map (fun x => x⁻¹) = X.muH u
def NuQSFinite : Prop :=
  ∀ (D : D7) (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (u : D.what₂.Word), SFinite (X.nuQ u)
end Formalism.L2.S.Pv.HaarSubS



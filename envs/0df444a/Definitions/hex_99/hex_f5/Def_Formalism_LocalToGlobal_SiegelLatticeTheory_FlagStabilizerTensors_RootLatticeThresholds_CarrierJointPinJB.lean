-- Prove2me | Definitions.hex_99.hex_f5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierJointPinJB
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierJointPinJB
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T05:55:29.776411+00:00
-- url     : https://prove2.me/theorems/99f5d4c5-c5a5-5e5e-9d58-2765aebf8d3f
-- title:
--   Carrier Joint Pin JB
-- statement:
--   Definitions and structural lemmas for Carrier Joint Pin JB, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CarrierJointPinJB.lean

import Mathlib
import Definitions.hex_a4.hex_31.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierJointPin
import Definitions.hex_5c.hex_3d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_DetUpMatSub
import Definitions.hex_4b.hex_99.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_PtCellUniq
import Definitions.hex_8e.hex_b4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGramActL
import Definitions.hex_08.hex_1d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierEnergyPfLoc
import Definitions.hex_58.hex_0e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_DistinctWordsDistinctParameters
import Definitions.hex_cb.hex_5e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LeviTens
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_54.hex_f3.Thm_Formalism_FourierDecayAlt_P_HermitianFormRankFour_complete
import Theorems.hex_f0.hex_56.Thm_Formalism_FourierDecayAlt_P_HermitianFormSums_complete
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_4b.hex_ca.Thm_Formalism_FourierDecayAlt_P_SkewHermitianParts_complete
import Theorems.hex_9f.hex_89.Thm_Formalism_FourierDecayAlt_P_Ux11_loc
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base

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
open scoped ENNReal
open Matrix
namespace Formalism.L2.SG.Pf.Carrier.JointPinJB
open Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.EnergyCut Formalism.L2.SG.Pf.Carrier Formalism.L2.SG.Pf.Carrier.JointPf
  Formalism.L2.SG.Pf.Carrier.JointQuot Formalism.L2.SG.Pf.Carrier.JointPin
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
def HlocU (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (u : D.what₂.Word) (v : InfinitePlace X.B.I.F) :
    Set (Formalism.REAL.UJ (X.B.I.ε v)) :=
  {s | ∀ x ∈ Set.range X.eR ∪ Set.range X.fR ∪ {X.zR u},
    uMat s *ᵥ Formalism.L2.SG.HidaSetting.rv X.B.I v x = Formalism.L2.SG.HidaSetting.rv X.B.I v x}
def WlocEqv (X : Formalism.L2.SG.HidaSetting.HidaSetting D) : Prop :=
  ∀ (u : D.what₂.Word) (v : InfinitePlace X.B.I.F) (s : Formalism.REAL.UJ (X.B.I.ε v)), s ∈ HlocU X u v →
    ∀ x, X.Wloc u v (s * x) = X.piLoc u v (matQ (X.B.I.ε v) (X.wfr u v) (uMat s)) (X.Wloc u v x)
def JvConj (X : Formalism.L2.SG.HidaSetting.HidaSetting D) : Prop :=
  ∀ (u u' : D.what₂.Word) (v : InfinitePlace X.B.I.F) (h h' : Formalism.REAL.UJ (X.B.I.ε v)), h ∈ HlocU X u v →
    h' ∈ HlocU X u' v → ∀ (ν : Measure (Formalism.REAL.UJ (X.B.I.ε v))) (γ : Formalism.REAL.UJ (X.B.I.ε v)) (y : X.Vloc u' v),
      X.piLoc u v (matQ (X.B.I.ε v) (X.wfr u v) (uMat h⁻¹))
        ((haveI := FiniteDimensional.complete ℂ (X.Vloc u v); Jv ν (X.Wloc u v) (X.Wloc u' v) γ)
          (X.piLoc u' v (matQ (X.B.I.ε v) (X.wfr u' v) (uMat h')) y)) =
      (haveI := FiniteDimensional.complete ℂ (X.Vloc u v);
        Jv (ν.map (fun x => h⁻¹ * x)) (X.Wloc u v) (X.Wloc u' v) (h⁻¹ * γ * h')) y
def ZhatConj (X : Formalism.L2.SG.HidaSetting.HidaSetting D) : Prop :=
  ∀ (u u' : D.what₂.Word) (sc : ℝ) (v : InfinitePlace X.B.I.F) (h h' γ : Formalism.REAL.UJ (X.B.I.ε v)), h ∈ HlocU X u v →
    h' ∈ HlocU X u' v →
    Zhat (X.B.I.ε v) (frm X u sc v) (frm X u' sc v) (uMat (h⁻¹ * γ * h')) =
      Zhat (X.B.I.ε v) (frm X u sc v) (frm X u' sc v) (uMat γ)
def GPosScale (X : Formalism.L2.SG.HidaSetting.HidaSetting D) : Prop :=
  ∀ (u u' : D.what₂.Word) (v : InfinitePlace X.B.I.F) (γ : Formalism.REAL.UJ (X.B.I.ε v)),
    0 < Gv (Tw (D := D) u) (Tw (D := D) u')
      (Zhat (X.B.I.ε v) (frm X u D.host.rdE v) (frm X u' D.host.rdE v) (uMat γ)) →
    0 < Gv (Tw (D := D) u) (Tw (D := D) u') (Zhat (X.B.I.ε v) (frm X u 1 v) (frm X u' 1 v) (uMat γ))
def MonoPt (X : Formalism.L2.SG.HidaSetting.HidaSetting D) : Prop :=
  ∀ (u u' : D.what₂.Word) (w : Point D.host.E (D.R.rS + 1)), OkPt X u u' w → ∀ v : InfinitePlace X.B.I.F,
    Formalism.FourierDecayAlt.C2.IsMonomial (Zhat (X.B.I.ε v) (frm X u 1 v) (frm X u' 1 v) (uMat ((gamW X u u' w) v)))
def RelTr {X : Formalism.L2.SG.HidaSetting.HidaSetting D} {u u' : D.what₂.Word} (P : Parts X u u') (sc : ℝ)
    (i0 i0' : ∀ _ : InfinitePlace X.B.I.F, Fin D.R.k) : Prop :=
  0 < sc → StRel X u u' → P.FromX → P.Base i0 i0' → (∀ j x, P.S.emb j (X.ιE x) = X.B.I.φ (P.τ j) x) →
  ∀ w, OkPt X u u' w → ∀ h h', IsDFrameX X u u' sc i0 i0' (gamW X u u' w) h h' → ∀ v : InfinitePlace X.B.I.F,
    Formalism.FourierDecayAlt.C6.IsRelevant (P.T (P.τ.symm v)).base
      (trG (P.Q v) (P.Qi v) ((h v)⁻¹ * (gamW X u u' w) v * h' v))
def MeasConj (X : Formalism.L2.SG.HidaSetting.HidaSetting D) : Prop :=
  ∀ (u u' : D.what₂.Word) (v : InfinitePlace X.B.I.F) (h h' γ : Formalism.REAL.UJ (X.B.I.ε v)), h ∈ HlocU X u v →
    h' ∈ HlocU X u' v → ∀ μR ν : Measure (Formalism.REAL.UJ (X.B.I.ε v)),
    IsHaarLoc (StSet (NV X u v) (NV X u' v) γ) μR → IsQuotLoc μR ν →
    IsHaarLoc (StSet (NV X u v) (NV X u' v) (h⁻¹ * γ * h')) (μR.map (fun s => h⁻¹ * s * h)) ∧
      IsQuotLoc (μR.map (fun s => h⁻¹ * s * h)) (ν.map (fun x => h⁻¹ * x))
def OrbVecAt {X : Formalism.L2.SG.HidaSetting.HidaSetting D} {u u' : D.what₂.Word} (P : Parts X u u') (sc : ℝ)
    (i0 i0' : ∀ _ : InfinitePlace X.B.I.F, Fin D.R.k) : Prop :=
  0 < sc → P.FromX → P.Base i0 i0' → (∀ j x, P.S.emb j (X.ιE x) = X.B.I.φ (P.τ j) x) → P.Built →
  ∀ (p : Formalism.FourierDecayAlt.TB.Pt D.host.E) (w : Point D.host.E (D.R.rS + 1)),
    ptOfL (D := D) (D.R.rS + 1) p = some w → OkPt X u u' w →
    ∀ h h', IsDFrameX X u u' sc i0 i0' (gamW X u u' w) h h' → ∀ (v : InfinitePlace X.B.I.F)
      (μRv : Measure (Formalism.REAL.UJ (X.B.I.ε v))), IsHaarLoc (StV X u u' (gamW X u u' w) v) μRv →
      μRv.map (stCoordV X u' w (gamW X u u' w) v) = muStabV X w →
    ∀ F : Formalism.FourierDecayAlt.B.Mat P.S.G.k P.S.G.r → (P.Wq (P.S.pl (P.τ.symm v)) →L[ℂ] P.Wp (P.S.pl (P.τ.symm v))),
      Formalism.FourierDecayAlt.D.orbJ (P.T (P.τ.symm v)).base (trG (P.Q v) (P.Qi v) ((h v)⁻¹ * (gamW X u u' w) v * h' v))
                (trMeas P v (μRv.map (fun s => (h v)⁻¹ * s * h v))) F =
        (((Formalism.FourierDecayAlt.D.bSt (Formalism.FourierDecayAlt.D.kapG (P.S.g : ℝ) (Formalism.FourierDecayAlt.S6.rd D.host.E))
            (Formalism.FourierDecayAlt.C.loc (P.S.emb (P.τ.symm v)) p))⁻¹ : ℝ) : ℂ) •
          Formalism.FourierDecayAlt.D.vecV (P.T (P.τ.symm v)).base (P.ν' (P.τ.symm v)) (P.m₀ (P.τ.symm v)) F
            (Formalism.FourierDecayAlt.D.toStd P.S.G.r P.S.g 1 (Formalism.FourierDecayAlt.C.loc (P.S.emb (P.τ.symm v)) p))
variable {X : Formalism.L2.SG.HidaSetting.HidaSetting D} {u u' : D.what₂.Word}
def dsc (r : ℕ) (sc : ℝ) : Fin (r + 1) → ℂ := fun a => (((sc ^ (r - a.1))⁻¹ : ℝ) : ℂ)
end Formalism.L2.SG.Pf.Carrier.JointPinJB



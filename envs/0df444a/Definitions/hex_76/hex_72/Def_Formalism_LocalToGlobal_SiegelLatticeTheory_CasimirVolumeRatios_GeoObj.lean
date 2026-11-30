-- Prove2me | Definitions.hex_76.hex_72.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirVolumeRatios_GeoObj
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirVolumeRatios_GeoObj
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T15:30:00.970785+00:00
-- url     : https://prove2.me/theorems/7672d5a0-c24e-5671-83ca-c278842030e1
-- title:
--   Geo Obj
-- statement:
--   Definitions and structural lemmas for Geo Obj, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CasimirVolumeRatios/GeoObj.lean

import Definitions.hex_39.hex_07.Def_Formalism_PeriodIntegrals_LatCountG
import Definitions.hex_28.hex_b2.Def_Formalism_HarderNarasimhan_StatementPl
import Definitions.hex_b1.hex_f5.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_TheoremCountStatementOfGeometry
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.S.S7.GeoObj
open NumberField Module
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma Formalism.MainNotions.LeviCoordinates
variable (I : AutInst)
def basisE : Basis (Fin I.n) I.E (Fin I.n → I.E) := Pi.basisFun I.E (Fin I.n)
def cmat (x : I.GA) (v : InfinitePlace I.F) : Matrix (Fin I.n) (Fin I.n) ℂ := uMat (x.1 v)⁻¹ * (I.P v)⁻¹
open Classical in

def frame (x : I.GA) (w : InfinitePlace I.E) : Matrix (Fin I.n) (Fin I.n) ℂ :=
  if w.embedding = I.φ (w.comap (algebraMap I.F I.E)) then (cmat I x (w.comap (algebraMap I.F I.E)))⁻¹
  else ((cmat I x (w.comap (algebraMap I.F I.E))).map (starRingEnd ℂ))⁻¹
def lat (x : I.GA) : Submodule (𝓞 I.E) (Fin I.n → I.E) := Submodule.span (𝓞 I.E) (PI.LatCountG.latSet I x)
def rho (x : I.GA) := Formalism.HermitianLatticesTheory.realize (basisE I) (frame I x)
def cE : ℝ := Real.log 2 / 2 - Formalism.HN.logDisc I.E / (2 * (Module.finrank ℚ I.E : ℝ))
def stepLe (x : I.GA) (s : ℝ) : Submodule (𝓞 I.E) (Fin I.n → I.E) :=
  Formalism.HN.hnStep (rho I x) (lat I x) (cE I - Real.log s)
def rkLe (x : I.GA) (s : ℝ) : ℕ := Formalism.HN.rkK (stepLe I x s)
def IsLowType (x : I.GA) (J : ℕ) (c : Composition J) (t : Fin c.length → ℝ) : Prop :=
  t ∈ cn_Reg c.length ∧
    ∀ s : ℝ, 0 < s → s < 1 / 2 → rkLe I x s = ∑ i, if t i ≤ s then c.blocksFun i else 0
def BaseVolumeRepresentatives : Set I.GA := {x | ∀ s : ℝ, 0 < s → s < 1 / 2 → rkLe I x s = 0}
def strSet (J : ℕ) (c : Composition J) : Set I.GA := {x | 1 ≤ J ∧ ∃ t, IsLowType I x J c t}
open Classical in

def tauT (J : ℕ) (c : Composition J) (x : I.GA) : Fin c.length → ℝ :=
  if h : ∃ t, IsLowType I x J c t then h.choose else fun _ => 1 / 4
def flagT (J : ℕ) (c : Composition J) (x : I.GA) (i : Fin c.length) : Submodule (𝓞 I.E) (Fin I.n → I.E) :=
  stepLe I x (tauT I J c x i)
def tau1 (x : I.GA) : ℝ := if I.n = 0 then 1 / 2 else PI.LatCountG.tau1 I x
end Formalism.L2.S.S7.GeoObj
namespace Formalism.L2.S.S7.GeoObj
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma Formalism.MainNotions.LeviCoordinates
def obj (X : CData) (kp : ∀ J : ℕ, Composition J → ℝ) : CSize X where
  tau1 := tau1 X.I
  I0 := BaseVolumeRepresentatives X.I
  str := strSet X.I
  tau := tauT X.I
  kap := kp
end Formalism.L2.S.S7.GeoObj
end



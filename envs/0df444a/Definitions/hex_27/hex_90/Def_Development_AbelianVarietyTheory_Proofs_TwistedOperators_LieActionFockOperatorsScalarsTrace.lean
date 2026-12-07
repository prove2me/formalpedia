-- Prove2me | Definitions.hex_27.hex_90.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LieActionFockOperatorsScalarsTrace
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_LieActionFockOperatorsScalarsTrace
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T16:23:24.321764+00:00
-- url     : https://prove2.me/theorems/2790d956-7cc3-5c26-9dcd-44585883eb58
-- title:
--   Lie Action Fock Operators Scalars Trace
-- statement:
--   Definitions and structural lemmas for Lie Action Fock Operators Scalars Trace, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LieActionFockOperatorsScalarsTrace.lean

import Mathlib
import Definitions.hex_9c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsVacFOfIsVacVec
import Definitions.hex_1c.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MulNonsingInvCancelRightGram
import Definitions.hex_5a.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompactSubgroupsActOnFockVectorsAllSignaturesStatement
import Definitions.hex_ea.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemSmoothFunctionsOfClosedRightDerivatives
import Definitions.hex_ee.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOnAtTau
import Definitions.hex_29.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasDerivAtPhiCol
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.RealWeil GlobalTheory.Mem.Lift GlobalTheory.ChainFr GlobalTheory.IndefiniteRowSideFullHecke.RaisingLoweringOperators GlobalTheory.LieFock
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.LieScalar
section Poly
variable {D : D7}
variable {a b : ℕ} (τ : D.what₂.Tau) (ε : Fin a → Bool) (ε' : Fin b → Bool)
local notation "cc" => MvPolynomial.constantCoeff
end Poly
section Frame
variable {n : ℕ} {F G X : Matrix (Fin n) (Fin n) ℂ} {ε : Fin n → Bool}
def cartM (F : Matrix (Fin n) (Fin n) ℂ) (ε : Fin n → Bool) : Matrix (Fin n) (Fin n) ℂ := F⁻¹ * Formalism.REAL.Jm ε * F
def partK (F : Matrix (Fin n) (Fin n) ℂ) (ε : Fin n → Bool) (X : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (1 / 2 : ℂ) • (X + cartM F ε * X * cartM F ε)
def partP (F : Matrix (Fin n) (Fin n) ℂ) (ε : Fin n → Bool) (X : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (1 / 2 : ℂ) • (X - cartM F ε * X * cartM F ε)
end Frame
section Group
open scoped Classical
variable {D : D7}
local notation "cc" => MvPolynomial.constantCoeff
variable {V W : HSp D} {θ : InfFam D} {ψ : AddChar (AF D.host.F) ℂ} {χS χT : (AE D)ˣ →* Circle}
  {ω : GA D V × GA D W →* Module.End ℂ (WO V W → ℂ)}
end Group
section Core
open scoped Classical
variable {D : D7} {V W : HSp D} {θ : InfFam D} {ψ : AddChar (AF D.host.F) ℂ} {χS χT : (AE D)ˣ →* Circle}
  {ω : GA D V × GA D W →* Module.End ℂ (WO V W → ℂ)}
local notation "cc" => MvPolynomial.constantCoeff
end Core
section Final
open scoped Classical
variable {D : D7} {V W : HSp D} {θ : InfFam D} {ψ : AddChar (AF D.host.F) ℂ} {χS χT : (AE D)ˣ →* Circle}
  {ω : GA D V × GA D W →* Module.End ℂ (WO V W → ℂ)}
end Final
end GlobalTheory.LieScalar
end



-- Prove2me | Definitions.hex_c7.hex_8e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BridgePlace
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BridgePlace
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T18:26:05.470993+00:00
-- url     : https://prove2.me/theorems/c78e836a-7bd4-5956-9859-c9f579bb1635
-- title:
--   Bridge Place
-- statement:
--   Definitions and structural lemmas for Bridge Place, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/BridgePlace.lean

import Mathlib
import Definitions.hex_61.hex_ba.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory NumberField Formalism.BasicNotions
namespace Formalism.L2.SG.Pf.Bridge
open Formalism.L2.SG.RealObj Formalism.L2.SG.HidaSetting
open Formalism.L2.SG.RealObj.InfCut
section Frame
variable {n : ℕ} {ε : Fin n → Bool} {r k : ℕ} (F : PtRepPf.Fr ε r k)
def wc (y : Fin n → ℂ) : Fin k → ℂ := fun i => hJ ε (F.wb i) y
def mW (H : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin k) (Fin k) ℂ := fun a b => hJ ε (F.wb a) (H *ᵥ F.wb b)
end Frame
section Model
variable {n : ℕ} {ε : Fin n → Bool} {r k : ℕ} (F : PtRepPf.Fr ε r k)
  {Qm : Matrix (Fin n) (Fin (2 * r + k + 1)) ℂ} {Qim : Matrix (Fin (2 * r + k + 1)) (Fin n) ℂ}
def trunc (v : Fin (2 * r + k + 1) → ℂ) : Fin (2 * r + k + 1) → ℂ :=
  fun i => if r ≤ i.val ∧ i.val ≤ r + k then v i else 0
structure TrHyp (Qm : Matrix (Fin n) (Fin (2 * r + k + 1)) ℂ) (Qim : Matrix (Fin (2 * r + k + 1)) (Fin n) ℂ)
    (c : Fin r → ℂ) : Prop where
  h1 : Qim * Qm = 1
  h2 : Qm * Qim = 1
  hH : Qmᴴ * Formalism.REAL.Jm ε * Qm = Formalism.QuantumDeterminants.Hpk k r
  he : ∀ a, Qm *ᵥ Formalism.QuantumDeterminants.bvec (Formalism.QuantumDeterminants.eI k r a) = c a • F.e a
  hf : ∀ a, Qm *ᵥ Formalism.QuantumDeterminants.bvec (Formalism.QuantumDeterminants.esI k r a) = (star (c a))⁻¹ • F.fd a
variable {F} {c : Fin r → ℂ}
end Model
section Cof
variable {n : ℕ} {ε : Fin n → Bool} {r k : ℕ} {F F' : PtRepPf.Fr ε r k}
  {Qm : Matrix (Fin n) (Fin (2 * r + k + 1)) ℂ} {Qim : Matrix (Fin (2 * r + k + 1)) (Fin n) ℂ} {c : Fin r → ℂ}
def lam (c : Fin r → ℂ) (sc : ℝ) : Fin (r + 1) → ℂ := fun a =>
  if h : a.val < r then c ⟨a.val, h⟩ * (sc : ℂ) ^ (r - a.val) else 1
end Cof
section Place
variable {n : ℕ} {ε : Fin n → Bool} {r k : ℕ} {F F' : PtRepPf.Fr ε r k}
  {Qm : Matrix (Fin n) (Fin (2 * r + k + 1)) ℂ} {Qim : Matrix (Fin (2 * r + k + 1)) (Fin n) ℂ} {c : Fin r → ℂ}
end Place
section Main
variable {n : ℕ} {ε : Fin n → Bool} {r k : ℕ} {F F' : PtRepPf.Fr ε r k}
  {Qm : Matrix (Fin n) (Fin (2 * r + k + 1)) ℂ} {Qim : Matrix (Fin (2 * r + k + 1)) (Fin n) ℂ} {c : Fin r → ℂ}
end Main
end Formalism.L2.SG.Pf.Bridge



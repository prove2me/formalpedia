-- Prove2me | Definitions.hex_5b.hex_50.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_KppIdx
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_KppIdx
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T01:59:17.622297+00:00
-- url     : https://prove2.me/theorems/5b506010-f2a0-575d-b728-4d18132d15d0
-- title:
--   Kpp Idx
-- statement:
--   Definitions and structural lemmas for Kpp Idx, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/KppIdx.lean

import Mathlib
import Definitions.hex_a0.hex_1a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsKpp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
namespace Formalism.L2.SG.Pf.KppIdx
open Formalism.MainNotions.ArithmeticCylinders Formalism.L2.SG.Pf.AllRowsKpp
variable {s kk r : ℕ}
def xI (hr : r = kk + 2 * s + 1) (a : Fin s) : Fin r := ⟨a.1, by omega⟩
def wI (hr : r = kk + 2 * s + 1) (i : Fin kk) : Fin r := ⟨s + i.1, by omega⟩
def zI (hr : r = kk + 2 * s + 1) : Fin r := ⟨s + kk, by omega⟩
def yI (hr : r = kk + 2 * s + 1) (a : Fin s) : Fin r := ⟨s + kk + 1 + a.1, by omega⟩
variable {g : ℕ}
def dN (s kk : ℕ) (ob : Bool) (j : ℕ) : ZMod g :=
  if s + kk + 1 ≤ j then (-1) ^ (j - (s + kk + 1))
  else if ob = false ∧ s ≤ j ∧ j < s + kk then (-1) ^ (j - s) else 1
def dM (s kk : ℕ) (ob : Bool) : Matrix (Fin r) (Fin r) (ZMod g) := Matrix.diagonal fun j => dN s kk ob j.1
end Formalism.L2.SG.Pf.KppIdx



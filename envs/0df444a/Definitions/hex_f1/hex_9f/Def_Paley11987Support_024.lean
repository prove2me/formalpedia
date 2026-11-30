-- Prove2me | Definitions.hex_f1.hex_9f.Def_Paley11987Support_024
-- name    : Paley11987Support_024
-- status  : Definition
-- author  : @yousofy
-- created : 2026-10-23T01:12:26.028144+00:00
-- url     : https://prove2.me/theorems/f19fb0bc-18ab-4f98-a371-3f2de76ced14
-- title:
--   Guard arcs and repair coordinates
-- statement:
--   Defines guard arcs, their internal and external parts, and the coordinate associated with a guard arc.
--
--   **Formalization Note.** This is the definition interface for the supplied proof module BooleanTransferGuardCoordinates.
-- source:
--   User-supplied paley11987_complete_proof.zip, SHA256 fe0ca82767dc3fbdfbd49761a4a7746918039d0c0c741580ac5685bce3104dd7; source module BooleanTransferGuardCoordinates, SHA256 f7f9d104f34a2e63f2c014651f21572763e1cf16e2ea22a8e1af0c8e87b4e2e1

import Definitions.hex_03.hex_e4.Def_SensitivityCampaign
import Definitions.hex_64.hex_1a.Def_SensitivitySeparation
import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.GroupWithZero.Units.Equiv
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Combinatorics.Digraph.Basic
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.NumberTheory.JacobiSum.Basic
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Definitions.hex_8b.hex_46.Def_Paley11987Support_000
import Definitions.hex_a7.hex_ba.Def_Paley11987Support_001
import Definitions.hex_32.hex_33.Def_Paley11987Support_002
import Definitions.hex_f9.hex_79.Def_Paley11987Support_003
import Definitions.hex_68.hex_ff.Def_Paley11987Support_004
import Definitions.hex_1b.hex_bf.Def_Paley11987Support_005
import Definitions.hex_51.hex_55.Def_Paley11987Support_006
import Definitions.hex_5e.hex_75.Def_Paley11987Support_007
import Definitions.hex_79.hex_0d.Def_Paley11987Support_008
import Definitions.hex_ca.hex_51.Def_Paley11987Support_009
import Definitions.hex_00.hex_ae.Def_Paley11987Support_010
import Definitions.hex_3d.hex_61.Def_Paley11987Support_011
import Definitions.hex_d8.hex_ed.Def_Paley11987Support_012
import Definitions.hex_f3.hex_15.Def_Paley11987Support_013
import Definitions.hex_7c.hex_09.Def_Paley11987Support_014
import Definitions.hex_fd.hex_1f.Def_Paley11987Support_015
import Definitions.hex_9b.hex_d8.Def_Paley11987Support_016
import Definitions.hex_4e.hex_47.Def_Paley11987Support_017
import Definitions.hex_0f.hex_91.Def_Paley11987Support_018
import Definitions.hex_c2.hex_d7.Def_Paley11987Support_019
import Definitions.hex_ec.hex_e2.Def_Paley11987Support_020
import Definitions.hex_30.hex_d2.Def_Paley11987Support_021
import Definitions.hex_39.hex_11.Def_Paley11987Support_022
import Definitions.hex_1d.hex_e8.Def_Paley11987Support_023

set_option autoImplicit false
set_option Elab.async false
section z34

set_option maxHeartbeats 8000000
noncomputable section
open scoped Classical BigOperators
open OAI.Paper320 Sensitivity2075 SensitivityQ
namespace ZT
variable {n k : ℕ} {I : Type} [Fintype I]

def guardArcs (T : Tournament k) (label : Fin k → Fin k → Fin 2)
    (F : Fin n → (I → Bool) → Bool) (t g : Fin n) (q : ℕ)
    (x : ((Fin k × Fin 2) × I) → Bool) : Finset (Fin k × Fin k) :=
  ((tolerantGuards T label F t g q x) ×ˢ Finset.univ).filter fun e =>
    e.2 ∈ failedGuards T label F g x e.1

def externalGuardArcs (T : Tournament k) (label : Fin k → Fin k → Fin 2)
    (F : Fin n → (I → Bool) → Bool) (t g : Fin n) (q : ℕ)
    (x : ((Fin k × Fin 2) × I) → Bool) : Finset (Fin k × Fin k) :=
  (guardArcs T label F t g q x).filter fun e => e.2 ∉ tolerantGuards T label F t g q x

def internalGuardArcs (T : Tournament k) (label : Fin k → Fin k → Fin 2)
    (F : Fin n → (I → Bool) → Bool) (t g : Fin n) (q : ℕ)
    (x : ((Fin k × Fin 2) × I) → Bool) : Finset (Fin k × Fin k) :=
  (guardArcs T label F t g q x).filter fun e => e.2 ∈ tolerantGuards T label F t g q x

def arcCoordinate (label : Fin k → Fin k → Fin 2) (e : Fin k × Fin k) : Fin k × Fin 2 :=
  (e.2,label e.1 e.2)













end ZT
end
end z34



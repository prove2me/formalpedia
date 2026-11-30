-- Prove2me | solution 1 for RSGPaper.QuarticCanonicalGuards.raw_equation
-- status  : ACCEPTED   (prove)
-- author  : @sirawit
-- created : 2026-11-30T17:44:56.647977+00:00
-- url     : https://prove2.me/submissions/e404ff22-361a-4c35-bffe-5a413c299dcc

import Definitions.hex_e4.hex_b9.Def_rsg_quartic_runtime_07
import Theorems.hex_98.hex_dd.Thm_RSGPaper_QuarticCanonicalGuards_requested
import Mathlib
import Definitions.hex_28.hex_b7.Def_rsg_paper_structure
import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Abel
import Definitions.hex_7d.hex_98.Def_rsg_recognition_core
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Nilpotent
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Logic.Equiv.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Erase
import Mathlib.Logic.Function.Basic
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Set.Card
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Logic.Equiv.Fin.Basic

section

set_option autoImplicit false
set_option maxHeartbeats 1850000

noncomputable section

namespace RSGPaper.QuarticGuardTable

open BooleanMonomials
open CubicGauge
open QuarticChannelLayout
open QuarticLiteralDirection
open QuarticPrimaryLayout
open QuarticCanonicalProfiles
open QuarticFirstPolar
open QuarticFirstGuardRows
open QuarticFirstCorrection (uAxis vAxis)
open QuarticProjectedData
open QuarticGraphSteps (Channel)

variable {side : ℕ}

theorem listed (clauses : List (Clause side)) (channel : Channel) (copy : Bool)
    (dir : Pos (posWidth side)) (r : (Lab (labWidth side) →ₗ[Bit] Bit) × Bit) :
    r ∈ guardRows clauses channel copy dir ↔
      ∃ n : NativeRow side, Request clauses channel copy ((layout side).position dir) n ∧ package n = r := by
  classical
  simp [guardRows]

end RSGPaper.QuarticGuardTable

end

section

set_option autoImplicit false
set_option maxHeartbeats 1750000

noncomputable section

namespace RSGPaper.QuarticCanonicalGuards

open BooleanMonomials
open CubicGauge
open QuarticChannelLayout
open QuarticLiteralDirection
open QuarticPrimaryLayout
open QuarticCanonicalProfiles
open QuarticGuardTable
open QuarticFirstPolar
open QuarticProjectedData
open QuarticGraphSteps (Channel)

variable {side : ℕ}

local notation "Δ" => QuarticJointGuards.delta

theorem raw_equation_proved (clauses : List (Clause side)) (channel : Channel) (copy : Bool)
    (w : Slot side → Bit) (dir x : Pos (posWidth side)) (r : (Lab (labWidth side) →ₗ[Bit] Bit) × Bit)
    (member : r ∈ guardRows clauses channel copy dir) :
    r.1 (delta dir (primaryProfile w) x) = r.2 := by
  obtain ⟨n,h,rfl⟩ := (listed clauses channel copy dir r).mp member
  have decoded := congrFun (decode_delta dir (primaryProfile w)) ((layout side).position x)
  have native_eq : decode (primaryProfile w) = native w := decode_encode _
  rw [read_decode,native_eq] at decoded
  change n.1 ((layout side).label (delta dir (primaryProfile w) x)) = n.2
  rw [decoded]
  exact requested clauses channel copy w _ _ n h

end RSGPaper.QuarticCanonicalGuards

end

theorem solution :
∀ {side : ℕ} (clauses : List (RSGPaper.QuarticGuardTable.Clause side)) (channel : RSGPaper.QuarticGraphSteps.Channel)
  (copy : Bool) (w : RSGPaper.QuarticChannelLayout.Slot side → RSGPaper.BooleanMonomials.Bit)
  (dir x : RSGPaper.Pos (RSGPaper.QuarticCanonicalProfiles.posWidth side)),
  ∀ r ∈ RSGPaper.QuarticGuardTable.guardRows clauses channel copy dir,
    r.1 ((RSGPaper.delta dir) (RSGPaper.QuarticCanonicalProfiles.primaryProfile w) x) = r.2 := by
  exact RSGPaper.QuarticCanonicalGuards.raw_equation_proved
#print axioms solution

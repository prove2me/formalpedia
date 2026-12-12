-- Prove2me | Definitions.hex_e2.hex_3d.Def_MUT_TaskBroadcasting
-- name    : MUT_TaskBroadcasting
-- status  : Definition
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T18:39:17.202211+00:00
-- url     : https://prove2.me/theorems/e23d0156-c2da-5155-8fa7-c3f15bbc4238
-- title:
--   Operational task broadcasting and effective observables
-- statement:
--   Real trace expectations, Heisenberg pullback through an existing Kraus channel, an explicit basis-label copier, and broadcasting of specified downstream task statistics on both output marginals for every input density matrix.
-- source:
--   Yasufumi Nakata, Mind-Uploading Theory Problem Book, B26 (2026-11-30), https://docs.google.com/document/d/1tNn7H1qVfmDUnRgBVG-o4zIns6SOpEzdpRaRYveNSSU/edit?tab=t.gpqqouiykl4 . Selected specification: all input density matrices, finitely many downstream task channels, and sharp effective input observables (2026-12-02).

import Mathlib.Data.Fintype.Prod
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_67.hex_19.Def_WildeQIT_partialTrace
open scoped BigOperators Matrix
noncomputable section
namespace MindUploadingTheory
def MUT_expectation {I : Type} [Fintype I] (M rho : Matrix I I ℂ) : ℝ :=
  (Matrix.trace (M * rho)).re
def MUT_pullback {I : Type} [Fintype I] [DecidableEq I]
    (N : WildeQIT.QChannel I I) (M : Matrix I I ℂ) : Matrix I I ℂ :=
  ∑ k, (N.K k)ᴴ * M * N.K k
def MUT_diagonalObservable {I : Type} (M : Matrix I I ℂ) : Prop :=
  ∀ i j, i ≠ j → M i j = 0
def MUT_basisBroadcast {I : Type} [DecidableEq I]
    (rho : Matrix I I ℂ) : Matrix (I × I) (I × I) ℂ :=
  fun a b => if a.1 = a.2 ∧ a = b then rho a.1 a.1 else 0
def MUT_broadcastsTasks {I Q : Type} [Fintype I] [DecidableEq I]
    (N : Q → WildeQIT.QChannel I I) (M : Q → Matrix I I ℂ)
    (C : WildeQIT.QChannel I (I × I)) : Prop :=
  ∀ rho : Matrix I I ℂ, WildeQIT.IsDensityOperator rho → ∀ q,
    MUT_expectation (M q) ((N q).apply (WildeQIT.partialTraceRight (C.apply rho))) =
      MUT_expectation (M q) ((N q).apply rho) ∧
    MUT_expectation (M q) ((N q).apply (WildeQIT.partialTraceLeft (C.apply rho))) =
      MUT_expectation (M q) ((N q).apply rho)
end MindUploadingTheory



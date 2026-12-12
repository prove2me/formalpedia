-- Prove2me | Definitions.hex_c9.hex_f1.Def_MUT_FunctionalAcquisition
-- name    : MUT_FunctionalAcquisition
-- status  : Definition
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T18:41:40.503383+00:00
-- url     : https://prove2.me/theorems/c9f1dd74-b5c5-54dd-98a7-94ae050d6f5c
-- title:
--   Functional disturbance, decision risk and a fixed-size Choi optimization
-- statement:
--   A finite quantum instrument is represented operationally by an existing channel with a measured classical record register. Expected decision loss and finite observable disturbance are defined directly on its branches. A separate positive-semidefinite Choi representation uses explicit reconstruction, trace constraints and risk; the physical value is defined over channels, so equivalence to the Choi optimization is a theorem rather than a definition.
-- source:
--   Yasufumi Nakata, Mind-Uploading Theory Problem Book, B27 (2026-11-30), https://docs.google.com/document/d/1tNn7H1qVfmDUnRgBVG-o4zIns6SOpEzdpRaRYveNSSU/edit?tab=t.gpqqouiykl4 . User-authorized finite-ensemble, finite-decision, functional-observable specification (2026-12-02).

import Mathlib.Analysis.Convex.Function
import Definitions.hex_e2.hex_3d.Def_MUT_TaskBroadcasting
open scoped BigOperators Matrix ComplexOrder
noncomputable section
namespace MindUploadingTheory
def MUT_recordBranch {I R : Type} [Fintype I] [Fintype R] [DecidableEq I]
    (N : WildeQIT.QChannel I (R × I)) (r : R) (rho : Matrix I I ℂ) :
    Matrix I I ℂ := fun a b => N.apply rho (r, a) (r, b)
def MUT_recordOutput {I R : Type} [Fintype I] [Fintype R] [DecidableEq I]
    (N : WildeQIT.QChannel I (R × I)) (rho : Matrix I I ℂ) : Matrix I I ℂ :=
  ∑ r, MUT_recordBranch N r rho
def MUT_recordRisk {I S R : Type} [Fintype I] [Fintype S] [Fintype R]
    [DecidableEq I] (p : S → ℝ) (rho : S → Matrix I I ℂ) (loss : S → R → ℝ)
    (N : WildeQIT.QChannel I (R × I)) : ℝ :=
  ∑ s, ∑ r, p s * loss s r * (Matrix.trace (MUT_recordBranch N r (rho s))).re
def MUT_recordAdmissible {I S R Q : Type} [Fintype I] [Fintype R] [DecidableEq I]
    (rho : S → Matrix I I ℂ) (M : Q → Matrix I I ℂ) (delta : ℝ)
    (N : WildeQIT.QChannel I (R × I)) : Prop :=
  ∀ s q, |MUT_expectation (M q) (MUT_recordOutput N (rho s) - rho s)| ≤ delta
def MUT_acquisitionValue {I S R Q : Type} [Fintype I] [Fintype S] [Fintype R]
    [DecidableEq I] (p : S → ℝ) (rho : S → Matrix I I ℂ) (loss : S → R → ℝ)
    (M : Q → Matrix I I ℂ) (delta : ℝ) : ℝ :=
  sInf {v : ℝ | ∃ N : WildeQIT.QChannel I (R × I),
    MUT_recordAdmissible rho M delta N ∧ v = MUT_recordRisk p rho loss N}
def MUT_choiAction {I : Type} [Fintype I]
    (J : Matrix (I × I) (I × I) ℂ) (rho : Matrix I I ℂ) : Matrix I I ℂ :=
  fun a b => ∑ i, ∑ j, rho i j * J (i, a) (j, b)
def MUT_choiInstrument {I R : Type} [Fintype I] [Fintype R] [DecidableEq I]
    (J : R → Matrix (I × I) (I × I) ℂ) : Prop :=
  (∀ r, (J r).PosSemidef) ∧ (∑ r, WildeQIT.partialTraceRight (J r)) = 1
def MUT_choiRisk {I S R : Type} [Fintype I] [Fintype S] [Fintype R]
    (p : S → ℝ) (rho : S → Matrix I I ℂ) (loss : S → R → ℝ)
    (J : R → Matrix (I × I) (I × I) ℂ) : ℝ :=
  ∑ s, ∑ r, p s * loss s r * (Matrix.trace (MUT_choiAction (J r) (rho s))).re
def MUT_choiFeasible {I S R Q : Type} [Fintype I] [Fintype R] [DecidableEq I]
    (rho : S → Matrix I I ℂ) (M : Q → Matrix I I ℂ) (delta : ℝ)
    (J : R → Matrix (I × I) (I × I) ℂ) : Prop :=
  MUT_choiInstrument J ∧ ∀ s q,
    |MUT_expectation (M q) ((∑ r, MUT_choiAction (J r) (rho s)) - rho s)| ≤ delta
end MindUploadingTheory



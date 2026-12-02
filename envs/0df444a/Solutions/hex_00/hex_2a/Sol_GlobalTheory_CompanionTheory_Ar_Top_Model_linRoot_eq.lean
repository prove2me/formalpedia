-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Top.Model.linRoot_eq
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-01T23:25:43.191764+00:00
-- url     : https://prove2.me/submissions/a3114161-554a-4de5-9227-d515cacc5e95

import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_3c.hex_a3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_CompactGapsGE
import Definitions.hex_f3.hex_ce.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_DegreeTautologicalLineProjectiveLine
import Definitions.hex_52.hex_7f.Def_Formalism_DegreeFormula_FlagDegFormula
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Top.Model
variable {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N : ℕ}
theorem _root_.solution (lam : Wt Ψ N) : linRoot lam = Formalism.DegreeFormula.linRoot lam  := by
  first
    | rfl
    | exact Iff.rfl
    | (intros; rfl)
    | simp
    | (simp; done)
    | exact Quotient.out_eq _
    | (ext; simp)
    | (intros; simp_all)
    | aesop


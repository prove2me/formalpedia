-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RealCount.InjHw.jt_indep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T18:12:20.554277+00:00
-- url     : https://prove2.me/submissions/5641faab-bbdc-46ef-8237-6ad09a22636d

import Mathlib
import Definitions.hex_62.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCliff
import Definitions.hex_da.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SumMemOfStable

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
open scoped InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealCount GlobalTheory.CompanionTheory.RealCount.InjHw
variable {n : ℕ}
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
namespace GlobalTheory.CompanionTheory.RealCount.InjHw
theorem _root_.solution {K : Fin n → Fin n → Module.End ℂ V} (hg : Formalism.REAL.GlRel K) : iSupIndep (jt K) := by
  have hc : ∀ i j, Commute (K i i) (K j j) := by
    intro i j
    have h := hg i i j j
    by_cases hij : i = j
    · subst hij
      exact Commute.refl _
    · have h' : ¬ j = i := fun h => hij h.symm
      rw [if_neg hij, if_neg h', sub_zero] at h
      exact sub_eq_zero.1 h
  exact Module.End.independent_iInf_maxGenEigenspace_of_forall_mapsTo (fun c => K c c)
    (fun i j φ => Module.End.mapsTo_maxGenEigenspace_of_comm (hc j i) φ)
end GlobalTheory.CompanionTheory.RealCount.InjHw

-- Prove2me | solution 1 for Formalism.MainNotions.Proposition5Numerics.DdG.multideg_of_mem_Pol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T16:53:36.013976+00:00
-- url     : https://prove2.me/submissions/b4de3b8b-bb26-4c2e-ab20-479e6ad23515

import Definitions.hex_c3.hex_07.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_RestValBdG
import Definitions.hex_70.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MembDd
import Theorems.hex_ba.hex_47.Thm_Formalism_MainNotions_Proposition5Numerics_CoefGe_monomial


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords
open Formalism.MainNotions.Proposition5Numerics.DdG
namespace Formalism.MainNotions.Proposition5Numerics.DdG
theorem _root_.solution {R : Type} [CommRing R] [Nontrivial R] {ι : Type} {n : ℕ} {dd : ι → ℕ}
    {E : ι × Fin n →₀ ℕ} (h : monomial E (1 : R) ∈ Pol R n dd) (i : ι) : multideg E i = dd i := by
  have h' : monomial E (1 : R) ∈ MvPolynomial.restrictSupport R {m : ι × Fin n →₀ ℕ | ∀ i, multideg m i = dd i} := h
  rw [MvPolynomial.mem_restrictSupport_iff] at h'
  have hE : E ∈ (monomial E (1 : R)).support := by
    rw [MvPolynomial.support_monomial, if_neg one_ne_zero]
    exact Finset.mem_singleton_self E
  exact h' hE i
end Formalism.MainNotions.Proposition5Numerics.DdG

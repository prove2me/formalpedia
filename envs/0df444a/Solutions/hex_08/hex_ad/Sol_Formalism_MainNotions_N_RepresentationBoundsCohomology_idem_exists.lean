-- Prove2me | solution 1 for Formalism.MainNotions.N.RepresentationBoundsCohomology.idem_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:34:09.506138+00:00
-- url     : https://prove2.me/submissions/84f79c73-ce9a-4773-aaf9-e3c6bc0f94af

import Definitions.hex_1e.hex_56.Def_Formalism_SharpRestriction_LevelLetterCocycles_DistinctEigenvalueCornerPerturbationOfBlocks
import Definitions.hex_b7.hex_0b.Def_Formalism_SharpRestriction_LevelLetterCocycles_RingDataOfIdempotents
import Theorems.hex_05.hex_b4.Thm_Formalism_MainNotions_N_RepresentationBoundsCohomology_absIrr_of_res
import Theorems.hex_b7.hex_3e.Thm_Formalism_MainNotions_N_RepresentationBoundsCohomology_primHyp_of
import Theorems.hex_17.hex_93.Thm_Formalism_RepresentationBoundsCohomology_ringDataObjects_idem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.RepresentationBoundsCohomology
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Matrix Formalism.RepresentationBoundsCohomology.ringDataObjects Formalism.TruncatedSeriesCounting.TruncatedSeriesCountingIdentities Formalism.NG
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) {i : N.Loc}
  (r : N.X i → (GE N →* GL (Fin R.nV) (N.O i)))
  (ρ : N.X i → (GE N →* GL (Fin R.r) (N.O i))) (π : N.X i)
namespace Formalism.MainNotions.N.RepresentationBoundsCohomology
theorem _root_.solution (hN : NormAt N r ρ π)
    (hG1 : ∀ (γ : GE N) (k : ℕ), (fun x : N.X i => ((rO N i r x γ).charpolyRev).coeff k) ∈ N.T i)
    (hres : Submodule.span (kk N i)
      (Set.range (mapM (IsLocalRing.residue (N.O i)) (rhoO N i ρ π))) = ⊤) :
    ∃ eB e₁ : N.X i → MatN N i, IdemHyp (N.O i) (N.T i) (repX N r) π (blk R) eB e₁ := by
  haveI := N.O_complete i
  refine idem (N.O i) (N.X i) (N.T i) (Fin R.nV) (GE N) (repX N r) π R.t (blk R) (chiU N i 1) (epsU N i)
    (primHyp_of N r ρ π hN hG1) (absIrr_of_res N r ρ π hN hres) ?_
  have h1 : Fintype.card {a : Fin (R.r + R.t) // blkG R.r R.t a = 0} = R.r := by
    rw [← Fintype.card_congr (blockZeroEquiv R.r R.t), Fintype.card_fin]
  have h2 : 2 ≤ R.r := by
    have h3 := R.two_le_m
    have h4 := R.m_add_three_le_k
    unfold Ranks.r
    omega
  exact h2.trans (le_of_eq h1.symm)
end Formalism.MainNotions.N.RepresentationBoundsCohomology

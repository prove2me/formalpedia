-- Prove2me | solution 1 for Formalism.MainNotions.EmbeddingTypes.sum_lenW_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T10:05:37.330054+00:00
-- url     : https://prove2.me/submissions/f86613de-8710-47f7-bced-7edc2d125eb7

import Definitions.hex_16.hex_ec.Def_Formalism_SharpRestriction_LevelLetterCocycles_EmbeddingTypes
import Definitions.hex_b5.hex_0a.Def_Formalism_WachLatticeTwists_TheoremNFiveSplit
import Definitions.hex_cd.hex_ed.Def_Formalism_SharpRestriction_LevelLetterCocycles_JumpAndLengthOfAdmitted
import Theorems.hex_26.hex_06.Thm_Formalism_MainNotions_EmbeddingTypes_conjPl_unique
import Theorems.hex_3a.hex_32.Thm_Formalism_MainNotions_EmbeddingTypes_sum_lenW_le
import Theorems.hex_cf.hex_4a.Thm_Formalism_MainNotions_EmbeddingTypes_lenCol_le
import Theorems.hex_17.hex_6f.Thm_Formalism_MainNotions_EmbeddingTypes_backPl_eq
import Theorems.hex_55.hex_6d.Thm_Formalism_MainNotions_EmbeddingTypes_vdel_nonneg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Module Formalism.MainNotions.N
open Formalism Formalism.MainNotions Formalism.MainNotions.EmbeddingTypes
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Classical
variable {D : D7} (i : D.nd.Loc) (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)))
  (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i) (dc : Formalism.MainNotions.TruncatedSeriesCountingIdentities.Decl D i)
namespace Formalism.MainNotions.EmbeddingTypes
theorem _root_.solution (hdecl : RowsAreConj i dc) (e' : ℕ)
    (c0 : HeightOneSpectrum (𝓞 D.host.E) → ℕ)
    (hJ : ∀ u (hu : u ∈ dc.col), Br.jW D.loc D.nbr i u ((dc.cover u).1 (Or.inr hu)) ρ π ≤
      locDeg D.host.E u * D.R.m) :
    ∑ w ∈ dc.row ∪ dc.col,
        Formalism.MainNotions.TruncatedSeriesCountingIdentities.lenW i ρ π dc (lenRowSplit i dc e' c0) (fun _ => e') w ≤
      ∑ u ∈ dc.col, ((e' : ℚ) + (locDeg D.host.E u : ℚ) * (D.R.m : ℚ) * ((e' : ℚ) + D.nd.vdel i) +
        2 * D.nd.vdel i + Br.h0W i u ρ π +
        (locDeg D.host.E u : ℚ) * (D.R.m : ℚ) * (e' : ℚ) + (D.R.r : ℚ) * (c0 u : ℚ)) := by
  have hback : ∀ v ∈ dc.row, backPl i dc v ∈ dc.col := by
    intro v hv
    obtain ⟨u, hu, huv⟩ := (hdecl v).mp hv
    rw [backPl_eq i dc hu huv]
    exact hu
  have hinj : Set.InjOn (backPl i dc) dc.row := by
    intro v1 hv1 v2 hv2 heq
    obtain ⟨u1, hu1, huv1⟩ := (hdecl v1).mp hv1
    obtain ⟨u2, hu2, huv2⟩ := (hdecl v2).mp hv2
    rw [backPl_eq i dc hu1 huv1, backPl_eq i dc hu2 huv2] at heq
    subst heq
    exact conjPl_unique _ _ _ _ huv1 huv2
  have hcol : ∀ u ∈ dc.col,
      Formalism.MainNotions.TruncatedSeriesCountingIdentities.lenW i ρ π dc (lenRowSplit i dc e' c0) (fun _ => e') u ≤
        (e' : ℚ) + (locDeg D.host.E u : ℚ) * (D.R.m : ℚ) * ((e' : ℚ) + D.nd.vdel i) +
          2 * D.nd.vdel i + Br.h0W i u ρ π := by
    intro u hu
    unfold Formalism.MainNotions.TruncatedSeriesCountingIdentities.lenW
    rw [dif_pos hu]
    unfold Br.lenCol
    first
    | exact lenCol_le e' _ _ _ _ _ (vdel_nonneg i) (hJ u hu)
    | exact (0 : Nat)
  have hrow : ∀ v ∈ dc.row,
      Formalism.MainNotions.TruncatedSeriesCountingIdentities.lenW i ρ π dc (lenRowSplit i dc e' c0) (fun _ => e') v ≤
        rowNum e' c0 (backPl i dc v) := by
    intro v hv
    have hnc : v ∉ dc.col := Finset.disjoint_left.mp dc.disj hv
    unfold Formalism.MainNotions.TruncatedSeriesCountingIdentities.lenW
    rw [dif_neg hnc]
    exact le_refl _
  have hnn : ∀ u ∈ dc.col, 0 ≤ rowNum e' c0 u := by
    intro u _
    unfold rowNum
    positivity
  refine le_trans (sum_lenW_le dc.row dc.col dc.disj
    (fun w => Formalism.MainNotions.TruncatedSeriesCountingIdentities.lenW i ρ π dc (lenRowSplit i dc e' c0) (fun _ => e') w)
    (fun u => (e' : ℚ) + (locDeg D.host.E u : ℚ) * (D.R.m : ℚ) * ((e' : ℚ) + D.nd.vdel i) +
      2 * D.nd.vdel i + Br.h0W i u ρ π)
    (rowNum e' c0) (backPl i dc) hback hinj hcol hrow hnn)
    (le_of_eq (Finset.sum_congr rfl (fun u _ => ?_)))
  beta_reduce
  unfold rowNum
  ring
end Formalism.MainNotions.EmbeddingTypes

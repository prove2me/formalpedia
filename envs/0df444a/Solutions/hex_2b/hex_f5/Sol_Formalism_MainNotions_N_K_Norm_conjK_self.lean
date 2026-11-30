-- Prove2me | solution 1 for Formalism.MainNotions.N.K.Norm.conjK_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:48:08.470699+00:00
-- url     : https://prove2.me/submissions/a8638dc1-6456-4693-ad13-33c0950d8573

import Definitions.hex_b7.hex_0b.Def_Formalism_SharpRestriction_LevelLetterCocycles_RingDataOfIdempotents
import Definitions.hex_ed.hex_8f.Def_Formalism_AdmissibleDesigns_InvariantsEqBotIff
import Definitions.hex_58.hex_41.Def_Formalism_AdmissibleDesigns_GlobalIndexTheoremPlacesOfRNAdm
import Theorems.hex_72.hex_0c.Thm_Formalism_MainNotions_N_K_Norm_splitMat_map
import Theorems.hex_bb.hex_74.Thm_Formalism_MainNotions_N_K_Norm_rO_rN_self
import Theorems.hex_40.hex_f5.Thm_Formalism_MainNotions_N_K_Norm_conj_of_decomp
import Theorems.hex_74.hex_a3.Thm_Formalism_MainNotions_N_K_Norm_IsConjM_congr_right

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Polynomial Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K Formalism.MainNotions.N.K.Norm
variable {D : D7} (i : D.nd.Loc) (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)))
  (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i)
open Classical
namespace Formalism.MainNotions.N.K.Norm
theorem _root_.solution (hd : TruncatedSeriesCountingIdentities.SemisimpleDecomposition i r ρ π) :
    IsConjM (fun g => (rO D.nd i r π g).map (toK D.nd i))
      (fun g => (rO D.nd i (rN i r ρ π) π g).map (toK D.nd i)) := by
  obtain ⟨e, he⟩ := hd
  have h := conj_of_decomp (r := D.R.r) (t := D.R.t) (fun g => (rO D.nd i r π g).map (toK D.nd i))
    (fun g => (rhoO D.nd i ρ π g).map (toK D.nd i))
    (fun g c => toK D.nd i ((chiU D.nd i ((c : ℕ) + 1) g : (D.nd.O i)ˣ) : D.nd.O i)) e he
  refine h.congr_right (fun g => ?_)
  have e1 := rO_rN_self i r ρ π g
  have e2 := splitMat_map (toK D.nd i) (rhoO D.nd i ρ π g) (chiVec D.R.t (D.nd.chi i) g)
  exact ((congrArg (fun A => Matrix.map A (toK D.nd i)) e1).trans e2).symm
end Formalism.MainNotions.N.K.Norm

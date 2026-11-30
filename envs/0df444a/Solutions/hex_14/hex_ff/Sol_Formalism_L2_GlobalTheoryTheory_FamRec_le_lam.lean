-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.FamRec.le_lam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:36:00.052014+00:00
-- url     : https://prove2.me/submissions/b1847294-be4a-4471-a11f-8e8f8924a739

import Definitions.hex_19.hex_08.Def_Formalism_LocalToGlobal_GlobalTheory_FamRec
import Definitions.hex_63.hex_73.Def_Formalism_LocalToGlobal_GlobalTheory_FamRecP

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.FamRec
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.HN Formalism.LFunctionChainParameters
variable {D : D7} (L : SizeData₂ D) (m : ℕ) (A : Mx D)
namespace Formalism.L2.GlobalTheoryTheory.FamRec
theorem _root_.solution (u : D.what₂.Word) {z : slopeLatticeData.FinPl D.what₂.LL} (hz : z ∈ (famOf L m A).ST u) :
    (famOf L m A).lenR u z / (famOf L m A).dM u ≤ (famOf L m A).lam u := by
  show _ ≤ lamOf L m A u
  unfold lamOf
  exact Finset.le_fold_max _ |>.2 (Or.inr ⟨z, hz, le_refl _⟩)
end Formalism.L2.GlobalTheoryTheory.FamRec

-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.FamRec.prOf_prime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-07T20:46:30.469032+00:00
-- url     : https://prove2.me/submissions/ca4b6156-d55c-445f-a3dd-e4679a1ed367

import Definitions.hex_19.hex_08.Def_Formalism_LocalToGlobal_GlobalTheory_FamRec
import Definitions.hex_63.hex_73.Def_Formalism_LocalToGlobal_GlobalTheory_FamRecP
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.FamRec
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.HN Formalism.LFunctionChainParameters
variable {D : D7} (L : SizeData₂ D)
namespace Formalism.L2.GlobalTheoryTheory.FamRec
theorem _root_.solution {p : ℕ} (hp : p ∈ prOf L) : p.Prime := by
  unfold prOf at hp
  rcases Finset.mem_union.1 hp with h | h
  · obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 h
    exact D.what₂.places.resChar_prime w
  · obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 h
    exact (D.mem u).A.T_prime
end Formalism.L2.GlobalTheoryTheory.FamRec

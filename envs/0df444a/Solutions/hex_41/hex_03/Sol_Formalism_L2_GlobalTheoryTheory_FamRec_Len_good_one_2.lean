-- Prove2me | solution 2 for Formalism.L2.GlobalTheoryTheory.FamRec.Len.good_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T12:49:53.342587+00:00
-- url     : https://prove2.me/submissions/a92ec00b-1223-4efb-8303-5f7d435b6789

import Definitions.hex_19.hex_08.Def_Formalism_LocalToGlobal_GlobalTheory_FamRec
import Definitions.hex_63.hex_73.Def_Formalism_LocalToGlobal_GlobalTheory_FamRecP
import Theorems.hex_58.hex_94.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_Len_lenAt_zero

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
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.FamRec
open Formalism Formalism.HN Formalism.LFunctionChainParameters Formalism.HN.DualPolygon
open Formalism.L2.GlobalTheoryTheory.FamRec.Len
variable {K V : Type} [Field K] [NumberField K] [AddCommGroup V] [Module K V] [Module (𝓞 K) V]
  [IsScalarTower (𝓞 K) K V] [FiniteDimensional K V]
namespace Formalism.L2.GlobalTheoryTheory.FamRec.Len
theorem _root_.solution (w : slopeLatticeData.FinPl K) : Good V w 1 0 := by
  refine ⟨one_ne_zero, fun Y _ _ => ?_⟩
  rw [Submodule.one_smul, mul_zero, Nat.cast_zero]
  exact lenAt_zero w Y Y (fun a ha => ⟨1, fun h => w.2.ne_top ((Ideal.eq_top_iff_one _).2 h), by rwa [one_smul]⟩)
end Formalism.L2.GlobalTheoryTheory.FamRec.Len

-- Prove2me | solution 2 for Formalism.L2.GlobalTheoryTheory.FamRec.Len.good_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T07:07:21.754629+00:00
-- url     : https://prove2.me/submissions/21e8222f-2eb7-4408-9401-ab2b4e24170e

import Definitions.hex_19.hex_08.Def_Formalism_LocalToGlobal_GlobalTheory_FamRec
import Definitions.hex_63.hex_73.Def_Formalism_LocalToGlobal_GlobalTheory_FamRecP
import Theorems.hex_4e.hex_8d.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_Len_lenAt_tower
import Theorems.hex_0a.hex_87.Thm_Formalism_HN_DualPolygon_twist_span_smul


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
theorem _root_.solution (w : slopeLatticeData.FinPl K) {J J' : Ideal (𝓞 K)} {c c' : ℕ} (h : Good V w J c) (h' : Good V w J' c') :
    Good V w (J * J') (c + c') := by
  refine ⟨mul_ne_zero h.1 h'.1, fun Y hY hsp => ?_⟩
  rw [Submodule.mul_smul, lenAt_tower w Y (J' • Y) (J • J' • Y) Submodule.smul_le_right Submodule.smul_le_right,
    h'.2 Y hY hsp, h.2 (J' • Y) (Submodule.FG.smul (IsNoetherian.noetherian J') hY)
      (by rw [twist_span_smul Y J' h'.1, hsp])]
  push_cast
  ring
end Formalism.L2.GlobalTheoryTheory.FamRec.Len

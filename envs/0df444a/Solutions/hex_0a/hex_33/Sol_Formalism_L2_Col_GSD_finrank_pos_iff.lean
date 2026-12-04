-- Prove2me | solution 1 for Formalism.L2.Col.GSD.finrank_pos_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T19:35:28.136156+00:00
-- url     : https://prove2.me/submissions/8ff26abd-780e-46a7-9d0e-31a77847ba2b

import Mathlib
import Definitions.hex_df.hex_2d.Def_Formalism_LocalToGlobal_Columns_RowFormsLemmas
import Definitions.hex_c7.hex_1e.Def_Formalism_LocalToGlobal_Columns_RowFormsRank
import Theorems.hex_16.hex_c5.Thm_Formalism_L2_Col_GSD_orbFun_smul
import Theorems.hex_24.hex_3b.Thm_Formalism_L2_Col_GSD_orbFun_mem
import Theorems.hex_c1.hex_25.Thm_Formalism_L2_Col_GSD_finiteDimensional_EqFun


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.DivisionValues
variable {K : Type} [Field K] [NumberField K] [StarRing K] (S : GSD K)
variable {S}
namespace Formalism.L2.Col
namespace GSD
theorem _root_.solution (h : S.Ok) :
    0 < finrank K S.EqFun ↔ ∃ (d : S.D) (v : S.V), v ≠ 0 ∧ ∀ g : S.G, g • d = d → S.ρ g v = v := by
  have := S.finiteDimensional_EqFun h
  rw [Module.finrank_pos_iff_exists_ne_zero]
  constructor
  · rintro ⟨φ, hφ⟩
    have : ∃ d, (φ : S.D → S.V) d ≠ 0 := by
      by_contra hc
      exact hφ (Subtype.ext (funext fun d => by
        by_contra hd
        exact hc ⟨d, hd⟩))
    obtain ⟨d, hd⟩ := this
    refine ⟨d, _, hd, fun g hg => ?_⟩
    have := φ.2 g d
    rw [hg] at this
    exact this.symm
  · rintro ⟨d, v, hv0, hv⟩
    refine ⟨⟨S.orbFun d v, GSD.orbFun_mem hv⟩, fun e => hv0 ?_⟩
    have h1 : S.orbFun d v ((1 : S.G) • d) = 0 := congrFun (congrArg Subtype.val e) ((1 : S.G) • d)
    rw [GSD.orbFun_smul hv, map_one] at h1
    exact h1
end GSD
end Formalism.L2.Col

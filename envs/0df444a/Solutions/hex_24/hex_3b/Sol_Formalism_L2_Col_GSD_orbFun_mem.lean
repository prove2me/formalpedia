-- Prove2me | solution 1 for Formalism.L2.Col.GSD.orbFun_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T19:05:57.723555+00:00
-- url     : https://prove2.me/submissions/c9566cb1-1dc6-4552-b578-055060b1f5bb

import Mathlib
import Definitions.hex_df.hex_2d.Def_Formalism_LocalToGlobal_Columns_RowFormsLemmas
import Definitions.hex_c7.hex_1e.Def_Formalism_LocalToGlobal_Columns_RowFormsRank
import Theorems.hex_16.hex_c5.Thm_Formalism_L2_Col_GSD_orbFun_smul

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
theorem _root_.solution {d : S.D} {v : S.V} (hv : ∀ g : S.G, g • d = d → S.ρ g v = v) : S.orbFun d v ∈ S.EqFun := by
  intro g x
  by_cases hx : ∃ g' : S.G, g' • d = x
  · obtain ⟨g', rfl⟩ := hx
    rw [← mul_smul, GSD.orbFun_smul hv, GSD.orbFun_smul hv, map_mul, Module.End.mul_apply]
  · have hx' : ¬ ∃ g' : S.G, g' • d = g • x := by
      rintro ⟨g', e⟩
      exact hx ⟨g⁻¹ * g', by rw [mul_smul, e, inv_smul_smul]⟩
    unfold GSD.orbFun
    rw [dif_neg hx, dif_neg hx', map_zero]
end GSD
end Formalism.L2.Col

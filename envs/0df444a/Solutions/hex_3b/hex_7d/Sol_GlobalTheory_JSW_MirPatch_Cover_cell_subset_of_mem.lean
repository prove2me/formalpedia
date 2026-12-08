-- Prove2me | solution 1 for GlobalTheory.JSW.MirPatch.Cover.cell_subset_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T06:39:26.963594+00:00
-- url     : https://prove2.me/submissions/a1695e55-8d7b-4353-87c0-e9e0d10b5527

import Mathlib
import Definitions.hex_30.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerInfMemLocSpan
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_65.hex_e6.Def_GroundTheory_AutomorphicForms_MultiplicityOne_Injective
import Definitions.hex_82.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfMemCell
import Definitions.hex_10.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompactOpenSubgroupSubsetNhdsOne
import Definitions.hex_4c.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDisjointUnipotentCellsCoverCompactMiraboli
import Theorems.hex_7d.hex_07.Thm_GlobalTheory_JSW_MirPatch_Cover_NA_mul
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep Formalism.UG GlobalTheory.LFun Matrix MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.JSW GlobalTheory.JSW.MirPatch GlobalTheory.JSW.MirPatch.Cover
open GlobalTheory.JSW GlobalTheory.JSW.MirPatch Topology
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace GlobalTheory.JSW.MirPatch.Cover
theorem _root_.solution {K : Subgroup (GL (Fin a) (Af E))} {q x : GA E a} (hx : x ∈ cell K q) :
    cell K x ⊆ cell K q := by
  obtain ⟨u', hu', k', hk', y', rfl⟩ := hx
  rintro p ⟨u, hu, k, hk, y, rfl⟩
  refine ⟨u * u', NA_mul hu hu', k' * k, K.mul_mem hk' hk, y' * y, ?_⟩
  rw [map_mul, map_mul]
  have e := infGL_comm (E := E) y' k
  calc u * (u' * q * finGL E a k' * infGL E a y') * finGL E a k * infGL E a y
      = u * u' * q * finGL E a k' * (infGL E a y' * finGL E a k) * infGL E a y := by group
    _ = _ := by rw [e]; group
end GlobalTheory.JSW.MirPatch.Cover

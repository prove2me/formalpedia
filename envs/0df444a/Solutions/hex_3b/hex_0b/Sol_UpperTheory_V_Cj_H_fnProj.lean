-- Prove2me | solution 1 for UpperTheory.V.Cj.H.fnProj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-19T01:52:21.761737+00:00
-- url     : https://prove2.me/submissions/d8ff3c3d-292c-44e0-968e-be9ba1e3f58c

import Definitions.hex_fe.hex_e2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConjugateRepresentations_LocalLimitConjugates_CasimirResolventProjection
import Definitions.hex_24.hex_6d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConjugateRepresentations_LocalLimitConjugates_FnProj0
import Definitions.hex_a7.hex_80.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConjugateRepresentations_LocalLimitConjugates_LocLimMul
import Definitions.hex_4d.hex_2e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConjugateRepresentations_LocalLimitConjugates_ChiGrow
import Definitions.hex_29.hex_a8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConjugateRepresentations_LocalLimitConjugates_LevOfMulChi
import Definitions.hex_ee.hex_be.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConjugateRepresentations_LocalLimitConjugates_LevMulChi
import Definitions.hex_4c.hex_16.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConjugateRepresentations_LocalLimitConjugates_GardFacts
import Definitions.hex_6c.hex_46.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_BorelHarmonicForms_SumCoordRe
import Definitions.hex_ef.hex_07.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_BorelHarmonicForms_SkewLieActionL2
import Definitions.hex_a0.hex_8a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConjugateRepresentations_LocalLimitConjugates_FnProj
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_14.hex_3e.Thm_GlobalTheory_AdelicU_IsRestrictedProd_isMulRightInvariant
import Theorems.hex_9d.hex_c7.Thm_GlobalTheory_CovolGL_isMulRightInvariant
import Theorems.hex_78.hex_3b.Thm_GlobalTheory_Cusp_Cocompact_isMulRightInvariant
import Theorems.hex_47.hex_dc.Thm_GlobalTheory_RestrMeas_IsHaarProd_isMulRightInvariant
import Theorems.hex_83.hex_14.Thm_GlobalTheory_UpqHaarRight_isMulRightInvariant
import Theorems.hex_94.hex_68.Thm_UpperTheory_V_Cj_H_chiGrow
import Theorems.hex_89.hex_58.Thm_UpperTheory_V_Cj_H_fnProj0
import Theorems.hex_91.hex_c8.Thm_UpperTheory_V_Cj_H_gardFacts
import Theorems.hex_30.hex_9f.Thm_UpperTheory_V_Cj_H_twCpt
import Theorems.hex_ce.hex_c0.Thm_UpperTheory_V_Cj_H_twRes
import Theorems.hex_90.hex_9c.Thm_UpperTheory_V_Cj_H_twSq
import Theorems.hex_6c.hex_b9.Thm_UpperTheory_V_Lit_Bor_twEx


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.GKCoh GlobalTheory.UnitaryBC UpperTheory.V.Af UpperTheory.V.AlgRepEndIrreducible
open UpperTheory.V.Lit UpperTheory.V.Lit.Geo UpperTheory.V.Lit.Bor UpperTheory.V.Lit.Dr
open scoped TensorProduct GlobalTheory.CuspRep.CuspidalL2GL
open UpperTheory.V.Cj UpperTheory.V.Cj.H
namespace UpperTheory.V.Cj.H
theorem _root_.solution :
    UpperTheory.V.Cj.H.FnProj := by
  intro E _ _ _ a ha r n e he c
  let μ : Measure (GA E a) := Measure.haar
  haveI : μ.IsHaarMeasure := inferInstanceAs (Measure.haar : Measure (GA E a)).IsHaarMeasure
  haveI : μ.IsMulRightInvariant := GlobalTheory.CovolGL.isMulRightInvariant E a μ
  obtain ⟨χ, hχ⟩ := UpperTheory.V.Lit.Bor.twEx E a ha r
  obtain ⟨P, Q, S, h⟩ := fnProj0 E a ha μ n e he c
  obtain ⟨P', Q', S', h'⟩ := twRes E a r χ hχ (gard μ) n e c P Q S h
  refine ⟨_, P', Q', S', ⟨fun X φ hφ => (twSq E a ha μ r χ hχ φ hφ).1 X, fun φ hφ => ?_,
    fun φ hφ => (twSq E a ha μ r χ hχ φ hφ).2, fun φ h1 h2 h3 h4 => twCpt E a ha μ r χ hχ φ h1 h2 h3 h4⟩, h'⟩
  obtain ⟨s, hs⟩ := hχ.1
  exact chiGrow E a χ s hs φ (gardFacts E a ha μ _ hφ).2.2.1
end UpperTheory.V.Cj.H

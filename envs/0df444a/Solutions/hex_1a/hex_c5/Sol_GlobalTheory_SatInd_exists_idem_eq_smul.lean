-- Prove2me | solution 1 for GlobalTheory.SatInd.exists_idem_eq_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T20:35:22.243166+00:00
-- url     : https://prove2.me/submissions/68e2962f-2f19-494c-b661-06c2f66dc6c1

import Mathlib
import Definitions.hex_c9.hex_da.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsUnitarisableTrivChar
import Definitions.hex_36.hex_f0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__LocalLanglandsGL_80fadadd04823059
import Definitions.hex_1b.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsSubquotientOfSameSphericalHeckeEigenvalues
import Definitions.hex_9b.hex_44.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SatakeParameterOfSpherical
import Definitions.hex_7c.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFixedIff
import Definitions.hex_bd.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeviIntegralFacts
import Definitions.hex_a4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraMapIntertwiningMapBijectiveOfIsSmooth
import Definitions.hex_75.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SphericalHeckeValuesSameParameters
import Definitions.hex_f9.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SatakeParametersOfTwist
import Definitions.hex_f1.hex_58.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SatakeParameterSphericalProductSpehQuotients
import Theorems.hex_c4.hex_e8.Thm_GlobalTheory_SatInd_idem_mem_of_orbit
import Theorems.hex_66.hex_e7.Thm_Formalism_UG_Final_DosetIndMem
import Theorems.hex_af.hex_fb.Thm_GlobalTheory_LFun_heckeVec_dosetInd
import Theorems.hex_a3.hex_bc.Thm_GlobalTheory_LGrp_Zonal_card_ne_zero
import Theorems.hex_9c.hex_0f.Thm_GlobalTheory_LGrp_Zonal_heckeVec_dosetInd
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.UG GlobalTheory.PRep GlobalTheory.LFun GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.SplitWeil
open scoped TensorProduct
open GlobalTheory GlobalTheory.SatInd
open GlobalTheory.LFun.SatCompare
variable {G V : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup V] [Module ℂ V]
  {π : Representation ℂ G V} {K : Subgroup G}
namespace GlobalTheory.SatInd
theorem _root_.solution (hs : IsSmooth π) (hi : π.IsIrreducible) (hc : IsCompact (K : Set G))
    (hK : IsCommensurated K) (hH : ∀ h ∈ Hecke ℂ K, ∃ c : ℂ, ∀ x ∈ fixed π K, heckeVec π K h x = c • x)
    {x : V} (hx : x ∈ fixed π K) (h0 : x ≠ 0) (v : V) : ∃ c : ℂ, idem hs hc v = c • x := by
  have := idem_mem_of_orbit hs hi hc (Submodule.span ℂ {x}) h0 (fun g => by
    obtain ⟨c, e⟩ := hH _ (Final.DosetIndMem G K ℂ g)
    have e1 := e x hx
    rw [GlobalTheory.LGrp.Zonal.heckeVec_dosetInd hs hc hK hx] at e1
    rw [← inv_smul_smul₀ (GlobalTheory.LGrp.Zonal.card_ne_zero hK g) (idem hs hc (π g x)), e1, smul_smul]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self x)) v
  obtain ⟨c, e⟩ := Submodule.mem_span_singleton.1 this
  exact ⟨c, e.symm⟩
end GlobalTheory.SatInd

-- Prove2me | solution 1 for GlobalTheory.FactorDepth.trdegGe_map_of_ringHom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T00:54:55.600648+00:00
-- url     : https://prove2.me/submissions/4370e2a7-5ad0-49a2-b3b3-b3c80a74eee7

import Mathlib
import Definitions.hex_90.hex_87.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyValExtOfOverLa
import Definitions.hex_72.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationRingPrimeDominanceStatement
import Definitions.hex_84.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompleteDvrPointLifting
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.FactorDepth
open GlobalTheory GlobalTheory.FactorDepth
namespace GlobalTheory.FactorDepth
theorem _root_.solution {k k' : Type} [Field k] [Field k'] (φ : k →+* k') {n : ℕ} (h : TrdegGe k n) :
    TrdegGe k' n := by
  obtain ⟨t, ht⟩ := h
  have hm : (⊥ : Subfield k).map φ = ⊥ := Subfield.map_bot φ
  let f : (⊥ : Subfield k) →+* (⊥ : Subfield k') :=
    (φ.comp (⊥ : Subfield k).subtype).codRestrict _ fun x => hm ▸ ⟨x.1, x.2, rfl⟩
  have hf : Function.Surjective f := fun y => by
    obtain ⟨x, hx, e⟩ : y.1 ∈ (⊥ : Subfield k).map φ := hm.symm ▸ y.2
    exact ⟨⟨x, hx⟩, Subtype.ext e⟩
  exact ⟨φ ∘ t, ht.ringHom_of_comp_eq f φ hf φ.injective (by ext; rfl)⟩
end GlobalTheory.FactorDepth

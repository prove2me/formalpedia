-- Prove2me | solution 1 for UpperTheory.V.J.Wu.exists_sep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T23:59:36.036731+00:00
-- url     : https://prove2.me/submissions/adcc55f8-4494-46d7-a9ce-3f9c733adb3d

import Definitions.hex_43.hex_ac.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_ContinuousResP
import Definitions.hex_1c.hex_25.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_ComplY
import Definitions.hex_94.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormEmbeddingIntegerLeOne
import Definitions.hex_93.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsContinuousExtensionAdicCompletion
import Definitions.hex_d9.hex_eb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_ScalarIrreducibility_WtUnit
import Theorems.hex_c3.hex_be.Thm_UpperTheory_V_J_Wu_emb_lt_iff
import Theorems.hex_56.hex_39.Thm_UpperTheory_V_J_Wu_norm_data
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_dd.hex_c2.Thm_GlobalTheory_LadicPlace_exists_place_of_embedding
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_df.hex_e4.Thm_GlobalTheory_exists_continuous_extension_adicCompletion
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal UpperTheory.V.W
open UpperTheory UpperTheory.V UpperTheory.V.J UpperTheory.V.J.Wu
variable {L Ω : Type} [Field L] [NumberField L] [Field Ω] [CharZero Ω] [Algebra L Ω] {l : ℕ} [Fact l.Prime]
namespace UpperTheory.V.J.Wu
theorem _root_.solution [Normal ℚ L] {A : ValuationSubring Ω} {w : Plc L} (h : IsPlaceOver A w)
    (hl : ((l : ℕ) : 𝓞 L) ∈ w.asIdeal) (g : G ℚ Ω) (hg : g ∈ Dec (F := ℚ) A) (x : L)
    (hx : g (algebraMap L Ω x) ≠ algebraMap L Ω x) :
    ∃ (b : 𝓞 L) (τ₁ τ₂ : Emb l w), τ₁.1 (algebraMap L (w.adicCompletion L) (b : L)) ≠
      τ₂.1 (algebraMap L (w.adicCompletion L) (b : L)) := by
  obtain ⟨-, -, ⟨τ₀⟩, -, -⟩ := norm_data hl
  let g' : L ≃ₐ[ℚ] L := g.restrictNormal L
  have hg' : ∀ y : L, algebraMap L Ω (g' y) = g (algebraMap L Ω y) := fun y => g.restrictNormal_commutes L y
  obtain ⟨b, hb⟩ : ∃ b : 𝓞 L, g' (b : L) ≠ (b : L) := by
    by_contra hcon
    push_neg at hcon
    obtain ⟨a, c, hc, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 L) (K := L) x
    apply hx
    have e1 : g' (algebraMap (𝓞 L) L a) = algebraMap (𝓞 L) L a := hcon a
    have e2 : g' (algebraMap (𝓞 L) L c) = algebraMap (𝓞 L) L c := hcon c
    rw [← hg', map_div₀, e1, e2]
  let c : L →+* Qbar l := (τ₀.1.comp (algebraMap L (w.adicCompletion L))).comp (g' : L →+* L)
  obtain ⟨u, hu⟩ := GlobalTheory.LadicPlace.exists_place_of_embedding L l c
  have huw : u = w := by
    refine HeightOneSpectrum.ext (Ideal.ext fun a => ?_)
    let a' : 𝓞 L := ⟨g' a, (RingOfIntegers.isIntegral_coe a).map g'⟩
    have e1 : ‖c a‖ < 1 ↔ a' ∈ w.asIdeal := emb_lt_iff τ₀ a'
    have e0 : a ∈ u.asIdeal ↔ u.valuation L (a : L) < 1 := (u.valuation_lt_one_iff_mem a).symm
    rw [e0, hu, e1, ← h a', ← h a]
    change A.valuation (algebraMap L Ω (g' a)) < 1 ↔ _
    rw [hg']
    exact valuation_apply_lt_one_iff hg _
  subst huw
  obtain ⟨j, hj, hjc⟩ := GlobalTheory.exists_continuous_extension_adicCompletion L l c u hu
  refine ⟨b, τ₀, ⟨j, hj⟩, fun e => hb ?_⟩
  have e2 : j (algebraMap L (u.adicCompletion L) (b : L)) = c (b : L) := DFunLike.congr_fun hjc _
  have e3 : τ₀.1 (algebraMap L (u.adicCompletion L) (b : L)) = c (b : L) := e.trans e2
  exact ((τ₀.1.comp (algebraMap L (u.adicCompletion L))).injective e3).symm
end UpperTheory.V.J.Wu

-- Prove2me | solution 1 for DiscreteGroups.sglob.DzTw.exists_liftsChar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T05:29:34.076484+00:00
-- url     : https://prove2.me/submissions/1ce4afb2-c303-4d23-95ed-5fe1b0622bfc

import Mathlib
import Definitions.hex_13.hex_6b.Def_Development_DiscreteGroups_GlobalIrreducibility_DzMatchCut
import Definitions.hex_6d.hex_d7.Def_Development_DiscreteGroups_GlobalIrreducibility_DzIsoRes
import Definitions.hex_ad.hex_78.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_EmbedsLevelZeroDepthZero
import Definitions.hex_e0.hex_23.Def_Development_DiscreteGroups_GlobalIrreducibility_DzTwChar
import Theorems.hex_3d.hex_6b.Thm_DiscreteGroups_sglob_DzTw_norm_unit
import Theorems.hex_d5.hex_3a.Thm_DiscreteGroups_sglob_DzIso_coe_toInt
import Theorems.hex_62.hex_43.Thm_DiscreteGroups_sglob_DzIso_valuation_le_iff
import Theorems.hex_a8.hex_58.Thm_DiscreteGroups_sglob_DzIso_valuation_lt_iff
import Theorems.hex_2b.hex_f2.Thm_DiscreteGroups_sglob_DzIso_valuation_natCast_eq_uniformizer
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_0f.hex_bf.Thm_GlobalTheory_LocGL_IsTameLift_isTame
import Theorems.hex_30.hex_70.Thm_GlobalTheory_LocGL_exists_isTameLift
import Theorems.hex_01.hex_fc.Thm_GlobalTheory_LocGL_isSmoothChar_of_isTame
import Theorems.hex_f4.hex_57.Thm_GlobalTheory_LocGL_valuation_eq_one_iff
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_f6.hex_c5.Thm_GlobalTheory_SplitWeil_Model_IsUnram_isTame
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel GlobalTheory.SmGL GlobalTheory.SplitWeil
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzTw
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {E : Type} [Field E] [NumberField E] {w : HeightOneSpectrum (𝓞 E)} {g : ℕ} [Fact g.Prime]
  (i : ℚ_[g] ≃+* w.adicCompletion E) (hi : Continuous i)
include hi
namespace DiscreteGroups.sglob.DzTw
theorem _root_.solution (χ₀ : (ZMod g)ˣ →* ℂˣ) :
    ∃ χ : (w.adicCompletion E)ˣ →* ℂˣ, IsSmoothChar χ ∧ DiscreteGroups.sglob.DzType.LiftsChar i χ₀ χ := by
  have hne : ((g : ℕ) : w.adicCompletion E) ≠ 0 := fun h => by
    have := DzIso.valuation_natCast_eq_uniformizer i hi
    rw [h, map_zero] at this
    exact uniformizer_ne_zero this.symm
  have hϖ : valuation (w.adicCompletion E) ((Units.mk0 _ hne : (w.adicCompletion E)ˣ) : w.adicCompletion E) =
      uniformizer (w.adicCompletion E) := by
    rw [Units.val_mk0]
    exact DzIso.valuation_natCast_eq_uniformizer i hi
  obtain ⟨χ, hl, h1⟩ := GlobalTheory.LocGL.exists_isTameLift (k := w.adicCompletion E)
    (χ₀.comp (Units.map (resMap i hi).toMonoidHom)) hϖ 1
  refine ⟨χ, GlobalTheory.LocGL.isSmoothChar_of_isTame hl.isTame, fun u x hx => ?_, fun x hx => ?_⟩
  · have hv : valuation (w.adicCompletion E) (x : w.adicCompletion E) = 1 := by
      rw [hx]
      refine le_antisymm ((DzIso.valuation_le_iff i hi _).2 (norm_unit i hi u).le) (not_lt.1 fun hlt => ?_)
      have := (DzIso.valuation_lt_iff i hi _).1 hlt
      rw [norm_unit i hi u] at this
      exact lt_irrefl _ this
    obtain ⟨v, hv'⟩ := GlobalTheory.LocGL.valuation_eq_one_iff.1 hv
    have hx' : ((v : 𝒪[w.adicCompletion E]) : w.adicCompletion E) = (x : w.adicCompletion E) :=
      congrArg Units.val hv'
    rw [← hv', hl v]
    show χ₀ _ = χ₀ _
    refine congrArg χ₀ (Units.ext ?_)
    show PadicInt.toZMod (DzIso.toInt i hi (v : 𝒪[w.adicCompletion E])) = PadicInt.toZMod (u : ℤ_[g])
    congr 1
    apply PadicInt.ext
    rw [DzIso.coe_toInt, hx', hx, RingEquiv.symm_apply_apply]
  · have : x = Units.mk0 _ hne := Units.ext (by rw [hx, Units.val_mk0])
    rw [this, h1]
end DiscreteGroups.sglob.DzTw

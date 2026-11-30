-- Prove2me | solution 1 for GlobalTheory.SW.Coinv.not_smul_idq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T07:54:54.663898+00:00
-- url     : https://prove2.me/submissions/27e09ba9-2228-481c-b7df-e21965ee1926

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_12.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HMatMulVecPerCrd
import Definitions.hex_83.hex_59.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_NeBotOfNorm
import Definitions.hex_97.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeSelfDualSemicharacterIndex
import Definitions.hex_09.hex_63.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructurePropertiesStatement
import Definitions.hex_62.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelTestFunctionFiniteSumEquivariantStatement
import Definitions.hex_11.hex_82.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaTestFunctionNoCoinvariantsIsotropic
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical nonZeroDivisors
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.Coinv
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r n g : ℕ} {X : Data E r}
namespace GlobalTheory.SW.Coinv
theorem _root_.solution {𝔞 𝔟 : Ideal (𝓞 E)} (h0 : 𝔟 ≠ ⊥) (h1 : 𝔟 ≠ ⊤) (hc : IsCoprime 𝔞 𝔟)
    {L : Lt E r} (hL : L.FG) {ξ : Fin r → E} (hξ : ξ ≠ 0) (hξL : ξ ∈ L) {u : 𝓞 E}
    (hu : IsCoprime (Ideal.span {u}) 𝔟) :
    ¬∀ α : E, α • ξ ∈ idq 𝔞 𝔟 L → u • α • ξ ∈ L := by
  intro h
  obtain ⟨t, ht, ht1⟩ := FractionalIdeal.exists_notMem_one_of_ne_bot (K := E) h0 h1
  have htP : ∀ c ∈ 𝔟, ∃ b : 𝓞 E, (b : E) = t * (c : E) := fun c hc =>
    (FractionalIdeal.mem_one_iff _).1 ((FractionalIdeal.mem_inv_iff
      (FractionalIdeal.coeIdeal_ne_zero.2 h0)).1 ht _ (FractionalIdeal.mem_coeIdeal_of_mem (𝓞 E)⁰ hc))
  obtain ⟨a, ha, m, hm, ham⟩ := Ideal.isCoprime_iff_exists.1 (hu.mul_left hc)
  obtain ⟨a, ha', rfl⟩ := Ideal.mem_span_singleton_mul.1 ha
  let N : Lt E r := L ⊓ (Submodule.span E {ξ}).restrictScalars _
  have hN : N.FG := by
    have : IsNoetherian (𝓞 E) L := isNoetherian_of_fg_of_noetherian _ hL
    exact hL.of_le inf_le_left
  have hint : IsIntegral (𝓞 E) (((u * a : 𝓞 E) : E) * t) := by
    refine isIntegral_of_smul_mem_submodule N (fun hb => hξ ?_) hN _ ?_
    · have : ξ ∈ N := ⟨hξL, Submodule.mem_span_singleton_self ξ⟩
      rwa [hb] at this
    · rintro x ⟨hx, hx'⟩
      refine ⟨?_, Submodule.smul_mem (Submodule.span E {ξ}) _ hx'⟩
      obtain ⟨β, rfl⟩ := Submodule.mem_span_singleton.1 hx'
      have h2 := h ((a : E) * t * β) fun c hc => by
        obtain ⟨b, hb⟩ := htP c hc
        have : c • ((a : E) * t * β) • ξ = a • b • β • ξ := by
          change (c : E) • (_ : Fin r → E) = (a : E) • (b : E) • (_ : Fin r → E)
          rw [smul_smul, smul_smul, smul_smul, hb]
          congr 1; ring
        rw [this]
        exact Submodule.smul_mem_smul ha' (L.smul_mem _ hx)
      have h3 : (((u * a : 𝓞 E) : E) * t) • β • ξ = u • ((a : E) * t * β) • ξ := by
        change _ = (u : E) • (_ : Fin r → E)
        rw [smul_smul, smul_smul]
        congr 1; push_cast; ring
      exact h3 ▸ h2
  obtain ⟨b, hb⟩ := htP m hm
  obtain ⟨c, hc⟩ := IsIntegralClosure.isIntegral_iff (A := 𝓞 E).1 (isIntegral_trans (R := ℤ) _ hint)
  refine ht1 ((FractionalIdeal.mem_one_iff _).2 ⟨c + b, ?_⟩)
  have h3 : ((u * a : 𝓞 E) : E) + (m : E) = 1 := by
    have := congrArg (algebraMap (𝓞 E) E) ham
    rwa [map_add, map_one] at this
  rw [map_add, hc]
  change _ + (b : E) = _
  rw [hb]
  linear_combination t * h3
end GlobalTheory.SW.Coinv

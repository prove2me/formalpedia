-- Prove2me | solution 1 for DiscreteGroups.sglob.DzType.liftsChar_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T23:41:12.635612+00:00
-- url     : https://prove2.me/submissions/2e6418c2-871a-42b8-9ca3-134f0b1f6067

import Mathlib
import Definitions.hex_13.hex_6b.Def_Development_DiscreteGroups_GlobalIrreducibility_DzMatchCut
import Definitions.hex_4c.hex_df.Def_Development_DiscreteGroups_GlobalIrreducibility_ExistsUniformizerValuation
import Definitions.hex_b0.hex_a7.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGalChi
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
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
open NumberField IsDedekindDomain ValuativeRel GlobalTheory.LocLanglands GlobalTheory.SmGL GlobalTheory.SplitWeil
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace DiscreteGroups.sglob.DzType
theorem _root_.solution {E : Type} [Field E] [NumberField E] {w : HeightOneSpectrum (𝓞 E)} {g : ℕ} [Fact g.Prime]
    (i : ℚ_[g] ≃+* w.adicCompletion E) (hi : Continuous i) (χ₀ : (ZMod g)ˣ →* ℂˣ)
    (χ : (w.adicCompletion E)ˣ →* ℂˣ) (hlc : LiftsChar i χ₀ χ) : ∀ x, χ x ^ (g - 1) = 1 := by
  intro x
  have hg0 : (g : ℚ_[g]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : g.Prime).ne_zero
  have hgk : (g : w.adicCompletion E) ≠ 0 := by
    rw [← map_natCast i]; exact (map_ne_zero i).2 hg0
  set y : ℚ_[g] := i.symm (x : w.adicCompletion E) with hy
  have hy0 : y ≠ 0 := (map_ne_zero i.symm).2 x.ne_zero
  have hn : ‖y * (g : ℚ_[g]) ^ (-y.valuation)‖ = 1 := by
    rw [norm_mul, Padic.norm_eq_zpow_neg_valuation hy0, Padic.norm_p_zpow, neg_neg, ← zpow_add₀, neg_add_cancel,
      zpow_zero]
    exact Nat.cast_ne_zero.2 (Fact.out : g.Prime).ne_zero
  let γ : (w.adicCompletion E)ˣ := Units.mk0 _ hgk
  have hγ : χ γ = 1 := hlc.2 γ rfl
  have hu := hlc.1 (PadicInt.mkUnits hn) (x * γ ^ (-y.valuation)) (by
    rw [PadicInt.mkUnits_eq, map_mul, map_zpow₀, map_natCast, hy, RingEquiv.apply_symm_apply, Units.val_mul,
      Units.val_zpow_eq_zpow_val]
    rfl)
  rw [map_mul, map_zpow, hγ, one_zpow, mul_one] at hu
  rw [hu, ← map_pow, ZMod.units_pow_card_sub_one_eq_one, map_one]
end DiscreteGroups.sglob.DzType

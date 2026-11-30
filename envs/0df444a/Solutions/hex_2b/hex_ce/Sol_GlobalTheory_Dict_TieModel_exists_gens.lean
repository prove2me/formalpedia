-- Prove2me | solution 1 for GlobalTheory.Dict.TieModel.exists_gens
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T00:45:01.685437+00:00
-- url     : https://prove2.me/submissions/2169b10c-bdb4-41ee-93b8-bbaedbdebf08

import Mathlib
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
import Definitions.hex_2b.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_CoeffCongFactor
import Theorems.hex_5b.hex_6e.Thm_GlobalTheory_Dict_TieModel_exists_gen_one
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero



set_option autoImplicit false
open NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open GlobalTheory.SW.Lev
open Formalism.L2.Pj
open scoped Classical
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.TieModel
noncomputable section
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.Dict.TieModel
theorem _root_.solution {𝔪 : Ideal (𝓞 E)} (h0 : 𝔪 ≠ ⊥) : ∀ (r : ℕ) (L : Submodule (𝓞 E) (Fin r → E)), L.FG →
    ∃ β : Fin r → Fin r → E, (∀ i, β i ∈ L) ∧ L ≤ Submodule.span (𝓞 E) (Set.range β) ⊔ 𝔪 • L := by
  intro r
  induction r with
  | zero => exact fun L _ => ⟨fun i => i.elim0, fun i => i.elim0, fun v _ => by
      rw [Subsingleton.elim v 0]; exact zero_mem _⟩
  | succ r ih =>
    intro L hL
    let π : (Fin (r + 1) → E) →ₗ[𝓞 E] E := LinearMap.proj 0
    let ι : (Fin r → E) →ₗ[𝓞 E] (Fin (r + 1) → E) := LinearMap.vecCons 0 LinearMap.id
    have hι : Function.Injective ι := fun a b h => by
      simpa [ι] using h
    obtain ⟨_, ⟨b, hb, rfl⟩, hgen⟩ := exists_gen_one h0 (L.map π) (hL.map π)
    have hfg : (L.comap ι).FG :=
      Submodule.fg_of_fg_map_injective ι hι (Submodule.FG.of_le hL (Submodule.map_comap_le _ _))
    obtain ⟨β, hβ, hsp⟩ := ih _ hfg
    refine ⟨Fin.cons b fun i => ι (β i), fun i => Fin.cases hb (fun i => hβ i) i, fun v hv => ?_⟩
    have h1 := hgen ⟨v, hv, rfl⟩
    rw [← Set.image_singleton, ← Submodule.map_span, ← Submodule.map_smul'', ← Submodule.map_sup] at h1
    obtain ⟨w, hw, e⟩ := h1
    have hwL : w ∈ L := (sup_le (Submodule.span_le.2 (by simpa using hb)) Submodule.smul_le_right :
      _ ≤ L) hw
    have e2 : v - w = ι (Fin.tail (v - w)) := by
      funext j
      refine Fin.cases ?_ (fun j => ?_) j
      · have : w 0 = v 0 := e
        simp [ι, this]
      · simp [ι, Fin.tail]
    have h2 : Fin.tail (v - w) ∈ L.comap ι := by
      rw [Submodule.mem_comap, ← e2]; exact sub_mem hv hwL
    have h3 := Submodule.mem_map_of_mem (f := ι) (hsp h2)
    rw [← e2, Submodule.map_sup, Submodule.map_smul'', Submodule.map_span] at h3
    rw [← sub_add_cancel v w]
    refine add_mem (SetLike.le_def.1 (sup_le_sup (Submodule.span_mono ?_)
      (Submodule.smul_mono le_rfl (Submodule.map_comap_le _ _))) h3)
      (SetLike.le_def.1 (sup_le_sup_right (Submodule.span_mono ?_) _) hw)
    · rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i.succ, rfl⟩
    · rintro _ rfl
      exact ⟨0, rfl⟩
end GlobalTheory.Dict.TieModel

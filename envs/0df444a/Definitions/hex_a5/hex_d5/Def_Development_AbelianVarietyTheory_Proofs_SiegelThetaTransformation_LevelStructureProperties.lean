-- Prove2me | Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
-- name    : Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T16:07:35.068047+00:00
-- url     : https://prove2.me/theorems/a5d588f9-75ab-5de4-aef0-d53b926dcfec
-- title:
--   Level Structure Properties
-- statement:
--   Definitions and structural lemmas for Level Structure Properties, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/LevelStructureProperties.lean

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_08.hex_80.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsIntMulIntegral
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
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (omegaStd)
namespace GlobalTheory.SW.Lev
section Ring
variable {O : Type} [CommRing O] {𝔞 𝔟 : Ideal O} {s t : O}
theorem cop_iff : IsCoprime (Ideal.span {s}) 𝔞 ↔ ∃ a, ∃ m ∈ 𝔞, a * s + m = 1 := by
  rw [Ideal.isCoprime_iff_exists]
  constructor
  · rintro ⟨x, hx, m, hm, h⟩
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hx
    exact ⟨a, m, hm, h⟩
  · rintro ⟨a, m, hm, h⟩
    exact ⟨_, Ideal.mem_span_singleton'.2 ⟨a, rfl⟩, m, hm, h⟩
theorem cop_one : IsCoprime (Ideal.span {(1 : O)}) 𝔞 := cop_iff.2 ⟨1, 0, zero_mem _, by simp⟩
theorem cop_mul (hs : IsCoprime (Ideal.span {s}) 𝔞) (ht : IsCoprime (Ideal.span {t}) 𝔞) :
    IsCoprime (Ideal.span {s * t}) 𝔞 := by
  rw [← Ideal.span_singleton_mul_span_singleton]; exact hs.mul_left ht
variable {M : Type} [AddCommGroup M] [Module O M]
def loc (𝔞 : Ideal O) (L : Submodule O M) : Submodule O M where
  carrier := {v | ∃ s, IsCoprime (Ideal.span {s}) 𝔞 ∧ s • v ∈ L}
  add_mem' := by
    rintro u v ⟨s, hs, hu⟩ ⟨t, ht, hv⟩
    refine ⟨s * t, cop_mul hs ht, ?_⟩
    rw [smul_add]
    refine add_mem ?_ ?_
    · rw [mul_comm, mul_smul]; exact L.smul_mem _ hu
    · rw [mul_smul]; exact L.smul_mem _ hv
  zero_mem' := ⟨1, cop_one, by simp⟩
  smul_mem' := by
    rintro c v ⟨s, hs, hv⟩
    exact ⟨s, hs, by rw [smul_comm]; exact L.smul_mem _ hv⟩
end Ring
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} {X : Data E r}
noncomputable def bar : 𝓞 E →+* 𝓞 E := (IsCMField.ringOfIntegersComplexConj E : 𝓞 E →+* 𝓞 E)
noncomputable def lin (γ : GL (Fin r) E) : (Fin r → E) →ₗ[𝓞 E] (Fin r → E) :=
  (Matrix.toLin' (γ : Matrix (Fin r) (Fin r) E)).restrictScalars (𝓞 E)
variable (D : Level X)
variable {D}
variable {n : ℕ} (hn : r ≤ n)
end GlobalTheory.SW.Lev
namespace GlobalTheory.SW
open Lev
end GlobalTheory.SW



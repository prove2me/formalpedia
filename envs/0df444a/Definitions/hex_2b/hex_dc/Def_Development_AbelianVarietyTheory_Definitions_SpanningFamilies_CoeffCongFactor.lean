-- Prove2me | Definitions.hex_2b.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_CoeffCongFactor
-- name    : Development_AbelianVarietyTheory_Definitions_SpanningFamilies_CoeffCongFactor
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T18:52:53.855303+00:00
-- url     : https://prove2.me/theorems/2bdcef46-d2b8-50f3-9ca6-f50d78a7b097
-- title:
--   Coeff Cong Factor
-- statement:
--   Definitions and structural lemmas for Coeff Cong Factor, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SpanningFamilies/CoeffCongFactor.lean

import Mathlib
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
import Theorems.hex_50.hex_a3.Thm_GlobalTheory_SW_Lev_coe_bar
import Theorems.hex_a0.hex_97.Thm_GlobalTheory_SW_Lev_mem_conjI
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
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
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
namespace GlobalTheory.Dict.TieModel
noncomputable section
variable {E : Type} [Field E] [NumberField E]
variable [IsCMField E] {r n : ℕ} {X : Data E r}
variable {H : Host E} {Dw : Datum H} {l : Geo.Tor.Level H} {Xo : Moduli Dw l} {c : Coeff l}
theorem hbar_eq (a : 𝓞 E) : H.bar a = bar a :=
  RingOfIntegers.ext ((H.bar_eq a).trans (coe_bar a).symm)
theorem conjI_mfr (l : Geo.Tor.Level H) : conjI (Mfr l) = l.Mb := by
  ext a
  rw [mem_conjI, ← hbar_eq (H := H), Mfr]
  exact Ideal.apply_mem_of_equiv_iff (f := H.bar)
theorem m_mem (l : Geo.Tor.Level H) : (l.M : 𝓞 E) ∈ Mfr l :=
  (l.prod.ge.trans Ideal.mul_le_right) (Ideal.mem_span_singleton_self _)
theorem mfr_ne_top (l : Geo.Tor.Level H) : Mfr l ≠ ⊤ := by
  intro h
  have h1 : l.Mb = ⊤ := by
    rw [← conjI_mfr, h, eq_top_iff]; exact fun a _ => mem_conjI.2 trivial
  have h2 := l.prod
  rw [h1, Ideal.map_top, Ideal.mul_top, eq_comm, Ideal.span_singleton_eq_top] at h2
  have h3 := h2.map (Algebra.norm ℤ)
  rw [← map_natCast (algebraMap ℤ (𝓞 E)), Algebra.norm_algebraMap, isUnit_pow_iff Module.finrank_pos.ne',
    Int.isUnit_iff] at h3
  have := l.three_le
  omega
def congGrp (r : ℕ) {𝔪 𝔞 : Ideal (𝓞 E)} (h : 𝔪 ≤ 𝔞) : Subgroup (GL (Fin r) (𝓞 E ⧸ 𝔪)) :=
  (Matrix.GeneralLinearGroup.map (Ideal.Quotient.factor h)).ker
def mkLevel (X : Data E r) (l₂ : Geo.Tor.Level H) {𝔞 : Ideal (𝓞 E)} (h : Mfr l₂ ≤ 𝔞) (β : Fin r → Fin r → E)
    (h1 : ∀ i, β i ∈ X.Λ) (h2 : X.Λ ≤ Submodule.span (𝓞 E) (Set.range β) ⊔ Mfr l₂ • X.Λ) : SW.Level X where
  𝔪 := Mfr l₂
  proper := mfr_ne_top l₂
  ne_bot := fun e => by
    have := m_mem l₂
    rw [e, Ideal.mem_bot, Nat.cast_eq_zero] at this
    have := l₂.three_le
    omega
  cop := by
    rw [conjI_mfr, Ideal.isCoprime_iff_sup_eq, sup_comm]; exact l₂.coprime
  odd := by
    obtain ⟨k, hk⟩ := l₂.odd
    refine (cop_iff.2 ⟨-(k : 𝓞 E), _, m_mem l₂, ?_⟩).symm
    rw [hk]; push_cast; ring
  β := β
  β_mem := h1
  β_span := h2
  J := congGrp r h
  lam := 1
  w := (H.w0 : E)
  w_int := H.w0.2
  w_tr := by
    have e1 : 2 * (H.w0 : E) = 1 + H.rt := by simpa [map_ofNat] using congrArg (algebraMap (𝓞 E) E) H.two_weight_eq_one_add_root
    have e2 : (H.rt : E) ^ 2 = -(H.d : E) := by simpa using congrArg (algebraMap (𝓞 E) E) H.rt_sq
    have e3 : 2 * cc (H.w0 : E) = 1 + cc (H.rt : E) := by
      simpa [cc, map_ofNat] using congrArg cc e1
    have e4 : cc (H.rt : E) ^ 2 = -(H.d : E) := by simpa [cc] using congrArg cc e2
    have e5 : cc (H.rt : E) = -(H.rt : E) := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 (e4.trans e2.symm) with e | e
      · exfalso
        obtain ⟨τ⟩ : Nonempty (E →+* ℂ) := inferInstance
        have a1 : (starRingEnd ℂ) (τ H.rt) = τ H.rt := by
          rw [← IsCMField.complexEmbedding_complexConj]; exact congrArg τ e
        have a2 : τ H.rt ^ 2 = -(H.d : ℂ) := by simpa using congrArg τ e2
        obtain ⟨x, hx⟩ := Complex.conj_eq_iff_real.1 a1
        rw [hx] at a2
        have a3 : x ^ 2 = -(H.d : ℝ) := by exact_mod_cast a2
        have : (0 : ℝ) < H.d := by exact_mod_cast H.d_prime.pos
        nlinarith [sq_nonneg x]
      · exact e
    linear_combination e1 / 2 + e3 / 2 + e5 / 2
def spanInd (d : DeltaDat Xo c n) (x : Fin n → LaJ Xo c d) : c.F :=
  if Submodule.span (𝓞 E) (x '' {b | b.val < Dw.p + Dw.q}) = ⊤ then 1 else 0
end
end GlobalTheory.Dict.TieModel



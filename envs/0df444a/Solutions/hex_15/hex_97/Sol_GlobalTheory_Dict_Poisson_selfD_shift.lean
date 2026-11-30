-- Prove2me | solution 1 for GlobalTheory.Dict.Poisson.selfD_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T07:37:40.233698+00:00
-- url     : https://prove2.me/submissions/7d16e6c7-2810-49d5-8c89-c11439a28c69

import Mathlib
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_5a.hex_48.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFree
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_73.hex_b3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_AnChartAsm
import Definitions.hex_97.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeSelfDualSemicharacterIndex
import Definitions.hex_ec.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeVacuaExistUnique
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
import Definitions.hex_42.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FourierTranslatesVacuumRootsLevelPoints
import Theorems.hex_04.hex_c0.Thm_GlobalTheory_Dict_Poisson_conjI_Mfr
import Theorems.hex_f8.hex_97.Thm_GlobalTheory_Dict_Poisson_M_mem
import Theorems.hex_92.hex_9d.Thm_GlobalTheory_IsLatticeEmb_extend_apply
import Theorems.hex_df.hex_8e.Thm_GlobalTheory_SW_Lev_EF_smul
import Theorems.hex_05.hex_a6.Thm_GlobalTheory_SW_TensLat_EF_eq_bilin
import Theorems.hex_58.hex_18.Thm_GlobalTheory_SW_TensLat_EF_smul
import Theorems.hex_1a.hex_c2.Thm_GlobalTheory_SW_TensLat_EF_swap
import Theorems.hex_31.hex_92.Thm_GlobalTheory_SkewModel_hypForm_apply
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
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_b4.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_I2_actE_apply
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_c0.hex_69.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_succ
import Theorems.hex_18.hex_09.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.IsLatticeEmb.extend_apply
attribute [local simp] GlobalTheory.SkewModel.hypForm_apply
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
attribute [local simp] ReciprocityTheory.ChartRestriction.G.I2.actE_apply
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_succ
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_zero



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.Poisson
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} (l : Geo.Tor.Level H)
namespace GlobalTheory.Dict.Poisson
theorem _root_.solution {r : ℕ} {X : Data E r} {L : Lt E r} (hL : SelfD X L) :
    SelfD X (idq (Mfr l) (conjI (Mfr l)) L) := by
  rw [conjI_Mfr]
  have hbar : ∀ a : 𝓞 E, ((H.bar a : 𝓞 E) : E) = cc (a : E) := fun a => H.bar_eq a
  have hbarbar : ∀ a : 𝓞 E, H.bar (H.bar a) = a := fun a => by
    apply RingOfIntegers.ext
    simp only [hbar, cc, IsCMField.complexConj_apply_apply]
  have hmemM : ∀ a ∈ l.Mb, H.bar a ∈ Mfr l := fun a ha => Ideal.mem_map_of_mem _ ha
  have hmemN : ∀ a ∈ Mfr l, H.bar a ∈ l.Mb := fun a ha => by
    obtain ⟨x, hx, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ H.bar.surjective).1 ha
    simpa [hbarbar] using hx
  have hco : ∀ (a : 𝓞 E) (v : Fin r → E), a • v = (a : E) • v := fun a v =>
    (algebraMap_smul E a v).symm
  have hadd : ∀ u u' v : Fin r → E, EF X (u + u') v = EF X u v + EF X u' v := by
    intro u u' v
    rw [GlobalTheory.SW.TensLat.EF_eq_bilin, GlobalTheory.SW.TensLat.EF_eq_bilin, GlobalTheory.SW.TensLat.EF_eq_bilin,
      LinearMap.map_add₂]
  have hsm : ∀ (a : 𝓞 E) (u v : Fin r → E), EF X (a • u) v = EF X u (H.bar a • v) := by
    intro a u v
    rw [hco, hco, GlobalTheory.SW.TensLat.EF_smul, hbar]
  have hM0 : (l.M : E) ≠ 0 := Nat.cast_ne_zero.2 (by have := l.three_le; omega)
  have hcop : l.Mb ⊔ Mfr l = ⊤ := l.coprime
  obtain ⟨m, hm, m', hm', hmm⟩ :=
    Submodule.mem_sup.1 (show (1 : 𝓞 E) ∈ l.Mb ⊔ Mfr l by rw [hcop]; exact Submodule.mem_top)
  have hMN : Mfr l • L ≤ L := Submodule.smul_le_right
  have hmemL' : ∀ v, v ∈ idq (Mfr l) l.Mb L ↔ ∀ b ∈ l.Mb, b • v ∈ Mfr l • L := fun v => Iff.rfl
  have C : ∀ z ∈ Mfr l • L, ∀ y ∈ idq (Mfr l) l.Mb L, ∃ k : ℤ, EF X z y = k := by
    intro z hz y hy
    refine Submodule.smul_induction_on (p := fun z => ∃ k : ℤ, EF X z y = k) hz ?_ ?_
    · intro mu hmu ℓ hℓ
      rw [hsm]
      exact (hL.2 ℓ).1 hℓ _ (hMN ((hmemL' y).1 hy _ (hmemN mu hmu)))
    · rintro z1 z2 ⟨k1, h1⟩ ⟨k2, h2⟩
      exact ⟨k1 + k2, by rw [hadd, h1, h2]; push_cast; ring⟩
  have hFG : (idq (Mfr l) l.Mb L).FG := by
    let f : (Fin r → E) →ₗ[𝓞 E] (Fin r → E) := (l.M : 𝓞 E) • LinearMap.id
    have hf : Function.Injective f := by
      intro a b hab
      have h : (l.M : 𝓞 E) • a = (l.M : 𝓞 E) • b := hab
      rw [hco, hco] at h
      push_cast at h
      exact smul_right_injective _ hM0 h
    have hle : (idq (Mfr l) l.Mb L).map f ≤ L := by
      rintro _ ⟨v, hv, rfl⟩
      exact hMN ((hmemL' v).1 hv _ (M_mem l).2)
    have hN : IsNoetherian (𝓞 E) L := isNoetherian_of_fg_of_noetherian L hL.1
    exact Submodule.fg_of_fg_map_injective f hf (isNoetherian_submodule.1 hN _ hle)
  refine ⟨hFG, fun x => ⟨fun hx y hy => ?_, fun hx => ?_⟩⟩
  · have e : EF X x y = EF X (m • x) y + EF X (m' • x) y := by
      rw [← hadd, ← add_smul, hmm, one_smul]
    obtain ⟨k1, h1⟩ := C _ ((hmemL' x).1 hx m hm) y hy
    obtain ⟨k2, h2⟩ := C _ ((hmemL' y).1 hy _ (hmemN m' hm')) x hx
    refine ⟨k1 - k2, ?_⟩
    rw [e, h1, hsm, GlobalTheory.SW.TensLat.EF_swap X (H.bar m' • y) x, h2]
    push_cast
    ring
  · have step1 : ∀ ν ∈ l.Mb, ν • x ∈ L := by
      intro ν hν
      refine (hL.2 _).2 fun ℓ hℓ => ?_
      have hyL' : H.bar ν • ℓ ∈ idq (Mfr l) l.Mb L := (hmemL' _).2 fun b hb => by
        rw [smul_comm]
        exact Submodule.smul_mem_smul (hmemM ν hν) (L.smul_mem b hℓ)
      obtain ⟨k, hk⟩ := hx _ hyL'
      exact ⟨k, by rw [hsm, hk]⟩
    have step2 : ∀ ν1 ∈ l.Mb, ∀ ν2 ∈ l.Mb, (ν1 * ν2) • x ∈ Mfr l • L := by
      intro ν1 h1 ν2 h2
      have hz : (l.M : E)⁻¹ • ((ν1 * ν2) • x) ∈ L := by
        refine (hL.2 _).2 fun ℓ hℓ => ?_
        have hy : (l.M : E)⁻¹ • ((H.bar ν1 * H.bar ν2) • ℓ) ∈ idq (Mfr l) l.Mb L :=
          (hmemL' _).2 fun b hb => by
            have hbm : b * H.bar ν1 ∈ Ideal.span {(l.M : 𝓞 E)} := by
              rw [← l.prod]; exact Ideal.mul_mem_mul hb (hmemM ν1 h1)
            obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hbm
            have hc' : (c : E) * l.M = (b : E) * (H.bar ν1 : E) := by
              have := congrArg (fun t : 𝓞 E => (t : E)) hc
              push_cast at this
              exact this
            have e : b • ((l.M : E)⁻¹ • ((H.bar ν1 * H.bar ν2) • ℓ)) = H.bar ν2 • (c • ℓ) := by
              rw [hco, hco, hco, hco]
              simp only [smul_smul]
              congr 1
              push_cast
              field_simp
              linear_combination (H.bar ν2 : E) * hc'.symm
            rw [e]
            exact Submodule.smul_mem_smul (hmemM ν2 h2) (L.smul_mem c hℓ)
        obtain ⟨k, hk⟩ := hx _ hy
        refine ⟨k, ?_⟩
        rw [← hk, GlobalTheory.SW.TensLat.EF_smul, hsm]
        congr 1
        rw [map_mul, cc, map_inv₀, map_natCast, smul_comm]
      have e2 : (ν1 * ν2) • x = (l.M : 𝓞 E) • ((l.M : E)⁻¹ • ((ν1 * ν2) • x)) := by
        rw [hco (l.M : 𝓞 E), smul_smul]
        push_cast
        rw [mul_inv_cancel₀ hM0, one_smul]
      rw [e2]
      exact Submodule.smul_mem_smul (M_mem l).1 hz
    rw [hmemL']
    intro b hb
    have e : b • x = (m * b) • x + m' • (b • x) := by
      rw [smul_smul, ← add_smul, ← add_mul, hmm, _root_.one_mul]
    rw [e]
    exact add_mem (step2 m hm b hb) (Submodule.smul_mem_smul hm' (step1 b hb))
end GlobalTheory.Dict.Poisson

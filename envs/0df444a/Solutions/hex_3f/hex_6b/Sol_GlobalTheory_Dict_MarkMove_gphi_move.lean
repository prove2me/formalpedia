-- Prove2me | solution 1 for GlobalTheory.Dict.MarkMove.gphi_move
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:29:26.525132+00:00
-- url     : https://prove2.me/submissions/0a6b6b70-cde4-4a2f-8b09-536a374a581c

import Mathlib
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_5a.hex_48.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFree
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_73.hex_b3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_AnChartAsm
import Definitions.hex_b5.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsQuotEquiv
import Definitions.hex_12.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HMatMulVecPerCrd
import Definitions.hex_97.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeSelfDualSemicharacterIndex
import Definitions.hex_ec.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeVacuaExistUnique
import Definitions.hex_1f.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_CmHostUnitAddConjEqOne
import Theorems.hex_0a.hex_1a.Thm_GlobalTheory_Dict_MarkMove_datum_move
import Theorems.hex_50.hex_b5.Thm_GlobalTheory_Dict_MarkMove_cmHostUnit_add_conj_eq_one
import Theorems.hex_cc.hex_68.Thm_GlobalTheory_Dict_MarkMove_modN_of_both
import Theorems.hex_22.hex_cd.Thm_GlobalTheory_Dict_MarkMove_exists_comp
import Theorems.hex_06.hex_31.Thm_GlobalTheory_Dict_MarkMove_comp_inv
import Theorems.hex_aa.hex_3d.Thm_GlobalTheory_Dict_MarkMove_comp_base
import Theorems.hex_51.hex_56.Thm_GlobalTheory_Dict_MarkMove_row_half
import Theorems.hex_45.hex_f9.Thm_GlobalTheory_Dict_MarkMove_EF_int
import Theorems.hex_cc.hex_fd.Thm_GlobalTheory_Dict_MarkMove_mem_tens
import Theorems.hex_5f.hex_6e.Thm_GlobalTheory_Dict_MarkMove_heis_eq
import Theorems.hex_6d.hex_8c.Thm_GlobalTheory_Dict_MarkMove_root_mem
import Theorems.hex_64.hex_ac.Thm_GlobalTheory_Dict_MarkMove_finite_half
import Theorems.hex_92.hex_9d.Thm_GlobalTheory_IsLatticeEmb_extend_apply
import Theorems.hex_cb.hex_be.Thm_GlobalTheory_SW_TensVac_heisG_smul
import Theorems.hex_b8.hex_64.Thm_GlobalTheory_SW_TensVac_vacua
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
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_d9.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_comp
import Theorems.hex_b4.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_I2_actE_apply
import Theorems.hex_3e.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_TCPf_IsTayF_eq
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
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.MarkMove
open GlobalTheory.DatumInverseCharacter
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {r g n : ℕ}
namespace GlobalTheory.Dict.MarkMove
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Geo.Tor.Level H) (Xo : Moduli Dw l) (c : Coeff l) (n : ℕ) (d : DeltaDat Xo c n) [Algebra d.c₂.F ℂ], d.IsLev → ∀ (ph : (Fin n → LaJ Xo c d) → c.F) (ψ : (LaI Xo c d ≃ₗ[𝓞 E] LaI Xo c d) →* c.Fˣ) (x₀ : Fin n → LaJ Xo c d), d.PhiPin ph ψ x₀ → ∀ (r g : ℕ) (X : Data E r) (bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ) (idx : Fin g ≃ X.Ψ × Fin r) , IsSympl X bas → Even n → r = Dw.p + Dw.q → r ≤ n → ∀ L : Lt E r, SelfD X L → ∀ mk mk₂ mk₃ : Dw.La →ₗ[𝓞 E] (Fin r → E), IsMark l L mk → IsMark d.l₂ L mk₂ → IsMark d.l₂ L mk₃ → MarkOver l d.l₂ L mk mk₂ → MarkOver l d.l₂ L mk mk₃ → ∃ t : ℂ, ‖t‖ = 1 ∧ ∀ (x0 : Fin n → Dw.La) (v : TF n g), IsVac X bas (H.w0 : E) (tens (stdL E n) L) v → ∀ Λ ∈ Vset E n d.l₂.M, ∀ N : ℕ, NOK Λ N d.l₂.M → ∀ Y Y' : (Fin n → LevQ Dw d.l₂) → Matrix (Fin n) (Fin r) E, IsRoots d.l₂ L mk₂ N Y → IsRoots d.l₂ L mk₃ N Y' → gphi X bas (H.w0 : E) Λ L v (fun q => algebraMap d.c₂.F ℂ (d.w x0 q)) Y = t • gphi X bas (H.w0 : E) Λ L v (fun q => algebraMap d.c₂.F ℂ (d.w x0 q)) Y' := by
  intro E _ _ _ H Dw l Xo c n d _ hlev ph ψ x₀ hpin r g X bas idx hs hn _ _ L hL mk mk₂ mk₃ hm hm₂ hm₃ o₂ o₃
  obtain ⟨hd, hM, -, hb, -⟩ := hlev
  obtain ⟨f, hf1, hf2⟩ := exists_comp d.l₂ hm₂ hm₃
  obtain ⟨f', hf1', hf2'⟩ := exists_comp d.l₂ hm₃ hm₂
  obtain ⟨kI, σ, hσ, hw⟩ := datum_move d hM hb ph ψ x₀ hpin f f'
    (fun a => ⟨comp_inv d.l₂ hm₂ hf1 hf2 hf1' hf2' a, comp_inv d.l₂ hm₃ hf1' hf2' hf1 hf2 a⟩)
    (comp_base hd hm o₂ o₃ hf2)
  have hM0 : (d.l₂.M : E) ≠ 0 := by have := d.l₂.three_le; exact_mod_cast (by omega : d.l₂.M ≠ 0)
  refine ⟨algebraMap d.c₂.F ℂ (d.eF (((ψ kI)⁻¹ : c.Fˣ) : c.F)), ?_, ?_⟩
  · haveI := finite_half d hb
    haveI : Finite (LaI Xo c d ≃ₗ[𝓞 E] LaI Xo c d) := Finite.of_injective _ DFunLike.coe_injective
    obtain ⟨m, hm0, hm1⟩ := isOfFinOrder_iff_pow_eq_one.1 (isOfFinOrder_of_finite kI)
    refine Complex.norm_eq_one_of_pow_eq_one (n := m) ?_ hm0.ne'
    rw [← map_pow, ← map_pow, ← Units.val_pow_eq_pow_val, inv_pow, ← map_pow, hm1, map_one, inv_one,
      Units.val_one, map_one, map_one]
  intro x0 v hv Λ hΛ N hN Y Y' hY hY'
  have hwi : IsIntegral ℤ (H.w0 : E) := H.w0.2
  have hwt : (H.w0 : E) + cc (H.w0 : E) = 1 := by
    have := congrArg (fun x : 𝓞 E => (x : E)) (cmHostUnit_add_conj_eq_one H)
    rw [cc, ← H.bar_eq]
    simpa using this
  obtain ⟨⟨v₀, hv₀⟩, -, hp, -⟩ := TensVac.vacua E r X g bas idx n hs hn _ hwi hwt L hL _ Λ hΛ
  have hYY : ∀ q, heisG X bas (Y q) v₀ = heisG X bas (Y' fun b => σ (q b)) v₀ := fun q => by
    have hrow : ∀ b, ∃ u, Y q b = Y' (fun b => σ (q b)) b + (u + u) ∧
        (u ∈ L ∧ ∃ j : ℕ, ∃ u' ∈ L, d.l₂.M ^ j • u = N • u') ∧
        ∃ k : ℤ, EF X (Y' (fun b => σ (q b)) b) u = k := fun b => by
      obtain ⟨⟨a, ha, e, h⟩, hj⟩ := hY q b
      obtain ⟨⟨a', ha', e', h'⟩, hj'⟩ := hY' (fun b => σ (q b)) b
      have hfa : f a ∈ (Mfr d.l₂ • ⊤ : Submodule (𝓞 E) Dw.La) := by
        simpa using add_mem (hf1 a) ha
      rw [← e, hσ, Submodule.Quotient.eq] at e'
      obtain ⟨z, hz⟩ := modN_of_both d.l₂ (sub_mem ha' hfa) e'
      obtain ⟨u, hu, e2⟩ := hf2 a ha
      have hdiff : Y q b - Y' (fun b => σ (q b)) b ∈ L := by
        have h3 := add_mem (sub_mem h h') (sub_mem hu (hm₃.mem z))
        convert h3 using 1
        rw [e2, eq_add_of_sub_eq' hz, map_add, map_nsmul, ← Nat.cast_smul_eq_nsmul E,
          ← Nat.cast_smul_eq_nsmul E, smul_add, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hM0,
          one_smul, one_smul]
        abel
      obtain ⟨u₁, hu₁, e3, hj₁⟩ := row_half d.l₂ hN.2.1 hdiff hj hj'
      exact ⟨u₁, e3, ⟨Submodule.smul_le_right hu₁, hj₁⟩,
        EF_int d.l₂ hL (fun t ht => root_mem d.l₂ hm₃ ha' h' ht) hu₁⟩
    choose u hu1 hu2 hu3 using hrow
    have e : Y q = Y' (fun b => σ (q b)) + (Matrix.of u + Matrix.of u) := by
      funext b; exact hu1 b
    rw [e]
    exact heis_eq idx hs hn hwi hwt hL hΛ hv₀ (mem_tens hΛ hN hu2) hu3
  unfold gphi
  rw [hp v hv.1 v₀ hv₀, smul_finsum, ← finsum_comp_equiv (Equiv.piCongrRight (fun _ : Fin n => σ.symm))]
  refine finsum_congr fun q => ?_
  change algebraMap d.c₂.F ℂ (d.w x0 (fun b => σ.symm (q b))) • heisG X bas (Y fun b => σ.symm (q b)) _ = _
  rw [hw, map_mul, mul_smul, TensVac.heisG_smul, TensVac.heisG_smul, hYY]
  simp only [Equiv.apply_symm_apply]
end GlobalTheory.Dict.MarkMove

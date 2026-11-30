-- Prove2me | solution 1 for GlobalTheory.Dict.ThetaEig.exists_span_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T07:44:11.920774+00:00
-- url     : https://prove2.me/submissions/26f71d09-b246-47df-936d-3d5a05990953

import Mathlib
import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsStabForm
import Definitions.hex_b3.hex_89.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_FlatMemLatIffStdLat
import Definitions.hex_69.hex_20.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_IsotropicCoefficientSplitting
import Definitions.hex_57.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HermitianFormAtFrameLaws
import Definitions.hex_f4.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FockHxDifferentiable
import Definitions.hex_b0.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelOneThetaEqSmulOfSelfDualLattice
import Definitions.hex_97.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeSelfDualSemicharacterIndex
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
import Definitions.hex_58.hex_82.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_AdditionLevelTwoMul
import Definitions.hex_f3.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ThetaIdealLatticeEqSumLevelTranslates
import Theorems.hex_f8.hex_2e.Thm_GlobalTheory_Dict_ThetaEig_mem_of_eigen_mem
import Theorems.hex_68.hex_5c.Thm_GlobalTheory_Dict_ThetaEig_thetaSignExpEF_add_selfDual_lattice
import Theorems.hex_d8.hex_10.Thm_GlobalTheory_Dict_ThetaEig_EF_zero_left
import Theorems.hex_ce.hex_0a.Thm_GlobalTheory_Dict_ThetaEig_EF_zero_right
import Theorems.hex_58.hex_77.Thm_GlobalTheory_Dict_ThetaEig_EF_int_of_mem
import Theorems.hex_af.hex_b3.Thm_GlobalTheory_Dict_ThetaEig_mem_of_EF_int
import Theorems.hex_87.hex_57.Thm_GlobalTheory_Dict_ThetaEig_pv_zero
import Theorems.hex_66.hex_a6.Thm_GlobalTheory_Dict_ThetaEig_fockL_fockL
import Theorems.hex_f4.hex_46.Thm_GlobalTheory_Dict_ThetaOne_exists_eq_smul_of_isTheta1
import Theorems.hex_18.hex_62.Thm_GlobalTheory_Dict_fock_laws
import Theorems.hex_92.hex_9d.Thm_GlobalTheory_IsLatticeEmb_extend_apply
import Theorems.hex_7f.hex_10.Thm_GlobalTheory_SW_Lev_EF_add_left
import Theorems.hex_0e.hex_f3.Thm_GlobalTheory_SW_Lev_EF_add_right
import Theorems.hex_05.hex_a6.Thm_GlobalTheory_SW_TensLat_EF_eq_bilin
import Theorems.hex_1a.hex_c2.Thm_GlobalTheory_SW_TensLat_EF_swap
import Theorems.hex_31.hex_92.Thm_GlobalTheory_SkewModel_hypForm_apply
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
import Theorems.hex_68.hex_b2.Thm_P2M_ReciprocityTheory_ChartRestriction_G_FD_HermitianPairingAlgebra_smul_mem__5cba0dccb7e4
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
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_76.Thm_ReciprocityTheory_ChartRestriction_G_I2_IsU_eq_zero_iff
import Theorems.hex_b4.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_I2_actE_apply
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
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply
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
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.ThetaEig
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g : ℕ} {X : Data E r}
variable (X) (bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ) (idx : Fin g ≃ X.Ψ × Fin r) (x : Frame X.Ψ r)
variable {X bas idx x}
namespace GlobalTheory.Dict.ThetaEig
theorem _root_.solution (hs : IsSympl X bas) (hd : x ∈ X.dom) {w : E} (hw : IsIntegral ℤ w)
    (hw1 : w + cc w = 1) {L : Lt E r} (hL : SelfD X L) {𝔐 : Ideal (𝓞 E)} {M : ℕ} (hM : M ≠ 0)
    (h𝔐 : 𝔐 * conjI 𝔐 = Ideal.span {(M : 𝓞 E)}) {θ : (Fin g → ℂ) → ℂ} (hθ : IsTheta1 X bas idx w x L θ)
    (h0 : θ ≠ 0) : ∃ Y : Set (Fin r → E), Y.Finite ∧ (∀ y ∈ Y, (M : E) • y ∈ 𝔐 • L) ∧
      ∀ f, IsTheta1 X bas idx w x (𝔐 • L) f →
        f ∈ Submodule.span ℂ ((fun y => fock X bas idx x 1 (pv X idx x y) θ) '' Y) := by
  let N : AddSubgroup L := (𝔐 • L).toAddSubgroup.comap L.subtype.toAddMonoidHom
  have hN : ∀ u : L, u ∈ N ↔ (u : Fin r → E) ∈ 𝔐 • L := fun _ => Iff.rfl
  haveI : Finite (L ⧸ N) := by
    haveI : Module.Finite (𝓞 E) L := .of_fg hL.1
    haveI : Module.Finite ℤ L := Module.Finite.trans (𝓞 E) L
    haveI : AddGroup.FG L := Module.Finite.iff_addGroup_fg.1 inferInstance
    refine AddCommGroup.finite_of_fg_isAddTorsion _ fun q => ?_
    obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective q
    refine isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨M, Nat.pos_of_ne_zero hM, ?_⟩
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, hN]
    have : (M : 𝓞 E) ∈ 𝔐 := Ideal.mul_le_left (h𝔐 ▸ Ideal.mem_span_singleton_self (M : 𝓞 E))
    simpa [Nat.cast_smul_eq_nsmul] using Submodule.smul_mem_smul this u.2
  let e : (Fin r → E) → (Fin r → E) → ℂ := fun y u => cexp (2 * Real.pi * I * ((EF X y u : ℚ) : ℂ))
  have he1 : ∀ y u, e y u = 1 ↔ ∃ k : ℤ, EF X y u = k := by
    intro y u
    rw [Complex.exp_eq_one_iff]
    refine exists_congr fun k => ?_
    rw [mul_comm, mul_left_inj' Complex.two_pi_I_ne_zero]
    exact_mod_cast Iff.rfl
  have hel : ∀ y y' u, e (y + y') u = e y u * e y' u := by
    intro y y' u
    simp only [e, Lev.EF_add_left, Rat.cast_add, mul_add, Complex.exp_add]
  have her : ∀ y u u', e y (u + u') = e y u * e y u' := by
    intro y u u'
    simp only [e, Lev.EF_add_right, Rat.cast_add, mul_add, Complex.exp_add]
  have hen : ∀ y u, e (-y) u = e y (-u) := by
    intro y u
    simp only [e, TensLat.EF_eq_bilin, map_neg, LinearMap.neg_apply]
  let H : AddSubgroup (AddChar (L ⧸ N) ℂ) :=
    { carrier := {ψ | ∃ y : Fin r → E, (M : E) • y ∈ 𝔐 • L ∧ ∀ u : L, ψ (u : L ⧸ N) = e y u}
      zero_mem' := ⟨0, by simp, fun u => by simp [e, EF_zero_left]⟩
      add_mem' := by
        rintro ψ ψ' ⟨y, hy, h⟩ ⟨y', hy', h'⟩
        exact ⟨y + y', by rw [smul_add]; exact add_mem hy hy', fun u => by
          rw [AddChar.add_apply, h, h', hel]⟩
      neg_mem' := by
        rintro ψ ⟨y, hy, h⟩
        exact ⟨-y, by rw [smul_neg]; exact neg_mem hy, fun u => by
          rw [AddChar.neg_apply, ← QuotientAddGroup.mk_neg, h, hen]; rfl⟩ }
  have hH : ∀ q ≠ 0, ∃ ψ ∈ H, ψ q ≠ 1 := by
    intro q hq
    obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective q
    by_contra hcon
    push Not at hcon
    refine hq ((QuotientAddGroup.eq_zero_iff _).2 (mem_of_EF_int hL hM h𝔐 fun y hy => ?_))
    let χ : L →+ Additive ℂ :=
      { toFun := fun u => Additive.ofMul (e y u)
        map_zero' := by simp [e, EF_zero_right]
        map_add' := fun a b => by rw [Submodule.coe_add, her, ofMul_mul] }
    have hχ : N ≤ χ.ker := fun a ha =>
      congrArg Additive.ofMul ((he1 y a).2 (EF_int_of_mem hL hM h𝔐 hy ha))
    exact (he1 y u).1
      (hcon (AddChar.toAddMonoidHomEquiv.symm (QuotientAddGroup.lift N χ hχ)) ⟨y, hy, fun _ => rfl⟩)
  choose yy hyy hyy' using fun ψ : H => ψ.2
  refine ⟨Set.range yy, Set.finite_range _, by rintro _ ⟨ψ, rfl⟩; exact hyy ψ, fun f hf => ?_⟩
  let U : Submodule ℂ ((Fin g → ℂ) → ℂ) :=
    { carrier := {f | Differentiable ℂ f}
      zero_mem' := differentiable_const 0
      add_mem' := fun h h' => h.add h'
      smul_mem' := fun c _ h => h.const_smul c }
  have hdiff := fun f => (fock_laws E r X g bas idx 0 hs Even.zero x hd 1 f).2.2.2.1
  refine mem_of_eigen_mem N (fun u : L => eps1 X w u • fockL X bas idx x (pv X idx x u)) (fun u v f => ?_) H hH
    f (fun u hu => hf.2 u hu) U _ (fun u => U.smul_mem _ (hdiff f hf.1 _)) fun ψ hψ h hU hh => ?_
  · obtain ⟨k, hk⟩ := (hL.2 u).1 u.2 v v.2
    simp only [LinearMap.smul_apply, map_smul, fockL_fockL hs hd, smul_smul, Submodule.coe_add,
      thetaSignExpEF_add_selfDual_lattice hL hw hw1 u.2 v.2]
    congr 1
    ring
  · set y := yy ⟨ψ, hψ⟩
    have h1 : IsTheta1 X bas idx w x L (fockL X bas idx x (pv X idx x (-y)) h) := by
      refine ⟨hdiff h hU _, fun u hu => ?_⟩
      have h2 := congrArg (fockL X bas idx x (pv X idx x (-y))) (hh ⟨u, hu⟩)
      rw [hyy' ⟨ψ, hψ⟩, LinearMap.smul_apply, map_smul, map_smul, fockL_fockL hs hd, add_comm] at h2
      change eps1 X w u • fockL X bas idx x (pv X idx x u) _ = _
      refine smul_right_injective _ (show e y u ≠ 0 from Complex.exp_ne_zero _) ?_
      simp only []
      rw [← h2, fockL_fockL hs hd, smul_comm (e y u), smul_smul (e y u), ← Complex.exp_add]
      have e1 : EF X u (-y) = -EF X y u * -1 := by
        rw [← TensLat.EF_swap]; simp only [TensLat.EF_eq_bilin, map_neg, mul_neg, _root_.mul_one]
      have e2 : EF X (-y) u = -EF X y u := by simp only [TensLat.EF_eq_bilin, map_neg, LinearMap.neg_apply]
      rw [e1, e2]
      congr 3
      push_cast
      ring
    obtain ⟨a, ha⟩ := ThetaOne.exists_eq_smul_of_isTheta1 E r X g bas idx 0 hs Even.zero w hw hw1 L hL x hd
      _ θ h1 hθ h0
    have h3 := congrArg (fockL X bas idx x (pv X idx x y)) ha
    have h4 : EF X y (-y) = 0 := by
      have := TensLat.EF_swap X y y
      simp only [TensLat.EF_eq_bilin, map_neg] at this ⊢
      linarith
    have h5 : fockL X bas idx x 0 h = h := (fock_laws E r X g bas idx 0 hs Even.zero x hd 1 h).2.1
    rw [fockL_fockL hs hd, h4, add_neg_cancel, pv_zero, h5, map_smul] at h3
    simp only [Rat.cast_zero, mul_zero, neg_zero, Complex.exp_zero, one_smul] at h3
    rw [h3]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨y, ⟨_, rfl⟩, rfl⟩)
end GlobalTheory.Dict.ThetaEig

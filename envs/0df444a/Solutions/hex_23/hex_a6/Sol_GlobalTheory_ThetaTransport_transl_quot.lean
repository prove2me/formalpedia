-- Prove2me | solution 1 for GlobalTheory.ThetaTransport.transl_quot
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:08:39.965267+00:00
-- url     : https://prove2.me/submissions/c3cb123c-7a5f-4500-b8f7-1a9765306d66

import Mathlib
import Definitions.hex_b2.hex_42.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckePointLawsOfTransport
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsThetaTraceMulTIff
import Definitions.hex_98.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSubgroupOfFinite
import Definitions.hex_cd.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsGenOfInvariant
import Definitions.hex_ce.hex_58.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsFiniteSurjectiveOfPoints
import Definitions.hex_23.hex_f1.Def_Formalism_LocalToGlobal_ProjectiveLattices_LocFrLoc
import Definitions.hex_6f.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsRigIsoOfBaseChange
import Definitions.hex_d4.hex_36.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeIsogenyThetaGeneratorTransport
import Definitions.hex_3a.hex_79.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CubicalOfNormalised
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Theorems.hex_7f.hex_2a.Thm_GlobalTheory_CechPic_cls_linComb
import Theorems.hex_a4.hex_38.Thm_GlobalTheory_IsoDescent_lbIso_of_invariant
import Theorems.hex_89.hex_d7.Thm_GlobalTheory_ThetaTrace_mem_transKer
import Theorems.hex_a5.hex_1c.Thm_GlobalTheory_ThetaTrace_mem_transKer_mulT
import Theorems.hex_b3.hex_cd.Thm_GlobalTheory_ThetaTransport_descends_ker
import Theorems.hex_69.hex_8f.Thm_GlobalTheory_ThetaTransport_exists_transl_const
import Theorems.hex_04.hex_fd.Thm_GlobalTheory_ThetaTransport_isLinHom_mulT
import Theorems.hex_93.hex_90.Thm_GlobalTheory_ThetaTransport_mulT_props
import Theorems.hex_2c.hex_ca.Thm_P2M_ReciprocityTheory_ChartRestriction_G_DVR_prod_sum__19c72914c5cb
import Theorems.hex_ac.hex_9c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_invGen_isGen
import Theorems.hex_e6.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_DVR_mulGen_isGen
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_ef.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_gen
import Theorems.hex_d9.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gen_chartPull
import Theorems.hex_2a.hex_eb.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_lift_transl
import Theorems.hex_6f.hex_ff.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_translPt_eq
import Theorems.hex_1e.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_inv
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull
import Theorems.hex_7e.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_linComb
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false

section
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ThetaTrace
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
section General
variable {S : Scheme.{0}} (A : Over S) [GrpObj A]
section Kernel
variable {A} {T : Over S}
end Kernel
end General
end GlobalTheory.ThetaTrace
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR Formalism.L2.Pj
open GlobalTheory.IndefiniteRowSideFullHecke.FibrePushforwardExistenceTori GlobalTheory.HeckeFrCompare GlobalTheory.ThetaTrace
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ThetaTransport
open GlobalTheory.CechPic GlobalTheory.HeckePoint GlobalTheory.HeckeCompare GlobalTheory.HeckePointLaw
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Geo.Tor.Level H}
  {Xo : Moduli Dw l}
variable {Ω : Type} [Field Ω] [IsAlgClosed Ω] {x x' : Sp Ω ⟶ Xo.X} {Ψ : Gx x ⟶ Gx x'} {p : ℕ}
theorem solution (hp : 1 ≤ p)
    {g : LB.Gen (LB.LinComb Xo.univ.t.PP.L (K := Fin 2) ![Ψ ≫ (snd (Over.mk x') Xo.univ.t.G).left,
      (mulT Xo.univ.t.G (Over.mk x) p).left ≫ (snd (Over.mk x) Xo.univ.t.G).left] ![1, -1])} (hg : g.IsGen)
    {c : Over.mk x ⟶ Xo.univ.t.G} (hc : c ∈ transKer _ Ψ) (z : Gx x) {J} (hJ : Good Xo.univ.t.PP.L z J)
    (v : (Over.mk x ⟶ Xo.univ.t.G) → ((Gx x).presheaf.stalk z)ˣ)
    (hv : ∀ b, v b = val g (translT Xo.univ.t.G b).left z J) :
    (∀ a, a ^ p = 1 → ∃ u, ∀ b, v (a * b * c) * (v (a * b))⁻¹ = u * (v (b * c) * (v b)⁻¹)) ∧
    ∀ b, (∀ a, a ^ p = 1 → v (a * b * c) * (v (a * b))⁻¹ = v (b * c) * (v b)⁻¹) → c ^ p = 1 := by
  have hU := Xo.univ.t.PP.isLB
  let φ : Fin 2 → (Gx x ⟶ Xo.univ.t.G.left) := ![(translPt _ (c ^ p)).left, (snd (Over.mk x) Xo.univ.t.G).left]
  let m : Gx x ⟶ Gx x := (mulT Xo.univ.t.G (Over.mk x) p).left
  have e : (translT _ c).left ≫ m ≫ (snd (Over.mk x) Xo.univ.t.G).left = m ≫ (translPt _ (c ^ p)).left := by
    rw [← Over.comp_left, ← Over.comp_left, ← Over.comp_left, mulT, lift_snd, MonObj.comp_pow, translT, lift_snd,
      translPt_eq, translPt_eq, MonObj.comp_mul, lift_fst_assoc, lift_snd, mul_pow, MonObj.comp_pow]
  obtain ⟨D, hD, vD⟩ := exists_gen hU (φ' := fun k => m ≫ φ k) (ε' := fun k => -(![1, -1] : Fin 2 → ℤ) k)
    (fun V _ h => by
      refine (prod_sum₂ (K := Fin 2) (K' := Fin 2) (U := V) _ (Fin.prod_univ_two _) (Fin.prod_univ_two _)).trans ?_
      rw [Fin.prod_univ_two]
      simp only [Sum.elim_inl, Sum.elim_inr, Matrix.cons_val, φ, reassoc_of% (mem_transKer.1 hc), ← e]
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_zpow, m]
      module)
    (LB.mulGen _ _ _ _ _ (LB.pullGen _ _ _ g (translT _ c).left) (LB.invGen _ _ _ g))
    (mulGen_isGen _ _ _ _ _ _ _ (pullGen_isGen _ _ _ _ hg _) (invGen_isGen _ _ _ _ hg))
  have tt : ∀ a b : Over.mk x ⟶ Xo.univ.t.G, (translT _ a).left ≫ (translT _ b).left = (translT _ (b * a)).left :=
    fun a b => by rw [translT_mul, Over.comp_left]
  have vD' : ∀ b, val D (translT _ b).left z J = v (b * c) * (v b)⁻¹ := fun b => by
    rw [vD _ _ z J hJ, val_mul hJ, val_pull hJ, val_inv, tt, hv, hv, mul_comm b]
  have hk : ∀ a : transKer Xo.univ.t.G m, ∀ i, (translT _ a.1).left ≫ m ≫ φ i = m ≫ φ i := fun a i =>
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) a.2)
  choose κ hκ using fun a => exists_transl_const hD (hk a)
  have hκ' : ∀ (a : transKer Xo.univ.t.G m) b, (v (a * b * c) * (v (a * b))⁻¹ * (v (b * c) * (v b)⁻¹)⁻¹).val =
      gs (fst (Over.mk x) Xo.univ.t.G).left z ⊤ (κ a) := fun a b => by
    have := hκ a _ (translT _ b).left z J hJ
    rwa [tt, vD', vD', ← Over.comp_left, translT, lift_fst] at this
  refine ⟨fun a ha => ⟨_, fun b => mul_inv_eq_iff_eq_mul.1 (Units.ext
    ((hκ' ⟨a, (mem_transKer_mulT p a).2 ha⟩ b).trans (hκ' ⟨a, (mem_transKer_mulT p a).2 ha⟩ 1).symm))⟩, fun b hb => ?_⟩
  have k₁ : ∀ a, κ a = 1 := fun a => by
    have := hκ' a b
    rw [hb _ ((mem_transKer_mulT p _).1 a.2), mul_inv_cancel, gs_eq _ _ ⊤ trivial] at this
    obtain ⟨t, ht⟩ := (Scheme.ΓSpecIso (CommRingCat.of Ω)).commRingCatIsoToRingEquiv.symm.surjective (κ a)
    let ρ := (((Gx x).presheaf.germ ⊤ z trivial).hom.comp (fst (Over.mk x) Xo.univ.t.G).left.appTop.hom).comp
      (Scheme.ΓSpecIso (CommRingCat.of Ω)).commRingCatIsoToRingEquiv.symm.toRingHom
    have h₁ : t = 1 := ρ.injective (by rw [map_one]; rw [← ht] at this; exact this.symm)
    rw [← ht, h₁, map_one]
  obtain ⟨i₁, i₂, i₃⟩ := mulT_props x hp
  have hiso := IsoDescent.lbIso_of_invariant hU hU (K := PEmpty) PEmpty.elim PEmpty.elim φ _ m
    (fun a : transKer Xo.univ.t.G m => (translT _ a.1).left) (fun a => a.2)
    (descends_ker (isLinHom_mulT x p)) _ (pullGen_isGen _ _ _ _ (AbLaw.Cube.oneGen_isGen (Y := Gx x)) m) D hD
    (fun a y I I' hI hI' => by
      rw [val_pull hI, val_pull hI, val_one, val_one]
      have := hκ a _ (𝟙 _) y I' hI'
      rw [k₁, gs_eq _ _ ⊤ trivial, map_one, map_one, Category.id_comp] at this
      rw [mul_inv_eq_one.1 (Units.ext this)])
  have h₀ := (cls_eq_iff (LB.isLB_linComb hU _ _) (LB.isLB_linComb hU _ _)).2 hiso
  rw [cls_linComb hU, cls_linComb hU, Fintype.sum_empty, eq_comm] at h₀
  simp only [neg_zsmul, Finset.sum_neg_distrib, neg_eq_zero] at h₀
  obtain ⟨t, ht⟩ := (cls_eq_zero_iff (LB.isLB_linComb hU φ ![1, -1])).1 (by rw [cls_linComb hU, h₀])
  exact Xo.univ.ktriv Ω x (c ^ p) fun q => ⟨⊤, trivial, gen_chartPull (Geo.Tor.chartPullPull _ _ _ rfl) t ht⟩

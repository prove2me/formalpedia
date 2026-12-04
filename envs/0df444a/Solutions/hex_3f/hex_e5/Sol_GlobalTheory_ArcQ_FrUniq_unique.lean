-- Prove2me | solution 1 for GlobalTheory.ArcQ.FrUniq.unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T23:13:33.024691+00:00
-- url     : https://prove2.me/submissions/2e86b3f9-fc59-4669-a6e4-69870a4c64f3

import Mathlib
import Definitions.hex_b4.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFramedPointChangedByLetters
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_ef.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsoEqOfMapsAlongSection
import Definitions.hex_70.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueConstantTangentVectorsAlongArcStatement
import Definitions.hex_70.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueThetaOfStatement
import Definitions.hex_b0.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsPChartOfFramedPoint
import Definitions.hex_94.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ModelChartLiftCoordsGeneratorIndep
import Definitions.hex_d7.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ArcFramedPointUniqueAndBaseChange
import Theorems.hex_be.hex_76.Thm_GlobalTheory_ArcQ_FrUniq_tie_iff
import Theorems.hex_fe.hex_9f.Thm_GlobalTheory_ArcQ_FrUniq_tie_unique
import Theorems.hex_85.hex_37.Thm_GlobalTheory_ArcQ_FrUniq_tie_pull
import Theorems.hex_b1.hex_df.Thm_GlobalTheory_ArcQ_FrUniq_mono_m
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_82.hex_c7.Thm_GlobalTheory_ConstTan_fst_dualMapR
import Theorems.hex_cc.hex_d6.Thm_GlobalTheory_ConstTan_fst_jet
import Theorems.hex_65.hex_c6.Thm_GlobalTheory_ConstTan_snd_dualMapR
import Theorems.hex_a2.hex_36.Thm_GlobalTheory_ConstTan_snd_jet
import Theorems.hex_62.hex_b0.Thm_GlobalTheory_Conv_coe_expandConv
import Theorems.hex_8f.hex_6f.Thm_GlobalTheory_Conv_coe_expandConvLaurent
import Theorems.hex_23.hex_c0.Thm_GlobalTheory_Conv_evLoc_algebraMap
import Theorems.hex_0f.hex_09.Thm_GlobalTheory_Conv_expandConv_u
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_99.hex_58.Thm_GlobalTheory_Reg_LiftUnique_exists_over_id
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.ConstTan.fst_dualMapR
attribute [local simp] GlobalTheory.ConstTan.fst_jet
attribute [local simp] GlobalTheory.ConstTan.snd_dualMapR
attribute [local simp] GlobalTheory.ConstTan.snd_jet
attribute [local simp] GlobalTheory.Conv.coe_expandConv
attribute [local simp] GlobalTheory.Conv.coe_expandConvLaurent
attribute [local simp] GlobalTheory.Conv.evLoc_algebraMap
attribute [local simp] GlobalTheory.Conv.expandConv_u
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.ArcQ GlobalTheory.ArcQ.FrUniq
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
open GlobalTheory.Reg.ChartInhab GlobalTheory.Reg.LiftUnique
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l}
variable {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β} {A : Type} [CommRing A] [IsDomain A]
  {b : O →+* A} {a : ArcIn Dw l β A b} {χ : Sp (PowerSeries A) ⟶ Y.X}
namespace GlobalTheory.ArcQ.FrUniq
theorem _root_.solution (W : Wit Y a χ) (e : ∀ τ : E →+* ℂ, Fin (Dw.mult τ) → Out.GtPt a.D₀ (epsR A)) (th : a.D₀.P.L.Sec)
    (hG : Out.GlobalFnsSt) (hv : ∀ τ k v v', LieImg W (e τ k) v → LieImg W (e τ k) v' → v = v')
    (hθ : ∀ θ θ', ThetaOf W th θ → ThetaOf W th θ' → θ = θ')
    {S : Type} [CommRing S] [Algebra c.F S] (io : PowerSeries A →+* S) (y y' : FrPt Xo c S) (hj : Mono Y.j)
    (h : IsArcFr W e th io y) (h' : IsArcFr W e th io y') : y' = y := by
  obtain ⟨x, xo, u, t1, t2, t3, s, t4⟩ := y
  obtain ⟨x', xo', u', t1', t2', t3', s', t4'⟩ := y'
  obtain ⟨z, G, m1, m2, φ, zj, zx, φb, φ1, φ2, hu, θ, w1, w2, σ, s1, θ2, hth, hT⟩ := h
  obtain ⟨z', G', m1', m2', φ', zj', zx', φb', φ1', φ2', hu', θ', w1', w2', σ', s1', θ2', hth', hT'⟩ := h'
  dsimp only at *
  obtain rfl : z = z' := (cancel_mono Y.j).1 (zj.trans zj'.symm)
  obtain rfl : x = x' := zx.symm.trans zx'
  obtain rfl : θ = θ' := hθ _ _ hth hth'
  have := mono_m hj
  obtain rfl : u = u' := by
    funext τ k
    obtain ⟨v, p, h1, h2, h3, -⟩ := hu τ k
    obtain ⟨v', p', h1', h2', h3', -⟩ := hu' τ k
    obtain rfl : v = v' := hv τ k _ _ h1 h1'
    have : p ≫ φ = p' ≫ φ' := by
      rw [← cancel_mono Y.m.φ, Category.assoc, Category.assoc, φ2, φ2', ← Category.assoc, ← Category.assoc, h3, h3']
    rw [← h2, ← h2', ← φ1, ← φ1', ← Category.assoc, ← Category.assoc, this]
  have T := (tie_iff m1 m2 θ s).1 ⟨w1, w2, σ, s1, θ2, hT⟩
  have T' := (tie_iff m1' m2' θ s').1 ⟨w1', w2', σ', s1', θ2', hT'⟩
  obtain ⟨n, e₁⟩ := exists_over_id (Category.id_comp x).symm m1 m1'
  have nb : n.φ ≫ G.G.hom = G'.G.hom := n.cart.1.w.trans (Category.comp_id _)
  have e₀ : φ' = n.φ ≫ φ := by
    apply Y.m0.toSABMap.cart.1.hom_ext
    · rw [Category.assoc]
      exact φ1'.trans (e₁.trans (congrArg _ φ1.symm))
    · rw [Category.assoc, φb, φb', ← Category.assoc, nb]
  have e₂ : m2'.φ = n.φ ≫ m2.φ := by
    apply W.m.cart.1.hom_ext
    · rw [Category.assoc]
      exact φ2'.symm.trans (by rw [e₀, Category.assoc]; exact congrArg _ φ2)
    · rw [Category.assoc, m2.cart.1.w, m2'.cart.1.w, ← Category.assoc, nb]
  have T'' := tie_pull m1 m2 θ s n m1' m2' (Category.id_comp x).symm (Category.id_comp _).symm e₁ e₂ s (𝟙 _)
    (Category.id_comp _) ((Category.id_comp _).trans (Category.comp_id _).symm)
    (fun Z r z j _ => by rw [Category.comp_id]) T
  obtain rfl : s = s' := tie_unique m1' m2' θ hG T'' T'
  rfl
end GlobalTheory.ArcQ.FrUniq

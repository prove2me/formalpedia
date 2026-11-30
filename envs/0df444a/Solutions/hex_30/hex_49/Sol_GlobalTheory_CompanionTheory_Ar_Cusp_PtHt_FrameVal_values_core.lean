-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.PtHt.FrameVal.values_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T15:29:40.80203+00:00
-- url     : https://prove2.me/submissions/b50f65dd-a68a-42d6-8417-1608d092db9e

import Mathlib
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_f4.hex_39.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocRatio
import Definitions.hex_da.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsValues
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModel
import Definitions.hex_d4.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelPullbackEquivalence
import Definitions.hex_b4.hex_34.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelFiniteBaseChangeStatement
import Definitions.hex_9c.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptAwayFromPrimesStatement
import Definitions.hex_31.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValuesOfFrame
import Theorems.hex_ad.hex_5f.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_PtHt_FrameVal_iSupIndep_eigSp
import Theorems.hex_2a.hex_3a.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_PtHt_FrameVal_values_basis
import Theorems.hex_91.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_PtHt_FrameVal_exists_model_of_eq
import Theorems.hex_eb.hex_85.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_PtHt_FrameVal_stalk_model
import Theorems.hex_4b.hex_c2.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_PtHt_FrameVal_value_end
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_65.hex_e0.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_unique
import Theorems.hex_d2.hex_b9.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_Extends_unique
import Theorems.hex_96.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_ValAt_unique
import Theorems.hex_b9.hex_c0.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_mem_lat_iff
import Theorems.hex_c1.hex_15.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_valAt_iff
import Theorems.hex_07.hex_c2.Thm_GlobalTheory_CompanionTheory_Ar_LiePull_lieModel_pullback
import Theorems.hex_8a.hex_bc.Thm_GlobalTheory_CompanionTheory_Ar_LieTangent_valAt_unique
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_c7.hex_93.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_unique
import Theorems.hex_65.hex_9f.Thm_GlobalTheory_CompanionTheory_Ar_iSupIndep_eigSp
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.PtHt
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.PtHt GlobalTheory.CompanionTheory.Ar.Cusp.PtHt.FrameVal
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Tor.Level H}
  {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β₀ : O →+* c.F} {Y : Model Xo c β₀} {S : Finset ℕ}
  {Ω : Type} [Field Ω] {K : Type} [Fintype K] {J : K → Type} {y : (Σ k, J k) → Ω}
namespace GlobalTheory.CompanionTheory.Ar.Cusp.PtHt.FrameVal
theorem _root_.solution (𝔐 : HodgeCpt Y S y) {L : Type} [Field L] (z : Sp L ⟶ 𝔐.X) (tK : SAB H (Sp L))
    (mp : SABMap tK 𝔐.t z) {V : Type} [AddCommGroup V] [Module L V] (MV : LieModel tK.G (𝟙 (Sp L)) V)
    (ρ : 𝓞 E →+* Module.End L V) (σ : CMType H ⊕ CMType H → (𝓞 E →+* L)) (hσ : Function.Injective σ)
    (hact : MV.IsActOf tK.act.act ρ) (hlab : 𝔐.LabVal z id σ)
    (hlat : 𝔐.M.lat ⟨centre z, 𝔐.all _⟩ = ⨆ s, 𝔐.dR s ⟨centre z, 𝔐.all _⟩)
    (lab : CMType H ⊕ CMType H) {m : ℕ} (s : Fin m → 𝔐.Li) (hfr : (𝔐.dR lab).IsFrameAt s ⟨centre z, 𝔐.all _⟩) :
    ∃ sL : Fin m → V, (∀ k, ∃ v : epsAt z ⟶ 𝔐.t.G, 𝔐.M.ValAt z (s k) v ∧ (MV.pt (sL k)).left ≫ mp.φ = v.left) ∧
      LinearIndependent L sL ∧ Submodule.span L (Set.range sL) = eigSp ρ (σ lab) := by
  classical
  haveI := 𝔐.t.semi.smooth
  haveI : Fintype (CMType H ⊕ CMType H) := Fintype.ofFinite _
  have hξ : IsCptGen 𝔐.ξ := 𝔐.tie.gen
  let q : Cpt 𝔐.ξ := ⟨centre z, 𝔐.all _⟩
  obtain ⟨M₁, hM₁⟩ := (LiePull.lieModel_pullback _ _ 𝔐.t.G tK.G z mp.φ mp.cart L (𝟙 _) V).2 MV
  obtain ⟨Mz, hMz⟩ := exists_model_of_eq (Category.id_comp z) M₁
  have hM : ∀ e, (MV.pt e).left ≫ mp.φ = (Mz.pt e).left := fun e => (hM₁ e).trans (hMz e).symm
  obtain ⟨T, iT, mT, M0, i, β, hext, hβ, hsi, hsβ, honto, hlift, hgen⟩ := stalk_model 𝔐.M hξ z (𝔐.all _) Mz
  have hilat : ∀ t, i t ∈ 𝔐.M.lat q := fun t => (𝔐.M.mem_lat_iff q _).2 ⟨_, hext t⟩
  have hinj : Function.Injective i := fun t t' e =>
    M0.inj ((hext t).unique (hξ.inj q) (by rw [e]; exact hext t'))
  have hemb : Function.Injective 𝔐.emb := fun a b e => hσ (RingHom.ext fun x => by
    have h2 := hlab b x
    have h1 := hlab a x
    simp only [id] at h1 h2
    rw [← e] at h2
    exact LieTangent.valAt_unique hξ h1 h2)
  have hVg := iSupIndep_eigSp 𝔐.ρ 𝔐.emb hemb
  have hW := iSupIndep_eigSp ρ σ hσ
  have hs_mem : ∀ k, s k ∈ 𝔐.dR lab q := fun k => by
    rw [show 𝔐.dR lab q = _ from hfr.2]
    exact Submodule.subset_span ⟨k, rfl⟩
  choose b hb using fun k => honto (s k) (hs_mem k).1
  have hdec : ∀ t, ∃ f : CMType H ⊕ CMType H → T, (∀ j, i (f j) ∈ eigSp 𝔐.ρ (𝔐.emb j)) ∧ t = ∑ j, f j := by
    intro t
    have h1 := hilat t
    rw [show 𝔐.M.lat q = _ from hlat] at h1
    obtain ⟨f, hf, e⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 h1
    rw [Finsupp.sum_fintype _ _ fun _ => rfl] at e
    choose g hg using fun j => honto (f j) (hf j).1
    refine ⟨g, fun j => ?_, hinj ?_⟩
    · rw [hg]
      exact (hf j).2
    · rw [map_sum, ← e]
      exact (Finset.sum_congr rfl fun j _ => hg j).symm
  have hβW : ∀ j t, i t ∈ eigSp 𝔐.ρ (𝔐.emb j) → β t ∈ eigSp ρ (σ j) := by
    intro j t ht
    refine (Submodule.mem_iInf _).2 fun a => ?_
    rw [LinearMap.mem_ker]
    obtain ⟨h1, u, hu1, hu2⟩ := hlab j a
    have he : 𝔐.ρ a (i t) = 𝔐.emb j a • i t := by
      have := (Submodule.mem_iInf _).1 ht a
      simpa [sub_eq_zero] using this
    have e1 : 𝔐.M.pt (i t) ≫ 𝔐.t.act.act a = 𝔐.M.pt (i (u • t)) := by
      refine (𝔐.act a (i t)).symm.trans (congrArg 𝔐.M.pt ?_)
      rw [he, hsi]
      exact congrArg (· • i t) hu1.symm
    haveI := 𝔐.t.act.hom a
    have e2 := value_end 𝔐.M hξ z (𝔐.all _) Mz M0 i β hext hβ (𝔐.t.act.act a) t (u • t) e1
    have e3 : ρ a (β t) = σ j a • β t := Mz.inj (Over.OverMorphism.ext (by
      rw [← hM, hact a (β t), Over.comp_left, Category.assoc, mp.act a, ← Category.assoc, hM, ← Over.comp_left, e2,
        hsβ]
      exact congrArg (fun x => (Mz.pt (x • β t)).left) hu2))
    simp [e3]
  obtain ⟨hli, hspan⟩ := values_basis (genMap 𝔐.ξ q) (hξ.inj q) (Scheme.stalkClosedPointTo z).hom i hsi β hsβ hlift hgen
    (fun j => eigSp 𝔐.ρ (𝔐.emb j)) hVg (fun j => eigSp ρ (σ j)) hW hdec hβW lab b
    (by simpa [hb] using hfr.1) (fun k => by rw [hb]; exact (hs_mem k).2) (fun t ht => by
      have hm : i t ∈ 𝔐.dR lab q := ⟨hilat t, ht⟩
      rw [show 𝔐.dR lab q = _ from hfr.2] at hm
      obtain ⟨cf, hcf⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hm
      choose r hr using fun k => RingHom.mem_range.1 (cf k).2
      refine ⟨r, hinj ?_⟩
      rw [← hcf, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hsi, hr, hb]
      rfl)
  refine ⟨fun k => β (b k), fun k => ⟨Mz.pt (β (b k)), ?_, hM _⟩, hli, hspan⟩
  exact (𝔐.M.valAt_iff _ _ _).2 ⟨𝔐.all _, M0.pt (b k), by rw [← hb k]; exact hext _, hβ _⟩
end GlobalTheory.CompanionTheory.Ar.Cusp.PtHt.FrameVal

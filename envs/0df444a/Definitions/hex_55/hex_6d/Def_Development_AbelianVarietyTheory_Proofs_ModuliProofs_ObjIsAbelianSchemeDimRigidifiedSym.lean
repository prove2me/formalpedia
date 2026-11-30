-- Prove2me | Definitions.hex_55.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjIsAbelianSchemeDimRigidifiedSym
-- name    : Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjIsAbelianSchemeDimRigidifiedSym
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T08:34:40.051797+00:00
-- url     : https://prove2.me/theorems/556d8fc7-beb6-42da-804e-e44862de3fb8
-- title:
--   Obj Is Abelian Scheme Dim Rigidified Sym
-- statement:
--   Definitions and structural lemmas for Obj Is Abelian Scheme Dim Rigidified Sym, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ObjIsAbelianSchemeDimRigidifiedSym.lean

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_4a.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RankPf
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_ff.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_IsLocallyConstantRankAtStalkEigenSub
import Definitions.hex_9f.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsCoprimeTwoSubRtTwoAddRt
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_00.hex_7a.Thm_GlobalTheory_EigenSplit_det_sq_eq_discr_of_field
import Theorems.hex_aa.hex_f7.Thm_GlobalTheory_EigenSplit_isSplitting_of_isUnit_discr
import Theorems.hex_96.hex_6b.Thm_GlobalTheory_EigenSplit_nonempty_basis
import Theorems.hex_27.hex_6d.Thm_GlobalTheory_HostModel_coe_rt_sq
import Theorems.hex_81.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Chart_aug_surj
import Theorems.hex_d4.hex_4d.Thm_ReciprocityTheory_ChartRestriction_G_Chart_elt_nil
import Theorems.hex_b2.hex_cc.Thm_ReciprocityTheory_ChartRestriction_G_Chart_etale_exists
import Theorems.hex_60.hex_12.Thm_ReciprocityTheory_ChartRestriction_G_Chart_etale_ext
import Theorems.hex_2f.hex_4f.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_pt
import Theorems.hex_a6.hex_c0.Thm_ReciprocityTheory_ChartRestriction_G_Chart_finrank_of_lieMult
import Theorems.hex_05.hex_30.Thm_ReciprocityTheory_ChartRestriction_G_Chart_jetAug_comp_trunc
import Theorems.hex_73.hex_88.Thm_ReciprocityTheory_ChartRestriction_G_Chart_jetAug_comp_zero
import Theorems.hex_7e.hex_04.Thm_ReciprocityTheory_ChartRestriction_G_Chart_jetAug_zR
import Theorems.hex_6f.hex_79.Thm_ReciprocityTheory_ChartRestriction_G_Chart_jetLift_zR
import Theorems.hex_fb.hex_a7.Thm_ReciprocityTheory_ChartRestriction_G_Chart_jetZero_zR
import Theorems.hex_7e.hex_1b.Thm_ReciprocityTheory_ChartRestriction_G_Chart_jet_ext
import Theorems.hex_f2.hex_40.Thm_ReciprocityTheory_ChartRestriction_G_Chart_ker_jetAug_nil
import Theorems.hex_c7.hex_2f.Thm_ReciprocityTheory_ChartRestriction_G_Chart_le_preimage_of_nil
import Theorems.hex_eb.hex_73.Thm_ReciprocityTheory_ChartRestriction_G_Chart_mem_eigLat_iff
import Theorems.hex_72.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_Chart_nil_of_pow
import Theorems.hex_33.hex_e3.Thm_ReciprocityTheory_ChartRestriction_G_Chart_pt_eps
import Theorems.hex_1c.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_Chart_pt_injective
import Theorems.hex_27.hex_6a.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_pt
import Theorems.hex_13.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_Chart_tvec_inj
import Theorems.hex_3c.hex_a3.Thm_ReciprocityTheory_ChartRestriction_G_Chart_tvec_tmap
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ce.hex_5a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_dim_of_preconnected
import Theorems.hex_0e.hex_b6.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gen_of_iso
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_58.hex_e5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_of_iso
import Theorems.hex_27.hex_f0.Thm_ReciprocityTheory_ChartRestriction_G_H1_dim_base
import Theorems.hex_bb.hex_4d.Thm_ReciprocityTheory_ChartRestriction_G_H1_exists_dim
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul


set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open scoped CategoryTheory.Obj TensorProduct
namespace GlobalTheory.ObjDim
section Chart
open ReciprocityTheory.ChartRestriction.G.Chart
theorem algChart_of_relativeDimension {R : Type} [CommRing R] (B : Type) [CommRing B] [Algebra R B] {n : ℕ}
    (hB : (algebraMap R B).IsStandardSmoothOfRelativeDimension n) (ε' : B →ₐ[R] R) :
    ∃ (π : ∀ m : ℕ, B →ₐ[R] JetR R (Fin n) m),
      (∀ m, (jetTruncR R (Fin n) m).comp (π (m + 1)) = π m) ∧
      (∀ m, (jetZeroR R (Fin n) m).comp (π m) = (Algebra.ofId R _).comp ε') ∧
      ∀ (A : Type) [CommRing A] [Algebra R A] (aug : A →ₐ[R] R) (m : ℕ), (RingHom.ker aug) ^ (m + 1) = ⊥ →
        ∀ φ : B →ₐ[R] A, aug.comp φ = ε' →
          ∃! ψ : JetR R (Fin n) m →ₐ[R] A, aug.comp ψ = jetAug R (Fin n) m ∧ ψ.comp (π m) = φ := by
  obtain ⟨g, hgC, hg⟩ := hB.exists_etale_mvPolynomial
  letI : Algebra (MvPolynomial (Fin n) R) B := g.toAlgebra
  haveI : IsScalarTower R (MvPolynomial (Fin n) R) B := IsScalarTower.of_algebraMap_eq' hgC.symm
  haveI : Algebra.Etale (MvPolynomial (Fin n) R) B := hg
  have hπ : ∀ m : ℕ, ∃ π : B →ₐ[R] JetR R (Fin n) m, (jetAug R (Fin n) m).comp π = ε' ∧
      ∀ j, π (sX R j) = algebraMap R _ (ε' (sX R j)) + zR m j := fun m =>
    etale_exists (n := n) ε' (jetAug R (Fin n) m) (ker_jetAug_nil (Fin n) m) _ (fun j => by
      rw [map_add, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, jetAug_zR, add_zero])
  choose π hπaug hπX using hπ
  refine ⟨π, ?_, ?_, ?_⟩
  · intro m
    refine etale_ext (n := n) ε' (jetAug R (Fin n) m) (ker_jetAug_nil (Fin n) m) _ _ ?_ ?_ ?_
    · rw [← AlgHom.comp_assoc, jetAug_comp_trunc]
      exact hπaug (m + 1)
    · exact hπaug m
    · intro j
      rw [AlgHom.comp_apply, hπX, hπX, map_add, AlgHom.commutes]
      rfl
  · intro m
    refine etale_ext (n := n) ε' (jetAug R (Fin n) 0) (ker_jetAug_nil (Fin n) 0) _ _ ?_ ?_ ?_
    · rw [← AlgHom.comp_assoc, jetAug_comp_zero]
      exact hπaug m
    · ext s
      simp
    · intro j
      rw [AlgHom.comp_apply, hπX, map_add, AlgHom.commutes, AlgHom.comp_apply, jetZero_zR, add_zero]
      rfl
  · intro A _ _ aug m hJ φ' hφ'aug
    have hJn := nil_of_pow _ hJ
    have hmem : ∀ j : Fin n, φ' (sX (S := B) R j) -
        algebraMap R A (ε' (sX (S := B) R j)) ∈ RingHom.ker aug := by
      intro j
      rw [RingHom.mem_ker, map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply,
        ← AlgHom.comp_apply, hφ'aug, sub_self]
    let ψ := jetLift R (RingHom.ker aug) hJ
      (fun j : Fin n => φ' (sX (S := B) R j) - algebraMap R A (ε' (sX (S := B) R j))) hmem
    have hψaug : aug.comp ψ = jetAug R (Fin n) m := jet_ext fun j => by
      rw [AlgHom.comp_apply, jetLift_zR, jetAug_zR]; exact hmem j
    have hψπ : ψ.comp (π m) = φ' := by
      refine etale_ext (n := n) ε' aug hJn _ _ ?_ ?_ ?_
      · rw [← AlgHom.comp_assoc, hψaug]
        exact hπaug m
      · exact hφ'aug
      · intro j
        rw [AlgHom.comp_apply, hπX, map_add, AlgHom.commutes, jetLift_zR, add_sub_cancel]
    refine ⟨ψ, ⟨hψaug, hψπ⟩, ?_⟩
    rintro ψ₂ ⟨_, h4⟩
    apply jet_ext
    intro j
    rw [jetLift_zR]
    have := AlgHom.congr_fun h4 (sX R j)
    rw [AlgHom.comp_apply, hπX, map_add, AlgHom.commutes] at this
    rw [← this, add_sub_cancel_left]
theorem univChart_of_relativeDimension {k : Type} [Field k] (G : Over (Spec (CommRingCat.of k))) [GrpObj G] {n : ℕ}
    (hG : SmoothOfRelativeDimension n G.hom) :
    ∃ x : ∀ m : ℕ, sp (R₀ := k) (JetR k (Fin n) m) ⟶ G, IsUnivChart G n x := by
  let e' : Spec (CommRingCat.of k) ⟶ G.left := (η[G]).left
  obtain ⟨U₀, -, U, hU, hp, hle, hsm⟩ :=
    hG.exists_isStandardSmoothOfRelativeDimension (e' (default : PrimeSpectrum k))
  have hU₀ : U₀ = ⊤ := by
    refine eq_top_iff.2 fun y _ => ?_
    have h1 : G.hom (e' (default : PrimeSpectrum k)) ∈ U₀ := hle hp
    have h2 : y = G.hom (e' (default : PrimeSpectrum k)) :=
      Subsingleton.elim (α := PrimeSpectrum k) _ _
    rw [h2]; exact h1
  subst hU₀
  obtain ⟨C, hC⟩ : ∃ C : Chart G, (alg0 C).IsStandardSmoothOfRelativeDimension n := ⟨⟨U, hU, fun y _ => by
    have h2 : y = (default : PrimeSpectrum k) := Subsingleton.elim (α := PrimeSpectrum k) _ _
    rw [h2]; exact hp⟩,
    RingHom.isStandardSmoothOfRelativeDimension_respectsIso.2 (G.hom.appLE ⊤ U hle).hom
      (Scheme.ΓSpecIso (CommRingCat.of k)).symm.commRingCatIsoToRingEquiv hsm⟩
  obtain ⟨π, htr, hze, huniv⟩ := algChart_of_relativeDimension Γ(G.left, C.U) hC (eps C)
  refine ⟨fun m => pt C (π m), fun m => ?_, fun m => ?_, ?_⟩
  · rw [spMap_pt, htr]
  · rw [spMap_pt, hze, pt_eps]
  · intro A _ _ aug m hJ y hy
    have hJn := nil_of_pow _ hJ
    have hy' : spMap aug ≫ y = pt C ((Algebra.ofId k k).comp (eps C)) := by rw [pt_eps]; exact hy
    obtain ⟨φ, rfl⟩ := exists_pt C y (le_preimage_of_nil C aug (aug_surj aug) (elt_nil _ hJn) y _ hy')
    have hφ : aug.comp φ = eps C := by
      have := pt_injective C ((spMap_pt C aug φ).symm.trans hy')
      rw [this]
      ext b
      rfl
    obtain ⟨ψ, ⟨hψ1, hψ2⟩, hψu⟩ := huniv A aug m hJ φ hφ
    refine ⟨ψ, ⟨hψ1, by rw [spMap_pt, hψ2]⟩, ?_⟩
    rintro ψ₂ ⟨h1, h2⟩
    rw [spMap_pt] at h2
    exact hψu ψ₂ ⟨h1, (pt_injective C h2).symm⟩
def tangentAction {R : Type} [CommRing R] {G : Over (Spec (CommRingCat.of R))} [GrpObj G] {n : ℕ}
    {x : ∀ m : ℕ, sp (R₀ := R) (JetR R (Fin n) m) ⟶ G} (hx : IsUnivChart G n x) {O : Type} [CommRing O]
    (act : O → (G ⟶ G)) [∀ a, IsMonHom (act a)] (h1 : act 1 = 𝟙 G) (hm : ∀ a b, act (a * b) = act a ≫ act b)
    (ha : ∀ a b, act (a + b) = act a * act b) : O →+* Module.End R (Fin n → R) :=
  RingHom.mk'
    { toFun := fun a => tmap hx (act a)
      map_one' := LinearMap.ext fun c => tvec_inj hx (by
        rw [tvec_tmap, h1, Category.comp_id]; rfl)
      map_mul' := fun a b => LinearMap.ext fun c => tvec_inj hx (by
        rw [Module.End.mul_apply, tvec_tmap, tvec_tmap, tvec_tmap, mul_comm, hm, Category.assoc]) }
    fun a b => LinearMap.ext fun c => tvec_inj hx (by
      show tvec (tmap hx (act (a + b)) c) = tvec (tmap hx (act a) c + tmap hx (act b) c)
      rw [tvec_add hx, tvec_tmap, tvec_tmap, tvec_tmap, ha, MonObj.comp_mul])
end Chart
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
section Count
variable {E : Type} [Field E] [NumberField E] [IsCMField E] (H : Host E) {k : Type} [Field k] [IsAlgClosed k]
  [CharZero k]
open Classical in

theorem two_mul_sum_embeddings {r : k} (hr : r ^ 2 = -(H.d : k)) (p q : ℕ) :
    2 * ∑ φ : E →+* k, (if φ (H.rt : E) = r then p else q) = Module.finrank ℚ E * (p + q) := by
  let c : E ≃+* E := (IsCMField.complexConj E).toRingEquiv
  have hc : c (H.rt : E) = -(H.rt : E) := by
    have := H.bar_eq H.rt
    rw [GlobalTheory.HostModel.bar_rt] at this
    exact this.symm.trans (by simp)
  let e : (E →+* k) ≃ (E →+* k) :=
    ⟨fun φ => φ.comp c.toRingHom, fun φ => φ.comp c.symm.toRingHom, fun φ => by ext; simp, fun φ => by ext; simp⟩
  have he : ∀ φ, e φ (H.rt : E) = -φ (H.rt : E) := fun φ => by
    show φ (c _) = _
    rw [hc, map_neg]
  have hr0 : r ≠ -r := fun h => by
    have h0 : r = 0 := by linear_combination h / 2
    rw [h0] at hr
    have : (H.d : k) = 0 := by linear_combination hr
    exact H.d_prime.ne_zero (by exact_mod_cast this)
  rw [two_mul]
  nth_rewrite 2 [← e.sum_comp]
  rw [← Finset.sum_add_distrib, ← NumberField.Embeddings.card E k, ← Finset.card_univ, ← smul_eq_mul,
    ← Finset.sum_const]
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [he]
  have h2 : φ (H.rt : E) ^ 2 = r ^ 2 := by
    rw [← map_pow, GlobalTheory.HostModel.coe_rt_sq, hr]; simp
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with h | h
  · rw [h, if_pos rfl, if_neg hr0.symm]
  · rw [h, neg_neg, if_pos rfl, if_neg hr0.symm, add_comm]
open Classical in
theorem sum_embeddings {r : k} (hr : r ^ 2 = -(H.d : k)) (p q : ℕ) :
    ∑ φ : E →+* k, (if φ (H.rt : E) = r then p else q) = Module.finrank ℚ E / 2 * (p + q) := by
  have h1 := two_mul_sum_embeddings H hr 1 0
  have h2 := two_mul_sum_embeddings H hr p q
  rw [add_zero, _root_.mul_one] at h1
  rw [← h1] at h2 ⊢
  rw [Nat.mul_div_cancel_left _ two_pos]
  rw [_root_.mul_assoc] at h2
  exact Nat.eq_of_mul_eq_mul_left two_pos h2
theorem finrank_eq_of_eigenSub {r : k} (hr : r ^ 2 = -(H.d : k)) {p q : ℕ} {V : Type} [AddCommGroup V] [Module k V]
    [Module.Finite k V] (ρ : 𝓞 E →+* Module.End k V)
    (h : ∀ τ : 𝓞 E →+* k, (τ H.rt = r → Module.finrank k (EigenSplit.eigenSub ρ τ) = p) ∧
      (τ H.rt ≠ r → Module.finrank k (EigenSplit.eigenSub ρ τ) = q)) :
    Module.finrank k V = Module.finrank ℚ E / 2 * (p + q) := by
  classical
  have hs : EigenSplit.IsSplitting fun φ : E →+* k => φ.comp (algebraMap (𝓞 E) E) := by
    obtain ⟨b⟩ := EigenSplit.nonempty_basis (E := E) (NumberField.Embeddings.card E k)
    exact EigenSplit.isSplitting_of_isUnit_discr b (EigenSplit.det_sq_eq_discr_of_field Function.injective_id b)
      (by simpa using NumberField.discr_ne_zero E)
  rw [(EigenSplit.eigenEquiv hs ρ).finrank_eq, Module.finrank_pi_fintype, ← sum_embeddings H hr]
  refine Finset.sum_congr rfl fun φ _ => ?_
  split_ifs with hφ
  · exact (h _).1 hφ
  · exact (h _).2 hφ
end Count
theorem dim_eq_of_detCond {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} (D : Datum H)
    {S : Scheme.{0}} {G : Over S} [GrpObj G] (act : OAct (𝓞 E) G) {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    (x : Sp k ⟶ S) {r : k} (hr : r ^ 2 = -(H.d : k)) (hD : DetCond D act x r) {n : ℕ}
    (hn : SmoothOfRelativeDimension n (pullback.snd G.hom x)) : n = Module.finrank ℚ E / 2 * (D.p + D.q) := by
  obtain ⟨c, hc⟩ := univChart_of_relativeDimension ((Over.pullback x).obj G) hn
  have : ∀ a, IsMonHom (act.act a) := act.hom
  let ρ := tangentAction hc (fun a => (Over.pullback x).map (act.act a)) (by rw [act.one, CategoryTheory.Functor.map_id])
    (fun a b => by rw [act.mul, Functor.map_comp]) (fun a b => by rw [act.add, Functor.map_mul])
  have key : ∀ (τ : 𝓞 E →+* k) (N : ℕ), LieMult act x τ N → Module.finrank k (EigenSplit.eigenSub ρ τ) = N := by
    intro τ N hN
    have e : EigenSplit.eigenSub ρ τ =
        Chart.eigLat hc (fun a => (Over.pullback x).map (act.act a)) (fun a => τ a) := by
      ext v
      rw [EigenSplit.mem_eigenSub, Chart.mem_eigLat_iff]
      rfl
    rw [e]
    have : IsMonHom (Iso.refl G).hom := inferInstanceAs (IsMonHom (𝟙 G))
    exact Chart.finrank_of_lieMult (isGrpPullback_of_iso (Iso.refl G)) (Category.comp_id x) hc act act.act
      (fun a => by simp) _ (fun a => rfl) τ hN
  have := finrank_eq_of_eigenSub H hr ρ fun τ => ⟨fun h => key τ _ ((hD τ).1 h), fun h => key τ _ ((hD τ).2 h)⟩
  rwa [Module.finrank_fin_fun] at this
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H} {B : Type}
  [CommRing B] {b : Base l B} {S : Scheme.{0}} {s : S ⟶ Sp B}
theorem isAbelianScheme (o : Obj D l b s) : IsAbelianScheme o.t.G :=
  ⟨o.t.semi.comm, o.t.semi.smooth, o.proper, o.t.semi.geomConnected⟩
theorem rigidified {t : SAB H S} : Out.Rigidified t.G t.PP.L := ⟨t.PP.rig, t.PP.rigGen⟩
theorem sym {t : SAB H S} : Out.Sym t.G t.PP.L := by
  obtain ⟨-, w, hw, -⟩ := t.sym
  exact fun _ => ⟨⊤, trivial, gen_of_iso ((isGen_iff w).1 hw) _⟩
theorem smoothOfRelativeDimension (o : Obj D l b s) :
    SmoothOfRelativeDimension (Module.finrank ℚ E / 2 * (D.p + D.q)) o.t.G.hom := by
  have := o.t.semi.smooth
  have := o.t.semi.geomConnected
  choose n W hW hd using H1.exists_dim o.t.G.hom
  have : IsZariskiLocalAtSource (@SmoothOfRelativeDimension (Module.finrank ℚ E / 2 * (D.p + D.q))) :=
    HasRingHomProperty.instIsZariskiLocalAtSource
  refine IsZariskiLocalAtSource.of_iSup_eq_top
    (P := @SmoothOfRelativeDimension (Module.finrank ℚ E / 2 * (D.p + D.q))) W
    (top_le_iff.1 fun y _ => TopologicalSpace.Opens.mem_iSup.2 ⟨y, hW y⟩) fun y => ?_
  let k := AlgebraicClosure (o.t.G.left.residueField y)
  let z : Sp k ⟶ o.t.G.left :=
    Spec.map (CommRingCat.ofHom (algebraMap (o.t.G.left.residueField y) k)) ≫ o.t.G.left.fromSpecResidueField y
  have hz : ∀ u, z u = y := fun u => Scheme.fromSpecResidueField_apply y _
  let x : Sp k ⟶ S := z ≫ o.t.G.hom
  let β : B →+* k := (Spec.preimage (x ≫ s)).hom
  have hβ : x ≫ s = spMap β := (Spec.map_preimage (x ≫ s)).symm
  have : CharZero k := charZero_of_inj_zero fun m hm => by
    by_contra h0
    have := (b.unit m (Nat.pos_of_ne_zero h0)).map β
    rw [map_natCast, hm] at this
    exact not_isUnit_zero this
  have hr : β b.ρ ^ 2 = -(H.d : k) := by rw [← map_pow, b.ρ_sq, map_neg, map_natCast]
  have : ConnectedSpace ↥(pullback o.t.G.hom x) :=
    GeometricallyConnected.geometrically_connectedSpace (f := o.t.G.hom) x _ _ (IsPullback.of_hasPullback _ _)
  let z' : Sp k ⟶ pullback o.t.G.hom x := pullback.lift z (𝟙 _) (Category.id_comp _).symm
  obtain ⟨m, hm⟩ := exists_dim_of_preconnected (pullback.snd o.t.G.hom x) (z' (default : PrimeSpectrum k))
  have e₁ : n y = m := H1.dim_base (IsPullback.of_hasPullback _ _) (hd y) hm (z' (default : PrimeSpectrum k)) (by
    have e : z' ≫ pullback.fst o.t.G.hom x = z := pullback.lift_fst _ _ _
    have e' := (congrArg (fun q : Sp k ⟶ o.t.G.left => q (default : PrimeSpectrum k)) e).trans (hz _)
    exact (congrArg (fun u => u ∈ W y) e').mpr (hW y))
  rw [← dim_eq_of_detCond D o.t.act x hr (o.geom k x β hβ).1 hm, ← e₁]
  exact hd y
end GlobalTheory.ObjDim
namespace GlobalTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
def Obj.toPolAV {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
    {B : Type} [CommRing B] {b : Base l B} {S : Scheme.{0}} {s : S ⟶ Sp B} (o : Obj D l b s) : Out.PolAV S where
  A := o.t.G
  isAb := ObjDim.isAbelianScheme o
  g := Module.finrank ℚ E / 2 * (D.p + D.q)
  smoothDim := ObjDim.smoothOfRelativeDimension o
  L := o.t.PP.L
  isLB := o.t.PP.isLB
  rigid := ObjDim.rigidified
  sym := ObjDim.sym
  ample := o.ample
  ktriv := o.ktriv
end GlobalTheory



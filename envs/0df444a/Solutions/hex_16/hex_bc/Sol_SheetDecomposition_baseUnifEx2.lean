-- Prove2me | solution 1 for SheetDecomposition.baseUnifEx2
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T09:02:23.481675+00:00
-- url     : https://prove2.me/submissions/2779ab4a-4051-4ee2-b3c2-ff2b6b9f12d0

import Mathlib
import Definitions.hex_b7.hex_24.Def_Development_WeilBound_CoreStatements_VolumeEquality_BaseUnifAsm
import Definitions.hex_11.hex_9b.Def_Development_WeilBound_CoreStatements_VolumeEquality_BaseUnifConj
import Definitions.hex_8e.hex_92.Def_Development_WeilBound_CoreStatements_VolumeEquality_BaseUnifCoord
import Definitions.hex_3c.hex_a3.Def_Development_WeilBound_CoreStatements_VolumeEquality_BaseUnifVec
import Definitions.hex_58.hex_b0.Def_Development_WeilBound_CoreStatements_VolumeEquality_BaseUnif
import Theorems.hex_93.hex_87.Thm_GlobalTheory_AllClasses_exists_isTypeFn
import Theorems.hex_28.hex_4f.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_FamEx_embedding_const_preconnected
import Theorems.hex_22.hex_f9.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_FamEx_exists_ringHom_extend
import Theorems.hex_e9.hex_68.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_FamEx_rt0_conj_neg_ne_zero
import Theorems.hex_de.hex_54.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_FibreAtPeriod_fibreLatVec_of_period
import Theorems.hex_34.hex_06.Thm_GlobalTheory_CompanionTheory_Ar_Flat_exists_index_of_isPreconnected
import Theorems.hex_e4.hex_62.Thm_GlobalTheory_HolPeriods_isHolTo_comp
import Theorems.hex_12.hex_68.Thm_GlobalTheory_HolPeriods_isHolTo_congr
import Theorems.hex_09.hex_c2.Thm_GlobalTheory_HolPeriods_isHolTo_of_local
import Theorems.hex_e3.hex_e7.Thm_GlobalTheory_T_ball_domain_open_convex_zero
import Theorems.hex_c2.hex_f2.Thm_GlobalTheory_T_congruence_subgroup_of_form_automorphisms
import Theorems.hex_0f.hex_29.Thm_GlobalTheory_T_exists_riemann_lattice_of_period
import Theorems.hex_4f.hex_d0.Thm_GlobalTheory_T_fibre_lattice_base_change_conj
import Theorems.hex_bb.hex_af.Thm_GlobalTheory_T_local_holomorphic_period_family
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp
import Theorems.hex_49.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_holPair
import Theorems.hex_1e.hex_be.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_isHolTo_comp
import Theorems.hex_cb.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_isHolTo_spMap
import Theorems.hex_f6.hex_96.Thm_SheetDecomposition_exists_j
import Theorems.hex_c5.hex_bb.Thm_SheetDecomposition_hasSig_iff
import Theorems.hex_e4.hex_66.Thm_SheetDecomposition_holCoord
import Theorems.hex_5b.hex_fa.Thm_SheetDecomposition_isHolTo_of_j
import Theorems.hex_78.hex_4d.Thm_SheetDecomposition_j_over
import Theorems.hex_27.hex_df.Thm_SheetDecomposition_kUnifConj
import Theorems.hex_2a.hex_16.Thm_SheetDecomposition_side_cm
import Theorems.hex_e7.hex_dd.Thm_SheetDecomposition_univExists
import Theorems.hex_ab.hex_52.Thm_SheetDecomposition_vecOfPeriods_of
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open SheetDecomposition

noncomputable section

namespace BaseUniformizationProof

open AlgebraicGeometry CategoryTheory Limits NumberField MeasureTheory Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Tor.Level H} {Xo : Moduli D l}
  {c : Coeff l}


open ReciprocityTheory.ChartRestriction.G.TB.ValAt in
private theorem evalSpecPoint {A : Type} [CommRing A] (ψ : A →+* ℂ) (a : A) :
    valAt' (spMap ψ) ⊤ ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a) = ψ a := by
  unfold valAt'
  rw [dif_pos (by simp)]
  unfold ReciprocityTheory.ChartRestriction.G.Geo.Tor.valAt
  have h1 : (spMap ψ).appLE ⊤ ⊤ (by simp) = (spMap ψ).appTop := by
    rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
    first
      | rfl
      | simp
  rw [h1]
  have h2 := congrArg (fun f => (CommRingCat.Hom.hom f) ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a))
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom ψ))
  simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at h2
  refine h2.trans ?_
  simp

private theorem exists_equiv_of_det {g : ℕ} (h : Matrix (Fin g) (Fin g) ℂ) (hd : IsUnit h.det) :
    ∃ e : (Fin g → ℂ) ≃ₗ[ℂ] (Fin g → ℂ), ∀ z, e z = h *ᵥ z :=
  ⟨h.toLinearEquiv' (h.invertibleOfIsUnitDet hd), fun z => Matrix.toLin'_apply h z⟩

private theorem u_eq_of_equiv {σ : KA l →+* ℂ} {g : ℕ} {ty : Fin g → (E →+* ℂ)} (FU : FamilyUnif Xo σ ty) (i : Fin FU.n)
    {P P' Q : (FU.Di i).La →+ (Fin g → ℂ)} (hP : IsPeriod (FU.Di i) ty P) (hP' : IsPeriod (FU.Di i) ty P')
    (e e' : (Fin g → ℂ) ≃ₗ[ℂ] (Fin g → ℂ)) (he : ∀ x, P x = e (Q x)) (he' : ∀ x, P' x = e' (Q x)) :
    FU.u i P = FU.u i P' :=
  (FU.fibre i P P' hP hP').2 ⟨LinearEquiv.refl _ _, e.symm.trans e', fun _ _ => rfl, fun a _ => ⟨0, by simp⟩,
    fun a => ⟨0, by simp⟩, fun a => by simp [he, he']⟩

private theorem j_inj (Y : Model Xo c (algebraMap (𝓞 c.F) c.F)) {x x' : Sp ℂ ⟶ Xo.XF c}
    (hx : x ≫ pullback.snd _ _ = x' ≫ pullback.snd _ _) (h : x ≫ Y.j = x' ≫ Y.j) : x = x' := by
  have := Y.jQ_open
  rw [← cancel_mono Y.jQ]
  apply pullback.hom_ext
  · simpa [Model.j] using h
  · rw [Category.assoc, Category.assoc, Y.jQ_over, hx]

private theorem j_interior (Y : Model Xo c (algebraMap (𝓞 c.F) c.F)) (x : Sp ℂ ⟶ Xo.XF c) :
    centre (x ≫ Y.j) ∈ abLocus Y.t.G := by
  have h : Y.jQ (centre x) ∈ pullback.fst Y.s (spMap (algebraMap (𝓞 c.F) c.F)) ⁻¹' abLocus Y.t.G := by
    rw [Y.ab_gen]
    exact ⟨_, rfl⟩
  exact h

private theorem kUnif_good (hV : VecOfPeriods) (Y : Model Xo c (algebraMap (𝓞 c.F) c.F)) (sm : CMType H → CMType H ⊕ CMType H)
    (j j' n g : ℕ) (q : CMType H × Fin j × Fin j' ≃ Fin n) (κ : c.F →+* ℂ) (ty : Fin g → (E →+* ℂ))
    (hty : IsTypeFn H D.p D.q ty) (hs : sm = Sum.inr ∧ j = D.p ∧ j' = D.q ∨ sm = Sum.inl ∧ j = D.q ∧ j' = D.p)
    (ρ : c.F) (hρ : (ρ : ℂ) = H.rt0) (hκ : κ ρ = H.rt0)
    (FU : FamilyUnif Xo (κ.comp (IntermediateField.inclusion c.le).toRingHom) ty) :
    Nonempty (KUnif Y sm j j' n g q κ) := by
  classical
  let ι : Type := {i : Fin FU.n // ∃ P, IsPeriod (FU.Di i) ty P}
  have htyi : ∀ i, IsTypeFn H (FU.Di i).p (FU.Di i).q ty := fun i => by
    rw [(FU.sig i).1, (FU.sig i).2]
    exact hty
  have hsig : ∀ {Λ : Type} [AddCommGroup Λ] [Module (𝓞 E) Λ] (R : RiemLat E g Λ),
      R.HasSig (fun τ => κ.comp (labelEmb c (sm τ))) j j' ↔ HasRk H D.p D.q R :=
    fun R => hasSig_iff κ ρ hρ hκ D.p D.q sm j j' hs R
  have hriem : ∀ i P, IsPeriod (FU.Di i) ty P → ∃ R : RiemLat E g (FU.Di i).La, R.P = P ∧ R.form = (FU.Di i).EF ∧
      R.HasSig (fun τ => κ.comp (labelEmb c (sm τ))) j j' := fun i P hP => by
    obtain ⟨R, h₁, h₂, -, h₄⟩ := GlobalTheory.T.exists_riemann_lattice_of_period E H (FU.Di i) g ty P (htyi i) hP
    rw [(FU.sig i).1, (FU.sig i).2] at h₄
    exact ⟨R, h₁, h₂, (hsig R).2 h₄⟩
  have hF : ∀ k : ι, ∃ F : UnivFam E (CMType H) j j' n g (FU.Di k.1).La, F.q = q ∧
      F.σ = (fun τ => κ.comp (labelEmb c (sm τ))) ∧ F.form = (FU.Di k.1).EF := fun k => by
    obtain ⟨P, hP⟩ := k.2
    obtain ⟨R, -, h₂, h₃⟩ := hriem _ P hP
    obtain ⟨F, a₁, a₂, a₃⟩ := univExists E (CMType H) j j' n g _ R _ q
      (side_cm κ sm (hs.imp (·.1) (·.1))) h₃
    exact ⟨F, a₁, a₂, a₃.trans h₂⟩
  choose F hq hσ hform using hF
  have hΓ : ∀ k : ι, ∃ Γ : Subgroup ((FU.Di k.1).La ≃ₗ[𝓞 E] (FU.Di k.1).La), (F k).IsArith Γ ∧
      ∀ γ, γ ∈ Γ ↔ InLevel l (FU.Di k.1) γ := fun k => by
    haveI := ((F k).R 0).fin
    obtain ⟨Γ, a₁, a₂, a₃⟩ := GlobalTheory.T.congruence_subgroup_of_form_automorphisms E (FU.Di k.1).La (FU.Di k.1).EF (l.Mb.map (H.bar : 𝓞 E →+* 𝓞 E)) l.M l.A
      (by have := l.three_le; omega) l.A_pos
    refine ⟨Γ, ?_, a₃⟩
    unfold UnivFam.IsArith
    rw [hform]
    exact ⟨a₁, a₂⟩
  choose Γ hΓa hΓm using hΓ
  have hO : IsOpen (ballDom q) := (GlobalTheory.T.ball_domain_open_convex_zero _ j j' n q).1
  have hRf : ∀ k t, ((F k).R t).form = (FU.Di k.1).EF := fun k t => ((F k).form_eq t).trans (hform k)
  have hloc : ∀ k : ι, ∀ t₀ ∈ ballDom q, ∃ (V' : Set (Fin n → ℂ)) (P : (Fin n → ℂ) → ((FU.Di k.1).La →+ (Fin g → ℂ)))
      (h : (Fin n → ℂ) → Matrix (Fin g) (Fin g) ℂ), IsOpen V' ∧ t₀ ∈ V' ∧ V' ⊆ ballDom q ∧
      IsHolPeriods (FU.Di k.1) ty V' P ∧ (∀ a b, DifferentiableOn ℂ (fun t => h t a b) V') ∧
      ∀ t ∈ V', IsUnit (h t).det ∧ ∀ x, P t x = h t *ᵥ ((F k).R t).P x := fun k =>
    GlobalTheory.T.local_holomorphic_period_family E H (FU.Di k.1) g n ty (ballDom q) (F k).R (htyi _) hO (hq k ▸ (F k).hol) fun t ht => ⟨hRf k t, by
      rw [(FU.sig _).1, (FU.sig _).2]
      refine (hsig _).1 ?_
      rw [← hσ k]
      exact (F k).sig t (by rw [hq]; exact ht)⟩
  have hPt : ∀ (k : ι) (t : Fin n → ℂ), ∃ P, IsPeriod (FU.Di k.1) ty P ∧ (t ∈ ballDom q →
      ∃ e : (Fin g → ℂ) ≃ₗ[ℂ] (Fin g → ℂ), ∀ x, P x = e (((F k).R t).P x)) := fun k t => by
    by_cases ht : t ∈ ballDom q
    · obtain ⟨V', P, h, -, hm, -, hP, -, hh⟩ := hloc k t ht
      obtain ⟨e, he⟩ := exists_equiv_of_det (h t) (hh t hm).1
      exact ⟨P t, hP.1 t hm, fun _ => ⟨e, fun x => by rw [he, (hh t hm).2]⟩⟩
    · obtain ⟨P, hP⟩ := k.2
      exact ⟨P, hP, fun h => absurd h ht⟩
  choose Pt hPt hPe using hPt
  have hu : ∀ (k : ι), ∀ t ∈ ballDom q, ∀ P, IsPeriod (FU.Di k.1) ty P → ∀ e : (Fin g → ℂ) ≃ₗ[ℂ] (Fin g → ℂ),
      (∀ x, P x = e (((F k).R t).P x)) → FU.u k.1 (Pt k t) = FU.u k.1 P := fun k t ht P hP e he => by
    obtain ⟨e₀, he₀⟩ := hPe k t ht
    exact u_eq_of_equiv FU k.1 (hPt k t) hP e₀ e he₀ he
  have hum : ∀ (k : ι), ∀ t ∈ ballDom q, ∀ P, IsPeriod (FU.Di k.1) ty P → ∀ h : Matrix (Fin g) (Fin g) ℂ, IsUnit h.det →
      (∀ x, P x = h *ᵥ ((F k).R t).P x) → FU.u k.1 (Pt k t) = FU.u k.1 P := fun k t ht P hP h hd hh => by
    obtain ⟨e, he⟩ := exists_equiv_of_det h hd
    exact hu k t ht P hP e fun x => by rw [he, hh]
  have hc : ∀ (k : ι) t, FU.u k.1 (Pt k t) ≫ Xo.s = spMap κ ≫ spMap (IntermediateField.inclusion c.le).toRingHom :=
    fun k t => by rw [FU.over_σ _ _ (hPt k t), spMap_comp]
  let xF : ι → (Fin n → ℂ) → (Sp ℂ ⟶ Xo.XF c) := fun k t => pullback.lift _ _ (hc k t)
  have hx₁ : ∀ k t, xF k t ≫ pullback.fst _ _ = FU.u k.1 (Pt k t) := fun k t => pullback.lift_fst _ _ _
  have hx₂ : ∀ k t, xF k t ≫ pullback.snd _ _ = spMap κ := fun k t => pullback.lift_snd _ _ _
  have hxhol : ∀ k, IsHolTo (ballDom q) (xF k) := fun k => by
    refine PullbackSections.holPair _ _ _ _ _ n _ _ _ (hc k) hO ?_
      (PullbackSections.isHolTo_spMap hO (Ψ := fun _ => κ) fun a => differentiableOn_const _)
    refine GlobalTheory.HolPeriods.isHolTo_of_local fun t₀ ht₀ => ?_
    obtain ⟨V', P, h, hVo, hm, hsub, hP, -, hh⟩ := hloc k t₀ ht₀
    exact ⟨V', hm, hsub, GlobalTheory.HolPeriods.isHolTo_congr (FU.hol _ n V' P hVo hP).1 fun t ht =>
      hum k t (hsub ht) _ (hP.1 t ht) _ (hh t ht).1 (hh t ht).2⟩
  have hpt : ∀ k k' t t', xF k t ≫ Y.j = xF k' t' ≫ Y.j ↔ FU.u k.1 (Pt k t) = FU.u k'.1 (Pt k' t') := fun k k' t t' => by
    constructor
    · intro h
      rw [← hx₁, ← hx₁, j_inj Y ((hx₂ k t).trans (hx₂ k' t').symm) h]
    · intro h
      congr 1
      apply pullback.hom_ext
      · rw [hx₁, hx₁, h]
      · rw [hx₂, hx₂]
  have hmono : ∀ {X : Scheme.{0}} {B B' : Set (Fin n → ℂ)} {y : (Fin n → ℂ) → (Sp ℂ ⟶ X)}, IsHolTo B y → IsOpen B' →
      B' ⊆ B → IsHolTo B' y := fun h hB hsub => GlobalTheory.HolPeriods.isHolTo_comp (φ := id) h hB differentiableOn_id hsub
  refine ⟨{
    ι := ι
    fin := inferInstance
    Di := fun k => FU.Di k.1
    sig := fun k => FU.sig k.1
    F := F
    q_eq := hq
    form_eq := fun k => Or.inl (hform k)
    σ_eq := fun k τ => by rw [hσ]
    Γ := Γ
    mem_Γ := hΓm
    arith := hΓa
    pt := fun k t => xF k t ≫ Y.j
    hol := fun k => PullbackSections.isHolTo_comp (hxhol k) Y.j
    comp_s_eq_spMap_of_isOver := fun k t _ => j_over Y κ _ (hx₂ k t)
    interior := fun k t _ => j_interior Y _
    disj := fun k k' t _ t' _ h => Subtype.ext (FU.disj _ _ _ _ (hPt k t) (hPt k' t') ((hpt k k' t t').1 h))
    fibre := fun k t ht t' ht' => ?_
    onto := fun p hp hps => ?_
    lat := fun k t ht => ?_
    vec := fun S Ω _ K _ J _ y 𝔐 k V z hVo hVs hz hzf t₀ ht₀ => ?_
    locc := fun m T y hT hTc hy hyi hys b hb b' hb' k k' t ht t' ht' e e' => ?_ }⟩
  · rw [hpt, FU.fibre _ _ _ (hPt k t) (hPt k t')]
    obtain ⟨e, he⟩ := hPe k t ht
    obtain ⟨e', he'⟩ := hPe k t' ht'
    constructor
    · rintro ⟨γ, h, a₁, a₂, a₃, a₄⟩
      refine ⟨γ, (hΓm k γ).2 ⟨a₁, a₂, a₃⟩, (e.trans h).trans e'.symm, fun x => ?_⟩
      have := a₄ x
      rw [he', he] at this
      simp [← this]
    · rintro ⟨γ, hγ, h, hh⟩
      obtain ⟨a₁, a₂, a₃⟩ := (hΓm k γ).1 hγ
      refine ⟨γ, (e.symm.trans h).trans e', a₁, a₂, a₃, fun x => ?_⟩
      rw [he', he, hh]
      simp
  · obtain ⟨x, hx, hxs⟩ := exists_j Y κ p hp hps
    obtain ⟨i, P, hP, hui⟩ := FU.onto (x ≫ pullback.fst _ _) (by
      rw [Category.assoc, pullback.condition, ← Category.assoc, hxs, spMap_comp])
    obtain ⟨R, h₁, h₂, h₃⟩ := hriem i P hP
    let k : ι := ⟨i, P, hP⟩
    obtain ⟨t, ⟨ht, e, he⟩, -⟩ := (F k).univ R (h₂.trans (hform k).symm) (by rw [hσ]; exact h₃)
    rw [hq] at ht
    refine ⟨k, t, ht, ?_⟩
    rw [← hx]
    congr 1
    apply pullback.hom_ext
    · rw [hx₁, ← hui]
      exact hu k t ht P hP e fun a => by rw [← h₁]; exact he a
    · rw [hx₂, hxs]
  · obtain ⟨V', P, h, -, hm, -, hP, -, hh⟩ := hloc k t ht
    have h₁ : FibreLat Xo.univ.t (FU.u k.1 (P t)) ((F k).R t) :=
      GlobalTheory.CompanionTheory.Ar.Cusp.FibreAtPeriod.fibreLatVec_of_period E H D l Xo _ g ty FU k.1 ((F k).R t) (P t) (h t) (hP.1 t hm) (hRf k t) (hh t hm).1 (hh t hm).2 Empty _ _
        fun a => a.elim
    rw [← hum k t ht _ (hP.1 t hm) _ (hh t hm).1 (hh t hm).2, ← hx₁] at h₁
    have h₂ := ((GlobalTheory.T.fibre_lattice_base_change_conj E H _ _ Xo.univ.t Y.oF.t _ g _ ((F k).R t) ((F k).R t) (xF k t)).1 ⟨Y.m0.toSABMap⟩).2 h₁
    exact ((GlobalTheory.T.fibre_lattice_base_change_conj E H _ _ Y.t Y.oF.t _ g _ ((F k).R t) ((F k).R t) (xF k t)).1 ⟨Y.m⟩).1 h₂
  · obtain ⟨V', P, h, hVo', hm, hsub, hP, hd, hh⟩ := hloc k t₀ (hVs ht₀)
    have hW : IsOpen (V ∩ V') := hVo.inter hVo'
    refine hV E H D l Xo c Y S Ω K J y 𝔐 κ _ g ty FU k.1 n (V ∩ V') z (xF k) (F k).R P h hW
      (hmono hz hW Set.inter_subset_left) (hmono (hxhol k) hW fun t ht => hsub ht.2)
      ⟨fun t ht => hP.1 t ht.2, fun x => (hP.2 x).mono Set.inter_subset_right⟩
      (fun a b => (hd a b).mono Set.inter_subset_right) (fun t ht => ?_) t₀ ⟨ht₀, hm⟩
    exact ⟨hRf k t, (hh t ht.2).1, (hh t ht.2).2, (hzf t ht.1).symm,
      (hx₁ k t).trans (hum k t (hsub ht.2) _ (hP.1 t ht.2) _ (hh t ht.2).1 (hh t ht.2).2), hx₂ k t⟩
  · have hx : ∀ a, ∃ x : Sp ℂ ⟶ Xo.XF c, x ≫ pullback.snd _ _ = spMap κ ∧ (a ∈ T → x ≫ Y.j = y a) := fun a => by
      by_cases ha : a ∈ T
      · obtain ⟨x, h₁, h₂⟩ := exists_j Y κ _ (hyi a ha) (hys a ha)
        exact ⟨x, h₂, fun _ => h₁⟩
      · exact ⟨xF k t, hx₂ k t, fun h => absurd h ha⟩
    choose x hxs hxj using hx
    have hol := isHolTo_of_j Y κ hT hxs (GlobalTheory.HolPeriods.isHolTo_congr hy hxj)
    obtain ⟨i, hi⟩ := Flat.exists_index_of_isPreconnected E H D l Xo _ g ty FU m T (fun a => x a ≫ pullback.fst _ _) hT hTc
      ⟨b, hb⟩ (fun a _ => by rw [Category.assoc, pullback.condition, ← Category.assoc, hxs, spMap_comp])
      (PullbackSections.isHolTo_comp hol _)
    have key : ∀ a ∈ T, ∀ (k : ι) (t : Fin n → ℂ), y a = xF k t ≫ Y.j → k.1 = i := fun a ha k t e => by
      obtain ⟨B', P, -, haB, -, hP, hu'⟩ := hi a ha
      refine FU.disj _ _ _ _ (hPt k t) (hP.1 a haB) ?_
      rw [hu' a haB, ← hx₁, j_inj Y ((hxs a).trans (hx₂ k t).symm) ((hxj a ha).trans e)]
    exact Subtype.ext ((key b hb k t e).trans (key b' hb' k' t' e').symm)

private theorem spMap_injective {A B : Type} [CommRing A] [CommRing B] {f g : A →+* B} (h : spMap f = spMap g) : f = g :=
  congrArg CommRingCat.Hom.hom (Spec.map_injective h)

private theorem baseUnif_of_kUnif (Y : Model Xo c (algebraMap (𝓞 c.F) c.F)) (sm : CMType H → CMType H ⊕ CMType H) (j j' n g : ℕ)
    (q : CMType H × Fin j × Fin j' ≃ Fin n) (U : ∀ κ, KUnif Y sm j j' n g q κ) :
    ∃ B : BaseUnif Y sm j j' n, B.Locc := by
  classical
  haveI : FiniteDimensional ℚ c.F := c.fin
  haveI : NumberField c.F := { to_charZero := inferInstance, to_finiteDimensional := c.fin }
  haveI : ∀ κ, Finite (U κ).ι := fun κ => (U κ).fin
  let C : Type := Σ κ : c.F →+* ℂ, (U κ).ι
  obtain ⟨np, ⟨e⟩⟩ := Finite.exists_equiv_fin C
  let a : Fin np → C := e.symm
  have hκ : ∀ κ κ' : c.F →+* ℂ, κ.comp (algebraMap (𝓞 c.F) c.F) = κ'.comp (algebraMap (𝓞 c.F) c.F) → κ = κ' :=
    fun κ κ' h => IsLocalization.ringHom_ext (nonZeroDivisors (𝓞 c.F)) h
  have hq : ∀ b : C, ((U b.1).F b.2).q = q := fun b => (U b.1).q_eq b.2
  have hdisj : ∀ b b' : C, ∀ t ∈ ballDom q, ∀ t' ∈ ballDom q, (U b.1).pt b.2 t = (U b'.1).pt b'.2 t' → b = b' := by
    rintro ⟨κ, k⟩ ⟨κ', k'⟩ t ht t' ht' h
    have h₁ := (U κ).comp_s_eq_spMap_of_isOver k t ht
    have h₂ := (U κ').comp_s_eq_spMap_of_isOver k' t' ht'
    dsimp only at h
    rw [h, h₂] at h₁
    obtain rfl := hκ _ _ (spMap_injective h₁)
    rw [(U κ').disj k k' t ht t' ht' h]
  have hemb : ∀ p : Sp ℂ ⟶ Y.X, ∃ κ : c.F →+* ℂ, p ≫ Y.s = spMap (κ.comp (algebraMap (𝓞 c.F) c.F)) := fun p => by
    obtain ⟨κ, hκρ⟩ := FamEx.exists_ringHom_extend (Spec.preimage (p ≫ Y.s)).hom
    refine ⟨κ, ?_⟩
    rw [hκρ]
    unfold spMap
    rw [CommRingCat.ofHom_hom, Spec.map_preimage]
  refine ⟨{
    np := np
    g := g
    Di := fun k => (U (a k).1).Di (a k).2
    sig := fun k => (U _).sig _
    κ := fun k => (a k).1
    F := fun k => (U (a k).1).F (a k).2
    q_eq := fun k k' => (hq _).trans (hq _).symm
    form_eq := fun k => (U _).form_eq _
    σ_eq := fun k => (U _).σ_eq _
    Γ := fun k => (U (a k).1).Γ (a k).2
    mem_Γ := fun k => (U _).mem_Γ _
    arith := fun k => (U _).arith _
    pt := fun k => (U (a k).1).pt (a k).2
    hol := fun k => by rw [hq]; exact (U _).hol _
    comp_s_eq_spMap_of_isOver := fun k => by rw [hq]; exact (U _).comp_s_eq_spMap_of_isOver _
    interior := fun k => by rw [hq]; exact (U _).interior _
    disj := fun k k' => by
      rw [hq, hq]
      exact fun t ht t' ht' h => e.symm.injective (hdisj _ _ t ht t' ht' h)
    fibre := fun k => by rw [hq]; exact (U _).fibre _
    onto := fun p hp => ?_
    lat := fun k => by rw [hq]; exact (U _).lat _
    vec := fun S Ω _ K _ J _ y 𝔐 k V z hV hs => (U _).vec S Ω K J y 𝔐 _ V z hV (by rw [← hq (a k)]; exact hs) }, ?_⟩
  · obtain ⟨κ, hκ⟩ := hemb p
    obtain ⟨k, t, ht, h⟩ := (U κ).onto p hp hκ
    obtain ⟨i, hi⟩ := e.symm.surjective ⟨κ, k⟩
    refine ⟨i, t, by rw [hq]; exact ht, ?_⟩
    show (U (e.symm i).1).pt (e.symm i).2 t = p
    rw [hi]
    exact h
  · intro m T y hT hTc hy hyi b hb b' hb' k k' t ht t' ht' h h'
    choose κ hκy using fun b => hemb (y b)
    have hd : ∀ r : 𝓞 c.F, DifferentiableOn ℂ (fun b => κ b (r : c.F)) T := fun r => by
      have h3 := (PullbackSections.isHolTo_comp hy Y.s ⊤ ((Scheme.ΓSpecIso (CommRingCat.of (𝓞 c.F))).inv r)).2
      have hset : T ⊆ {b ∈ T | ⊤ ≤ (y b ≫ Y.s) ⁻¹ᵁ ⊤} := fun b hb => ⟨hb, le_top⟩
      refine (h3.mono hset).congr fun b _ => ?_
      show κ b (r : c.F) = valAt' (y b ≫ Y.s) ⊤ _
      rw [hκy b]
      exact (evalSpecPoint ((κ b).comp (algebraMap (𝓞 c.F) c.F)) r).symm
    have hc : ∀ b₁ ∈ T, y b₁ ≫ Y.s = spMap ((κ b).comp (algebraMap (𝓞 c.F) c.F)) := fun b₁ hb₁ => by
      rw [hκy, FamEx.embedding_const_preconnected hTc κ hd hb₁ hb]
    have key : ∀ d d' : C, y b = (U d.1).pt d.2 t → y b' = (U d'.1).pt d'.2 t' → t ∈ ballDom q → t' ∈ ballDom q → d = d' := by
      rintro ⟨κ₁, k₁⟩ ⟨κ₂, k₂⟩ h₁ h₂ ht ht'
      dsimp only at h₁ h₂
      have e₁ := (U κ₁).comp_s_eq_spMap_of_isOver k₁ t ht
      have e₂ := (U κ₂).comp_s_eq_spMap_of_isOver k₂ t' ht'
      rw [← h₁, hc b hb] at e₁
      rw [← h₂, hc b' hb'] at e₂
      obtain rfl := hκ _ _ (spMap_injective e₁)
      obtain rfl := hκ _ _ (spMap_injective e₂)
      rw [(U (κ b)).locc m T y hT hTc hy hyi hc b hb b' hb' k₁ k₂ t ht t' ht' h₁ h₂]
    exact e.symm.injective (key (a k) (a k') h h' (by rw [← hq (a k)]; exact ht) (by rw [← hq (a k')]; exact ht'))

private theorem baseUnifEx2_of (hV : VecOfPeriods) (hC : KUnifConj) : BaseUnifEx2 := by
  intro hG E _ _ _ H D l Xo c Y sm j j' n h1 hs hn
  have hN : N1c := hG.1.2.2.1
  obtain ⟨g, ty, hty⟩ := GlobalTheory.AllClasses.exists_isTypeFn H D.p D.q
  have q : CMType H × Fin j × Fin j' ≃ Fin n := Fintype.equivFinOfCardEq (by simp [hn, mul_assoc])
  let ρ : c.F := (IntermediateField.inclusion c.le).toRingHom (baseKA l).ρ
  have hρ : (ρ : ℂ) = H.rt0 := rfl
  have good : ∀ κ : c.F →+* ℂ, κ ρ = H.rt0 → Nonempty (KUnif Y sm j j' n g q κ) := fun κ hκ => by
    obtain ⟨FU⟩ := hN E H D l Xo (κ.comp (IntermediateField.inclusion c.le).toRingHom) g ty h1 hκ hty
    exact kUnif_good hV Y sm j j' n g q κ ty hty hs ρ hρ hκ FU
  have all : ∀ κ : c.F →+* ℂ, Nonempty (KUnif Y sm j j' n g q κ) := fun κ => by
    have e : ρ ^ 2 = -(H.d : c.F) := Subtype.ext (by show (ρ : ℂ) ^ 2 = -(H.d : ℂ); exact H.sqrt_neg_disc_sq)
    have e2 : (κ ρ) ^ 2 = H.rt0 ^ 2 := by
      rw [← map_pow, e, H.sqrt_neg_disc_sq]
      simp
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 e2 with h | h
    · exact good κ h
    · have h' := hC E H D l Xo c Y sm j j' n g q _ (good ((starRingEnd ℂ).comp κ) (by
        show starRingEnd ℂ (κ ρ) = _
        rw [h, map_neg, FamEx.rt0_conj_neg_ne_zero, neg_neg]))
      have e3 : (starRingEnd ℂ).comp ((starRingEnd ℂ).comp κ) = κ := RingHom.ext fun x => by simp
      rwa [e3] at h'
  exact baseUnif_of_kUnif Y sm j j' n g q fun κ => (all κ).some

end BaseUniformizationProof

end

theorem solution : BaseUnifEx2 := BaseUniformizationProof.baseUnifEx2_of (vecOfPeriods_of holCoord) kUnifConj

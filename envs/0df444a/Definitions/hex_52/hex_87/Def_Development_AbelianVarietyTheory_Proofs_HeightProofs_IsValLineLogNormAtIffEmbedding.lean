-- Prove2me | Definitions.hex_52.hex_87.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsValLineLogNormAtIffEmbedding
-- name    : Development_AbelianVarietyTheory_Proofs_HeightProofs_IsValLineLogNormAtIffEmbedding
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T09:10:29.794259+00:00
-- url     : https://prove2.me/theorems/528723d7-b7be-4fda-9d57-d6b549c3f605
-- title:
--   Is Val Line Log Norm At Iff Embedding
-- statement:
--   Definitions and structural lemmas for Is Val Line Log Norm At Iff Embedding, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/IsValLineLogNormAtIffEmbedding.lean

import Mathlib
import Definitions.hex_b8.hex_e7.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_ArchimedeanUniqueness_MetricDef
import Definitions.hex_33.hex_36.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_L2SquaredNorms
import Definitions.hex_b2.hex_22.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_ExistsIsAddFundamentalDomain
import Definitions.hex_6e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TangentBijectionOfValues
import Definitions.hex_be.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAbelianSchemeOfIsGrpPullback
import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_DimSplitPf
import Theorems.hex_c0.hex_d9.Thm_Formalism_L2_Pj_ex_add
import Theorems.hex_bf.hex_67.Thm_GlobalTheory_PolBaseChange_rigidified_pull
import Theorems.hex_df.hex_26.Thm_GlobalTheory_PolBaseChange_sym_pull
import Theorems.hex_28.hex_4e.Thm_GlobalTheory_PolPull_isAbelianScheme_of_isGrpPullback
import Theorems.hex_05.hex_64.Thm_GlobalTheory_top_le_preimage_comp
import Theorems.hex_f8.hex_db.Thm_GlobalTheory_top_le_preimage_iff_mem
import Theorems.hex_10.hex_f4.Thm_GlobalTheory_top_le_preimage_inf
import Theorems.hex_65.hex_fe.Thm_GlobalTheory_top_le_preimage_mono
import Theorems.hex_3c.hex_ae.Thm_P2M_GlobalTheory_valAt__comp_7a5ff8fa895a
import Theorems.hex_3f.hex_06.Thm_P2M_GlobalTheory_valAt__mul_dca2439ccec2
import Theorems.hex_64.hex_b5.Thm_P2M_GlobalTheory_valAt__of_not_le_8b0812974c03
import Theorems.hex_e8.hex_48.Thm_P2M_GlobalTheory_valAt__one_9935cf2928d8
import Theorems.hex_36.hex_3f.Thm_P2M_GlobalTheory_valAt__res_db2aea6d876c
import Theorems.hex_02.hex_71.Thm_P2M_GlobalTheory_valAt__unit_ne_zero_54a31b83d959
import Theorems.hex_25.hex_91.Thm_P2M_GlobalTheory_valAt__units_inv_d8876f25a60d
import Theorems.hex_a3.hex_ae.Thm_P2M_GlobalTheory_valAt__units_prod_4b684ea369c1
import Theorems.hex_89.hex_c6.Thm_P2M_GlobalTheory_valAt__zpow_0be005735ec2
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_87.hex_ea.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_idIso_isGen
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_86.hex_82.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_kTriv_pull
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
import Theorems.hex_b3.hex_74.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_relAmple_pull
import Theorems.hex_7b.hex_a0.Thm_ReciprocityTheory_ChartRestriction_G_Out_CubePf_sym_pull
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ArchMetricCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.Pj.QAt.Arch GlobalTheory.IndefiniteRowSideFullHecke.L2SquaredNorms
open Filter Topology
attribute [local instance] Over.cartesianMonoidalCategory
section Values
variable {X Y : Scheme.{0}}
theorem val_g_self {L : LB X} (hL : L.IsLB) (x : Sp ℂ ⟶ X) (i : L.ι) (h : ⊤ ≤ x ⁻¹ᵁ L.U i) :
    valAt' x (L.U i ⊓ L.U i) (L.g i i).val = 1 := by
  have e := congrArg (fun a => valAt' x _ (Units.val a)) (hL.g_self i)
  exact (valAt'_res x (le_inf le_rfl le_rfl) _ h).symm.trans (e.trans (valAt'_one x h))
theorem val_iso {L M : LB X} {w : LB.Iso L M} (hw : w.IsGen) (x : Sp ℂ ⟶ X) (j j' : M.ι) (i i' : L.ι)
    (hj : ⊤ ≤ x ⁻¹ᵁ M.U j) (hj' : ⊤ ≤ x ⁻¹ᵁ M.U j') (hi : ⊤ ≤ x ⁻¹ᵁ L.U i) (hi' : ⊤ ≤ x ⁻¹ᵁ L.U i') :
    valAt' x (M.U j ⊓ L.U i) (w.s (j, i)).val =
      valAt' x (M.U j ⊓ M.U j') (M.g j j').val * (valAt' x (L.U i ⊓ L.U i') (L.g i i').val)⁻¹ *
        valAt' x (M.U j' ⊓ L.U i') (w.s (j', i')).val := by
  have hm : ⊤ ≤ x ⁻¹ᵁ (M.U j ⊓ L.U i ⊓ (M.U j' ⊓ L.U i')) := by
    simp only [top_le_preimage_inf]; exact ⟨⟨hj, hi⟩, hj', hi'⟩
  have e := congrArg (fun a => valAt' x _ (Units.val a)) (hw (j, i) (j', i'))
  refine (valAt'_res x inf_le_left _ hm).symm.trans (e.trans ((valAt'_mul _ _ _ _).trans
    (congrArg₂ (· * ·) ((valAt'_mul _ _ _ _).trans (congrArg₂ (· * ·) ?_ ?_)) (valAt'_res x inf_le_right _ hm))))
  · exact valAt'_res x _ _ hm
  · exact (valAt'_units_inv x hm _).trans (congrArg _ (valAt'_res x _ _ hm))
theorem le_pull_iff (L : LB X) (φ : Y ⟶ X) (x : Sp ℂ ⟶ Y) (j : (L.pull φ).ι) :
    ⊤ ≤ x ⁻¹ᵁ (L.pull φ).U j ↔ ⊤ ≤ (x ≫ φ) ⁻¹ᵁ L.U (j PUnit.unit) := by
  rw [top_le_preimage_iff_mem, top_le_preimage_iff_mem]
  exact mem_pull
theorem val_pull_g (L : LB X) (φ : Y ⟶ X) (x : Sp ℂ ⟶ Y) (j j' : (L.pull φ).ι)
    (h : ⊤ ≤ x ⁻¹ᵁ ((L.pull φ).U j ⊓ (L.pull φ).U j')) :
    valAt' x ((L.pull φ).U j ⊓ (L.pull φ).U j') ((L.pull φ).g j j').val =
      valAt' (x ≫ φ) (L.U (j PUnit.unit) ⊓ L.U (j' PUnit.unit)) (L.g (j PUnit.unit) (j' PUnit.unit)).val := by
  refine (valAt'_units_prod x h _ _).trans ((Fintype.prod_unique _).trans ((valAt'_zpow x h _ _).trans
    ((zpow_one _).trans ?_)))
  exact (valAt'_res x _ _ h).trans (valAt'_comp x φ (L.U (j PUnit.unit) ⊓ L.U (j' PUnit.unit))
    (L.g (j PUnit.unit) (j' PUnit.unit)).val)
variable {K : Type} [Field K]
theorem le_spMap_iff (σ : K →+* ℂ) (V : (Sp K).Opens) : ⊤ ≤ spMap σ ⁻¹ᵁ V ↔ ⊤ ≤ V := by
  rw [top_le_preimage_iff_mem]
  refine ⟨fun h p _ => ?_, fun h => h trivial⟩
  rw [Subsingleton.elim (α := PrimeSpectrum K) p (spMap σ (default : PrimeSpectrum ℂ))]
  exact h
end Values
section Unif
variable {A : Over (Sp ℂ)} [GrpObj A] {L M : LB A.left} {g : ℕ}
theorem exists_chart_at (hL : L.IsLB) (x : Sp ℂ ⟶ A.left) : ∃ i, ⊤ ≤ x ⁻¹ᵁ L.U i :=
  (exists_chart hL (x (default : PrimeSpectrum ℂ))).imp fun _ h => (top_le_preimage_iff_mem _ _).2 h
theorem exists_frame (u : HolUnif A L g) (hL : L.IsLB) (hM : M.IsLB) {w : LB.Iso L M} (hw : w.IsGen) :
    ∃ fr : M.ι → (Fin g → ℂ) → ℂ, ∀ j i z, ⊤ ≤ (u.ex z).left ⁻¹ᵁ M.U j → ⊤ ≤ (u.ex z).left ⁻¹ᵁ L.U i →
      fr j z = valAt' (u.ex z).left (M.U j ⊓ L.U i) (w.s (j, i)).val * u.fr i z := by
  choose c hc using fun z => exists_chart_at hL (u.ex z).left
  refine ⟨fun j z => valAt' (u.ex z).left (M.U j ⊓ L.U (c z)) (w.s (j, c z)).val * u.fr (c z) z,
    fun j i z hj hi => ?_⟩
  have hm := (top_le_preimage_inf _ _ _).2 ⟨hi, hc z⟩
  have := valAt'_unit_ne_zero _ hm (L.g i (c z))
  rw [val_iso hw _ j j i (c z) hj hj hi (hc z), val_g_self hM _ j hj, u.fr_compat i (c z) z hm]
  field_simp
def carry (u : HolUnif A L g) (hL : L.IsLB) (hM : M.IsLB) {w : LB.Iso L M} (hw : w.IsGen) : HolUnif A M g where
  ex := u.ex
  ex_add := u.ex_add
  ex_onto := u.ex_onto
  Λ := u.Λ
  ker := u.ker
  discrete := u.discrete
  full := u.full
  hol := u.hol
  fr := (exists_frame u hL hM hw).choose
  fr_hol j z hz := by
    obtain ⟨i, hi⟩ := exists_chart_at hL (u.ex z).left
    have hn := (u.hol (M.U j ⊓ L.U i) 0).1.mem_nhds ((top_le_preimage_inf _ _ _).2 ⟨hz, hi⟩)
    refine ((((u.hol _ (w.s (j, i)).val).2.differentiableAt hn).mul
      ((u.fr_hol i).differentiableAt ((u.hol _ 0).1.mem_nhds hi))).congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [hn] with y hy
    exact (exists_frame u hL hM hw).choose_spec j i y (top_le_preimage_mono _ inf_le_left hy)
      (top_le_preimage_mono _ inf_le_right hy)
  fr_ne j z hz := by
    obtain ⟨i, hi⟩ := exists_chart_at hL (u.ex z).left
    rw [(exists_frame u hL hM hw).choose_spec j i z hz hi]
    exact mul_ne_zero (valAt'_unit_ne_zero _ ((top_le_preimage_inf _ _ _).2 ⟨hz, hi⟩) _) (u.fr_ne i z hi)
  fr_compat j j' z hz := by
    obtain ⟨i, hi⟩ := exists_chart_at hL (u.ex z).left
    obtain ⟨hj, hj'⟩ := (top_le_preimage_inf _ _ _).1 hz
    rw [(exists_frame u hL hM hw).choose_spec j i z hj hi, (exists_frame u hL hM hw).choose_spec j' i z hj' hi,
      val_iso hw _ j j' i i hj hj' hi hi, val_g_self hL _ i hi, inv_one, _root_.mul_one, _root_.mul_assoc]
end Unif
section Tangent
variable {A : Over (Sp ℂ)} [GrpObj A] {L : LB A.left} {g : ℕ} (u : HolUnif A L g)
variable {K : Type} [Field K] {σ : K →+* ℂ} {G : Over (Sp K)} [GrpObj G] {φ : A.left ⟶ G.left}
  {t : epsR K ⟶ G} {t' : epsR ℂ ⟶ A}
omit u
end Tangent
section Compare
variable {K₁ : Type} [Field K₁]
def pullPol (P : Out.PolAV (Sp K₁)) {σ : K₁ →+* ℂ} {A' : Over (Sp ℂ)} [GrpObj A'] {φ : A'.left ⟶ P.A.left}
    (h : IsGrpPullback A' P.A (spMap σ) φ) : Out.PolAV (Sp ℂ) where
  A := A'
  isAb := PolPull.isAbelianScheme_of_isGrpPullback P.isAb h
  g := P.g
  smoothDim := (smoothOfRelativeDimension_isStableUnderBaseChange _).of_isPullback h.1 P.smoothDim
  L := P.L.pull φ
  isLB := pull_isLB P.isLB φ
  rigid := PolBaseChange.rigidified_pull h P.rigid
  sym := PolBaseChange.sym_pull h P.sym
  ample := relAmple_pull h.1 P.isLB (pull_isLB P.isLB φ) ((isGen_iff _).1 (idIso_isGen (pull_isLB P.isLB φ))) ⊤
    (isAffineOpen_top _) (fun _ => trivial) P.ample
  ktriv := kTriv_pull h P.isLB (pull_isLB P.isLB φ) ((isGen_iff _).1 (idIso_isGen (pull_isLB P.isLB φ))) P.ktriv
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H}
def LetterNormAt (A₁ A₂ : Out.PolAV (Sp K₁)) (σ : K₁ →+* ℂ) :
    Option ((epsR K₁ ⟶ A₁.A) ⊕ (epsR K₁ ⟶ A₂.A)) → ℝ → Prop
  | none, v => v = 0
  | some (.inl t), v => IsTangent t ∧ t ≠ toUnit (epsR K₁) ≫ η[A₁.A] ∧ IsLieNormAt A₁ t σ v
  | some (.inr t), v => IsTangent t ∧ t ≠ toUnit (epsR K₁) ≫ η[A₂.A] ∧ IsLieNormAt A₂ t σ v
end Compare
section Conj
abbrev cj : Sp ℂ ⟶ Sp ℂ := spMap (starRingEnd ℂ)
theorem cj_cj : cj ≫ cj = 𝟙 (Sp ℂ) := by
  rw [← Spec.map_comp]
  refine Eq.trans ?_ (Spec.map_id (CommRingCat.of ℂ))
  congr 1
  ext a
  simp
instance : IsIso cj := ⟨cj, cj_cj, cj_cj⟩
theorem le_cj_iff {X : Scheme.{0}} (x : Sp ℂ ⟶ X) (U : X.Opens) : ⊤ ≤ (cj ≫ x) ⁻¹ᵁ U ↔ ⊤ ≤ x ⁻¹ᵁ U :=
  (top_le_preimage_comp _ _ _).trans (le_spMap_iff _ _)
theorem val_cj {X : Scheme.{0}} (x : Sp ℂ ⟶ X) (U : X.Opens) (f : Γ(X, U)) :
    valAt' (cj ≫ x) U f = star (valAt' x U f) := by
  by_cases h : ⊤ ≤ x ⁻¹ᵁ U
  · rw [TangentOrigin.valAt'_eq_evalPt _ _ ((le_cj_iff x U).2 h), TangentOrigin.valAt'_eq_evalPt _ _ h]
    exact TangentOrigin.evalPt_spMap_comp _ x U h _ f
  · rw [valAt'_of_not_le _ h, valAt'_of_not_le _ fun h' => h ((le_cj_iff x U).1 h'), star_zero]
variable {A A' : Over (Sp ℂ)} [GrpObj A] [GrpObj A'] {ψ : A'.left ⟶ A.left} (h : IsGrpPullback A' A cj ψ)
def cjPt (x : 𝟙_ (Over (Sp ℂ)) ⟶ A) : 𝟙_ (Over (Sp ℂ)) ⟶ A' :=
  Over.homMk (h.1.lift (cj ≫ (show Sp ℂ ⟶ _ from x.left)) (𝟙 _) (by
    rw [Category.assoc, show (show Sp ℂ ⟶ _ from x.left) ≫ A.hom = 𝟙 _ from Over.w x]
    simp)) (h.1.lift_snd _ _ _)
theorem cjPt_comp (x : 𝟙_ (Over (Sp ℂ)) ⟶ A) : (cjPt h x).left ≫ ψ = cj ≫ (show Sp ℂ ⟶ _ from x.left) :=
  h.1.lift_fst _ _ _
include h in
theorem pt_ext {x y : 𝟙_ (Over (Sp ℂ)) ⟶ A'} (e : x.left ≫ ψ = y.left ≫ ψ) : x = y :=
  Over.OverMorphism.ext (h.1.hom_ext e (by rw [Over.w, Over.w]))
theorem cjPt_mul (x y : 𝟙_ (Over (Sp ℂ)) ⟶ A) : cjPt h (x * y) = cjPt h x * cjPt h y := by
  let k : Over.mk ((𝟙_ (Over (Sp ℂ))).hom ≫ cj) ⟶ 𝟙_ (Over (Sp ℂ)) :=
    Over.homMk cj ((Category.comp_id _).trans (Category.id_comp _).symm)
  refine pt_ext h ((cjPt_comp h _).trans ?_)
  rw [← h.2 _ (cjPt h x) (cjPt h y) (k ≫ x) (k ≫ y) (cjPt_comp h x).symm (cjPt_comp h y).symm, ← MonObj.comp_mul]
  rfl
theorem cjPt_injective : Function.Injective (cjPt h) := fun x y e => by
  have := (cjPt_comp h x).symm.trans ((congrArg (·.left ≫ ψ) e).trans (cjPt_comp h y))
  exact Over.OverMorphism.ext ((cancel_epi cj).1 this)
theorem cjPt_surjective : Function.Surjective (cjPt h) := fun y => by
  refine ⟨Over.homMk (cj ≫ (show Sp ℂ ⟶ _ from y.left) ≫ ψ) ?_, pt_ext h ((cjPt_comp h _).trans ?_)⟩
  · rw [Category.assoc, Category.assoc, h.1.w, ← Category.assoc (show Sp ℂ ⟶ _ from y.left),
      show (show Sp ℂ ⟶ _ from y.left) ≫ A'.hom = 𝟙 _ from Over.w y, Category.id_comp]
    exact cj_cj
  · change cj ≫ cj ≫ _ = _
    rw [← Category.assoc, cj_cj, Category.id_comp]
theorem cjPt_one : cjPt h 1 = 1 := by
  have := cjPt_mul h 1 1
  rw [_root_.mul_one] at this
  exact left_eq_mul.1 this
include h in
theorem isIso_of_cj : IsIso ψ := h.1.isIso_fst_of_isIso
theorem cjPt_left (x : 𝟙_ (Over (Sp ℂ)) ⟶ A) :
    haveI := isIso_of_cj h
    (cjPt h x).left = cj ≫ (show Sp ℂ ⟶ _ from x.left) ≫ inv ψ := by
  haveI := isIso_of_cj h
  rw [← Category.assoc, ← cjPt_comp h x]
  exact ((Category.assoc _ _ _).trans (by rw [IsIso.hom_inv_id, Category.comp_id])).symm
variable {X : Scheme.{0}} {L : LB X} {φ : A.left ⟶ X} {g : ℕ} (u : HolUnif A (L.pull φ) g)
theorem differentiableOn_star {F : (Fin g → ℂ) → ℂ} {S : Set (Fin g → ℂ)} (hS : IsOpen S) (hF : DifferentiableOn ℂ F S) :
    DifferentiableOn ℂ (fun z => star (F (star z))) {z | star z ∈ S} := fun z hz => by
  have := (hF.differentiableAt (hS.mem_nhds hz)).star_star
  rw [star_star] at this
  exact this.differentiableWithinAt
theorem cj_le_iff (x : 𝟙_ (Over (Sp ℂ)) ⟶ A) (U : A'.left.Opens) :
    haveI := isIso_of_cj h
    ⊤ ≤ (cjPt h x).left ⁻¹ᵁ U ↔ ⊤ ≤ x.left ⁻¹ᵁ (inv ψ ⁻¹ᵁ U) := by
  rw [cjPt_left]
  exact (le_cj_iff _ _).trans (top_le_preimage_comp _ _ _)
theorem cj_val (x : 𝟙_ (Over (Sp ℂ)) ⟶ A) (U : A'.left.Opens) (f : Γ(A'.left, U)) :
    haveI := isIso_of_cj h
    valAt' (cjPt h x).left U f = star (valAt' x.left (inv ψ ⁻¹ᵁ U) (((inv ψ).app U).hom f)) := by
  rw [cjPt_left]
  exact (val_cj _ _ _).trans (congrArg _ (valAt'_comp _ _ _ _).symm)
theorem cjPt_comp' (x : 𝟙_ (Over (Sp ℂ)) ⟶ A) :
    (cjPt h x).left ≫ ψ ≫ φ = cj ≫ (show Sp ℂ ⟶ _ from x.left) ≫ φ := by
  rw [← Category.assoc, cjPt_comp, Category.assoc]
theorem cj_le_pull (x : 𝟙_ (Over (Sp ℂ)) ⟶ A) (j : PUnit → L.ι) :
    ⊤ ≤ (cjPt h x).left ⁻¹ᵁ (L.pull (ψ ≫ φ)).U j ↔ ⊤ ≤ x.left ⁻¹ᵁ (L.pull φ).U j := by
  refine (le_pull_iff L _ _ j).trans (Iff.trans ?_ (le_pull_iff L φ x.left j).symm)
  rw [cjPt_comp']
  exact le_cj_iff _ _
def cjUnif : HolUnif A' (L.pull (ψ ≫ φ)) g where
  ex z := cjPt h (u.ex (star z))
  ex_add z w := by rw [star_add, u.ex_add, cjPt_mul]
  ex_onto := (cjPt_surjective h).comp (u.ex_onto.comp star_involutive.surjective)
  Λ := ZLattice.comap ℝ u.Λ (starL' ℝ (A := Fin g → ℂ)).toLinearMap
  ker z := by
    rw [← cjPt_one h, (cjPt_injective h).eq_iff, u.ker]
    rfl
  discrete := by
    have := u.discrete
    infer_instance
  full := by
    have := u.discrete
    have : IsZLattice ℝ u.Λ := ⟨u.full⟩
    exact IsZLattice.span_top
  hol U f := by
    haveI := isIso_of_cj h
    simp only [cj_le_iff, cj_val]
    exact ⟨(u.hol _ (((inv ψ).app U).hom f)).1.preimage continuous_star,
      differentiableOn_star (u.hol _ (((inv ψ).app U).hom f)).1 (u.hol _ _).2⟩
  fr j z := star (u.fr j (star z))
  fr_hol j := by
    simp only [cj_le_pull h _ j]
    exact differentiableOn_star (u.hol _ 0).1 (u.fr_hol j)
  fr_ne j z hz := star_ne_zero.2 (u.fr_ne j _ ((cj_le_pull h _ j).1 hz))
  fr_compat j j' z hz := by
    obtain ⟨hj, hj'⟩ := (top_le_preimage_inf _ _ _).1 hz
    have hm := (top_le_preimage_inf _ _ _).2 ⟨(cj_le_pull h _ j).1 hj, (cj_le_pull h _ j').1 hj'⟩
    rw [u.fr_compat j j' _ hm, val_pull_g L _ _ j j' hz, val_pull_g L φ _ j j' hm, star_mul', cjPt_comp', val_cj]
variable {K₁ : Type} [Field K₁]
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H}
end Conj
end GlobalTheory.ArchMetricCompare



-- Prove2me | solution 1 for GlobalTheory.T.root_origin_coords_over_field
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:31:42.015594+00:00
-- url     : https://prove2.me/submissions/8793e11d-6008-4c82-9fca-6c3f48dc4a9e

import Mathlib
import Definitions.hex_1f.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootOriginCoordsOverField
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_97.hex_d7.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatLineGenerator
import Definitions.hex_99.hex_a0.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CardComapMulFinsumEqFinsumFibres
import Definitions.hex_a5.hex_94.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootOriginCoordsOverFieldStatement
import Theorems.hex_56.hex_e3.Thm_GlobalTheory_CompanionTheory_Ar_Chg_DegBlock_exists_count
import Theorems.hex_d0.hex_5a.Thm_GlobalTheory_CompanionTheory_Ar_Chg_DegBlock_exists_local_section
import Theorems.hex_a4.hex_db.Thm_GlobalTheory_CompanionTheory_Ar_Chg_DegBlock_imageZ_eq
import Theorems.hex_7f.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_Chg_DegBlock_not_mem_mcPts_top
import Theorems.hex_96.hex_c5.Thm_GlobalTheory_CompanionTheory_Ar_Chg_DegBlock_sameOrbit_restr
import Theorems.hex_7e.hex_f2.Thm_GlobalTheory_CompanionTheory_Ar_Chg_coordsAt_orbit
import Theorems.hex_9b.hex_ba.Thm_GlobalTheory_CompanionTheory_Ar_Chg_isBlockMap_blkV
import Theorems.hex_65.hex_b0.Thm_GlobalTheory_CompanionTheory_Ar_Chg_isConj_pull
import Theorems.hex_19.hex_6b.Thm_GlobalTheory_CompanionTheory_Ar_Chg_isConj_tensor
import Theorems.hex_ab.hex_1d.Thm_GlobalTheory_CompanionTheory_Ar_Chg_isSmoothHerm_corr
import Theorems.hex_55.hex_d7.Thm_GlobalTheory_CompanionTheory_Ar_Chg_isSmoothHerm_pull
import Theorems.hex_ef.hex_00.Thm_GlobalTheory_CompanionTheory_Ar_Chg_log_stepLine
import Theorems.hex_ef.hex_37.Thm_GlobalTheory_CompanionTheory_Ar_Chg_log_sub_orbit
import Theorems.hex_f5.hex_80.Thm_GlobalTheory_CompanionTheory_Ar_Chg_log_sum_orbit
import Theorems.hex_75.hex_1b.Thm_GlobalTheory_CompanionTheory_Ar_Chg_log_tensor_pull
import Theorems.hex_76.hex_05.Thm_GlobalTheory_CompanionTheory_Ar_Chg_mCoordIdeal_le_imageZ
import Theorems.hex_3d.hex_7e.Thm_GlobalTheory_CompanionTheory_Ar_Chg_mem_abLocus_iff
import Theorems.hex_ab.hex_f2.Thm_GlobalTheory_CompanionTheory_Ar_Chg_mem_mcPts_restr
import Theorems.hex_da.hex_b2.Thm_GlobalTheory_CompanionTheory_Ar_Chg_pullDeg_neg_sum
import Theorems.hex_6b.hex_82.Thm_GlobalTheory_CompanionTheory_Ar_Chg_restr_ne
import Theorems.hex_2e.hex_fe.Thm_GlobalTheory_T_complex_points_iff_centres
import Theorems.hex_76.hex_db.Thm_GlobalTheory_T_degree_reindexed_coords
import Theorems.hex_53.hex_e1.Thm_GlobalTheory_T_dominating_coords_reindexed
import Theorems.hex_31.hex_66.Thm_GlobalTheory_T_dominating_regular_push
import Theorems.hex_c9.hex_e7.Thm_GlobalTheory_T_exists_analytic_log_resolution
import Theorems.hex_e7.hex_47.Thm_GlobalTheory_T_flat_on_log_resolution_corr
import Theorems.hex_fd.hex_29.Thm_GlobalTheory_T_hodge_comp_descent_fifth
import Theorems.hex_5d.hex_c5.Thm_GlobalTheory_T_hodge_comp_descent_first
import Theorems.hex_78.hex_1d.Thm_GlobalTheory_T_hodge_comp_descent_fourth
import Theorems.hex_2b.hex_63.Thm_GlobalTheory_T_hodge_comp_descent_second
import Theorems.hex_85.hex_ee.Thm_GlobalTheory_T_hodge_comp_descent_third
import Theorems.hex_c7.hex_25.Thm_GlobalTheory_T_hodge_cpt_birational_arith_var
import Theorems.hex_b3.hex_00.Thm_GlobalTheory_T_holomorphic_degree_composition
import Theorems.hex_a3.hex_32.Thm_GlobalTheory_T_log_resolution_compatible_pullback
import Theorems.hex_11.hex_53.Thm_GlobalTheory_T_log_resolution_functorial_holomorphic
import Theorems.hex_f7.hex_ab.Thm_GlobalTheory_T_log_resolution_potential_pullback
import Theorems.hex_d4.hex_bf.Thm_GlobalTheory_T_positive_homogeneous_potential
import Theorems.hex_02.hex_c1.Thm_GlobalTheory_T_root_origin_coord_field
import Theorems.hex_19.hex_2f.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Chg_DegBlock_eval_map_rename__149aa69228a4
import Theorems.hex_fd.hex_e7.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Chg_DegBlock_holoMap_id__e0ce5d1d9d2e
import Theorems.hex_b7.hex_b4.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Chg_DegBlock_isMultiHomog_mul__65f46f5d130b
import Theorems.hex_17.hex_82.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Chg_DegBlock_isMultiHomog_rename__51c612259e66
import Theorems.hex_2e.hex_69.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Chg_DegBlock_sameOrbit_symm__d815d1057db1
import Theorems.hex_12.hex_3c.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Chg_DegBlock_sameOrbit_trans__c8562bf4ffca
import Theorems.hex_67.hex_6d.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Chg_dualMap_comp__a3cb465c9404
import Theorems.hex_d8.hex_19.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Chg_finrank_comp__207a073207b8
import Theorems.hex_a1.hex_21.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Chg_spMap_comp__848623ba2e37
import Theorems.hex_8f.hex_39.Thm_ReciprocityTheory_AnForm_M_isDegreeOff_id
import Theorems.hex_53.hex_d0.Thm_ReciprocityTheory_ChartRestriction_G_Geo_eval_smul_homog
import Theorems.hex_c8.hex_01.Thm_ReciprocityTheory_ChartRestriction_G_Geo_isSmoothHerm_tensor
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.Chg
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap pullDeg)
open ReciprocityTheory.ChartRestriction.G.AI.I4 (imageZ IsPullHerm)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter (pullHerm)
open MvPolynomial GroundTheory.Heights₂.Heights.Inter
open scoped Classical
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Chg.DegBlock
variable {K₀ K : Type} [Fintype K₀] [Fintype K] {J₀ : K₀ → Type} {J : K → Type} [∀ k, Fintype (J₀ k)] [∀ k, Fintype (J k)]
theorem isDegreeOff_of_block : ∀ (K₀ K : Type) [Fintype K₀] [Fintype K] (J₀ : K₀ → Type) (J : K → Type) [∀ k, Fintype (J₀ k)] [∀ k, Fintype (J k)] (Ω₀ Ω : Type) [Field Ω₀] [Field Ω] [CharZero Ω] (y₀ : (Σ k, J₀ k) → Ω₀) (y : (Σ k, J k) → Ω) (bk : K₀ → K) (bx : ∀ k, J₀ k ≃ J (bk k)) (i : Ω₀ →+* Ω) (D d : ℕ) (R₀ : AnLogRes (mCoordIdeal y₀) ⊤ D) (R : AnLogRes (mCoordIdeal y) ⊤ D) (h : R.X → R₀.X), Function.Injective bk → (∀ k a, y ⟨bk k, bx k a⟩ = i (y₀ ⟨k, a⟩)) → IsArithVar (mCoordIdeal y₀) (D + 1) → IsArithVar (mCoordIdeal y) (D + 1) → Birational y₀ → Birational y → HoloMap R.A R₀.A h → (∀ x, SameOrbit (R₀.lift (h x) (h x)) (fun p => R.lift x x (blkV bk bx p))) → (letI := i.toAlgebra; Module.finrank Ω₀ Ω = d) → 0 < d → ∃ br : Set R₀.X, IsDegreeOff R₀.A R.A h d br := by
  intro K₀ K _ _ J₀ J _ _ Ω₀ Ω _ _ _ y₀ y bk bx i D d R₀ R h hbk hy hA₀ hA hB₀ hB hh hlift hfin hd
  have hv : IsBlockMap bk (blkV bk bx) := isBlockMap_blkV bx hbk
  have hprime : (mCoordIdeal y₀).IsPrime := hA₀.2.1.1
  have himg := imageZ_eq i bx hbk hy
  obtain ⟨G₁, a₁, hG₁, hG₁n, hcount⟩ := exists_count y₀ y bk bx i D d hbk hy hA₀ hA hB₀ hB hfin hd
  obtain ⟨G₂, a₂, hG₂, hG₂n, hloc⟩ := exists_local_section y₀ y bk bx i d hy hprime hB₀ hfin hd
  have hGn : G₁ * G₂ ∉ mCoordIdeal y₀ := fun hm => (hprime.mem_or_mem hm).elim hG₁n hG₂n
  have hGh : IsMultiHomog (G₁ * G₂) (a₁ + a₂) := isMultiHomog_mul' hG₁ hG₂
  have hev : ∀ w : (Σ k, J₀ k) → ℂ, eval w (map (Int.castRingHom ℂ) (G₁ * G₂)) ≠ 0 →
      eval w (map (Int.castRingHom ℂ) G₁) ≠ 0 ∧ eval w (map (Int.castRingHom ℂ) G₂) ≠ 0 := by
    intro w hw
    simp only [map_mul] at hw
    exact ⟨fun h => hw (by rw [h]; simp), fun h => hw (by rw [h]; simp)⟩
  have hrn : rename (blkV bk bx) (G₁ * G₂) ∉ mCoordIdeal y := fun hm =>
    hGn (himg ▸ (show G₁ * G₂ ∈ imageZ (blkV bk bx) (mCoordIdeal y) from hm))
  refine ⟨_, GlobalTheory.T.log_resolution_compatible_pullback K₀ J₀ K J (mCoordIdeal y₀) ⊤ (mCoordIdeal y) ⊤ D R₀.X R₀.A R₀ id R h
    (fun z w => SameOrbit (fun p => z (blkV bk bx p)) w) (G₁ * G₂) (rename (blkV bk bx) (G₁ * G₂)) (a₁ + a₂)
    (Function.extend bk (a₁ + a₂) 0) d rfl hA₀ hA (holoMap_id' R₀.A) (isDegreeOff_id R₀.A) hh hGh hGn
    (isMultiHomog_rename' hv hGh) hrn
    (fun z z₁ w w₁ hr h1 h2 => sameOrbit_trans' (sameOrbit_restr bx h1)
      (sameOrbit_trans' hr (sameOrbit_symm' h2))) ?_ ?_ ?_ ?_ ?_ ?_⟩
  · intro x x₀ e
    have e' : x₀ = h x := e
    subst e'
    exact sameOrbit_symm' (hlift x)
  · intro x x₀ hr
    exact R₀.inj x₀ (h x) (not_mem_mcPts_top _) (sameOrbit_trans' (sameOrbit_symm' hr) (sameOrbit_symm' (hlift x)))
  · intro w hw h0
    exact hcount w hw (hev w h0).1
  · intro z hz hzJ
    exact absurd hzJ (not_mem_mcPts_top z)
  · intro z hz w hw hr h0
    rw [eval_map_rename']
    obtain ⟨c, hc, e⟩ := hr
    rw [e, ReciprocityTheory.ChartRestriction.G.Geo.eval_smul_homog _ _ hGh, h0, mul_zero]
  · intro z hz w₀ hw₀ hr h0
    exact hloc z hz w₀ hw₀ hr (hev w₀ h0).2
end GlobalTheory.CompanionTheory.Ar.Chg.DegBlock
end
end
section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.Chg
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap pullDeg)
open ReciprocityTheory.ChartRestriction.G.AI.I4 (imageZ IsPullHerm)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter (pullHerm)
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.log_resolution_reindexed : ∀ (K₀ K : Type) [Fintype K₀] [Fintype K] (J₀ : K₀ → Type) (J : K → Type) [∀ k, Fintype (J₀ k)] [∀ k, Fintype (J k)] (Ω₀ Ω : Type) [Field Ω₀] [Field Ω] [CharZero Ω] (y₀ : (Σ k, J₀ k) → Ω₀) (y : (Σ k, J k) → Ω) (bk : K₀ → K) (bx : ∀ k, J₀ k ≃ J (bk k)) (i : Ω₀ →+* Ω) (D d : ℕ) (R₀ : AnLogRes (mCoordIdeal y₀) ⊤ D) (R : AnLogRes (mCoordIdeal y) ⊤ D) (h : R.X → R₀.X), Function.Injective bk → (∀ k a, y ⟨bk k, bx k a⟩ = i (y₀ ⟨k, a⟩)) → IsArithVar (mCoordIdeal y₀) (D + 1) → IsArithVar (mCoordIdeal y) (D + 1) → Birational y₀ → Birational y → HoloMap R.A R₀.A h → (∀ x, SameOrbit (R₀.lift (h x) (h x)) (fun p => R.lift x x (blkV bk bx p))) → (letI := i.toAlgebra; Module.finrank Ω₀ Ω = d) → 0 < d → ∃ br : Set R₀.X, IsDegreeOff R₀.A R.A h d br := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Chg.DegBlock.isDegreeOff_of_block | exact GlobalTheory.CompanionTheory.Ar.Chg.DegBlock.isDegreeOff_of_block | (intros; apply GlobalTheory.CompanionTheory.Ar.Chg.DegBlock.isDegreeOff_of_block <;> assumption)
end
section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.Chg
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap pullDeg)
open ReciprocityTheory.ChartRestriction.G.AI.I4 (imageZ IsPullHerm)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter (pullHerm)
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar
theorem root_model_on_cover : Top.Given → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Tor.Level H) (Xo : Moduli D l) (c : Coeff l) (Y : Model Xo c (algebraMap (𝓞 c.F) c.F)) (Sys : PB.AnSys (Top.dimFl (CMType H) (D.p + D.q)) (Option (RootIx D))) (Fx : FixedData Y Sys) (R : Top.RootModel (CMType H) (D.p + D.q)) (o : RootOrigin Y ∅ R Fx) (S : Finset ℕ) (Ω : Type) [Field Ω] [CharZero Ω] (K : Type) [Fintype K] (J : K → Type) [∀ k, Fintype (J k)] (y : (Σ k, J k) → Ω) (bk : R.K → K) (bx : ∀ k, R.ι k ≃ J (bk k)) (i : R.Ω →+* Ω) (𝔐 : HodgeCpt Y S y) (h : 𝔐.X ⟶ o.𝔐.X) (Fl : 𝔐.Flag) (xdeg : RootIx D → K → ℤ) (e : RootIx D → Ω), o.Fl.deg = 1 → Cmp.IsEmbedded o.Re.R.A R.P o.Re.R.U o.Re.R.lift → Function.Bijective o.Re.π → Function.Injective bk → (∀ k a, y ⟨bk k, bx k a⟩ = i (R.y ⟨k, a⟩)) → GlobalTheory.CompanionTheory.Ar.Dominates 𝔐.ξ o.𝔐.ξ h i → 𝔐.f = h ≫ o.𝔐.f → 𝔐.cst = i.comp o.𝔐.cst → (∀ s a, (𝔐.M.pt (Fl.b s a)).left ≫ 𝔐.m.φ = spMap (dualMap i) ≫ (o.𝔐.M.pt (o.Fl.b s a)).left ≫ o.𝔐.m.φ) → (letI := i.toAlgebra; Module.finrank R.Ω Ω = Fl.deg) → Fl.RootLines xdeg e → 𝔐.OmVB → SmoothGenericFibreM y → ∃ (RM : Top.RootModel (CMType H) (D.p + D.q)) (o' : RootOrigin Y S RM Fx), o'.𝔐.OmVB ∧ o'.𝔐.R = 𝔐.R ∧ o'.Re.J = ⊤ ∧ ∃ _ : Algebra ℚ RM.Ω, SmoothGenericFibreM RM.y := by
  intro hG E _ _ _ H D l Xo c Y Sys Fx R o S Ω _ _ K _ J _ y bk bx i 𝔐 h Fl xdeg e hdeg1 hemb hbij hbk hy hd hf hcst
    hfl hfin hlines hom hsm
  have hβ : Function.Injective (algebraMap (𝓞 c.F) c.F) := RingOfIntegers.coe_injective
  have hv := isBlockMap_blkV bx hbk
  haveI : Nonempty K := ⟨bk o.k₀⟩
  obtain ⟨hbir, harith⟩ := GlobalTheory.T.hodge_cpt_birational_arith_var E H D l Xo c _ _ Y S Ω K J y 𝔐 Fl hβ
  have harith' : IsArithVar (mCoordIdeal y) (Top.dimFl (CMType H) (D.p + D.q) + 1) := harith
  obtain ⟨R'⟩ := GlobalTheory.T.exists_analytic_log_resolution K J Ω y _ harith' hsm
  have hP₀ : ¬ (⊤ : Ideal (MRing R.ι)) ≤ mCoordIdeal R.y := fun h' =>
    R.arith.2.1.1.ne_top (top_le_iff.1 h')
  have hle : mCoordIdeal R.y ≤ imageZ (blkV bk bx) (mCoordIdeal y) := mCoordIdeal_le_imageZ i bx hy
  let R₀ : AnLogRes (mCoordIdeal R.y) ⊤ (Top.dimFl (CMType H) (D.p + D.q)) := withTop o.Re.R hP₀ hemb
  obtain ⟨hh, hholo, horb⟩ := GlobalTheory.T.log_resolution_functorial_holomorphic R.K R.ι K J bk (blkV bk bx) (mCoordIdeal R.y) (mCoordIdeal y) ⊤ _ _ R₀ R' hv hle
  have hdpos : 0 < Fl.deg := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, h0, -⟩ := Fl.generic
    exact h0
  obtain ⟨br₀, hdeg₀⟩ := GlobalTheory.T.log_resolution_reindexed R.K K R.ι J R.Ω Ω R.y y bk bx i _ Fl.deg R₀ R' hh hbk hy R.arith harith'
    R.birational hbir hholo horb hfin hdpos
  obtain ⟨hholoπ, hdeg⟩ := GlobalTheory.T.holomorphic_degree_composition _ Fl.deg Sys.X o.Re.R.X R'.X Sys.A o.Re.R.A R'.A o.Re.π hh br₀ o.Re.holo hbij
    hholo hdeg₀
  obtain ⟨hreg, hrefl, hval⟩ := GlobalTheory.T.dominating_regular_push 𝔐.X o.𝔐.X Ω R.Ω 𝔐.ξ o.𝔐.ξ h i hd 𝔐.tie.gen
  have hval' : ∀ (z : Spec (CommRingCat.of ℂ) ⟶ 𝔐.X) (a : R.Ω) (r : ℂ), ValAt o.𝔐.ξ (z ≫ h) a r → ValAt 𝔐.ξ z (i a) r :=
    fun z a r => hval z a r (𝔐.all _)
  have hco := GlobalTheory.T.dominating_coords_reindexed 𝔐.X o.𝔐.X Ω R.Ω 𝔐.ξ o.𝔐.ξ h i R.K K R.ι J R.y y bk bx hd o.𝔐.tie 𝔐.all hy hval'
  have hcov : IsCovOf o.𝔐 𝔐 i h := ⟨hd, hf, hcst⟩
  obtain ⟨j, hj1, hj2, hj3, hj4, hj5⟩ := GlobalTheory.T.hodge_comp_descent_first E H D l Xo c _ _ Y ∅ S R.Ω Ω R.K K R.ι J R.y y o.𝔐 𝔐 i h hd o.Fl Fl hβ hcov hfl
  have hgen : GenPull o.Fl Fl i hd :=
    GlobalTheory.T.hodge_comp_descent_second E H D l Xo c _ _ Y ∅ S R.Ω Ω R.K K R.ι J R.y y o.𝔐 𝔐 i h hd o.Fl Fl j hreg hj1 hj2 hj3 hj4
  have hnorm : NormPull o.Fl Fl i h :=
    GlobalTheory.T.hodge_comp_descent_third E H D l Xo c _ _ Y ∅ S R.Ω Ω R.K K R.ι J R.y y o.𝔐 𝔐 i h hd o.Fl Fl j inferInstance hreg hj1 hj2 hj3 hj4 hj5
  have hab := mem_abLocus_iff o.𝔐 𝔐 h hf
  have hT : ∀ r : RootIx D, ∃ T : HermLine J, T.a = xdeg r - pullDeg bk (R.xdeg r) ∧ IsSmoothHerm T ∧
      IsConjInvariantH T ∧ IsFlatOn R' T ∧ IsRatio 𝔐.ξ y R.y bk bx i (xdeg r) (R.xdeg r) (e r) (o.e r) T.h := by
    intro r
    have hu := GlobalTheory.T.hodge_comp_descent_fourth E H D l Xo c _ _ Y ∅ S R.Ω Ω R.K K R.ι J R.y y o.𝔐 𝔐 i h hd o.Fl Fl bk bx (xdeg r) (R.xdeg r)
      (e r) (o.e r) r hβ inferInstance hy hgen (o.lines r) (hlines r) hrefl hreg hco
    obtain ⟨φ, h1, h2, h3, h4, h5⟩ := GlobalTheory.T.degree_reindexed_coords 𝔐.X Ω R.Ω 𝔐.ξ i R.K K R.ι J R.y y bk bx (xdeg r) (R.xdeg r) (e r) (o.e r)
      𝔐.tie 𝔐.all hbk hy hu
    obtain ⟨T, t1, t2, t3, t4, t5⟩ := GlobalTheory.T.positive_homogeneous_potential K J _ _ R' _ φ h1 h2 h3 h4
    refine ⟨T, t1, t2, t3, t5, fun z w hw c c₀ hc hc₀ => ?_⟩
    have hm : w ∈ mcPts (mCoordIdeal y) := (GlobalTheory.T.complex_points_iff_centres 𝔐.X Ω 𝔐.ξ K J y 𝔐.tie w).2 ⟨z, 𝔐.all _, hw⟩
    rw [t4 w hm]
    exact h5 z w hw c c₀ hc hc₀
  choose T hTa hTs hTc hTf hTr using hT
  have hmem : ∀ z ∈ mcPts (mCoordIdeal y), (fun p => z (blkV bk bx p)) ∈ mcPts (mCoordIdeal R.y) :=
    fun z hz => mem_mcPts_restr hv hle hz
  have hlift : ∀ x, ∀ k, ∃ a, R'.lift x x ⟨k, a⟩ ≠ 0 := fun x => (R'.mem x x (R'.mem_U x)).1
  have hlift₀ : ∀ x k, ∃ a, R'.lift x x (blkV bk bx ⟨k, a⟩) ≠ 0 := fun x => restr_ne hv (hlift x)
  have horb' : ∀ x, SameOrbit (o.Re.R.lift (hh x) (hh x)) (fun p => R'.lift x x (blkV bk bx p)) := horb
  let RM : Top.RootModel (CMType H) (D.p + D.q) :=
    { K := K, «ι» := J, Ω := Ω, y := y, arith := harith', birational := hbir, xdeg := xdeg
      x := fun t r => (pullHerm hv (R.x t r)).tensor (T r)
      x_deg := fun t r => by
        show pullDeg bk (R.x t r).a + (T r).a = xdeg r
        rw [R.x_deg, hTa]
        abel
      x_smooth := fun t r => isSmoothHerm_tensor (isSmoothHerm_pull hv (R.x_smooth t r)) (hTs r)
      x_conj := fun t r => isConj_tensor (isConj_pull hv (R.x_conj t r)) (hTc r)
      kA := R.kA, kA_pos := R.kA_pos
      A := pullHerm hv R.A
      A_smooth := isSmoothHerm_pull hv R.A_smooth
      A_conj := isConj_pull hv R.A_conj
      δ := Module.finrank ℚ c.F * Fl.deg
      δ_pos := Nat.mul_pos (Nat.pos_of_ne_zero fun h0 => by
        have h1 := R.δ_pos
        rw [o.δ_eq, h0, zero_mul] at h1
        exact lt_irrefl _ h1) hdpos }
  let Re' : PB.Realis Sys (mCoordIdeal y) :=
    { arith := harith', J := ⊤, R := R', π := o.Re.π ∘ hh, holo := hholoπ, deg := Fl.deg, deg_pos := hdpos
      br := o.Re.π '' br₀, degree := hdeg
      ref := fun a => (pullHerm hv (o.Re.ref a)).tensor (corr T a)
      ref_smooth := fun a => isSmoothHerm_tensor (isSmoothHerm_pull hv (o.Re.ref_smooth a)) (isSmoothHerm_corr hTs a)
      ref_pot := fun a => GlobalTheory.T.log_resolution_potential_pullback R.K K R.ι J bk (blkV bk bx) _ _ _ _ _ o.Re.R R' Sys.X Sys.A (Sys.th a) (o.Re.ref a)
        (corr T a) o.Re.π o.Re.holo hh hv hholoπ.1 hholo horb' (o.Re.ref_pot a) (GlobalTheory.T.flat_on_log_resolution_corr K J _ _ _ R' _ _ T hTf a)
      line := fun a t => (pullHerm hv (o.Re.line a t)).tensor (corr T a)
      line_deg := fun a t => by
        show pullDeg bk (o.Re.line a t).a + (corr T a).a = pullDeg bk (o.Re.ref a).a + (corr T a).a
        rw [o.Re.line_deg]
      line_smooth := fun a t h0 h1 => isSmoothHerm_tensor (isSmoothHerm_pull hv (o.Re.line_smooth a t h0 h1))
        (isSmoothHerm_corr hTs a)
      line_eq := fun a t h0 h1 x => by
        have e1 := o.Re.line_eq a t h0 h1 (hh x)
        have e2 := log_sub_orbit (o.Re.line_deg a t) (horb' x) (hlift₀ x)
        rw [log_tensor_pull hv _ _ (hlift x), log_tensor_pull hv _ _ (hlift x)]
        show _ = _ + Sys.phT a t (o.Re.π (hh x))
        linarith }
  have hsing : ∀ r, ((pullHerm hv (o.sing r)).tensor (T r)).a = xdeg r := fun r => by
    show pullDeg bk (o.sing r).a + (T r).a = xdeg r
    rw [o.sing_deg, hTa]
    abel
  have hInt : ∀ z : Spec (CommRingCat.of ℂ) ⟶ 𝔐.X, 𝔐.Interior z ↔ o.𝔐.Interior (z ≫ h) := fun z => hab (centre z)
  let o' : RootOrigin Y S RM Fx :=
    { 𝔐 := 𝔐, Fl := Fl, g := i.comp o.g
      g_over := by
        have hd' : 𝔐.ξ ≫ h = spMap i ≫ o.𝔐.ξ := hd
        rw [hf, ← Category.assoc, hd', Category.assoc, o.g_over, spMap_comp', Category.assoc]
      g_flag := fun s a => by
        rw [hfl s a, o.g_flag s a, dualMap_comp', spMap_comp', Category.assoc]
      g_deg := by
        have e1 := finrank_comp' o.g i
        have e2 := o.g_deg
        rw [hdeg1] at e2
        rw [e2, _root_.one_mul] at e1
        exact e1.trans hfin
      g_const := fun a ha => by
        obtain ⟨b, hb⟩ := o.g_const a ha
        exact ⟨b, by rw [hcst]; simp [hb]⟩
      δ_eq := rfl
      e := e, lines := hlines
      sing := fun r => (pullHerm hv (o.sing r)).tensor (T r)
      sing_deg := hsing
      hodge := fun r => GlobalTheory.T.hodge_comp_descent_fifth E H D l Xo c _ _ Y ∅ S R.Ω Ω R.K K R.ι J R.y y o.𝔐 𝔐 i h hd o.Fl Fl bk bx hv r (xdeg r)
        (R.xdeg r) (e r) (o.e r) (o.sing r) (T r) hβ inferInstance hy hgen hnorm hval' hco (fun z => (hInt z).1) (hlines r).1
        (o.sing_deg r) (hTa r) (hTr r) (o.hodge r)
      k₀ := bk o.k₀
      ix := o.ix.trans (bx o.k₀)
      y_eq := fun a => by
        show y ⟨bk o.k₀, bx o.k₀ (o.ix a)⟩ = i (o.g (Fx.yf a))
        rw [hy, o.y_eq]
      kA_eq := o.kA_eq
      A_deg := by
        constructor
        · show pullDeg bk R.A.a (bk o.k₀) = 1
          rw [pullDeg, hbk.extend_apply]
          exact o.A_deg.1
        · intro k hk
          show pullDeg bk R.A.a k = 0
          by_cases h' : ∃ a, bk a = k
          · obtain ⟨a, rfl⟩ := h'
            rw [pullDeg, hbk.extend_apply]
            exact o.A_deg.2 a fun e' => hk (by rw [e'])
          · rw [pullDeg, Function.extend_apply' _ _ _ h']
            rfl
      A_h := fun z hz => o.A_h _ (hmem z hz)
      eff := GlobalTheory.T.root_origin_coord_field E H D l Xo c _ _ Y Sys Fx R ∅ S o Ω K J y bk bx 𝔐 i h hd Fl xdeg e hy hgen hlines hrefl hreg hab
      Re := Re', Re_deg := rfl
      π_pt := fun x => by
        obtain ⟨a₀, ha₀⟩ := o.π_pt (hh x)
        obtain ⟨c', hc', hw⟩ := horb' x
        refine ⟨(c' o.k₀)⁻¹ * a₀, funext fun i' => ?_⟩
        have e1 := congrFun ha₀ i'
        simp only [Pi.smul_apply, smul_eq_mul] at e1
        rw [hw] at e1
        have e2 : c' o.k₀ * R'.lift x x ⟨bk o.k₀, bx o.k₀ (o.ix i')⟩ = a₀ * Fx.pt (o.Re.π (hh x)) i' := e1
        show R'.lift x x ⟨bk o.k₀, bx o.k₀ (o.ix i')⟩ = (c' o.k₀)⁻¹ * a₀ * Fx.pt (o.Re.π (hh x)) i'
        rw [_root_.mul_assoc, ← e2, inv_mul_cancel_left₀ (hc' o.k₀)]
      interior := fun x z hz => by
        have h1 : CoordsAt o.𝔐.ξ R.y (z ≫ h) (o.Re.R.lift (hh x) (hh x)) := coordsAt_orbit (hco z _ hz) (horb' x)
        exact (hInt z).trans (o.interior (hh x) (z ≫ h) h1)
      fund_deg := fun τ a => by
        show pullDeg bk (o.Re.ref (some (τ, a))).a + (stepLine (fun k => T (τ, k)) a).a = -∑ k ∈ Finset.Iic a, xdeg (τ, k)
        rw [o.fund_deg, pullDeg_neg_sum hbk]
        funext k
        simp only [stepLine, hTa, Pi.add_apply, Pi.neg_apply, Finset.sum_apply, Pi.sub_apply, Finset.sum_sub_distrib]
        show _ = -∑ k' ∈ Finset.Iic a, xdeg (τ, k') k
        ring
      fund_sing := fun τ a x hx => by
        have e1 := o.fund_sing τ a (hh x) hx
        have hab' : (o.Re.ref (some (τ, a))).a = -∑ k ∈ Finset.Iic a, (o.sing (τ, k)).a := by
          rw [o.fund_deg]
          simp only [o.sing_deg]
        have e2 := log_sum_orbit (Finset.Iic a) hab' (horb' x) (hlift₀ x)
        show Real.log (((pullHerm hv (o.Re.ref (some (τ, a)))).tensor (stepLine (fun k => T (τ, k)) a)).h (R'.lift x x)) +
            Sys.ph (some (τ, a)) (o.Re.π (hh x)) =
          -∑ k ∈ Finset.Iic a, Real.log (((pullHerm hv (o.sing (τ, k))).tensor (T (τ, k))).h (R'.lift x x))
        rw [log_tensor_pull hv _ _ (hlift x), log_stepLine _ _ (hlift x)]
        simp only [log_tensor_pull hv _ _ (hlift x), Finset.sum_add_distrib]
        linarith
      fund_reg := fun τ a t h0 h1 z hz => by
        have hz' : z ∈ mcPts (mCoordIdeal y) := hz
        have e1 := o.fund_reg τ a t h0 h1 _ (hmem z hz')
        show Real.log (((pullHerm hv (o.Re.line (some (τ, a)) t)).tensor (stepLine (fun k => T (τ, k)) a)).h z) =
          -∑ k ∈ Finset.Iic a, Real.log (((pullHerm hv (R.x t (τ, k))).tensor (T (τ, k))).h z)
        rw [log_tensor_pull hv _ _ hz'.1, log_stepLine _ _ hz'.1]
        simp only [log_tensor_pull hv _ _ hz'.1, Finset.sum_add_distrib]
        linarith
      ref_none := by
        refine ⟨?_, fun z hz => ?_⟩
        · show pullDeg bk (o.Re.ref none).a + 0 = pullDeg bk R.A.a
          rw [o.ref_none.1, add_zero]
        · show (o.Re.ref none).h (fun p => z (blkV bk bx p)) * 1 = R.A.h fun p => z (blkV bk bx p)
          rw [_root_.mul_one]
          exact o.ref_none.2 _ (hmem z hz) }
  exact ⟨RM, o', hom, rfl, rfl, inferInstance, hsm⟩
end GlobalTheory.CompanionTheory.Ar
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
set_option maxHeartbeats 1000000
theorem solution : Top.Given → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Tor.Level H) (Xo : Moduli D l) (c : Coeff l) (Y : Model Xo c (algebraMap (𝓞 c.F) c.F)) (Sys : PB.AnSys (Top.dimFl (CMType H) (D.p + D.q)) (Option (RootIx D))) (Fx : FixedData Y Sys) (R : Top.RootModel (CMType H) (D.p + D.q)) (o : RootOrigin Y ∅ R Fx) (S : Finset ℕ) (Ω : Type) [Field Ω] [CharZero Ω] (K : Type) [Fintype K] (J : K → Type) [∀ k, Fintype (J k)] (y : (Σ k, J k) → Ω) (bk : R.K → K) (bx : ∀ k, R.ι k ≃ J (bk k)) (i : R.Ω →+* Ω) (𝔐 : HodgeCpt Y S y) (h : 𝔐.X ⟶ o.𝔐.X) (Fl : 𝔐.Flag) (xdeg : RootIx D → K → ℤ) (e : RootIx D → Ω), o.Fl.deg = 1 → Cmp.IsEmbedded o.Re.R.A R.P o.Re.R.U o.Re.R.lift → Function.Bijective o.Re.π → Function.Injective bk → (∀ k a, y ⟨bk k, bx k a⟩ = i (R.y ⟨k, a⟩)) → GlobalTheory.CompanionTheory.Ar.Dominates 𝔐.ξ o.𝔐.ξ h i → 𝔐.f = h ≫ o.𝔐.f → 𝔐.cst = i.comp o.𝔐.cst → (∀ s a, (𝔐.M.pt (Fl.b s a)).left ≫ 𝔐.m.φ = spMap (dualMap i) ≫ (o.𝔐.M.pt (o.Fl.b s a)).left ≫ o.𝔐.m.φ) → (letI := i.toAlgebra; Module.finrank R.Ω Ω = Fl.deg) → Fl.RootLines xdeg e → 𝔐.OmVB → SmoothGenericFibreM y → ∃ (RM : Top.RootModel (CMType H) (D.p + D.q)) (o' : RootOrigin Y S RM Fx), o'.𝔐.OmVB ∧ o'.𝔐.R = 𝔐.R ∧ o'.Re.J = ⊤ ∧ ∃ _ : Algebra ℚ RM.Ω, SmoothGenericFibreM RM.y := by
  first | exact @GlobalTheory.CompanionTheory.Ar.root_model_on_cover | exact GlobalTheory.CompanionTheory.Ar.root_model_on_cover | (intros; apply GlobalTheory.CompanionTheory.Ar.root_model_on_cover <;> assumption)

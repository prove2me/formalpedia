-- Prove2me | Definitions.hex_7d.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsProbabilityMeasureMuPart
-- name    : Development_AbelianVarietyTheory_Definitions_Foundations_IsProbabilityMeasureMuPart
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T11:22:30.465578+00:00
-- url     : https://prove2.me/theorems/7d0b54c5-6a11-50e0-8ff2-e8af86199cf0
-- title:
--   Is Probability Measure Mu Part
-- statement:
--   Definitions and structural lemmas for Is Probability Measure Mu Part, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/IsProbabilityMeasureMuPart.lean

import Mathlib
import Definitions.hex_20.hex_9e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspidalL2Subspace
import Definitions.hex_ad.hex_7e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompOrd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_1a.hex_c5.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_QuotRealize
import Definitions.hex_7f.hex_07.Def_Formalism_MeanHeightDescent_AverageDegreeBounds_GlobalBoundRefinements
import Definitions.hex_a8.hex_9d.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_SectionInputData
import Theorems.hex_03.hex_34.Thm_Formalism_ExtensionFiltration_muDef_line_eq
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_df.hex_5f.Thm_Formalism_HN_QuotientRealization_covol_eq_of_norm_eq
import Theorems.hex_c3.hex_98.Thm_Formalism_HN_plLat
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_3f.hex_bb.Thm_Formalism_L2_Pj_evalAt_one
import Theorems.hex_9c.hex_83.Thm_Formalism_L2_Pj_evalAt_zero
import Theorems.hex_13.hex_ad.Thm_Formalism_L2_Pj_isGenFr_genFr
import Theorems.hex_e5.hex_a9.Thm_Formalism_L2_Pj_isVal_valSet
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_92.hex_b5.Thm_Reformulated_AutPerF_Acris_hom_ext
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_2e.hex_d8.Thm_Reformulated_AutPerF_BdR_hom_ext
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_f9.hex_59.Thm_Reformulated_AutPerF_Bst_hom_ext
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


set_option autoImplicit false
noncomputable section
namespace GlobalTheory.AllWt
open NumberField IsDedekindDomain MeasureTheory Module
section Gram
variable {K : Type} [Field K] [NumberField K] {V : Type} [AddCommGroup V] [Module K V]
def IsGram {ι : Type} [Fintype ι] [DecidableEq ι] (b : Basis ι K V) (X : InfinitePlace K → Matrix ι ι ℂ)
    (N : (K →+* ℂ) → V → ℝ) : Prop :=
  ∀ v, IsUnit (X v).det ∧ ∀ x, Formalism.HermitianLatticesTheory.normAt b X v x = N v.embedding x
def GramFr (N : (K →+* ℂ) → V → ℝ) : Type :=
  Σ n : ℕ, {p : Basis (Fin n) K V × (InfinitePlace K → Matrix (Fin n) (Fin n) ℂ) // IsGram p.1 p.2 N}
def HasGram (N : (K →+* ℂ) → V → ℝ) : Prop := Nonempty (GramFr N)
variable [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
open Classical in

def slope_sq (N : (K →+* ℂ) → V → ℝ) (L : Submodule (𝓞 K) V) : ℝ :=
  letI : StarRing K := starRingOfComm
  if h : HasGram N then Formalism.HN.muDef h.some.2.1.1 h.some.2.1.2 L else 0
open Classical in

def slopeMax_sq (N : (K →+* ℂ) → V → ℝ) (L : Submodule (𝓞 K) V) : ℝ :=
  letI : StarRing K := starRingOfComm
  if h : HasGram N then Formalism.HN.muMaxDef h.some.2.1.1 h.some.2.1.2 L else 0
open Classical in

def slopeMin_sq (N : (K →+* ℂ) → V → ℝ) (L : Submodule (𝓞 K) V) : ℝ :=
  letI : StarRing K := starRingOfComm
  if h : HasGram N then Formalism.HN.muMinDef h.some.2.1.1 h.some.2.1.2 L else 0
def slope (N : (K →+* ℂ) → V → ℝ) (L : Submodule (𝓞 K) V) : ℝ := slope_sq N L / 2
def deg (N : (K →+* ℂ) → V → ℝ) (L : Submodule (𝓞 K) V) : ℝ := (Formalism.HN.rkK L : ℝ) * slope N L
section Indep
variable [StarRing K]
omit [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] in

theorem norm_realize_sq {ι : Type} [Fintype ι] [DecidableEq ι] (b : Basis ι K V)
    (X : InfinitePlace K → Matrix ι ι ℂ) (x : V) :
    ‖Formalism.HermitianLatticesTheory.realize b X x‖ ^ 2 = ∑ v, Formalism.HermitianLatticesTheory.normAt b X v x ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Formalism.HermitianLatticesTheory.normAt, Formalism.HermitianLatticesTheory.cnorm, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [Formalism.HermitianLatticesTheory.realize, Formalism.HermitianLatticesTheory.realizeRaw, sq]
omit [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] in

theorem IsGram.norm_realize {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {b : Basis ι K V}
    {X : InfinitePlace K → Matrix ι ι ℂ} {b' : Basis κ K V} {X' : InfinitePlace K → Matrix κ κ ℂ}
    {N : (K →+* ℂ) → V → ℝ} (h : IsGram b X N) (h' : IsGram b' X' N) (x : V) :
    ‖Formalism.HermitianLatticesTheory.realize b X x‖ = ‖Formalism.HermitianLatticesTheory.realize b' X' x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_realize_sq, norm_realize_sq]
  exact Finset.sum_congr rfl fun v _ => by rw [(h v).2, (h' v).2]
theorem IsGram.rk_deg {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {b : Basis ι K V}
    {X : InfinitePlace K → Matrix ι ι ℂ} {b' : Basis κ K V} {X' : InfinitePlace K → Matrix κ κ ℂ}
    {N : (K →+* ℂ) → V → ℝ} (h : IsGram b X N) (h' : IsGram b' X' N) {L : Submodule (𝓞 K) V} (hL : L.FG) :
    Formalism.HN.rk (Formalism.HermitianLatticesTheory.realize b X) L = Formalism.HN.rk (Formalism.HermitianLatticesTheory.realize b' X') L ∧
      Formalism.HN.deg (Formalism.HermitianLatticesTheory.realize b X) L = Formalism.HN.deg (Formalism.HermitianLatticesTheory.realize b' X') L := by
  obtain ⟨h1, h2, -⟩ := Formalism.HN.plLat K V ι b X (fun v => (h v).1) L hL
  obtain ⟨h1', h2', -⟩ := Formalism.HN.plLat K V κ b' X' (fun v => (h' v).1) L hL
  refine ⟨h2.trans h2'.symm, ?_⟩
  haveI := h1.2
  haveI := h1'.2
  unfold Formalism.HN.deg Formalism.F.deg
  rw [Formalism.HN.QuotientRealization.covol_eq_of_norm_eq ((Formalism.HermitianLatticesTheory.realize b X).comp L.toAddSubgroup.subtype)
    ((Formalism.HermitianLatticesTheory.realize b' X').comp L.toAddSubgroup.subtype) (Formalism.HN.zl (Formalism.HermitianLatticesTheory.realize b X) L)
    (Formalism.HN.zl (Formalism.HermitianLatticesTheory.realize b' X') L)
    (fun y => ⟨fun ⟨m, hm, e⟩ => ⟨⟨m, hm⟩, e⟩, fun ⟨m, e⟩ => ⟨m.1, m.2, e⟩⟩)
    (fun y => ⟨fun ⟨m, hm, e⟩ => ⟨⟨m, hm⟩, e⟩, fun ⟨m, e⟩ => ⟨m.1, m.2, e⟩⟩)
    (fun m => h.norm_realize h' m.1)]
omit [NumberField K] [StarRing K] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] in

theorem IsGram.hasGram {ι : Type} [Fintype ι] [DecidableEq ι] {b : Basis ι K V} {X : InfinitePlace K → Matrix ι ι ℂ}
    {N : (K →+* ℂ) → V → ℝ} (h : IsGram b X N) : HasGram N := by
  let e := Fintype.equivFin ι
  refine ⟨⟨_, ⟨(b.reindex e, fun v => Matrix.reindex e e (X v)), fun v => ⟨?_, fun x => ?_⟩⟩⟩⟩
  · simpa using (h v).1
  · rw [← (h v).2 x]
    simp only [Formalism.HermitianLatticesTheory.normAt, Formalism.HermitianLatticesTheory.cnorm, Formalism.HermitianLatticesTheory.fcoord]
    congr 1
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 2
    rw [Matrix.inv_reindex]
    simp only [Matrix.mulVec, dotProduct]
    rw [← e.sum_comp]
    simp [Formalism.HermitianLatticesTheory.vecAt]
theorem slope_sq_eq {ι : Type} [Fintype ι] [DecidableEq ι] {b : Basis ι K V} {X : InfinitePlace K → Matrix ι ι ℂ}
    {N : (K →+* ℂ) → V → ℝ} (h : IsGram b X N) {L : Submodule (𝓞 K) V} (hL : L.FG) :
    slope_sq N L = Formalism.HN.muDef b X L := by
  rw [slope_sq, dif_pos h.hasGram]
  show Formalism.HN.muDef h.hasGram.some.2.1.1 h.hasGram.some.2.1.2 L = _
  obtain ⟨h1, h2⟩ := IsGram.rk_deg h.hasGram.some.2.2 h hL
  unfold Formalism.HN.rk at h1
  unfold Formalism.HN.deg at h2
  unfold Formalism.HN.muDef Formalism.HN.slope Formalism.F.slope
  rw [h1, h2]
end Indep
theorem slope_sq_line [IsTotallyComplex K] (x : K) (hx : x ≠ 0) :
    slope_sq (fun (σ : K →+* ℂ) (y : K) => ‖σ y‖) (Submodule.span (𝓞 K) {x}) =
      -((1 / (Formalism.HN.nPl K : ℝ)) * ∑ v : InfinitePlace K, 2 * Real.log (v x)) := by
  letI : StarRing K := starRingOfComm
  have hn : ∀ v y, Formalism.HermitianLatticesTheory.normAt (Basis.singleton Unit K) (fun _ : InfinitePlace K => (1 : Matrix Unit Unit ℂ)) v y =
      ‖v.embedding y‖ := fun v y => by
    simp [Formalism.HermitianLatticesTheory.normAt, Formalism.HermitianLatticesTheory.cnorm, Formalism.HermitianLatticesTheory.fcoord, Formalism.HermitianLatticesTheory.vecAt]
  have h : IsGram (Basis.singleton Unit K) (fun _ : InfinitePlace K => (1 : Matrix Unit Unit ℂ))
      (fun (σ : K →+* ℂ) (y : K) => ‖σ y‖) := fun v => ⟨by simp, hn v⟩
  rw [slope_sq_eq h (Submodule.fg_span (Set.finite_singleton x)),
    Formalism.ExtensionFiltration.muDef_line_eq _ _ (fun v => (h v).1) x hx]
  simp [hn, InfinitePlace.norm_embedding_eq]
example [IsTotallyComplex K] :
    slope_sq (fun (σ : K →+* ℂ) (y : K) => ‖σ y‖) (Submodule.span (𝓞 K) {(1 : K)}) = 0 := by
  rw [slope_sq_line 1 one_ne_zero]; simp
end Gram
open AlgebraicGeometry CategoryTheory Limits ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.BasicNotions Formalism.BasicNotions.TH
  Formalism.L2.Theta
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H}
abbrev Psi (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) : Type := {τ : E →+* ℂ // τ (H.rt : E) = H.rt0}
abbrev Weight (Dw : Datum H) : Type := Psi H → Fin (Dw.p + Dw.q) → ℤ
open Classical in

def wtOf (Dw : Datum H) (la : Weight Dw) (m : ℤ) : WTZ E :=
  (fun x =>
    if h : x.1 (H.rt : E) = H.rt0 then
      (if hi : x.2 < Dw.p then la ⟨x.1, h⟩ ⟨x.2, by omega⟩ - m else 0)
    else if h' : conjEmb x.1 (H.rt : E) = H.rt0 then
      (if hi : x.2 < Dw.q then -la ⟨conjEmb x.1, h'⟩ ⟨Dw.p + (Dw.q - 1 - x.2), by omega⟩ - m else 0)
    else 0, 2 * m)
def exOf (Dw : Datum H) (la : Weight Dw) (m : ℤ) : Ix Dw → ℤ := exZ Dw (wtOf Dw la m)
theorem conjEmb_conjEmb (τ : E →+* ℂ) : conjEmb (conjEmb τ) = τ := by
  ext a; simp [conjEmb]
theorem conj_not_mem (τ : Psi H) : ¬ conjEmb τ.1 (H.rt : E) = H.rt0 := by
  intro h'
  have h1 : starRingEnd ℂ H.rt0 = H.rt0 := by
    have : starRingEnd ℂ (τ.1 (H.rt : E)) = H.rt0 := h'
    rwa [τ.2] at this
  have him : H.rt0.im = 0 := Complex.conj_eq_iff_im.1 h1
  have hre := congrArg Complex.re H.sqrt_neg_disc_sq
  have hd : (0 : ℝ) < H.d := by exact_mod_cast H.d_prime.pos
  simp only [sq, Complex.mul_re, him, Complex.neg_re, Complex.natCast_re] at hre
  nlinarith [mul_self_nonneg H.rt0.re]
theorem wtOf_big (la : Weight Dw) (m : ℤ) (τ : Psi H) (i : ℕ) (hi : i < Dw.p) :
    (wtOf Dw la m).1 (τ.1, i) = la τ ⟨i, by omega⟩ - m := by
  simp only [wtOf, dif_pos τ.2, dif_pos hi]
theorem wtOf_small (la : Weight Dw) (m : ℤ) (τ : Psi H) (i : ℕ) (hi : i < Dw.q) :
    (wtOf Dw la m).1 (conjEmb τ.1, i) = -la τ ⟨Dw.p + (Dw.q - 1 - i), by omega⟩ - m := by
  have h' : conjEmb (conjEmb τ.1) (H.rt : E) = H.rt0 := by rw [conjEmb_conjEmb]; exact τ.2
  have e : (⟨conjEmb (conjEmb τ.1), h'⟩ : Psi H) = τ := Subtype.ext (conjEmb_conjEmb _)
  simp only [wtOf, dif_neg (conj_not_mem τ), dif_pos h', dif_pos hi, e]
def weightOf (Dw : Datum H) (a : (E →+* ℂ) × ℕ → ℤ) (m : ℤ) : Weight Dw :=
  fun τ j => if (j : ℕ) < Dw.p then a (τ.1, j) + m else -a (conjEmb τ.1, Dw.q - 1 - ((j : ℕ) - Dw.p)) - m
example (w : ℤ) (τ : Psi H) (i j : ℕ) (hi : i < Dw.p) (hj : j < Dw.q) :
    (wtOf Dw (fun _ _ => w) 0).1 (τ.1, i) = w ∧ (wtOf Dw (fun _ _ => w) 0).1 (conjEmb τ.1, j) = -w := by
  rw [wtOf_big _ _ _ _ hi, wtOf_small _ _ _ _ hj]; simp
example (τ : Psi H) (i j : ℕ) (hi : i < Dw.p) (hj : j < Dw.q) :
    (wtOf Dw (fun _ k => if (k : ℕ) < Dw.p then 0 else -1) 0).1 (τ.1, i) = 0 ∧
      (wtOf Dw (fun _ k => if (k : ℕ) < Dw.p then 0 else -1) 0).1 (conjEmb τ.1, j) = 1 := by
  rw [wtOf_big _ _ _ _ hi, wtOf_small _ _ _ _ hj]; simp [hi]
variable (Xo : Moduli Dw l) (c : Coeff l)
set_option synthInstance.maxHeartbeats 400000 in

def secZ (e : Ix Dw → ℤ) : Submodule c.F (Rul Xo c) where
  carrier := {f | IsNatural (K := c.F) (fun S _ _ => FrPt Xo c S) (fun φ y z => FrMap φ y z) f ∧
    ∀ (p : TRing c.F) (t : Ix Dw → (p.R)ˣ) (y y' : FrPt Xo c p.R), FrBor t y y' →
      f p y' = ((∏ i, t i ^ e i : (p.R)ˣ) : p.R) * f p y}
  zero_mem' := ⟨fun p q φ y z _ => by simp, fun p t y y' _ => by simp⟩
  add_mem' := fun {f g} hf hg =>
    ⟨fun p q φ y z h => by simp [hf.1 p q φ y z h, hg.1 p q φ y z h],
     fun p t y y' h => by simp only [Pi.add_apply, hf.2 p t y y' h, hg.2 p t y y' h, mul_add]⟩
  smul_mem' := fun a f hf =>
    ⟨fun p q φ y z h => by simp [hf.1 p q φ y z h],
     fun p t y y' h => by simp only [Pi.smul_apply, hf.2 p t y y' h, mul_smul_comm]⟩
variable {Xo c}
section Cusp
variable {r : ℕ}
open Classical in

def modelWt {σ : c.F →+* ℂ} (U : Unf Xo c σ r) (G : WTZ E) (k : U.Comp) : Wt (U.X k).Ψ r :=
  fun τ j => if (U.X k).p0 ≤ (j : ℕ) then
      G.1 (Function.invFun (relab c σ) τ.1, (j : ℕ) - (U.X k).p0) + G.2 / 2
    else -G.1 (Function.invFun (relab c σ) (conjEmb τ.1), (U.X k).p0 - 1 - (j : ℕ)) - G.2 / 2
variable (Xo c) (U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r)
def cuspW (G : WTZ E) : Submodule c.F (Rul Xo c) :=
  secZ Xo c (exZ Dw G) ⊓
    ⨅ (σ : c.F →+* ℂ) (_ : GoodEmb c σ), (holSub (U σ).X (modelWt (U σ) G)).comap (rdU (U σ))
def cuspZ (la : Weight Dw) (m : ℤ) : Submodule c.F (Rul Xo c) := cuspW Xo c U (wtOf Dw la m)
variable {Xo c U}
end Cusp
def ptF {S : Type} [CommRing S] [Algebra c.F S] (y : FrPt Xo c S) : Sp S ⟶ Xo.XF c :=
  pullback.lift y.x (spMap (algebraMap c.F S)) (by
    rw [y.x_over, sOf, ← Spec.map_comp]; rfl)
def LiesOn (Z : Comp Xo c) {S : Type} [CommRing S] [Algebra c.F S] (y : FrPt Xo c S) : Prop :=
  ∀ s : Sp S, ptF y s ∈ (Z : Set (Xo.XF c))
def LiesOff (Z : Comp Xo c) {S : Type} [CommRing S] [Algebra c.F S] (y : FrPt Xo c S) : Prop :=
  ∀ s : Sp S, ptF y s ∉ (Z : Set (Xo.XF c))
def suppOn (Z : Comp Xo c) : Submodule c.F (Rul Xo c) where
  carrier := {f | ∀ (S : Type) [CommRing S] [Algebra c.F S] (y : FrPt Xo c S), LiesOff Z y → evR Xo c f y = 0}
  zero_mem' := fun S _ _ y _ => evalAt_zero _ _ y
  add_mem' := fun {f g} hf hg S _ _ y h => by
    have := evalAt_add (K := c.F) (fun S _ _ => FrPt Xo c S) (fun φ y z => FrMap φ y z) f g y
    exact this.trans ((congrArg₂ (· + ·) (hf S y h) (hg S y h)).trans (add_zero 0))
  smul_mem' := fun a f hf S _ _ y h => by
    have := evalAt_smul (K := c.F) (fun S _ _ => FrPt Xo c S) (fun φ y z => FrMap φ y z) a f y
    exact this.trans ((congrArg (algebraMap c.F S a * ·) (hf S y h)).trans (mul_zero _))
theorem ptF_genFr (h : GenFrEx Xo c) (Z : Comp Xo c) (s : Sp (Om Z)) : ptF (genFr h Z) s = genPt Z := by
  have e : ptF (genFr h Z) = spMap (algebraMap (kap Z) (Om Z)) ≫ genSp Z := by
    apply pullback.hom_ext
    · rw [ptF, pullback.lift_fst, (isGenFr_genFr h Z).1, Category.assoc]; rfl
    · rw [ptF, pullback.lift_snd, Category.assoc]
      have h1 : genSp Z ≫ strK = spMap (algebraMap c.F (kap Z)) := (Spec.map_preimage _).symm
      refine Eq.trans ?_ (congrArg (spMap (algebraMap (kap Z) (Om Z)) ≫ ·) h1.symm)
      show _ = spMap (algebraMap (kap Z) (Om Z)) ≫ spMap (algebraMap c.F (kap Z))
      rw [← Spec.map_comp, IsScalarTower.algebraMap_eq c.F (kap Z) (Om Z)]; rfl
  rw [e, Scheme.Hom.comp_apply]
  exact Scheme.fromSpecResidueField_apply _ _
theorem liesOff_genFr (h : GenFrEx Xo c) {Z Z' : Comp Xo c} (hne : Z' ≠ Z) : LiesOff Z (genFr h Z') := fun s hs => by
  rw [ptF_genFr] at hs
  have hg := (Z'.2.1 : IsIrreducible (Z' : Set (Xo.XF c))).isGenericPoint_genericPoint
    (isClosed_of_mem_irreducibleComponents _ Z'.2)
  have hle : (Z' : Set (Xo.XF c)) ⊆ Z := (hg.mem_closed_set_iff (isClosed_of_mem_irreducibleComponents _ Z.2)).1 hs
  exact hne (Subtype.ext (hle.antisymm (Z'.2.2 Z.2.1 hle)))
theorem evC_eq_zero (h : GenFrEx Xo c) {Z Z' : Comp Xo c} (hne : Z' ≠ Z) {f : Rul Xo c} (hf : f ∈ suppOn Z) :
    evC h Z' f = 0 :=
  hf _ _ (liesOff_genFr h hne)
example (h : GenFrEx Xo c) (ht : GenFromTest Xo c h) {Z Z' : Comp Xo c} (hne : Z' ≠ Z) :
    (1 : Rul Xo c) ∉ suppOn Z := fun h1 =>
  one_ne_zero ((evalAt_one _ _ _ (ht Z')).symm.trans (evC_eq_zero h hne h1))
section Inst
abbrev subModuleInt {K R : Type} [Field K] [CommRing R] [Algebra K R] [Algebra (𝓞 K) R] [IsScalarTower (𝓞 K) K R]
    (C : Submodule K R) : Module (𝓞 K) C := inferInstance
theorem subTower {K R : Type} [Field K] [CommRing R] [Algebra K R] [Algebra (𝓞 K) R] [IsScalarTower (𝓞 K) K R]
    (C : Submodule K R) : IsScalarTower (𝓞 K) K C := inferInstance
variable {K : Type} [Field K] (pts : ∀ (S : Type) [CommRing S] [Algebra K S], Type) (C : Submodule K (Rules pts))
instance (priority := high) subRulesModuleInt : Module (𝓞 K) C := subModuleInt C
instance (priority := high) subRulesTower :
    @IsScalarTower (𝓞 K) K C Algebra.toSMul _ (subRulesModuleInt pts C).toSMul := subTower C
end Inst
section Lattices
variable {r : ℕ} (U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r)
def cuspOn (Z : Comp Xo c) (G : WTZ E) : Submodule c.F (Rul Xo c) := cuspW Xo c U G ⊓ suppOn Z
theorem cuspOn_le (Z : Comp Xo c) (G : WTZ E) : cuspOn U Z G ≤ cuspW Xo c U G := inf_le_left
def supLat (C : Submodule c.F (Rul Xo c)) : Submodule (𝓞 c.F) C :=
  latOf C (valSet Xo c (algCls Xo c)) isVal_valSet
def latW (G : WTZ E) : Submodule (𝓞 c.F) (cuspW Xo c U G) := supLat _
def latOn (Z : Comp Xo c) (G : WTZ E) : Submodule (𝓞 c.F) (cuspOn U Z G) := supLat _
def latZ (la : Weight Dw) (m : ℤ) : Submodule (𝓞 c.F) (cuspW Xo c U (wtOf Dw la m)) := latW U (wtOf Dw la m)
end Lattices
section Model
variable {r : ℕ} {Cp : Type} {X : Cp → Data E r} {D : D7} (V : HSp D) (dict : GA D V → Σ k, Frame (X k).Ψ r)
def ptN (la : ∀ k, Wt (X k).Ψ r) (P : FDSec X) (z : Σ k, Frame (X k).Ψ r) : ℝ := (X z.1).pnorm (la z.1) (P z.1) z.2
def classesOver (A : Set (Σ k, Frame (X k).Ψ r)) : Set (AutQ V) := {q | dict q.out ∈ A}
def muPart (A : Set (Σ k, Frame (X k).Ψ r)) : Measure (AutQ V) := ProbabilityTheory.cond (muQ1 V) (classesOver V dict A)
def muComp (k : Cp) : Measure (AutQ V) := muPart V dict {z | z.1 = k}
variable (μ : Measure (AutQ V))
def petE (la : ∀ k, Wt (X k).Ψ r) (P : FDSec X) : ENNReal := eLpNorm (fun q : AutQ V => ptN la P (dict q.out)) 2 μ
def bergE (la : ∀ k, Wt (X k).Ψ r) (y : FPt X) : ENNReal :=
  ⨆ P ∈ holSub X la, ENNReal.ofReal (ptN la P ⟨y.1, y.2.1⟩) ^ 2 / petE V dict μ la P ^ 2
end Model
section Norms
variable {r : ℕ}
def lieFacZ (Dw : Datum H) (x : ℝ) (G : WTZ E) : ℝ :=
  Real.exp (-((∑ τ : E →+* ℂ, ∑ i : Fin (Dw.mult τ), (G.1 (τ, i) : ℝ)) / 2) * Real.log (2 * Real.pi * x))
section One
variable {σ : c.F →+* ℂ} (U : Unf Xo c σ r) (x : ℝ)
def homN (G : WTZ E) (f : Rul Xo c) (z : Σ k, Frame (U.X k).Ψ r) : ℝ :=
  lieFacZ Dw x G * ptN (modelWt U G) (rdU U f) z
def framesOn (Z : Comp Xo c) : Set (Σ k, Frame (U.X k).Ψ r) :=
  {z | ∃ h : z.2 ∈ (U.X z.1).dom, LiesOn Z (U.un z.1 ⟨z.2, h⟩)}
variable {D : D7} (V : HSp D) (dict : GA D V → Σ k, Frame (U.X k).Ψ r)
def muOn (Z : Comp Xo c) : Measure (AutQ V) := muPart V dict (framesOn U Z)
variable (μ : Measure (AutQ V))
def petAt (G : WTZ E) (f : Rul Xo c) : ℝ := lieFacZ Dw x G * (petE V dict μ (modelWt U G) (rdU U f)).toReal
def bergOn (Z : Comp Xo c) (G : WTZ E) (y : FPt U.X) : ENNReal := bergE V dict (muOn U V dict Z) (modelWt U G) y
end One
variable (U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r) (x : ℝ) {D : D7}
variable (V : (c.F →+* ℂ) → HSp D) (dict : ∀ σ, GA D (V σ) → Σ k, Frame ((U σ).X k).Ψ r)
def petW (G : WTZ E) (σ : c.F →+* ℂ) (f : Rul Xo c) : ℝ :=
  petAt (U (goodOf c σ)) x (V (goodOf c σ)) (dict (goodOf c σ)) (muQ1 (V (goodOf c σ))) G f
def petOn (Z : Comp Xo c) (G : WTZ E) (σ : c.F →+* ℂ) (f : Rul Xo c) : ℝ :=
  petAt (U (goodOf c σ)) x (V (goodOf c σ)) (dict (goodOf c σ))
    (muOn (U (goodOf c σ)) (V (goodOf c σ)) (dict (goodOf c σ)) Z) G f
def normW (G : WTZ E) (σ : c.F →+* ℂ) (f : cuspW Xo c U G) : ℝ := petW U x V dict G σ f
def normOn (Z : Comp Xo c) (G : WTZ E) (σ : c.F →+* ℂ) (f : cuspOn U Z G) : ℝ := petOn U x V dict Z G σ f
def GoodW (G : WTZ E) : Prop :=
  HasGram (normW U x V dict G) ∧ (latW U G).FG ∧ Submodule.span c.F (latW U G : Set (cuspW Xo c U G)) = ⊤
def GoodOn (Z : Comp Xo c) (G : WTZ E) : Prop :=
  HasGram (normOn U x V dict Z G) ∧ (latOn U Z G).FG ∧ Submodule.span c.F (latOn U Z G : Set (cuspOn U Z G)) = ⊤
def rankW (G : WTZ E) : ℕ := Formalism.HN.rkK (latW U G)
def rankOn (Z : Comp Xo c) (G : WTZ E) : ℕ := Formalism.HN.rkK (latOn U Z G)
def slopeW_sq (G : WTZ E) : ℝ := slope_sq (normW U x V dict G) (latW U G)
def slopeOn_sq (Z : Comp Xo c) (G : WTZ E) : ℝ := slope_sq (normOn U x V dict Z G) (latOn U Z G)
def degW (G : WTZ E) : ℝ := deg (normW U x V dict G) (latW U G)
def degOn (Z : Comp Xo c) (G : WTZ E) : ℝ := deg (normOn U x V dict Z G) (latOn U Z G)
def degZ (la : Weight Dw) (m : ℤ) : ℝ := degW U x V dict (wtOf Dw la m)
end Norms
end GlobalTheory.AllWt



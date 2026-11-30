-- Prove2me | Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
-- name    : Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T03:27:59.951097+00:00
-- url     : https://prove2.me/theorems/e4547ec6-4a4b-4f63-add4-a11d6125cbf8
-- title:
--   HLat Ops P
-- statement:
--   Definitions and structural lemmas for HLat Ops P, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/HLatOpsP.lean

import Definitions.hex_55.hex_df.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOps
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_db.hex_35.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_ExistsNsmulMem
import Definitions.hex_28.hex_fe.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_TruncatedLatticeHolds
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_2c.hex_11.Thm_Formalism_HN_DualPolygon_ident_sum_fcoord
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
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
open Module NumberField ComplexOrder
noncomputable section
namespace Formalism.L2.GlobalTheoryTheory.HLatOps
open Formalism.BasicNotions Formalism.HN Formalism.HermitianLatticesTheory
section Basic
variable {K : Type} [Field K] [NumberField K] [StarRing K]
  {V ι : Type} [AddCommGroup V] [Module K V] [Fintype ι] [DecidableEq ι]
theorem cnorm_sq (u : ι → ℂ) : cnorm u ^ 2 = ∑ i, ‖u i‖ ^ 2 := by
  unfold cnorm
  exact Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)
theorem cnorm_nonneg (u : ι → ℂ) : 0 ≤ cnorm u := by
  unfold cnorm
  exact Real.sqrt_nonneg _
theorem cnorm_eq_zero {u : ι → ℂ} (h : cnorm u = 0) : u = 0 := by
  unfold cnorm at h
  rw [Real.sqrt_eq_zero (Finset.sum_nonneg fun i _ => sq_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)] at h
  funext i
  have hi := h i (Finset.mem_univ i)
  simpa using hi
theorem normAt_eq_zero (b : Basis ι K V) (X : InfinitePlace K → Matrix ι ι ℂ) (v : InfinitePlace K)
    (hX : IsUnit (X v).det) {x : V} (h : normAt b X v x = 0) : x = 0 := by
  have h1 : (X v)⁻¹.mulVec (vecAt b v x) = 0 := cnorm_eq_zero h
  have h2 : vecAt b v x = 0 := by
    have h3 : (X v).mulVec ((X v)⁻¹.mulVec (vecAt b v x)) = 0 := by
      rw [h1, Matrix.mulVec_zero]
    rwa [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hX, Matrix.one_mulVec] at h3
  apply b.repr.injective
  ext i
  have h4 := congrFun h2 i
  simp only [vecAt, Pi.zero_apply, map_eq_zero] at h4
  simpa using h4
theorem majAt_self (b : Basis ι K V) (X : InfinitePlace K → Matrix ι ι ℂ) (v : InfinitePlace K)
    (x : V) : majAt b X v x x = ((normAt b X v x ^ 2 : ℝ) : ℂ) := by
  show (∑ i, star (fcoord b X v x i) * fcoord b X v x i) =
    (((cnorm (fcoord b X v x)) ^ 2 : ℝ) : ℂ)
  rw [cnorm_sq]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  ring
theorem isSesq_maj (b : Basis ι K V) (X : InfinitePlace K → Matrix ι ι ℂ) :
    IsSesq (fun v => majAt b X v) := by
  intro v
  have hadd : ∀ x y : V, fcoord b X v (x + y) = fcoord b X v x + fcoord b X v y := by
    intro x y
    have hv : vecAt b v (x + y) = vecAt b v x + vecAt b v y := by
      funext i
      simp [vecAt]
    unfold fcoord
    rw [hv, Matrix.mulVec_add]
  have hsmul : ∀ (a : K) (x : V), fcoord b X v (a • x) = v.embedding a • fcoord b X v x := by
    intro a x
    have hv : vecAt b v (a • x) = v.embedding a • vecAt b v x := by
      funext i
      simp [vecAt]
    unfold fcoord
    rw [hv, Matrix.mulVec_smul]
  refine ⟨fun x x' y => ?_, fun x y y' => ?_, fun a x y => ?_, fun a x y => ?_⟩
  · simp only [majAt, hadd, Pi.add_apply, star_add, add_mul, Finset.sum_add_distrib]
  · simp only [majAt, hadd, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  · simp only [majAt, hsmul, Pi.smul_apply, smul_eq_mul, star_mul', Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    first
    | (rw [Complex.star_def]; ring)
    | (simp only [RCLike.star_def]; ring)
    | ring
  · simp only [majAt, hsmul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
theorem gramOf_maj (b : Basis ι K V) (X : InfinitePlace K → Matrix ι ι ℂ) (v : InfinitePlace K) :
    gramOf b (majAt b X v) = ((X v)⁻¹).conjTranspose * (X v)⁻¹ := by
  have hv : ∀ i, vecAt b v (b i) = Pi.single i 1 := by
    intro i
    funext j
    simp only [vecAt]
    rw [b.repr_self]
    by_cases hj : j = i
    · subst hj
      simp
    · simp [Finsupp.single_apply, Pi.single_apply, hj, Ne.symm hj]
  have hf : ∀ i k, fcoord b X v (b i) k = (X v)⁻¹ k i := by
    intro i k
    simp [fcoord, hv, Matrix.mulVec, dotProduct, Pi.single_apply]
  ext i j
  simp [gramOf, majAt, hf, Matrix.mul_apply, Matrix.conjTranspose_apply]
theorem sesq_ext {F G : V → V → ℂ} {σ : K →+* ℂ} (hσ : ∃ a : K, (σ a).im ≠ 0)
    (hF : (∀ x x' y, F (x + x') y = F x y + F x' y) ∧ (∀ x y y', F x (y + y') = F x y + F x y') ∧
      (∀ (a : K) x y, F (a • x) y = starRingEnd ℂ (σ a) * F x y) ∧
      (∀ (a : K) x y, F x (a • y) = σ a * F x y))
    (hG : (∀ x x' y, G (x + x') y = G x y + G x' y) ∧ (∀ x y y', G x (y + y') = G x y + G x y') ∧
      (∀ (a : K) x y, G (a • x) y = starRingEnd ℂ (σ a) * G x y) ∧
      (∀ (a : K) x y, G x (a • y) = σ a * G x y))
    (h : ∀ x, F x x = G x x) (x y : V) : F x y = G x y := by
  obtain ⟨a, ha⟩ := hσ
  obtain ⟨hF1, hF2, hF3, hF4⟩ := hF
  obtain ⟨hG1, hG2, hG3, hG4⟩ := hG
  have key : ∀ u w : V, F u w + F w u = G u w + G w u := by
    intro u w
    have h1 := h (u + w)
    rw [hF1, hF2, hF2, hG1, hG2, hG2] at h1
    linear_combination h1 - h u - h w
  have k1 := key x y
  have k2 := key x (a • y)
  rw [hF4, hF3, hG4, hG3] at k2
  have hne : σ a - starRingEnd ℂ (σ a) ≠ 0 := by
    intro h0
    apply ha
    have h5 := congrArg Complex.im h0
    simp only [Complex.sub_im, Complex.conj_im, Complex.zero_im] at h5
    linarith
  have hprod : (σ a - starRingEnd ℂ (σ a)) * (F x y - G x y) = 0 := by
    linear_combination k2 - (starRingEnd ℂ (σ a)) * k1
  rcases mul_eq_zero.1 hprod with h0 | h0
  · exact absurd h0 hne
  · exact sub_eq_zero.1 h0
theorem exists_im_ne_zero [IsTotallyComplex K] (v : InfinitePlace K) :
    ∃ a : K, (v.embedding a).im ≠ 0 := by
  have hc : v.IsComplex := IsTotallyComplex.isComplex v
  rw [InfinitePlace.isComplex_iff] at hc
  by_contra hcon
  push_neg at hcon
  apply hc
  rw [ComplexEmbedding.isReal_iff]
  ext a
  rw [ComplexEmbedding.conjugate_coe_eq]
  exact Complex.conj_eq_iff_im.2 (hcon a)
end Basic
section IsoSec
variable {K : Type} [Field K] [NumberField K] [StarRing K]
def Iso.refl (A : HLat K) : Iso A A where
  e := LinearEquiv.refl K A.V
  map_L := by
    ext x
    simp
  norm := fun _ _ => rfl
def Iso.symm {A B : HLat K} (I : Iso A B) : Iso B A where
  e := I.e.symm
  map_L := by
    rw [← I.map_L]
    ext x
    constructor
    · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
      simpa using hz
    · intro hx
      exact ⟨I.e x, ⟨x, hx, rfl⟩, by simp⟩
  norm := fun v x => by
    have := I.norm v (I.e.symm x)
    rw [LinearEquiv.apply_symm_apply] at this
    exact this.symm
def Iso.trans {A B C : HLat K} (I : Iso A B) (J : Iso B C) : Iso A C where
  e := I.e.trans J.e
  map_L := by
    rw [← J.map_L, ← I.map_L]
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨I.e y, ⟨y, hy, rfl⟩, rfl⟩
    · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨z, hz, rfl⟩
  norm := fun v x => by
    show normAt C.b C.X v (J.e (I.e x)) = _
    rw [J.norm, I.norm]
variable {A B : HLat K}
theorem Iso.mem_L (I : Iso A B) {x : A.V} : I.e x ∈ B.L ↔ x ∈ A.L := by
  rw [← I.map_L]
  constructor
  · rintro ⟨y, hy, hxy⟩
    have hyx : y = x := I.e.injective hxy
    exact hyx ▸ hy
  · intro hx
    exact ⟨x, hx, rfl⟩
theorem Iso.frameOK (I : Iso A B) (h : FrameOK A) : FrameOK B := by
  intro v
  by_contra hv
  have h0 : ∀ y : B.V, y = 0 := by
    intro y
    have hy : normAt A.b A.X v (I.e.symm y) = 0 := by
      rw [← I.norm, LinearEquiv.apply_symm_apply]
      show cnorm ((B.X v)⁻¹.mulVec (vecAt B.b v y)) = 0
      rw [Matrix.nonsing_inv_apply_not_isUnit _ hv, Matrix.zero_mulVec]
      simp [cnorm]
    have hz := normAt_eq_zero A.b A.X v (h v) hy
    simpa using hz
  haveI hι : IsEmpty B.ι := ⟨fun i => B.b.ne_zero i (h0 _)⟩
  apply hv
  rw [Matrix.det_isEmpty]
  exact isUnit_one
def Iso.withL (I : Iso A B) (L' : Submodule (𝓞 K) A.V) :
    Iso (withL A L') (HLatOps.withL B (L'.map (I.e.toLinearMap.restrictScalars (𝓞 K)))) where
  e := I.e
  map_L := rfl
  norm := I.norm
theorem Iso.maj [IsTotallyComplex K] (I : Iso A B) (v : InfinitePlace K) (x y : A.V) :
    majAt B.b B.X v (I.e x) (I.e y) = majAt A.b A.X v x y := by
  obtain ⟨a, ha⟩ := exists_im_ne_zero v
  have hA := isSesq_maj A.b A.X v
  have hB := isSesq_maj B.b B.X v
  refine sesq_ext (F := fun x y => majAt B.b B.X v (I.e x) (I.e y)) (G := majAt A.b A.X v)
    (σ := v.embedding) ⟨a, ha⟩ ⟨?_, ?_, ?_, ?_⟩ hA ?_ x y
  · intro x x' y
    simp only [map_add]
    exact hB.1 _ _ _
  · intro x y y'
    simp only [map_add]
    exact hB.2.1 _ _ _
  · intro c x y
    simp only [map_smul]
    exact hB.2.2.1 _ _ _
  · intro c x y
    simp only [map_smul]
    exact hB.2.2.2 _ _ _
  · intro z
    show majAt B.b B.X v (I.e z) (I.e z) = majAt A.b A.X v z z
    rw [majAt_self, majAt_self, I.norm]
end IsoSec
section Forms
variable {K : Type} [Field K] [NumberField K] [StarRing K]
end Forms
section Pull
variable {K : Type} [Field K] [NumberField K] [StarRing K]
end Pull
section Unitary
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
theorem cnorm_sq_eq (u : ι → ℂ) : ((cnorm u ^ 2 : ℝ) : ℂ) = star u ⬝ᵥ u := by
  rw [cnorm_sq]
  push_cast
  simp only [dotProduct, Pi.star_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  ring
theorem cnorm_mulVec {M : Matrix κ ι ℂ} (h : M.conjTranspose * M = 1) (a : ι → ℂ) :
    cnorm (M.mulVec a) = cnorm a := by
  have h2 : ((cnorm (M.mulVec a) ^ 2 : ℝ) : ℂ) = ((cnorm a ^ 2 : ℝ) : ℂ) := by
    rw [cnorm_sq_eq, cnorm_sq_eq, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec, h, Matrix.one_mulVec]
  have h3 : cnorm (M.mulVec a) ^ 2 = cnorm a ^ 2 := by exact_mod_cast h2
  rw [← Real.sqrt_sq (cnorm_nonneg (M.mulVec a)), h3, Real.sqrt_sq (cnorm_nonneg a)]
end Unitary
section DualSec
variable {K : Type} [Field K] [NumberField K] [StarRing K] {A B : HLat K}
theorem vecAt_basis {V ι : Type} [AddCommGroup V] [Module K V] [Fintype ι] [DecidableEq ι]
    (b : Basis ι K V) (v : InfinitePlace K) (i : ι) : vecAt b v (b i) = Pi.single i 1 := by
  funext j
  simp only [vecAt]
  rw [b.repr_self]
  by_cases hj : j = i
  · subst hj
    simp
  · simp [Finsupp.single_apply, Pi.single_apply, hj, Ne.symm hj]
theorem fcoord_basis {V ι : Type} [AddCommGroup V] [Module K V] [Fintype ι] [DecidableEq ι]
    (b : Basis ι K V) (X : InfinitePlace K → Matrix ι ι ℂ) (v : InfinitePlace K) (i : ι) :
    fcoord b X v (b i) = ((X v)⁻¹).col i := by
  unfold fcoord
  rw [vecAt_basis]
  ext j
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]
def Iso.umat (I : Iso A B) (v : InfinitePlace K) : Matrix B.ι A.ι ℂ :=
  (B.X v)⁻¹ * (LinearMap.toMatrix A.b B.b I.e.toLinearMap).map v.embedding * A.X v
theorem Iso.fcoord_eq (I : Iso A B) (hA : FrameOK A) (v : InfinitePlace K) (x : A.V) :
    fcoord B.b B.X v (I.e x) = (I.umat v).mulVec (fcoord A.b A.X v x) := by
  have hv : vecAt B.b v (I.e x) =
      ((LinearMap.toMatrix A.b B.b I.e.toLinearMap).map v.embedding).mulVec (vecAt A.b v x) := by
    funext i
    show v.embedding (B.b.repr (I.e x) i) =
      (((LinearMap.toMatrix A.b B.b I.e.toLinearMap).map v.embedding).mulVec
        (v.embedding ∘ (A.b.repr x))) i
    rw [← RingHom.map_mulVec, LinearMap.toMatrix_mulVec_repr]
    rfl
  unfold fcoord
  rw [hv]
  simp only [Iso.umat, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (hA v),
    Matrix.mul_one]
theorem Iso.umat_star_mul [IsTotallyComplex K] (I : Iso A B) (hA : FrameOK A)
    (v : InfinitePlace K) : (I.umat v).conjTranspose * I.umat v = 1 := by
  have hcol : ∀ i, fcoord B.b B.X v (I.e (A.b i)) = fun k => (I.umat v * (A.X v)⁻¹) k i := by
    intro i
    rw [I.fcoord_eq hA, fcoord_basis]
    ext k
    simp [Matrix.mulVec, dotProduct, Matrix.mul_apply]
  have hG : (I.umat v * (A.X v)⁻¹).conjTranspose * (I.umat v * (A.X v)⁻¹) =
      ((A.X v)⁻¹).conjTranspose * (A.X v)⁻¹ := by
    ext i j
    have h1 := I.maj v (A.b i) (A.b j)
    have h2 := congrFun (congrFun (gramOf_maj A.b A.X v) i) j
    simp only [gramOf, Matrix.of_apply] at h2
    rw [← h2, ← h1]
    simp only [majAt, hcol, Matrix.mul_apply, Matrix.conjTranspose_apply]
  have hPu : IsUnit ((A.X v)⁻¹) :=
    (Matrix.isUnit_iff_isUnit_det _).2 (Matrix.isUnit_nonsing_inv_det _ (hA v))
  have hPHu : IsUnit ((A.X v)⁻¹).conjTranspose := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_conjTranspose]
    exact ((Matrix.isUnit_iff_isUnit_det _).1 hPu).star
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc] at hG
  have hG2 := hPHu.mul_left_cancel hG
  rw [← Matrix.mul_assoc] at hG2
  have hG3 : (I.umat v).conjTranspose * I.umat v * (A.X v)⁻¹ = 1 * (A.X v)⁻¹ := by
    rw [hG2, Matrix.one_mul]
  exact hPu.mul_right_cancel hG3
theorem Iso.umat_mul_symm (I : Iso A B) (hA : FrameOK A) (v : InfinitePlace K) :
    I.umat v * I.symm.umat v = 1 := by
  have hB := I.frameOK hA
  have hM : (LinearMap.toMatrix A.b B.b I.e.toLinearMap) *
      (LinearMap.toMatrix B.b A.b I.symm.e.toLinearMap) = 1 := by
    rw [← LinearMap.toMatrix_comp]
    have hc : I.e.toLinearMap ∘ₗ I.symm.e.toLinearMap = LinearMap.id := by
      ext y
      exact I.e.apply_symm_apply y
    rw [hc, LinearMap.toMatrix_id]
  have hM' : (LinearMap.toMatrix A.b B.b I.e.toLinearMap).map v.embedding *
      (LinearMap.toMatrix B.b A.b I.symm.e.toLinearMap).map v.embedding = 1 := by
    rw [← Matrix.map_mul, hM, Matrix.map_one _ (map_zero _) (map_one _)]
  unfold Iso.umat
  simp only [Matrix.mul_assoc]
  rw [Matrix.mul_nonsing_inv_cancel_left _ _ (hA v),
    ← Matrix.mul_assoc ((LinearMap.toMatrix A.b B.b I.e.toLinearMap).map v.embedding), hM',
    Matrix.one_mul, Matrix.nonsing_inv_mul _ (hB v)]
theorem Iso.umat_conjTranspose [IsTotallyComplex K] (I : Iso A B) (hA : FrameOK A)
    (v : InfinitePlace K) : (I.umat v).conjTranspose = I.symm.umat v := by
  calc (I.umat v).conjTranspose
      = (I.umat v).conjTranspose * (I.umat v * I.symm.umat v) := by
        rw [I.umat_mul_symm hA, Matrix.mul_one]
    _ = I.symm.umat v := by
        rw [← Matrix.mul_assoc, I.umat_star_mul hA, Matrix.one_mul]
theorem Iso.umat_mul_star [IsTotallyComplex K] (I : Iso A B) (hA : FrameOK A)
    (v : InfinitePlace K) : I.umat v * (I.umat v).conjTranspose = 1 := by
  rw [I.umat_conjTranspose hA, I.umat_mul_symm hA]
def Iso.dual [IsTotallyComplex K] (I : Iso A B) (hA : FrameOK A) :
    Iso (HLatOps.dual A) (HLatOps.dual B) where
  e := I.e.symm.dualMap
  map_L := by
    ext g
    constructor
    · rintro ⟨f, hf, rfl⟩
      intro y hy
      exact hf (I.e.symm y) (I.symm.mem_L.2 hy)
    · intro hg
      refine ⟨I.e.dualMap g, fun x hx => hg (I.e x) (I.mem_L.2 hx), ?_⟩
      apply LinearMap.ext
      intro y
      show g (I.e (I.e.symm y)) = g y
      rw [LinearEquiv.apply_symm_apply]
  norm := by
    intro v f
    have hB := I.frameOK hA
    show cnorm (fcoord B.b.dualBasis (dualFrame B.X) v (I.e.symm.dualMap f)) =
      cnorm (fcoord A.b.dualBasis (dualFrame A.X) v f)
    set φB := fcoord B.b.dualBasis (dualFrame B.X) v (I.e.symm.dualMap f) with hφB
    set φA := fcoord A.b.dualBasis (dualFrame A.X) v f with hφA
    have hpair : ∀ x : A.V, ((I.umat v).transpose.mulVec φB) ⬝ᵥ fcoord A.b A.X v x =
        φA ⬝ᵥ fcoord A.b A.X v x := by
      intro x
      rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, ← I.fcoord_eq hA]
      have h1 := DualPolygon.ident_sum_fcoord B.b B.X hB v (I.e.symm.dualMap f) (I.e x)
      have h2 := DualPolygon.ident_sum_fcoord A.b A.X hA v f x
      have h3 : (I.e.symm.dualMap f) (I.e x) = f x := by
        show f (I.e.symm (I.e x)) = f x
        rw [LinearEquiv.symm_apply_apply]
      rw [h3] at h1
      exact h1.trans h2.symm
    have hw : (I.umat v).transpose.mulVec φB = φA := by
      have h0 : ∀ i, (Matrix.vecMul ((I.umat v).transpose.mulVec φB) (A.X v)⁻¹) i =
          (Matrix.vecMul φA (A.X v)⁻¹) i := by
        intro i
        have := hpair (A.b i)
        rw [fcoord_basis] at this
        exact this
      have h1 : Matrix.vecMul ((I.umat v).transpose.mulVec φB) (A.X v)⁻¹ =
          Matrix.vecMul φA (A.X v)⁻¹ := funext h0
      have h2 := congrArg (fun w => Matrix.vecMul w (A.X v)) h1
      simpa [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (hA v)] using h2
    have hU : ((I.umat v).transpose).conjTranspose * (I.umat v).transpose = 1 := by
      have : ((I.umat v).transpose).conjTranspose * (I.umat v).transpose =
          (I.umat v * (I.umat v).conjTranspose).transpose := by
        rw [Matrix.transpose_mul]
        congr 1
      rw [this, I.umat_mul_star hA, Matrix.transpose_one]
    rw [← hw, cnorm_mulVec hU]
end DualSec
section HtMap
variable {K : Type} [Field K] [NumberField K] [StarRing K]
end HtMap
section Emb
variable {K : Type} [Field K] [NumberField K] [StarRing K]
end Emb
section Ext
open TensorProduct
variable {K K' : Type} [Field K] [NumberField K] [StarRing K] [Field K'] [NumberField K']
  [StarRing K'] [Algebra K K']
end Ext
section Record
open Formalism.BasicNotions.DV
example (D : D7) (L : SizeData₂ D) (u : D.what₂.Word) : L.NuH u = withL (D.div.Nu u) (L.NuLat u) := rfl
example (D : D7) (u : D.what₂.Word) :
    (D.fm u).ramLat = withL ((D.fm u).lat 0) (D.fm u).ramL := rfl
end Record
section Checks
variable {K : Type} [Field K] [NumberField K] [StarRing K]
example (A : HLat K) : (dual A).mu = A.muDual := rfl
example (A : HLat K) : (dual A).muMax = A.muMaxDual := rfl
example (A : HLat K) : (dual A).muMin = A.muMinDual := rfl
example (A : HLat K) : withL A A.L = A := rfl
example {V : Type} [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
    [Module.Finite K V] (L : Submodule (𝓞 K) V) (H : InfinitePlace K → V → V → ℂ) :
    ofForm L H = ofFormB (Module.finBasis K V) L H := rfl
example (A : HLat K) (L' : Submodule (𝓞 K) A.V) : withL A L' = { A with L := L' } := rfl
example (A : HLat K) (L' : Submodule (𝓞 K) A.V) : (withL A L').mu = muDef A.b A.X L' := rfl
end Checks
end Formalism.L2.GlobalTheoryTheory.HLatOps



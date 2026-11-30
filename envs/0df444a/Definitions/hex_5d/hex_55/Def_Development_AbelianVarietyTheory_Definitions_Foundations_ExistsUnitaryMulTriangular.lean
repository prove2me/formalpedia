-- Prove2me | Definitions.hex_5d.hex_55.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsUnitaryMulTriangular
-- name    : Development_AbelianVarietyTheory_Definitions_Foundations_ExistsUnitaryMulTriangular
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T07:19:30.60266+00:00
-- url     : https://prove2.me/theorems/5d5589fd-f850-5ffd-a48c-821f42fcaf41
-- title:
--   Exists Unitary Mul Triangular
-- statement:
--   Definitions and structural lemmas for Exists Unitary Mul Triangular, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ExistsUnitaryMulTriangular.lean

import Mathlib
import Definitions.hex_61.hex_5d.Def_Formalism_SatakeDualWeyl_DualWeylRepApply
import Definitions.hex_28.hex_b2.Def_Formalism_HarderNarasimhan_StatementPl
import Definitions.hex_60.hex_bb.Def_Formalism_LocalRingCardinality_DataArith
import Definitions.hex_68.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeHasBasisAtEveryFinitePlace
import Definitions.hex_53.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ActPMemLocPNabStdOfIsBasisAt
import Definitions.hex_45.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IntegralConjInnerMulInnerOfIsEmptyEquiv
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_35.hex_e9.Thm_Formalism_GradedWeylDivisibility_algHom_det_of
import Theorems.hex_36.hex_04.Thm_Formalism_GradedWeylDivisibility_dualWeylMap
import Theorems.hex_96.hex_4f.Thm_Formalism_GradedWeylDivisibility_dualWeylNonDom
import Theorems.hex_e5.hex_c4.Thm_Formalism_GradedWeylDivisibility_dualWeylRowStable
import Theorems.hex_58.hex_66.Thm_Formalism_GradedWeylDivisibility_ldlat_rowAct_one
import Theorems.hex_1d.hex_5d.Thm_Formalism_GradedWeylDivisibility_nablaLKBasis
import Theorems.hex_c9.hex_1a.Thm_Formalism_GradedWeylDivisibility_rowActMul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_34.hex_a8.Thm_Formalism_GradedWeylDivisibility_sSBasis
import Theorems.hex_d2.hex_c4.Thm_Formalism_GradedWeylDivisibility_sSIdxFinite
import Theorems.hex_68.hex_af.Thm_Formalism_GradedWeylDivisibility_standardMonomialSpanDomain
import Theorems.hex_a1.hex_05.Thm_Formalism_GradedWeylDivisibility_sum_initW_eq_shapeDeg
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ac.hex_fa.Thm_Formalism_PairingDivisionLocalBalance_GeV_add
import Theorems.hex_08.hex_e3.Thm_Formalism_PairingDivisionLocalBalance_GeV_mul
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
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
attribute [local simp] Formalism.H.dualEquiv_apply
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
open MvPolynomial NumberField IsDedekindDomain MeasureTheory
open Formalism.GradedWeylDivisibility (dualWeyl rowAct initMinor lpMinor hw shapeDeg colW initW nuNext ssIdx)
open scoped Matrix ComplexConjugate InnerProductSpace
noncomputable section
namespace GlobalTheory.DualWeyl
variable {N : ℕ}
abbrev Pol (N : ℕ) (R : Type) [CommRing R] : Type := MvPolynomial (Fin N × Fin N) R
abbrev nabla (la : Fin N → ℕ) (R : Type) [CommRing R] : Submodule R (Pol N R) := dualWeyl R N N la
def size (la : Fin N → ℕ) : ℕ := ∑ i, la i
section Ring
variable {R S : Type} [CommRing R] [CommRing S]
def evalAt (y : Matrix (Fin N) (Fin N) R) : Pol N R →ₐ[R] R := aeval fun v => y v.1 v.2
def colAct (b : Matrix (Fin N) (Fin N) R) : Pol N R →ₐ[R] Pol N R :=
  aeval fun v => ∑ t : Fin N, X (v.1, t) * C (b t v.2)
def diagChar (la : Fin N → ℕ) (b : Matrix (Fin N) (Fin N) R) : R := ∏ i, b i i ^ la i
@[simp] theorem evalAt_X (y : Matrix (Fin N) (Fin N) R) (v : Fin N × Fin N) : evalAt y (X v) = y v.1 v.2 := by
  simp [evalAt]
theorem evalAt_colAct (y b : Matrix (Fin N) (Fin N) R) (f : Pol N R) :
    evalAt y (colAct b f) = evalAt (y * b) f := by
  have : (evalAt y).comp (colAct b) = evalAt (y * b) := by
    apply MvPolynomial.algHom_ext
    intro v
    simp [colAct, evalAt, Matrix.mul_apply]
  exact DFunLike.congr_fun this f
theorem colAct_initMinor {s : ℕ} (I : Fin s → Fin N) (hs : s ≤ N) (b : Matrix (Fin N) (Fin N) R)
    (hb : b.BlockTriangular id) :
    colAct b (initMinor R I hs) = diagChar (initW N s) b • initMinor R I hs := by
  have hsum : ∀ (F : Fin N → Pol N R), (∀ t : Fin N, s ≤ t.val → F t = 0) →
      ∑ t, F t = ∑ q : Fin s, F (Fin.castLE hs q) := by
    intro F hF
    symm
    refine Finset.sum_of_injOn (Fin.castLE hs) (fun _ _ _ _ h => Fin.castLE_injective hs h)
      (fun _ _ => Finset.mem_univ _) ?_ (fun _ _ => rfl)
    intro t _ ht
    refine hF t ?_
    by_contra h
    exact ht ⟨⟨t.val, by omega⟩, by simp, by ext; simp⟩
  have hb' : (Matrix.of fun p q : Fin s => (C (b (Fin.castLE hs p) (Fin.castLE hs q)) : Pol N R)).BlockTriangular id := by
    intro p q hpq
    simp only [Matrix.of_apply]
    rw [hb (show id (Fin.castLE hs q) < id (Fin.castLE hs p) from hpq), map_zero]
  unfold initMinor
  rw [Formalism.GradedWeylDivisibility.algHom_det_of]
  have h1 : (Matrix.of fun p q : Fin s => colAct b (X (I p, Fin.castLE hs q))) =
      (Matrix.of fun p q : Fin s => (X (I p, Fin.castLE hs q) : Pol N R)) *
        (Matrix.of fun p q : Fin s => (C (b (Fin.castLE hs p) (Fin.castLE hs q)) : Pol N R)) := by
    ext1 p q
    simp only [Matrix.of_apply, Matrix.mul_apply, colAct, aeval_X]
    refine hsum _ fun t ht => ?_
    rw [hb (show id (Fin.castLE hs q) < id t from ?_), map_zero, mul_zero]
    have := q.2
    simp only [id, Fin.lt_def, Fin.val_castLE]
    omega
  rw [h1, Matrix.det_mul, Matrix.det_of_isUpperTriangular hb', smul_eq_C_mul, mul_comm]
  congr 1
  simp only [Matrix.of_apply, diagChar, map_prod, map_pow]
  symm
  refine (Finset.prod_of_injOn (Fin.castLE hs) (fun _ _ _ _ h => Fin.castLE_injective hs h)
      (fun _ _ => Finset.mem_univ _) ?_ (fun q _ => ?_)).symm
  · intro t _ ht
    have : ¬ t.val < s := fun h => ht ⟨⟨t.val, h⟩, by simp, by ext; simp⟩
    simp [initW, this]
  · simp [initW]
theorem colAct_of_mem [IsDomain R] {la : Fin N → ℕ} {f : Pol N R} (hf : f ∈ nabla la R)
    (b : Matrix (Fin N) (Fin N) R) (hb : b.BlockTriangular id) : colAct b f = diagChar la b • f := by
  unfold nabla at hf
  rw [Formalism.GradedWeylDivisibility.standardMonomialSpanDomain R N N la] at hf
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨K, sz, hsz, I, rfl, rfl⟩ := hx
    unfold Formalism.GradedWeylDivisibility.bideterminant
    rw [map_prod, ← Formalism.GradedWeylDivisibility.sum_initW_eq_shapeDeg]
    simp only [colAct_initMinor _ _ b hb]
    rw [Finset.prod_smul]
    congr 1
    simp only [diagChar, Finset.sum_apply]
    rw [Finset.prod_comm]
    simp only [Finset.prod_pow_eq_pow_sum]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy, smul_add]
  | smul c x _ hx => rw [map_smul, hx, smul_comm]
end Ring
def width (la : Fin N → ℕ) : ℕ := Finset.univ.sup la
def colLen (la : Fin N → ℕ) (c : ℕ) : ℕ := (Finset.univ.filter fun i => c < la i).card
theorem colLen_le (la : Fin N → ℕ) (c : ℕ) : colLen la c ≤ N :=
  (Finset.card_filter_le _ _).trans (by simp)
abbrev Tableau (la : Fin N → ℕ) : Type := (c : Fin (width la)) → Fin (colLen la c) → Fin N
def IsStandard {la : Fin N → ℕ} (T : Tableau la) : Prop :=
  (∀ c, StrictMono (T c)) ∧
    ∀ (c c' : Fin (width la)), c ≤ c' → ∀ (p : ℕ) (h : p < colLen la c) (h' : p < colLen la c'),
      T c ⟨p, h⟩ ≤ T c' ⟨p, h'⟩
def StdTableau (la : Fin N → ℕ) : Type := {T : Tableau la // IsStandard T}
instance (la : Fin N → ℕ) : Finite (StdTableau la) := by unfold StdTableau; infer_instance
instance (la : Fin N → ℕ) : Fintype (StdTableau la) := Fintype.ofFinite _
def canon (la : Fin N → ℕ) : Tableau la := fun c => Fin.castLE (colLen_le la c)
theorem isStandard_canon (la : Fin N → ℕ) : IsStandard (canon la) :=
  ⟨fun _ => Fin.strictMono_castLE _, fun _ _ _ _ _ _ => le_rfl⟩
instance (la : Fin N → ℕ) : Inhabited (StdTableau la) := ⟨⟨canon la, isStandard_canon la⟩⟩
def bideterminant (la : Fin N → ℕ) (R : Type) [CommRing R] (T : Tableau la) : Pol N R :=
  Formalism.GradedWeylDivisibility.bideterminant R (fun c : Fin (width la) => colLen la c) (fun c => colLen_le la c) T
def extremal (la : Fin N → ℕ) (R : Type) [CommRing R] : Pol N R := hw R le_rfl la
section Ring
variable {R S : Type} [CommRing R] [CommRing S] {la : Fin N → ℕ}
end Ring
def rho (la : Fin N → ℕ) (R : Type) [CommRing R] : Representation R (Matrix (Fin N) (Fin N) R) (nabla la R) where
  toFun g := (rowAct R gᵀ).toLinearMap.restrict fun f hf => Formalism.GradedWeylDivisibility.dualWeylRowStable R N N la _ f hf
  map_one' := by
    refine LinearMap.ext fun f => Subtype.ext ?_
    change rowAct R (1 : Matrix (Fin N) (Fin N) R)ᵀ f.1 = f.1
    rw [Matrix.transpose_one, Formalism.GradedWeylDivisibility.ldlat_rowAct_one]
    rfl
  map_mul' g h := by
    refine LinearMap.ext fun f => Subtype.ext ?_
    change rowAct R (g * h)ᵀ f.1 = rowAct R gᵀ (rowAct R hᵀ f.1)
    rw [Matrix.transpose_mul, ← Formalism.GradedWeylDivisibility.rowActMul R N N]
    rfl
def rhoGL (la : Fin N → ℕ) (R : Type) [CommRing R] : Representation R (GL (Fin N) R) (nabla la R) :=
  (rho la R).comp (Units.coeHom _)
def baseChange (la : Fin N → ℕ) {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) :
    nabla la R →ₛₗ[φ] nabla la S where
  toFun f := ⟨map φ f.1, Formalism.GradedWeylDivisibility.dualWeylMap R S φ N N la f.1 f.2⟩
  map_add' f g := Subtype.ext (map_add _ _ _)
  map_smul' c f := Subtype.ext (by simp [smul_eq_C_mul])
section Ring
variable {R S : Type} [CommRing R] [CommRing S] {la : Fin N → ℕ}
end Ring
abbrev Idx (la : Fin N → ℕ) : Type := ssIdx N N la
instance (la : Fin N → ℕ) : Finite (Idx la) := (Formalism.GradedWeylDivisibility.sSIdxFinite N N la).to_subtype
instance (la : Fin N → ℕ) : Fintype (Idx la) := Fintype.ofFinite _
def intVec (la : Fin N → ℕ) : Idx la → Pol N ℤ := (Formalism.GradedWeylDivisibility.sSBasis ℤ N N la).choose
theorem intVec_spec (la : Fin N → ℕ) (K : Type) [Field K] [CharZero K] :
    LinearIndependent K (fun i => map (Int.castRingHom K) (intVec la i)) ∧
      Submodule.span K (Set.range fun i => map (Int.castRingHom K) (intVec la i)) = nabla la K := by
  have h := Formalism.GradedWeylDivisibility.nablaLKBasis ℤ K (algebraMap ℤ K).injective_int N N la (intVec la) _
    (Formalism.GradedWeylDivisibility.sSBasis ℤ N N la).choose_spec.1 1 (by simp)
  simpa [Formalism.GradedWeylDivisibility.ldlat_rowAct_one] using h
def basis (la : Fin N → ℕ) (K : Type) [Field K] [CharZero K] : Module.Basis (Idx la) K (nabla la K) :=
  (Module.Basis.span (intVec_spec la K).1).map (LinearEquiv.ofEq _ _ (intVec_spec la K).2)
instance (la : Fin N → ℕ) (K : Type) [Field K] [CharZero K] : FiniteDimensional K (nabla la K) :=
  Module.Finite.of_basis (basis la K)
def dim (la : Fin N → ℕ) : ℕ := Module.finrank ℂ (nabla la ℂ)
theorem dim_eq_card (la : Fin N → ℕ) : dim la = Fintype.card (Idx la) :=
  Module.finrank_eq_card_basis (basis la ℂ)
section Fields
variable {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L] {la : Fin N → ℕ}
end Fields
abbrev UN (N : ℕ) : Type := Matrix.unitaryGroup (Fin N) ℂ
scoped instance measurableSpaceUN : MeasurableSpace (UN N) := borel _
scoped instance borelSpaceUN : BorelSpace (UN N) := ⟨rfl⟩
def haarU (N : ℕ) : Measure (UN N) := haarProb (UN N)
instance : (haarU N).IsHaarMeasure := haarProb_isHaarMeasure _
instance : IsProbabilityMeasure (haarU N) := haarProb_isProbabilityMeasure _
instance : (haarU N).IsMulRightInvariant := haarProb_isMulRightInvariant
def form (la : Fin N → ℕ) (f f' : Pol N ℂ) : ℂ :=
  (dim la : ℂ) * ∫ g : UN N, evalAt g.1 f * conj (evalAt g.1 f') ∂haarU N
def normSq (la : Fin N → ℕ) (f : Pol N ℂ) : ℝ :=
  (dim la : ℝ) * ∫ g : UN N, ‖evalAt g.1 f‖ ^ 2 ∂haarU N
def rhoU (la : Fin N → ℕ) : Representation ℂ (UN N) (nabla la ℂ) :=
  (rho la ℂ).comp (Matrix.unitaryGroup (Fin N) ℂ).subtype
section Metric
variable {la : Fin N → ℕ}
theorem continuous_evalAt (f : Pol N ℂ) : Continuous fun y : Matrix (Fin N) (Fin N) ℂ => evalAt y f := by
  induction f using MvPolynomial.induction_on with
  | C a => simpa [evalAt] using continuous_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p v hp =>
    simp only [map_mul, evalAt_X]
    exact hp.mul (continuous_apply_apply _ _)
theorem continuous_evalAt_coe (f : Pol N ℂ) : Continuous fun g : UN N => evalAt g.1 f :=
  (continuous_evalAt f).comp continuous_subtype_val
theorem integrable_mul_conj (f f' : Pol N ℂ) :
    Integrable (fun g : UN N => evalAt g.1 f * conj (evalAt g.1 f')) (haarU N) :=
  integrable_of_continuous_of_compactSpace _
    ((continuous_evalAt_coe f).mul (Complex.continuous_conj.comp (continuous_evalAt_coe f')))
theorem form_self (f : Pol N ℂ) : form la f f = normSq la f := by
  simp only [form, normSq, Complex.mul_conj', ← Complex.ofReal_pow, integral_complex_ofReal]
  push_cast
  rfl
theorem normSq_nonneg (f : Pol N ℂ) : 0 ≤ normSq la f :=
  mul_nonneg (Nat.cast_nonneg _) (integral_nonneg fun _ => by positivity)
theorem conj_form (f f' : Pol N ℂ) : conj (form la f f') = form la f' f := by
  simp only [form, map_mul, ← integral_conj, map_natCast, Complex.conj_conj, mul_comm]
theorem form_add_left (f₁ f₂ f' : Pol N ℂ) : form la (f₁ + f₂) f' = form la f₁ f' + form la f₂ f' := by
  simp only [form, map_add, add_mul]
  rw [integral_add (integrable_mul_conj _ _) (integrable_mul_conj _ _), mul_add]
theorem form_smul_left (c : ℂ) (f f' : Pol N ℂ) : form la (c • f) f' = c * form la f f' := by
  simp only [form, map_smul, smul_eq_mul, mul_assoc, integral_const_mul]
  ring
theorem form_add_right (f f₁ f₂ : Pol N ℂ) : form la f (f₁ + f₂) = form la f f₁ + form la f f₂ := by
  rw [← conj_form, form_add_left, map_add, conj_form, conj_form]
theorem form_smul_right (c : ℂ) (f f' : Pol N ℂ) : form la f (c • f') = conj c * form la f f' := by
  rw [← conj_form, form_smul_left, map_mul, conj_form]
theorem exists_unitary_mul_triangular (y : Matrix (Fin N) (Fin N) ℂ) :
    ∃ (u : UN N) (b : Matrix (Fin N) (Fin N) ℂ), b.BlockTriangular id ∧ y = u.1 * b := by
  let e := EuclideanSpace.basisFun (Fin N) ℂ
  let v : Fin N → EuclideanSpace ℂ (Fin N) := fun s => WithLp.toLp 2 fun a => y a s
  have h : Module.finrank ℂ (EuclideanSpace ℂ (Fin N)) = Fintype.card (Fin N) := by simp
  let o := InnerProductSpace.gramSchmidtOrthonormalBasis h v
  refine ⟨⟨e.toBasis.toMatrix o, e.toMatrix_orthonormalBasis_mem_unitary o⟩, o.toBasis.toMatrix v,
    InnerProductSpace.gramSchmidtOrthonormalBasis_inv_isUpperTriangular h v, ?_⟩
  change y = e.toBasis.toMatrix o.toBasis * o.toBasis.toMatrix v
  rw [Module.Basis.toMatrix_mul_toMatrix]
  ext a s
  simp [Module.Basis.toMatrix_apply, e, v]
theorem eq_zero_of_evalAt_unitary {f : Pol N ℂ} (hf : f ∈ nabla la ℂ) (h : ∀ g : UN N, evalAt g.1 f = 0) :
    f = 0 := by
  refine MvPolynomial.funext fun x => ?_
  obtain ⟨u, b, hb, hy⟩ := exists_unitary_mul_triangular (Matrix.of fun a s => x (a, s))
  have h1 : eval x f = evalAt (Matrix.of fun a s => x (a, s)) f := by
    simp [evalAt, aeval_eq_eval]
  rw [h1, hy, ← evalAt_colAct, colAct_of_mem hf b hb, map_smul, h u]
  simp
theorem normSq_pos {f : Pol N ℂ} (hf : f ∈ nabla la ℂ) (h0 : f ≠ 0) : 0 < normSq la f := by
  have : Nontrivial (nabla la ℂ) := ⟨⟨⟨f, hf⟩, 0, fun h => h0 (congrArg Subtype.val h)⟩⟩
  have hd : 0 < dim la := Module.finrank_pos
  refine mul_pos (by exact_mod_cast hd) ?_
  obtain ⟨g, hg⟩ : ∃ g : UN N, evalAt g.1 f ≠ 0 := by
    by_contra h
    push Not at h
    exact h0 (eq_zero_of_evalAt_unitary hf h)
  exact Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := g)
    ((continuous_evalAt_coe f).norm.pow 2) (HasCompactSupport.of_compactSpace _) (fun k => by positivity)
    (by simpa using hg)
end Metric
def Space (la : Fin N → ℕ) : Type := nabla la ℂ
instance (la : Fin N → ℕ) : AddCommGroup (Space la) := inferInstanceAs (AddCommGroup (nabla la ℂ))
instance (la : Fin N → ℕ) : Module ℂ (Space la) := inferInstanceAs (Module ℂ (nabla la ℂ))
instance (la : Fin N → ℕ) : FiniteDimensional ℂ (Space la) := inferInstanceAs (FiniteDimensional ℂ (nabla la ℂ))
def toSpace (la : Fin N → ℕ) : nabla la ℂ ≃ₗ[ℂ] Space la := LinearEquiv.refl ℂ _
@[reducible] def core (la : Fin N → ℕ) : InnerProductSpace.Core ℂ (Space la) where
  inner f f' := form la ((toSpace la).symm f').1 ((toSpace la).symm f).1
  conj_inner_symm f f' := conj_form _ _
  re_inner_nonneg f := by
    rw [form_self]
    exact normSq_nonneg _
  add_left f f' g := by
    simp only [map_add, Submodule.coe_add, form_add_right]
  smul_left f g c := by
    simp only [map_smul, Submodule.coe_smul, form_smul_right]
  definite f hf := by
    by_contra h
    have h1 : ((toSpace la).symm f).1 ≠ 0 := fun h2 => h (by
      rw [← (toSpace la).symm.map_eq_zero_iff]
      exact Subtype.ext h2)
    rw [form_self, Complex.ofReal_eq_zero] at hf
    exact (normSq_pos ((toSpace la).symm f).2 h1).ne' hf
instance (la : Fin N → ℕ) : NormedAddCommGroup (Space la) := (core la).toNormedAddCommGroup
instance (la : Fin N → ℕ) : InnerProductSpace ℂ (Space la) := InnerProductSpace.ofCore (core la).toCore
def rhoSpace (la : Fin N → ℕ) : Representation ℂ (UN N) (Space la) := rhoU la
section Space
variable {la : Fin N → ℕ}
def evSpace (la : Fin N → ℕ) (y : Matrix (Fin N) (Fin N) ℂ) : Module.Dual ℂ (Space la) :=
  (evalAt y).toLinearMap ∘ₗ (nabla la ℂ).subtype ∘ₗ (toSpace la).symm.toLinearMap
end Space
def onBasis (la : Fin N → ℕ) : OrthonormalBasis (Idx la) ℂ (Space la) :=
  (stdOrthonormalBasis ℂ (Space la)).reindex (Fintype.equivFinOfCardEq (dim_eq_card la).symm).symm
def IsOrthoFrame (H X : Matrix (Fin N) (Fin N) ℂ) : Prop := Xᵀ * H * X.map conj = 1
def covFrame (la : Fin N → ℕ) (X : Matrix (Fin N) (Fin N) ℂ) : Matrix (Idx la) (Idx la) ℂ :=
  (basis la ℂ).toMatrix fun j => rho la ℂ X ((toSpace la).symm (onBasis la j))
def funFrame (la : Fin N → ℕ) (X : Matrix (Fin N) (Fin N) ℂ) : Matrix (Idx la) (Idx la) ℂ := covFrame la (X⁻¹)ᵀ
section Frames
variable {K : Type} [Field K] {la : Fin N → ℕ}
def covForm (la : Fin N → ℕ) (σ : K →+* ℂ) (X : Matrix (Fin N) (Fin N) ℂ) (f f' : nabla la K) : ℂ :=
  form la (rho la ℂ X⁻¹ (baseChange la σ f)).1 (rho la ℂ X⁻¹ (baseChange la σ f')).1
def covNormSq (la : Fin N → ℕ) (σ : K →+* ℂ) (X : Matrix (Fin N) (Fin N) ℂ) (f : nabla la K) : ℝ :=
  normSq la (rho la ℂ X⁻¹ (baseChange la σ f)).1
def funForm (la : Fin N → ℕ) (σ : K →+* ℂ) (X : Matrix (Fin N) (Fin N) ℂ) (f f' : nabla la K) : ℂ :=
  form la (rowAct ℂ X (map σ f.1)) (rowAct ℂ X (map σ f'.1))
def funNormSq (la : Fin N → ℕ) (σ : K →+* ℂ) (X : Matrix (Fin N) (Fin N) ℂ) (f : nabla la K) : ℝ :=
  normSq la (rowAct ℂ X (map σ f.1))
variable [NumberField K]
end Frames
section Lattices
open Formalism.L2.DIV (colLat IsBasisAt toK gLat)
open Formalism.HermitianLatticesTheory (localization₂)
def stdLat (la : Fin N → ℕ) (K : Type) [Field K] [NumberField K] : Submodule (𝓞 K) (nabla la K) :=
  ((nabla la (𝓞 K)).map (toK K _)).comap ((nabla la K).subtype.restrictScalars (𝓞 K))
variable {K : Type} [Field K] [NumberField K] {la : Fin N → ℕ}
def covLat (la : Fin N → ℕ) (L : Submodule (𝓞 K) (Fin N → K)) : Submodule (𝓞 K) (nabla la K) :=
  ⨅ (w : HeightOneSpectrum (𝓞 K)) (B : GL (Fin N) K) (_ : IsBasisAt w L B),
    (localization₂ w.asIdeal (stdLat la K)).comap ((rhoGL la K B⁻¹).restrictScalars (𝓞 K))
def funLat (la : Fin N → ℕ) (L : Submodule (𝓞 K) (Fin N → K)) : Submodule (𝓞 K) (nabla la K) :=
  ⨅ (w : HeightOneSpectrum (𝓞 K)) (B : GL (Fin N) K) (_ : IsBasisAt w L B),
    (localization₂ w.asIdeal (stdLat la K)).comap
      ((rho la K (B : Matrix (Fin N) (Fin N) K)ᵀ).restrictScalars (𝓞 K))
variable [StarRing K]
def baseHLat (X : InfinitePlace K → Matrix (Fin N) (Fin N) ℂ) (L : Submodule (𝓞 K) (Fin N → K)) : Formalism.BasicNotions.HLat K where
  V := Fin N → K
  ι := Fin N
  b := Pi.basisFun K (Fin N)
  X := X
  L := L
def covHLat (la : Fin N → ℕ) (X : InfinitePlace K → Matrix (Fin N) (Fin N) ℂ) (L : Submodule (𝓞 K) (Fin N → K)) :
    Formalism.BasicNotions.HLat K where
  V := nabla la K
  ι := Idx la
  b := basis la K
  X := fun v => covFrame la (X v)
  L := covLat la L
def funHLat (la : Fin N → ℕ) (X : InfinitePlace K → Matrix (Fin N) (Fin N) ℂ) (L : Submodule (𝓞 K) (Fin N → K)) :
    Formalism.BasicNotions.HLat K where
  V := nabla la K
  ι := Idx la
  b := basis la K
  X := fun v => funFrame la (X v)
  L := funLat la L
variable {X : InfinitePlace K → Matrix (Fin N) (Fin N) ℂ} {L : Submodule (𝓞 K) (Fin N → K)}
end Lattices
example : width ![2, 1] = 2 ∧ colLen ![2, 1] 0 = 2 ∧ colLen ![2, 1] 1 = 1 ∧ size ![2, 1] = 3 := by decide
example (y : Matrix (Fin 2) (Fin 2) ℤ) : evalAt y (extremal ![1, 1] ℤ) = y 0 0 * y 1 1 - y 0 1 * y 1 0 := by
  simp [extremal, hw, nuNext, lpMinor, Fin.prod_univ_two, Matrix.det_fin_two]
example : extremal ![1, 0] ℤ = X (0, 0) := by
  simp [extremal, hw, nuNext, lpMinor, Fin.prod_univ_two]
example : (X (0, 1) : Pol 2 ℤ) ∉ nabla ![0, 1] ℤ := by
  intro h
  rw [nabla, Formalism.GradedWeylDivisibility.dualWeylNonDom ℤ 2 2 _ ⟨0, 1, by decide, by decide⟩] at h
  exact X_ne_zero _ ((Submodule.mem_bot ℤ).mp h)
example : (∃ T : Tableau ![1, 0], IsStandard T ∧ T ≠ canon _) ∧ ¬ IsStandard (la := ![1, 1]) fun _ _ => 0 := by
  refine ⟨⟨fun _ _ => 1, ⟨fun c p q hpq => ?_, fun _ _ _ _ _ _ => le_rfl⟩, fun h => ?_⟩, fun h => ?_⟩
  · exfalso
    revert c
    decide
  · revert h
    decide
  · have := h.1
    revert this
    decide
example : normSq ![1, 1] (extremal ![1, 1] ℂ) = dim ![1, 1] := by
  have h : ∀ g : UN 2, ‖evalAt g.1 (extremal ![1, 1] ℂ)‖ = 1 := fun g => by
    have h1 : evalAt g.1 (extremal ![1, 1] ℂ) = g.1.det := by
      simp [extremal, hw, nuNext, lpMinor, Fin.prod_univ_two, Matrix.det_fin_two]
    rw [h1]
    exact CStarRing.norm_of_mem_unitary (Matrix.det_of_mem_unitary g.2)
  simp [normSq, h]
end GlobalTheory.DualWeyl



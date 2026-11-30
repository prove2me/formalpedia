-- Prove2me | Definitions.hex_cb.hex_89.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CoordinateHomeomorphTensorProductMeasure
-- name    : CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CoordinateHomeomorphTensorProductMeasure
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T10:22:58.340897+00:00
-- url     : https://prove2.me/theorems/cb89e7ea-ceae-491f-80ff-7808249cd39a
-- title:
--   Coordinate Homeomorph Tensor Product Measure
-- statement:
--   Definitions and structural lemmas for Coordinate Homeomorph Tensor Product Measure, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/CoordinateHomeomorphTensorProductMeasure.lean

import Mathlib
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_0c.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OneVectorCcOfSiegelWeil
import Definitions.hex_0f.hex_29.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRingStatement
import Definitions.hex_27.hex_9e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CoordinateHaarMeasureStatement
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_e2.hex_81.Thm_GlobalTheory_CompanionTheory_SW_HaarCoord_hermMat_mem
import Theorems.hex_bc.hex_e3.Thm_GlobalTheory_CompanionTheory_SW_HaarCoord_sigR_sigR
import Theorems.hex_87.hex_9b.Thm_GlobalTheory_GaussMean_OneVec_sigR_sigR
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
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
noncomputable section
namespace GlobalTheory.CompanionTheory.SW.HermSplit
abbrev Pairs (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}
def pairMap (n : ℕ) : Fin n ⊕ Pairs n → Pairs (n + 1)
  | .inl j => ⟨(0, j.succ), Fin.succ_pos j⟩
  | .inr p => ⟨(p.1.1.succ, p.1.2.succ), Fin.succ_lt_succ_iff.2 p.2⟩
theorem pairMap_bijective (n : ℕ) : Function.Bijective (pairMap n) := by
  constructor
  · rintro (j | ⟨⟨i, j⟩, h⟩) (j' | ⟨⟨i', j'⟩, h'⟩) hh <;>
      simp_all [pairMap, Subtype.ext_iff, Prod.ext_iff, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]
  · rintro ⟨⟨i, j⟩, h⟩
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact absurd h (lt_irrefl _)
      | succ j => exact ⟨.inl j, rfl⟩
    | succ i =>
      induction j using Fin.cases with
      | zero => exact absurd h (Fin.not_lt_zero _)
      | succ j => exact ⟨.inr ⟨(i, j), Fin.succ_lt_succ_iff.1 h⟩, rfl⟩
def pairEquiv (n : ℕ) : Fin n ⊕ Pairs n ≃ Pairs (n + 1) := Equiv.ofBijective _ (pairMap_bijective n)
abbrev Coords (R K : Type) (n : ℕ) := (Fin n → R) × (Pairs n → K)
def splitE (R K : Type) (n : ℕ) : Coords R K (n + 1) ≃ R × (Fin n → K) × Coords R K n where
  toFun c := (c.1 0, fun j => c.2 (pairEquiv n (.inl j)), fun i => c.1 i.succ,
    fun p => c.2 (pairEquiv n (.inr p)))
  invFun q := ((Fin.cons q.1 q.2.2.1 : Fin (n + 1) → R),
    fun p => Sum.elim q.2.1 q.2.2.2 ((pairEquiv n).symm p))
  left_inv c := by
    refine Prod.ext ?_ ?_
    · funext i
      exact Fin.cases rfl (fun j => rfl) i
    · funext p
      obtain ⟨x, rfl⟩ := (pairEquiv n).surjective p
      rcases x with j | q <;> simp
  right_inv q := by
    obtain ⟨s, r, d, u⟩ := q
    simp
def splitH (R K : Type) [TopologicalSpace R] [TopologicalSpace K] (n : ℕ) :
    Coords R K (n + 1) ≃ₜ R × (Fin n → K) × Coords R K n where
  toEquiv := splitE R K n
  continuous_toFun := by
    refine ((continuous_apply 0).comp continuous_fst).prodMk
      ((continuous_pi fun j => (continuous_apply _).comp continuous_snd).prodMk
        ((continuous_pi fun i => (continuous_apply _).comp continuous_fst).prodMk
          (continuous_pi fun p => (continuous_apply _).comp continuous_snd)))
  continuous_invFun := by
    refine Continuous.prodMk (continuous_pi fun i => ?_) (continuous_pi fun p => ?_)
    · induction i using Fin.cases with
      | zero => exact continuous_fst
      | succ i =>
        exact (continuous_apply i).comp (continuous_fst.comp (continuous_snd.comp continuous_snd))
    · rcases hx : (pairEquiv n).symm p with j | q
      · simp only [hx, Sum.elim_inl]
        exact (continuous_apply j).comp (continuous_fst.comp continuous_snd)
      · simp only [hx, Sum.elim_inr]
        exact (continuous_apply q).comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
section Chart
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable (R : Type) [CommRing R] [Algebra F R]
def coordOf (σ : E →ₐ[F] E) (n : ℕ) (S : HermR R σ n) : Coords R (R ⊗[F] E) n :=
  ((fun i : Fin n => algebraMap F R (1 / 2) *
      Algebra.trace R (R ⊗[F] E) ((S : Matrix (Fin n) (Fin n) (R ⊗[F] E)) i i)),
    (fun p : Pairs n => (S : Matrix (Fin n) (Fin n) (R ⊗[F] E)) p.1.1 p.1.2))
def hermMat (σ : E →ₐ[F] E) (n : ℕ) (c : Coords R (R ⊗[F] E) n) : Matrix (Fin n) (Fin n) (R ⊗[F] E) :=
  fun i j => if h : i < j then c.2 ⟨(i, j), h⟩ else
    if h' : j < i then sigR R σ (c.2 ⟨(j, i), h'⟩) else algebraMap R (R ⊗[F] E) (c.1 i)
theorem hermMat_mem (hσ : IsCMExt F E σ) (n : ℕ) (c : Coords R (R ⊗[F] E) n) :
    hermMat R σ n c ∈ HermR R σ n := by
  intro a b
  rcases lt_trichotomy a b with h | h | h
  · simp only [hermMat, dif_pos h, dif_neg (not_lt_of_gt h)]
    exact GlobalTheory.GaussMean.OneVec.sigR_sigR R hσ _
  · subst h
    simp only [hermMat, lt_irrefl, dif_neg, not_false_eq_true]
    exact GlobalTheory.GaussMean.OneVec.sigR_algebraMap R _
  · simp [hermMat, h, not_lt_of_gt h]
def chart (hσ : IsCMExt F E σ) (n : ℕ) : HermR R σ n ≃ Coords R (R ⊗[F] E) n where
  toFun := coordOf R σ n
  invFun c := ⟨hermMat R σ n c, hermMat_mem R hσ n c⟩
  left_inv S := by
    apply Subtype.ext
    funext i j
    rcases lt_trichotomy i j with h | h | h
    · simp [hermMat, coordOf, h]
    · subst h
      simpa [hermMat, coordOf] using GlobalTheory.GaussMean.OneVec.fixed_eq R hσ (S.2 i i)
    · simpa [hermMat, coordOf, h, not_lt_of_gt h] using S.2 i j
  right_inv c := by
    refine Prod.ext ?_ ?_
    · funext i
      simpa [hermMat, coordOf] using GlobalTheory.GaussMean.OneVec.half_trace R hσ (c.1 i)
    · funext p
      simp [hermMat, coordOf, p.2]
variable [TopologicalSpace R] [IsTopologicalRing R]
theorem continuous_algebraMapK : Continuous (algebraMap R (R ⊗[F] E)) := by
  haveI : IsModuleTopology R (R ⊗[F] E) := ⟨rfl⟩
  haveI : ContinuousSMul R (R ⊗[F] E) := IsModuleTopology.toContinuousSMul R (R ⊗[F] E)
  have : (algebraMap R (R ⊗[F] E) : R → R ⊗[F] E) = fun r => r • (1 : R ⊗[F] E) := by
    funext r
    exact Algebra.algebraMap_eq_smul_one r
  rw [this]
  exact (continuous_id (X := R)).smul (continuous_const (y := (1 : R ⊗[F] E)))
def chartH (hσ : IsCMExt F E σ) (htr : Continuous (Algebra.trace R (R ⊗[F] E)))
    (hsig : Continuous (sigR R σ)) (n : ℕ) : HermR R σ n ≃ₜ Coords R (R ⊗[F] E) n where
  toEquiv := chart R hσ n
  continuous_toFun := by
    have hel : ∀ i j : Fin n, Continuous fun S : HermR R σ n =>
        (S : Matrix (Fin n) (Fin n) (R ⊗[F] E)) i j := fun i j =>
      (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)
    refine Continuous.prodMk (continuous_pi fun i => ?_) (continuous_pi fun p => hel _ _)
    exact continuous_const.mul (htr.comp (hel i i))
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => continuous_pi fun j => ?_) _
    by_cases h : i < j
    · simp only [hermMat, dif_pos h]
      exact (continuous_apply _).comp continuous_snd
    · by_cases h' : j < i
      · simp only [hermMat, dif_neg h, dif_pos h']
        exact hsig.comp ((continuous_apply _).comp continuous_snd)
      · simp only [hermMat, dif_neg h, dif_neg h']
        exact (continuous_algebraMapK R).comp ((continuous_apply i).comp continuous_fst)
end Chart
end GlobalTheory.CompanionTheory.SW.HermSplit



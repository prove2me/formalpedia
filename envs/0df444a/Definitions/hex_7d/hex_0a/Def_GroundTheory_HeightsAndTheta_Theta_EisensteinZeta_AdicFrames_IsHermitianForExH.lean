-- Prove2me | Definitions.hex_7d.hex_0a.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_IsHermitianForExH
-- name    : GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_IsHermitianForExH
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T13:38:37.01554+00:00
-- url     : https://prove2.me/theorems/7d0a8a6f-17fa-5f2b-83a4-474d0ec10e96
-- title:
--   Is Hermitian For Ex H
-- statement:
--   Definitions and structural lemmas for Is Hermitian For Ex H, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/EisensteinZeta/AdicFrames/IsHermitianForExH.lean

import Mathlib
import Definitions.hex_0b.hex_1b.Def_GroundTheory_AutomorphicForms_QuotientMeasure
import Definitions.hex_cb.hex_da.Def_GroundTheory_AutomorphicForms_CompactFormulaUnitary
import Definitions.hex_86.hex_1e.Def_GroundTheory_AutomorphicForms_AdelicUnitaryGroups
import Definitions.hex_12.hex_33.Def_GroundTheory_AutomorphicForms_AdelicUnitaryGroups_Lattice
import Definitions.hex_bb.hex_42.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharLocal
import Definitions.hex_f0.hex_40.Def_GroundTheory_HeightsAndTheta_Theta_GaussianExample
import Theorems.hex_93.hex_70.Thm_GroundTheory_Automorphic_AdelicGLn_diagonal_apply
import Theorems.hex_19.hex_75.Thm_GroundTheory_Automorphic_Anisotropic_rmatHom_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_14.hex_cc.Thm_GroundTheory_Automorphic_Reduction_coe_blockOneHom
import Theorems.hex_2d.hex_d9.Thm_GroundTheory_Automorphic_Reduction_coe_diagUnits
import Theorems.hex_74.hex_aa.Thm_GroundTheory_Automorphic_Reduction_finAt_apply
import Theorems.hex_a0.hex_32.Thm_GroundTheory_Automorphic_Reduction_finEval_apply
import Theorems.hex_44.hex_41.Thm_GroundTheory_Automorphic_Reduction_infAt_apply
import Theorems.hex_d1.hex_45.Thm_GroundTheory_Automorphic_Reduction_infEval_apply
import Theorems.hex_a5.hex_26.Thm_GroundTheory_Automorphic_RestrictedProduct_matrixUnitsEquiv_apply
import Theorems.hex_a6.hex_e8.Thm_GroundTheory_Automorphic_RightCosetSpace_conjOrbitFun_mk
import Theorems.hex_a1.hex_00.Thm_GroundTheory_Automorphic_RightCosetSpace_quotientKernelC_apply
import Theorems.hex_e8.hex_2a.Thm_GroundTheory_Automorphic_RightCosetSpace_quotientKernel_mk
import Theorems.hex_da.hex_3b.Thm_GroundTheory_Automorphic_RightCosetSpace_rightRegular_apply
import Theorems.hex_f7.hex_5f.Thm_GroundTheory_Automorphic_UnitaryRep_coe_restrict_apply
import Theorems.hex_72.hex_ec.Thm_GroundTheory_Automorphic_UnitaryRep_directSum_apply
import Theorems.hex_4d.hex_d9.Thm_GroundTheory_Automorphic_coe_iwasawaHomeomorph_apply
import Theorems.hex_bc.hex_05.Thm_GroundTheory_Automorphic_conj_conj
import Theorems.hex_5d.hex_bf.Thm_GroundTheory_Automorphic_discreteTopology_unitaryDiagonal_range
import Theorems.hex_a0.hex_42.Thm_GroundTheory_Automorphic_finiteAdeleUnitaryEquiv_apply
import Theorems.hex_76.hex_44.Thm_GroundTheory_Automorphic_matrixCoords_zero
import Theorems.hex_78.hex_8f.Thm_GroundTheory_Automorphic_unitaryPiEquiv_apply
import Theorems.hex_b7.hex_a6.Thm_GroundTheory_Global_IdeleClassGroup_ideleModule_mk
import Theorems.hex_00.hex_9b.Thm_GroundTheory_Global_IdeleGroup_coe_finiteEmbedding
import Theorems.hex_16.hex_4a.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj
import Theorems.hex_04.hex_92.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj_diagonal
import Theorems.hex_4e.hex_63.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteEmbedding
import Theorems.hex_f3.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj
import Theorems.hex_cb.hex_99.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj_diagonal
import Theorems.hex_c7.hex_30.Thm_GroundTheory_Global_IdeleGroup_coe_standardOpenSubgroupEquiv_symm_apply
import Theorems.hex_f7.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_unitsToUnits
import Theorems.hex_a4.hex_30.Thm_GroundTheory_Global_IdeleGroup_finiteAdeleSingle_apply_self
import Theorems.hex_01.hex_52.Thm_GroundTheory_Global_IdeleGroup_finiteProj_finiteEmbedding
import Theorems.hex_32.hex_dd.Thm_GroundTheory_Global_IdeleGroup_finiteProj_infiniteEmbedding
import Theorems.hex_75.hex_53.Thm_GroundTheory_Global_IdeleGroup_finiteUnitsEquiv_apply
import Theorems.hex_7d.hex_23.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_finiteEmbedding
import Theorems.hex_c6.hex_e8.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_infiniteEmbedding
import Theorems.hex_df.hex_db.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_fst
import Theorems.hex_13.hex_87.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_snd
import Theorems.hex_f4.hex_50.Thm_GroundTheory_Global_IdeleGroup_standardOpenSubgroupEquiv_apply_fst
import Theorems.hex_00.hex_61.Thm_GroundTheory_Global_IdeleGroup_standardOpenSubgroupEquiv_apply_snd
import Theorems.hex_58.hex_1c.Thm_GroundTheory_Global_RestrictedProduct_continuousUnitsEquiv_apply
import Theorems.hex_17.hex_07.Thm_GroundTheory_Global_coe_integerEquivAdicCompletionIntegers
import Theorems.hex_e2.hex_48.Thm_GroundTheory_Global_finiteAdeleInr_fst
import Theorems.hex_ad.hex_96.Thm_GroundTheory_Global_finiteAdeleInr_snd
import Theorems.hex_05.hex_c8.Thm_GroundTheory_Global_finiteAdeleSingleAdd_apply_self
import Theorems.hex_f4.hex_5f.Thm_GroundTheory_Global_infiniteAdeleInl_fst
import Theorems.hex_d3.hex_d5.Thm_GroundTheory_Global_infiniteAdeleInl_snd
import Theorems.hex_73.hex_db.Thm_GroundTheory_Global_infinitePlaceIncl_snd
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.AdelicGLn.diagonal_apply
attribute [local simp] GroundTheory.Automorphic.Anisotropic.rmatHom_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.Reduction.coe_blockOneHom
attribute [local simp] GroundTheory.Automorphic.Reduction.coe_diagUnits
attribute [local simp] GroundTheory.Automorphic.Reduction.finAt_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.finEval_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.infAt_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.infEval_apply
attribute [local simp] GroundTheory.Automorphic.RestrictedProduct.matrixUnitsEquiv_apply
attribute [local simp] GroundTheory.Automorphic.RightCosetSpace.conjOrbitFun_mk
attribute [local simp] GroundTheory.Automorphic.RightCosetSpace.quotientKernelC_apply
attribute [local simp] GroundTheory.Automorphic.RightCosetSpace.quotientKernel_mk
attribute [local simp] GroundTheory.Automorphic.RightCosetSpace.rightRegular_apply
attribute [local simp] GroundTheory.Automorphic.UnitaryRep.coe_restrict_apply
attribute [local simp] GroundTheory.Automorphic.UnitaryRep.directSum_apply
attribute [local simp] GroundTheory.Automorphic.coe_iwasawaHomeomorph_apply
attribute [local simp] GroundTheory.Automorphic.conj_conj
attribute [local simp] GroundTheory.Automorphic.finiteAdeleUnitaryEquiv_apply
attribute [local simp] GroundTheory.Automorphic.matrixCoords_zero
attribute [local simp] GroundTheory.Automorphic.unitaryPiEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleClassGroup.ideleModule_mk
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_standardOpenSubgroupEquiv_symm_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_unitsToUnits
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteAdeleSingle_apply_self
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_snd
attribute [local simp] GroundTheory.Global.IdeleGroup.standardOpenSubgroupEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.standardOpenSubgroupEquiv_apply_snd
attribute [local simp] GroundTheory.Global.RestrictedProduct.continuousUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.coe_integerEquivAdicCompletionIntegers
attribute [local simp] GroundTheory.Global.finiteAdeleInr_fst
attribute [local simp] GroundTheory.Global.finiteAdeleInr_snd
attribute [local simp] GroundTheory.Global.finiteAdeleSingleAdd_apply_self
attribute [local simp] GroundTheory.Global.infiniteAdeleInl_fst
attribute [local simp] GroundTheory.Global.infiniteAdeleInl_snd
attribute [local simp] GroundTheory.Global.infinitePlaceIncl_snd
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk


set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace GroundTheory.Heights₂.Theta
namespace IsoFrames
open MeasureTheory Topology Filter Matrix TensorProduct NumberField IsDedekindDomain
  GroundTheory.Automorphic GroundTheory.Automorphic.RightCosetSpace
open scoped ENNReal NNReal NumberField.AdeleRing
noncomputable section
section Frames
variable {A : Type*} [CommRing A] {ι : Type*} [Fintype ι] {p : ℕ}
def IsFree (X : Matrix ι (Fin p) A) : Prop :=
  ∃ Y : Matrix (Fin p) ι A, Y * X = 1
end Frames
section Local
variable (K E : Type*) [Field K] [Field E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
variable (R : Type*) [CommRing R] [Algebra K R] [TopologicalSpace R]
variable (ι : Type*) [Fintype ι] [DecidableEq ι] (p : ℕ)
abbrev scTop : TopologicalSpace (R ⊗[K] E) := moduleTopology R (R ⊗[K] E)
def FrameSp : Type _ := Matrix ι (Fin p) (R ⊗[K] E)
instance : AddCommGroup (FrameSp K E R ι p) :=
  inferInstanceAs (AddCommGroup (Matrix ι (Fin p) (R ⊗[K] E)))
instance : TopologicalSpace (FrameSp K E R ι p) :=
  @Pi.topologicalSpace ι _ fun _ ↦ @Pi.topologicalSpace (Fin p) _ fun _ ↦ scTop K E R
instance : MeasurableSpace (FrameSp K E R ι p) := borel _
instance : BorelSpace (FrameSp K E R ι p) := ⟨rfl⟩
def hermSub : AddSubgroup (Matrix (Fin p) (Fin p) (R ⊗[K] E)) where
  carrier := {S | (S.map (conjBase K E R))ᵀ = S}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at *
    rw [Matrix.map_add _ (map_add _), Matrix.transpose_add, ha, hb]
  zero_mem' := by
    simp only [Set.mem_ofPred_eq]
    rw [Matrix.map_zero _ (map_zero _), Matrix.transpose_zero]
  neg_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq] at *
    rw [Matrix.map_neg _ (map_neg _), Matrix.transpose_neg, ha]
def HermSp : Type _ := ↥(hermSub K E R p)
instance : AddCommGroup (HermSp K E R p) := inferInstanceAs (AddCommGroup ↥(hermSub K E R p))
instance : TopologicalSpace (HermSp K E R p) :=
  TopologicalSpace.induced (fun S : ↥(hermSub K E R p) ↦ (S : Matrix (Fin p) (Fin p) (R ⊗[K] E)))
    (@Pi.topologicalSpace (Fin p) _ fun _ ↦ @Pi.topologicalSpace (Fin p) _ fun _ ↦ scTop K E R)
instance : MeasurableSpace (HermSp K E R p) := borel _
instance : BorelSpace (HermSp K E R p) := ⟨rfl⟩
variable {K E R ι p}
def HermSp.mat (S : HermSp K E R p) : Matrix (Fin p) (Fin p) (R ⊗[K] E) :=
  (show ↥(hermSub K E R p) from S).1
variable (K E R) in

def framePair (H : Matrix ι ι E) {q : ℕ} (X : Matrix ι (Fin p) (R ⊗[K] E))
    (X' : Matrix ι (Fin q) (R ⊗[K] E)) : Matrix (Fin p) (Fin q) (R ⊗[K] E) :=
  (X.map (conjBase K E R))ᵀ *
    H.map (Algebra.TensorProduct.includeRight : E →ₐ[K] R ⊗[K] E) * X'
variable (K E R) in

def gram (H : Matrix ι ι E) (X : Matrix ι (Fin p) (R ⊗[K] E)) :
    Matrix (Fin p) (Fin p) (R ⊗[K] E) :=
  framePair K E R H X X
variable (K E R) in

def trR : R ⊗[K] E →ₗ[R] R := Algebra.trace R (R ⊗[K] E)
def framePairing (ψ : AddChar R Circle) (H : Matrix ι ι E) :
    FrameSp K E R ι p → FrameSp K E R ι p → Circle :=
  fun X X' ↦ ψ (trR K E R (Matrix.trace (framePair K E R H (show Matrix ι (Fin p) _ from X)
    (show Matrix ι (Fin p) _ from X'))))
def hermPairing (ψ : AddChar R Circle) : HermSp K E R p → HermSp K E R p → Circle :=
  fun S S' ↦ ψ ((2 : K)⁻¹ • trR K E R (Matrix.trace (S.mat * S'.mat)))
def fourierT {V : Type*} [MeasurableSpace V] (χ : V → V → Circle) (μ : Measure V) (f : V → ℂ)
    (y : V) : ℂ :=
  ∫ x, (χ x y : ℂ) * f x ∂μ
def IsSelfDual {V : Type*} [AddCommGroup V] [TopologicalSpace V] [MeasurableSpace V]
    (χ : V → V → Circle) (μ : Measure V) : Prop :=
  μ.IsAddHaarMeasure ∧
    ∀ f : V → ℂ, Continuous f → Integrable f μ → Integrable (fourierT χ μ f) μ →
      ∫ y, fourierT χ μ f y ∂μ = f 0
def gramPre (H : Matrix ι ι E) (U : Set (HermSp K E R p)) : Set (FrameSp K E R ι p) :=
  {X | ∃ S ∈ U, S.mat = gram K E R H (show Matrix ι (Fin p) _ from X)}
def freeSet : Set (FrameSp K E R ι p) := {X | IsFree (show Matrix ι (Fin p) (R ⊗[K] E) from X)}
def isoSet (H : Matrix ι ι E) : Set (FrameSp K E R ι p) :=
  {X | IsFree (show Matrix ι (Fin p) (R ⊗[K] E) from X) ∧ gram K E R H X = 0}
def IsIsoFibre (H : Matrix ι ι E) (dX : Measure (FrameSp K E R ι p))
    (dS : Measure (HermSp K E R p)) (μ : Measure (FrameSp K E R ι p)) : Prop :=
  μ (isoSet H)ᶜ = 0 ∧
    (∀ C : Set (FrameSp K E R ι p), IsCompact C → C ⊆ freeSet → μ C < ⊤) ∧
    ∀ φ : FrameSp K E R ι p → ℝ, Continuous φ → HasCompactSupport φ → tsupport φ ⊆ freeSet →
      Tendsto (fun U : Set (HermSp K E R p) ↦ (dS U).toReal⁻¹ * ∫ X in gramPre H U, φ X ∂dX)
        ((𝓝 (0 : HermSp K E R p)).smallSets ⊓ 𝓟 {U | IsOpen U ∧ (0 : HermSp K E R p) ∈ U})
        (𝓝 (∫ X, φ X ∂μ))
end Local
section Adelic
variable {K E : Type*} [Field K] [NumberField K] [Field E] [Algebra K E]
  [Algebra.IsQuadraticExtension K E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}
variable (K) in

def infProj : 𝔸[K] →ₐ[K] InfiniteAdeleRing K :=
  (AlgHom.fst K (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K)).comp
    (adeleRingEquivProd K).toAlgHom
def psiInf (ψ : AddChar 𝔸[K] Circle) : AddChar (InfiniteAdeleRing K) Circle :=
  ψ.compAddMonoidHom GroundTheory.Global.infiniteAdeleInl
def psiAt (ψ : AddChar 𝔸[K] Circle) (v : HeightOneSpectrum (𝓞 K)) :
    AddChar (v.adicCompletion K) Circle :=
  ψ.compAddMonoidHom (GroundTheory.Global.finitePlaceIncl v)
variable (K) in

def ratIso (H : Matrix ι ι E) (p : ℕ) : Set (Matrix ι (Fin p) E) :=
  {X | (X.map (conjHom K E))ᵀ * H * X = 0 ∧ IsFree X}
variable (K) in

def toAdelic (X : Matrix ι (Fin p) E) : Matrix ι (Fin p) (𝔸[K] ⊗[K] E) :=
  X.map (Algebra.TensorProduct.includeRight : E →ₐ[K] 𝔸[K] ⊗[K] E)
def act {R : Type*} [CommRing R] [Algebra K R] {H : Matrix ι ι E} (g : unitaryPoints K E H R)
    (X : Matrix ι (Fin p) (R ⊗[K] E)) : Matrix ι (Fin p) (R ⊗[K] E) :=
  ((g : GL ι (R ⊗[K] E)) : Matrix ι ι (R ⊗[K] E)) * X
def compInf (X : Matrix ι (Fin p) (𝔸[K] ⊗[K] E)) : FrameSp K E (InfiniteAdeleRing K) ι p :=
  X.map (tensorMap E (infProj K))
def compAt (v : HeightOneSpectrum (𝓞 K)) (X : Matrix ι (Fin p) (𝔸[K] ⊗[K] E)) :
    FrameSp K E (v.adicCompletion K) ι p :=
  X.map (tensorMap E (adeleFiniteEval K v))
variable (K E ι p) in

def latticeFrames (v : HeightOneSpectrum (𝓞 K)) : Set (FrameSp K E (v.adicCompletion K) ι p) :=
  {X | ∀ j, (fun i ↦ (show Matrix ι (Fin p) _ from X) i j) ∈
    stdLattice ι (v.adicCompletion K) (Module.finBasis K E)
      (v.adicCompletionIntegers K).toSubring}
def sizeInf (X : FrameSp K E (InfiniteAdeleRing K) ι p) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ w : InfinitePlace K,
    ‖infiniteAdeleRingEquivPi K
      ((Algebra.TensorProduct.basis (InfiniteAdeleRing K) (Module.finBasis K E)).repr
        ((show Matrix ι (Fin p) _ from X) i j) k) w‖
def IsRapidDecay (Φ : FrameSp K E (InfiniteAdeleRing K) ι p → ℂ) : Prop :=
  ∀ N : ℕ, ∃ C : ℝ, ∀ X, (1 + sizeInf X) ^ N * ‖Φ X‖ ≤ C
def pureC (Φinf : FrameSp K E (InfiniteAdeleRing K) ι p → ℂ)
    (Φ : ∀ v : HeightOneSpectrum (𝓞 K), FrameSp K E (v.adicCompletion K) ι p → ℂ)
    (X : Matrix ι (Fin p) (𝔸[K] ⊗[K] E)) : ℂ :=
  Φinf (compInf X) * ∏ᶠ v, Φ v (compAt v X)
def pureE (Φinf : FrameSp K E (InfiniteAdeleRing K) ι p → ℝ≥0∞)
    (Φ : ∀ v : HeightOneSpectrum (𝓞 K), FrameSp K E (v.adicCompletion K) ι p → ℝ≥0∞)
    (X : Matrix ι (Fin p) (𝔸[K] ⊗[K] E)) : ℝ≥0∞ :=
  Φinf (compInf X) * ∏ᶠ v, Φ v (compAt v X)
variable (K) in

abbrev ratPts (H : Matrix ι ι E) : Subgroup (unitaryPoints K E H 𝔸[K]) :=
  (unitaryDiagonal K H).range
instance (H : Matrix ι ι E) : DiscreteTopology (ratPts K H) :=
  discreteTopology_unitaryDiagonal_range (K := K) H
variable (K) in

def thetaSum {M : Type*} [AddCommMonoid M] [TopologicalSpace M] (H : Matrix ι ι E) (p : ℕ)
    (Φ : Matrix ι (Fin p) (𝔸[K] ⊗[K] E) → M) (h : unitaryPoints K E H 𝔸[K]) : M :=
  ∑' X : ratIso K H p, Φ (act h⁻¹ (toAdelic K (X : Matrix ι (Fin p) E)))
variable (K) in

def thetaSumQ {M : Type*} [AddCommMonoid M] [TopologicalSpace M] (H : Matrix ι ι E) (p : ℕ)
    (Φ : Matrix ι (Fin p) (𝔸[K] ⊗[K] E) → M) (x : RightCosetSpace (ratPts K H)) : M :=
  thetaSum K H p Φ x.out
end Adelic
section FibreOf
variable {K E : Type*} [Field K] [Field E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
variable {R : Type*} [CommRing R] [Algebra K R] [TopologicalSpace R]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}
def IsIsoFibreOf (ψR : AddChar R Circle) (H : Matrix ι ι E) (μ : Measure (FrameSp K E R ι p)) :
    Prop :=
  ∃ (dX : Measure (FrameSp K E R ι p)) (dS : Measure (HermSp K E R p)),
    IsSelfDual (framePairing ψR H) dX ∧ IsSelfDual (hermPairing ψR) dS ∧ IsIsoFibre H dX dS μ
end FibreOf
def SelfDual.ExistsUnique.Statement : Prop :=
  ∀ (K E : Type) [Field K] [NumberField K] [IsTotallyReal K] [Field E] [NumberField E]
    [IsTotallyComplex E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
    (ι : Type) [Fintype ι] [DecidableEq ι] (H : Matrix ι ι E),
    IsHermitianFor (conjHom K E) H → IsUnit H.det →
    ∀ (p : ℕ) (ψ : AddChar 𝔸[K] Circle), Continuous ψ → ψ ≠ 1 →
    (∀ k : K, ψ (algebraMap K 𝔸[K] k) = 1) →
    (∃! dX : Measure (FrameSp K E (InfiniteAdeleRing K) ι p),
        IsSelfDual (framePairing (psiInf ψ) H) dX) ∧
      (∃! dS : Measure (HermSp K E (InfiniteAdeleRing K) p),
        IsSelfDual (hermPairing (psiInf ψ)) dS) ∧
      ∀ v : HeightOneSpectrum (𝓞 K),
        (∃! dX : Measure (FrameSp K E (v.adicCompletion K) ι p),
          IsSelfDual (framePairing (psiAt ψ v) H) dX) ∧
        (∃! dS : Measure (HermSp K E (v.adicCompletion K) p),
          IsSelfDual (hermPairing (psiAt ψ v)) dS)
def IsoFibre.ExistsUnique.Statement : Prop :=
  ∀ (K E : Type) [Field K] [NumberField K] [IsTotallyReal K] [Field E] [NumberField E]
    [IsTotallyComplex E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
    (ι : Type) [Fintype ι] [DecidableEq ι] (H : Matrix ι ι E),
    IsHermitianFor (conjHom K E) H → IsUnit H.det →
    ∀ (p : ℕ) (ψ : AddChar 𝔸[K] Circle), Continuous ψ → ψ ≠ 1 →
    (∀ k : K, ψ (algebraMap K 𝔸[K] k) = 1) →
    (∃! μ : Measure (FrameSp K E (InfiniteAdeleRing K) ι p), IsIsoFibreOf (psiInf ψ) H μ) ∧
      ∀ v : HeightOneSpectrum (𝓞 K),
        ∃! μ : Measure (FrameSp K E (v.adicCompletion K) ι p), IsIsoFibreOf (psiAt ψ v) H μ
def SiegelIsotropic.StatementFrom (d : ℕ) : Prop :=
  ∀ (K E : Type) [Field K] [NumberField K] [IsTotallyReal K] [Field E] [NumberField E]
    [IsTotallyComplex E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
    (ι : Type) [Fintype ι] [DecidableEq ι] (H : Matrix ι ι E) [Fact (IsUnit H.det)],
    IsHermitianFor (conjHom K E) H →
    ∀ p : ℕ, 1 ≤ p → 2 * p + d ≤ Fintype.card ι →
    ∀ ψ : AddChar 𝔸[K] Circle, Continuous ψ → ψ ≠ 1 → (∀ k : K, ψ (algebraMap K 𝔸[K] k) = 1) →
    ∀ (μinf : Measure (FrameSp K E (InfiniteAdeleRing K) ι p))
      (μ : ∀ v : HeightOneSpectrum (𝓞 K), Measure (FrameSp K E (v.adicCompletion K) ι p)),
    IsIsoFibreOf (psiInf ψ) H μinf → (∀ v, IsIsoFibreOf (psiAt ψ v) H (μ v)) →
    ∀ dh : Measure (unitaryPoints K E H 𝔸[K]), dh.IsHaarMeasure →
    quotientMeasure (ratPts K H) dh Set.univ = 1 →
    ∀ Φinf : FrameSp K E (InfiniteAdeleRing K) ι p → ℂ, Continuous Φinf → IsRapidDecay Φinf →
    ∀ Φ : ∀ v : HeightOneSpectrum (𝓞 K), FrameSp K E (v.adicCompletion K) ι p → ℂ,
    (∀ v, IsLocallyConstant (Φ v) ∧ HasCompactSupport (Φ v)) →
    {v | Φ v ≠ (latticeFrames K E ι p v).indicator 1}.Finite →
    ∫⁻ x, thetaSumQ K H p (fun X ↦ (‖pureC Φinf Φ X‖₊ : ℝ≥0∞)) x
        ∂quotientMeasure (ratPts K H) dh < ⊤ ∧
      Integrable Φinf μinf ∧ (∀ v, Integrable (Φ v) (μ v)) ∧
      Summable (fun v ↦ ‖(∫ X, Φ v X ∂μ v) - 1‖) ∧
      ∫ x, thetaSumQ K H p (pureC Φinf Φ) x ∂quotientMeasure (ratPts K H) dh =
        (∫ X, Φinf X ∂μinf) * ∏' v, ∫ X, Φ v X ∂μ v
def SiegelIsotropic.BorelFrom (d : ℕ) : Prop :=
  ∀ (K E : Type) [Field K] [NumberField K] [IsTotallyReal K] [Field E] [NumberField E]
    [IsTotallyComplex E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
    (ι : Type) [Fintype ι] [DecidableEq ι] (H : Matrix ι ι E) [Fact (IsUnit H.det)],
    IsHermitianFor (conjHom K E) H →
    ∀ p : ℕ, 1 ≤ p → 2 * p + d ≤ Fintype.card ι →
    ∀ ψ : AddChar 𝔸[K] Circle, Continuous ψ → ψ ≠ 1 → (∀ k : K, ψ (algebraMap K 𝔸[K] k) = 1) →
    ∀ (μinf : Measure (FrameSp K E (InfiniteAdeleRing K) ι p))
      (μ : ∀ v : HeightOneSpectrum (𝓞 K), Measure (FrameSp K E (v.adicCompletion K) ι p)),
    IsIsoFibreOf (psiInf ψ) H μinf → (∀ v, IsIsoFibreOf (psiAt ψ v) H (μ v)) →
    ∀ dh : Measure (unitaryPoints K E H 𝔸[K]), dh.IsHaarMeasure →
    quotientMeasure (ratPts K H) dh Set.univ = 1 →
    ∀ Φinf : FrameSp K E (InfiniteAdeleRing K) ι p → ℝ≥0∞, Measurable Φinf →
    ∀ Φ : ∀ v : HeightOneSpectrum (𝓞 K), FrameSp K E (v.adicCompletion K) ι p → ℝ≥0∞,
    (∀ v, Measurable (Φ v)) →
    {v | Φ v ≠ (latticeFrames K E ι p v).indicator 1}.Finite →
    Multipliable (fun v ↦ ∫⁻ X, Φ v X ∂μ v) ∧
      ∫⁻ x, thetaSumQ K H p (pureE Φinf Φ) x ∂quotientMeasure (ratPts K H) dh =
        (∫⁻ X, Φinf X ∂μinf) * ∏' v, ∫⁻ X, Φ v X ∂μ v
def SiegelIsotropic.Statement : Prop := SiegelIsotropic.StatementFrom 1
def SiegelIsotropic.Borel.Statement : Prop := SiegelIsotropic.BorelFrom 1
def SiegelIsotropic.Range2.Statement : Prop := SiegelIsotropic.StatementFrom 2
def SiegelIsotropic.Range2.Borel.Statement : Prop := SiegelIsotropic.BorelFrom 2
section Example
def exH : Matrix (Fin 3) (Fin 3) GaussQ := Matrix.diagonal ![1, -1, 1]
def exX : Matrix (Fin 3) (Fin 1) GaussQ := Matrix.of fun i _ ↦ ![1, 1, 0] i
end Example
end
end IsoFrames
end GroundTheory.Heights₂.Theta



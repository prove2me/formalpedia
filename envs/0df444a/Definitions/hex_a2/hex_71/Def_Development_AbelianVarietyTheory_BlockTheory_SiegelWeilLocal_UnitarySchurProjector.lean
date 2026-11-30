-- Prove2me | Definitions.hex_a2.hex_71.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_UnitarySchurProjector
-- name    : Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_UnitarySchurProjector
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T03:42:20.032286+00:00
-- url     : https://prove2.me/theorems/a2714d58-06ed-5ce5-8e8f-905d6331ccd4
-- title:
--   Unitary Schur Projector
-- statement:
--   Definitions and structural lemmas for Unitary Schur Projector, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/SiegelWeilLocal/UnitarySchurProjector.lean

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_c4.hex_2e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SArith
import Definitions.hex_62.hex_f4.Def_Formalism_FormalDegreeBessel_StatementDS
import Definitions.hex_ba.hex_87.Def_Formalism_RealPlaceAnalysis_SmoothOnGVIff
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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
open MeasureTheory
open scoped InnerProductSpace
noncomputable section
namespace GlobalTheory.IndefiniteRowSideFullHecke.UnitarySchurOrthogonality
section Defs
variable {G : Type} [Group G]
variable {Hs : Type} [NormedAddCommGroup Hs] [InnerProductSpace ℂ Hs]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
def IsUnitaryRep [TopologicalSpace G] (π : G → (H →L[ℂ] H)) : Prop :=
  π 1 = ContinuousLinearMap.id ℂ H ∧ (∀ a b, π (a * b) = (π a).comp (π b)) ∧
    (∀ g v, ‖π g v‖ = ‖v‖) ∧ ∀ v, Continuous fun g => π g v
def IsTopIrred (σ : G → (Hs →L[ℂ] Hs)) : Prop :=
  ∀ S : Submodule ℂ Hs, IsClosed (S : Set Hs) → (∀ g, ∀ v ∈ S, σ g v ∈ S) → S = ⊥ ∨ S = ⊤
def SchurOrthogonality [MeasurableSpace G] (μ : Measure G) (σ : G → (Hs →L[ℂ] Hs)) (d : ℝ) : Prop :=
  0 < d ∧ ∀ u v u' v' : Hs,
    Integrable (fun g => ⟪v, σ g u⟫_ℂ * star ⟪v', σ g u'⟫_ℂ) μ ∧
    ∫ g, ⟪v, σ g u⟫_ℂ * star ⟪v', σ g u'⟫_ℂ ∂μ = (d : ℂ)⁻¹ * ⟪u', u⟫_ℂ * star ⟪v', v⟫_ℂ
def diagCoef (σ : G → (Hs →L[ℂ] Hs)) (w : Hs) (g : G) : ℂ := ⟪w, σ g w⟫_ℂ
def testFn (σ : G → (Hs →L[ℂ] Hs)) (d : ℝ) (w : Hs) (g : G) : ℂ := (d : ℂ) * star (diagCoef σ w g)
def IsIntegratedOp [MeasurableSpace G] (μ : Measure G) (π : G → (H →L[ℂ] H)) (f : G → ℂ)
    (P : H →L[ℂ] H) : Prop :=
  Integrable f μ ∧ ∀ x y : H, ⟪x, P y⟫_ℂ = ∫ g, f g * ⟪x, π g y⟫_ℂ ∂μ
def ketBra (w : Hs) : Hs →L[ℂ] Hs := (innerSL ℂ w).smulRight w
def intertwiners (σ : G → (Hs →L[ℂ] Hs)) (π : G → (H →L[ℂ] H)) : Submodule ℂ (Hs →L[ℂ] H) where
  carrier := {T | ∀ g, T.comp (σ g) = (π g).comp T}
  add_mem' := by
    intro a b ha hb g
    rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add, ha g, hb g]
  zero_mem' := by
    intro g
    simp
  smul_mem' := by
    intro c a ha g
    rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, ha g]
def evalIntertwiner (σ : G → (Hs →L[ℂ] Hs)) (π : G → (H →L[ℂ] H)) (w : Hs) :
    intertwiners σ π →ₗ[ℂ] H where
  toFun T := (T : Hs →L[ℂ] H) w
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def SchurRelations [MeasurableSpace G] (μ : Measure G) (σ : G → (Hs →L[ℂ] Hs)) (d : ℝ) (w : Hs) :
    Prop :=
  (∀ g, star (testFn σ d w g⁻¹) = testFn σ d w g) ∧
    (∀ y, Integrable (fun g => testFn σ d w g * testFn σ d w (g⁻¹ * y)) μ ∧
      ∫ g, testFn σ d w g * testFn σ d w (g⁻¹ * y) ∂μ = testFn σ d w y) ∧
    (∀ x y, Integrable (fun g => testFn σ d w g * testFn σ d w (x⁻¹ * g⁻¹ * y)) μ ∧
      ∫ g, testFn σ d w g * testFn σ d w (x⁻¹ * g⁻¹ * y) ∂μ = diagCoef σ w x * testFn σ d w y) ∧
    IsIntegratedOp μ σ (testFn σ d w) (ketBra w)
def ProjectorProps (σ : G → (Hs →L[ℂ] Hs)) (w : Hs) (π : G → (H →L[ℂ] H)) (P : H →L[ℂ] H) : Prop :=
  P.comp P = P ∧ (∀ x y : H, ⟪P x, y⟫_ℂ = ⟪x, P y⟫_ℂ) ∧
    (∀ x, P.comp ((π x).comp P) = diagCoef σ w x • P) ∧
    Function.Injective (evalIntertwiner σ π w) ∧
    LinearMap.range (evalIntertwiner σ π w) = LinearMap.range (P : H →ₗ[ℂ] H)
def ProjectorStatement [TopologicalSpace G] [MeasurableSpace G] (μ : Measure G)
    (σ : G → (Hs →L[ℂ] Hs)) (d : ℝ) (w : Hs) : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : G → (H →L[ℂ] H)), IsUnitaryRep π →
    (∃ P, IsIntegratedOp μ π (testFn σ d w) P) ∧
      ∀ P, IsIntegratedOp μ π (testFn σ d w) P → ProjectorProps σ w π P
end Defs
def AbstractSchurProjector : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    (Hs : Type) [NormedAddCommGroup Hs] [InnerProductSpace ℂ Hs] [CompleteSpace Hs]
    (σ : G → (Hs →L[ℂ] Hs)) (d : ℝ) (w : Hs),
    IsUnitaryRep σ → IsTopIrred σ → SchurOrthogonality μ σ d → ‖w‖ = 1 →
    Integrable (testFn σ d w) μ →
    SchurRelations μ σ d w ∧ ProjectorStatement μ σ d w
def realRank {n : ℕ} (ε : Fin n → Bool) : ℕ :=
  min (Finset.univ.filter fun a => ε a = true).card (Finset.univ.filter fun a => ε a = false).card
def UnitarySchurProjectorUnder (gap : ∀ n : ℕ, (Fin n → Bool) → (Fin n → ℝ) → Prop) : Prop :=
  ∀ (n : ℕ) (ε : Fin n → Bool) (lam : Fin n → ℝ)
    (Hs : Type) [NormedAddCommGroup Hs] [InnerProductSpace ℂ Hs]
    (σ : Matrix (Fin n) (Fin n) ℂ → (Hs →L[ℂ] Hs)) (d : ℝ) (w : Hs),
    Formalism.QuantumDeterminants.IsHCParam lam → gap n ε lam → Formalism.MainNotions.S.IsDS ε lam σ → Formalism.MainNotions.S.IsLowUnit ε lam σ w →
    Formalism.MainNotions.S.IsFdeg (Formalism.REAL.muG ε) σ d →
    SchurRelations (Formalism.REAL.muG ε) (fun g : Formalism.REAL.UJ ε => σ (Formalism.MainNotions.S.umat g)) d w ∧
      ProjectorStatement (Formalism.REAL.muG ε) (fun g : Formalism.REAL.UJ ε => σ (Formalism.MainNotions.S.umat g)) d w
def UnitarySchurProjector : Prop :=
  UnitarySchurProjectorUnder fun n ε lam =>
    Formalism.QuantumDeterminants.GapAtLeast ε lam (120 * (n : ℝ) * (realRank ε : ℝ) ^ (3 / 2 : ℝ))
def UnitarySchurProjectorSharp : Prop :=
  UnitarySchurProjectorUnder fun n ε lam =>
    ∀ a b : Fin n, ε a ≠ ε b → 16 * (n : ℝ) * (realRank ε : ℝ) ^ (3 / 2 : ℝ) < |lam a - lam b|
def SchurProjector : Prop := AbstractSchurProjector ∧ UnitarySchurProjector
example {n : ℕ} (ε : Fin n → Bool) {Hs : Type} [NormedAddCommGroup Hs] [InnerProductSpace ℂ Hs]
    (σ : Matrix (Fin n) (Fin n) ℂ → (Hs →L[ℂ] Hs)) (d : ℝ) (μ : Measure (Formalism.REAL.UJ ε)) :
    SchurOrthogonality μ (fun g : Formalism.REAL.UJ ε => σ (Formalism.MainNotions.S.umat g)) d ↔ Formalism.MainNotions.S.IsFdeg μ σ d := by
  unfold SchurOrthogonality Formalism.MainNotions.S.IsFdeg Formalism.MainNotions.S.coefOn
  refine and_congr Iff.rfl (forall_congr' fun u => forall_congr' fun v => forall_congr' fun u' =>
    forall_congr' fun v' => and_congr Iff.rfl ?_)
  have : (d : ℂ)⁻¹ * ⟪u', u⟫_ℂ * star ⟪v', v⟫_ℂ = ⟪u', u⟫_ℂ * ⟪v, v'⟫_ℂ / (d : ℂ) := by
    rw [← inner_conj_symm v v', div_eq_mul_inv]
    simp only [RCLike.star_def]
    ring
  rw [this]
example {Hs : Type} [NormedAddCommGroup Hs] [InnerProductSpace ℂ Hs] (w u : Hs) :
    ketBra w u = ⟪w, u⟫_ℂ • w := rfl
end GlobalTheory.IndefiniteRowSideFullHecke.UnitarySchurOrthogonality



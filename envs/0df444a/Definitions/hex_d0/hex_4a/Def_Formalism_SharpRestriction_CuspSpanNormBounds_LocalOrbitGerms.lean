-- Prove2me | Definitions.hex_d0.hex_4a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalOrbitGerms
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_LocalOrbitGerms
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T21:37:18.619641+00:00
-- url     : https://prove2.me/theorems/d04a98b1-2d00-5629-9673-303fe4fb86ba
-- title:
--   Local Orbit Germs
-- statement:
--   Definitions and structural lemmas for Local Orbit Germs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LocalOrbitGerms.lean

import Definitions.hex_b9.hex_4e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GermExpansionMatrixFunction
import Definitions.hex_14.hex_9e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EqZeroOfIdealCompact
import Definitions.hex_b4.hex_3e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_KernelQuotientFinite
import Definitions.hex_8b.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AddedBlockKernelSupport
import Definitions.hex_5f.hex_47.Def_Formalism_DoubleCosetMeasures_LatticeCoset
import Definitions.hex_f8.hex_ea.Def_Formalism_DoubleCosetMeasures_LowerUnipotentOrbits_IsIntOfLatOfLe
import Definitions.hex_4f.hex_0f.Def_Formalism_DoubleCosetMeasures_LowerUnipotentOrbits_MulInvBlockDiagApplySameBlock
import Definitions.hex_e6.hex_91.Def_Formalism_DoubleCosetMeasures_LowerUnipotentOrbits_ExistsContinuousLowerUpperEntry
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_12.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FractionFieldToGenericStalkAlgebraMapEq
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_d4.hex_1f.Thm_Formalism_DoubleCosetMeasures_P_Phase_pt_mul_ptI
import Theorems.hex_bc.hex_ec.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_lt_of_blk_eq
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_3e.hex_68.Thm_Formalism_FourierDecayAlt_P_A5x2_lamLin_eq
import Theorems.hex_fc.hex_a6.Thm_Formalism_FourierDecayAlt_P_A5x5_det_orbZ
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_d7.hex_3a.Thm_Formalism_FourierDecayAlt_P_AdicNeighbourhood_Near_prod
import Theorems.hex_a8.hex_67.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_add
import Theorems.hex_89.hex_4b.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_prod
import Theorems.hex_8a.hex_08.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_MemM_add
import Theorems.hex_9a.hex_ff.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_prod
import Theorems.hex_d4.hex_bd.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_sub
import Theorems.hex_56.hex_23.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mem
import Theorems.hex_ea.hex_4b.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_sub
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_a1.hex_e0.Thm_Formalism_MainNotions_LocalModelPeriodLattices_latZ_eq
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
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.blk_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_val
attribute [local simp] Formalism.FourierDecayAlt.P.A5x5.mv_apply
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
open MeasureTheory Matrix Formalism.DoubleCosetMeasures
namespace Formalism.MainNotions.LocalOrbitGerms
section Defs
variable {K : Type} [CommRing K] {n : ℕ}
def mk (P : Fin n × Fin n → Prop) [DecidablePred P] (x : {p // P p} → K) :
    Matrix (Fin n) (Fin n) K :=
  fun a b => if a = b then 1 else if h : P (a, b) then x ⟨(a, b), h⟩ else 0
abbrev PL (n : ℕ) : Fin n × Fin n → Prop := fun p => p.2 < p.1
abbrev PU (n : ℕ) : Fin n × Fin n → Prop := fun p => p.1 < p.2
abbrev PN (sb : Fin n → Fin n → Bool) : Fin n × Fin n → Prop :=
  fun p => p.1 < p.2 ∧ sb p.1 p.2 = false
abbrev PW (sb : Fin n → Fin n → Bool) : Fin n × Fin n → Prop :=
  fun p => p.2 < p.1 ∧ sb p.1 p.2 = false
abbrev PV (sb : Fin n → Fin n → Bool) : Fin n × Fin n → Prop :=
  fun p => p.2 < p.1 ∧ sb p.1 p.2 = true
end Defs
def TriangularShearMeasurePreserving : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (E : Type) [AddCommGroup E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [SigmaFinite μ] [μ.IsAddLeftInvariant]
    (ρ : ι → ℕ) (g : (ι → E) → ι → E), Measurable g →
    (∀ i x x', (∀ j, ρ j < ρ i → x j = x' j) → g x i = g x' i) →
    ∃ e : (ι → E) ≃ᵐ (ι → E), (∀ x, e x = x + g x) ∧
      MeasurePreserving e (Measure.pi fun _ => μ) (Measure.pi fun _ => μ)
def CoordinateMergeMeasurable : Prop :=
  ∀ (ι₁ ι₂ ι : Type) [Fintype ι₁] [Fintype ι₂] [Fintype ι] (E : Type) [MeasurableSpace E]
    (μ : Measure E) [SigmaFinite μ] (e : ι₁ ⊕ ι₂ ≃ ι),
    ∃ m : ((ι₁ → E) × (ι₂ → E)) ≃ᵐ (ι → E), (∀ p i, m p i = Sum.elim p.1 p.2 (e.symm i)) ∧
      MeasurePreserving m ((Measure.pi fun _ => μ).prod (Measure.pi fun _ => μ))
        (Measure.pi fun _ => μ)
def UnipotentProductMeasureInvariant : Prop :=
  ∀ (K : Type) [CommRing K] [TopologicalSpace K] [IsTopologicalRing K] [SecondCountableTopology K]
    [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [SigmaFinite μ] [μ.IsAddLeftInvariant]
    (R : Subring K), μ (R : Set K) = 1 →
  ∀ (s : List ℕ) (t : ℕ → Kˣ) (sb : Fin s.sum → Fin s.sum → Bool),
    (∀ a b, sb a b = true ↔ blk s a = blk s b) →
  ∃ (μ₁ : Measure (lowW K s t)) (μ₂ : Measure (upUniG K s.sum)),
    μ₁.IsMulRightInvariant ∧ μ₂.IsMulLeftInvariant ∧ SFinite μ₁ ∧ SFinite μ₂ ∧
    μ₁ (intSub R (lowW K s t) : Set (lowW K s t)) = 1 ∧
    μ₂ (intSub R (upUniG K s.sum) : Set (upUniG K s.sum)) = 1 ∧
    ∀ G : Matrix (Fin s.sum) (Fin s.sum) K → Matrix (Fin s.sum) (Fin s.sum) K → ℂ,
      ∫ p, G ((p.1 : GL (Fin s.sum) K) : Matrix (Fin s.sum) (Fin s.sum) K)
          ((p.2 : GL (Fin s.sum) K) : Matrix (Fin s.sum) (Fin s.sum) K) ∂(μ₁.prod μ₂) =
        ∫ xy : ({p // PW sb p} → K) × ({p // PU s.sum p} → K),
          G (mk (PW sb) xy.1) (mk (PU s.sum) xy.2)
            ∂((Measure.pi fun _ => μ).prod (Measure.pi fun _ => μ))
def OrbitParametrisationsAgree : Prop :=
  ∀ (K : Type) [CommRing K] [TopologicalSpace K] [IsTopologicalRing K] [SecondCountableTopology K]
    [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [SigmaFinite μ] [μ.IsAddLeftInvariant]
    (s : List ℕ) (t : ℕ → Kˣ) (sb : Fin s.sum → Fin s.sum → Bool),
    (∀ a b, sb a b = true ↔ blk s a = blk s b) →
    ∀ G : Matrix (Fin s.sum) (Fin s.sum) K → K → ℂ,
      ∫ xy : ({p // PL s.sum p} → K) × ({p // PN sb p} → K),
          G (mk (PL s.sum) xy.1 * pt s t * mk (PN sb) xy.2)
            (sLow (mk (PL s.sum) xy.1) + sUp (mk (PN sb) xy.2))
            ∂((Measure.pi fun _ => μ).prod (Measure.pi fun _ => μ)) =
        ∫ xy : ({p // PW sb p} → K) × ({p // PU s.sum p} → K),
          G (mk (PW sb) xy.1 * pt s t * mk (PU s.sum) xy.2)
            (sLow (mk (PW sb) xy.1) + sUp (mk (PU s.sum) xy.2))
            ∂((Measure.pi fun _ => μ).prod (Measure.pi fun _ => μ))
example {E : Type} [CommRing E] {n : ℕ} (x : Formalism.MainNotions.S.Loc.IL n → E) :
    Formalism.MainNotions.S.Loc.uLow x = mk (PL n) x := rfl
example {E : Type} [CommRing E] {n : ℕ} (w : Formalism.MainNotions.S.Loc.Pt E n) (y : Formalism.MainNotions.S.Loc.IN w → E) :
    Formalism.MainNotions.S.Loc.uUp w y = mk (PN fun a b => Formalism.MainNotions.S.Loc.sameBlock w.blocks a b) y := rfl
end Formalism.MainNotions.LocalOrbitGerms
end
noncomputable section
open MeasureTheory
namespace Formalism.MainNotions.LocalOrbitGerms
namespace Meas
section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {E : Type} [AddCommGroup E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [SigmaFinite μ] [μ.IsAddLeftInvariant]
def skewEquiv (S : ι → Prop) (g : (ι → E) → ι → E) (hg : Measurable g)
    (hdep : ∀ x x', (∀ j, ¬ S j → x j = x' j) → g x = g x') (hsupp : ∀ x i, ¬ S i → g x i = 0) :
    (ι → E) ≃ᵐ (ι → E) where
  toFun x := x + g x
  invFun x := x - g x
  left_inv x := by
    have : g (x + g x) = g x := hdep _ _ fun j hj => by simp [hsupp x j hj]
    simp [this]
  right_inv x := by
    have : g (x - g x) = g x := hdep _ _ fun j hj => by simp [hsupp x j hj]
    simp [this]
  measurable_toFun := by
    refine measurable_pi_iff.2 fun i => ?_
    exact (measurable_pi_apply i).add ((measurable_pi_apply i).comp hg)
  measurable_invFun := by
    refine measurable_pi_iff.2 fun i => ?_
    exact (measurable_pi_apply i).sub ((measurable_pi_apply i).comp hg)
end
end Meas
end Formalism.MainNotions.LocalOrbitGerms
end
noncomputable section
open ValuativeRel MeasureTheory Formalism.MainNotions.S.Loc
namespace Formalism.MainNotions.LocalOrbitGerms
namespace Top
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
end Top
end Formalism.MainNotions.LocalOrbitGerms
end
noncomputable section
open MeasureTheory Matrix Formalism.DoubleCosetMeasures
namespace Formalism.MainNotions.LocalOrbitGerms
namespace Grp
section Alg
variable {K : Type} [CommRing K] {n : ℕ}
theorem mk_pos (P : Fin n × Fin n → Prop) [DecidablePred P] (x : {p // P p} → K) {a b : Fin n}
    (hne : a ≠ b) (h : P (a, b)) : mk P x a b = x ⟨(a, b), h⟩ := by
  simp [mk, hne, h]
theorem mk_coord {P : Fin n × Fin n → Prop} [DecidablePred P] (hne : ∀ p, P p → p.1 ≠ p.2)
    (x : {p // P p} → K) (p : {p // P p}) : mk P x p.1.1 p.1.2 = x p := by
  obtain ⟨⟨a, b⟩, hp⟩ := p
  exact mk_pos P x (hne _ hp) hp
structure IsCoord (P : Fin n × Fin n → Prop) [DecidablePred P] (H : Subgroup (GL (Fin n) K)) :
    Prop where
  ne : ∀ p, P p → p.1 ≠ p.2
  det : ∀ x : {p // P p} → K, (mk P x).det = 1
  mem : ∀ g : GL (Fin n) K, g ∈ H ↔
    ∃ x : {p // P p} → K, (g : Matrix (Fin n) (Fin n) K) = mk P x
def toGL (P : Fin n × Fin n → Prop) [DecidablePred P]
    (hdet : ∀ x : {p // P p} → K, (mk P x).det = 1) (x : {p // P p} → K) : GL (Fin n) K :=
  ⟨mk P x, (mk P x).adjugate, by rw [Matrix.mul_adjugate, hdet, one_smul],
    by rw [Matrix.adjugate_mul, hdet, one_smul]⟩
def rk (p : Fin n × Fin n) : ℕ := ((p.1 : ℕ) - (p.2 : ℕ)) + ((p.2 : ℕ) - (p.1 : ℕ))
end Alg
section Top
variable {K : Type} [CommRing K] [TopologicalSpace K] [IsTopologicalRing K] {n : ℕ}
theorem continuous_mk (P : Fin n × Fin n → Prop) [DecidablePred P] :
    Continuous (mk (K := K) P) := by
  refine continuous_pi fun a => continuous_pi fun b => ?_
  simp only [mk]
  split_ifs
  · exact continuous_const
  · exact continuous_apply _
  · exact continuous_const
def homeo {P : Fin n × Fin n → Prop} [DecidablePred P] {H : Subgroup (GL (Fin n) K)}
    (hc : IsCoord P H) : ({p // P p} → K) ≃ₜ H where
  toFun x := ⟨toGL P hc.det x, (hc.mem _).2 ⟨x, rfl⟩⟩
  invFun g := fun p => ((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) p.1.1 p.1.2
  left_inv x := by
    funext p
    exact mk_coord hc.ne x p
  right_inv g := by
    obtain ⟨x, hx⟩ := (hc.mem g.1).1 g.2
    apply Subtype.ext
    apply Units.ext
    show mk P (fun p : {p // P p} => ((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) p.1.1 p.1.2) =
      ((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
    rw [hx]
    congr 1
    funext p
    exact mk_coord hc.ne x p
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    rw [Units.continuous_iff]
    exact ⟨continuous_mk P, (continuous_mk P).matrix_adjugate⟩
  continuous_invFun := by
    refine continuous_pi fun p => ?_
    exact (Units.continuous_val.comp continuous_subtype_val).matrix_elem _ _
end Top
section Meas
variable {K : Type} [CommRing K] [TopologicalSpace K] [IsTopologicalRing K]
  [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K] {n : ℕ}
def meas {P : Fin n × Fin n → Prop} [DecidablePred P] {H : Subgroup (GL (Fin n) K)}
    (hc : IsCoord P H) (μ : Measure K) : Measure H :=
  (Measure.pi fun _ : {p // P p} => μ).map (homeo hc).toMeasurableEquiv
end Meas
end Grp
end Formalism.MainNotions.LocalOrbitGerms
end
noncomputable section
open MeasureTheory Matrix Formalism.DoubleCosetMeasures
namespace Formalism.MainNotions.LocalOrbitGerms
namespace Dec
section Alg
variable {K : Type} [CommRing K] {n : ℕ}
def rk (p : Fin n × Fin n) : ℕ := ((p.1 : ℕ) - (p.2 : ℕ)) + ((p.2 : ℕ) - (p.1 : ℕ))
structure Tri (P : Fin n × Fin n → Prop) : Prop where
  irr : ∀ a, ¬ P (a, a)
  trans : ∀ a c b, P (a, c) → P (c, b) → P (a, b)
  rk1 : ∀ a c b, P (a, c) → P (c, b) → rk (a, c) < rk (a, b)
  rk2 : ∀ a c b, P (a, c) → P (c, b) → rk (c, b) < rk (a, b)
variable {P Q₁ Q₂ : Fin n × Fin n → Prop} [DecidablePred P] [DecidablePred Q₁] [DecidablePred Q₂]
def rest (x : {p // Q₁ p} → K) (y : {p // Q₂ p} → K) (a b : Fin n) : K :=
  ∑ c ∈ (Finset.univ.erase a).erase b, mk Q₁ x a c * mk Q₂ y c b
end Alg
section Meas
variable {K : Type} [CommRing K] {n : ℕ}
variable {P Q₁ Q₂ : Fin n × Fin n → Prop} [DecidablePred P] [DecidablePred Q₁] [DecidablePred Q₂]
def res (h : ∀ p, Q₁ p → P p) (z : {p // P p} → K) : {p // Q₁ p} → K :=
  fun q => z ⟨q.1, h q.1 q.2⟩
def splitEquiv (h₁ : ∀ p, Q₁ p → P p) (h₂ : ∀ p, Q₂ p → P p) (hor : ∀ p, P p → Q₁ p ∨ Q₂ p)
    (hd : ∀ p, Q₁ p → ¬ Q₂ p) : {p // Q₁ p} ⊕ {p // Q₂ p} ≃ {p // P p} where
  toFun := Sum.elim (fun q => ⟨q.1, h₁ _ q.2⟩) (fun q => ⟨q.1, h₂ _ q.2⟩)
  invFun p := if h : Q₁ p.1 then Sum.inl ⟨p.1, h⟩ else Sum.inr ⟨p.1, (hor _ p.2).resolve_left h⟩
  left_inv := by
    rintro (q | q)
    · simp [q.2]
    · have : ¬ Q₁ q.1 := fun h => hd _ h q.2
      simp [this]
  right_inv := by
    intro p
    by_cases h : Q₁ p.1 <;> simp [h]
end Meas
section Main
open Formalism.DoubleCosetMeasures.P Formalism.DoubleCosetMeasures.P.Phase
variable {K : Type} [CommRing K]
abbrev PUV {n : ℕ} (sb : Fin n → Fin n → Bool) : Fin n × Fin n → Prop :=
  fun p => p.1 < p.2 ∧ sb p.1 p.2 = true
variable {s : List ℕ} {sb : Fin s.sum → Fin s.sum → Bool}
def revEquiv (hsb : ∀ a b, sb a b = true ↔ blk s a = blk s b) :
    {p // PV sb p} ≃ {p // PUV sb p} where
  toFun q := ⟨(revF s q.1.1, revF s q.1.2),
    revF_lt_of_blk_eq s ((hsb _ _).1 q.2.2).symm q.2.1,
    (hsb _ _).2 (by rw [blk_revF, blk_revF]; exact (hsb _ _).1 q.2.2)⟩
  invFun q := ⟨(revF s q.1.1, revF s q.1.2),
    revF_lt_of_blk_eq s ((hsb _ _).1 q.2.2) q.2.1,
    (hsb _ _).2 (by rw [blk_revF, blk_revF]; exact (hsb _ _).1 q.2.2)⟩
  left_inv q := Subtype.ext (Prod.ext (revF_revF s _) (revF_revF s _))
  right_inv q := Subtype.ext (Prod.ext (revF_revF s _) (revF_revF s _))
end Main
end Dec
end Formalism.MainNotions.LocalOrbitGerms
end
noncomputable section
open MeasureTheory Matrix Formalism.DoubleCosetMeasures Formalism.MainNotions.S.Loc Formalism.MainNotions.LocalModelPeriodLattices Formalism.FourierDecayAlt
namespace Formalism.MainNotions.LocalOrbitGerms
def InvariantUnipotentMeasuresExist : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    (E : Type) [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
    [IsTopologicalRing E] (M : Model F E), M.OK → ∀ (n : ℕ) (w : Pt E n),
    ∃ (μ₁ : Measure (lowW E (tr w).1 (tr w).2)) (μ₂ : Measure (upUniG E (tr w).1.sum)),
      μ₁.IsMulRightInvariant ∧ μ₂.IsMulLeftInvariant ∧ SFinite μ₁ ∧ SFinite μ₂ ∧
      μ₁ (intSub M.R (lowW E (tr w).1 (tr w).2) : Set (lowW E (tr w).1 (tr w).2)) = 1 ∧
      μ₂ (intSub M.R (upUniG E (tr w).1.sum) : Set (upUniG E (tr w).1.sum)) = 1 ∧
      ∀ G : Matrix (Fin n) (Fin n) E → E → ℂ,
        ∫ xy : (IL n → E) × (IN w → E), G (uLow xy.1 * w.mat * uUp w xy.2)
            (simpleLow (uLow xy.1) + simpleUp (uUp w xy.2))
            ∂((Measure.pi fun _ : IL n => M.mu).prod (Measure.pi fun _ : IN w => M.mu)) =
          ∫ p, G ((A5.orbZ (tr w) p).submatrix (finCongr (tr_sum w).symm) (finCongr (tr_sum w).symm))
            (sLow ((p.1 : GL (Fin (tr w).1.sum) E) : Matrix (Fin (tr w).1.sum) (Fin (tr w).1.sum) E) +
              sUp ((p.2 : GL (Fin (tr w).1.sum) E) : Matrix (Fin (tr w).1.sum) (Fin (tr w).1.sum) E))
            ∂(μ₁.prod μ₂)
end Formalism.MainNotions.LocalOrbitGerms
end
noncomputable section
open MeasureTheory Matrix Formalism.DoubleCosetMeasures Formalism.MainNotions.S.Loc Formalism.FourierDecayAlt Formalism.MainNotions.LocalModelPeriodLattices
open scoped ComplexConjugate
namespace Formalism.MainNotions.LocalOrbitGerms
namespace Cls
section Comb
variable {E : Type} [CommRing E]
end Comb
section Transfer
variable {E : Type} [CommRing E] [TopologicalSpace E] [IsTopologicalRing E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E]
end Transfer
section Iso
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
def lamK (M : Model F E) {m : ℕ} (Z0 : M.Mat (m + 1)) : M.Cok Z0 →ₗ[M.R] KR M.R := M.lam Z0
def toMat (M : Model F E) {n : ℕ} (Z : Matrix (Fin n) (Fin n) E) (h1 : ∀ a b, Z a b ∈ M.R)
    (h2 : IsUnit Z.det) : M.Mat n := ⟨Matrix.of fun a b => ⟨Z a b, h1 a b⟩, h2⟩
theorem eLast_eq (R : Subring E) (m : ℕ) : (eLast R : Fin (m + 1) → R) = Pi.single (Fin.last m) 1 := by
  funext j
  simp only [eLast]
  by_cases h : j = Fin.last m
  · subst h
    simp
  · rw [Pi.single_eq_of_ne h, if_neg]
    intro hj
    exact h (Fin.ext (by rw [Fin.val_last]; omega))
theorem lastCoord_eq (R : Subring E) (m : ℕ) (x : Fin (m + 1) → E) :
    lastCoord R x = x (Fin.last m) := by
  first
    | (simp only [lastCoord, LinearMap.coeFn_sum, Finset.sum_apply]
       rw [Finset.sum_eq_single (Fin.last m)]
       · simp
       · intro j _ hj
         rw [if_neg]
         · simp
         · intro h
           exact hj (Fin.ext (by rw [Fin.val_last]; omega))
       · simp)
    | (simp only [lastCoord]
       rw [LinearMap.sum_apply, Finset.sum_eq_single (Fin.last m)]
       · simp
       · intro j _ hj
         rw [if_neg]
         · simp
         · intro h
           exact hj (Fin.ext (by rw [Fin.val_last]; omega))
       · simp)
theorem lamLin_eq (M : Model F E) {m : ℕ} (ZZ : M.Mat (m + 1)) (v : Fin (m + 1) → M.R) :
    lamLin M.R (ZZ.Z.map M.R.subtype) v = lamK M ZZ (Submodule.Quotient.mk v) := by
  have h1 : lamK M ZZ (Submodule.Quotient.mk v) = M.lamRaw ZZ v := rfl
  rw [h1]
  simp only [lamLin, Model.lamRaw, LinearMap.coe_comp, Function.comp_apply, lastCoord_eq,
    LinearMap.proj_apply]
  rfl
def isoEquiv (M : Model F E) {m : ℕ} (ZZ Z0 : M.Mat (m + 1)) :
    M.Iso ZZ Z0 ≃ isoSet M.R (ZZ.Z.map M.R.subtype) (M.Cok Z0) (M.eCls Z0) (lamK M Z0) :=
  Equiv.subtypeEquiv
    { toFun := fun φ => (Submodule.quotEquivOfEq _ _ (latZ_eq M ZZ)).trans φ
      invFun := fun ψ => (Submodule.quotEquivOfEq _ _ (latZ_eq M ZZ)).symm.trans ψ
      left_inv := fun φ => LinearEquiv.ext fun x => by
        rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
      right_inv := fun ψ => LinearEquiv.ext fun x => by
        rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply] }
    (fun φ => by
      simp only [isoSet, Equiv.coe_fn_mk, Set.mem_ofPred_eq, LinearEquiv.trans_apply, eZ,
        Submodule.quotEquivOfEq_mk, eLast_eq, lamLin_eq]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, fun v => h2 _⟩
      · rintro ⟨h1, h2⟩
        refine ⟨h1, fun v => ?_⟩
        obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ v
        exact h2 v)
theorem det_orbZ (w : A5.Point E) (p : lowW E w.1 w.2 × upUniG E w.1.sum) :
    (A5.orbZ w p).det = (pt w.1 w.2).det := by
  unfold A5.orbZ
  rw [Matrix.det_mul, Matrix.det_mul]
  have h1 : ((p.1 : GL (Fin w.1.sum) E) : Matrix (Fin w.1.sum) (Fin w.1.sum) E).det = 1 := by
    first
      | (rw [Matrix.det_of_lowerTriangular _ p.1.2.1.1]
         simp [p.1.2.1.2])
      | (rw [Matrix.det_of_lowerTriangular p.1.2.1.1]
         simp [p.1.2.1.2])
  have h2 : ((p.2 : GL (Fin w.1.sum) E) : Matrix (Fin w.1.sum) (Fin w.1.sum) E).det = 1 := by
    first
      | (rw [Matrix.det_of_upperTriangular p.2.2.1]
         simp [p.2.2.2])
      | (rw [Matrix.det_of_upperTriangular _ p.2.2.1]
         simp [p.2.2.2])
  rw [h1, h2, one_mul, mul_one]
theorem isUnit_det_sub {n : ℕ} (w : Pt E n) (p : lowW E (tr w).1 (tr w).2 × upUniG E (tr w).1.sum) :
    IsUnit ((A5.orbZ (tr w) p).submatrix (finCongr (tr_sum w).symm) (finCongr (tr_sum w).symm)).det := by
  rw [Matrix.det_submatrix_equiv_self, det_orbZ]
  exact Matrix.isUnit_det_of_right_inverse (Formalism.DoubleCosetMeasures.P.Phase.pt_mul_ptI _ _)
open scoped Classical in

def GG (M : Model F E) {m : ℕ} (c : M.Cls m) (Z : Matrix (Fin (m + 1)) (Fin (m + 1)) E) (a : E) : ℂ :=
  if h : (∀ a b, Z a b ∈ M.R) ∧ IsUnit Z.det then
    (M.nIso (toMat M Z h.1 h.2) (Quotient.out c) : ℂ) * M.psiR a
  else 0
variable [IsTopologicalRing E]
end Iso
section Main
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
end Main
end Cls
end Formalism.MainNotions.LocalOrbitGerms
end
set_option maxHeartbeats 400000
noncomputable section
open MeasureTheory Matrix Formalism.DoubleCosetMeasures
open scoped Topology
namespace Formalism.MainNotions.LocalOrbitGerms
namespace Germ
section Mk
variable {K : Type} [CommRing K] {n : ℕ}
end Mk
section Trans
variable {K : Type} [CommRing K] [TopologicalSpace K] [IsTopologicalRing K] [SecondCountableTopology K]
  [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [SigmaFinite μ] [μ.IsAddLeftInvariant] {n : ℕ}
end Trans
end Germ
end Formalism.MainNotions.LocalOrbitGerms
end
set_option maxHeartbeats 400000
noncomputable section
open MeasureTheory Matrix Formalism.DoubleCosetMeasures
open scoped Topology
namespace Formalism.MainNotions.LocalOrbitGerms
namespace Germ
section Shapes
variable {K : Type} [CommRing K] {n : ℕ}
end Shapes
section Avg
variable {K : Type} [CommRing K] [TopologicalSpace K] [IsTopologicalRing K] [SecondCountableTopology K]
  [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [SigmaFinite μ] [μ.IsAddLeftInvariant] (R : Subring K) {n : ℕ}
def nu0 (n : ℕ) : Measure (({p // PL n p} → K) × ({p // PU n p} → K)) :=
  (Measure.pi fun _ => μ).prod (Measure.pi fun _ => μ)
def SR (n : ℕ) : Set (({p // PL n p} → K) × ({p // PU n p} → K)) :=
  {xy | (∀ p, xy.1 p ∈ R) ∧ ∀ p, xy.2 p ∈ R}
def avg (Φ : Matrix (Fin n) (Fin n) K → ℂ) (Z : Matrix (Fin n) (Fin n) K) : ℂ :=
  ∫ xy in SR R n, Φ (mk (PL n) xy.1 * Z * mk (PU n) xy.2) ∂(nu0 μ n)
end Avg
end Germ
end Formalism.MainNotions.LocalOrbitGerms
end
set_option maxHeartbeats 800000
noncomputable section
open MeasureTheory Matrix Formalism.DoubleCosetMeasures
open scoped Topology
namespace Formalism.MainNotions.LocalOrbitGerms
namespace Germ
section Orb
variable {K : Type} [CommRing K] [TopologicalSpace K] [IsTopologicalRing K] [SecondCountableTopology K]
  [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [SigmaFinite μ] [μ.IsAddLeftInvariant] (R : Subring K)
  (ψ : AddChar K ℂ) (s : List ℕ) (t : ℕ → Kˣ) (sb : Fin s.sum → Fin s.sum → Bool)
def I1 (H : Matrix (Fin s.sum) (Fin s.sum) K → ℂ) : ℂ :=
  ∫ xy : ({p // PL s.sum p} → K) × ({p // PN sb p} → K),
    H (mk (PL s.sum) xy.1 * pt s t * mk (PN sb) xy.2) *
      ψ (sLow (mk (PL s.sum) xy.1) + sUp (mk (PN sb) xy.2))
    ∂((Measure.pi fun _ => μ).prod (Measure.pi fun _ => μ))
def I2 (H : Matrix (Fin s.sum) (Fin s.sum) K → ℂ) : ℂ :=
  ∫ xy : ({p // PW sb p} → K) × ({p // PU s.sum p} → K),
    H (mk (PW sb) xy.1 * pt s t * mk (PU s.sum) xy.2) *
      ψ (sLow (mk (PW sb) xy.1) + sUp (mk (PU s.sum) xy.2))
    ∂((Measure.pi fun _ => μ).prod (Measure.pi fun _ => μ))
variable {sb}
end Orb
end Germ
end Formalism.MainNotions.LocalOrbitGerms
end
set_option maxHeartbeats 800000
noncomputable section
open MeasureTheory Matrix Formalism.DoubleCosetMeasures
open scoped Topology
namespace Formalism.MainNotions.LocalOrbitGerms
namespace Germ
section Fub
variable {K : Type} [CommRing K] [TopologicalSpace K] [IsTopologicalRing K] [SecondCountableTopology K]
  [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [SigmaFinite μ] [μ.IsAddLeftInvariant] (R : Subring K)
  (ψ : AddChar K ℂ) (s : List ℕ) (t : ℕ → Kˣ) {sb : Fin s.sum → Fin s.sum → Bool}
instance unipotentProductMeasureLocallyFinite [IsLocallyFiniteMeasure μ] (n : ℕ) :
    IsLocallyFiniteMeasure (nu0 μ n : Measure (({p // PL n p} → K) × ({p // PU n p} → K))) := by
  unfold nu0; infer_instance
instance unipotentProductMeasureSFinite (n : ℕ) : SFinite (nu0 μ n : Measure (({p // PL n p} → K) × ({p // PU n p} → K))) := by
  unfold nu0; infer_instance
end Fub
end Germ
end Formalism.MainNotions.LocalOrbitGerms
end
set_option maxHeartbeats 400000
noncomputable section
open MeasureTheory Matrix Formalism.DoubleCosetMeasures Formalism.MainNotions.S.Loc Formalism.MainNotions.LocalModelPeriodLattices Formalism.FourierDecayAlt
open scoped Topology
namespace Formalism.MainNotions.LocalOrbitGerms
namespace Germ
section Core
variable {K : Type} [CommRing K] [TopologicalSpace K] [IsTopologicalRing K]
end Core
end Germ
end Formalism.MainNotions.LocalOrbitGerms
end
set_option maxHeartbeats 400000
noncomputable section
open MeasureTheory Matrix Formalism.DoubleCosetMeasures Formalism.MainNotions.S.Loc Formalism.MainNotions.LocalModelPeriodLattices Formalism.FourierDecayAlt
open scoped Topology
namespace Formalism.MainNotions.LocalOrbitGerms
namespace Germ
def fam {E : Type} {n : ℕ} (Φ : Matrix (Fin n) (Fin n) E → ℂ) : ∀ k : ℕ, Matrix (Fin k) (Fin k) E → ℂ :=
  fun k Z => if h : k = n then Φ (Z.submatrix (finCongr h.symm) (finCongr h.symm)) else 0
section Loc
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
end Loc
end Germ
end Formalism.MainNotions.LocalOrbitGerms
end
set_option maxHeartbeats 400000
noncomputable section
open MeasureTheory Matrix Formalism.DoubleCosetMeasures Formalism.MainNotions.S.Loc Formalism.MainNotions.LocalModelPeriodLattices Formalism.FourierDecayAlt
open scoped Topology
namespace Formalism.MainNotions.LocalOrbitGerms
namespace Germ
section Loc
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
def rhs (M : Model F E) (m : ℕ) (ga : Eˣ → ℂ) (Φ : Matrix (Fin (m + 2)) (Fin (m + 2)) E → ℂ) (t c : Eˣ) : ℂ :=
  ((M.modK (t : E) ^ (-(((m : ℝ) + 1) ^ 2 / 2)) * M.modK ((m : E) + 2) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
    ∑ᶠ (z : Eˣ) (_ : (z : E) ^ (m + 2) = (-1) ^ (m + 1) * ((c : E) * (t : E) ^ (m + 1))),
      ((M.modK (z : E) ^ (((m : ℝ) + 1) ^ 2 / 2) : ℝ) : ℂ) * ga (z * t) *
        M.psiR (((m : E) + 2) * (z : E) * ((t⁻¹ : Eˣ) : E)) * Formalism.MainNotions.ThinScalesBound.Om M Φ (Formalism.MainNotions.ThinScalesBound.ptZ m z)
end Loc
end Germ
end Formalism.MainNotions.LocalOrbitGerms
end
set_option maxHeartbeats 400000
noncomputable section
open MeasureTheory Matrix Formalism.DoubleCosetMeasures Formalism.MainNotions.S.Loc Formalism.MainNotions.LocalModelPeriodLattices Formalism.FourierDecayAlt
open scoped Topology
namespace Formalism.MainNotions.LocalOrbitGerms
namespace Germ
section Loc
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
def AvgAt (M : Model F E) : Prop :=
  ∀ (n : ℕ) (Φ : Matrix (Fin n) (Fin n) E → ℂ) (Ω : Set E) (L₀ Λ₀ : Submodule M.R E),
    A6.IsLat L₀.toAddSubgroup → A6.IsLat Λ₀.toAddSubgroup →
    (∀ Z, Φ Z ≠ 0 → ∀ i j, Z i j ∈ L₀) →
    (∀ Z Y : Matrix (Fin n) (Fin n) E, (Z.det ∈ Ω ∨ -Z.det ∈ Ω) → (∀ i j, Y i j ∈ Λ₀) → Φ (Z + Y) = Φ Z) →
    ∃ Φ' : Matrix (Fin n) (Fin n) E → ℂ,
      (∀ Z a b : Matrix (Fin n) (Fin n) E, IsLowUni a → IsInt M.R a → IsUpUni b → IsInt M.R b →
        Φ' (a * Z * b) = Φ' Z) ∧
      (∀ Z, Φ' Z ≠ 0 → ∀ i j, Z i j ∈ L₀) ∧
      (∀ Z Y : Matrix (Fin n) (Fin n) E, (Z.det ∈ Ω ∨ -Z.det ∈ Ω) → (∀ i j, Y i j ∈ Λ₀) → Φ' (Z + Y) = Φ' Z) ∧
      ∀ w : Pt E n, (w.mat.det ∈ Ω ∨ -w.mat.det ∈ Ω) → Formalism.MainNotions.ThinScalesBound.Om M Φ' w = Formalism.MainNotions.ThinScalesBound.Om M Φ w
end Loc
end Germ
end Formalism.MainNotions.LocalOrbitGerms
end
set_option maxHeartbeats 800000
noncomputable section
open MeasureTheory Matrix Formalism.DoubleCosetMeasures Formalism.MainNotions.S.Loc Formalism.MainNotions.LocalModelPeriodLattices Formalism.FourierDecayAlt
open scoped Topology
namespace Formalism.MainNotions.LocalOrbitGerms
namespace Germ
section Comb
variable {E : Type} [CommRing E]
end Comb
section Loc
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
abbrev szL (bl : List (Eˣ × ℕ+)) : List ℕ := bl.map (fun b : Eˣ × ℕ+ => (b.2 : ℕ))
abbrev scL (bl : List (Eˣ × ℕ+)) : ℕ → Eˣ := fun i => (bl.map Prod.fst).getD i 1
end Loc
end Germ
end Formalism.MainNotions.LocalOrbitGerms
end
noncomputable section
namespace Formalism.MainNotions.LocalOrbitGerms
open Formalism.MainNotions.LocalModelPeriodLattices
end Formalism.MainNotions.LocalOrbitGerms
end



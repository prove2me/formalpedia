-- Prove2me | Definitions.hex_df.hex_b6.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_KeepsMul
-- name    : CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_KeepsMul
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-30T15:51:48.927956+00:00
-- url     : https://prove2.me/theorems/dfb603ac-aaea-5eb9-9eba-43b86bbf518b
-- title:
--   Keeps Mul
-- statement:
--   Definitions and structural lemmas for Keeps Mul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/DiscreteSeries/DiscreteSeriesClassification/DiscreteSeriesExhaustion/MatrixCoefficientDecay/KeepsMul.lean

import Definitions.hex_54.hex_12.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_L2Embedding
import Definitions.hex_4c.hex_7f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_IsClosedEmbeddingToM
import Theorems.hex_f3.hex_90.Thm_CompanionTheory_D_DSIC_lift_apply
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
attribute [local simp] CompanionTheory.D.DSIC.lift_apply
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
open Finset MeasureTheory Matrix
open scoped InnerProductSpace ENNReal
namespace CompanionTheory.RgExh.Dec
open CompanionTheory.RgExh ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
def baseCoef {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H))
    (D : Submodule ℂ H) (ξ : H) : D →ₗ[ℂ] (Matrix (Fin n) (Fin n) ℂ → ℂ) where
  toFun u := fun g => ⟪ξ, σ g u⟫_ℂ
  map_add' u v := by funext g; simp [inner_add_right]
  map_smul' c u := by funext g; simp [inner_smul_right]
def tensCoef0 {V : Type} [AddCommGroup V] [Module ℂ V] (c : V →ₗ[ℂ] (Matrix (Fin n) (Fin n) ℂ → ℂ)) (j : Fin n) :
    (Fin n → V) →ₗ[ℂ] (Matrix (Fin n) (Fin n) ℂ → ℂ) where
  toFun u := fun g => ∑ i, g j i * c (u i) g
  map_add' u v := by
    funext g
    simp only [Pi.add_apply, map_add, mul_add, sum_add_distrib]
  map_smul' a u := by
    funext g
    simp only [Pi.smul_apply, map_smul, smul_eq_mul, RingHom.id_apply, mul_sum]
    exact sum_congr rfl fun i _ => by ring
def tensCoef (X : GMod n) (c : X.V →ₗ[ℂ] (Matrix (Fin n) (Fin n) ℂ → ℂ)) (j : Fin n) :
    (tens X).V →ₗ[ℂ] (Matrix (Fin n) (Fin n) ℂ → ℂ) := tensCoef0 c j
def stepCoef (X : GMod n) (z : ℂ) (c : X.V →ₗ[ℂ] (Matrix (Fin n) (Fin n) ℂ → ℂ)) (j : Fin n) :
    (step X z).V →ₗ[ℂ] (Matrix (Fin n) (Fin n) ℂ → ℂ) :=
  (tensCoef X c j).comp (stepSub X z).subtype
def pathCoef : (X : GMod n) → (X.V →ₗ[ℂ] (Matrix (Fin n) (Fin n) ℂ → ℂ)) → (χ : Fin n → ℂ) → (ss : List (Fin n)) →
    List (Fin n) → ((path X χ ss).V →ₗ[ℂ] (Matrix (Fin n) (Fin n) ℂ → ℂ))
  | X, c, _, [], _ => c
  | X, c, χ, s :: ss, js => pathCoef (step X (χ s)) (stepCoef X (χ s) c (js.headD s)) (χ + Pi.single s 1) ss js.tail
def IsGrad (ε : Fin n → Bool) (A : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  Formalism.REAL.inG ε A ∧ Aᴴ = A ∧ A * A * A = A ∧ A ≠ 0
def Vm (A : Matrix (Fin n) (Fin n) ℂ) : Submodule ℂ (Fin n → ℂ) := LinearMap.range (Matrix.toLin' ((1 / 2 : ℂ) • (A * A - A)))
def Wm (A : Matrix (Fin n) (Fin n) ℂ) : Submodule ℂ (Fin n → ℂ) := LinearMap.ker (Matrix.toLin' ((1 / 2 : ℂ) • (A * A + A)))
def Keeps (g : Matrix (Fin n) (Fin n) ℂ) (S : Submodule ℂ (Fin n → ℂ)) : Prop := S.map (Matrix.toLin' g) = S
theorem keeps_mul {g h : Matrix (Fin n) (Fin n) ℂ} {S : Submodule ℂ (Fin n → ℂ)} (hg : Keeps g S) (hh : Keeps h S) :
    Keeps (g * h) S := by
  unfold Keeps at *
  rw [Matrix.toLin'_mul, Submodule.map_comp, hh, hg]
theorem keeps_one (S : Submodule ℂ (Fin n → ℂ)) : Keeps 1 S := by
  unfold Keeps
  rw [Matrix.toLin'_one, Submodule.map_id]
theorem keeps_inv (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) {S : Submodule ℂ (Fin n → ℂ)} (hg : Keeps (g : Matrix (Fin n) (Fin n) ℂ) S) :
    Keeps ((g⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ) S := by
  unfold Keeps at *
  conv_lhs => rw [← hg]
  rw [← Submodule.map_comp, ← Matrix.toLin'_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.toLin'_one,
    Submodule.map_id]
def PSub (ε : Fin n → Bool) (A : Matrix (Fin n) (Fin n) ℂ) : Subgroup (S7.UJ ε) where
  carrier := {g | Keeps ((g : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ) (Vm A) ∧
    Keeps ((g : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ) (Wm A)}
  one_mem' := ⟨keeps_one _, keeps_one _⟩
  mul_mem' := fun ha hb => ⟨keeps_mul ha.1 hb.1, keeps_mul ha.2 hb.2⟩
  inv_mem' := fun {g} ha => ⟨keeps_inv (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) ha.1, keeps_inv (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) ha.2⟩
def muPar (ε : Fin n → Bool) (A : Matrix (Fin n) (Fin n) ℂ) (ν : Measure (PSub ε A)) : Measure (S7.UJ ε) :=
  ν.map Subtype.val
def rhoA (A : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  let j := (Matrix.trace ((1 / 2 : ℂ) • (A * A + A))).re
  j * ((n : ℝ) - j)
def lineInt (ε : Fin n → Bool) (f : Matrix (Fin n) (Fin n) ℂ → ℂ) (A : Matrix (Fin n) (Fin n) ℂ) (s : ℝ) (x : S7.UJ ε) : ℝ≥0∞ :=
  ∫⁻ t in Set.Ioi (0 : ℝ), ‖f (S7.toM x * NormedSpace.exp ((t : ℂ) • A))‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-2 * s * t))
def NSet (ε : Fin n → Bool) {V : Type} [AddCommGroup V] [Module ℂ V] {ι : Type}
    (c : ι → V →ₗ[ℂ] (Matrix (Fin n) (Fin n) ℂ → ℂ)) (A : Matrix (Fin n) (Fin n) ℂ) (μ : Measure (S7.UJ ε)) (s : ℝ) : Set V :=
  {u | ∀ i, ∀ᵐ x ∂μ, lineInt ε (c i u) A s x < ⊤}
def famP {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H))
    (D : Submodule ℂ H) (E : Fin n → Fin n → Module.End ℂ D) (hE : Formalism.REAL.GlRel E) (χ : Fin n → ℂ)
    (ss : List (Fin n)) : D × List (Fin n) → ((path ⟨D, E, hE⟩ χ ss).V →ₗ[ℂ] (Matrix (Fin n) (Fin n) ℂ → ℂ)) :=
  fun p => pathCoef ⟨D, E, hE⟩ (baseCoef σ D (p.1 : H)) χ ss p.2
def IsParHaar (ε : Fin n → Bool) (A : Matrix (Fin n) (Fin n) ℂ) (μ : Measure (S7.UJ ε)) : Prop :=
  ∃ ν : Measure (PSub ε A), μ = muPar ε A ν ∧ ν.IsHaarMeasure
def Start : Prop :=
  ∀ (n : ℕ) (ε : Fin n → Bool) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) (D : Submodule ℂ H) (E : Fin n → Fin n → Module.End ℂ D),
    CompanionTheory.D.LK.IsKMod ε σ D E → Formalism.MainNotions.S.IsURepOn (Formalism.MainNotions.S.UJset ε) σ → Formalism.MainNotions.S.IsSqIntOn ε σ →
    ∀ A μ, IsGrad ε A → IsParHaar ε A μ → ∀ u : D, u ∈ NSet ε (fun ξ : H => baseCoef σ D ξ) A μ (-rhoA A)
def Labels : Prop :=
  StepChar → ∀ n : ℕ, ∃ B : ℝ, ∀ (ε : Fin n → Bool) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) (D : Submodule ℂ H) (E : Fin n → Fin n → Module.End ℂ D)
    (hK : CompanionTheory.D.LK.IsKMod ε σ D E) (χ : Fin n → ℂ) (ss : List (Fin n)),
    Formalism.MainNotions.S.IsURepOn (Formalism.MainNotions.S.UJset ε) σ → HasChar ⟨D, E, hK.gl⟩ χ → GoodPath χ ss →
    FarLabels χ (pathEnd χ ss) B → ∀ A μ, IsGrad ε A → IsParHaar ε A μ →
    (∀ u : D, u ∈ NSet ε (fun ξ : D => baseCoef σ D (ξ : H)) A μ (-rhoA A)) →
      ∀ u, u ∈ NSet ε (famP σ D E hK.gl χ ss) A μ (-rhoA A - 1)
def Back : Prop :=
  StepChar → ∀ (n : ℕ) (ε : Fin n → Bool) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) (D : Submodule ℂ H) (E : Fin n → Fin n → Module.End ℂ D)
    (hK : CompanionTheory.D.LK.IsKMod ε σ D E) (χ : Fin n → ℂ) (ss : List (Fin n)),
    Formalism.MainNotions.S.IsURepOn (Formalism.MainNotions.S.UJset ε) σ → Formalism.MainNotions.S.IsSqIntOn ε σ → HasChar ⟨D, E, hK.gl⟩ χ →
    (∀ A μ, IsGrad ε A → IsParHaar ε A μ → ∀ u, u ∈ NSet ε (famP σ D E hK.gl χ ss) A μ (-rhoA A - 1)) →
      L2Embedding ε (path ⟨D, E, hK.gl⟩ χ ss)
end CompanionTheory.RgExh.Dec



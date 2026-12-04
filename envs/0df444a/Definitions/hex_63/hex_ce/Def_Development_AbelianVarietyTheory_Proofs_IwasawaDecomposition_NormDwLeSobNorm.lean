-- Prove2me | Definitions.hex_63.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormDwLeSobNorm
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormDwLeSobNorm
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T14:20:20.958149+00:00
-- url     : https://prove2.me/theorems/63ce5f84-a3a0-5aff-be2a-84b2552ad954
-- title:
--   Norm Dw Le Sob Norm
-- statement:
--   Definitions and structural lemmas for Norm Dw Le Sob Norm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NormDwLeSobNorm.lean

import Mathlib
import Definitions.hex_62.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiplicitySpaceEqZeroOfLowestKTypes
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_61.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SchurOrthogonalityIndefiniteUnitaryGroup
import Definitions.hex_e4.hex_89.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CompactHaarRightInvariantInst
import Definitions.hex_c1.hex_94.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ComplexificationHolds
import Definitions.hex_06.hex_9b.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IndefiniteUnitaryPreservesForm
import Definitions.hex_61.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsKStableOnKFiniteVectors
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_aa.hex_83.Thm_Formalism_REAL_Jm_mul_self
import Theorems.hex_f4.hex_bc.Thm_GlobalTheory_LowTypeDetermined_conj_mem_lie
import Theorems.hex_9e.hex_06.Thm_GlobalTheory_SmoothGlob_stdOp_apply
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.SmoothGlob.stdOp_apply
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.LowTypeDetermined
open scoped InnerProductSpace ContDiff Topology
namespace GlobalTheory.TypeSum
abbrev Mx (n : ℕ) : Type := Matrix (Fin n) (Fin n) ℂ
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
def lieOf (G : Mx n) : Set (Mx n) := {X | Xᴴ * G + G * X = 0}
def Words (Lie : Set (Mx n)) (S : List (List (Mx n))) : Prop := ∀ l ∈ S, ∀ X ∈ l, X ∈ Lie
abbrev Dw (σ : Mx n → (H →L[ℂ] H)) (l : List (Mx n)) (w : H) : H := l.foldr (dRep σ) w
abbrev Sm (ε : Fin n → Bool) (σ : Mx n → (H →L[ℂ] H)) (w : H) : Prop := SmoothVec (lieSet ε) σ w
def Ctrl (Lie Gs : Set (Mx n)) (σ : Mx n → (H →L[ℂ] H)) (S : List (List (Mx n))) : Prop :=
  ∃ B : Mx n → ℝ, Continuous B ∧ ∀ g ∈ Gs, ∀ w, SmoothVec Lie σ w → sobNorm σ S (σ g w) ≤ B g * sobNorm σ S w
def IsExpn (Lie Gs : Set (Mx n)) (σ : Mx n → (H →L[ℂ] H)) (S : List (List (Mx n))) (v : ℕ → H)
    (ℓ : ℕ → (H →ₗ[ℂ] ℂ)) (C : ℕ → ℝ) (f : Mx n → ℂ) : Prop :=
  (∀ i, SmoothVec Lie σ (v i)) ∧ (∀ i, 0 ≤ C i) ∧ (∀ i w, SmoothVec Lie σ w → ‖ℓ i w‖ ≤ C i * sobNorm σ S w) ∧
    Summable (fun i => C i * sobNorm σ S (v i)) ∧ ∀ g ∈ Gs, HasSum (fun i => ℓ i (σ g (v i))) (f g)
def HasType (Lie Gs : Set (Mx n)) (σ : Mx n → (H →L[ℂ] H)) (f : Mx n → ℂ) : Prop :=
  ∃ S, Words Lie S ∧ Ctrl Lie Gs σ S ∧ ∃ v ℓ C, IsExpn Lie Gs σ S v ℓ C f
def IsDerFam (ε : Fin n → Bool) (F : List (Mx n) → Mx n → ℂ) : Prop :=
  ∀ l : List (Mx n), (∀ Y ∈ l, Y ∈ lieSet ε) → ∀ X ∈ lieSet ε, ∀ g ∈ UJset ε,
    HasDerivAt (fun t : ℝ => F l (g * NormedSpace.exp (t • X))) (F (X :: l) g) 0
def FamGrowth (ε : Fin n → Bool) (N : ℕ) (F : List (Mx n) → Mx n → ℂ) : Prop :=
  ∀ l : List (Mx n), (∀ Y ∈ l, Y ∈ lieSet ε) → ∃ C : ℝ, ∀ g ∈ UJset ε, ‖F l g‖ ≤ C * (1 + hs g) ^ N
def UMG (ε : Fin n → Bool) (f : Mx n → ℂ) : Prop :=
  ∃ (N : ℕ) (F : List (Mx n) → Mx n → ℂ), (∀ g ∈ UJset ε, F [] g = f g) ∧ IsDerFam ε F ∧ FamGrowth ε N F
def Std (ε : Fin n → Bool) (σ : Mx n → (H →L[ℂ] H)) : Prop :=
  IsURepOn (UJset ε) σ ∧ IsIrredOn (UJset ε) σ ∧ (∀ v, IsKFin ε σ v → Sm ε σ v) ∧ (∃ d, IsFdeg (muG ε) σ d) ∧
    ∃ v, IsKFin ε σ v ∧ v ≠ 0
def SobFun (ε : Fin n → Bool) (σ : Mx n → (H →L[ℂ] H)) (ξ : H → ℂ) : Prop :=
  (∀ x y, Sm ε σ x → Sm ε σ y → ξ (x + y) = ξ x + ξ y) ∧ (∀ (c : ℂ) x, Sm ε σ x → ξ (c • x) = c * ξ x) ∧
    ∃ S C, Words (lieSet ε) S ∧ ∀ w, Sm ε σ w → ‖ξ w‖ ≤ C * sobNorm σ S w
def AvgBd (σ : Mx n → (H →L[ℂ] H)) (T : H → H) (Z : Set (Mx n)) (C : ℝ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (x w : ι → H) (M : ℝ), 0 ≤ M → (∀ y ∈ Z, ‖∑ j, ⟪x j, σ y (w j)⟫_ℂ‖ ≤ M) →
    ‖∑ j, ⟪x j, T (w j)⟫_ℂ‖ ≤ C * M
def IsAvg (ε : Fin n → Bool) (σ : Mx n → (H →L[ℂ] H)) (T : H → H) : Prop :=
  ∃ (Z : Set (Mx n)) (C : ℝ), IsCompact Z ∧ Z ⊆ UJset ε ∧ 0 ≤ C ∧ AvgBd σ T Z C
def DomBy (ε : Fin n → Bool) (Z : Set (Mx n)) (C : ℝ) (g : Mx n) (F Φ : Mx n → ℂ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (a : ι → ℂ) (g' : ι → Mx n), (∀ j, g' j ∈ UJset ε) → ∀ M : ℝ, 0 ≤ M →
    (∀ y ∈ Z, ‖∑ j, a j * F (g * y * g' j)‖ ≤ M) → ‖∑ j, a j * Φ (g' j)‖ ≤ C * M
def kAvg (ε : Fin n → Bool) (σ : Mx n → (H →L[ℂ] H)) (e : KG ε → ℂ) (w : H) : H :=
  ∫ k, e k • σ (toMK k) w ∂(muK ε)
def KFinFun (ε : Fin n → Bool) (e : KG ε → ℂ) : Prop :=
  ∃ F : Submodule ℂ (KG ε → ℂ), FiniteDimensional ℂ F ∧ e ∈ F ∧ (∀ φ ∈ F, Continuous φ) ∧
    ∀ φ ∈ F, ∀ k₀ : KG ε, (fun k => φ (k₀ * k)) ∈ F ∧ (fun k => φ (k * k₀)) ∈ F
def CoefBound (ε : Fin n → Bool) (σ : Mx n → (H →L[ℂ] H)) : Prop :=
  ∀ a, Sm ε σ a → a ≠ 0 → ∀ N : ℕ, ∃ (S : List (List (Mx n))) (C : ℝ), Words (lieSet ε) S ∧ 0 ≤ C ∧
    ∀ ℓ : H →ₗ[ℂ] ℂ, Sobolev₂ (lieSet ε) σ ℓ → ∀ M : ℝ, 0 ≤ M →
      (∀ g ∈ UJset ε, ‖ℓ (σ g a)‖ ≤ M * (1 + hs g) ^ N) → ∀ w, Sm ε σ w → ‖ℓ w‖ ≤ C * M * sobNorm σ S w
section Banach
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
def ModRep (ε : Fin n → Bool) (ρ : Mx n → (E →L[ℂ] E)) : Prop :=
  ρ 1 = 1 ∧ (∀ a ∈ UJset ε, ∀ b ∈ UJset ε, ρ (a * b) = (ρ a).comp (ρ b)) ∧
    ∃ (C : ℝ) (N : ℕ), ∀ g ∈ UJset ε, ‖ρ g‖ ≤ C * (1 + hs g) ^ N
def Fam (ε : Fin n → Bool) (ρ : Mx n → (E →L[ℂ] E)) : Submodule ℂ (List (lie (Jm ε)) → E) where
  carrier := {v | (∀ (l : List (lie (Jm ε))) (X : lie (Jm ε)),
      HasDerivAt (fun t : ℝ => ρ (NormedSpace.exp (t • (X : Mx n))) (v l)) (v (X :: l)) 0) ∧
    (∀ (l₁ l₂ : List (lie (Jm ε))) (a : ℝ) (X Y : lie (Jm ε)),
      v (l₁ ++ (a • X + Y) :: l₂) = (a : ℂ) • v (l₁ ++ X :: l₂) + v (l₁ ++ Y :: l₂)) ∧
    ∀ (l₁ l₂ : List (lie (Jm ε))) (X Y Z : lie (Jm ε)), (Z : Mx n) = X * Y - Y * X →
      v (l₁ ++ X :: Y :: l₂) - v (l₁ ++ Y :: X :: l₂) = v (l₁ ++ Z :: l₂)}
  add_mem' := fun {v w} hv hw => ⟨fun l X => by simpa only [Pi.add_apply, map_add] using (hv.1 l X).fun_add (hw.1 l X),
    fun l₁ l₂ a X Y => by simp only [Pi.add_apply, hv.2.1, hw.2.1, smul_add]; abel,
    fun l₁ l₂ X Y Z h => by
      simp only [Pi.add_apply, ← hv.2.2 l₁ l₂ X Y Z h, ← hw.2.2 l₁ l₂ X Y Z h]; abel⟩
  zero_mem' := ⟨fun l X => by simpa using hasDerivAt_const (0 : ℝ) (0 : E), by simp, by simp⟩
  smul_mem' := fun c v hv => ⟨fun l X => by simpa only [Pi.smul_apply, map_smul] using (hv.1 l X).fun_const_smul c,
    fun l₁ l₂ a X Y => by simp only [Pi.smul_apply, hv.2.1, smul_add, smul_comm c (a : ℂ)],
    fun l₁ l₂ X Y Z h => by simp only [Pi.smul_apply, ← hv.2.2 l₁ l₂ X Y Z h, smul_sub]⟩
end Banach
variable {ε : Fin n → Bool} {σ : Mx n → (H →L[ℂ] H)}
theorem isUnit_Jm (ε : Fin n → Bool) : IsUnit (Jm ε) := IsUnit.of_mul_eq_one _ (Jm_mul_self ε)
def adInv {g : Mx n} (hg : g ∈ UJset ε) (X : lie (Jm ε)) : lie (Jm ε) :=
  ⟨g⁻¹ * X * g, conj_mem_lie (isUnit_Jm ε) hg X.2⟩
def kfin (ε : Fin n → Bool) (σ : Mx n → (H →L[ℂ] H)) : Submodule ℂ H :=
  GlobalTheory.KFiniteVectors.kFiniteVectors ε σ
variable [CompleteSpace H]
end GlobalTheory.TypeSum
end



-- Prove2me | Definitions.hex_95.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_InfinitesimalEquivalenceUnitaryGroupPQ
-- name    : Development_AutomorphicSpectrum_Proofs_GlobalProofs_InfinitesimalEquivalenceUnitaryGroupPQ
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T05:52:46.231627+00:00
-- url     : https://prove2.me/theorems/952a929f-3187-5240-9c49-76eddd05201f
-- title:
--   Infinitesimal Equivalence Unitary Group PQ
-- statement:
--   Definitions and structural lemmas for Infinitesimal Equivalence Unitary Group PQ, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/InfinitesimalEquivalenceUnitaryGroupPQ.lean

import Mathlib
import Definitions.hex_ae.hex_58.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IsAdmissibleSubOfFiniteDimensional
import Definitions.hex_77.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DifferentiableAtOrbit
import Definitions.hex_6a.hex_77.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntertwinerOfKFiniteVectors
import Definitions.hex_b2.hex_81.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GlRelationsOnKFiniteVectors
import Definitions.hex_9d.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothVectorsUnitaryRepStableConjSkewAdjoint
import Definitions.hex_c2.hex_74.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_KFiniteVectorsIrreducibleUnitaryUnitaryGroupPQ
import Definitions.hex_59.hex_fa.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_LocalPointData
import Definitions.hex_a3.hex_eb.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_Closure
import Definitions.hex_5b.hex_6d.Def_Development_WeilBound_HeckeVectors_SmoothVectors_SobolevApproximation_GelfandCentralHolds
import Definitions.hex_35.hex_af.Def_Development_WeilBound_HeckeVectors_SmoothVectors_SobolevApproximation_PCDense
import Theorems.hex_99.hex_11.Thm_Formalism_BasicNotions_DGamMink_smooth
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_c5.hex_db.Thm_Formalism_L2_SG_Pf_RedBasicsPf_smul_mem
import Theorems.hex_94.hex_24.Thm_Formalism_MainNotions_LevelRaisingOperators_IsMul_ext
import Theorems.hex_be.hex_55.Thm_GlobalTheory_Dec_IsZEigen_smooth
import Theorems.hex_6b.hex_39.Thm_GlobalTheory_Dec_IsZFinite_smooth
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_09.hex_3f.Thm_P2M_Formalism_FourierDecayAlt_P_S3x8_map_smul__256ab68aac63
import Theorems.hex_b5.hex_82.Thm_P2M_PI_TermsAtPtFiniteW_CellW_map_smul__ec4bcfeae163
import Theorems.hex_88.hex_4b.Thm_PI_LocMassTypW_SD_ext
import Theorems.hex_94.hex_d6.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_SD_ext
import Theorems.hex_d3.hex_db.Thm_ReciprocityTheory_ChartRestriction_DS_IsSmoothVecU_kStable
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.GKModule GlobalTheory.GKLie
open GlobalTheory.SmoothGlob (lieSet)
open scoped InnerProductSpace
namespace GlobalTheory.CompanionTheory.GKClosure
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {ρ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {V : Submodule ℂ H}
theorem dsigC_mem_sub (hV : IsGKSub ε ρ V) (Y : Matrix (Fin n) (Fin n) ℂ) {v : H} (hv : v ∈ V) :
    PI.DSInfCharCap.dsigC ε ρ Y v ∈ V := by
  rw [dsigC_eq]
  exact add_mem (hV.lieStable _ (cre_mem Y) v hv) (Submodule.smul_mem _ _ (hV.lieStable _ (cim_mem Y) v hv))
def vAct (hρ : Formalism.QuantumDeterminants.IsCRepOn (UJset ε) ρ) (hV : IsGKSub ε ρ V) :
    Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Module.End ℂ V where
  toFun Y :=
    { toFun := fun v => ⟨PI.DSInfCharCap.dsigC ε ρ Y v, dsigC_mem_sub hV Y v.2⟩
      map_add' := fun v w => Subtype.ext (dsigC_add_vec (hV.smooth v v.2) (hV.smooth w w.2) Y)
      map_smul' := fun c v => Subtype.ext (dsigC_smul_vec (hV.smooth v v.2) Y c) }
  map_add' Y Z := LinearMap.ext fun v => Subtype.ext (dsigC_add hρ (hV.smooth v v.2) Y Z)
  map_smul' c Y := LinearMap.ext fun v => Subtype.ext (dsigC_smul hρ (hV.smooth v v.2) c Y)
def vE (hρ : Formalism.QuantumDeterminants.IsCRepOn (UJset ε) ρ) (hV : IsGKSub ε ρ V) (a b : Fin n) : Module.End ℂ V :=
  vAct hρ hV (single a b 1)
def vIso (ε : Fin n → Bool) (ρ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) (V : Submodule ℂ H) (Λ : Fin n → ℝ) :
    Submodule ℂ H :=
  sSup {S | S ≤ V ∧ IsKTypeOf ε ρ Λ S}
def vK (hV : IsGKSub ε ρ V) (κ : Matrix (Fin n) (Fin n) ℂ) (hκ : κ ∈ Kset ε) : Module.End ℂ V :=
  (ρ κ : H →ₗ[ℂ] H).restrict (fun x hx => hV.kStable κ hκ x hx)
section Equiv
variable [CompleteSpace H]
end Equiv
section Two
variable {H₁ H₂ : Type} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
  {σ₁ : Matrix (Fin n) (Fin n) ℂ → (H₁ →L[ℂ] H₁)} {σ₂ : Matrix (Fin n) (Fin n) ℂ → (H₂ →L[ℂ] H₂)}
end Two
end GlobalTheory.CompanionTheory.GKClosure
namespace GlobalTheory.CompanionTheory.Published
end GlobalTheory.CompanionTheory.Published
end



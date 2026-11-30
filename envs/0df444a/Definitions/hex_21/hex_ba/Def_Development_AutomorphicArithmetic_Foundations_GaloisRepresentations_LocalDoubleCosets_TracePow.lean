-- Prove2me | Definitions.hex_21.hex_ba.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalDoubleCosets_TracePow
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalDoubleCosets_TracePow
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T17:35:20.362913+00:00
-- url     : https://prove2.me/theorems/21ba1241-0c3d-5db6-a848-9562e5a60287
-- title:
--   Trace Pow
-- statement:
--   Definitions and structural lemmas for Trace Pow, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalDoubleCosets/TracePow.lean

import Mathlib
import Definitions.hex_93.hex_8e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalDoubleCosets_SgMemUnipB
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_f1.hex_31.Thm_GroundTheory_Automorphic_Whittaker_transl_apply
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
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.FiniteGL.genericLine_apply
attribute [local simp] GlobalTheory.FiniteGL.mirabInduced_apply
attribute [local simp] GlobalTheory.FiniteGL.restrictMirab_apply
attribute [local simp] GlobalTheory.LocGL.msupp_add
attribute [local simp] GlobalTheory.LocGL.msupp_singleton
attribute [local simp] GroundTheory.Automorphic.Whittaker.transl_apply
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
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL ValuativeRel Matrix MeasureTheory UpperTheory.ConvolutionTheory.Loc MulAction
open GroundTheory.Automorphic.Whittaker (transl supportedIn vanishingOn)
namespace UpperTheory.Gal.LocD
def StabSub : Prop :=
  ∀ (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H]
    [TotallyDisconnectedSpace H] (τ : H →* H) (p : ℕ), 0 < p → Continuous τ → (∀ h, τ^[p] h = h) →
    ∀ L : Subgroup H, IsOpen (L : Set H) →
      ∃ L₀ : Subgroup H, IsCompact (L₀ : Set H) ∧ IsOpen (L₀ : Set H) ∧ L₀ ≤ L ∧ ∀ l, τ l ∈ L₀ ↔ l ∈ L₀
def CellStep : Prop :=
  ∀ (X H : Type) [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [TotallyDisconnectedSpace X]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H]
    [TotallyDisconnectedSpace H] [SigmaCompactSpace H] [MulAction H X] [ContinuousSMul H X]
    (s : X → X) (τ : H →* H) (p : ℕ), 0 < p → Continuous s → Continuous τ → (∀ x, s^[p] x = x) → (∀ h, τ^[p] h = h) →
    (∀ (h : H) x, s (h • x) = τ h • s x) → ∀ χ : H →* ℂ, (∃ L : Subgroup H, IsOpen (L : Set H) ∧ ∀ l ∈ L, χ l = 1) →
    ∀ D : (X → ℂ) →ₗ[ℂ] ℂ, (∀ h : H, ∀ f ∈ Cc X, D (transl h f) = χ h * D f) →
    (∀ f ∈ Cc X, ∑ i ∈ Finset.range p, D (f ∘ s^[i]) = 0) →
    ∀ (U C : Set X) (x₀ : X), IsOpen U → IsClosed C → U ∩ C = orbit H x₀ → (∀ h : H, ∀ x ∈ U, h • x ∈ U) →
    (∀ x, s x ∈ U ↔ x ∈ U) → s x₀ = x₀ → (∀ f ∈ supportedIn U ⊓ vanishingOn C, D f = 0) → ∀ f ∈ supportedIn U, D f = 0
def DistZero : Prop :=
  ∀ (X H : Type) [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [TotallyDisconnectedSpace X]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H]
    [TotallyDisconnectedSpace H] [SigmaCompactSpace H] [MulAction H X] [ContinuousSMul H X]
    (s : X → X) (τ : H →* H) (p : ℕ), 0 < p → Continuous s → Continuous τ → (∀ x, s^[p] x = x) → (∀ h, τ^[p] h = h) →
    (∀ (h : H) x, s (h • x) = τ h • s x) → ∀ χ : H →* ℂ, (∃ L : Subgroup H, IsOpen (L : Set H) ∧ ∀ l ∈ L, χ l = 1) →
    ∀ (k : ℕ) (x : Fin k → X), (∀ j, s (x j) = x j) → (∀ y, ∃! j, y ∈ orbit H (x j)) →
    (∀ j, closure (orbit H (x j)) ⊆ ⋃ l, ⋃ (_ : j ≤ l), orbit H (x l)) →
    ∀ D : (X → ℂ) →ₗ[ℂ] ℂ, (∀ h : H, ∀ f ∈ Cc X, D (transl h f) = χ h * D f) →
    (∀ f ∈ Cc X, ∑ i ∈ Finset.range p, D (f ∘ s^[i]) = 0) → ∀ f ∈ Cc X, D f = 0
def DistInv : Prop :=
  ∀ (X H : Type) [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [TotallyDisconnectedSpace X]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H]
    [TotallyDisconnectedSpace H] [SigmaCompactSpace H] [MulAction H X] [ContinuousSMul H X]
    (s : X → X) (τ : H →* H) (p : ℕ), 0 < p → Continuous s → Continuous τ → (∀ x, s^[p] x = x) → (∀ h, τ^[p] h = h) →
    (∀ (h : H) x, s (h • x) = τ h • s x) → ∀ χ : H →* ℂ, (∃ L : Subgroup H, IsOpen (L : Set H) ∧ ∀ l ∈ L, χ l = 1) →
    (∀ h, χ (τ h) = χ h) →
    ∀ (k : ℕ) (x : Fin k → X), (∀ j, s (x j) = x j) → (∀ y, ∃! j, y ∈ orbit H (x j)) →
    (∀ j, closure (orbit H (x j)) ⊆ ⋃ l, ⋃ (_ : j ≤ l), orbit H (x l)) →
    ∀ D : (X → ℂ) →ₗ[ℂ] ℂ, (∀ h : H, ∀ f ∈ Cc X, D (transl h f) = χ h * D f) → ∀ f ∈ Cc X, D (f ∘ s) = D f
def Cells {G : Type} [Group G] [TopologicalSpace G] (B N : Subgroup G) (s : G → G) : Prop :=
  ∃ (k : ℕ) (w : Fin k → G), (∀ j, s (w j) = w j) ∧ (∀ g, ∃! j, g ∈ cell B N (w j)) ∧
    ∀ j, closure (cell B N (w j)) ⊆ ⋃ l, ⋃ (_ : j ≤ l), cell B N (w l)
example {G : Type} [Group G] [TopologicalSpace G] : Cells (⊤ : Subgroup G) ⊤ id := by
  have h : cell (⊤ : Subgroup G) ⊤ 1 = Set.univ := Set.eq_univ_of_forall fun g => ⟨g, trivial, 1, trivial, by simp⟩
  exact ⟨1, fun _ => 1, fun _ => rfl, fun g => ⟨0, by simp [h], fun _ _ => Subsingleton.elim _ _⟩,
    fun j => by simp [h, Set.iUnion_const, Subsingleton.elim j 0]⟩
def BiInv : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G] [SecondCountableTopology G] (B N : Subgroup G), IsClosed (B : Set G) → IsClosed (N : Set G) →
    ∀ (s : G →* G) (p : ℕ), 0 < p → Continuous s → (∀ g, s^[p] g = g) → (∀ b ∈ B, s b ∈ B) → (∀ u ∈ N, s u ∈ N) →
    Cells B N s → ∀ (η : B →* ℂ) (θ : N →* ℂˣ), (∃ L : Subgroup G, IsOpen (L : Set G) ∧ ∀ b : B, (b : G) ∈ L → η b = 1) →
    IsOpen (θ.ker : Set N) → (∀ b b' : B, (b' : G) = s b → η b' = η b) → (∀ u u' : N, (u' : G) = s u → θ u' = θ u) →
    ∀ D : (G → ℂ) →ₗ[ℂ] ℂ, (∀ b : B, ∀ f ∈ Cc G, D (fun x => f ((b : G)⁻¹ * x)) = η b * D f) →
    (∀ u : N, ∀ f ∈ Cc G, D (fun x => f (x * u)) = (θ u : ℂ) * D f) → ∀ f ∈ Cc G, D (f ∘ s) = D f
def PrMem : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G] [SecondCountableTopology G] (B : Subgroup G), IsClosed (B : Set G) →
    ∀ [MeasurableSpace B] [BorelSpace B] (μ : Measure B) [μ.IsHaarMeasure] (χ : B →* ℂˣ), IsOpen (χ.ker : Set B) →
    (∀ f ∈ Cc G, pr B μ χ f ∈ indF B χ) ∧ ∀ f ∈ Cc G, ∀ f' ∈ Cc G, pr B μ χ (f + f') = pr B μ χ f + pr B μ χ f'
def PrLeft : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [SecondCountableTopology G] (B : Subgroup G), IsClosed (B : Set G) →
    ∀ [MeasurableSpace B] [BorelSpace B] (μ : Measure B) [μ.IsHaarMeasure] (χ : B →* ℂˣ) (b : B),
    ∃ c : ℂ, ∀ (f : G → ℂ) (g : G), pr B μ χ (fun x => f ((b : G)⁻¹ * x)) g = c * pr B μ χ f g
def PrAuto : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [SecondCountableTopology G] (B : Subgroup G), IsClosed (B : Set G) →
    ∀ [MeasurableSpace B] [BorelSpace B] (μ : Measure B) [μ.IsHaarMeasure] (χ : B →* ℂˣ)
    (s : G →* G) (p : ℕ), 0 < p → Continuous s → (∀ g, s^[p] g = g) → (∀ b ∈ B, s b ∈ B) →
    (∀ b b' : B, (b' : G) = s b → χ b' = χ b) →
    ∃ κ : ℝ, 0 < κ ∧ ∀ (f : G → ℂ) (g : G), pr B μ χ (f ∘ s) g = κ * pr B μ χ f (s g)
def PrSurj : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [SecondCountableTopology G] (B : Subgroup G), IsClosed (B : Set G) →
    ∀ [MeasurableSpace B] [BorelSpace B] (μ : Measure B) [μ.IsHaarMeasure] (χ : B →* ℂˣ)
    (K : Subgroup G), IsOpen (K : Set G) → IsCompact (K : Set G) → (∀ g, ∃ b ∈ B, ∃ k ∈ K, g = b * k) →
    ∀ φ ∈ indF B χ, ∃ f ∈ Cc G, pr B μ χ f = φ
def EtaEx : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G] (B : Subgroup G) (s : G →* G) (p : ℕ), 0 < p → (∀ g, s^[p] g = g) →
    ∀ (P : (G → ℂ) → G → ℂ) (κ : ℝ), 0 < κ → (∀ f g, P (f ∘ s) g = κ * P f (s g)) →
    (∀ b : B, ∃ c : ℂ, ∀ f g, P (fun x => f ((b : G)⁻¹ * x)) g = c * P f g) → (∃ f ∈ Cc G, ∃ g, P f g ≠ 0) →
    κ = 1 ∧ ∃ η : B →* ℂ, (∀ (b : B) f g, P (fun x => f ((b : G)⁻¹ * x)) g = η b * P f g) ∧
      (∃ L : Subgroup G, IsOpen (L : Set G) ∧ ∀ b : B, (b : G) ∈ L → η b = 1) ∧ ∀ b b' : B, (b' : G) = s b → η b' = η b
def FunInv : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G] [SecondCountableTopology G] (B N : Subgroup G), IsClosed (B : Set G) → IsClosed (N : Set G) →
    ∀ K : Subgroup G, IsOpen (K : Set G) → IsCompact (K : Set G) → (∀ g, ∃ b ∈ B, ∃ k ∈ K, g = b * k) →
    ∀ (s : G →* G) (p : ℕ), 0 < p → Continuous s → (∀ g, s^[p] g = g) → (∀ b ∈ B, s b ∈ B) → (∀ u ∈ N, s u ∈ N) →
    Cells B N s → ∀ (χ : B →* ℂˣ) (θ : N →* ℂˣ), IsOpen (χ.ker : Set B) → IsOpen (θ.ker : Set N) →
    (∀ b b' : B, (b' : G) = s b → χ b' = χ b) → (∀ u u' : N, (u' : G) = s u → θ u' = θ u) →
    ∀ l : (G → ℂ) →ₗ[ℂ] ℂ, (∀ u : N, ∀ φ ∈ indF B χ, l (fun x => φ (x * u)) = (θ u : ℂ) * l φ) →
    ∀ φ ∈ indF B χ, l (φ ∘ s) = l φ
def GLCells : Prop :=
  ∀ (E : Type) [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] (n : ℕ) (σ : E ≃+* E),
    Cells (borel E (Fin n)) (unipB E (Fin n)) (sg σ)
def GLFacts : Prop :=
  ∀ (E : Type) [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] (n : ℕ),
    IsClosed (borel E (Fin n) : Set (GL (Fin n) E)) ∧ IsClosed (unipB E (Fin n) : Set (GL (Fin n) E)) ∧
    (∃ K : Subgroup (GL (Fin n) E), IsOpen (K : Set (GL (Fin n) E)) ∧ IsCompact (K : Set (GL (Fin n) E)) ∧
      ∀ g, ∃ b ∈ borel E (Fin n), ∃ k ∈ K, g = b * k) ∧
    (∀ ψ : AddChar E Circle, Continuous ψ → IsOpen ((whitChar ψ n).ker : Set (unipB E (Fin n)))) ∧
    ∀ (σ : E ≃+* E) (q : ℕ), Cyc σ q → Continuous (sg (n := n) σ) ∧ (∀ g : GL (Fin n) E, (sg σ)^[q] g = g) ∧
      (∀ b ∈ borel E (Fin n), sg σ b ∈ borel E (Fin n)) ∧
      ∀ ψ : AddChar E Circle, (∀ x, ψ (σ x) = ψ x) → ∀ u u' : unipB E (Fin n), (u' : GL (Fin n) E) = sg σ u →
        whitChar ψ n u' = whitChar ψ n u
def Core : Prop :=
  ∀ (E : Type) [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] (n : ℕ)
    (σ : E ≃+* E) (q : ℕ), Cyc σ q → ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin n) E) V),
    IsSmooth π → π.IsIrreducible → ∀ A : V →ₗ[ℂ] V, Semi σ π A → ∀ χ : borel E (Fin n) →* ℂˣ,
    (∀ b b' : borel E (Fin n), (b' : GL (Fin n) E) = sg σ b → χ b' = χ b) → ∀ (l : V →ₗ[ℂ] ℂ) (c : ℂ), l ≠ 0 →
    (∀ (b : borel E (Fin n)) (v : V), l (π b v) = (χ b : ℂ) * l v) → (∀ v, l (A v) = c * l v) →
      (A ≠ 0 → c ≠ 0) ∧ ∀ ψ : AddChar E Circle, Continuous ψ → (∀ x, ψ (σ x) = ψ x) →
        ∀ v, A v - c • v ∈ twKer π (unipB E (Fin n)) (whitChar ψ n)
def Eig : Prop :=
  ∀ (T J : Type) [CommGroup T] [AddCommGroup J] [Module ℂ J] [FiniteDimensional ℂ J] [Nontrivial J]
    (ρ : Representation ℂ T J) (s : T → T) (A : J →ₗ[ℂ] J), (∀ t y, A (ρ t y) = ρ (s t) (A y)) →
    (∀ μ : T →* ℂˣ, (⨅ t, Module.End.maxGenEigenspace (ρ t) (μ t : ℂ) : Submodule ℂ J) ≠ ⊥ → ∀ t, μ (s t) = μ t) →
    ∃ (μ : T →* ℂˣ) (l : J →ₗ[ℂ] ℂ) (c : ℂ), l ≠ 0 ∧ (∀ t, μ (s t) = μ t) ∧ (∀ t y, l (ρ t y) = (μ t : ℂ) * l y) ∧
      ∀ y, l (A y) = c * l y
def EigZero : Prop :=
  ∀ (T J : Type) [CommGroup T] [AddCommGroup J] [Module ℂ J] [FiniteDimensional ℂ J] [Nontrivial J]
    (ρ : Representation ℂ T J), ∃ (μ : T →* ℂˣ) (l : J →ₗ[ℂ] ℂ), l ≠ 0 ∧ (∀ t y, l (ρ t y) = (μ t : ℂ) * l y) ∧
      (⨅ t, Module.End.maxGenEigenspace (ρ t) (μ t : ℂ) : Submodule ℂ J) ≠ ⊥
def JFacts : Prop :=
  ∀ (E : Type) [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] (n : ℕ)
    (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin n) E) V),
    π.IsIrreducible → ∀ ω : Fin n → Eˣ →* ℂˣ, (∀ i, IsSmoothChar (ω i)) → IsSubquotient π (prinSeries ω) →
      IsSmooth π ∧ Nontrivial (Jacquet π (unipB E (Fin n))) ∧ FiniteDimensional ℂ (Jacquet π (unipB E (Fin n))) ∧
      ∀ μ : (Fin n → Eˣ) →* ℂˣ,
        (⨅ t, Module.End.maxGenEigenspace (jacB π t) (μ t : ℂ) : Submodule ℂ (Jacquet π (unipB E (Fin n)))) ≠ ⊥ →
          ∃ w : Equiv.Perm (Fin n), μ = torusChar (ω ∘ w)
def ToBorel : Prop :=
  ∀ (E : Type) [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] (n : ℕ)
    (σ : E ≃+* E), Isom σ → ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin n) E) V)
    (μ : (Fin n → Eˣ) →* ℂˣ), (∀ t, μ (fun i => Units.map (σ : E →* E) (t i)) = μ t) →
    ∀ l : Jacquet π (unipB E (Fin n)) →ₗ[ℂ] ℂ, (∀ t y, l (jacB π t y) = (μ t : ℂ) * l y) →
    ∃ χ : borel E (Fin n) →* ℂˣ, (∀ b b' : borel E (Fin n), (b' : GL (Fin n) E) = sg σ b → χ b' = χ b) ∧
      ∀ (b : borel E (Fin n)) (v : V), l (Submodule.Quotient.mk (π b v)) = (χ b : ℂ) * l (Submodule.Quotient.mk v)
def JacSemi : Prop :=
  ∀ (E : Type) [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] (n : ℕ)
    (σ : E ≃+* E), Isom σ → ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin n) E) V)
    (A : V →ₗ[ℂ] V) (hA : Semi σ π A) (t : Fin n → Eˣ) (y : Jacquet π (unipB E (Fin n))),
    jacA hA (jacB π t y) = jacB π (fun i => Units.map (σ : E →* E) (t i)) (jacA hA y)
def TracePow : Prop :=
  ∀ (J : Type) [AddCommGroup J] [Module ℂ J] [FiniteDimensional ℂ J] [Nontrivial J] (φ : J →ₗ[ℂ] J),
    Function.Injective φ → ∀ k₀ : ℕ, ∃ k ≥ k₀, LinearMap.trace ℂ J (φ ^ k) ≠ 0
end UpperTheory.Gal.LocD
end



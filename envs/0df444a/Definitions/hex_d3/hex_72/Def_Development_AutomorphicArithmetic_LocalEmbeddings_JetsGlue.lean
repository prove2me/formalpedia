-- Prove2me | Definitions.hex_d3.hex_72.Def_Development_AutomorphicArithmetic_LocalEmbeddings_JetsGlue
-- name    : Development_AutomorphicArithmetic_LocalEmbeddings_JetsGlue
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-09T20:55:19.456648+00:00
-- url     : https://prove2.me/theorems/d3728910-514f-547d-accd-30cc2a3a60ee
-- title:
--   Jets Glue
-- statement:
--   Definitions and structural lemmas for Jets Glue, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/JetsGlue.lean

import Mathlib
import Definitions.hex_55.hex_03.Def_Development_AutomorphicArithmetic_LocalEmbeddings_JetsChain
import Theorems.hex_15.hex_bf.Thm_Formalism_FourierDecayAlt_P_AnisotropicColumnSums_gram
import Theorems.hex_87.hex_2b.Thm_Formalism_FourierDecayAlt_P_B2x2_sfin
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_56.hex_36.Thm_Formalism_FourierDecayAlt_P_CapelliTwoByTwo_gram
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_f6.hex_00.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CW_coef
import Theorems.hex_22.hex_25.Thm_Formalism_FourierDecayAlt_P_OneLevelCoefficients_coef
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_6d.hex_3a.Thm_Formalism_FourierDecayAlt_P_Qx2_LL_coef
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_1c.hex_4a.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_avg
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_b2.hex_db.Thm_GlobalTheory_Core_Rk_MITower_ker
import Theorems.hex_27.hex_1a.Thm_GlobalTheory_DefLift_AllPlus_gram
import Theorems.hex_09.hex_86.Thm_GlobalTheory_Doubling_HasIwasawa_fin
import Theorems.hex_b7.hex_b6.Thm_GlobalTheory_IndefiniteRowSideFullHecke_IsotypicSignedParameters_IsFdegPar_pos
import Theorems.hex_07.hex_dc.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SublevelSplitting_IsAdReps_pos
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_15.hex_41.Thm_GlobalTheory_Mem_Col2_IsSubLev_rat
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_42.hex_80.Thm_P2M_ReciprocityTheory_Gal_ContAction_comp__44f330b68efd
import Theorems.hex_a3.hex_31.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_OSAux_avg
import Theorems.hex_9f.hex_8f.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_ker
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim GlobalTheory.DefStep
open GlobalTheory.IndefiniteRowSideFullHecke.ClassFunctionSumIntegral (IsOpenCompactLevel IsDefiniteSpace)
open scoped ComplexOrder Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
namespace GlobalTheory.JetsOne
variable {D : D7}
section Last
variable {A A' : HSp D} {M M' : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup M'] [Module ℂ M']
  (ρ : GA D A →* Module.End ℂ M) (Λ : Module.Dual ℂ M) (ρ' : GA D A' →* Module.End ℂ M') (Λ' : Module.Dual ℂ M')
  (s : GA D A' →* GA D A) (e : GfC A' → GfC A) (B : M →ₗ[ℂ] M' →ₗ[ℂ] ℂ)
structure LastOK : Prop where

  defn : IsDefiniteSpace A'

  pos : ∀ φ : D.host.E →+* ℂ, (A'.gram.map φ).PosDef

  fin : ∀ g ∈ GfC A, ρ g = 1

  fin' : ∀ g ∈ GfC A', ρ' g = 1

  cont : Continuous s

  rat : ∀ γ ∈ GQ A', s γ ∈ GQ A

  sfin : ∀ z : GfC A', s z = e z

  sinf : ∀ k ∈ GinfC A', s k ∈ GinfC A

  coef : ∀ u u', Continuous fun k : GinfC A' => Λ (ρ (s k)⁻¹ u) * Λ' (ρ' (k : GA D A')⁻¹ u')

  avg : ∀ κ : Measure (GinfC A'), κ.IsHaarMeasure → IsProbabilityMeasure κ → ∀ u u',
    ∫ k, Λ (ρ (s k)⁻¹ u) * Λ' (ρ' (k : GA D A')⁻¹ u') ∂κ = B u u'
variable {ρ Λ ρ' Λ' s e B} (h : LastOK ρ Λ ρ' Λ' s e B) {F : GA D A → ℂ} {F' : GA D A' → ℂ} {v : GfC A → M} {v' : GfC A' → M'}
  (hF : IsFinReal ρ F Λ v) (hF' : IsFinReal ρ' F' Λ' v')
include h hF hF'
end Last
section Sums
variable {V : ℕ → HSp D} {Mo : ℕ → Type} [∀ n, AddCommGroup (Mo n)] [∀ n, Module ℂ (Mo n)]
  (comp : ∀ n, GfC (V n) → GfC (V (n + 1)) → Mo n →ₗ[ℂ] Mo (n + 1)) (v : GfC (V 0) → Mo 0)
end Sums
section Glue
variable {V V' : ℕ → HSp D} {Mo Mo' : ℕ → Type} [∀ n, AddCommGroup (Mo n)] [∀ n, Module ℂ (Mo n)]
  [∀ n, AddCommGroup (Mo' n)] [∀ n, Module ℂ (Mo' n)]
def pairP (comp : ∀ n, GfC (V n) → GfC (V (n + 1)) → Mo n →ₗ[ℂ] Mo (n + 1)) (v : GfC (V 0) → Mo 0)
    (comp' : ∀ n, GfC (V' n) → GfC (V' (n + 1)) → Mo' n →ₗ[ℂ] Mo' (n + 1)) (v' : GfC (V' 0) → Mo' 0) (N : ℕ)
    (B : Mo N →ₗ[ℂ] Mo' N →ₗ[ℂ] ℂ) (X : ∀ n, GfC (V n)) (Y : ∀ n, GfC (V' n)) : ℂ :=
  B (ptV comp v X N (X N)) (ptV comp' v' Y N (Y N))
def ptX (N : ℕ) (e : GfC (V' N) → GfC (V N)) (x : ∀ j : Fin N, GfC (V j)) (y : ∀ i : Fin (N + 1), GfC (V' i)) : ∀ j, GfC (V j) :=
  Function.update (ext (P := fun j => GfC (V j)) N x) N (e (ext (P := fun j => GfC (V' j)) (N + 1) y N))
variable {comp : ∀ n, GfC (V n) → GfC (V (n + 1)) → Mo n →ₗ[ℂ] Mo (n + 1)} {v : GfC (V 0) → Mo 0}
  {comp' : ∀ n, GfC (V' n) → GfC (V' (n + 1)) → Mo' n →ₗ[ℂ] Mo' (n + 1)} {v' : GfC (V' 0) → Mo' 0}
  {ρ : ∀ n, GA D (V n) →* Module.End ℂ (Mo n)} {ker : ∀ n, GA D (V n) → GA D (V (n + 1)) → ℂ} {Λ : ∀ n, Module.Dual ℂ (Mo n)}
  {ρ' : ∀ n, GA D (V' n) →* Module.End ℂ (Mo' n)} {ker' : ∀ n, GA D (V' n) → GA D (V' (n + 1)) → ℂ}
  {Λ' : ∀ n, Module.Dual ℂ (Mo' n)} {N : ℕ} {s : GA D (V' N) →* GA D (V N)} {e : GfC (V' N) → GfC (V N)}
  {B : Mo N →ₗ[ℂ] Mo' N →ₗ[ℂ] ℂ}
  (hc : ∀ n < N, ArrowOK comp ρ ker Λ n) {F : GA D (V 0) → ℂ} (hF : IsFinReal (ρ 0) F (Λ 0) v)
  (hFa : ∀ γ ∈ GQ (V 0), ∀ g, F (γ * g) = F g)
  (hc' : ∀ n < N, ArrowOK comp' ρ' ker' Λ' n) {F' : GA D (V' 0) → ℂ} (hF' : IsFinReal (ρ' 0) F' (Λ' 0) v')
  (hFa' : ∀ γ ∈ GQ (V' 0), ∀ g, F' (γ * g) = F' g)
  (h : LastOK (ρ N) (Λ N) (ρ' N) (Λ' N) s e B)
include hc hF hFa hc' hF' hFa' h
end Glue
section Total
variable {V V' : ℕ → HSp D} {Mo Mo' : ℕ → Type} [∀ n, AddCommGroup (Mo n)] [∀ n, Module ℂ (Mo n)]
  [∀ n, AddCommGroup (Mo' n)] [∀ n, Module ℂ (Mo' n)]
def NearOK (ker : ∀ n, GA D (V n) → GA D (V (n + 1)) → ℂ) (F : GA D (V 0) → ℂ) (N : ℕ) : Prop :=
  (∀ᶠ k in 𝓝 (1 : GA D (V 0)), k ∈ GfC (V 0) → ∀ g, F (g * k) = F g) ∧
  ∀ n < N, (∀ᶠ k in 𝓝 (1 : GA D (V n)), k ∈ GfC (V n) → ∀ g h, ker n (g * k) h = ker n g h) ∧
    ∀ᶠ k in 𝓝 (1 : GA D (V (n + 1))), k ∈ GfC (V (n + 1)) → ∀ g h, ker n g (h * k) = ker n g h
variable {ι : Type} (τ : ι →₀ ℂ)
  {comp : ι → ∀ n, GfC (V n) → GfC (V (n + 1)) → Mo n →ₗ[ℂ] Mo (n + 1)} {v : GfC (V 0) → Mo 0}
  {comp' : ι → ∀ n, GfC (V' n) → GfC (V' (n + 1)) → Mo' n →ₗ[ℂ] Mo' (n + 1)} {v' : GfC (V' 0) → Mo' 0}
  {ρ : ∀ n, GA D (V n) →* Module.End ℂ (Mo n)} {ker : ι → ∀ n, GA D (V n) → GA D (V (n + 1)) → ℂ} {Λ : ∀ n, Module.Dual ℂ (Mo n)}
  {ρ' : ∀ n, GA D (V' n) →* Module.End ℂ (Mo' n)} {ker' : ι → ∀ n, GA D (V' n) → GA D (V' (n + 1)) → ℂ}
  {Λ' : ∀ n, Module.Dual ℂ (Mo' n)} {N : ℕ} {s : GA D (V' N) →* GA D (V N)} {e : GfC (V' N) → GfC (V N)}
  {B : Mo N →ₗ[ℂ] Mo' N →ₗ[ℂ] ℂ} {F : GA D (V 0) → ℂ} {F' : GA D (V' 0) → ℂ}
end Total
end GlobalTheory.JetsOne
end



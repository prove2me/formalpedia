-- Prove2me | Definitions.hex_24.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LineBundleModelDegree
-- name    : Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LineBundleModelDegree
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-19T04:18:12.088285+00:00
-- url     : https://prove2.me/theorems/24aaace4-d599-5490-a3e9-bd5a3ffa36e2
-- title:
--   Line Bundle Model Degree
-- statement:
--   Definitions and structural lemmas for Line Bundle Model Degree, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/LineBundleModelDegree.lean

import Mathlib
import Definitions.hex_d0.hex_18.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TrivFlagMod
import Definitions.hex_8d.hex_29.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_FlagMinor
import Definitions.hex_0d.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBundles
import Definitions.hex_44.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_SameGenericSymm
import Definitions.hex_0c.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ClassListMapDomainPerm
import Definitions.hex_2f.hex_84.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ChernClassOnFlagPairStatement
import Theorems.hex_33.hex_98.Thm_GroundTheory_Arith_SchemeCoh_Scheme_Modules_SupportedIn_univ
import Theorems.hex_a3.hex_1b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionPointHeight_coord_ne_zero_02026b16ed79
import Theorems.hex_8c.hex_67.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockFnField_ratio_mem_eee1bd97f4ef
import Theorems.hex_7c.hex_ba.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_HilbertSamuel_P1_ratio_mem_d90351846c1a
import Theorems.hex_47.hex_b0.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_JoinTwoModels_ratio_mem_f4c4da77c024
import Theorems.hex_54.hex_1c.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_TwistedDualGensExist_ratio_mem_bfdbef1de55d
import Theorems.hex_09.hex_67.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_TraceNormBounds_coord_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.CompanionTheory.Ar.Num GroundTheory.Heights₂.Heights.NumbersDVR
open ReciprocityTheory.ChartRestriction.G.Geo (ChartBundle chartRing)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg mcIdeal chartMon joinCoord bcCoord pullDeg liftVar fnField ck rootNum SameGeneric LatLE IsPull IsPullBC IsSubQuot QuotIso IsFrobPres FlagModel modelDeg)
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Num.LineCk
section Forms
variable {O : Type*} [CommRing O] {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
end Forms
section Chart
variable {O : Type*} [CommRing O] {Ω : Type*} [Field Ω] [Algebra O Ω]
  {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
theorem coord_ne_zero (x : (Σ k, ι k) → Ω) {s : ∀ k, ι k} (hs : mseg x s ≠ 0) (k : K) :
    x ⟨k, s k⟩ ≠ 0 :=
  Finset.prod_ne_zero_iff.mp hs k (Finset.mem_univ k)
theorem ratio_mem (x : (Σ k, ι k) → Ω) {s : ∀ k, ι k} (hs : mseg x s ≠ 0) (p : Σ k, ι k) :
    x p / x ⟨p.1, s p.1⟩ ∈ chartRing O (mseg x) s := by
  have h1 : mseg x (Function.update s p.1 p.2) / mseg x s ∈ chartRing O (mseg x) s :=
    ReciprocityTheory.ChartRestriction.G.Geo.div_mem_chartRing (mseg x) s (Function.update s p.1 p.2)
  have h2 : mseg x (Function.update s p.1 p.2) / mseg x s = x p / x ⟨p.1, s p.1⟩ := by
    have hc := coord_ne_zero x hs p.1
    rw [div_eq_div_iff hs hc]
    unfold mseg
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p.1),
      ← Finset.mul_prod_erase Finset.univ (fun k => x ⟨k, s k⟩) (Finset.mem_univ p.1)]
    have h3 : ∏ k ∈ Finset.univ.erase p.1, x ⟨k, Function.update s p.1 p.2 k⟩ =
        ∏ k ∈ Finset.univ.erase p.1, x ⟨k, s k⟩ := by
      refine Finset.prod_congr rfl fun k hk => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    rw [h3, Function.update_self]
    ring
  rwa [h2] at h1
def chartHom (x : (Σ k, ι k) → Ω) {s : ∀ k, ι k} (hs : mseg x s ≠ 0) :
    MRing ι O →ₐ[O] chartRing O (mseg x) s :=
  aeval fun p => ⟨x p / x ⟨p.1, s p.1⟩, ratio_mem x hs p⟩
end Chart
section Lines
variable {O : Type*} [CommRing O] {Ω : Type*} [Field Ω] [Algebra O Ω]
  {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
def lineBasis {u : Ω} (hu : u ≠ 0) : Module.Basis (Fin 1) Ω Ω :=
  (Module.Basis.singleton (Fin 1) Ω).unitsSMul fun _ => Units.mk0 u hu
end Lines
end GlobalTheory.CompanionTheory.Ar.Num.LineCk



-- Prove2me | Definitions.hex_5d.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergFifthOfSecond
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergFifthOfSecond
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-10T12:17:31.443487+00:00
-- url     : https://prove2.me/theorems/5dc6d745-b25f-56dc-a33f-0beb45d34711
-- title:
--   Rankin Selberg Fifth Of Second
-- statement:
--   Definitions and structural lemmas for Rankin Selberg Fifth Of Second, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergFifthOfSecond.lean

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_c3.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralCompSymm
import Theorems.hex_3c.hex_10.Thm_Formalism_FourierDecayAlt_P_Mx3_ord
import Theorems.hex_48.hex_81.Thm_Formalism_FourierDecayAlt_P_Mx4_ord
import Theorems.hex_1c.hex_4a.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_avg
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_a3.hex_31.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_OSAux_avg
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open GroundTheory.LocalField GroundTheory.Automorphic
open GroundTheory.Automorphic.GLnLocal (integralGL)
open ValuativeRel
open scoped ValuativeRel ENNReal NNReal
namespace GlobalTheory.CompanionTheory.RSPlane
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
def ball (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (n : ℤ) : Set (Fin 2 → F) := {r | ∀ i, r i ∈ valBall F n}
def shell (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (n : ℤ) : Set (Fin 2 → F) := ball F n \ ball F (n + 1)
def uu (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (n : ℤ) : ℝ≥0 := (residueCard F : ℝ≥0) ^ (-n)
def cc (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] : ℝ≥0 :=
  1 - ((residueCard F : ℝ≥0)⁻¹) ^ 2
omit [MeasurableSpace F] [BorelSpace F] in
theorem exists_unit_ord (n : ℤ) : ∃ t : Fˣ, ord (t : F) = n := by
  obtain ⟨c, hc, hcn⟩ := exists_ord_eq F n
  exact ⟨Units.mk0 c hc, hcn⟩
def tt (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (n : ℤ) : Fˣ := (exists_unit_ord n).choose
section Act
variable [MeasurableSpace (GL (Fin 2) F)] [BorelSpace (GL (Fin 2) F)]
def act (r : Fin 2 → F) (κ : integralGL F 2) : Fin 2 → F := r ᵥ* (κ.1 : Matrix (Fin 2) (Fin 2) F)
end Act
section Main
variable [MeasurableSpace (GL (Fin 2) F)] [BorelSpace (GL (Fin 2) F)]
def avg (m : Measure (integralGL F 2)) (f : (Fin 2 → F) → ℝ≥0∞) (r : Fin 2 → F) : ℝ≥0∞ :=
  ∫⁻ κ, f (act r κ) ∂m
end Main
def ushell (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (n : ℤ) : Set Fˣ := {z | ord (z : F) = n}
def dens (z : Fˣ) : ℝ≥0∞ := ENNReal.ofReal ((modulus (z : F) : ℝ) ^ 2)
section Push
variable [MeasurableSpace (GL (Fin 2) F)] [BorelSpace (GL (Fin 2) F)]
end Push
end GlobalTheory.CompanionTheory.RSPlane
end



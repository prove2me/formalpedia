-- Prove2me | Definitions.hex_e8.hex_99.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_HeightBoundSetup
-- name    : Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_HeightBoundSetup
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-05T19:18:09.462518+00:00
-- url     : https://prove2.me/theorems/e89946d8-b7b3-5b7e-9f7d-7d3f5e1dec90
-- title:
--   Height Bound Setup
-- statement:
--   Definitions and structural lemmas for Height Bound Setup, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/HeightBoundSetup.lean

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Theorems.hex_b7.hex_b6.Thm_GlobalTheory_IndefiniteRowSideFullHecke_IsotypicSignedParameters_IsFdegPar_pos
import Theorems.hex_d8.hex_93.Thm_GlobalTheory_LGrp_IsRatIn_shift
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_54.hex_87.Thm_P2M_Formalism_L2_PjFree_regular__int_f20b464cd2c4
import Theorems.hex_4f.hex_b3.Thm_P2M_Formalism_L2_Pj_regular__int_b2f6c2b2cf1a
import Theorems.hex_9c.hex_a4.Thm_UpperTheory_MUQ_int

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DiscSpec PositivityTheory.jumpWindows PositivityTheory.RgJS
open GroundTheory.Automorphic GroundTheory.Automorphic.FourierWhittaker GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.Spherical
open scoped ENNReal ComplexConjugate
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace PositivityTheory.AdelicQuotientData
namespace HeightBoundSetup
variable {G Γ : Type*} [MeasurableSpace G]
def bnd (D : G → ℝ) (a b : ℝ) : Set G := {g | a ≤ D g ∧ D g < b}
structure Setup (ν : Measure G) (D : G → ℝ) (H : G → ℂ) (T : ℝ → G → G) (r : Γ → G → G) (c C : ℝ) : Prop where
  mD : Measurable D
  mH : Measurable H
  pos : ∀ g, 0 < D g
  DT : ∀ t g, D (T t g) = Real.exp (c * t) * D g
  HT : ∀ t g, H (T t g) = H g
  Dr : ∀ γ g, D (r γ g) = D g
  Hr : ∀ γ g, H (r γ g) = H g
  bdd : ∀ g, ‖H g‖ ≤ C
  nonneg : 0 ≤ C
  cpos : 0 < c
  shift : ∀ (t : ℝ) (Φ : G → ℂ), Measurable Φ → (∀ γ g, Φ (r γ g) = Φ g) → Integrable Φ ν →
    ∫ g, Φ (T t g) ∂ν = ∫ g, Φ g ∂ν
  int : ∀ ε : ℝ, 0 < ε → Integrable (fun g => min (D g) (D g)⁻¹ ^ ε) ν
  band : ν (bnd D 1 (Real.exp c)) < ⊤
variable {ν : Measure G} {D : G → ℝ} {H : G → ℂ} {T : ℝ → G → G} {r : Γ → G → G} {c C : ℝ}
namespace Setup
variable (S : Setup ν D H T r c C)
include S
end Setup
end HeightBoundSetup
end PositivityTheory.AdelicQuotientData
end



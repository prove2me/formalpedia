-- Prove2me | Definitions.hex_30.hex_64.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviCommuteUnipotentBoundary
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviCommuteUnipotentBoundary
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-30T15:54:17.384687+00:00
-- url     : https://prove2.me/theorems/3064eb08-7da7-5f6a-a674-001d5e05b3dd
-- title:
--   Levi Commute Unipotent Boundary
-- statement:
--   Definitions and structural lemmas for Levi Commute Unipotent Boundary, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviCommuteUnipotentBoundary.lean

import Mathlib
import Definitions.hex_b9.hex_7e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_InjectiveDecompositionAction
import Definitions.hex_cc.hex_c2.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_FarRegularity_LKTExists
import Definitions.hex_1a.hex_f8.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_CreationOperators_DifferentialBoundedSupport
import Definitions.hex_92.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwLMulSelf
import Definitions.hex_e1.hex_0f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_CanonicalAnticommutationRelationsConsequence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.LvChain
open CompanionTheory.D.LK (Pos)
open Formalism.REAL (GlRel)
open scoped InnerProductSpace
noncomputable section
namespace GlobalTheory.CompanionTheory.LvComm
section RingId
variable {R : Type} [Ring R]
variable [Algebra ℂ R]
end RingId
variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
abbrev tau (lev : Fin n → ℕ) (a b : Fin n) : Prop := a < b ∧ lev a < lev b
def cT (lev : Fin n → ℕ) (s : Bool) (a b : Fin n) : Module.End ℂ (Cq n V) :=
  if h : tau lev a b then annL (s, ⟨(a, b), h.1⟩) else 0
def dT (lev : Fin n → ℕ) (s : Bool) (a b : Fin n) : Module.End ℂ (Cq n V) :=
  if h : tau lev a b then creL (s, ⟨(a, b), h.1⟩) else 0
def cE (lev : Fin n → ℕ) (σ : ℂ) (a b : Fin n) : Module.End ℂ (Cq n V) :=
  cT lev false a b + σ • cT lev true a b
def dE (lev : Fin n → ℕ) (σ : ℂ) (a b : Fin n) : Module.End ℂ (Cq n V) :=
  (1 / 2 : ℂ) • (dT lev false a b + σ • dT lev true a b)
abbrev LT (E : Fin n → Fin n → Module.End ℂ V) (a b : Fin n) : Module.End ℂ (Cq n V) := liftL n (E a b)
def Dd (lev : Fin n → ℕ) (σ : ℂ) (E : Fin n → Fin n → Module.End ℂ V) : Module.End ℂ (Cq n V) :=
  (∑ a, ∑ b, LT E a b * cE lev σ a b) + ∑ a, ∑ b, ∑ e, dE lev σ a e * cE lev σ b e * cE lev σ a b
def Aa (lev : Fin n → ℕ) (σ : ℂ) (E : Fin n → Fin n → Module.End ℂ V) (p q : Fin n) : Module.End ℂ (Cq n V) :=
  LT E p q + (∑ r, dE lev σ p r * cE lev σ q r - ∑ r, dE lev σ r q * cE lev σ r p)
variable {lev : Fin n → ℕ}
end GlobalTheory.CompanionTheory.LvComm



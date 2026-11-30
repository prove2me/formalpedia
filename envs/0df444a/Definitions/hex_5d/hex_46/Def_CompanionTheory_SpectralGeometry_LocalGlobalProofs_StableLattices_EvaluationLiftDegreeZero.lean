-- Prove2me | Definitions.hex_5d.hex_46.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_EvaluationLiftDegreeZero
-- name    : CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_EvaluationLiftDegreeZero
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-30T15:52:42.823102+00:00
-- url     : https://prove2.me/theorems/5d46ba02-2d95-54af-81e0-c195132c6c84
-- title:
--   Evaluation Lift Degree Zero
-- statement:
--   Definitions and structural lemmas for Evaluation Lift Degree Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/EvaluationLiftDegreeZero.lean

import Mathlib
import Definitions.hex_cc.hex_c2.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_FarRegularity_LKTExists
import Definitions.hex_20.hex_1f.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_LowKTypeMultiplicityOneUnconditional
import Definitions.hex_60.hex_7b.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_CreationOperators_DifferentialCommutesWeightOperator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
namespace GlobalTheory.CompanionTheory.GenCOUP
open CompanionTheory.RgExh.U CompanionTheory.D.LK CompanionTheory.D.LK.Car
open Formalism.REAL (GlRel)
open CompanionTheory.D.DSIC (KRel)
variable {n : ℕ} {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
section Acyc
variable {Z : Type} [AddCommGroup Z] [Module ℂ Z]
end Acyc
section Car
variable {R : Type} [Ring R] [Algebra ℂ R] {ι : Type} [Fintype ι] [DecidableEq ι]
end Car
section Car2
variable {R : Type} [Ring R] [Algebra ℂ R] {ι : Type} [Fintype ι] [DecidableEq ι]
end Car2
section Spec
def uI (lev : Fin n → ℕ) (i : Pos n) : ℂ := if inU lev i then 1 else 0
def cU (lev : Fin n → ℕ) (p q : Fin n) (i k : Pos n) : ℂ := if inU lev i then adC p q i k else 0
def tU (lev : Fin n → ℕ) (i j k : Pos n) : ℂ :=
  if inU lev i ∧ inU lev j ∧ i.1.2 = j.1.1 ∧ k.1.1 = i.1.1 ∧ k.1.2 = j.1.2 then 1 else 0
end Spec
section Ops
def AU (V : Type) [AddCommGroup V] [Module ℂ V] (lev : Fin n → ℕ) (p q : Fin n) : Module.End ℂ (Cn n V) :=
  ∑ i : Pos n, ∑ k : Pos n, cU lev p q i k • (cre k * ann i)
def TU (V : Type) [AddCommGroup V] [Module ℂ V] (lev : Fin n → ℕ) : Module.End ℂ (Cn n V) :=
  ∑ i : Pos n, ∑ j : Pos n, ∑ k : Pos n, tU lev i j k • (cre k * ann j * ann i)
def LU (lev : Fin n → ℕ) (E : Fin n → Fin n → Module.End ℂ V) : Module.End ℂ (Cn n V) :=
  ∑ i : Pos n, uI lev i • ((lift n (E i.1.1 i.1.2) : Module.End ℂ (Cn n V)) * ann i)
end Ops
end GlobalTheory.CompanionTheory.GenCOUP



-- Prove2me | Definitions.hex_96.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothAdmissibleUnitaryMemSupIsotypicParts
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothAdmissibleUnitaryMemSupIsotypicParts
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T23:15:12.665043+00:00
-- url     : https://prove2.me/theorems/96b81e2f-702f-5e75-9ade-62eaa451be09
-- title:
--   Smooth Admissible Unitary Mem Sup Isotypic Parts
-- statement:
--   Definitions and structural lemmas for Smooth Admissible Unitary Mem Sup Isotypic Parts, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SmoothAdmissibleUnitaryMemSupIsotypicParts.lean

import Mathlib
import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StableIffCarrierEq
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_CoeSelfDualLatticeInFrameCoordinatesEq
import Definitions.hex_3c.hex_20.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsFiniteClass
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3
noncomputable section
namespace GlobalTheory.SpanIsot
section Abs
variable {G : Type} [Group G] {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
def Stab (ρ : G →* Module.End ℂ V) (W : Submodule ℂ V) : Prop := ∀ g, ∀ v ∈ W, ρ g v ∈ W
def IrrSub (ρ : G →* Module.End ℂ V) (W : Submodule ℂ V) : Prop :=
  W ≠ ⊥ ∧ Stab ρ W ∧ ∀ W' ≤ W, Stab ρ W' → W' = ⊥ ∨ W' = W
variable (ρ : G →* Module.End ℂ V) (hunit : ∀ g x y, inner ℂ (ρ g x) (ρ g y) = inner ℂ x y)
variable (K : Subgroup G) (F : Submodule ℂ V) [FiniteDimensional ℂ F]
  (hF : ∀ v, v ∈ F ↔ ∀ k ∈ K, ρ k v = v)
  (horb : ∀ y, ((fun k : G => ρ k y) '' (K : Set G)).Finite)
end Abs
end GlobalTheory.SpanIsot
namespace GlobalTheory.SpanIsot
open Formalism.L2.NG Formalism.AUTREP Formalism.IndefR.principalLevelFrame
end GlobalTheory.SpanIsot
namespace GlobalTheory.SpanIsot
open Formalism.L2.NG Formalism.AUTREP Formalism.IndefR.principalLevelFrame
end GlobalTheory.SpanIsot



-- Prove2me | Definitions.hex_44.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_FolnerAbs
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_FolnerAbs
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T06:10:46.775226+00:00
-- url     : https://prove2.me/theorems/44cd7881-b4e0-4528-8e41-43d7a1be1157
-- title:
--   Folner Abs
-- statement:
--   Definitions and structural lemmas for Folner Abs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/TraceIntegralEstimates/FolnerAbs.lean

import Mathlib
import Definitions.hex_cd.hex_79.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_EnergyAbs
import Definitions.hex_fb.hex_c0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HaarOn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Measure Filter Topology
open scoped ENNReal
namespace Formalism.L2.S.Pv.FolnerAbs
open Formalism.L2.SG.Pf.EnergyAbs
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
def subOf (S : Set G) (h1 : (1 : G) ∈ S) (hm : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) (hi : ∀ a ∈ S, a⁻¹ ∈ S) :
    Subgroup G where
  carrier := S
  mul_mem' := fun ha hb => hm _ ha _ hb
  one_mem' := h1
  inv_mem' := fun ha => hi _ ha
def LeftHaarSub (S : Set G) (μS : Measure G) : Prop :=
  IsClosed S ∧ (1 : G) ∈ S ∧ (∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) ∧ (∀ a ∈ S, a⁻¹ ∈ S) ∧
    SigmaFinite μS ∧ μS ≠ 0 ∧ μS Sᶜ = 0 ∧ (∀ s ∈ S, μS.map (fun x => s * x) = μS)
def cjB (b : G) (y : G) : G := b⁻¹ * y * b
end Formalism.L2.S.Pv.FolnerAbs



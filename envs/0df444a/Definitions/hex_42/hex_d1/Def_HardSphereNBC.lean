-- Prove2me | Definitions.hex_42.hex_d1.Def_HardSphereNBC
-- name    : HardSphereNBC
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T18:22:43.239135+00:00
-- url     : https://prove2.me/theorems/42d1b102-825d-5efa-a1d5-3dc2912883f7
-- title:
--   Hard Sphere NBC
-- statement:
--   Definitions and structural lemmas for Hard Sphere NBC, from ukiyois (ukiyois/hs-virial-nbc-identity; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Hard-sphere Mayer no-broken-circuit volume identity and 3D fork-packing bound development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereNBC.lean

import Definitions.hex_e8.hex_d4.Def_MayerNBC
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Sym.Sym2.Order
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Theorems.hex_25.hex_8d.Thm_HsVirial_coe_graphEdgeFinset
import Theorems.hex_9f.hex_47.Thm_HsVirial_graphicMatroid_ground
import Theorems.hex_b9.hex_41.Thm_HsVirial_hardSphereActive_mk
import Theorems.hex_a1.hex_9c.Thm_HsVirial_mem_cycleEdgeFinset
import Theorems.hex_b0.hex_86.Thm_HsVirial_mem_graphEdgeFinset
attribute [local simp] HsVirial.coe_graphEdgeFinset
attribute [local simp] HsVirial.graphicMatroid_ground
attribute [local simp] HsVirial.hardSphereActive_mk
attribute [local simp] HsVirial.mem_cycleEdgeFinset
attribute [local simp] HsVirial.mem_graphEdgeFinset


set_option autoImplicit true
namespace HsVirial
open Set
open Metric
open SimpleGraph
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
def hardSphereEdgeKey {k : Nat} (e : Sym2 (Fin k)) : Fin k ×ₗ Fin k :=
  toLex (e.inf, e.sup)
@[instance_reducible]
noncomputable def hardSphereEdgeLinearOrder (k : Nat) :
    LinearOrder (Sym2 (Fin k)) :=
  LinearOrder.lift' (hardSphereEdgeKey (k := k)) (by
    intro e f h
    apply Sym2.inf_eq_inf_and_sup_eq_sup.mp
    constructor
    · simpa [hardSphereEdgeKey] using
        congrArg (fun p : Fin k ×ₗ Fin k => (ofLex p).1) h
    · simpa [hardSphereEdgeKey] using
        congrArg (fun p : Fin k ×ₗ Fin k => (ofLex p).2) h)
noncomputable instance hardSphereEdgeOrder (k : Nat) :
    LinearOrder (Sym2 (Fin k)) := hardSphereEdgeLinearOrder k
abbrev HardSphereConfiguration (k d : Nat) :=
  Fin (k - 1) → HSPosition d
def hardSphereFreeIndex {k : Nat} [NeZero k]
    (i : Fin k) (hi : i ≠ 0) : Fin (k - 1) :=
  ⟨i.val - 1, by omega⟩
def hardSphereFreeParticleIndex {k : Nat}
    (i : Fin (k - 1)) : Fin k :=
  ⟨i.val + 1, by omega⟩
def hardSpherePosition {k d : Nat} [NeZero k]
    (r : HardSphereConfiguration k d) (i : Fin k) : HSPosition d :=
  if hi : i = 0 then 0 else r (hardSphereFreeIndex i hi)
def hardSphereActiveExact {k d : Nat} [NeZero k]
    (r : HardSphereConfiguration k d) : Sym2 (Fin k) → Bool :=
  Sym2.lift ⟨fun i j =>
    decide (‖hardSpherePosition r i - hardSpherePosition r j‖ < (1 : ℝ)), by
      intro i j
      change decide (‖hardSpherePosition r i - hardSpherePosition r j‖ < (1 : ℝ)) =
        decide (‖hardSpherePosition r j - hardSpherePosition r i‖ < (1 : ℝ))
      rw [norm_sub_rev]⟩
def hardSphereEdgeDistance {V : Type*} {d : Nat}
    (position : V → HSPosition d) (e : Sym2 V) : ℝ :=
  Sym2.lift ⟨fun i j => ‖position i - position j‖, by
    intro i j
    change ‖position i - position j‖ = ‖position j - position i‖
    rw [norm_sub_rev]⟩ e
def hardSphereOmega {k d : Nat} [NeZero k]
    (r : HardSphereConfiguration k d) : ℝ :=
  (mayerKernel (hardSphereActiveExact r) : ℝ)
def hardSphereBk {k d : Nat} [NeZero k] : ℝ :=
  (k.factorial : ℝ)⁻¹ *
    ∫ r : HardSphereConfiguration k d, hardSphereOmega r
def hardSphereNBCVolume {k d : Nat} [NeZero k]
    (T : Finset (Sym2 (Fin k))) : ℝ :=
  (volume : Measure (HardSphereConfiguration k d)).real
    (nbcRegion (V := Fin k)
      (hardSphereActiveExact (k := k) (d := d)) T)
end
end HsVirial



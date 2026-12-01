-- Prove2me | solution 1 for SixFlow.Tutte.dvd_ex
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T21:54:07.366142+00:00
-- url     : https://prove2.me/submissions/7c2c7fa8-d606-43ef-9f41-2c9fb2a419f5

module
public import Mathlib
public import Definitions.hex_37.hex_43.Def_ThreeFlowLib_SixFlowTutte

set_option autoImplicit true
@[expose] public section
public section
open Finset SimpleGraph
attribute [local instance low] Classical.propDecidable
open SixFlow
open SixFlow.Tutte
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
namespace SixFlow.Tutte
theorem _root_.solution {k : ℕ} {φ : G.Dart → ZMod k} {ψ : G.Dart → ℤ} (hψ : Good k φ ψ)
    (hc : ∀ v, ∑ d ∈ univ.filter (fun d : G.Dart ↦ d.fst = v), φ d = 0) (v : V) :
    (k : ℤ) ∣ ex ψ v := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ex, Int.cast_sum]
  simp only [hψ.2.1]
  exact hc v
end SixFlow.Tutte

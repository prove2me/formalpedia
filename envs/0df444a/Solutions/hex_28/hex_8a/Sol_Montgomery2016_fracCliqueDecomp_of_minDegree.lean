-- Prove2me | solution 1 for Montgomery2016.fracCliqueDecomp_of_minDegree
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:58:50.125796+00:00
-- url     : https://prove2.me/submissions/ba14957f-084b-4325-85cb-22735577a0ca

module
public import Mathlib
public import Definitions.hex_1a.hex_48.Def_Montgomery_BlowUp
public import Definitions.hex_4a.hex_d2.Def_MontgomerySolution
public import Theorems.hex_a1.hex_75.Thm_Montgomery2016_isFracCliqueDecomp_of_load
public import Theorems.hex_36.hex_d4.Thm_Montgomery_exists_fracDecomp_of_minDegree


set_option autoImplicit true
@[expose] public section
public section
open Montgomery2016
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]
namespace Montgomery2016
theorem _root_.solution (r : ℕ) (hr : 3 ≤ r) (G : SimpleGraph V)
    [DecidableRel G.Adj]
    (hdeg : ∀ v, (1 - 1 / (10 ^ 6 * (r : ℝ) ^ 3)) * Fintype.card V ≤ G.degree v) :
    ∃ w, IsFracCliqueDecomp G r w := by
  obtain ⟨w, h0, h1⟩ := Montgomery.exists_fracDecomp_of_minDegree hr G hdeg
  exact ⟨w, isFracCliqueDecomp_of_load h0 h1⟩
end Montgomery2016

-- Prove2me | Definitions.hex_6e.hex_2d.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_LiftChartIdeal
-- name    : ReciprocityTheory_AnalyticForms_RegularLocalRings_LiftChartIdeal
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T07:57:30.698521+00:00
-- url     : https://prove2.me/theorems/6e2d2d54-ce64-4539-88c3-4a3d0152907d
-- title:
--   Lift Chart Ideal
-- statement:
--   Definitions and structural lemmas for Lift Chart Ideal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/RegularLocalRings/LiftChartIdeal.lean

import Definitions.hex_21.hex_a0.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ProjBCompl
import Definitions.hex_6d.hex_4f.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_EvalValChartCoord
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace ReciprocityTheory.AnForm.R
open MvPolynomial AlgebraicGeometry CategoryTheory
noncomputable section
variable {K : Type} [Fintype K] [Nonempty K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {P D : Ideal (MvPolynomial (Σ k, ι k) ℂ)} {hP : IsMultiHomogIdeal P}
namespace WData
variable (w : WData P D hP)
abbrev Idx : Type := Σ p : ((k : K) → ι k), Fin (w.m p)
def M : Type := {x : w.W // IsClosed ({x} : Set w.W)}
def src (c : w.Idx) : Set w.M := {x | x.1 ∈ (w.pres c.1 c.2).V}
open Classical in

def coord (c : w.Idx) (x : w.M) : Fin (w.pres c.1 c.2).n → ℂ :=
  if h : x.1 ∈ (w.pres c.1 c.2).V then (w.pres c.1 c.2).coord x.1 h else 0
instance topology : TopologicalSpace w.M :=
  TopologicalSpace.generateFrom
    {S | ∃ (c : w.Idx) (O : Set (Fin (w.pres c.1 c.2).n → ℂ)), IsOpen O ∧ S = w.src c ∩ w.coord c ⁻¹' O}
open Classical in

def lift (c : w.Idx) (q : Σ k, ι k) : MvPolynomial (Fin (w.pres c.1 c.2).n) ℂ :=
  if q.2 = c.1 q.1 then 1 else X (w.yq c.1 c.2 q)
theorem pi_mem (c : w.Idx) (x : w.M) (hx : x ∈ w.src c) : w.π.base x.1 ∈ (chartOpen hP c.1).1 :=
  w.le_pres c.1 c.2 hx
end WData
end
end ReciprocityTheory.AnForm.R



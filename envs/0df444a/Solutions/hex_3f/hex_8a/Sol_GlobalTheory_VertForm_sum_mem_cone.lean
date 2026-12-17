-- Prove2me | solution 1 for GlobalTheory.VertForm.sum_mem_cone
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T07:46:50.350589+00:00
-- url     : https://prove2.me/submissions/9354542f-509a-4b93-a3cd-9af1b71cf3b8

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_a7.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemConeOfMem
import Theorems.hex_34.hex_e2.Thm_GlobalTheory_VertForm_zero_mem_cone
import Theorems.hex_69.hex_d5.Thm_GlobalTheory_VertForm_add_mem_cone

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ArInt GlobalTheory.ProjVar GlobalTheory.Mean4O
open scoped NNReal
open GlobalTheory GlobalTheory.VertForm
universe u
variable {E : Type u} [AddCommGroup E] [Module ℝ E] {D : ℕ}
variable {num : Form E D} {G : Set E}
namespace GlobalTheory.VertForm
theorem _root_.solution {ι : Type*} (s : Finset ι) {x : ι → E} (h : ∀ i ∈ s, x i ∈ cone num G) :
    ∑ i ∈ s, x i ∈ cone num G :=
  Finset.sum_induction x (· ∈ cone num G) (fun _ _ => add_mem_cone) zero_mem_cone h
end GlobalTheory.VertForm

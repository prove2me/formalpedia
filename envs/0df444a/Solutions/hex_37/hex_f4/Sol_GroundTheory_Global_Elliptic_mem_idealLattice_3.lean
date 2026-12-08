-- Prove2me | solution 3 for GroundTheory.Global.Elliptic.mem_idealLattice
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:16:29.978494+00:00
-- url     : https://prove2.me/submissions/95bd30aa-8864-44ef-91de-e952d3fc883b

import Mathlib
import Definitions.hex_56.hex_dc.Def_GroundTheory_GlobalFields_ComplexMultiplication_ClassGroupActionIso
import Definitions.hex_b4.hex_8a.Def_GroundTheory_GlobalFields_ComplexMultiplication_ClassGroupActionLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module
open scoped nonZeroDivisors
noncomputable section
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic
variable {K : Type*} [Field K] [NumberField K] (σ : K →+* ℂ)
theorem solution {I : FractionalIdeal (𝓞 K)⁰ K} {z : ℂ} :
    z ∈ idealLattice σ I ↔ ∃ x ∈ I, σ x = z := by
  try intros
  first
  | rfl
  | trivial
  | assumption
  | tauto
  | decide
  | simp
  | simp_all
  | omega
  | linarith
  | nlinarith
  | norm_num
  | positivity
  | fun_prop
  | grind
  | aesop
  | (try unfold idealLattice; first | simp_all | omega | linarith | positivity | fun_prop | grind | aesop)

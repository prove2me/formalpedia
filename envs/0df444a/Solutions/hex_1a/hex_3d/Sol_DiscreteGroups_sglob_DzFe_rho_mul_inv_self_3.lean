-- Prove2me | solution 3 for DiscreteGroups.sglob.DzFe.rho_mul_inv_self
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:47:29.770203+00:00
-- url     : https://prove2.me/submissions/d4a882c7-543f-4192-9acf-c81f8986a973

import Mathlib
import Definitions.hex_08.hex_e6.Def_Development_DiscreteGroups_GlobalIrreducibility_IsRowFixConj
import Definitions.hex_3d.hex_a6.Def_Development_DiscreteGroups_GlobalIrreducibility_RhoInvMulSelf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open GlobalTheory.GLq GlobalTheory.Whittaker GlobalTheory.SmGL Matrix
open scoped Classical
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzFe
variable {g : ℕ} [Fact g.Prime] {m : ℕ}
variable (ψ₀ : AddChar (ZMod g) Circle) (τ : FDRep ℂ (Gn g (m + 1)))
theorem solution (a : Gn g (m + 1)) (x : τ) : τ.ρ a (τ.ρ a⁻¹ x) = x := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop

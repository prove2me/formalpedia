-- Prove2me | Definitions.hex_95.hex_54.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_Rigid0
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_Rigid0
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T13:10:32.927227+00:00
-- url     : https://prove2.me/theorems/9554fe5a-caa9-5fb3-9d53-db6f88e818ca
-- title:
--   Rigid0
-- statement:
--   Definitions and structural lemmas for Rigid0, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeGroups/Rigid0.lean

import Definitions.hex_55.hex_cd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_ConjStable
import Definitions.hex_de.hex_d9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_DirichletPrimeToLPartMulLPowerPart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace UpperTheory.V.U3
open Matrix IsLocalRing UpperTheory.V.Alg UpperTheory.V.HV
def vl (l : ℕ) [Fact l.Prime] (x : PadicAlgCl l) : ℝ := -Real.logb l ‖x‖
variable {l : ℕ} [Fact l.Prime] {c : Coef l} {Γ R : Type} [Group Γ] [CommRing R] [Algebra c.O R]
abbrev toBar (x : R →ₐ[c.O] c.O) : R →ₐ[c.O] PadicAlgCl l := (Algebra.ofId c.O (PadicAlgCl l)).comp x
structure PtHyp [IsLocalRing R] (η : Γ →* ℤˣ) (r : Γ →* GG 3 R) (x₀ : R →ₐ[c.O] c.O) : Prop where
  fixed : ∀ f : R →ₐ[c.O] PadicAlgCl l, IsLocPt f → Upper η (push f r) → Lower η (push f r) →
    push f r = push (toBar x₀) r
  rigid0 : ∀ j : ℤ, j ≤ 0 → RigidWt j r (toBar x₀)
  rigid : ∀ f : R →ₐ[c.O] PadicAlgCl l, TwoPt η r f → Rigid r f
end UpperTheory.V.U3



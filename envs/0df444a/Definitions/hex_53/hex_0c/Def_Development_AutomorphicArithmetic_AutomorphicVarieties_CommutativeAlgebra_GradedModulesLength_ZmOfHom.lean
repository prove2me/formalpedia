-- Prove2me | Definitions.hex_53.hex_0c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_GradedModulesLength_ZmOfHom
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_GradedModulesLength_ZmOfHom
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T14:48:47.669474+00:00
-- url     : https://prove2.me/theorems/530cd2a7-3a8d-5ffd-9045-2f2b9399696f
-- title:
--   Zm Of Hom
-- statement:
--   Definitions and structural lemmas for Zm Of Hom, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebra/GradedModulesLength/ZmOfHom.lean

import Definitions.hex_dc.hex_72.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_GradedModulesLength_ToDegInjective
import Definitions.hex_fb.hex_ed.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_GradedModulesLength_ExistsSecNotMem
import Definitions.hex_25.hex_1a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_GradedModulesLength_NsPoint
import Definitions.hex_c4.hex_a2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_GradedModulesLength_FtHolds
import Definitions.hex_79.hex_ac.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_GradedModulesLength_OzTwoMulEqPow
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_d1.hex_fd.Thm_UpperTheory_V_Alg_M_mem_oz
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom
attribute [local simp] UpperTheory.V.Alg.M.mem_oz


set_option autoImplicit false
open IsLocalRing Filter Formalism.MainNotions.V.Pf.V2.Calc UpperTheory.V.Alg UpperTheory.V.Alg.M
namespace UpperTheory.V.Alg.M
section Abs
variable {O A R : Type} [CommRing O] [CommRing A] [Algebra O A] [CommRing R]
def zmJ (ι : ℕ → A →+ R) (p : Ideal R) : Ideal A where
  carrier := {a | ∀ h n, ι n (h * a) ∈ p}
  add_mem' {a b} ha hb h n := by rw [mul_add, map_add]; exact add_mem (ha h n) (hb h n)
  zero_mem' h n := by simp
  smul_mem' c a ha h n := by rw [smul_eq_mul, ← mul_assoc]; exact ha _ n
variable (𝒜 : ℤ → Submodule O A) [GradedAlgebra 𝒜] (ι : ℕ → A →+ R) (p : Ideal R)
end Abs
end UpperTheory.V.Alg.M



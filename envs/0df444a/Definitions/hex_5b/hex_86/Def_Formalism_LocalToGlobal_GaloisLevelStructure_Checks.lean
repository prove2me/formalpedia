-- Prove2me | Definitions.hex_5b.hex_86.Def_Formalism_LocalToGlobal_GaloisLevelStructure_Checks
-- name    : Formalism_LocalToGlobal_GaloisLevelStructure_Checks
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T13:39:38.508682+00:00
-- url     : https://prove2.me/theorems/5b8614c6-9f94-59df-ba96-795df80677c6
-- title:
--   Checks
-- statement:
--   Definitions and structural lemmas for Checks, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GaloisLevelStructure/Checks.lean

import Definitions.hex_b9.hex_7f.Def_Formalism_LocalToGlobal_GaloisLevelStructure_TiedHecke
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions ReciprocityTheory.Aut Formalism.AUTREP
namespace Formalism.L2
def MtReal.transfer {D : D7} {μ μ' : D.what₂.Tup} {j j' : ℕ} (m : MtReal D μ j)
    (φ : D.what₂.Mt μ' j' ≃ₗ[ℂ] D.what₂.Mt μ j) : MtReal D μ' j' where
  wt := m.wt
  J := m.J
  χ := m.χ
  J_open := m.J_open
  real := m.real.comp φ.toLinearMap
  real_inj := m.real_inj.comp φ.injective
  real_range := by
    rw [LinearMap.range_comp, LinearEquiv.range, Submodule.map_top, m.real_range]
namespace NG
open NumberField ReciprocityTheory.Aut Formalism.AUTREP
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
  {W W' W'' : Type} [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W'] [AddCommGroup W''] [Module ℂ W'']
end NG
end Formalism.L2



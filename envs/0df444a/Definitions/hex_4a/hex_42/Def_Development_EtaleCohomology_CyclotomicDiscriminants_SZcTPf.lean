-- Prove2me | Definitions.hex_4a.hex_42.Def_Development_EtaleCohomology_CyclotomicDiscriminants_SZcTPf
-- name    : Development_EtaleCohomology_CyclotomicDiscriminants_SZcTPf
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T15:30:28.437381+00:00
-- url     : https://prove2.me/theorems/4a42ddc2-cf28-5af6-89dc-2863681d5746
-- title:
--   SZc TPf
-- statement:
--   Definitions and structural lemmas for SZc TPf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CyclotomicDiscriminants/SZcTPf.lean

import Definitions.hex_e1.hex_f1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_LemmaKOfSteps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace LateralTheory.Q.SZcT
open UpperTheory.V.ZK
def wd {q : ℕ} (e : ℕ) (j : Fin (e + 1) → ZMod q) : Fin (2 * e + 1 + 1) → Cq q :=
  fun i => if (i : ℕ) % 2 = 0 then Multiplicative.ofAdd (j ⟨i / 2, by omega⟩) else Multiplicative.ofAdd 1
def sh (q e a : ℕ) : Fin (e + 1) → ZMod q := fun k => if (k : ℕ) = a then 1 else if (k : ℕ) = a + 1 then -1 else 0
end LateralTheory.Q.SZcT
end



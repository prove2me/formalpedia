-- Prove2me | Definitions.hex_c0.hex_68.Def_Development_EtaleCohomology_TateTwists_LeafWaPf
-- name    : Development_EtaleCohomology_TateTwists_LeafWaPf
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T20:24:11.786722+00:00
-- url     : https://prove2.me/theorems/c068dc7c-b8a2-5c06-840d-af796aec8d18
-- title:
--   Leaf Wa Pf
-- statement:
--   Definitions and structural lemmas for Leaf Wa Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/LeafWaPf.lean

import Definitions.hex_67.hex_e6.Def_Development_EtaleCohomology_TateTwists_EtalePrismAlexanderWhitneyHomotopyOfRelations
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory GlobalTheory.EtC
namespace LateralTheory.EtaleFoundations.SteenPf.WaPf
def swap {N : ℕ} (z : Pr N) : Pr N := ⟨z.2.1, z.1, z.2.2.2, z.2.2.1⟩
noncomputable def tau (N : ℕ) : (Pr N →₀ ℤ) →ₗ[ℤ] (Pr N →₀ ℤ) :=
  Finsupp.linearCombination ℤ fun z => Finsupp.single (swap z) ((-1 : ℤ) ^ (z.1 * z.2.1))
end LateralTheory.EtaleFoundations.SteenPf.WaPf



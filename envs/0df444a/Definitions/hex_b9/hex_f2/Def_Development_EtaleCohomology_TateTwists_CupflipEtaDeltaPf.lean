-- Prove2me | Definitions.hex_b9.hex_f2.Def_Development_EtaleCohomology_TateTwists_CupflipEtaDeltaPf
-- name    : Development_EtaleCohomology_TateTwists_CupflipEtaDeltaPf
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T19:47:48.049938+00:00
-- url     : https://prove2.me/theorems/b9f29abd-09d0-49bc-8c64-a40d49f80a68
-- title:
--   Cupflip Eta Delta Pf
-- statement:
--   Definitions and structural lemmas for Cupflip Eta Delta Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/CupflipEtaDeltaPf.lean

import Definitions.hex_4d.hex_af.Def_Development_EtaleCohomology_TateTwists_CupflipHomotopyPf
import Definitions.hex_4d.hex_57.Def_Development_EtaleCohomology_TateTwists_EtaleAlexanderWhitneyCupLeibnizOfPairing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory.KummerTheory.AW LateralTheory.EtaleFoundations.AWLeib
namespace LateralTheory.EtaleFoundations.EtaDelta
variable {R : Type} [CommRing R]
section
variable {I J K : Cx R} (μ : Pair I J K) {E : Spc} {n m k : ℤ} (hk : n + m = k)
  (α : Cochain ((chains R).obj E) I n) (β : Cochain ((chains R).obj E) J m)
end
section
variable {I J K : Cx R} (μ : Pair I J K) {E : Spc} {n m k : ℤ} (hk : n + m = k)
  (α : Cocycle ((chains R).obj E) I n) (β : Cocycle ((chains R).obj E) J m)
end
end LateralTheory.EtaleFoundations.EtaDelta



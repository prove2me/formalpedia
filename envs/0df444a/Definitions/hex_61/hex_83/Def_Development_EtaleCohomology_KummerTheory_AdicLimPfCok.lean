-- Prove2me | Definitions.hex_61.hex_83.Def_Development_EtaleCohomology_KummerTheory_AdicLimPfCok
-- name    : Development_EtaleCohomology_KummerTheory_AdicLimPfCok
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T01:13:28.56118+00:00
-- url     : https://prove2.me/theorems/618324d6-96a1-5e36-a907-a17b6ea227c2
-- title:
--   Adic Lim Pf Cok
-- statement:
--   Definitions and structural lemmas for Adic Lim Pf Cok, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/AdicLimPfCok.lean

import Definitions.hex_0b.hex_7f.Def_Development_EtaleCohomology_KummerTheory_AdicLimPfKer
import Theorems.hex_7d.hex_59.Thm_LateralTheory_KummerTheory_KerPf_ker

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
namespace LateralTheory.KummerTheory.CokPf
variable (l : ℕ) [Fact l.Prime]
def T (E : Spc) (n i : ℤ) (k : ℕ) : Submodule ℤ_[l] (Hl l E n i) :=
  LinearMap.ker (((l : ℤ_[l]) ^ k) • (LinearMap.id : Hl l E n i →ₗ[ℤ_[l]] Hl l E n i))
end LateralTheory.KummerTheory.CokPf
namespace LateralTheory.KummerTheory
end LateralTheory.KummerTheory



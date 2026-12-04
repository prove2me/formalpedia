-- Prove2me | Definitions.hex_40.hex_e8.Def_Formalism_LocalToGlobal_Columns_TiedTilA
-- name    : Formalism_LocalToGlobal_Columns_TiedTilA
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T10:12:56.000775+00:00
-- url     : https://prove2.me/theorems/40e852a7-1781-5e11-97db-b4e7c9863f40
-- title:
--   Tied Til A
-- statement:
--   Definitions and structural lemmas for Tied Til A, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedTilA.lean

import Definitions.hex_63.hex_5a.Def_Formalism_LocalToGlobal_Columns_RecLevelCls
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG
section Pad
variable {R : Type} [CommRing R] {n : ℕ}
end Pad
section Ad
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
def padA (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (n : ℕ) :
    GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F) →* GL (Fin (n + 1)) (E ⊗[F] Formalism.L2.Herm.Af F) :=
  Units.map (padM (E ⊗[F] Formalism.L2.Herm.Af F) n)
variable {n : ℕ} [NeZero n] (ST SG : Finset (Pl E))
end Ad
end Formalism.L2.Col



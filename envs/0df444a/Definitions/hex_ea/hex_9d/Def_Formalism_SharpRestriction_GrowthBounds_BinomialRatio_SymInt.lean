-- Prove2me | Definitions.hex_ea.hex_9d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SymInt
-- name    : Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SymInt
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T11:51:38.769052+00:00
-- url     : https://prove2.me/theorems/ea9d5c59-f1f2-57ed-8243-4137611277b1
-- title:
--   Sym Int
-- statement:
--   Definitions and structural lemmas for Sym Int, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/SymInt.lean

import Definitions.hex_c3.hex_98.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_MapFloorMono
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial
abbrev IntAlg (O : Type) [CommRing O] [IsDomain O] (σ : Type*) : Subalgebra O (MvPolynomial σ (KK O)) :=
  (MvPolynomial.mapAlgHom (Algebra.ofId O (KK O)) : MvPolynomial σ O →ₐ[O] MvPolynomial σ (KK O)).range
end Formalism.MainNotions.ColumnSystems.Pf



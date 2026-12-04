-- Prove2me | Definitions.hex_08.hex_97.Def_GroundTheory_GlobalFields_NormResidueSymbol_Cyclotomic
-- name    : GroundTheory_GlobalFields_NormResidueSymbol_Cyclotomic
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T08:14:27.496568+00:00
-- url     : https://prove2.me/theorems/0897fc50-f99f-5af9-9082-4de522adbdae
-- title:
--   Cyclotomic
-- statement:
--   Definitions and structural lemmas for Cyclotomic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/Cyclotomic.lean

import Mathlib
import Definitions.hex_23.hex_d9.Def_GroundTheory_GlobalFields_NormResidueSymbol_CyclotomicImage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
namespace GroundTheory.Global
open NumberField IntermediateField IdeleGroup
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
namespace CyclotomicSymbol
open FiniteSubfield RationalSymbol _root_.GroundTheory.Global.Cyclotomic
variable (K L : FiniteSubfield) [Fact (K ≤ L)]
  [(L.1.fixingSubgroup.subgroupOf K.1.fixingSubgroup).Normal]
instance isGalois_of_fact : IsGalois K.1 L.1 :=
  isGalois_of_normal
variable [IsMulCommutative (L.1 ≃ₐ[K.1] L.1)]
end CyclotomicSymbol
end
end GroundTheory.Global



-- Prove2me | Definitions.hex_e8.hex_9a.Def_HeightConjecture_Arithmetic_AbelianHeights_AbelianVariety_instNonemptyCarrierCarrierCommRingCatToSchemeTopOpensLeftSchemeToOver
-- name    : HeightConjecture_Arithmetic_AbelianHeights_AbelianVariety_instNonemptyCarrierCarrierCommRingCatToSchemeTopOpensLeftSchemeToOver
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:45:42.151488+00:00
-- url     : https://prove2.me/theorems/e89a1b17-bc08-5a5f-8ab9-ccfa034ca218
-- title:
--   Top open set of abelian variety is nonempty
-- statement:
--   Instance showing the whole-space open subset of the underlying scheme of an abelian variety is nonempty.
-- source:
--   alpo.ge/statements_only, HeightConjecture.lean:99

import Mathlib
import Definitions.hex_e8.hex_1c.Def_HeightConjecture_Arithmetic_AbelianHeights_AbelianVariety_instIsIntegralLeftSchemeToOver

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace HeightConjecture
noncomputable section
namespace Arithmetic.AbelianHeights
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain Module
namespace AbelianVariety
variable {F : Type} [Field F]

instance (A : AbelianVariety F) : Nonempty (⊤ : A.toOver.left.Opens) :=
  ⟨⟨(inferInstance : Nonempty A.toOver.left).some, trivial⟩⟩



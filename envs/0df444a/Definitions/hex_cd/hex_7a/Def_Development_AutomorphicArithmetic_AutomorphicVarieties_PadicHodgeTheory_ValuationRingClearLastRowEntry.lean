-- Prove2me | Definitions.hex_cd.hex_7a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_ValuationRingClearLastRowEntry
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_ValuationRingClearLastRowEntry
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T09:32:39.141643+00:00
-- url     : https://prove2.me/theorems/cd7a02a5-5368-567c-a62c-66a5f49bc75e
-- title:
--   Valuation Ring Clear Last Row Entry
-- statement:
--   Definitions and structural lemmas for Valuation Ring Clear Last Row Entry, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/ValuationRingClearLastRowEntry.lean

import Definitions.hex_28.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IsInertiaInfiniteCyclotomic
import Definitions.hex_33.hex_35.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_KisinCrTrivial
import Definitions.hex_cd.hex_2b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_CommutingUpperTriangularDistinct
import Definitions.hex_92.hex_a5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_RtBasic
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal Module UpperTheory.V.Loc UpperTheory.V.U3 UpperTheory.V.Alg UpperTheory.V.Published IsLocalRing Polynomial
namespace UpperTheory.V.Loc
def TriangularForm {ι A C : Type} [CommRing A] [CommRing C] (M : ι → Matrix (Fin 3) (Fin 3) A) (d : ι → Fin 3 → A)
    (S T : Set ι) (φ : A →+* C) (h : GL (Fin 3) C) : Prop :=
  (∀ g ∈ S, ∀ a b, b < a →
    (((h⁻¹ : GL (Fin 3) C) : Matrix (Fin 3) (Fin 3) C) * (M g).map φ * (h : Matrix (Fin 3) (Fin 3) C)) a b = 0) ∧
  ∀ g ∈ T, ∀ a,
    (((h⁻¹ : GL (Fin 3) C) : Matrix (Fin 3) (Fin 3) C) * (M g).map φ * (h : Matrix (Fin 3) (Fin 3) C)) a a = φ (d g a)
section
variable {ι A C C' : Type} [CommRing A] [CommRing C] [CommRing C'] {M : ι → Matrix (Fin 3) (Fin 3) A}
  {d : ι → Fin 3 → A} {S T : Set ι}
end
end UpperTheory.V.Loc



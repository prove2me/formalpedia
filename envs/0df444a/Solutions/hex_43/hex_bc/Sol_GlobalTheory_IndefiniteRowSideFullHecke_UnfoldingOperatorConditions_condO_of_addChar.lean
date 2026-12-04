-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.UnfoldingOperatorConditions.condO_of_addChar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T05:57:33.529482+00:00
-- url     : https://prove2.me/submissions/fe04e338-d94e-43b4-a997-84dbd0ef4b95

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_f0.hex_06.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_UnfoldingOperatorConditions

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.UnfoldingOperatorConditions
open Formalism.L2.Col Formalism.L2.Col.Loc
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.IndefiniteRowSideFullHecke.UnfoldingOperatorConditions
theorem _root_.solution {K : Type} [Field K] (P : HeightOneSpectrum (𝓞 E)) (ψ : AddChar E K)
    (h1 : ∀ x, IntAt P x → ψ x = 1) (h2 : ψ ((qOf P : E)⁻¹) ≠ 1) (D : ℕ) : CondO P ψ D :=
  ⟨fun x y _ _ => ψ.map_add_eq_mul x y, h1, h2⟩
end GlobalTheory.IndefiniteRowSideFullHecke.UnfoldingOperatorConditions

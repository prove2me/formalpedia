-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DomUnitary.domU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T01:56:09.562822+00:00
-- url     : https://prove2.me/submissions/a0d2533c-cc99-45f9-9856-bb319f083993

import Mathlib
import Definitions.hex_42.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DominantElementsGlValued
import Definitions.hex_c8.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DominantUnipotentContraction
import Theorems.hex_f4.hex_39.Thm_GlobalTheory_CompanionTheory_DomUnitary_dom_core
import Theorems.hex_b5.hex_8a.Thm_GlobalTheory_CompanionTheory_DomUnitary_strict_core
import Theorems.hex_cf.hex_2d.Thm_GlobalTheory_CompanionTheory_DomGLVal_dom_core
import Theorems.hex_06.hex_2b.Thm_GlobalTheory_CompanionTheory_DomGLVal_strict_core


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL Matrix Formalism.UG PositivityTheory.SphericalProduct GlobalTheory.CompanionTheory.DomGLVal
open scoped Pointwise
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DomUnitary
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {n : ℕ} {σ : L →+* L}
variable (D : CassData (GU σ n))
namespace GlobalTheory.CompanionTheory.DomUnitary
theorem _root_.solution : PositivityTheory.SphericalProduct.DomU := by
  intro L _ _ _ ϖ σ q _ n D hJ hN hNm hT t
  refine ⟨fun h => dom_core D hJ hN hNm hT t t.2 h, fun h => ⟨?_, strict_core D hJ hN hNm hT t t.2 h⟩⟩
  exact dom_core D hJ hN hNm hT t t.2 fun i j hij => by
    rcases hij.lt_or_eq with hij | rfl
    · exact (h i j hij).le
    · exact le_rfl
end GlobalTheory.CompanionTheory.DomUnitary

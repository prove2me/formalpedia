-- Prove2me | Definitions.hex_33.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TensorQuotientTorsionFreeComplete
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TensorQuotientTorsionFreeComplete
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T18:19:56.514796+00:00
-- url     : https://prove2.me/theorems/339df74e-17b7-477d-84e1-37388afe2d41
-- title:
--   Tensor Quotient Torsion Free Complete
-- statement:
--   Definitions and structural lemmas for Tensor Quotient Torsion Free Complete, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TensorQuotientTorsionFreeComplete.lean

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation
noncomputable section
namespace GlobalTheory.XiQuotient
section Algebra
variable {R : Type} [CommRing R] (π : R)
end Algebra
section Ainf
variable {l : ℕ} [Fact l.Prime]
variable {P : LocPrime l} (AI : LocAinf l P)
def toMxi (a : ℤ) : Ainf l →ₗ[ℤ_[l]] Mxi (AinfSub l) (xiU AI) a :=
  LinearMap.codRestrict _
    ((LinearMap.mulLeft ℤ_[l] ((xiU AI ^ a : (WCb l)ˣ) : WCb l)) ∘ₗ (inclWA l).toLinearMap)
    fun x => ⟨inclWA l x, ⟨x, rfl⟩, rfl⟩
end Ainf
end GlobalTheory.XiQuotient



-- Prove2me | solution 1 for GlobalTheory.Decompl.Near.add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T15:14:34.864484+00:00
-- url     : https://prove2.me/submissions/3285ae0f-1b98-4cce-8eed-b4724125912a

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_32.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsAlgClosedTiltFieldAndValuationRing
import Definitions.hex_eb.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffZeroEqZeroIff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.Decompl
variable {A R : Type} [CommRing A] [CommRing R] (ι : A →+* R) (p : ℕ) (t : R)
variable {ι p t}
namespace GlobalTheory.Decompl
namespace Near
theorem _root_.solution {m : ℕ} {x y : R} (hx : Near ι p t m x) (hy : Near ι p t m y) :
    Near ι p t m (x + y) := by
  obtain ⟨a, r, rfl⟩ := hx
  obtain ⟨b, s, rfl⟩ := hy
  exact ⟨a + b, r + s, by rw [map_add]; ring⟩
end Near
end GlobalTheory.Decompl

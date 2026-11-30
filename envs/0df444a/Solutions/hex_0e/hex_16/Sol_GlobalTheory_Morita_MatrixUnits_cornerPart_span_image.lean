-- Prove2me | solution 1 for GlobalTheory.Morita.MatrixUnits.cornerPart_span_image
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:03:37.443483+00:00
-- url     : https://prove2.me/submissions/abcdc7a8-e03a-427e-a68f-97f046f53b0a

import Mathlib
import Definitions.hex_80.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanEqTopIffDense

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.Morita GlobalTheory.Morita.MatrixUnits
variable {R : Type*} [CommRing R] {N : Type*} [AddCommGroup N] [Module R N]
  {ι : Type*} [Fintype ι] [DecidableEq ι] (U : MatrixUnits R N ι)
variable {σ : R →+* R} (F : N →ₛₗ[σ] N)
namespace GlobalTheory.Morita.MatrixUnits
theorem _root_.solution (a : ι) (hF : ∀ i j x, F (U.E i j x) = U.E i j (F x)) {L : Submodule R N}
    (hL : U.IsStable L) :
    U.cornerPart a (Submodule.span R (F '' L)) =
      Submodule.span R (U.cornerMap F a hF '' U.cornerPart a L) := by
  apply le_antisymm
  · intro y hy
    have key : (Submodule.span R (F '' L)).map (U.E a a) ≤
        (Submodule.span R (U.cornerMap F a hF '' U.cornerPart a L)).map (U.corner a).subtype := by
      rw [Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨U.cornerMap F a hF ⟨U.E a a x, U.apply_mem_corner a a x⟩,
        Submodule.subset_span ⟨_, hL a a x hx, rfl⟩, ?_⟩
      simp [cornerMap_apply, hF]
    obtain ⟨z, hz, hzy⟩ := key ⟨(y : N), hy, (U.mem_corner_iff a _).1 y.2⟩
    have : z = y := Subtype.ext hzy
    rwa [← this]
  · rw [Submodule.span_le]
    rintro _ ⟨y, hy, rfl⟩
    exact Submodule.subset_span ⟨y, hy, rfl⟩
end GlobalTheory.Morita.MatrixUnits

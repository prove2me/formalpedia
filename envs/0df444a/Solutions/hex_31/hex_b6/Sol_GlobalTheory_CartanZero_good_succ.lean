-- Prove2me | solution 1 for GlobalTheory.CartanZero.good_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T10:35:34.731154+00:00
-- url     : https://prove2.me/submissions/e327ab19-3a1c-4434-9798-dd8de63f2c17

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_64.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlternatingCofaceComplexOfFunctorDZeroOne
import Definitions.hex_74.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosimplicialSesExactAtSucc
import Definitions.hex_fc.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartanZero
import Theorems.hex_a4.hex_0f.Thm_GlobalTheory_CartanZero_step
import Theorems.hex_f0.hex_c5.Thm_GlobalTheory_EtC_cosimplicial_ses_exactAt_succ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
open GlobalTheory GlobalTheory.CartanZero
namespace GlobalTheory.CartanZero
theorem _root_.solution (T : Type 1) [Category.{0} T] (Cov : MorphismProperty T) (C : T ⥤ AbCx)
    (hR : Refines Cov (fun U X a => ∀ n, WExact (term C n) a)) (hL : LocExact Cov C)
    (j : ℤ) (hG : Good C j) : Good C (j + 1) := by
  intro i hi U X a hW
  obtain rfl : i = j := by omega
  refine cosimplicial_ses_exactAt_succ (X ⋙ cyc C (i - 1) i) (X ⋙ term C (i - 1)) (X ⋙ cyc C i (i + 1))
    (Functor.whiskerLeft X (incl C (i - 1) i)) (Functor.whiskerLeft X (pN C (i - 1) i (i + 1)))
    (fun k => Subtype.val_injective) (fun k y => ⟨fun h => ⟨⟨y, congrArg Subtype.val h⟩, rfl⟩, ?_⟩) ?_
    (hG (i - 1) (by omega) U X a hW) (hW (i - 1)).2.2
  · rintro ⟨w, rfl⟩
    exact Subtype.ext w.2
  · intro k c
    obtain ⟨y, hy⟩ := step T Cov C hR hL i hG (X.obj k) c.1 c.2
    exact ⟨y, Subtype.ext hy⟩
end GlobalTheory.CartanZero

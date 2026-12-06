-- Prove2me | solution 2 for GlobalTheory.T.unitriangular_change_frame_unipotent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:07:13.810436+00:00
-- url     : https://prove2.me/submissions/7b54a6c6-96a4-4493-b3f0-1695519aaa6e

import Mathlib
import Definitions.hex_9d.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitriangularChangeFrameUnipotent
import Mathlib
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_87.hex_31.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitriangularChangeFrameUnipotentStatement
import Theorems.hex_ba.hex_a2.Thm_GlobalTheory_LocOver_UnipLevi_levi_integral


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG GlobalTheory.LocOver
open scoped Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E] (M : Model F E), M.OK → ∀ {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V) (r : ℕ) (Fr : FrameD H r) (L : Submodule M.L.O (H.Wb Fr.f)), ∀ A : Matrix (Fin (r + 1)) (Fin (r + 1)) E, Uni A → (∀ a b, A a b ∈ M.L.O) → ∃ n ∈ Fr.N, (∀ c : Fin r, n (Fr.f c.castSucc) = ∑ a, A a c.castSucc • Fr.f a) ∧ n (Fr.f (Fin.last r)) = Fr.f (Fin.last r) ∧ img n (Fr.LamStd L) = Fr.LamStd L := by
  first | exact @GlobalTheory.LocOver.UnipLevi.levi_integral | exact GlobalTheory.LocOver.UnipLevi.levi_integral | (intros; apply GlobalTheory.LocOver.UnipLevi.levi_integral <;> assumption)
end _root_.GlobalTheory.T

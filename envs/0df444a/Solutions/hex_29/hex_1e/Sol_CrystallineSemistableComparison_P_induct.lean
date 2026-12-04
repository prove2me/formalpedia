-- Prove2me | solution 1 for CrystallineSemistableComparison.P.induct
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T10:46:19.57615+00:00
-- url     : https://prove2.me/submissions/acc04280-d156-4734-986e-c9a5f8c317b9

import Mathlib
import Definitions.hex_74.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechAugRow
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_12.hex_58.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MemBoundariesZeroIff
import Definitions.hex_86.hex_54.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_DcColSurj
import Definitions.hex_85.hex_8c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_FaceMapCompSuccAboveCastSucc
import Definitions.hex_ba.hex_a0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechDesc
import Definitions.hex_27.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechDifferentialOneInclusion
import Theorems.hex_9f.hex_c0.Thm_CrystallineSemistableComparison_Auxfi_ptsAug_d
import Theorems.hex_d7.hex_37.Thm_CrystallineSemistableComparison_Auxfi_s0a
import Theorems.hex_8c.hex_8d.Thm_CrystallineSemistableComparison_Auxfi_s0b
import Theorems.hex_0e.hex_b8.Thm_CrystallineSemistableComparison_Auxfi_sstep
import Theorems.hex_38.hex_15.Thm_CrystallineSemistableComparison_P_pow_upTo


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Opposite CrystallineSemistableComparison CrystallineSemistableComparison.CH
universe w w' w'' t t' v u v' u' v'' u''
namespace CrystallineSemistableComparison.P
theorem _root_.solution : ∀ {R : Type} [CommRing R] {C : Type u} [Category.{v} C] {T : Type u'} [Category.{v'} T] (j : T ⥤ C) (F : C ⥤ ModuleCat.{w} R) (I : Ideal R), (∀ N : ℕ, I ≤ Ideal.span ((fun a => a ^ N) '' (I : Set R))) → (∀ A : C, ∃ P : Powers j A, P.Good j F I) → ∀ (A : C), ∀ s ∈ I, (cx (elF (pts j A) (j ⋙ F))).ResUpTo s (ptsAug j F A) := by
  intro R _ C _ T _ j F I hI hgood
  choose P hP using hgood
  have h0a : ∀ A : C, ∀ s ∈ I, InjUpTo s (ptsAug j F A) := fun A =>
    (CrystallineSemistableComparison.P.pow_upTo I hI 2 (ptsAug j F A) ((cx (elF (pts j A) (j ⋙ F))).d 0)).1
      (fun a ha => CrystallineSemistableComparison.Auxfi.s0a j F I (P A) (hP A) a ha)
  have h0b : ∀ A : C, ∀ s ∈ I, ExactUpTo s (ptsAug j F A) ((cx (elF (pts j A) (j ⋙ F))).d 0) := fun A =>
    (CrystallineSemistableComparison.P.pow_upTo I hI 3 (ptsAug j F A) ((cx (elF (pts j A) (j ⋙ F))).d 0)).2.2.2
      (fun a ha => CrystallineSemistableComparison.Auxfi.s0b j F I (P A) (hP A) (h0a _) a ha)
  have hn : ∀ n, ∀ A : C, ∀ s ∈ I,
      ExactUpTo s ((cx (elF (pts j A) (j ⋙ F))).d n) ((cx (elF (pts j A) (j ⋙ F))).d (n + 1)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      exact fun A => (CrystallineSemistableComparison.P.pow_upTo I hI (n + 4) ((cx (elF (pts j A) (j ⋙ F))).d n)
        ((cx (elF (pts j A) (j ⋙ F))).d (n + 1))).2.2.2
        (fun a ha => CrystallineSemistableComparison.Auxfi.sstep j F I (P A) (hP A) n ih h0a h0b a ha)
  intro A s hs
  exact ⟨fun x => CrystallineSemistableComparison.Auxfi.ptsAug_d j F A x, h0a A s hs, h0b A s hs, fun n => hn n A s hs⟩
end CrystallineSemistableComparison.P

-- Prove2me | Definitions.hex_44.hex_92.Def_Development_EtaleCohomology_EtaleTrace_LDblPf
-- name    : Development_EtaleCohomology_EtaleTrace_LDblPf
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T19:38:38.937229+00:00
-- url     : https://prove2.me/theorems/44927ff5-7801-5248-b930-e8b81d4641ab
-- title:
--   LDbl Pf
-- statement:
--   Definitions and structural lemmas for LDbl Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/LDblPf.lean

import Definitions.hex_06.hex_00.Def_Development_EtaleCohomology_EtaleTrace_LCycleCut
import Definitions.hex_8f.hex_cd.Def_Development_EtaleCohomology_TateTwists_MayerVietorisExactSequence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
namespace LateralTheory.EtaleTrace.LDblPf
def LMvWeak : Prop := ∀ (R : Type) [CommRing R] (F : Shv R) {U V E : Spc} (f : U ⟶ E) (g : V ⟶ E), Cover2 R f g →
  (∀ (n : ℤ) (a : H R U F n) (b : H R V F n), pull R (pullback.fst f g) F n a = pull R (pullback.snd f g) F n b →
    ∃ x : H R E F n, pull R f F n x = a ∧ pull R g F n x = b) ∧
  ∀ m : ℤ, (∀ c : H R (pullback f g) F m, ∃ a b, c = pull R (pullback.fst f g) F m a - pull R (pullback.snd f g) F m b) →
    ∀ x : H R E F (m + 1), pull R f F _ x = 0 → pull R g F _ x = 0 → x = 0
instance monoSch {X : Scheme.{0}} (U : X.Opens) : Mono (sch.map U.ι) := by
  have hy : Mono (yoneda.map U.ι) := NatTrans.mono_of_mono_app _
  have : ∀ n, Mono ((sch.map U.ι).app n) := fun _ => hy
  exact NatTrans.mono_of_mono_app _
instance freePres (R : Type) [CommRing R] : PreservesColimitsOfShape WalkingSpan (free R) := by
  have : PreservesColimitsOfSize.{0, 0} (ModuleCat.free (ULift.{1} R)) := (ModuleCat.adj _).leftAdjoint_preservesColimits
  unfold free freeP
  infer_instance
def LDblCover : Prop := ∀ (R : Type) [CommRing R] {X : Scheme.{0}} (U : X.Opens),
  Cover2 R (LCycleCut.i1 U) (LCycleCut.i2 U) ∧
    IsPullback (sch.map U.ι) (sch.map U.ι) (LCycleCut.i1 U) (LCycleCut.i2 U)
end LateralTheory.EtaleTrace.LDblPf



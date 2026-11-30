-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ConeRepExact.sub_mem_B
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:07:19.154919+00:00
-- url     : https://prove2.me/submissions/4558c208-56cf-45b1-812a-3caea207dd98

import Mathlib
import Definitions.hex_b1.hex_5e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_CapOComp
import Definitions.hex_a8.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FilteredCochainExtendOfSurjective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory.CatH (face toLast)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConeRepExact
universe v u
variable {R : Type} [CommRing R]
namespace GlobalTheory.CompanionTheory.ConeRepExact
theorem _root_.solution (K : Cx.{u} R) {n : ℕ} {x y : K.X n} (hx : K.d n x = 0) (hy : K.d n y = 0) (e : K.cls x hx = K.cls y hy) :
    x - y ∈ K.B n :=
  (Submodule.Quotient.eq ((K.B n).submoduleOf (K.Z n))).1 e
end GlobalTheory.CompanionTheory.ConeRepExact

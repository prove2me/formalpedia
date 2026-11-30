-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ReesDown.cmp_put_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:14:15.130201+00:00
-- url     : https://prove2.me/submissions/b6fd2133-7d79-401a-8c3e-3cf016e65145

import Mathlib
import Definitions.hex_8d.hex_1e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_XSmulSucc
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_d1.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CmpPutSucc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Polynomial CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.B
open GlobalTheory.CatH (face toLast)
universe w w' v u v' u' v'' u''
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ReesDown
variable {R : Type} [CommRing R] {D : Type u} [Category.{v} D] {F : D ⥤ ModuleCat.{w} R} (Ψ : Flt F)
namespace GlobalTheory.CompanionTheory.ReesDown
theorem _root_.solution (h0 : ∀ T, (Ψ.S 0).S T = ⊤) (j : ℕ) (z : Cn F j) : cmp Ψ 0 j (put Ψ h0 j z) = z := rfl
end GlobalTheory.CompanionTheory.ReesDown

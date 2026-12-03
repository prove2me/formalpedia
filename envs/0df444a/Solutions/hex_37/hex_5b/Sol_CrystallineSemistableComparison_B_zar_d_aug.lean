-- Prove2me | solution 1 for CrystallineSemistableComparison.B.zar_d_aug
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T09:07:22.486413+00:00
-- url     : https://prove2.me/submissions/0b40b683-1d7d-4a9a-987e-556dd518e7e7

import Mathlib
import Definitions.hex_8d.hex_1e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_XSmulSucc
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_72.hex_19.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_FCechLoc
import Definitions.hex_5e.hex_b8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_FibInit
import Definitions.hex_93.hex_0a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_FRiCalc
import Definitions.hex_9e.hex_46.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_ZariskiCocycleRefinement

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
universe w w' v u v' u' v'' u''
open CrystallineSemistableComparison CrystallineSemistableComparison.B
namespace CrystallineSemistableComparison.B
theorem _root_.solution {R : Type} [CommRing R] {D : Type*} [Category D] (H : D ⥤ ModuleCat.{w} R)
    {M : Type w'} [AddCommGroup M] [Module R M] (ε : ∀ X, M →ₗ[R] H.obj X)
    (hε : ∀ {X Y : D} (f : X ⟶ Y) x, (H.map f).hom (ε X x) = ε Y x) (x : M) :
    d H 0 (aug H ε x) = 0 := by
  funext s
  change ∑ i : Fin 2, (-1 : ℤ) ^ (i : ℕ) • (H.map (GlobalTheory.CatH.toLast i s)).hom (ε _ x) = 0
  rw [Fin.sum_univ_two, hε, hε]
  simp
end CrystallineSemistableComparison.B

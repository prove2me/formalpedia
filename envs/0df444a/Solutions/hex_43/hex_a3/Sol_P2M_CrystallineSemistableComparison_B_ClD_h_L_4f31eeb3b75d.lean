-- Prove2me | solution 1 for P2M_CrystallineSemistableComparison_B_ClD_h_L_4f31eeb3b75d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T11:08:25.096721+00:00
-- url     : https://prove2.me/submissions/100a2e96-1dd0-4803-b495-b9fa6a547d61

import Mathlib
import Definitions.hex_8d.hex_1e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_XSmulSucc
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_72.hex_19.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_FCechLoc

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
open CrystallineSemistableComparison.B.ClD
variable {R : Type} [CommRing R] {A : Type} [CommRing A] {m : ℕ} {G : NE m ⥤ ModuleCat.{w} R}
  {M : Type w'} [AddCommGroup M] [Module R M] (D : ClD G M A)
namespace CrystallineSemistableComparison.B.ClD
theorem _root_.solution (k : Fin m) {X Y : NE m} (h : X ⟶ Y) (a : A) (x : (clL k ⋙ clU k ⋙ G).obj X) :
    ((clL k ⋙ clU k ⋙ G).map h).hom (D.ρ (ins k X) a x) = D.ρ (ins k Y) a (((clL k ⋙ clU k ⋙ G).map h).hom x) :=
  D.hρ _ a x
end CrystallineSemistableComparison.B.ClD

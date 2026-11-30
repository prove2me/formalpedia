-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HodgeCx.dn_comp_dn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-24T22:37:05.463474+00:00
-- url     : https://prove2.me/submissions/c1ce51e8-9d72-45d8-9537-511d54987e98

import Mathlib
import Definitions.hex_7e.hex_2c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_HodgeWedgeFields_H1CommutesBaseChange
import Definitions.hex_16.hex_62.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DnCompDn
import Theorems.hex_b3.hex_7d.Thm_GlobalTheory_CompanionTheory_HodgeCx_objD_hom

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory GlobalTheory.CatCoh MainStatements.Hodge
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HodgeCx
variable {R : Type} [CommRing R] {C D : Type} [Category.{0} C] [Category.{0} D]
variable (F : C ⥤ CommAlgCat.{0} R)
namespace GlobalTheory.CompanionTheory.HodgeCx
theorem _root_.solution (n : ℕ) : dn F (n + 1) ∘ₗ dn F n = 0 := by
  have h := congrArg ModuleCat.Hom.hom
    (AlgebraicTopology.AlternatingCofaceMapComplex.d_squared (GlobalTheory.CompanionTheory.HodgeCx.cosimp F) n)
  rw [ModuleCat.hom_comp, GlobalTheory.CompanionTheory.HodgeCx.objD_hom, GlobalTheory.CompanionTheory.HodgeCx.objD_hom,
    ModuleCat.hom_zero] at h
  exact h
end GlobalTheory.CompanionTheory.HodgeCx

-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TowFlat.redg_self_H
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T09:39:51.996626+00:00
-- url     : https://prove2.me/submissions/e64850e1-f4aa-4f20-929f-296b851b5b47

import Mathlib
import Definitions.hex_3f.hex_84.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalSystemQuotients_FlatL
import Definitions.hex_f2.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MapHCompEqSmul
import Definitions.hex_9a.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MkOfMemB
import Definitions.hex_c4.hex_82.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LseqOfFlatTower
import Theorems.hex_33.hex_6c.Thm_GlobalTheory_CompanionTheory_LsRho_mapH_eq_self


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CrystallineSemistableComparison CrystallineSemistableComparison.Tw CrystallineSemistableComparison.Ls GlobalTheory.CompanionTheory.LsRho
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TowFlat
variable {W : Type} [CommRing W]
variable {l : ℕ}
namespace GlobalTheory.CompanionTheory.TowFlat
theorem _root_.solution (K : Cx.{1} W) (c j : ℕ) (u : (quo l K c).H j) : (redg l K (le_refl c)).mapH j u = u := by
  refine mapH_eq_self _ j (fun x => ?_) u
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rfl
end GlobalTheory.CompanionTheory.TowFlat

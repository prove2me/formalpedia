-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TowFlat.nug_redg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T09:39:39.955059+00:00
-- url     : https://prove2.me/submissions/7c179941-c6af-4f2e-a090-cc764c452864

import Mathlib
import Definitions.hex_3f.hex_84.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalSystemQuotients_FlatL
import Definitions.hex_f2.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MapHCompEqSmul
import Definitions.hex_9a.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MkOfMemB
import Definitions.hex_c4.hex_82.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LseqOfFlatTower
import Theorems.hex_32.hex_76.Thm_GlobalTheory_CompanionTheory_TowFlat_mulc_mk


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
theorem _root_.solution (L : Cx.{1} W) {a c : ℕ} (h : a ≤ c) (h1 : a + 1 ≤ c + 1)
    (hk : ∀ i (x : L.X i), ((l : W) ^ (c + 1)) • x = 0) (i : ℕ) (x : (quo l L (a + 1)).X i) :
    (nug l L h).f i ((redg l L (Nat.le_succ a)).f i x) = (prj l L c).f i ((mulc l L h1 hk).f i x) := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [mulc_mk]
  change Submodule.Quotient.mk (((l : W) ^ (c - a)) • y) = Submodule.Quotient.mk (((l : W) ^ (c + 1 - (a + 1))) • y)
  rw [Nat.add_sub_add_right]
end GlobalTheory.CompanionTheory.TowFlat

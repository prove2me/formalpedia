-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CechZero.hPull_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T03:14:41.00234+00:00
-- url     : https://prove2.me/submissions/3af78f40-979c-41d3-b3db-f6185a508d98

import Mathlib
import Definitions.hex_be.hex_03.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_CechDifferentialPullback_Bridge
import Definitions.hex_64.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechH0PullCompat
import Theorems.hex_6e.hex_ff.Thm_GlobalTheory_CompanionTheory_CechZero_zeroEquiv_eq_equivZero
import Theorems.hex_4e.hex_8d.Thm_GlobalTheory_LogCris_IsFirstChernClassOfLineBundle_pull
import Theorems.hex_c4.hex_35.Thm_GlobalTheory_SheafPull_equivZero_pull
import Theorems.hex_5a.hex_be.Thm_P2M_GlobalTheory_SiteCoh_equiv__terminalEquiv_79b4d00cc8cf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits GroundTheory.Arith.SchemeCoh GlobalTheory.SheafPull CrystallineSemistableComparison CrystallineSemistableComparison.Om CrystallineSemistableComparison.Om.Cech
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CechZero
namespace GlobalTheory.CompanionTheory.CechZero
theorem _root_.solution {X Y : TopCat.{0}} (f : X ⟶ Y) {G : AbSheaf Y} {G' : AbSheaf X}
    (φ : G ⟶ (push f).obj G') (z : Sheaf.H.{0} G 0) :
    Sheaf.H.equiv₀ G' isTerminalTop (hPull f φ 0 z) =
      GroundTheory.Arith.SchemeCoh.res G'.obj (le_top : (⊤ : Opens X) ≤ (Opens.map f).obj ⊤)
        (φ.hom.app (op ⊤) (Sheaf.H.equiv₀ G isTerminalTop z)) := by
  obtain ⟨y, rfl⟩ := (GlobalTheory.SiteCoh.terminalEquiv G 0 isTerminalTop).surjective z
  change Sheaf.H.equiv₀ G' isTerminalTop (GlobalTheory.SiteCoh.terminalEquiv G' 0 isTerminalTop
    (pull.{0, 0} f φ 0 (homOfLE le_top : (⊤ : Opens X) ⟶ (Opens.map f).obj ⊤)
      ((GlobalTheory.SiteCoh.terminalEquiv G 0 isTerminalTop).symm
        (GlobalTheory.SiteCoh.terminalEquiv G 0 isTerminalTop y)))) = _
  rw [AddEquiv.symm_apply_apply, GlobalTheory.SiteCoh.equiv₀_terminalEquiv,
    GlobalTheory.SiteCoh.equiv₀_terminalEquiv, zeroEquiv_eq_equivZero, zeroEquiv_eq_equivZero,
    GlobalTheory.SheafPull.equivZero_pull]
  rfl
end GlobalTheory.CompanionTheory.CechZero

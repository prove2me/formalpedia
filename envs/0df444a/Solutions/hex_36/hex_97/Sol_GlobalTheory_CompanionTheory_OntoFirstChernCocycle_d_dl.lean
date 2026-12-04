-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.OntoFirstChernCocycle.d_dl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T14:32:29.108162+00:00
-- url     : https://prove2.me/submissions/cc3dd836-5cce-4c98-89a2-76a863002dbf

import Mathlib
import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_b3.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeLiftRatioMemIdeal
import Definitions.hex_e9.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsConeLift
import Definitions.hex_38.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PderivComp1PtZeroEqZero
import Theorems.hex_2d.hex_12.Thm_GlobalTheory_CompanionTheory_OntoFirstChernCocycle_log3
import Theorems.hex_3b.hex_c0.Thm_GlobalTheory_CompanionTheory_OntoFirstChernCocycle_map_id_sq
import Theorems.hex_70.hex_ab.Thm_GlobalTheory_CompanionTheory_OntoFirstChernCocycle_sum3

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
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.HT
open GlobalTheory.CatH (face toLast)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.OntoFirstChernCocycle
universe v u
variable {R : Type} [CommRing R] {E : Type u} [Category.{v} E] {H : E ⥤ CommAlgCat.{0} R} (a b : IdF H)
namespace GlobalTheory.CompanionTheory.OntoFirstChernCocycle
theorem _root_.solution (hab : ∀ T x y, x ∈ a.S T → y ∈ a.S T → x * y ∈ b.S T) (W : ∀ {c c' : E}, (c ⟶ c') → (H.obj c')ˣ)
    (hW : ∀ {c c' : E} (φ : c ⟶ c'), ((W φ : (H.obj c')ˣ) : H.obj c') - 1 ∈ a.S c') (s : ComposableArrows E 2)
    (hr : (rU W s : H.obj (s.obj (Fin.last 2))) - 1 ∈ a.S _) :
    CH.d (sq a b) 1 (dl a b W hW) s = sqMk a b ((rU W s : H.obj (s.obj (Fin.last 2))) - 1) hr := by
  change ∑ i : Fin 3, (-1 : ℤ) ^ (i : ℕ) • ((sq a b).map (toLast i s)).hom (dl a b W hW (face i s)) = _
  rw [Fin.sum_univ_three]
  have t0 := map_id_sq a b (T := s.obj (Fin.last 2)) (toLast 0 s) (s.map_id _) (dl a b W hW (face 0 s))
  have t1 := map_id_sq a b (T := s.obj (Fin.last 2)) (toLast 1 s) (s.map_id _) (dl a b W hW (face 1 s))
  erw [t0, t1]
  have hx : (H.map (s.map' 1 2)).hom ((W (s.map' 0 1) : H.obj _) - 1) ∈ a.S _ := a.map_mem (s.map' 1 2) (hW (s.map' 0 1))
  have t2 : ((sq a b).map (toLast 2 s)).hom (dl a b W hW (face 2 s)) = sqMk a b _ hx := rfl
  erw [t2]
  refine sum3 a b (hW (s.map' 1 2)) (hW (s.map' 0 2)) hx hr ?_
  have e : (H.map (s.map' 1 2)).hom ((W (s.map' 0 1) : H.obj _) - 1) =
      Units.val (mu (s.map' 1 2) (W (s.map' 0 1))) - 1 := by
    rw [map_sub, map_one]; rfl
  have hx' : Units.val (mu (s.map' 1 2) (W (s.map' 0 1))) - 1 ∈ a.S (s.obj (Fin.last 2)) := e ▸ hx
  have key := log3 (a.S (s.obj (Fin.last 2))) (b.S _) (hab _) (Units.mul_inv (W (s.map' 0 2))) hx' (hW (s.map' 1 2)) (hW (s.map' 0 2))
  rw [e]
  exact key
end GlobalTheory.CompanionTheory.OntoFirstChernCocycle

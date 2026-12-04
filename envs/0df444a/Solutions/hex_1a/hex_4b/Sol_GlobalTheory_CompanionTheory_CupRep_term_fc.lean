-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CupRep.term_fc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T19:05:13.776069+00:00
-- url     : https://prove2.me/submissions/c52bb3fd-ed37-4210-b978-00376906d67a

import Mathlib
import Definitions.hex_c5.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_LocDefs
import Definitions.hex_01.hex_2f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GlobalSerreRelations_GlobSerreSt
import Definitions.hex_86.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RepUnique
import Definitions.hex_08.hex_b0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_TotPairing
import Definitions.hex_e4.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CupListRepresentativeOfForms
import Theorems.hex_33.hex_d5.Thm_GlobalTheory_CompanionTheory_CocProd_map_map
import Theorems.hex_35.hex_3f.Thm_GlobalTheory_CompanionTheory_GrpMain_Res_congr
import Theorems.hex_d0.hex_64.Thm_GlobalTheory_Serre_Lie_map_comp
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option linter.unusedVariables false
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Pb GlobalTheory.CompanionTheory.ConeLocal
open GlobalTheory.CatH (face toLast)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CupRep
open GlobalTheory.CompanionTheory.CocProd
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {Φ : PDF R C} {Fil : ℤ → IdF Φ.A} {d : ℕ}
  (E : Frame Φ d) (σ : ∀ T : C, E.D ⟶ T)
namespace GlobalTheory.CompanionTheory.CupRep
theorem _root_.solution {j n : ℕ} (I : Fin j → Fin d) (x : Φ.A.obj E.D) (s : ComposableArrows C n)
    (g : Fin (j + 1) → Fin (n + 1)) (hg : Monotone g) :
    (show Φ.A.obj (s.obj (Fin.last n)) from CH.term (CH.modF Φ.A) s (fc E σ I x) g hg) =
      (∏ k : Fin j, ga E σ (I k) s (g k.castSucc) (g k.succ) (hg (Fin.castSucc_lt_succ (i := k)).le)) *
      (Φ.A.map (s.map (homOfLE (Fin.le_last (g (Fin.last j)))))).hom ((Φ.A.map (σ _)).hom x) := by
  change (Φ.A.map (s.map (homOfLE (Fin.le_last (g (Fin.last j)))))).hom (E.form σ I x (hg.functor ⋙ s)) = _
  unfold Frame.form
  rw [map_mul, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun k _ => ?_
  have e : (hg.functor ⋙ s).map (homOfLE (Fin.le_last k.succ)) ≫ s.map (homOfLE (Fin.le_last (g (Fin.last j)))) =
      s.map (homOfLE (Fin.le_last (g k.succ))) := by
    change s.map _ ≫ s.map _ = _
    rw [← s.map_comp]; rfl
  refine (map_map (Φ := Φ) ((hg.functor ⋙ s).map (homOfLE (Fin.le_last k.succ)))
    (s.map (homOfLE (Fin.le_last (g (Fin.last j))))) _).trans ?_
  unfold ga
  rw [e]
  rfl
end GlobalTheory.CompanionTheory.CupRep

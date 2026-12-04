-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LocGrStep.sum_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T18:34:14.539179+00:00
-- url     : https://prove2.me/submissions/6b1e52de-285c-46b7-90b6-dacee0aabd0c

import Mathlib
import Definitions.hex_c5.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_LocDefs
import Definitions.hex_01.hex_2f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GlobalSerreRelations_GlobSerreSt
import Definitions.hex_cd.hex_3d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalisationLadders_CriterionTruncation
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_86.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RepUnique
import Definitions.hex_6d.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiltrationCriticalComparisonMap
import Definitions.hex_9b.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedCohomologyOfFrame
import Definitions.hex_ae.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FrameFormRestrictionCocycle
import Definitions.hex_e2.hex_89.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FrameFormCoboundaryRelation
import Definitions.hex_a8.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalGradedVanishing
import Theorems.hex_f4.hex_86.Thm_GlobalTheory_CompanionTheory_LocGrStep_rep_sum
import Theorems.hex_4d.hex_34.Thm_CrystallineSemistableComparison_Auxfc_E1
import Theorems.hex_b5.hex_44.Thm_CrystallineSemistableComparison_Pb_Cut_grConst_1
import Theorems.hex_2a.hex_ba.Thm_CrystallineSemistableComparison_Pb_Cut_isFil_1
import Theorems.hex_6a.hex_38.Thm_GlobalTheory_CompanionTheory_CocProd_rep_form
import Theorems.hex_88.hex_cc.Thm_GlobalTheory_CompanionTheory_ConeLocal_rep_unique
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_4e.hex_8d.Thm_GlobalTheory_LogCris_IsFirstChernClassOfLineBundle_pull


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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocGrStep
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {Φ : PDF R C}
variable {d : ℕ}
variable {Fil : ℤ → IdF Φ.A} {E : Frame Φ (d + 1)} {σ : ∀ T : C, E.D ⟶ T} {r : ℤ}
  {π : ∀ n, CH.H (gr Fil r) n →ₗ[R] CH.H (gr (Fl Fil E) r) n}
  {ε : ∀ n, CH.H (gr (Fl Fil E) (r - 1)) n →ₗ[R] CH.H (gr Fil r) (n + 1)}
  {θ : ∀ n, CH.H (gr (Fl Fil E) r) n →ₗ[R] CH.H (gr (Fl Fil E) (r - 1)) n}
namespace GlobalTheory.CompanionTheory.LocGrStep
theorem _root_.solution (hF : IsFil Φ Fil) (hc : E.GrConst Fil) (P : Pack Fil E σ r π ε θ) {j q : ℕ} (hr : r = j + q)
    (x : Idx j d → Φ.A.obj E.D) (hx : ∀ I, x I ∈ (Fil q).S E.D) (a : CH.H (gr (Fl Fil E) r) j) (b : CH.H (gr Fil r) j)
    (ha : Rep (Fl Fil E r) (Fl Fil E (r + 1)) (fun s => ∑ I : Idx j d, (Cut.E1 E).form Cut.can I.1 (x I) s) a)
    (hb : Rep (Fil r) (Fil (r + 1)) (fun s => ∑ I : Idx j d, E.form σ (Fin.succ ∘ I.1) (x I) s) b) : π j b = a := by
  have hF1 := Cut.isFil_1 (E := E) hF
  have hc1 := Cut.grConst_1 hc
  choose a' ha' using fun I : Idx j d => GlobalTheory.CompanionTheory.CocProd.rep_form hF1 (Cut.E1 E) Cut.can hc1 j q r hr I.1 (x I) (hx I)
  choose b' hb' using fun I : Idx j d => GlobalTheory.CompanionTheory.CocProd.rep_form hF E σ hc j q r hr (Fin.succ ∘ I.1) (x I) (hx I)
  have e1 : a = ∑ I, a' I := rep_unique ha (rep_sum Finset.univ _ a' fun I _ => ha' I)
  have e2 : b = ∑ I, b' I := rep_unique hb (rep_sum Finset.univ _ b' fun I _ => hb' I)
  rw [e1, e2, map_sum]
  exact Finset.sum_congr rfl fun I _ => P.pull j q hr I.1 (x I) (hx I) _ _ (ha' I) (hb' I)
end GlobalTheory.CompanionTheory.LocGrStep

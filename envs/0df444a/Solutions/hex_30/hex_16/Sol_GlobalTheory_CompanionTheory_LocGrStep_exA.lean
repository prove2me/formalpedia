-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LocGrStep.exA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T19:05:09.570413+00:00
-- url     : https://prove2.me/submissions/2583283f-d0ca-4691-af12-ca235fb856b6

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
import Theorems.hex_d9.hex_c9.Thm_GlobalTheory_CompanionTheory_LocGrStep_ex_rep
import Theorems.hex_17.hex_3b.Thm_GlobalTheory_CompanionTheory_LocGrStep_sum_pull
import Theorems.hex_4d.hex_34.Thm_CrystallineSemistableComparison_Auxfc_E1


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
theorem _root_.solution (hF : IsFil Φ Fil) (hc : E.GrConst Fil) (P : Pack Fil E σ r π ε θ)
    (h0 : ∀ j, LG (Fl Fil E) (Cut.E1 E) Cut.can r j) {j q : ℕ} (hr : r = j + q) (c : CH.H (gr Fil r) j) :
    ∃ (x : Idx j d → Φ.A.obj E.D) (b : CH.H (gr Fil r) j), (∀ I, x I ∈ (Fil q).S E.D) ∧
      Rep (Fil r) (Fil (r + 1)) (fun s => ∑ I : Idx j d, E.form σ (Fin.succ ∘ I.1) (x I) s) b ∧ π j (c - b) = 0 := by
  obtain ⟨x, hx, hrep⟩ := ((h0 j).2 q hr).1 (π j c)
  obtain ⟨b, hb⟩ := ex_rep hF E σ hc j q r hr (fun I : Idx j d => Fin.succ ∘ I.1) x hx
  exact ⟨x, b, hx, hb, by rw [map_sub, sum_pull hF hc P hr x hx _ _ hrep hb, sub_self]⟩
end GlobalTheory.CompanionTheory.LocGrStep

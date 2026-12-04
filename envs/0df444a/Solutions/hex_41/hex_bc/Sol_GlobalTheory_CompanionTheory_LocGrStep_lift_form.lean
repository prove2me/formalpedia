-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LocGrStep.lift_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T19:35:20.376628+00:00
-- url     : https://prove2.me/submissions/6bd85ad9-d387-4a4c-8403-b6272c220c9c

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
import Theorems.hex_5e.hex_b1.Thm_GlobalTheory_CompanionTheory_LocGrStep_coef
import Theorems.hex_ee.hex_2f.Thm_GlobalTheory_CompanionTheory_LocGrStep_val_ev
import Theorems.hex_4c.hex_92.Thm_GlobalTheory_CompanionTheory_FormMem_form_mem
import Theorems.hex_6f.hex_8c.Thm_GlobalTheory_CompanionTheory_GrDelta_Bv_mem
import Theorems.hex_9f.hex_6e.Thm_GlobalTheory_CompanionTheory_GrDelta_sqMap_val
import Theorems.hex_77.hex_00.Thm_GlobalTheory_CompanionTheory_PolySes_ev_single_zero
import Theorems.hex_4d.hex_8b.Thm_GlobalTheory_CompanionTheory_PolySes_sqMap_val
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocGrStep
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {Φ : PDF R C}
variable {d : ℕ}
namespace GlobalTheory.CompanionTheory.LocGrStep
theorem _root_.solution (Q : Poly Φ) {Fil : ℤ → IdF Φ.A} (hF : IsFil Φ Fil) (E : Frame Φ (d + 1)) (σ : ∀ T : C, E.D ⟶ T)
    {r : ℤ} (k q : ℕ) (hr : r = k + 1 + q) (I : Fin k → Fin d) (x : Φ.A.obj E.D) (hx : x ∈ (Fil q).S E.D)
    (β : Cut.P0 Q ⋙ Cut.U E ⋙ gr Fil r ⟶ Cut.P0 Q ⋙ Cut.U E ⋙ gr Fil (r - 1))
    (hform : ∀ (X : Pt E) (c c' : ℕ →₀ Φ.A.obj X.T) (z : sqM (Fil r) (Fil (r + 1)) (Q.P X.T))
      (z' : sqM (Fil (r - 1)) (Fil (r - 1 + 1)) (Q.P X.T)), (∀ k, c' k = c (k + 1)) →
      z.1 = Ideal.Quotient.mk _ (c.sum fun k y => (Φ.A.map (Q.j X.T)).hom y * Φ.dp k (Q.X X.T)) →
      z'.1 = Ideal.Quotient.mk _ (c'.sum fun k y => (Φ.A.map (Q.j X.T)).hom y * Φ.dp k (Q.X X.T)) →
      (β.app X).hom z = z')
    (g : CH.Cn (gr Fil (r - 1)) k)
    (hg : ∀ s, (show sqM _ _ _ from g s).1 = Ideal.Quotient.mk _ (E.form σ (Fin.succ ∘ I) x s)) :
    ∃ y : CH.Cn (Cut.Pσ Q σ ⋙ Cut.U E ⋙ gr Fil r) k,
      (∀ s, (show sqM _ _ _ from y s).1 = Ideal.Quotient.mk _
        ((Q.X (s.obj (Fin.last k)) + (Φ.A.map (Q.j _)).hom (E.a σ 0 (s.map (homOfLE (Fin.zero_le (Fin.last k)))))) *
          (Φ.A.map (Q.j _)).hom (E.form σ (Fin.succ ∘ I) x s))) ∧
      (CH.Mor.ofNatTrans (Functor.whiskerLeft (Pt.Sσ σ) β)).pullC k y =
        (CH.Mor.ofNatTrans (alpha Q Fil σ (r - 1))).pullC k g := by
  have hm : ∀ s : ComposableArrows C k, (Q.X (s.obj (Fin.last k)) + (Φ.A.map (Q.j _)).hom (E.a σ 0 (s.map (homOfLE (Fin.zero_le (Fin.last k)))))) *
      (Φ.A.map (Q.j _)).hom (E.form σ (Fin.succ ∘ I) x s) ∈ (Fil r).S (Q.P (s.obj (Fin.last k))) := by
    intro s
    have h1 := GlobalTheory.CompanionTheory.GrDelta.Bv_mem Q E σ hF s 0
    have h2 := (Fil _).map_mem (Q.j _) (GlobalTheory.CompanionTheory.FormMem.form_mem hF E σ k q (Fin.succ ∘ I) x hx s)
    have h3 := hF.mul 1 (k + q) _ h1 h2
    have e : ((1 + (k + q) : ℕ) : ℤ) = r := by rw [hr]; push_cast; ring
    rw [e] at h3
    exact h3
  refine ⟨fun s => sqMk (Fil r) (Fil (r + 1)) _ (hm s), fun s => rfl, funext fun s => ?_⟩
  refine hform ((Pt.Sσ σ).obj (s.obj (Fin.last k)))
    (Finsupp.single 0 (E.a σ 0 (s.map (homOfLE (Fin.zero_le (Fin.last k)))) * E.form σ (Fin.succ ∘ I) x s) +
      Finsupp.single 1 (E.form σ (Fin.succ ∘ I) x s))
    (Finsupp.single 0 (E.form σ (Fin.succ ∘ I) x s)) _ _ (fun n => coef _ _ n)
    (congrArg (Ideal.Quotient.mk _) (val_ev Q _ _ _)) ?_
  refine (GlobalTheory.CompanionTheory.PolySes.sqMap_val (Fil (r - 1)) (Fil (r - 1 + 1)) (Q.j (s.obj (Fin.last k))) (g s) _ (hg s)).trans ?_
  exact congrArg (Ideal.Quotient.mk _) (GlobalTheory.CompanionTheory.PolySes.ev_single_zero Q _).symm
end GlobalTheory.CompanionTheory.LocGrStep

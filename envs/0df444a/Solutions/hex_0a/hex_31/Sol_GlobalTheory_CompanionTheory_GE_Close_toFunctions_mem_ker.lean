-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GE.Close.toFunctions_mem_ker
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:19:08.546924+00:00
-- url     : https://prove2.me/submissions/c1fbe59b-6744-4245-b598-5c944ed039fe

import Mathlib
import Definitions.hex_b2.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowSubSuccLe
import Definitions.hex_9b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsGloballyGeneratedIffGeneratingSections
import Definitions.hex_9a.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsFiniteLengthOfIsArtinianRingAnnihilator
import Definitions.hex_85.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedImmersionPullbackKernelSup
import Definitions.hex_96.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsPullbackOfKernelSup
import Definitions.hex_1b.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubobjectLeIffAffineSections
import Definitions.hex_e3.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuasicoherentSupSections
import Definitions.hex_ce.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdealPowerSubobjectSections
import Definitions.hex_73.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GeClosedOfStatement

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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE MonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out PositivityTheory.FormalThickening GlobalTheory.QCoh
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.Close
variable {X : Scheme.{0}}
variable {R : Type} [CommRing R] (I : Ideal R) [X.Over (Spec (.of R))]
theorem solution (e : ℕ) (U : X.affineOpens) (r : R) (hr : r ∈ I ^ (e + 1)) :
    (pullback.fst (X ↘ Spec (.of R)) (thick R I e)).app U.1 (toFunctions (A := R) U.1 r) = 0 := by
  set f := X ↘ Spec (.of R)
  set pr := pullback.fst f (thick R I e)
  have h1 : (Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop ≫ pr.appTop =
      CommRingCat.ofHom (Ideal.Quotient.mk (I ^ (e + 1))) ≫
        (Scheme.ΓSpecIso (.of (R ⧸ I ^ (e + 1)))).inv ≫ (pullback.snd f (thick R I e)).appTop := by
    rw [← Scheme.Hom.comp_appTop, show pr ≫ f = _ from pullback.condition, Scheme.Hom.comp_appTop,
      ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality, Category.assoc]
  have h2 : pr.appTop (f.appTop ((Scheme.ΓSpecIso (.of R)).inv r)) = 0 := by
    have h4 := ConcreteCategory.congr_hom h1 r
    simp only [ConcreteCategory.comp_apply] at h4
    refine h4.trans ?_
    have h5 : (CommRingCat.ofHom (Ideal.Quotient.mk (I ^ (e + 1)))) r = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 hr
    rw [h5, map_zero, map_zero]
  have nat := pr.naturality (homOfLE (le_top : U.1 ≤ ⊤)).op
  have h3 := ConcreteCategory.congr_hom nat (f.appTop ((Scheme.ΓSpecIso (.of R)).inv r))
  simp only [ConcreteCategory.comp_apply] at h3
  change pr.app U.1 (X.presheaf.map (homOfLE (le_top : U.1 ≤ ⊤)).op
    (f.appTop ((Scheme.ΓSpecIso (.of R)).inv r))) = 0
  refine h3.trans ?_
  erw [h2, map_zero]

-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PolySes.tr_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T18:07:13.527763+00:00
-- url     : https://prove2.me/submissions/85d71f7a-6991-4b8f-8f43-1fb1980a2f25

import Mathlib
import Definitions.hex_cd.hex_3d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalisationLadders_CriterionTruncation
import Definitions.hex_6d.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiltrationCriticalComparisonMap
import Theorems.hex_63.hex_f6.Thm_CrystallineSemistableComparison_Pb_Cut_frame_shift_domain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] CrystallineSemistableComparison.Pb.Cut.frame_shift_domain



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
noncomputable section
open CategoryTheory CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PolySes
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {Φ : PDF R C}
namespace GlobalTheory.CompanionTheory.PolySes
theorem _root_.solution {T T' : C} (φ : T ⟶ T') (t : Φ.A.obj T') (n : ℕ) (y : Φ.A.obj T) :
    tr φ t (Finsupp.single n y) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, Finsupp.single p.1 ((Φ.A.map φ).hom y * Φ.dp p.2 t) := by
  simp [tr]
end GlobalTheory.CompanionTheory.PolySes

-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.OmBridge.algebraMap_sec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T02:21:42.329872+00:00
-- url     : https://prove2.me/submissions/86c337d1-1204-4424-9b8d-a82e6c299a6c

import Mathlib
import Definitions.hex_be.hex_03.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_CechDifferentialPullback_Bridge
import Definitions.hex_d4.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormsToCechSmul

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
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.OmBridge
open GlobalTheory.HodgeCoh GlobalTheory.CechDR
variable {K : Type} [Field K] {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K))
namespace GlobalTheory.CompanionTheory.OmBridge
theorem _root_.solution (W : X.Opens) (r : K) :
    letI := algΓ q
    algebraMap K (Sec q W) r = restrictTop W (algebraMap K Γ(X, ⊤) r) := by
  letI := algΓ q
  change ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ q.appLE ⊤ W le_top).hom r =
    (((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ q.appTop) ≫ X.presheaf.map (homOfLE le_top).op).hom r
  congr 2
end GlobalTheory.CompanionTheory.OmBridge

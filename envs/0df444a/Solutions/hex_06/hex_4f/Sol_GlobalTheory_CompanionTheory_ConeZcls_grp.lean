-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ConeZcls.grp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T10:43:40.851154+00:00
-- url     : https://prove2.me/submissions/7afae237-986d-4919-9af4-89bd1fcf768e

import Mathlib
import Definitions.hex_34.hex_12.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_Precomp
import Definitions.hex_6e.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TruncatedLogMultiplicative
import Definitions.hex_b3.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeLiftRatioMemIdeal
import Definitions.hex_6e.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeCocycleClassIndependent
import Theorems.hex_0c.hex_fb.Thm_GlobalTheory_CompanionTheory_ConeZcls_grpA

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
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConeZcls
variable {K : Type} [Field K] {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of K)} {C : Type 1} [Category.{0} C]
  {g : C ⥤ Thick (smFun X q)} {D : E.LineData X}
namespace GlobalTheory.CompanionTheory.ConeZcls
theorem _root_.solution {G : Type} [CommGroup G] (a b c d p q r t v : G) :
    a * p * r⁻¹ = (c * q * t⁻¹) * (a * b * c⁻¹ * d⁻¹) * (p * d * q⁻¹ * v⁻¹) * (r * b * t⁻¹ * v⁻¹)⁻¹ :=
  @grpA (Additive G) _ a b c d p q r t v
end GlobalTheory.CompanionTheory.ConeZcls

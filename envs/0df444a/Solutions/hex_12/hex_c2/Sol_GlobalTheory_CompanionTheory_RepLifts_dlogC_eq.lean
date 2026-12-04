-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RepLifts.dlogC_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T18:34:15.495376+00:00
-- url     : https://prove2.me/submissions/60558c1e-74ba-4f40-9b1f-790a837bd935

import Mathlib
import Definitions.hex_d9.hex_cb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_ZeroC
import Definitions.hex_01.hex_2f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GlobalSerreRelations_GlobSerreSt
import Definitions.hex_86.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RepUnique
import Definitions.hex_6e.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeCocycleClassIndependent
import Definitions.hex_e4.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CupListRepresentativeOfForms
import Definitions.hex_05.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechDOneZero
import Definitions.hex_d0.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StCocycle
import Definitions.hex_9d.hex_31.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitLogRepresentativeCompat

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
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb GlobalTheory.CompanionTheory.ConeLocal
open GlobalTheory.CatH (face toLast)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RepLifts
open GlobalTheory.CompanionTheory.CupRep
variable {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of K)}
  {Q : ObjectProperty (Thick (smFun X q))}
open GlobalTheory.CompanionTheory.ConeZcls
namespace GlobalTheory.CompanionTheory.RepLifts
theorem _root_.solution (s : ℕ) (v : ∀ T : Q.FullSubcategory, T.obj.Bˣ) (σ : ComposableArrows Q.FullSubcategory 1) :
    (show (σ.obj (Fin.last 1)).obj.B from dlogC Q s (fun T => (v T : T.obj.B)) σ) =
      lg s v (σ.map (homOfLE (Fin.zero_le (Fin.last 1)))) := by
  have e : Ring.inverse ((σ.map (homOfLE (Fin.zero_le (Fin.last 1)))).hom.φ (v (σ.obj 0) : (σ.obj 0).obj.B)) =
      (((Units.map (σ.map (homOfLE (Fin.zero_le (Fin.last 1)))).hom.φ.toMonoidHom (v (σ.obj 0)))⁻¹ :
        (σ.obj (Fin.last 1)).obj.Bˣ) : (σ.obj (Fin.last 1)).obj.B) :=
    Ring.inverse_unit (Units.map (σ.map (homOfLE (Fin.zero_le (Fin.last 1)))).hom.φ.toMonoidHom (v (σ.obj 0)))
  change plogK _ s (_ * Ring.inverse _ - 1) = _
  rw [e]
  rfl
end GlobalTheory.CompanionTheory.RepLifts

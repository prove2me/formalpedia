-- Prove2me | Definitions.hex_d9.hex_cb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_ZeroC
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_ZeroC
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-02T10:42:20.646266+00:00
-- url     : https://prove2.me/theorems/d9cb9c1e-118e-5b01-a4c6-a380859435e4
-- title:
--   Zero C
-- statement:
--   Definitions and structural lemmas for Zero C, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/ConeSectionRestriction/ZeroC.lean

import Mathlib
import Definitions.hex_c5.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_LocDefs
import Theorems.hex_59.hex_ef.Thm_CrystallineSemistableComparison_Pb_ks_in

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
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris DividedPowers
namespace CrystallineSemistableComparison.Pb
variable {K : Type} [CommRing K] {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of K)}
def addC (Q : ObjectProperty (Thick (smFun X q))) (ĝ : ∀ T : Q.FullSubcategory, T.obj.B) : CH.Cn (CH.modF (sP Q).A) 1 :=
  fun σ => (show (σ.obj (Fin.last 1)).obj.B from
    ĝ (σ.obj (Fin.last 1)) - (σ.map (homOfLE (Fin.zero_le (Fin.last 1)))).hom.φ (ĝ (σ.obj 0)))
def zeroC (Q : ObjectProperty (Thick (smFun X q))) (ĝ : ∀ T : Q.FullSubcategory, T.obj.B) : CH.Cn (CH.modF (sP Q).A) 0 :=
  fun σ => (show (σ.obj (Fin.last 0)).obj.B from ĝ (σ.obj (Fin.last 0)))
def xdtC (s : ℕ) (V : X.Opens) {d : ℕ} (t : Fin d → Γ(X, V)) (x : Γ(X, V)) : CH.Cn (CH.modF (sP (KS q s {V})).A) d :=
  (CH.mulP (sP (KS q s {V})).A).cupC (Nat.zero_add d)
    (zeroC _ fun T => liftV T.obj (ks_in q s V T.obj T.property) x)
    (cupListC (sP (KS q s {V})).A fun k => addC _ fun T => liftV T.obj (ks_in q s V T.obj T.property) (t k))
end CrystallineSemistableComparison.Pb



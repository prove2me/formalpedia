-- Prove2me | solution 1 for Formalism.L2.SG.Pf.phInf_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T18:52:06.868658+00:00
-- url     : https://prove2.me/submissions/2151faee-8054-46f1-a2b0-e69a32cb2a88

import Mathlib
import Definitions.hex_7d.hex_56.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_RowsDef
import Definitions.hex_32.hex_42.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_UnitaryRepUnimodularOfFiniteVolume
import Definitions.hex_4a.hex_81.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_PjStarProj
import Definitions.hex_51.hex_28.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_RowsProj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField
open scoped InnerProductSpace
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open Formalism.MainNotions.S Formalism.L2.SG.ProjRows Formalism.L2.SG.RowsDef
variable (I : AutInst) {H : InfinitePlace I.F → Type} [∀ v, NormedAddCommGroup (H v)]
  [∀ v, InnerProductSpace ℂ (H v)] {σ : ∀ v, Matrix (Fin I.n) (Fin I.n) ℂ → (H v →L[ℂ] H v)}
  {dv : InfinitePlace I.F → ℝ} {w : ∀ v, H v}
namespace Formalism.L2.SG.Pf
theorem _root_.solution (hL : ∀ v, Integrable (phLoc (ε := I.ε v) (σ v) (w v) (dv v)) (Formalism.REAL.muG (I.ε v))) :
    Integrable (phInf I σ w dv) (muInf I) := by
  have heq : phInf I σ w dv = fun g => ∏ v, phLoc (ε := I.ε v) (σ v) (w v) (dv v) (g v) := by
    funext g
    show ((∏ v, dv v : ℝ) : ℂ) * star (∏ v, ⟪w v, σ v (umat (g v)) (w v)⟫_ℂ) =
      ∏ v, ((dv v : ℂ) * star ⟪w v, σ v (umat (g v)) (w v)⟫_ℂ)
    rw [Finset.prod_mul_distrib, Complex.ofReal_prod, star_prod]
  rw [heq]
  exact Integrable.fintype_prod_dep (f := fun v => phLoc (ε := I.ε v) (σ v) (w v) (dv v))
    (μ := fun v => Formalism.REAL.muG (I.ε v)) hL
end Formalism.L2.SG.Pf

-- Prove2me | solution 1 for GlobalTheory.RowsOrb.Uniq.cod_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T01:21:02.035533+00:00
-- url     : https://prove2.me/submissions/4c4b2e3b-5099-4915-8cff-5c45fb620668

import Mathlib
import Definitions.hex_a5.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HbApply
import Definitions.hex_63.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowsEqOfStabilizerConjugateLattices
import Theorems.hex_58.hex_3c.Thm_GlobalTheory_RowsOrb_Uniq_cod_val
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RowsOrb GlobalTheory.RowsOrb.Uniq
variable {K V : Type} [Field K] [StarRing K] [AddCommGroup V] [Module K V]
  {h : V →ₗ⋆[K] V →ₗ[K] K} {r : ℕ} {e fY f1 f2 : Fin r → V} {W : Submodule K V}
namespace GlobalTheory.RowsOrb.Uniq
theorem _root_.solution (hcod : ∀ v, P h e fY (pi h e f1 v) ∈ W) {v : V} (hv : pi h e f1 v = 0) :
    LinearMap.codRestrict W (P h e fY ∘ₗ pi h e f1) hcod v = 0 :=
  Subtype.ext (by rw [cod_val, hv, map_zero]; rfl)
end GlobalTheory.RowsOrb.Uniq

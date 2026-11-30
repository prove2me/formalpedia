-- Prove2me | solution 1 for PI.MassDataKppVolLemmas.Steps_main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:26:34.889396+00:00
-- url     : https://prove2.me/submissions/d83c9f72-20dd-4b8d-b083-6edb473f76d4

import Mathlib
import Definitions.hex_30.hex_a3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_MassDataInst
import Definitions.hex_9b.hex_eb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_MassDataKppVolOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.MassDataKppVolLemmas
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.TypedSets MeasureTheory NumberField
  IsDedekindDomain Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge
open scoped ENNReal
variable {D : D7} (X : HidaSetting D) (hb : AdBridgeIso X.B.I)
namespace PI.MassDataKppVolLemmas
theorem _root_.solution (h1 : GlobIdx X hb) (h2 : LocIdx X hb) (h3 : LocPos X hb) (h4 : IdxProd X hb) :
    (X.measG.μGf (KfS X : Set (HA (Af X.B.I.F) X.B.I.cm.sig X.B.I.J))).toReal /
        (∏ p : TypX X, (X.measG.μGv p.1 (Kv X.B.I.cm.sig X.B.I.J (lamS X) p.1)).toReal) *
        ∏ p : TypX X, (X.measG.μGv p.1 (compSet X.B.I.cm.sig X.B.I.J (levelUnitary X hb) p.1)).toReal =
      (X.measG.μGf (levelUnitary X hb)).toReal := by
  have hne : ∀ p : TypX X,
      (X.measG.μGv p.1 (compSet X.B.I.cm.sig X.B.I.J (levelUnitary X hb) p.1)).toReal ≠ 0 := fun p =>
    (ENNReal.toReal_pos (h3 p).1.ne' (h3 p).2.1.ne).ne'
  have hg : gIdx X hb ≠ 0 := by
    rw [h4]
    exact Finset.prod_ne_zero_iff.mpr fun p _ => (h3 p).2.2
  have hprod : ∏ p : TypX X, (X.measG.μGv p.1 (Kv X.B.I.cm.sig X.B.I.J (lamS X) p.1)).toReal =
      (gIdx X hb : ℝ) *
        ∏ p : TypX X, (X.measG.μGv p.1 (compSet X.B.I.cm.sig X.B.I.J (levelUnitary X hb) p.1)).toReal := by
    rw [h4, Nat.cast_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [h2 p (h3 p).2.2, ENNReal.toReal_mul, ENNReal.toReal_natCast]
  have hP : ∏ p : TypX X,
      (X.measG.μGv p.1 (compSet X.B.I.cm.sig X.B.I.J (levelUnitary X hb) p.1)).toReal ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p _ => hne p
  have hG : (gIdx X hb : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg
  rw [hprod, h1 hg, ENNReal.toReal_mul, ENNReal.toReal_natCast, mul_div_mul_left _ _ hG,
    div_mul_cancel₀ _ hP]
end PI.MassDataKppVolLemmas

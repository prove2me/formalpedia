-- Prove2me | solution 1 for GlobalTheory.KummerMove.ratio_eq_one_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T11:21:13.425969+00:00
-- url     : https://prove2.me/submissions/9df497d1-a00b-4720-b4d6-8eb42e531634

import Mathlib
import Definitions.hex_4a.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemSpanOfPowMul
import Definitions.hex_60.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormPowRamifiedUniformizerFieldZpow
import Definitions.hex_8c.hex_57.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGaloisElementMovingTiltedUniformizer
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Reformulated.AutPerF.PFlat.div_self



set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.KummerMove
variable {l : ℕ} [hl : Fact l.Prime]
variable {e : ℕ} [NeZero e]
namespace GlobalTheory.KummerMove
theorem _root_.solution (ϖ : PiSys l e) (g : GQ l) (j : ℕ) : ϖ.ratio g j = 1 ↔ g (ϖ.seq j) = ϖ.seq j := by
  constructor
  · intro h
    have h1 := congrArg Subtype.val h
    rw [PiSys.coe_ratio, OneMemClass.coe_one, ← map_one (algebraMap (Om l) ℂ_[l])] at h1
    have h2 := (algebraMap (Om l) ℂ_[l]).injective h1
    rwa [div_eq_one_iff_eq (ϖ.seq_ne_zero j)] at h2
  · intro h
    refine Subtype.ext ?_
    rw [PiSys.coe_ratio, h, div_self (ϖ.seq_ne_zero j), map_one, OneMemClass.coe_one]
end GlobalTheory.KummerMove

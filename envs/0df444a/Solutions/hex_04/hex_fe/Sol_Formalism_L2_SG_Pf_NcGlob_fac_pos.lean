-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcGlob.fac_pos
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-03T20:10:54.052289+00:00
-- url     : https://prove2.me/submissions/9b0d4c0b-888e-4e4d-a1fd-d9f58ae520fe

import Mathlib
import Definitions.hex_d6.hex_f6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcArithG
import Definitions.hex_0a.hex_65.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_HasProdFiniteSupport
import Definitions.hex_52.hex_72.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcGlob
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcGlob
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge
  Formalism.L2.SG.LocVol Formalism.L2.SG.MassDataConc Formalism.L2.SG.TypedSets Formalism.L2.SG.Sub Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory NumberField
  Formalism.L2.SG.Pf.HasProdFiniteSupport Formalism.L2.SG.Pf.NcVal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D)
theorem solution (i : ℕ) (hi : 1 ≤ i) (v : PlX X) : 0 < fac X i v := by
  unfold fac
  have hN : (1:ℝ) < ((Ideal.absNorm v.asIdeal : ℕ) : ℝ) := by
    have h0 : Ideal.absNorm v.asIdeal ≠ 0 := by
      rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
    have h1 : Ideal.absNorm v.asIdeal ≠ 1 := by
      rw [Ne, Ideal.absNorm_eq_one_iff]; exact v.isPrime.ne_top
    exact_mod_cast (by omega : 1 < Ideal.absNorm v.asIdeal)
  have he : |((etaV (E := X.B.I.E) v : ℤ) : ℝ)| = 1 := by
    unfold etaV; split_ifs <;> simp
  rw [sub_pos, div_lt_one (by positivity)]
  calc ((etaV (E := X.B.I.E) v : ℤ) : ℝ) ^ i ≤ |((etaV (E := X.B.I.E) v : ℤ) : ℝ) ^ i| := le_abs_self _
    _ = 1 := by rw [abs_pow, he, one_pow]
    _ < _ := one_lt_pow₀ hN (by omega)

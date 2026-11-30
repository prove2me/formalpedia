-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.PhiData.map_p
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:25:05.627239+00:00
-- url     : https://prove2.me/submissions/082fcec1-c045-4257-8d7b-0d12354e9ff0

import Definitions.hex_39.hex_01.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_P2PowMemSpanCUniformizerPowP1PowMulXPow
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Definitions.hex_f4.hex_fa.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ConstantLeRpowOfThreeLe
import Theorems.hex_43.hex_c4.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_PhiData_p_succ
import Theorems.hex_6d.hex_01.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_WeierS_subst_X


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries
open PowerSeries
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
variable {l : ℕ} [Fact l.Prime] (P : PhiData O l)
namespace Formalism.MainNotions.N.FrobeniusPowerSeries
namespace PhiData
theorem _root_.solution (s : ℕ) : ∃ w : (IsLocalRing.ResidueField O)⟦X⟧, IsUnit w ∧
    (P.p s).map (IsLocalRing.residue O) = w * X ^ (l ^ s) := by
  have hl : l ≠ 0 := (Fact.out : l.Prime).ne_zero
  have ha : HasSubst ((P.u * X ^ l).map (IsLocalRing.residue O)) := by
    rw [map_mul, map_pow, map_X]
    exact (HasSubst.X_pow hl).mul_right
  have hu' : IsUnit (P.u.map (IsLocalRing.residue O)) := P.hu.map _
  induction s with
  | zero =>
    exact ⟨1, isUnit_one, by simp [PhiData.p]⟩
  | succ s ih =>
    obtain ⟨w, hw, hmap⟩ := ih
    refine ⟨subst ((P.u * X ^ l).map (IsLocalRing.residue O)) w *
      (P.u.map (IsLocalRing.residue O)) ^ (l ^ s), ?_, ?_⟩
    · refine IsUnit.mul ?_ (hu'.pow _)
      have := hw.map (substAlgHom (R := IsLocalRing.ResidueField O) ha)
      rwa [coe_substAlgHom] at this
    · rw [P.p_succ, P.hred, hmap, subst_mul ha, subst_pow ha, subst_X ha, map_mul, map_pow,
        map_X, mul_pow, ← pow_mul, ← pow_succ']
      ring
end PhiData
end Formalism.MainNotions.N.FrobeniusPowerSeries

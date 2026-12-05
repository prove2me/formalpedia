-- Prove2me | solution 1 for GlobalTheory.WeilDeligne.InertiaSplit.exp_apply_of_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:12:09.397184+00:00
-- url     : https://prove2.me/submissions/bd996af0-fce5-4ede-8fb0-cfd0788aae45

import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_6e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeilDeligneParamMonodromyEqZeroIff
import Definitions.hex_60.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EqAlgebraMapOfCharpoly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial Module IsNilpotent
open GlobalTheory GlobalTheory.WeilDeligne GlobalTheory.WeilDeligne.InertiaSplit
variable {l : ℕ} [Fact l.Prime]
theorem solution (ι : Qbar l ≃+* ℂ) {n : Type} [Fintype n] [DecidableEq n]
    {M : Matrix n n (Qbar l)} (hM : IsNilpotent M) {v : n → ℂ} (hv : toEndC ι M v = 0) :
    toEndC ι (exp M) v = v := by
  obtain ⟨k, hk⟩ := hM
  rw [exp_eq_sum (k := k + 1) (pow_eq_zero_of_le (Nat.le_succ k) hk), Finset.sum_range_succ', map_add,
    map_sum, LinearMap.add_apply, LinearMap.sum_apply, Finset.sum_eq_zero]
  · simp
  · intro i _
    rw [map_rat_smul, LinearMap.smul_apply, map_pow, _root_.pow_succ, Module.End.mul_apply, hv, map_zero,
      smul_zero]

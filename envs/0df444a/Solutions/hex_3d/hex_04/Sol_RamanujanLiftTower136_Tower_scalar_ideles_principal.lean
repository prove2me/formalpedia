-- Prove2me | solution 1 for RamanujanLiftTower136.Tower.scalar_ideles_principal
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:52:49.991694+00:00
-- url     : https://prove2.me/submissions/4f039113-24c9-43f6-90d9-f6d548de320a

import Definitions.hex_cc.hex_41.Def_RLT136_LibA
import Mathlib.RingTheory.DedekindDomain.Factorization

namespace RamanujanLiftTower136.Tower.VL136
open RamanujanLiftTower136.Tower IsDedekindDomain FractionalIdeal

theorem exists_valuations (e : Place →₀ ℤ) :
    ∃ b : F, b ≠ 0 ∧ ∀ R : Place, R.valuation F b = WithZero.exp (-(e R)) := by
  classical
  set I : FractionalIdeal (nonZeroDivisors OF) F :=
    e.prod (fun R k => (R.asIdeal : FractionalIdeal (nonZeroDivisors OF) F) ^ k) with hIdef
  have hI : I ≠ 0 := by
    rw [hIdef, Finsupp.prod]
    exact Finset.prod_ne_zero_iff.mpr fun R _ => zpow_ne_zero _ (coeIdeal_ne_zero.mpr R.ne_bot)
  obtain ⟨a, J, ha, hIJ⟩ := exists_eq_spanSingleton_mul I
  have hJ : J ≠ ⊥ := by
    rintro rfl; apply hI; rw [hIJ]; simp
  obtain ⟨y, hy0, hJy⟩ := principal_of_ne_bot J hJ
  have hinj : Function.Injective (algebraMap OF F) := IsFractionRing.injective OF F
  have ha' : algebraMap OF F a ≠ 0 := (map_ne_zero_iff _ hinj).mpr ha
  have hy' : algebraMap OF F y ≠ 0 := (map_ne_zero_iff _ hinj).mpr hy0
  refine ⟨algebraMap OF F y / algebraMap OF F a, div_ne_zero hy' ha', fun R => ?_⟩
  have hcount := count_finsuppProd F R e
  rw [← hIdef, count_well_defined F R hI hIJ, hJy] at hcount
  rw [Valuation.map_div, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_if_neg _ hy0,
    HeightOneSpectrum.intValuation_if_neg _ ha, ← WithZero.exp_sub, ← hcount]
  congr 1
  ring

end RamanujanLiftTower136.Tower.VL136

open RamanujanLiftTower136.Tower in
theorem solution :
    ∀ e : Place →₀ ℤ, ∃ b : F, b ≠ 0 ∧ ∀ R : Place, R.valuation F b = WithZero.exp (-(e R)) :=
  RamanujanLiftTower136.Tower.VL136.exists_valuations

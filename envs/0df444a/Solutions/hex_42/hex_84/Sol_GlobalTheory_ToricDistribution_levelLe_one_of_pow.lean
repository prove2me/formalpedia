-- Prove2me | solution 1 for GlobalTheory.ToricDistribution.levelLe_one_of_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T09:00:50.232848+00:00
-- url     : https://prove2.me/submissions/1dcd3617-2da6-4b95-9dea-f3afdec8db86

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_18.hex_06.Def_Formalism_PairingDivisors_StatementA
import Definitions.hex_cc.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsFinSetSplitPlacesCoprimeConductor
import Definitions.hex_ce.hex_67.Def_Development_AbelianVarietyTheory_BlockTheory_AdelicCMFields_UnitaryHeckeCharacterIdele
import Definitions.hex_30.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPlaceOverMoveValConjPl
import Definitions.hex_af.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedPowSubOneLtOne
import Definitions.hex_da.hex_84.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsProdInfMulFinPart
import Definitions.hex_7d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostCmData
import Definitions.hex_aa.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSplitPlOfTwoMem
import Definitions.hex_1b.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeLEntireAndNonzeroAtOneHolds
import Definitions.hex_11.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ResFinEqOneOfAway
import Theorems.hex_88.hex_7f.Thm_GlobalTheory_ToricDistribution_Corr_pow
import Theorems.hex_29.hex_a8.Thm_Formalism_BasicNotions_HNeZero_ne_one
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_26.hex_29.Thm_GlobalTheory_Mem_UnrAe_exists_levelLe
import Theorems.hex_49.hex_62.Thm_GlobalTheory_Mem_UnrAe_isUnitAt_pow
import Theorems.hex_2a.hex_49.Thm_GlobalTheory_Mem_WildChar_val_pow_pow_sub_one_le
import Theorems.hex_e3.hex_eb.Thm_GlobalTheory_Mem_WildChar_valued_algebraMap_lt_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.BasicNotions GlobalTheory.HeckeGal
open GlobalTheory.AntiRamConj GlobalTheory.Mem.Chr
open GlobalTheory GlobalTheory.ToricDistribution
variable {E : Type} [Field E] [NumberField E] {χ : HChar E} {m : ℕ}
namespace GlobalTheory.ToricDistribution
theorem _root_.solution {l n : ℕ} (hl : l.Prime) (h : ∀ x, χ.1 x ^ (l ^ n) = 1) {P : HeightOneSpectrum (𝓞 E)}
    (hP : ((l : ℕ) : 𝓞 E) ∉ P.asIdeal) : χ.LevelLe P 1 := by
  intro x hx hx1
  obtain ⟨a, ha⟩ := GlobalTheory.Mem.UnrAe.exists_levelLe χ P
  obtain ⟨b, M, hM, hNM⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (show Ideal.absNorm P.asIdeal ≠ 0 from fun h => P.ne_bot (Ideal.absNorm_eq_zero_iff.mp h)) l hl.ne_one
  have hmem : ((M : ℕ) : 𝓞 E) ∈ P.asIdeal := by
    have h := Ideal.absNorm_mem P.asIdeal
    rw [hNM, Nat.cast_mul, Nat.cast_pow] at h
    exact (P.isPrime.mem_or_mem h).resolve_left fun h' => hP (P.isPrime.mem_of_pow_mem b h')
  have hlt : Valued.v ((M : ℕ) : P.adicCompletion E) < 1 := by
    rw [← map_natCast (algebraMap (𝓞 E) (P.adicCompletion E)), GlobalTheory.Mem.WildChar.valued_algebraMap_lt_one]
    exact hmem
  have h3 := ha _ (GlobalTheory.Mem.UnrAe.isUnitAt_pow hx (M ^ a)) (by
    rw [Units.val_pow_eq_pow_val]
    refine GlobalTheory.Mem.WildChar.val_pow_pow_sub_one_le _ (le_of_eq hx) (hx1.trans_lt ?_) hlt a
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
    norm_num)
  rw [map_pow] at h3
  have h4 : χ.loc P x ^ (l ^ n) = 1 := h _
  have hc : Nat.Coprime (l ^ n) (M ^ a) := Nat.Coprime.pow _ _ ((Nat.Prime.coprime_iff_not_dvd hl).2 hM)
  rw [← pow_one (χ.loc P x), ← hc.gcd_eq_one]
  exact pow_gcd_eq_one.2 ⟨h4, h3⟩
end GlobalTheory.ToricDistribution

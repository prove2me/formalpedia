-- Prove2me | solution 1 for GlobalTheory.UniLevelIndex.prime_dvd_card_residue
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:21:29.124234+00:00
-- url     : https://prove2.me/submissions/b7fde488-65c2-4f6d-ae67-13b373514a38

import Mathlib
import Definitions.hex_60.hex_11.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitPlaceHeckeOperatorScalarOnSpherical
import Definitions.hex_d1.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitaryFiniteAdelesSplitPlaceDecomposition
import Definitions.hex_18.hex_a5.Def_Formalism_LocalToGlobal_GaloisLevelStructure_DefsLevel
import Definitions.hex_ce.hex_b6.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_GlintPrincRelIndexNeZero
import Definitions.hex_e3.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PinsCardIndexRanks
import Definitions.hex_17.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RelIndexLevelUnipotentCoprimePrime
import Theorems.hex_61.hex_97.Thm_P2M_GlobalTheory_UniLevelIndex_residue_eq_zero_iff__9af7069b6803

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.Aut Formalism.L2
open Formalism.AUTREP (GAf)
noncomputable section
open GlobalTheory GlobalTheory.UniLevelIndex
open IsDedekindDomain.HeightOneSpectrum
variable {L : Type} [Field L] [NumberField L] [IsCMField L]
local notation3 "L⁺" => NumberField.maximalRealSubfield L
theorem solution (v : HeightOneSpectrum (𝓞 (NumberField.maximalRealSubfield L))) {p : ℕ} (hp : p.Prime)
    (hv : ((p : ℕ) : 𝓞 L⁺) ∈ v.asIdeal) [Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers L⁺))] :
    p ∣ Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers L⁺)) := by
  classical
  letI := Fintype.ofFinite (IsLocalRing.ResidueField (v.adicCompletionIntegers L⁺))
  have h0 : ((p : ℕ) : IsLocalRing.ResidueField (v.adicCompletionIntegers L⁺)) = 0 := by
    have : (IsLocalRing.residue (v.adicCompletionIntegers L⁺))
        (algebraMap (𝓞 L⁺) (v.adicCompletionIntegers L⁺) ((p : ℕ) : 𝓞 L⁺)) = 0 := by
      rw [residue_eq_zero_iff', algebraMap_adicCompletionIntegers_apply,
        adicCompletion.valued_coe (K := L⁺) (v := v), valuation_of_algebraMap]
      exact (intValuation_lt_one_iff_mem v _).2 hv
    simpa using this
  have h1 : ringChar (IsLocalRing.ResidueField (v.adicCompletionIntegers L⁺)) = p :=
    (hp.eq_one_or_self_of_dvd _ (ringChar.dvd h0)).resolve_left CharP.ringChar_ne_one
  have h2 := ringChar.dvd (FiniteField.cast_card_eq_zero (IsLocalRing.ResidueField (v.adicCompletionIntegers L⁺)))
  rw [h1, ← Nat.card_eq_fintype_card] at h2
  exact h2

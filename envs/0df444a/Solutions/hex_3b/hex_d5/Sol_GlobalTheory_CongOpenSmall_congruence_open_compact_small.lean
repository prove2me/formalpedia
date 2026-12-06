-- Prove2me | solution 1 for GlobalTheory.CongOpenSmall.congruence_open_compact_small
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:22:45.314436+00:00
-- url     : https://prove2.me/submissions/69532aa2-42b9-409a-a5b2-ff31cf613fc5

import Mathlib
import Definitions.hex_3a.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PolyApproxZeroPadic
import Definitions.hex_d9.hex_47.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousMapPFin
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_29.hex_29.Def_ReciprocityTheory_GeneralLinearIntegers_AlgebraMapIntMemOint
import Definitions.hex_45.hex_54.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdicCompletionCongruenceSubgroupsOpenCompactSmal
import Theorems.hex_6e.hex_d5.Thm_GlobalTheory_CongOpenSmall_eventually_cong_subset
import Theorems.hex_00.hex_0d.Thm_GlobalTheory_CongOpenSmall_isCompact_cong
import Theorems.hex_5f.hex_86.Thm_GlobalTheory_CongOpenSmall_isOpen_cong
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.CongOpenSmall
theorem solution : ∀ (E : Type) [Field E] [NumberField E] (w : HeightOneSpectrum (𝓞 E)) (a l : ℕ), l.Prime → (l : 𝓞 E) ∈ w.asIdeal → (∀ m : ℕ, IsOpen (((Matrix.GeneralLinearGroup.map (n := Fin a) (Ideal.Quotient.mk (Ideal.span {(l : w.adicCompletionIntegers E) ^ m}))).ker.map (Matrix.GeneralLinearGroup.map (algebraMap (w.adicCompletionIntegers E) (w.adicCompletion E))) : Subgroup (GL (Fin a) (w.adicCompletion E))) : Set (GL (Fin a) (w.adicCompletion E))) ∧ IsCompact (((Matrix.GeneralLinearGroup.map (n := Fin a) (Ideal.Quotient.mk (Ideal.span {(l : w.adicCompletionIntegers E) ^ m}))).ker.map (Matrix.GeneralLinearGroup.map (algebraMap (w.adicCompletionIntegers E) (w.adicCompletion E))) : Subgroup (GL (Fin a) (w.adicCompletion E))) : Set (GL (Fin a) (w.adicCompletion E)))) ∧ ∀ N ∈ nhds (1 : GL (Fin a) (w.adicCompletion E)), ∀ᶠ m : ℕ in Filter.atTop, (((Matrix.GeneralLinearGroup.map (n := Fin a) (Ideal.Quotient.mk (Ideal.span {(l : w.adicCompletionIntegers E) ^ m}))).ker.map (Matrix.GeneralLinearGroup.map (algebraMap (w.adicCompletionIntegers E) (w.adicCompletion E))) : Subgroup (GL (Fin a) (w.adicCompletion E))) : Set (GL (Fin a) (w.adicCompletion E))) ⊆ N := by
  intro E _ _ w a l hl hw
  have hchar : CharZero (w.adicCompletion E) :=
    charZero_of_injective_algebraMap (algebraMap E (w.adicCompletion E)).injective
  have hcoe : ((l : w.adicCompletionIntegers E) : w.adicCompletion E) = (l : w.adicCompletion E) := rfl
  have hl0 : ((l : w.adicCompletionIntegers E) : w.adicCompletion E) ≠ 0 := by
    rw [hcoe]; exact Nat.cast_ne_zero.2 hl.ne_zero
  have hv : Valued.v ((l : w.adicCompletionIntegers E) : w.adicCompletion E) < 1 := by
    have h : Valued.v (((algebraMap (𝓞 E) E (l : 𝓞 E) : E)) : w.adicCompletion E) =
        w.valuation E (algebraMap (𝓞 E) E (l : 𝓞 E)) :=
      HeightOneSpectrum.valuedAdicCompletion_eq_valuation' w _
    have h2 : w.valuation E (algebraMap (𝓞 E) E (l : 𝓞 E)) < 1 :=
      (HeightOneSpectrum.valuation_lt_one_iff_mem w _).mpr hw
    rw [← h] at h2
    have e : (((algebraMap (𝓞 E) E (l : 𝓞 E) : E)) : w.adicCompletion E) = ((l : ℕ) : w.adicCompletion E) := by
      rw [map_natCast]
      exact map_natCast (algebraMap E (w.adicCompletion E)) l
    rwa [e, ← hcoe] at h2
  have hm0 : ∀ m : ℕ, (((l : w.adicCompletionIntegers E) ^ m : w.adicCompletionIntegers E) : w.adicCompletion E) ≠ 0 :=
    fun m => by
      have : (((l : w.adicCompletionIntegers E) ^ m : w.adicCompletionIntegers E) : w.adicCompletion E) =
        ((l : w.adicCompletionIntegers E) : w.adicCompletion E) ^ m := rfl
      rw [this]; exact pow_ne_zero _ hl0
  exact ⟨fun m => ⟨isOpen_cong _ (hm0 m), isCompact_cong _ (hm0 m)⟩,
    fun N hN => eventually_cong_subset _ hv N hN⟩

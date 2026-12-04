-- Prove2me | solution 1 for GlobalTheory.LvT.Inh.ResFin.finite_residue
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T05:38:25.618591+00:00
-- url     : https://prove2.me/submissions/91d2201a-bee3-46eb-b19f-ca4feaea6159

import Mathlib
import Definitions.hex_c5.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemUnitOff
import Definitions.hex_20.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ResiduallyFiniteUnitOff
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Classical NumberField IsDedekindDomain Matrix GlobalTheory.LvT GlobalTheory.LvT.Inh
open Formalism.MainNotions.product_first_zeroth_parts (Ow ten blk CSpan IntSpan wSh)
open Formalism.L2.Col (conjPrime₂ PosStar hStd UF Sp)
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.Inh GlobalTheory.LvT.Inh.ResFin
namespace GlobalTheory.LvT.Inh.ResFin
theorem _root_.solution {K : Type} [Field K] [NumberField K] (Q : HeightOneSpectrum (𝓞 K)) :
    Finite (IsLocalRing.ResidueField (Q.valuation K).valuationSubring) := by
  let ι : 𝓞 K →+* (Q.valuation K).valuationSubring :=
    (algebraMap (𝓞 K) K).codRestrict (Q.valuation K).valuationSubring fun a => Q.valuation_le_one a
  have key : ∀ x : (Q.valuation K).valuationSubring,
      IsLocalRing.residue _ x = 0 ↔ Q.valuation K (x : K) < 1 := fun x => by
    rw [IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]
  let φ : 𝓞 K ⧸ Q.asIdeal →+* IsLocalRing.ResidueField (Q.valuation K).valuationSubring :=
    Ideal.Quotient.lift Q.asIdeal ((IsLocalRing.residue _).comp ι) fun a ha => by
      rw [RingHom.comp_apply, key]
      exact (Q.valuation_lt_one_iff_mem (K := K) a).2 ha
  haveI : Finite (𝓞 K ⧸ Q.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ Q.ne_bot
  refine Finite.of_surjective φ fun y => ?_
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
  obtain ⟨a, ha⟩ := Q.exists_valuation_sub_lt_of_integer (K := K) x.2 1
  refine ⟨Ideal.Quotient.mk _ a, ?_⟩
  change IsLocalRing.residue _ (ι a) = _
  rw [← sub_eq_zero, ← map_sub, key]
  exact ha
end GlobalTheory.LvT.Inh.ResFin

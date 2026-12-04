-- Prove2me | solution 1 for GlobalTheory.UnramEmb.nonempty_emb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T06:06:51.354107+00:00
-- url     : https://prove2.me/submissions/8b8f9d1e-8159-40ce-b74f-2f3b0d8c8ee6

import Mathlib
import Definitions.hex_33.hex_a2.Def_Formalism_SharpRestriction_Divisibility_WeightThresholdDefs
import Definitions.hex_96.hex_a8.Def_Formalism_LocalToGlobal_LatticeGeometry_CmTypeMeetsConjugatePair
import Definitions.hex_d4.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPlTieOfInertCore
import Definitions.hex_2f.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEmbCompEq
import Theorems.hex_2a.hex_c3.Thm_Formalism_BasicNotions_mem_of_liesOver
import Theorems.hex_5a.hex_5c.Thm_Formalism_BasicNotions_span_prime_isMaximal
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_65.hex_87.Thm_GlobalTheory_GO_PlWitt_exists_good


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.DegreeFormula NumberField IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.UnramEmb
namespace GlobalTheory.UnramEmb
theorem _root_.solution (E : Type) [Field E] [NumberField E] (p : ℕ) [hp : Fact p.Prime]
    (h : ¬ (p : ℤ) ∣ discr E) : Nonempty (E →+* KW p) := by
  have := span_prime_isMaximal p hp.out
  obtain ⟨P, hP, hPo⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 E) (Ideal.span {(p : ℤ)})
  have hpP : (p : 𝓞 E) ∈ P := mem_of_liesOver p P
  have hp0 : (p : 𝓞 E) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  let Q : HeightOneSpectrum (𝓞 E) := ⟨P, hP.isPrime, fun e => hp0 (by rwa [e, Ideal.mem_bot] at hpP)⟩
  have : Algebra.IsUnramifiedAt ℤ Q.asIdeal :=
    (not_dvd_discr_iff_forall_liesOver E (𝓞 E) (Nat.prime_iff_prime_int.1 hp.out)).1 h P hP hPo
  obtain ⟨n, i, -, -⟩ := GlobalTheory.GO.PlWitt.exists_good (p := p) Q hpP
  let a : GaloisField p n →ₐ[ZMod p] AlgebraicClosure (ZMod p) := IsAlgClosed.lift
  have hj : Function.Injective ((algebraMap (WittVector p (AlgebraicClosure (ZMod p))) (KW p)).comp
      (WittVector.map a.toRingHom)) :=
    (IsFractionRing.injective _ _).comp (WittVector.map_injective _ a.toRingHom.injective)
  exact ⟨(IsFractionRing.lift (K := GlobalTheory.GO.PlWitt.Qn p n) hj).comp i⟩
end GlobalTheory.UnramEmb

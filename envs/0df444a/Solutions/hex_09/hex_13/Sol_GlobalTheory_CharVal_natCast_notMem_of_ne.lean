-- Prove2me | solution 1 for GlobalTheory.CharVal.natCast_notMem_of_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T11:15:35.578261+00:00
-- url     : https://prove2.me/submissions/29c5c74a-cf8c-443b-9504-74c096145a3f

import Mathlib
import Definitions.hex_06.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MaxVSpanSingleton
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_ca.hex_55.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Places
import Definitions.hex_65.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormalFormAtPrime
import Definitions.hex_41.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AbsCharNotUnitary
import Definitions.hex_f9.hex_89.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsSupportedIdele
import Definitions.hex_2b.hex_70.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsPowLocKMulInf
import Definitions.hex_1b.hex_15.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RingHomEqOfComapEqUnramifiedDegreeOne
import Definitions.hex_74.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StarDetMulDetMem
import Definitions.hex_67.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MaxVDetLat
import Definitions.hex_f6.hex_03.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AbsNormSpanInvol
import Definitions.hex_da.hex_69.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsPowPrincipal
import Definitions.hex_d3.hex_29.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LocCharEqZpowMul
import Definitions.hex_5c.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SpanImageLeOf
import Definitions.hex_85.hex_81.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ConjPConjP
import Definitions.hex_a2.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsComapPrime
import Definitions.hex_61.hex_19.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CharacterValueAtT

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain WithZero
noncomputable section
open GlobalTheory GlobalTheory.CharVal
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions GlobalTheory.IndefiniteRowSideFullHecke.CharacterValuation
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
namespace GlobalTheory.CharVal
theorem _root_.solution {a p : ℕ} (ha : a.Prime) (hp : p.Prime) (h : a ≠ p)
    (w : HeightOneSpectrum (𝓞 E)) (hw : ((p : ℕ) : 𝓞 E) ∈ w.asIdeal) : ((a : ℕ) : 𝓞 E) ∉ w.asIdeal := by
  intro hT
  obtain ⟨x, y, e⟩ := Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes ha hp).2 h)
  apply one_notMem w
  have e' : (x : 𝓞 E) * (a : 𝓞 E) + (y : 𝓞 E) * (p : 𝓞 E) = 1 := by
    exact_mod_cast congrArg (Int.cast : ℤ → 𝓞 E) e
  rw [← e']
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hT) (Ideal.mul_mem_left _ _ hw)
end GlobalTheory.CharVal

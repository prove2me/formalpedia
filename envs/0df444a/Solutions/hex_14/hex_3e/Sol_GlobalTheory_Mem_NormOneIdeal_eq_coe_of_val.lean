-- Prove2me | solution 1 for GlobalTheory.Mem.NormOneIdeal.eq_coe_of_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T03:39:57.942517+00:00
-- url     : https://prove2.me/submissions/fca7b4db-9fa5-462d-a139-621717814cea

import Mathlib
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_fd.hex_71.Def_Formalism_LocalToGlobal_HermitianColumns_HermCols
import Definitions.hex_df.hex_1f.Def_Formalism_SharpRestriction_GlobalSchurBounds_TaylorLogMetric
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitaryTo
import Definitions.hex_52.hex_59.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitary
import Definitions.hex_31.hex_87.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsUniqueIdeleOfLinearEquivQuotientLocal
import Definitions.hex_ee.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemKDSupUnitIdlIff
import Definitions.hex_15.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OrdFNonnegOfIsInteger
import Definitions.hex_b0.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OrdSubDetSubSelfDual
import Definitions.hex_3d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteAdeleBaseChangeEquiv
import Definitions.hex_d6.hex_19.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPowEqSpanNormOne
import Definitions.hex_b1.hex_52.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpanValuationLe
import Definitions.hex_e0.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RelDetAdelicOfPinned
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.Mem.Chr
open GlobalTheory.Mem.Chr.IdlFact GlobalTheory.Mem.Chr.DetOrd WithZero
open scoped nonZeroDivisors TensorProduct
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.NormOneIdeal
variable {L : Type} [Field L] [NumberField L]
namespace GlobalTheory.Mem.NormOneIdeal
theorem _root_.solution {A : Submodule (𝓞 L) L} {I : FractionalIdeal (𝓞 L)⁰ L} (hI : I ≠ 0)
    (h1 : ∀ x ∈ A, ∀ w : HeightOneSpectrum (𝓞 L), w.valuation L x ≤ exp (-FractionalIdeal.count L w I))
    (h2 : ∀ w : HeightOneSpectrum (𝓞 L), ∃ x ∈ A, w.valuation L x = exp (-FractionalIdeal.count L w I)) :
    A = (I : Submodule (𝓞 L) L) := by
  have hle : A ≤ (I : Submodule (𝓞 L) L) := fun x hx => (GlobalTheory.Idele.mem_iff_valuation_le hI x).2 (h1 x hx)
  let J : FractionalIdeal (𝓞 L)⁰ L := ⟨A, FractionalIdeal.isFractional_of_le hle⟩
  have hJ : J ≠ 0 := by
    intro h0
    obtain ⟨m, hm⟩ := Ideal.exists_maximal (𝓞 L)
    obtain ⟨x, hx, e⟩ := h2 ⟨m, hm.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hm (RingOfIntegers.not_isField L)⟩
    have hx' : x ∈ J := hx
    rw [h0, FractionalIdeal.mem_zero_iff] at hx'
    rw [hx', map_zero] at e
    exact exp_ne_zero e.symm
  have : I ≤ J := GlobalTheory.Idele.le_of_count_le hI hJ fun w => by
    obtain ⟨x, hx, e⟩ := h2 w
    have := (GlobalTheory.Idele.mem_iff_valuation_le hJ x).1 hx w
    rw [e, exp_le_exp] at this
    omega
  exact le_antisymm hle this
end GlobalTheory.Mem.NormOneIdeal

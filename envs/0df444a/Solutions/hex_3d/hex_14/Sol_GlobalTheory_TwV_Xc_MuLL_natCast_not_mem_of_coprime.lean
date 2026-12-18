-- Prove2me | solution 1 for GlobalTheory.TwV.Xc.MuLL.natCast_not_mem_of_coprime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-17T23:41:48.265497+00:00
-- url     : https://prove2.me/submissions/bfc2c602-d377-4c01-aa0a-dc1dbb9143c2

import Mathlib
import Definitions.hex_80.hex_1c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsUnifAt
import Definitions.hex_3d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteAdeleBaseChangeEquiv
import Definitions.hex_e0.hex_68.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsNormOneIdeleOrderOneTrivialElsewhere
import Definitions.hex_e7.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GidxFacts
import Definitions.hex_2f.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeCharacterFiniteIdeleEqProdValuesZpowStatement
import Definitions.hex_85.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteAdeleIsoComponentZeroOfInfinitelyDivisibleStatement
import Definitions.hex_8b.hex_08.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsNatMulDivPowMemIntegralFiniteAdeleStatement
import Definitions.hex_a0.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsH90EqOneOffOfNormOneAtSplitPlaceStatement
import Definitions.hex_d3.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsNatCastCoprimeMemHeightOneSpectrumStatement
import Definitions.hex_5b.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_StepCharacterUniformizingIdeleMemCoeffField
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.G.KAat Formalism.MainNotions.G.CmpJ Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.L2.DIV Formalism.UG Formalism.L2.Ker Formalism.L2.G.Pend Formalism.L2.PairingIndexBounds.F Formalism.L2.KerInert GlobalTheory.TwV GlobalTheory.TwV.Xc TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.TwV GlobalTheory.TwV.Xc GlobalTheory.TwV.Xc.MuLL
open GlobalTheory.TwU (IsAdIso exists_isAdIso)
namespace GlobalTheory.TwV.Xc.MuLL
theorem _root_.solution {R : Type} [CommRing R] (I : Ideal R) (hI : I ≠ ⊤) (a b : ℕ) (hab : Nat.Coprime a b)
    (hb : ((b : ℕ) : R) ∈ I) : ((a : ℕ) : R) ∉ I := by
  intro ha
  obtain ⟨c, d, h⟩ := (Nat.isCoprime_iff_coprime.2 hab : IsCoprime (a : ℤ) (b : ℤ))
  have h' := congrArg (Int.cast : ℤ → R) h
  push_cast at h'
  apply hI
  rw [Ideal.eq_top_iff_one, ← h']
  exact add_mem (Ideal.mul_mem_left _ _ ha) (Ideal.mul_mem_left _ _ hb)
end GlobalTheory.TwV.Xc.MuLL

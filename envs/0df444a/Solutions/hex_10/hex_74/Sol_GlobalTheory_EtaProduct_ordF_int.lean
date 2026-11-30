-- Prove2me | solution 1 for GlobalTheory.EtaProduct.ordF_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T00:47:26.299529+00:00
-- url     : https://prove2.me/submissions/92bdb53a-7b12-4dfc-a16a-c61752ecfad6

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_c1.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnderEqIffConjPl
import Definitions.hex_77.hex_47.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EtaEqJacobiSym
import Definitions.hex_48.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsUnitNormOfIsCoprime
import Definitions.hex_f5.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_QuadraticCharProductFormulaCMHost

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host
open GlobalTheory GlobalTheory.EtaProduct
variable {F : Type} [Field F] [NumberField F]
variable (L : Type) [Field L] [NumberField L] [Algebra F L]
namespace GlobalTheory.EtaProduct
theorem _root_.solution (v : HeightOneSpectrum (𝓞 F)) (a : Fˣ) (y : 𝓞 F) (hy : (a : F) = y) :
    ordF v a = ((Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {y})).factors : ℕ) := by
  have hy0 : y ≠ 0 := by
    rintro rfl
    exact a.ne_zero hy
  unfold ordF
  rw [hy, HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_if_neg _ hy0,
    WithZero.log_exp, neg_neg]
end GlobalTheory.EtaProduct

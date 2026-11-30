-- Prove2me | solution 1 for GlobalTheory.MinorShiftJet.jetAt0_mul_X
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T06:31:01.714063+00:00
-- url     : https://prove2.me/submissions/13c84bd8-a287-4b2a-94a3-a3dabb809272

import Mathlib
import Definitions.hex_b8.hex_e5.Def_Formalism_LocalToGlobal_CharacterGerms_ContentLargeFromSupplies
import Definitions.hex_9e.hex_92.Def_Formalism_LocalToGlobal_CharacterGerms_ContentZeroAt
import Definitions.hex_46.hex_01.Def_Formalism_LocalToGlobal_CharacterGerms_LatticeInclusionFormsInjective
import Definitions.hex_4f.hex_de.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffIterateZero
import Definitions.hex_7e.hex_fb.Def_Formalism_LocalToGlobal_CharacterGerms_CartesianBoundOnCurves
import Definitions.hex_ef.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ConstantCoeffSubstSame
import Theorems.hex_37.hex_59.Thm_GlobalTheory_MinorShiftJet_jetAt0_add_left
import Theorems.hex_91.hex_89.Thm_GlobalTheory_MinorShiftJet_jetAt0_monomial
import Theorems.hex_ee.hex_2d.Thm_GlobalTheory_MinorShiftJet_mfact_add_single
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_44.hex_5e.Thm_Formalism_BaseCaseIdentities_OrdGE_add
import Theorems.hex_6f.hex_4e.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open MvPowerSeries Formalism.IncomingBounds Formalism.L2.FormalSeriesBounds
open GlobalTheory GlobalTheory.MinorShiftJet
variable {k : Type} [CommRing k]
variable {K : Type} [Field K]
namespace GlobalTheory.MinorShiftJet
theorem _root_.solution {σ : Type} (P : MvPolynomial σ K) (s : σ) (G : MvPowerSeries σ K) :
    jetAt0 (P * MvPolynomial.X s) G = jetAt0 P (pderiv K s G) := by
  induction P using MvPolynomial.induction_on' with
  | monomial m c =>
    rw [MvPolynomial.X, MvPolynomial.monomial_mul, jetAt0_monomial, jetAt0_monomial, coeff_pderiv,
      mfact_add_single]
    push_cast; ring
  | add p q hp hq => rw [add_mul, jetAt0_add_left, jetAt0_add_left, hp, hq]
end GlobalTheory.MinorShiftJet

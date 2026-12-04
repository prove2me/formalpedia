-- Prove2me | solution 1 for GlobalTheory.EtaProduct.sign_real
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T08:07:18.786488+00:00
-- url     : https://prove2.me/submissions/6f8f0a48-c43c-42b2-931e-8806b8f9cb44

import Mathlib
import Definitions.hex_39.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsHalfIdem
import Definitions.hex_67.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CharacterAtInertComponent
import Definitions.hex_0a.hex_af.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnramifiedHeckeCharHalfExponentRestrictQua
import Definitions.hex_ff.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdeleAt
import Definitions.hex_3e.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHeckeCharacterOfUnitaryTensorIdeles
import Definitions.hex_c0.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaTildeHeckeCharSplitMulSignOfNormFormula
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_d5.hex_4e.Thm_Formalism_FrobeniusOrbits_conjE_apply
import Theorems.hex_d1.hex_09.Thm_Formalism_HC_HostAx_conjE_apply
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_NormSum_Pair_norm_nonneg
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsDedekindDomain NumberField
open scoped TensorProduct Pointwise
open GlobalTheory GlobalTheory.EtaProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.JoinChr
open GlobalTheory.WeilParts GlobalTheory.RatAut GlobalTheory.SplitScalar GlobalTheory.InertTrivial
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.EtaProduct
theorem _root_.solution (a : D.host.E) (ha0 : a ≠ 0) (ha : D.host.conj a = a) (hneg : (∏ τ, tauE D τ a).re < 0) :
    ∏ τ, tauE D τ a / (‖tauE D τ a‖ : ℂ) = -1 := by
  have hsq : ∀ τ, (tauE D τ a / (‖tauE D τ a‖ : ℂ)) ^ 2 = 1 := by
    intro τ
    have h2 : tauE D τ (D.host.conj a) = starRingEnd ℂ (tauE D τ a) :=
      D.host.conjE_apply (tauE D τ) a
    rw [ha] at h2
    have h0 : tauE D τ a ≠ 0 := (map_ne_zero _).2 ha0
    rw [div_pow, ← Complex.mul_conj', ← h2, pow_two, div_self (mul_ne_zero h0 h0)]
  have hS : (∏ τ, (tauE D τ a / (‖tauE D τ a‖ : ℂ))) ^ 2 = 1 := by
    rw [← Finset.prod_pow]; exact Finset.prod_eq_one fun τ _ => hsq τ
  refine (mul_self_eq_one_iff.1 (by rwa [pow_two] at hS)).resolve_left fun h1 => ?_
  rw [Finset.prod_div_distrib, ← Complex.ofReal_prod] at h1
  rw [eq_of_div_eq_one h1, Complex.ofReal_re] at hneg
  exact absurd (Finset.prod_nonneg fun τ _ => norm_nonneg _) (not_le.2 hneg)
end GlobalTheory.EtaProduct

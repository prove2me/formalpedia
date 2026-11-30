-- Prove2me | solution 1 for GlobalTheory.TwistChoice.nval_l_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T16:55:08.322649+00:00
-- url     : https://prove2.me/submissions/b3e2f1f3-f747-4c90-a487-da131e412ce7

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_dc.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ToNatAddValMul
import Definitions.hex_fd.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormalizedValuationPrimitiveRootPrimePowSubOneStatement
import Definitions.hex_77.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLevelOrderExponentsSmallValuationDeterminaStatement
import Definitions.hex_f5.hex_23.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTameInertiaElementAtAuxiliaryPrime
import Definitions.hex_0c.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PropEOfAdmissibleStatement
import Definitions.hex_55.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsAuxiliaryPlaceFamilyAtLevelMono
import Theorems.hex_f8.hex_8b.Thm_GlobalTheory_TwistChoice_e_pos

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys
open scoped TensorProduct
open GlobalTheory GlobalTheory.TwistChoice
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N}
variable {S : Type} [CommRing S] [IsDomain S] [IsDiscreteValuationRing S] {l : ℕ}
namespace GlobalTheory.TwistChoice
theorem _root_.solution (h0 : (l : S) ≠ 0) (h1 : ¬ IsUnit (l : S)) (n : ℕ) : nval S l ((l : S) ^ n) = n := by
  have he := e_pos h0 h1
  unfold nval
  rw [IsDiscreteValuationRing.addVal_pow, nsmul_eq_mul, ENat.toNat_mul, ENat.toNat_coe, Nat.cast_mul,
    mul_div_assoc, div_self (by exact_mod_cast he.ne'), mul_one]
end GlobalTheory.TwistChoice

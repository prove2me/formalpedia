-- Prove2me | solution 1 for GlobalTheory.Ord2.TwistTriv.rho_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T16:49:54.053059+00:00
-- url     : https://prove2.me/submissions/c00c0ee5-fbbe-4434-ab91-921902923fce

import Mathlib
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_12.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthCyclotomicBlockCocyclesLeSha
import Definitions.hex_7f.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormLeOne
import Definitions.hex_c6.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LocalCochainsGlueGlobal
import Theorems.hex_45.hex_c5.Thm_Formalism_L2_DIV_QLocTied_val
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
open GlobalTheory GlobalTheory.Ord2 GlobalTheory.Ord2.TwistTriv
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.Ord2.TwistTriv
theorem _root_.solution (c : Coef l) (n : ℕ) {Γ : Type*} [Group Γ] (μ : Γ →* (ZMod (l ^ n))ˣ) (g : Γ)
    (y : Red c n) : rho c n μ g y = ((μ g : (ZMod (l ^ n))ˣ) : ZMod (l ^ n)).val • y := by
  show ((μ g : (ZMod (l ^ n))ˣ) : ZMod (l ^ n)) • y = _
  conv_lhs => rw [← ZMod.natCast_zmod_val ((μ g : (ZMod (l ^ n))ˣ) : ZMod (l ^ n))]
  exact Nat.cast_smul_eq_nsmul _ _ _
end GlobalTheory.Ord2.TwistTriv

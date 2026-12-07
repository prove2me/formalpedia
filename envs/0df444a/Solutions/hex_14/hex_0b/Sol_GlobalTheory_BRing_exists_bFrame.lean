-- Prove2me | solution 1 for GlobalTheory.BRing.exists_bFrame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:30:43.000101+00:00
-- url     : https://prove2.me/submissions/5350241e-328e-44e0-8c5f-35f68fd4983c

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_e3.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvdOfEqZero
import Definitions.hex_4a.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBFrame
import Theorems.hex_cf.hex_ca.Thm_GlobalTheory_BRing_tau_mul
import Theorems.hex_70.hex_b5.Thm_GlobalTheory_BRing_tau_dvd
import Theorems.hex_d0.hex_a8.Thm_P2M_GlobalTheory_BRing___pow_0f7ea67ce931
import Theorems.hex_58.hex_8a.Thm_GlobalTheory_BRing_isFrame
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_fc.hex_50.Thm_GlobalTheory_BRing_gen
import Theorems.hex_6d.hex_e6.Thm_GlobalTheory_BRing_s_alg
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_3f.hex_7c.Thm_P2M_GlobalTheory_BRing___a_2287974b7f58
import Theorems.hex_13.hex_b1.Thm_P2M_GlobalTheory_BRing___a_3778c0a842dd
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_74.hex_90.Thm_ReciprocityTheory_ChartRestriction_G_DVR_tau_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Polynomial WittVector GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta
open GlobalTheory GlobalTheory.BRing
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (Ideal.span {(p : O)}) O]
  {C : Type} [Field C] [IsAlgClosed C] [CharZero C] {v : Valuation C NNReal} [Algebra O C]
  {ε : PreTilt O p}
namespace GlobalTheory.BRing
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C]
    (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] [Fact ¬IsUnit (p : O)]
    [IsAdicComplete (Ideal.span {(p : O)}) O] [IsDomain O], v.Integers O →
    ∀ (ε : PreTilt O p) (hε : IsPrimitiveSystem ε), Nonempty (QLog.BFrame ε) := by
  intro p _ C _ _ _ v O _ _ _ _ _ hv ε hε
  exact ⟨QLog.BFrame.mk (BR ε) (BQ ε) (a ε) (θ hε) (σ ε) (s ε) (τ ε) (isFrame hv hε) (θ_a hε)
    (σ_a ε) (s_alg ε) σ_pow (p_τ ε) (τ_sq ε) (gen ε) (tau_mul hv hε) (tau_dvd hv hε)⟩
end GlobalTheory.BRing

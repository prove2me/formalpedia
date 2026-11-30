-- Prove2me | solution 1 for GlobalTheory.KvalAgree.applyD_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T02:08:58.258598+00:00
-- url     : https://prove2.me/submissions/9bcd8822-da70-4e08-961a-84e19b51aeef

import Mathlib
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_e0.hex_e0.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_ExistsCoprimePowEqOne
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_9a.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsPlaceCofactorValuationLowerBound
import Definitions.hex_4f.hex_41.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ModelsOK
import Definitions.hex_47.hex_83.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Cobdry
import Definitions.hex_25.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DualOm
import Definitions.hex_05.hex_30.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CoeffApplyDPIvOfKvalGe
import Theorems.hex_4d.hex_a4.Thm_GlobalTheory_KvalAgree_applyD_add
import Theorems.hex_7d.hex_84.Thm_GlobalTheory_KvalAgree_applyD_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.FrobeniusOrbits GlobalTheory.TwU Classical
noncomputable section
open GlobalTheory GlobalTheory.KvalAgree
open Formalism.L2.G.Pend (k0ToC)
namespace GlobalTheory.KvalAgree
theorem _root_.solution {σ τ Kc : Type} [Field Kc] (P : MvPolynomial σ (MvPolynomial τ ℤ)) (f : MvPowerSeries σ Kc) :
    applyD (-P) f = -applyD P f := by
  have h := applyD_add (-P) P f
  rw [neg_add_cancel, applyD_zero] at h
  exact eq_neg_of_add_eq_zero_left h.symm
end GlobalTheory.KvalAgree

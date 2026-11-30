-- Prove2me | solution 1 for GlobalTheory.Mem.Base.O_full
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T19:14:15.379858+00:00
-- url     : https://prove2.me/submissions/7a849b3e-9edd-49df-a90c-202b6fd6eea2

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_ca.hex_55.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Places
import Definitions.hex_9e.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RootOfUnityEightQMemCoeffGaloisSubfield

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem
open Formalism.BasicNotions NumberField IsDedekindDomain
attribute [instance] Pre.wordFin
attribute [instance] Base.instLL Base.nfLL Base.starLL Base.galLL
open GlobalTheory.Mem.Base
variable (B : Base)
namespace GlobalTheory.Mem.Base
theorem _root_.solution (x : B.LL) (hx : x ∈ B.Ks) (hi : IsIntegral ℤ x) : ∃ y : B.O, B.OtoLL y = x :=
  ⟨⟨⟨x, hx⟩, (isIntegral_algHom_iff (B.Ks.val : B.Ks →+* B.LL).toIntAlgHom Subtype.val_injective).1 hi⟩, rfl⟩
end GlobalTheory.Mem.Base

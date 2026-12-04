-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__TwCore_tmul_single_ne_1357e86c69eb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T05:34:27.858293+00:00
-- url     : https://prove2.me/submissions/badb659f-ab10-461c-9e52-2c5aa8401bd4

import Definitions.hex_e5.hex_49.Def_Formalism_LocalRingCardinality_SpanPowerMembership_TwCore
import Definitions.hex_ef.hex_83.Def_Formalism_LocalRingCardinality_SpanPowerMembership_BasisOfBasisF
import Definitions.hex_90.hex_9f.Def_Formalism_LocalRingCardinality_SpanPowerMembership_RangeInclEqSpan

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open scoped TensorProduct
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} [NumberField what₂.LL] [StarRing what₂.LL]
  {LL0 : IntermediateField ℚ what₂.LL} {N : NData R H what₂}
attribute [instance] NzIn.ixF NzIn.ixD NzIn.ixMF NzIn.ixMD
open Formalism.BasicNotions.Examples₂.TwCore
variable (C : TwCore R H what₂ LL0 N) (I : NzIn C)
namespace Formalism.BasicNotions.Examples₂.TwCore
theorem _root_.solution (A K : Type) [CommRing A] [Field K] [Algebra A K] (ι : Type) [Fintype ι] [DecidableEq ι]
    (a : ι) : (1 : K) ⊗ₜ[A] (Pi.single a 1 : ι → A) ≠ 0 := by
  intro h
  have h1 := congrFun (congrArg (TensorProduct.piRight A K K (fun _ : ι => A)) h) a
  rw [TensorProduct.piRight_apply, TensorProduct.piRightHom_tmul, map_zero] at h1
  have h2 := congrArg (TensorProduct.rid A K) (show (1 : K) ⊗ₜ[A] (Pi.single a 1 : ι → A) a = 0 from h1)
  rw [Pi.single_eq_same, TensorProduct.rid_tmul, map_zero, one_smul] at h2
  exact one_ne_zero h2
end Formalism.BasicNotions.Examples₂.TwCore

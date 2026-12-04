-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__TwCore_range_incl_eq_span_5e22c86bb6e1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T16:31:57.19312+00:00
-- url     : https://prove2.me/submissions/8d7d5e73-26cd-4de7-a95b-d38b3ec10cec

import Definitions.hex_e5.hex_49.Def_Formalism_LocalRingCardinality_SpanPowerMembership_TwCore
import Definitions.hex_ef.hex_83.Def_Formalism_LocalRingCardinality_SpanPowerMembership_BasisOfBasisF
import Definitions.hex_90.hex_9f.Def_Formalism_LocalRingCardinality_SpanPowerMembership_RangeInclEqSpan
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
variable [hL : IsEmpty N.Loc]
namespace Formalism.BasicNotions.Examples₂.TwCore
theorem _root_.solution (A K : Type) [CommRing A] [CommRing K] [Algebra A K] (ι : Type) [Fintype ι] [DecidableEq ι] :
    LinearMap.range (incl A K ι) = Submodule.span A (Set.range fun a : ι => (Pi.single a 1 : ι → K)) := by
  apply le_antisymm
  · rintro _ ⟨g, rfl⟩
    have e : incl A K ι g = ∑ a, g a • (Pi.single a 1 : ι → K) := by
      funext y
      rw [Finset.sum_apply, Finset.sum_eq_single y]
      · show algebraMap A K (g y) = g y • (Pi.single y 1 : ι → K) y
        rw [Pi.single_eq_same, Algebra.smul_def, mul_one]
      · intro b _ hb
        show g b • (Pi.single b 1 : ι → K) y = 0
        rw [Pi.single_eq_of_ne (Ne.symm hb), smul_zero]
      · intro h; exact absurd (Finset.mem_univ y) h
    rw [e]
    exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    exact single_mem_incl a
end Formalism.BasicNotions.Examples₂.TwCore

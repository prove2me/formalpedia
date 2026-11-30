-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.Inh.overInt_pt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T00:56:00.914703+00:00
-- url     : https://prove2.me/submissions/6cfb213f-fda1-4188-9585-d01e21fc0052

import Mathlib
import Definitions.hex_0e.hex_c1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ArithmeticHilbertSamuelLowerBound
import Definitions.hex_bf.hex_6c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsPowSubMemSpanOfIsUnitModOfIsAlgClosed
import Theorems.hex_68.hex_62.Thm_GlobalTheory_CompanionTheory_Ar_Flat_Inh_mem_of_inv_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.Inh
open MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar.Flat
variable (F : Type) [Field F] [NumberField F]
namespace GlobalTheory.CompanionTheory.Ar.Flat.Inh
theorem _root_.solution : OverInt (pt F) (RingHom.id F) := by
  refine ⟨fun k => ⟨none, by rw [pt_none]; exact one_ne_zero⟩, fun c hc a => ?_⟩
  have hg : ∀ p, pt F p / pt F ⟨(), c ()⟩ ∈ chartRingZ (pt F) c := fun p =>
    Algebra.subset_adjoin ⟨p, rfl⟩
  have h1 : pt F ⟨(), c ()⟩ ∈ chartRingZ (pt F) c := by
    refine mem_of_inv_mem F (hc ()) (intPt F (c ())).isIntegral_coe ?_
    have := hg ⟨(), none⟩
    rwa [pt_none, one_div] at this
  have h2 : ∀ p, pt F p ∈ chartRingZ (pt F) c := fun p => by
    have := mul_mem (hg p) h1
    rwa [div_mul_cancel₀ _ (hc ())] at this
  rw [← (RingOfIntegers.basis F).sum_repr a]
  simp only [RingHom.id_apply, map_sum, map_zsmul, RingOfIntegers.coe_eq_algebraMap]
  exact Subalgebra.sum_mem _ fun i _ => zsmul_mem (h2 ⟨(), some i⟩) _
end GlobalTheory.CompanionTheory.Ar.Flat.Inh

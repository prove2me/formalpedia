-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.span_inW_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:48:35.722256+00:00
-- url     : https://prove2.me/submissions/5c91a7fa-dbee-40d4-be91-e5cd03adb978

import Definitions.hex_8b.hex_27.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_IntegralFormsEqSpan
import Definitions.hex_1f.hex_5c.Def_Formalism_LogFactorialIndices_SignedSubspaceIndex_IdxBase
import Definitions.hex_c3.hex_a2.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ExistsIrreducibleLocToCompl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
variable (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO)) (ka : WeightFamilies.Wt D j)
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps
theorem _root_.solution (N : Submodule (𝓞 B.KO) X.Forms) (hN : N ≤ X.Msup ka)
    (hW : X.locK la (X.Msup ka) ≤ X.locK la N) :
    Submodule.span (X.Kl la) (T0.inW X ka la (X.loc la N) : Set ↥(T0.WL X ka la)) = ⊤ := by
  have hWN : ∀ y ∈ Submodule.span (X.Kl la) (X.bc la '' (N : Set X.Forms)), y ∈ T0.WL X ka la := by
    intro y hy
    refine Submodule.span_mono ?_ hy
    rintro _ ⟨n, hn, rfl⟩
    exact ⟨n, hN hn, rfl⟩
  rw [eq_top_iff]
  rintro ⟨w, hw⟩ -
  have hw' : w ∈ Submodule.span (X.Kl la) (X.bc la '' (N : Set X.Forms)) := hW hw
  refine Submodule.span_induction (p := fun y _ => ∀ h : y ∈ T0.WL X ka la,
      (⟨y, h⟩ : T0.WL X ka la) ∈ Submodule.span (X.Kl la) (T0.inW X ka la (X.loc la N) : Set (T0.WL X ka la)))
    ?_ ?_ ?_ ?_ hw' hw
  · rintro _ ⟨n, hn, rfl⟩ h
    exact Submodule.subset_span (show X.bc la n ∈ X.loc la N from Submodule.subset_span ⟨n, hn, rfl⟩)
  · intro h
    exact Submodule.zero_mem _
  · intro x y hx' hy' hx hy h
    have h1 := Submodule.add_mem _ (hx (hWN x hx')) (hy (hWN y hy'))
    exact h1
  · intro a x hx' hx h
    have h1 := Submodule.smul_mem _ a (hx (hWN x hx'))
    exact h1
end Formalism.MainNotions.Gaps.EtaleWeightGaps

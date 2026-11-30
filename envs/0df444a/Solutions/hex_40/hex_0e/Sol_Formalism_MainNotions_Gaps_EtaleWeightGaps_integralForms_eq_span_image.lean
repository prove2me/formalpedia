-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.integralForms_eq_span_image
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:52:04.318377+00:00
-- url     : https://prove2.me/submissions/78d04b10-5c7f-4a71-80c9-2bb958e4bbcc

import Definitions.hex_d5.hex_2a.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_SectionMonomialGenerators
import Definitions.hex_4c.hex_09.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_IteratedWeightAtVanishingOrder
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_08.hex_a1.Thm_Formalism_MainNotions_Gaps_T0_LocDat_InTie_toW
import Theorems.hex_b2.hex_3c.Thm_Formalism_MainNotions_Gaps_T0_LocDat_Ok_toW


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
variable (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO)) (N : ℕ) (ka : WeightFamilies.Wt D j)
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps
theorem _root_.solution : M1 X la N ka = Submodule.span (Op X la N) (uV X la N ka '' (B.Mlat j ka : Set (B.Cusp j ka))) := by
  apply le_antisymm
  · unfold M1
    rw [Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    have key : ∀ y ∈ X.loc la (X.Msup ka), bcV X la N y ∈
        (Submodule.span (Op X la N) (uV X la N ka '' (B.Mlat j ka : Set (B.Cusp j ka)))).map
          ((Vw X la N ka).subtype.restrictScalars (Op X la N)) := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨F', ⟨F, hF, rfl⟩, rfl⟩ := hy
        exact ⟨uV X la N ka F, Submodule.subset_span ⟨F, hF, rfl⟩, rfl⟩
      | zero => rw [map_zero]; exact Submodule.zero_mem _
      | add y y' _ _ hy hy' => rw [map_add]; exact Submodule.add_mem _ hy hy'
      | smul a y _ hy =>
        rw [← algebraMap_smul (X.Kl la) a y, map_smul, algebraMap_smul, ← algebraMap_smul (Op X la N) a]
        exact Submodule.smul_mem _ _ hy
    obtain ⟨v, hv, hve⟩ := key _ hx
    have : jW X la N ka x = v := Subtype.ext hve.symm
    rw [this]; exact hv
  · rw [Submodule.span_le]
    rintro _ ⟨F, hF, rfl⟩
    refine Submodule.subset_span ⟨toW X la ka ⟨F, hF⟩, ?_, rfl⟩
    exact Submodule.subset_span ⟨X.inc ka F, ⟨F, hF, rfl⟩, rfl⟩
end Formalism.MainNotions.Gaps.EtaleWeightGaps

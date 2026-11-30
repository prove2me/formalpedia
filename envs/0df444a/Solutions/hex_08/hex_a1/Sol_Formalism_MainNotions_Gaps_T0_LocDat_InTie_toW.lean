-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.T0.LocDat.InTie.toW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T14:00:34.988067+00:00
-- url     : https://prove2.me/submissions/dad1487b-d907-4ce1-ab34-1609ff174945

import Definitions.hex_a7.hex_92.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ConclOfHyp
import Definitions.hex_6c.hex_b0.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LocalFormOfWeakForm
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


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
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.T0
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
open Formalism.MainNotions.Gaps.T0.LocDat
variable {X : PJ D B P j} {ka : WeightFamilies.Wt D j} {la : HeightOneSpectrum (𝓞 B.KO)} (L : LocDat X ka la)
variable {L}
namespace Formalism.MainNotions.Gaps.T0.LocDat
namespace InTie
theorem _root_.solution {S : Scal B} {wL : WeightFamilies.Wt D j} (h : L.InTie S wL) : L.InTieW S wL := by
  intro z
  obtain ⟨h1, h2, h3, -⟩ := h z
  exact ⟨h1.symm.le, h2, h3⟩
end InTie
end Formalism.MainNotions.Gaps.T0.LocDat

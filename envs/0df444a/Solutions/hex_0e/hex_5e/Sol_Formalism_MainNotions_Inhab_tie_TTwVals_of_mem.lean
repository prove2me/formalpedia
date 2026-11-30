-- Prove2me | solution 1 for Formalism.MainNotions.Inhab.tie_TTwVals_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:07:41.377748+00:00
-- url     : https://prove2.me/submissions/5ee50b0c-df77-4a18-96c6-fd1a5b2e8d94

import Definitions.hex_e4.hex_06.Def_Formalism_SharpRestriction_InertJacobiLevels_VVEqEmptyOfNotIsResidueClassZero
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_0f.hex_76.Def_Formalism_SharpRestriction_InertJacobiLevels_TieTTwValsOfMem
import Theorems.hex_bd.hex_e4.Thm_Formalism_MainNotions_Inhab_tie_TTw_vals

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.FrobeniusOrbits NumberField IsDedekindDomain
attribute [instance] FieldData.fld FieldData.nf
variable {D : D7} (L0 : SizeData₂ D) (X0 : G.Inst D L0) (K : G.Consts) (dr : Set ℕ)
  (len : D.what₂.Word → D.what₂.places.Pl → ℚ) (hw : 1 ≤ L0.sc.w'' D.R.n)
  (hg : ∀ i, ¬ (G.IsResidueClassZero D (D.host.g i) ∨ G.IsSg D (D.host.g i)))
  (hu : ∀ w, D.what₂.muAt w = D.what₂.mu0 → ∀ j, 1 ≤ j → j ≤ D.R.m → Fval L0 j w = 0)
namespace Formalism.MainNotions.Inhab
theorem _root_.solution (p : ℕ) (w0 : D.what₂.places.Pl)
    (h0 : w0 ∈ suppAt (tieWeightData L0 X0 K dr len hw hg hu) p) :
    TTwVals (tieWeightData L0 X0 K dr len hw hg hu) p = {(G.TTP X0 K (G.aL L0) (G.bL L0) p).image Formalism.HC.Frame.A.val} := by
  unfold TTwVals
  ext s
  rw [Finset.mem_image, Finset.mem_singleton]
  constructor
  · rintro ⟨w, hw', rfl⟩
    rw [tie_TTw_vals, (Finset.mem_filter.1 hw').2]
  · rintro rfl
    refine ⟨w0, h0, ?_⟩
    rw [tie_TTw_vals, (Finset.mem_filter.1 h0).2]
end Formalism.MainNotions.Inhab

-- Prove2me | solution 1 for Formalism.MainNotions.Inhab.mem_suppAt_below
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T12:57:27.485693+00:00
-- url     : https://prove2.me/submissions/f760f84d-ccb3-47ca-ba0f-e360e81c2b21

import Definitions.hex_e4.hex_06.Def_Formalism_SharpRestriction_InertJacobiLevels_VVEqEmptyOfNotIsResidueClassZero
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_0f.hex_76.Def_Formalism_SharpRestriction_InertJacobiLevels_TieTTwValsOfMem
import Theorems.hex_98.hex_3b.Thm_Formalism_MainNotions_Inhab_tie_supp_sat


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
theorem _root_.solution (p : ℕ) (hle : (p : ℝ) ≤ L0.sc.X'' D.R.n) (w : D.what₂.places.Pl) :
    w ∈ suppAt (tieWeightData L0 X0 K dr len hw hg hu) p ↔ D.what₂.places.resChar w = p := by
  unfold suppAt
  rw [Finset.mem_filter]
  constructor
  · exact fun h => h.2
  · intro h
    exact ⟨tie_supp_sat L0 X0 K dr len hw hg hu w (by rw [h]; exact hle), h⟩
end Formalism.MainNotions.Inhab

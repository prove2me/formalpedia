-- Prove2me | solution 1 for Formalism.MainNotions.Inhab.tie_ioTot_below
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:57:36.894252+00:00
-- url     : https://prove2.me/submissions/516452b0-aed4-4b22-8e43-383681b7086e

import Definitions.hex_e4.hex_06.Def_Formalism_SharpRestriction_InertJacobiLevels_VVEqEmptyOfNotIsResidueClassZero
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_0f.hex_76.Def_Formalism_SharpRestriction_InertJacobiLevels_TieTTwValsOfMem
import Theorems.hex_06.hex_89.Thm_Formalism_MainNotions_Inhab_mem_suppAt_below
import Theorems.hex_b4.hex_b1.Thm_Formalism_MainNotions_Inhab_sum_sz_const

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
theorem _root_.solution (p : ℕ) (hp : p.Prime) (hle : (p : ℝ) ≤ L0.sc.X'' D.R.n) :
    ioTot (tieWeightData L0 X0 K dr len hw hg hu) p = 2 * Real.log p * G.ioP X0 K (G.aL L0) (G.bL L0) p := by
  have hS := mem_suppAt_below L0 X0 K dr len hw hg hu p hle
  rw [← sum_sz_const p hp _ hS]
  unfold ioTot
  refine Finset.sum_congr rfl (fun w hw' => ?_)
  have hwp : D.what₂.places.resChar w = p := (hS w).1 hw'
  show SizeData₂.sz w (G.ioP X0 K (G.aL L0) (G.bL L0) (D.what₂.places.resChar w)) = _
  rw [hwp]
end Formalism.MainNotions.Inhab

-- Prove2me | solution 1 for Formalism.BasicNotions.Idx.thImg_eq_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T03:26:10.55995+00:00
-- url     : https://prove2.me/submissions/3bfd6e25-5ca9-4e20-9bb2-5ba3ca1a1e63

import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_19.hex_51.Def_Formalism_LocalRingCardinality_DataNChoice
import Definitions.hex_15.hex_69.Def_Formalism_LocalRingCardinality_DataIdx
import Theorems.hex_3c.hex_48.Thm_Formalism_BasicNotions_Idx_thetaL_spec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Idx
open NumberField IsDedekindDomain Formalism.BasicNotions
variable (D : D7)
variable {D} (X : DivX D)
namespace Formalism.BasicNotions.Idx
theorem _root_.solution (μ : D.what₂.Tup) (j : ℕ)
    (h : ∀ x : D.what₂.MtL μ j, ∃ y, X.jM j y = D.what₂.thetaP μ j (D.what₂.jMt μ j x))
    (A : Submodule (𝓞 D.what₂.LL) (D.what₂.MtL μ j)) :
    thImg X μ j A = A.map ((thetaL X μ j h).restrictScalars (𝓞 D.what₂.LL)) := by
  ext y
  constructor
  · rintro ⟨x, hx, hy⟩
    exact ⟨x, hx, jM_inj X j (by rw [hy]; exact thetaL_spec X μ j h x)⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, thetaL_spec X μ j h x⟩
end Formalism.BasicNotions.Idx

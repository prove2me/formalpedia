-- Prove2me | solution 1 for UpperTheory.V.KT.rypos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T01:38:41.25451+00:00
-- url     : https://prove2.me/submissions/6e46dbf3-b3fd-4a1b-930a-07370f3e6120

import Definitions.hex_01.hex_31.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_SmulNeZeroLat
import Definitions.hex_2d.hex_d4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Grampd
import Definitions.hex_49.hex_2f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_RealVec
import Definitions.hex_5d.hex_1a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Realsurj
import Definitions.hex_2b.hex_5c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Rypos
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_22.hex_2c.Thm_UpperTheory_V_KT_grampd
import Theorems.hex_14.hex_54.Thm_UpperTheory_V_KT_gramq
import Theorems.hex_72.hex_9e.Thm_UpperTheory_V_KT_realsurj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
open NumberField Matrix UpperTheory.V UpperTheory.V.KT
open scoped ComplexOrder
namespace UpperTheory.V.KT
theorem _root_.solution :
    ∀ (L : Type) [Field L] [NumberField L] [IsTotallyComplex L] (N : ℕ), Ry L N ⊆ Pos L N := by
  intro L _ _ _ N h hh w
  classical
  obtain ⟨hH, hq, hr, hb⟩ := gramq L N h
  have h0 : intVec (0 : Fin N × BI L → ℤ) = (0 : Lat L N) := by
    ext a; simp [intVec]
  have hpd : (gram h).PosDef := (grampd _ (gram h) hH fun c hc => by
    rw [hq, hr]
    exact hh _ fun e => hc (hb.1 (e.trans h0.symm))).1
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (mat_herm h w) fun z hz => ?_
  obtain ⟨x, hx⟩ := realsurj L N (Pi.single w z)
  have hx0 : x ≠ 0 := by
    rintro rfl
    apply hz
    have := congrFun hx w
    rw [Pi.single_eq_same] at this
    rw [← this]
    ext a; simp [realVec]
  have h1 := hpd.dotProduct_mulVec_pos hx0
  rw [star_trivial, hq, hx, qR, Finset.sum_eq_single w] at h1
  · rw [Pi.single_eq_same] at h1
    rw [Complex.lt_def]
    refine ⟨by simpa using h1, ?_⟩
    simpa using ((mat_herm h w).im_star_dotProduct_mulVec_self z).symm
  · intro v _ hv
    simp [Pi.single_eq_of_ne hv]
  · simp
end UpperTheory.V.KT

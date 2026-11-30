-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Ar_PB_WSq_Sec_LForm_holoOn_minor__0a0cd54dd110
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:03:33.919583+00:00
-- url     : https://prove2.me/submissions/3ca318da-fdd8-4385-a2ee-651109de0561

import Mathlib
import Definitions.hex_6b.hex_af.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsLocSec
import Definitions.hex_4e.hex_39.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MinorIJMap
import Definitions.hex_3b.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ElementaryTwistMinorOtherStepsStatement
import Definitions.hex_88.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TwistedAtlasCompatibilityStatement
import Definitions.hex_0a.hex_28.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HoloOnDivCongr
import Definitions.hex_5b.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsValueAtOfTorus
import Definitions.hex_63.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_EqOfOrbitNormal
import Theorems.hex_f2.hex_30.Thm_P2M_GlobalTheory_CompanionTheory_Ar_PB_WSq_Sec_LForm_holoOn_mul__bac6250a7378
import Theorems.hex_57.hex_b9.Thm_P2M_GlobalTheory_CompanionTheory_Ar_PB_WSq_Sec_LForm_holoOn_const__34f0c33310f3
import Theorems.hex_1b.hex_1e.Thm_P2M_GlobalTheory_CompanionTheory_Ar_PB_WSq_Sec_LForm_holoOn_sum__eaadfd81ea30
import Theorems.hex_ac.hex_b8.Thm_P2M_GlobalTheory_CompanionTheory_Ar_PB_WSq_Sec_LForm_holoOn_prod__cdd44f9b5724
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec GlobalTheory.CompanionTheory.Ar.PB.CovMap.LocImg
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec.LForm
variable {e : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas e X}
namespace GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec.LForm
theorem _root_.solution {N : ℕ} {V : Set X} {m : X → Matrix (Fin N) (Fin N) ℂ}
    (h : ∀ a b, A.HoloOn V fun y => m y a b) (I J : Finset (Fin N)) :
    A.HoloOn V fun y => minorIJ (m y) I J := by
  unfold minorIJ
  by_cases e : I.card = J.card
  · simp only [dif_pos e, Matrix.det_apply']
    exact holoOn_sum' _ fun s => holoOn_mul' (holoOn_const' _ _) (holoOn_prod' _ fun a => h _ _)
  · simp only [dif_neg e]
    exact holoOn_const' _ _
end GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec.LForm

-- Prove2me | solution 1 for GlobalTheory.LatVac.finTens_mem_latO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T16:08:59.305092+00:00
-- url     : https://prove2.me/submissions/95fcdf46-9ff5-499a-888c-dd4253ef1363

import Mathlib
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_e9.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FinTensMemLatO
import Theorems.hex_78.hex_e5.Thm_GlobalTheory_LatVac_finTens_add
import Theorems.hex_f5.hex_1a.Thm_GlobalTheory_LatVac_finTens_zero
import Theorems.hex_0d.hex_ea.Thm_GlobalTheory_LatVac_finTens_neg
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LatVac
variable {D : D7}
namespace GlobalTheory.LatVac
theorem _root_.solution {S T : HSp D} {LS : Set (Fin S.rank → D.host.E)} {LT : Set (Fin T.rank → D.host.E)}
    {α : Af D.host.F} (hα : α ∈ intAf D.host.F) {M : Matrix (Fin T.rank) (Fin S.rank) D.host.E}
    (hM : M ∈ latRat S T LS LT) : finTens α M ∈ latO S T LS LT fun _ => True := by
  induction hM using AddSubgroup.closure_induction with
  | mem w hw =>
    obtain ⟨a, ha, s, hs, t, ht, rfl⟩ := hw
    exact AddSubgroup.subset_closure ⟨α, hα, fun v hv => absurd trivial hv, a, ha, s, hs, t, ht, rfl⟩
  | zero => rw [finTens_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [finTens_add]; exact add_mem hx hy
  | neg x _ hx => rw [finTens_neg]; exact neg_mem hx
end GlobalTheory.LatVac

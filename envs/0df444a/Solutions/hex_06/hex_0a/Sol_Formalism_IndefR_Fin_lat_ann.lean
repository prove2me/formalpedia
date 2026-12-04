-- Prove2me | solution 1 for Formalism.IndefR.Fin.lat_ann
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T09:45:43.91916+00:00
-- url     : https://prove2.me/submissions/4c30432a-4aed-47b8-97a2-34c012e33a6e

import Definitions.hex_2f.hex_60.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PairingRankOneMemInverseDifferent
import Definitions.hex_66.hex_f6.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_LatAnn
import Theorems.hex_3f.hex_97.Thm_Formalism_IndefR_Fin_gen_eq
import Theorems.hex_9b.hex_0b.Thm_Formalism_IndefR_Fin_psi_gen
import Theorems.hex_cb.hex_ae.Thm_Formalism_IndefR_Fin_symplO_add_left
import Theorems.hex_4e.hex_00.Thm_Formalism_IndefR_Fin_symplO_add_right
import Theorems.hex_6c.hex_83.Thm_Formalism_IndefR_Fin_symplO_neg_left
import Theorems.hex_13.hex_da.Thm_Formalism_IndefR_Fin_symplO_neg_right
import Theorems.hex_d8.hex_a9.Thm_Formalism_IndefR_Fin_symplO_zero_left
import Theorems.hex_e1.hex_d7.Thm_Formalism_IndefR_Fin_symplO_zero_right
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add
import Theorems.hex_91.hex_4a.Thm_UpperTheory_MU_neg
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta IsDedekindDomain NumberField Polynomial
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 160000
open Formalism Formalism.IndefR Formalism.IndefR.Fin
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.Datum
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ}
set_option maxHeartbeats 800000
namespace Formalism.IndefR.Fin
theorem _root_.solution (hψ : IsStdChar D ψ (-1)) (S T : HSp D) {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)}
    {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)} (hS : IsSelfDualC S ΛS) (hT : IsSelfDualC T ΛT) {x : WO S T}
    (hx : x ∈ latO S T (ΛS : Set (Fin S.rank → D.host.E)) (ΛT : Set (Fin T.rank → D.host.E)) (fun _ => True))
    {u : WO S T}
    (hu : u ∈ latO S T (ΛS : Set (Fin S.rank → D.host.E)) (ΛT : Set (Fin T.rank → D.host.E)) (fun _ => True)) :
    ψ (symplO S T x u) = 1 := by
  have inner : ∀ {α : Af D.host.F} {c : D.host.E} {s : Fin S.rank → D.host.E} {t : Fin T.rank → D.host.E},
      α ∈ intAf D.host.F → c ∈ D.host.AA → s ∈ ΛS → t ∈ ΛT →
      ∀ u ∈ latO S T (ΛS : Set (Fin S.rank → D.host.E)) (ΛT : Set (Fin T.rank → D.host.E)) (fun _ => True),
        ψ (symplO S T (pairA D.host.F 0 α • ratW T S (rk1 S T c s t)) u) = 1 := by
    intro α c s t hα hc hs ht u hu
    induction hu using AddSubgroup.closure_induction with
    | mem u' hu' =>
      obtain ⟨α', hα', -, c', hc', s', hs', t', ht', rfl⟩ := hu'
      rw [gen_eq]
      exact psi_gen hψ S T hS hT hα hα' hc hc' hs hs' ht ht'
    | zero => rw [symplO_zero_right, AddChar.map_zero_eq_one]
    | add u1 u2 _ _ h1 h2 => rw [symplO_add_right, AddChar.map_add_eq_mul, h1, h2, one_mul]
    | neg u' _ h => rw [symplO_neg_right, AddChar.map_neg_eq_inv, h, inv_one]
  induction hx using AddSubgroup.closure_induction with
  | mem x' hx' =>
    obtain ⟨α, hα, -, c, hc, s, hs, t, ht, rfl⟩ := hx'
    rw [gen_eq]
    exact inner hα hc hs ht u hu
  | zero => rw [symplO_zero_left, AddChar.map_zero_eq_one]
  | add x1 x2 _ _ h1 h2 => rw [symplO_add_left, AddChar.map_add_eq_mul, h1, h2, one_mul]
  | neg x' _ h => rw [symplO_neg_left, AddChar.map_neg_eq_inv, h, inv_one]
end Formalism.IndefR.Fin

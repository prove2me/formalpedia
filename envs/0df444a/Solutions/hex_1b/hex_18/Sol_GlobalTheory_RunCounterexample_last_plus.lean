-- Prove2me | solution 1 for GlobalTheory.RunCounterexample.last_plus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T13:57:49.930873+00:00
-- url     : https://prove2.me/submissions/88f4fa3d-b88e-4d63-b482-42c1f6d687a2

import Mathlib
import Definitions.hex_2c.hex_03.Def_Formalism_SharpRestriction_Divisibility_AbelianOpenPart_OEOsInjective
import Definitions.hex_68.hex_09.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_WindowsAllowOffCentre
import Theorems.hex_ec.hex_6a.Thm_Formalism_BasicNotions_DV_aPlusQ_eq
import Theorems.hex_6b.hex_2a.Thm_Formalism_MainNotions_DIV_Cons_kaWt_big


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RunCounterexample
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV NumberField IsDedekindDomain
variable {D : D7} {B : WeightFamilies.Prov D} {Q : ModuliIntegralCharts.Prov D} {j : ℕ}
namespace GlobalTheory.RunCounterexample
theorem _root_.solution (hK : DV.KapDef D) (hn : Even D.R.nV) (h1 : 1 ≤ j) (h2 : j ≤ D.R.m) (τ : D.what₂.Tau)
    (i : Fin (D.R.sigW j).1) (hi : i.1 + 1 = (D.R.sigW j).1) :
    (((Cons.kaWt D hK hn j).aP τ i : ℕ) : ℝ) =
      ((((D.hc τ).e ⟨j - 1, by omega⟩ - (D.hc τ).b ⟨j - 1, by omega⟩ : ℚ)) : ℝ) - ((D.R.t : ℝ) + 1) / 2 := by
  have hk : 5 ≤ D.R.k := by have := D.R.m_add_three_le_k; have := D.R.two_le_m; omega
  have hi' : i.1 + 1 = D.R.k + j - 1 := hi
  have e1 := Cons.kaWt_big D hK hn j h1 h2 τ i
  have e2 := (hK j h1 h2 τ).1 i
  have hlt : ¬ (i.1 < D.R.k - 1) := by omega
  have hb : i.1 - (D.R.k - 1) < D.R.m := by omega
  have hc : ((i.1 : ℕ) : ℚ) = (D.R.k : ℚ) + j - 1 - 1 := by
    have : i.1 + 2 = D.R.k + j := by omega
    have h' : ((i.1 : ℚ) + 2) = D.R.k + j := by exact_mod_cast this
    linarith
  rw [DV.aPlusQ_eq, hc] at e2
  unfold DV.sigPar DV.eQ at e2
  rw [dif_neg hlt, dif_pos hb, dif_pos ⟨h1, h2⟩] at e2
  have hx : (⟨i.1 - (D.R.k - 1), hb⟩ : Fin D.R.m) = ⟨j - 1, by omega⟩ := Fin.ext (by show i.1 - (D.R.k - 1) = j - 1; omega)
  rw [hx, ← e1] at e2
  have e3 : (((Cons.kaWt D hK hn j).aP τ i : ℕ) : ℚ) =
      ((D.hc τ).e ⟨j - 1, by omega⟩ - (D.hc τ).b ⟨j - 1, by omega⟩ : ℚ) - ((D.R.t : ℚ) + 1) / 2 := by
    push_cast at e2; linarith
  have e4 := congrArg (fun q : ℚ => (q : ℝ)) e3
  push_cast at e4 ⊢
  exact e4
end GlobalTheory.RunCounterexample

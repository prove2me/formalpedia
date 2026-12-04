-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBP.rd_act
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:11:14.23799+00:00
-- url     : https://prove2.me/submissions/d78c03ed-4981-4c47-944c-a24c81e6f0da

import Definitions.hex_20.hex_e1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentiableAtOfPuncturedSmooth
import Definitions.hex_33.hex_46.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BlockRelationTwistedHeight
import Definitions.hex_d2.hex_f2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BasePointMemDomain
import Theorems.hex_49.hex_d8.Thm_Formalism_FourierDecayAlt_P_PBP_arel_bT
import Theorems.hex_c2.hex_5b.Thm_Formalism_FourierDecayAlt_P_PBP_rel_p
import Theorems.hex_b6.hex_a4.Thm_Formalism_FourierDecayAlt_P_PBP_rel_c
import Theorems.hex_1b.hex_cc.Thm_Formalism_FourierDecayAlt_P_PBP_rel_ci
import Theorems.hex_76.hex_a5.Thm_Formalism_FourierDecayAlt_P_PBH_act_tr
import Theorems.hex_8e.hex_25.Thm_Formalism_FourierDecayAlt_P_Qx7_Rep_ci
import Theorems.hex_61.hex_b0.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_GS_hcc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBP
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.PBH Formalism.FourierDecayAlt.P.LevelPointCoordinates
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k n ρ : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
variable {π : Mx k n → (Wp →L[ℂ] Wp)} {π' : Mx k n → (Wq →L[ℂ] Wq)}
variable (hn : 1 + ρ = n) {z z' : Fin (2 * n + k + 1) → ℂ} (y : (Fin ρ → ℂ) × Mx k ρ) (hc : y.1 ∈ OmX ρ)
  (hdom : ∀ τ : ℂ, τ ≠ 0 → (pt0 hn y.1 τ, D.castM hn (ιLev k 1 ρ y.2)) ∈ DomR k n z z')
  (X : ActualOps k n z z' π π')
include hc
namespace Formalism.FourierDecayAlt.P.PBP
theorem _root_.solution {L : R.LevelData (Pr (RadSp k n z z' π π')) n} (hL : IsActualLevel X L)
    {S : Type} [Fintype S] [DecidableEq S] (w : List (Wd.Letter ℂ S)) (x : Wd.Ix S → RadSp k n z z' π π')
    (e : Wd.Ix S) :
    rdL hn y hdom (P5.act (P5.bTl L ⟨0, by omega⟩ w) x e) =
      oneBT (E := Wq →L[ℂ] Wp) (kapM n k) w (fun b => rdL hn y hdom (x b)) e := by
  have hp : Rel (rdL hn y hdom) (P5.site L ⟨0, by omega⟩).p (site1 (kapM n k)).p := by
    show Rel _ (L.p _) _
    rw [hL.1]; exact rel_p hn y hc hdom X
  have hcc : Rel (rdL hn y hdom) (P5.site L ⟨0, by omega⟩).c (site1 (kapM n k)).c := by
    show Rel _ (L.c _) _
    rw [hL.2.2.1]; exact rel_c hn y hc hdom X
  have hci : Rel (rdL hn y hdom) (P5.site L ⟨0, by omega⟩).ci (site1 (kapM n k)).ci := by
    show Rel _ (L.ci _) _
    rw [hL.2.2.2.1]; exact rel_ci hn y hc hdom X
  exact act_tr (arel_bT hp hcc hci w) x e
end Formalism.FourierDecayAlt.P.PBP

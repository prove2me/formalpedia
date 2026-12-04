-- Prove2me | solution 1 for GlobalTheory.GridJoin.NodeAgree.nodeMatch_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T07:14:00.903942+00:00
-- url     : https://prove2.me/submissions/503ee845-f979-486c-adc2-367ac040fdbb

import Mathlib
import Definitions.hex_d5.hex_09.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NodeAgree
import Definitions.hex_66.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ReLatSelf
import Definitions.hex_fc.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsOrthogonalSumLatticeSameLatticedSpace
import Theorems.hex_dc.hex_95.Thm_GlobalTheory_GridJoin_SameSp_perm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped Pointwise TensorProduct InnerProductSpace nonZeroDivisors
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.GridJoin
variable {D : D7} {Γ : Type} [Group Γ] [Fintype Γ] {Pl0 T : Type} {A : FamIn D.what₂.LL Γ Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks} {sc : GlobalTheory.ChiGrid.Consts}
namespace GlobalTheory.GridJoin
namespace NodeAgree
theorem _root_.solution {N : GlobalTheory.Grid.Node D} {G G' : GlobalTheory.ChiGrid.GridData R.toLevCh sc} {W : G.Weil} {W₁ W₂ : G'.Weil}
    (h : SameWeil W W₁) (hc : W₂.cart = W₁.cart) {X : GlobalTheory.ChiGrid.Node}
    (hb : X ≠ .top 0 → ∀ τ, ∃ σ : Equiv.Perm (Fin (G'.V X).rank), W₂.onb X τ = (W₁.onb X τ).submatrix id σ)
    (a : NodeAgree N W₂ X) : NodeMatch N W X := by
  have hN := h.node X
  refine ⟨?_, a.lat.trans hN.lat, a.cart.trans ((heq_of_eq (congrFun hc X)).trans (h.cart X)), fun hX => ?_⟩
  · rw [a.sp]
    exact hN.sp
  · choose σ₁ hσ₁ using hb hX
    obtain ⟨σ, hσ⟩ := hN.sp.perm (h.onb X) σ₁
    exact ⟨σ, a.onb.trans ((heq_of_eq (funext hσ₁)).trans hσ)⟩
end NodeAgree
end GlobalTheory.GridJoin

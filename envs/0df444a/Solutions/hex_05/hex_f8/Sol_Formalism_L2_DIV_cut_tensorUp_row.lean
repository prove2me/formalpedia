-- Prove2me | solution 1 for Formalism.L2.DIV.cut_tensorUp_row
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T08:36:50.69913+00:00
-- url     : https://prove2.me/submissions/44dd7c0d-8679-42ca-9478-ed2083d4f65e

import Mathlib
import Definitions.hex_e2.hex_62.Def_Formalism_LocalToGlobal_Divisibility_RowSideTie
import Definitions.hex_28.hex_2a.Def_Formalism_LocalToGlobal_Divisibility_TiedLemmas
import Theorems.hex_bd.hex_65.Thm_Formalism_L2_DIV_cut_tensorUp
import Theorems.hex_37.hex_71.Thm_Formalism_L2_DIV_restRowsFiniteGroupCard_pos
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.DivisionValues Formalism.L2.Indef
open TensorProduct Formalism.BasicNotions.Rows
namespace Formalism.L2.DIV
theorem _root_.solution {D : Formalism.BasicNotions.D7} {EE : Type} [NormedAddCommGroup EE] [InnerProductSpace ℂ EE] [FiniteDimensional ℂ EE]
    (X : Formalism.BasicNotions.RowSide D EE) (hO : IsDedekindDomain D.what₂.O) (ι : D.what₂.O →+* 𝓞 D.what₂.LL)
    (hι : Function.Injective ι) (hιO : ∀ a, ((ι a : 𝓞 D.what₂.LL) : D.what₂.LL) = D.what₂.OtoLL a)
    (hA : X.AIntegral) (μ : D.what₂.Tup) (hF : OForm (X.Mtilde μ)) (x : X.Amb μ) :
    (∃ (s : Finset (X.Amb μ)) (c : X.Amb μ → 𝓞 D.what₂.LL),
        (s : Set (X.Amb μ)) ⊆ (X.Mtilde μ).carrier ∩ (X.V0 μ : Set (X.Amb μ)) ∧
        x = ∑ y ∈ s, D.what₂.embLL (c y : D.what₂.LL) • y) ↔
      ((∃ c : X.Amb μ → 𝓞 D.what₂.LL, x = ∑ v ∈ (X.Mtilde μ).gen, D.what₂.embLL (c v : D.what₂.LL) • v) ∧
        x ∈ X.V0 μ) := by
  haveI := hO
  exact cut_tensorUp D.what₂.embLL ι hι (fun a => by rw [hιO]; rfl) (X.Mtilde μ) hF (X.eOp μ)
    (X.eOp_idem μ) (restRowsFiniteGroupCard_pos D).ne' (fun y hy => hA μ y hy) x
end Formalism.L2.DIV

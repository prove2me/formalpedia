-- Prove2me | solution 1 for Formalism.IndefR.CxPass.In.partPr_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T12:15:30.919226+00:00
-- url     : https://prove2.me/submissions/b6495efd-facf-4d3b-a9dc-71cd4f340d4d

import Mathlib
import Definitions.hex_15.hex_fc.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassSk
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_50.hex_4e.Def_Formalism_BranchSandwichDivisors_StatementL
import Definitions.hex_ae.hex_e3.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassMet

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.CxPass
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx Formalism.L2.GlobalTheoryTheory.DivPassage
open Formalism.IndefR.CxPass.In
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {m : ℕ}
  (I : In K G Pl0 T m)
namespace Formalism.IndefR.CxPass.In
theorem _root_.solution {Bs : DefBase K} (D1 D2 : DefSide Bs) (h1 : D1.WF) (h2 : D2.WF)
    (M : Matrix (Fin (D2.dQ Bs.μ0)) (Fin (D1.dQ Bs.μ0)) K)
    (hM : ∀ p x, x ∈ D1.Qp Bs.μ0 p → M *ᵥ x ∈ D2.Qp Bs.μ0 p) (p : Bs.Ix) (x : Fin (D1.dQ Bs.μ0) → K) :
    partPr D2 Bs.μ0 p *ᵥ (M *ᵥ x) = M *ᵥ (partPr D1 Bs.μ0 p *ᵥ x) := by
  conv_lhs => rw [← sum_partPr_mulVec D1 Bs.μ0 h1.Qp_indep h1.Qp_top x]
  rw [Matrix.mulVec_sum, Matrix.mulVec_sum, Finset.sum_eq_single p]
  · exact partPr_self D2 Bs.μ0 h2.Qp_indep h2.Qp_top (hM p _ (partPr_mem D1 Bs.μ0 h1.Qp_indep h1.Qp_top p x))
  · intro q _ hqp
    exact partPr_other D2 Bs.μ0 h2.Qp_indep h2.Qp_top (hM q _ (partPr_mem D1 Bs.μ0 h1.Qp_indep h1.Qp_top q x))
      (Ne.symm hqp)
  · intro hp; exact absurd (Finset.mem_univ p) hp
end Formalism.IndefR.CxPass.In

-- Prove2me | solution 1 for Formalism.L2.Col.GSD.Dua.jOf_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T17:07:10.727711+00:00
-- url     : https://prove2.me/submissions/559b3351-821a-4eb3-963a-719d427f533b

import Definitions.hex_8c.hex_ea.Def_Formalism_LocalToGlobal_Columns_TiedValFi
import Definitions.hex_b3.hex_4e.Def_Formalism_LocalToGlobal_Columns_RecordInst
import Definitions.hex_ca.hex_6d.Def_Formalism_LocalToGlobal_Columns_TiedPer
import Theorems.hex_28.hex_a2.Thm_Formalism_L2_Col_GSD_Ev_sharp_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG Formalism.L2.Forms
open Formalism.L2.Col.GSD
variable {K : Type} [Field K] [NumberField K] [StarRing K]
open Formalism.L2.Col.GSD.Dua
variable {S S' : GSD K} (P : Dua S S') (σ : K →+* ℂ)
variable {σ} (E : S.Ev σ) {ι : Type} [Fintype ι]
namespace Formalism.L2.Col.GSD.Dua
theorem _root_.solution (b : ι → S'.EqFun) (z : ι → ℂ) (c : S.Cl) : P.jOf E b z c ∈ Submodule.span ℂ (Set.range E.ev) :=
  Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _ (E.sharp_mem _)
end Formalism.L2.Col.GSD.Dua

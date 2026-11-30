-- Prove2me | solution 1 for P2M_Formalism_MainNotions_product_first_zeroth_parts_muMax_line__e81e7964baed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T23:07:07.095912+00:00
-- url     : https://prove2.me/submissions/7fb9891f-16b9-4ae5-8e07-d02cce657e93

import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_31.hex_02.Def_Formalism_GL3MeanSquares_PrimeOrderRamificationResults
import Definitions.hex_a8.hex_3f.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_OrthSum
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_aa.hex_da.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_Pc
import Definitions.hex_e8.hex_ba.Def_Formalism_SharpRestriction_GlobalSchurBounds_FiniteModelOfAdmissibleTransports
import Theorems.hex_88.hex_2e.Thm_Formalism_MainNotions_product_first_zeroth_parts_rank_nat
import Theorems.hex_80.hex_3d.Thm_Formalism_MainNotions_product_first_zeroth_parts_muMax_line
import Theorems.hex_b4.hex_36.Thm_Formalism_MainNotions_product_first_zeroth_parts_finrank_Vl
import Theorems.hex_3e.hex_56.Thm_Formalism_MainNotions_product_first_zeroth_parts_ramL_ne_bot
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.product_first_zeroth_parts
open Formalism.BasicNotions Classical NumberField
open Formalism.LogVandermondeBounds.product_first_zeroth_parts (pair opU opD nmV nmP trV trP opGs opGsStar opFF diaP diaV)
variable (D : D7) (u : D.what₂.Word)
attribute [instance] Unf.LcFin
variable {D u}
variable (D u)
variable {D u}
variable (D u)
variable {D u}
variable (D u)
variable {D u}
variable (D u)
attribute [instance] FreeT.XFin FreeT.act
variable {D u}
namespace Formalism.MainNotions.product_first_zeroth_parts
theorem _root_.solution (hS : HidaSetting D u) (W : FreeT D u) : (D.fm u).ramLat.muMax ≤ ((D.fm u).lat 0).muMax := by
  by_cases hd : D.duS u = 0
  · have : Module.Finite D.what₂.LL (Vl D u 0) := Module.Finite.of_basis ((D.fm u).lat 0).b
    have hsub : Subsingleton (Vl D u 0) := Module.finrank_zero_iff.mp (by rw [finrank_Vl, hd])
    have e : (D.fm u).ramL = ((D.fm u).lat 0).L :=
      le_antisymm inf_le_left (fun x _ => by rw [Subsingleton.elim x 0]; exact Submodule.zero_mem _)
    show Formalism.HN.muMaxDef ((D.fm u).lat 0).b ((D.fm u).lat 0).X (D.fm u).ramL ≤ _
    rw [e]; exact le_rfl
  · refine muMax_line (ramL_ne_bot ?_)
    have h := rank_nat W
    have hf : 0 < D.R.f := by unfold Ranks.f Ranks.n; positivity
    have hN := D.R.N_pos D.R.m
    have h2 : 0 < 2 * D.R.f * D.R.N D.R.m := Nat.mul_pos (Nat.mul_pos two_pos hf) hN
    have hT : 0 < (D.mem u).A.T - 1 - 1 := by have := hS.1; omega
    by_contra h0
    have h0' : (D.mem u).A.du = 0 := by omega
    rw [h0', zero_mul] at h
    exact absurd h.symm (Nat.mul_pos (Nat.pos_of_ne_zero hd) (pow_pos hT _)).ne'
end Formalism.MainNotions.product_first_zeroth_parts

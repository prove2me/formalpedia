-- Prove2me | solution 1 for Formalism.MainNotions.product_first_zeroth_parts.Unf.Nm_U
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:58:01.697561+00:00
-- url     : https://prove2.me/submissions/ce028b73-e9a8-412a-ba4e-60042659d457

import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_31.hex_02.Def_Formalism_GL3MeanSquares_PrimeOrderRamificationResults
import Definitions.hex_a8.hex_3f.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_OrthSum
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_aa.hex_da.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_Pc
import Definitions.hex_e8.hex_ba.Def_Formalism_SharpRestriction_GlobalSchurBounds_FiniteModelOfAdmissibleTransports
import Theorems.hex_a0.hex_58.Thm_Formalism_MainNotions_product_first_zeroth_parts_Unf_ext_P
import Theorems.hex_80.hex_a4.Thm_Formalism_MainNotions_product_first_zeroth_parts_Unf_P_U
import Theorems.hex_ef.hex_d6.Thm_Formalism_MainNotions_product_first_zeroth_parts_Unf_P_Nm
import Theorems.hex_2d.hex_9f.Thm_Formalism_MainNotions_product_first_zeroth_parts_Unf_nmV_zero
import Theorems.hex_00.hex_6f.Thm_Formalism_LogVandermondeBounds_product_first_zeroth_parts_ramified_lattice_operator_identity
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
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
open Formalism.MainNotions.product_first_zeroth_parts.Unf
variable {i : ℕ} {v : (D.mem u).A.vT} (H : Unf D u i v)
include H
variable {φ : Fn D u i} (hφ : φ ∈ (D.fm u).Fi i) (hN : Nm D u i v φ = 0)
include hφ hN
namespace Formalism.MainNotions.product_first_zeroth_parts.Unf
theorem _root_.solution (hU : Uop D u i v φ ∈ (D.fm u).Fi i) : Nm D u i v (Uop D u i v φ) = 0 := by
  apply H.ext_P; intro Λ f hf; funext y
  rw [H.P_Nm hU Λ hf, map_zero]
  have : nmP (fun f => H.P Λ f (Uop D u i v φ) y) f = nmP (opU (fun x => H.Q Λ x φ y)) f := by
    unfold nmP diaP; refine Finset.sum_congr rfl (fun c _ => ?_)
    exact H.P_U hφ Λ (smul_ne_zero c.ne_zero hf) y
  rw [this, ((Formalism.LogVandermondeBounds.product_first_zeroth_parts.ramified_lattice_operator_identity _ _ ℂ).1 _ (H.nmV_zero hφ hN Λ y)).1 f]; rfl
end Formalism.MainNotions.product_first_zeroth_parts.Unf

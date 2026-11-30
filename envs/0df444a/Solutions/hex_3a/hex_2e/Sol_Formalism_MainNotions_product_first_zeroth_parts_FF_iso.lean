-- Prove2me | solution 1 for Formalism.MainNotions.product_first_zeroth_parts.FF_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:38:16.459539+00:00
-- url     : https://prove2.me/submissions/b9dfbc37-1bdb-48ab-8a98-15a0e5fe8a0c

import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_31.hex_02.Def_Formalism_GL3MeanSquares_PrimeOrderRamificationResults
import Definitions.hex_a8.hex_3f.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_OrthSum
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_aa.hex_da.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_Pc
import Definitions.hex_e8.hex_ba.Def_Formalism_SharpRestriction_GlobalSchurBounds_FiniteModelOfAdmissibleTransports
import Theorems.hex_40.hex_a7.Thm_Formalism_MainNotions_product_first_zeroth_parts_Unf_adjoint
import Theorems.hex_9a.hex_f3.Thm_Formalism_MainNotions_product_first_zeroth_parts_mem_MramI
import Theorems.hex_7b.hex_ab.Thm_Formalism_MainNotions_product_first_zeroth_parts_ram_of
import Theorems.hex_1d.hex_40.Thm_Formalism_MainNotions_product_first_zeroth_parts_ipC_smul_left
import Theorems.hex_49.hex_f3.Thm_Formalism_MainNotions_product_first_zeroth_parts_Gs_ram
import Theorems.hex_96.hex_d3.Thm_Formalism_MainNotions_product_first_zeroth_parts_FF_DGs
import Theorems.hex_8a.hex_d2.Thm_Formalism_MainNotions_product_first_zeroth_parts_Gs_iso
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
variable (hF : FiSt D u) (hM : DiaMul D u) (hX : CrossDia D u) (hU : UnfAll D u)
include hF hM hX hU
namespace Formalism.MainNotions.product_first_zeroth_parts
theorem _root_.solution {i : ℕ} (hi : i ≤ D.R.m) (v) {φ ψ : Fn D u i} (hφ : φ ∈ MramI D u i) (hψ : ψ ∈ MramI D u i) :
    (D.fm u).ipC i (FFop D u i v φ) (FFop D u i v ψ) = ((D.mem u).A.T : ℂ) ^ D.R.N i * (D.fm u).ipC i φ ψ := by
  obtain ⟨H⟩ := hU i hi v
  have hα := Gs_ram hF hM hX hU hi v hφ
  have hβ := Gs_ram hF hM hX hU hi v hψ
  have rα := ram_of hF hM hX hU i hi v _ hα
  have rβ := ram_of hF hM hX hU i hi v _ hβ
  have hDα := (mem_MramI.mp rα.2.1).1
  rw [FF_DGs hF hM hX hU hi v hφ, FF_DGs hF hM hX hU hi v hψ,
    ← H.adjoint hDα (mem_MramI.mp hβ).1 ((hF i hi v _ hDα).1) (mem_MramI.mp rβ.2.1).1,
    rα.2.2.2.2.2, ipC_smul_left, Gs_iso hF hM hX hU hi v hφ hψ, map_pow, Complex.conj_natCast, ← mul_assoc,
    ← pow_succ, Nat.sub_add_cancel (D.R.N_pos i)]
end Formalism.MainNotions.product_first_zeroth_parts

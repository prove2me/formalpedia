-- Prove2me | solution 1 for Formalism.L2.DIV.du_row_colLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T10:54:56.693151+00:00
-- url     : https://prove2.me/submissions/bd416a3f-b20d-4c53-a90a-1725ebe7dbbf

import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
import Definitions.hex_c2.hex_9d.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_TauLatticeLatticeHolds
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
open MvPolynomial NumberField IsDedekindDomain
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
namespace Formalism.L2.DIV
theorem _root_.solution (B : GL (Fin n) K) (j : Fin n) {z : Fin n → K} (hz : z ∈ colLat B) :
    (fun b : Fin n => ((B⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) j b) ⬝ᵥ z ∈ (1 : Submodule (𝓞 K) K) := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨k, rfl⟩ := hz
    have : (fun b : Fin n => ((B⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) j b) ⬝ᵥ
        (fun a : Fin n => (B : Matrix (Fin n) (Fin n) K) a k) =
        (((B⁻¹ * B : GL (Fin n) K)) : Matrix (Fin n) (Fin n) K) j k := by
      rw [Units.val_mul, Matrix.mul_apply]; rfl
    rw [this, inv_mul_cancel, Units.val_one, Matrix.one_apply]
    split_ifs
    · exact Submodule.mem_one.2 ⟨1, map_one _⟩
    · exact zero_mem _
  | zero => rw [dotProduct_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [dotProduct_add]; exact add_mem hx hy
  | smul c x _ hx => rw [dotProduct_smul]; exact Submodule.smul_mem _ _ hx
end Formalism.L2.DIV

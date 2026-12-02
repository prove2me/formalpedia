-- Prove2me | solution 2 for Formalism.L2.DIV.du_gLat_lattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T09:41:40.001876+00:00
-- url     : https://prove2.me/submissions/652d5cc0-d9fa-41bc-b04a-cc2c2b29cbe1

import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
import Definitions.hex_c2.hex_9d.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_TauLatticeLatticeHolds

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
theorem _root_.solution (g : GL (Fin n) K) (M : Submodule (𝓞 K) (Fin n → K)) (hM : Submodule.IsLattice K M) :
    Submodule.IsLattice K (gLat g M) := by
  constructor
  · exact hM.fg.map _
  · rw [eq_top_iff]
    intro z _
    have h1 : ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ z ∈ Submodule.span K (M : Set (Fin n → K)) := by
      rw [hM.span_eq_top]; trivial
    have h2 : (Submodule.span K (M : Set (Fin n → K))).map (Matrix.mulVecLin (g : Matrix (Fin n) (Fin n) K)) ≤
        Submodule.span K (gLat g M : Set (Fin n → K)) := by
      rw [Submodule.map_span]
      refine Submodule.span_mono ?_
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨y, hy, rfl⟩
    have h3 := h2 ⟨_, h1, rfl⟩
    rwa [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Matrix.one_mulVec] at h3
end Formalism.L2.DIV

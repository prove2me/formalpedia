-- Prove2me | solution 1 for GlobalTheory.ChainPts.SysB.exists_linear_extend_pi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T00:58:43.173542+00:00
-- url     : https://prove2.me/submissions/4782b745-b9b9-4b48-a380-ab3aaa80e6d8

import Mathlib
import Definitions.hex_db.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActMatApply
import Definitions.hex_b9.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearExtendPi
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped Pointwise
open GlobalTheory GlobalTheory.ChainPts GlobalTheory.ChainPts.SysB
open GlobalTheory.RingChain GlobalTheory.PerfdLat
namespace GlobalTheory.ChainPts.SysB
theorem _root_.solution {A R : Type} [CommRing A] [CommRing R] (φ : A →+* R) {n r : ℕ}
    (g : (Fin n → A) →ₗ[A] (Fin r → A)) :
    ∃ G : (Fin n → R) →ₗ[R] (Fin r → R), ∀ v, G (fun i => φ (v i)) = fun l => φ (g v l) := by
  refine ⟨Matrix.toLin' ((LinearMap.toMatrix' g).map φ), fun v => funext fun l => ?_⟩
  conv_rhs => rw [← Matrix.toLin'_toMatrix' g]
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, RingHom.map_mulVec]
  rfl
end GlobalTheory.ChainPts.SysB

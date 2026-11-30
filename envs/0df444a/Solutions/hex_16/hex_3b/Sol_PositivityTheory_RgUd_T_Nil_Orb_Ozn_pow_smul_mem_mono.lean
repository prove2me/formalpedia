-- Prove2me | solution 1 for PositivityTheory.RgUd.T.Nil.Orb.Ozn.pow_smul_mem_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:17:52.441083+00:00
-- url     : https://prove2.me/submissions/c1c6dbc2-426b-4ca3-a88d-bda434f8d056

import Definitions.hex_4b.hex_fa.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_OrbitIntegrals_ZNClosed
import Definitions.hex_8a.hex_d7.Def_GroundTheory_AutomorphicForms_GLnLocal
import Definitions.hex_30.hex_d7.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsBisExtra
import Definitions.hex_85.hex_f7.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_OrbitIntegrals_CompactPowers_ExistsPowSmulMemOfIsCompact
import Theorems.hex_a6.hex_85.Thm_PositivityTheory_RgUd_T_Nil_Orb_Ozn_ball_mono
import Theorems.hex_f7.hex_87.Thm_PositivityTheory_RgUd_T_Nil_Orb_Ozn_smul_mem_ball
import Theorems.hex_ea.hex_d6.Thm_PositivityTheory_RgUd_T_Nil_Orb_Ozn_q_lt_one
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix ValuativeRel Topology Filter Set
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil PositivityTheory.RgUd.T.Nil.Orb PositivityTheory.RgUd.T.Nil.Orb.Ozn
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil PositivityTheory.RgUd.T.Nil.Orb GroundTheory.Automorphic.GLnLocal
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
namespace PositivityTheory.RgUd.T.Nil.Orb.Ozn
theorem _root_.solution {M : Matrix (Fin n) (Fin n) k} {a b : ℕ} (hab : a ≤ b) (h : (ϖ k ^ a) • M ∈ ball n 1) :
    (ϖ k ^ b) • M ∈ ball n 1 := by
  have e : (ϖ k ^ b) • M = (ϖ k ^ (b - a)) • ((ϖ k ^ a) • M) := by
    rw [smul_smul, ← pow_add, Nat.sub_add_cancel hab]
  rw [e]
  refine ball_mono ?_ (smul_mem_ball _ h)
  rw [map_pow, mul_one]
  exact pow_le_one₀ zero_le q_lt_one.le
end PositivityTheory.RgUd.T.Nil.Orb.Ozn

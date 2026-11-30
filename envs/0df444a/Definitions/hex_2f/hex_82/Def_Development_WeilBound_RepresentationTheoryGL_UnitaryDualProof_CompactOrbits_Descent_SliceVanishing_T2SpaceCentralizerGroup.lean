-- Prove2me | Definitions.hex_2f.hex_82.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_Descent_SliceVanishing_T2SpaceCentralizerGroup
-- name    : Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_Descent_SliceVanishing_T2SpaceCentralizerGroup
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T08:48:40.944677+00:00
-- url     : https://prove2.me/theorems/2f8256b8-aa9a-5922-b41d-c9ce999204f5
-- title:
--   T2 Space Centralizer Group
-- statement:
--   Definitions and structural lemmas for T2 Space Centralizer Group, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/Descent/SliceVanishing/T2SpaceCentralizerGroup.lean

import Definitions.hex_20.hex_3f.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_Descent_SliceVanishing_ContinuousCj
import Theorems.hex_fa.hex_3e.Thm_PositivityTheory_RgUd_T_Desc_Asm_t2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Polynomial GroundTheory.Automorphic GroundTheory.Automorphic.Whittaker
namespace PositivityTheory.RgUd.T.Desc.SLF
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Desc
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
theorem t2k : T2Space k := Asm.t2
instance t2Space_centralizer_group (Z : Subalgebra k (Matrix (Fin n) (Fin n) k)) : T2Space (GzS Z) := by
  have : T2Space k := t2k
  infer_instance
instance gzs_td (Z : Subalgebra k (Matrix (Fin n) (Fin n) k)) : TotallyDisconnectedSpace (GzS Z) := by
  infer_instance
instance gzs_sc (Z : Subalgebra k (Matrix (Fin n) (Fin n) k)) : SecondCountableTopology (GzS Z) := by
  have : SecondCountableTopology (GL (Fin n) k) := GlobalTheory.SplitFlip.secondCountable_GL
  exact TopologicalSpace.Subtype.secondCountableTopology _
instance gzs_sig (Z : Subalgebra k (Matrix (Fin n) (Fin n) k)) : SigmaCompactSpace (GzS Z) := by
  infer_instance
end PositivityTheory.RgUd.T.Desc.SLF



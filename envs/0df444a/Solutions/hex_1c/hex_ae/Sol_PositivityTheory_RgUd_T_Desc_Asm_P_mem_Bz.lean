-- Prove2me | solution 1 for PositivityTheory.RgUd.T.Desc.Asm.P_mem_Bz
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:09:15.515427+00:00
-- url     : https://prove2.me/submissions/c2eea9fc-1158-4633-9976-863c07471867

import Definitions.hex_05.hex_36.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_Descent_SliceVan
import Definitions.hex_6e.hex_37.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsRestSide
import Definitions.hex_6f.hex_bf.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_Descent_NilpotentPowers_IsNilpotentPowSub
import Theorems.hex_76.hex_49.Thm_PositivityTheory_RgUd_T_Desc_Asm_comm_aeval

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Polynomial ValuativeRel
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Desc PositivityTheory.RgUd.T.Desc.Asm
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Desc
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
namespace PositivityTheory.RgUd.T.Desc.Asm
theorem _root_.solution {Z : Subalgebra k (Matrix (Fin n) (Fin n) k)} {x} (hx : x ∈ Bz Z) (P : k[X]) :
    aeval x P ∈ Bz Z := fun a ha => comm_aeval (hx a ha) P
end PositivityTheory.RgUd.T.Desc.Asm

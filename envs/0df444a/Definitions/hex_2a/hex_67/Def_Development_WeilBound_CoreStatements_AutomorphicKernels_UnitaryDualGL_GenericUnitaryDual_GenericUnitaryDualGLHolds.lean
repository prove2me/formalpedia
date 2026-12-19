-- Prove2me | Definitions.hex_2a.hex_67.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitaryDualGL_GenericUnitaryDual_GenericUnitaryDualGLHolds
-- name    : Development_WeilBound_CoreStatements_AutomorphicKernels_UnitaryDualGL_GenericUnitaryDual_GenericUnitaryDualGLHolds
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-19T00:55:30.21223+00:00
-- url     : https://prove2.me/theorems/2a6732ab-307e-55d7-a92b-8d8030b9832b
-- title:
--   Generic Unitary Dual GLHolds
-- statement:
--   Definitions and structural lemmas for Generic Unitary Dual GLHolds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/UnitaryDualGL/GenericUnitaryDual/GenericUnitaryDualGLHolds.lean

import Mathlib
import Definitions.hex_88.hex_c2.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitaryDualGL_GenericUnitaryDual_CongrProd
import Definitions.hex_cf.hex_81.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitaryDualGL_GenericUnitaryDual_PNueq
import Definitions.hex_ec.hex_90.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitaryDualGL_GenericUnitaryDual_PReorder
import Definitions.hex_3e.hex_04.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitaryDualGL_GenericUnitaryDual_PComb
import Definitions.hex_58.hex_2a.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_GenericIrreducibility_GenUnitCCOf
import Definitions.hex_bf.hex_17.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_GenericIrreducibility_GenericUnitary_IsGenericOfEquiv
import Definitions.hex_b6.hex_79.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_RamifiedExponentBounds_LocalExpBoundHolds
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel
namespace PositivityTheory.Gud.Fin
open PositivityTheory.Gud.Pf
section Local
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
def readOff (Γ : Segment k) : Option (IrrGL k × ℝ) :=
  open Classical in
  if hex : ∃ p : IrrGL k × ℝ, ∃ Δ : Segment k, PositivityTheory.UdReth2.IsCentred Δ ∧ IsLSeg Δ p.1.rep ∧ Γ = Δ.nu (p.2 : ℂ)
  then some (Classical.choose hex) else none
end Local
end PositivityTheory.Gud.Fin
end



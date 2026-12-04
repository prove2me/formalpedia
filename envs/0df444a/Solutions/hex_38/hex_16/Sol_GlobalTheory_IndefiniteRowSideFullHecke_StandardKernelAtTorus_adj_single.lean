-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.StandardKernelAtTorus.adj_single
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:11:18.076554+00:00
-- url     : https://prove2.me/submissions/aa2b820e-da0e-44f0-a756-ddab26c08c78

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_cb.hex_e3.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_StandardKernelAtTorus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.StandardKernelAtTorus
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions
variable {E : Type} [Field E] [StarRing E] {a b : ℕ}
theorem solution (x : HomE E a b) (β : Fin b) (α : Fin a) :
    adj x (Pi.single β 1) α = star (x (Pi.single α 1) β) := by
  simp [adj, Pi.single_apply]

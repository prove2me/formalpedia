-- Prove2me | solution 1 for Formalism.L2.Col.stdNabL_ne_bot
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:23:12.147806+00:00
-- url     : https://prove2.me/submissions/ff5310b5-aa1f-4201-b0df-6305888a7d0d

import Mathlib
import Definitions.hex_c4.hex_1b.Def_Formalism_LocalToGlobal_Columns_SummandSlopeAtDecoratedLattice
import Definitions.hex_bf.hex_77.Def_Formalism_LocalToGlobal_Columns_ToHLatLemmas
import Definitions.hex_59.hex_71.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
import Definitions.hex_b1.hex_4b.Def_Formalism_LocalToGlobal_Columns_BrzColLatOneLattice
import Theorems.hex_93.hex_5f.Thm_Formalism_L2_Col_isLattice_ne_bot
import Theorems.hex_5e.hex_48.Thm_Formalism_L2_Col_stdNabL_isLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.HermitianLattices.TraceIntegrality
variable (K : Type) [Field K] [NumberField K] [StarRing K] {n : ℕ} (lam : DomWeight n)
theorem solution : stdNabL K lam ≠ ⊥ := by
  exact isLattice_ne_bot (stdNabL_isLattice K lam)

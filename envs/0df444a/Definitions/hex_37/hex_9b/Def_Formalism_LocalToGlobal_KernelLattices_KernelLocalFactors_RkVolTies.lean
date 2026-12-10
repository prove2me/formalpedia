-- Prove2me | Definitions.hex_37.hex_9b.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_RkVolTies
-- name    : Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_RkVolTies
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-10T14:43:40.777794+00:00
-- url     : https://prove2.me/theorems/379b89fb-82a3-5f23-8344-b9736eada584
-- title:
--   Rk Vol Ties
-- statement:
--   Definitions and structural lemmas for Rk Vol Ties, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/RkVolTies.lean

import Mathlib
import Definitions.hex_83.hex_4d.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData
import Definitions.hex_96.hex_22.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_AmbOfENeSd
import Definitions.hex_d5.hex_7f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PeriodLatticeFinitelyGenerated
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm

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
namespace Formalism.L2.Ker.Cd
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Th1.H Formalism.L2.Col
variable {D : Car} {X : Fields}
def Seam.push (s : Seam D X) {a b : ℕ} (F : VCx X.Tau a b → ℂ) : TaylorLogMetric.VC D a b → ℂ := fun z => F fun τ => z (s.iT τ)
def Seam.pt (s : Seam D X) {a b : ℕ} (t : VCx X.Tau a b) : TaylorLogMetric.VC D a b := fun τ => t (s.iT.symm τ)
variable (s : Seam D X) {a b : ℕ}
end Formalism.L2.Ker.Cd



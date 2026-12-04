-- Prove2me | solution 1 for GlobalTheory.HWL.EtMod.repr_jB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T02:49:01.732464+00:00
-- url     : https://prove2.me/submissions/4b4675ea-4889-4249-b4a3-3c397dd578c3

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_91.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachInclusionInjectiveSaturatedInterStatement
import Definitions.hex_ea.hex_56.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FixedByCyclotomicKernelEtalePhiSolutionMemWachStatement
import Definitions.hex_d7.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ResEqOneIff
import Theorems.hex_78.hex_9b.Thm_GlobalTheory_HWL_EtMod_jB_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.EtMod
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL
variable {O E R : Type} [CommRing O] [CommRing E] [CommRing R] [Algebra O E] [Algebra O R]
  {M M' : Type} [AddCommGroup M] [Module R M] [Module O M] [IsScalarTower O R M]
  [AddCommGroup M'] [Module R M'] [Module O M'] [IsScalarTower O R M']
namespace GlobalTheory.HWL.EtMod
theorem _root_.solution (ι : E →ₐ[O] R) {r : ℕ} (e : Module.Basis (Fin r) R M) (x : Fin r → E) (i) :
    e.repr (jB ι e x) i = ι (x i) := by
  rw [jB_apply, e.repr_sum_self]
end GlobalTheory.HWL.EtMod

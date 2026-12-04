-- Prove2me | solution 1 for GlobalTheory.TwU.LawAll.lkB_same
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T13:33:15.653475+00:00
-- url     : https://prove2.me/submissions/637f24f2-4663-4967-b54a-d7711faa99a2

import Mathlib
import Definitions.hex_c5.hex_4b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntPull
import Definitions.hex_fc.hex_19.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_LocalLevelIsKOneAtT
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_93.hex_ca.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_FdOfCharts
import Definitions.hex_0b.hex_da.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceRepresentativesLaw
import Definitions.hex_24.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NatCastMemOfPlace
import Definitions.hex_2b.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelThetaAdmissibleLatticesStatement
import Definitions.hex_48.hex_34.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IteratedFDerivConstSmulOfNe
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
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.L2.Ker Formalism.L2.PairingIndexBounds.F GlobalTheory.TwU TensorProduct
open GlobalTheory GlobalTheory.TwU GlobalTheory.TwU.LawAll
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {p : ℕ} [Fact p.Prime] (X : Sys p) (Kc : Type) [Field Kc] [Algebra (Formalism.L2.G.Pend.K0 p) Kc] [Algebra X.G.Kf Kc] (j : ℕ)
  (A : ∀ v : X.Pl, GL (Fin ((X.Pj j).m + 1)) (X.G.P.Qq v))
namespace GlobalTheory.TwU.LawAll
theorem _root_.solution (v : X.Pl) (s : Fin (X.G.P.n' v)) (a a' : Fin (NN X.G.P.m X.t j)) (b : Fin (NN X.G.P.m X.t (j + 1))) :
    LkB X Kc j A ⟨v, (s, a, b)⟩ ⟨v, (s, a', b)⟩ = cf X Kc j A v s a a' := by
  unfold LkB
  rw [Finset.sum_eq_single a']
  · rw [if_pos rfl]
  · intro a'' _ hne
    rw [if_neg]
    intro hh
    exact hne (congrArg (fun z : X.ZA j => z.2.2.1) hh).symm
  · intro hh
    exact absurd (Finset.mem_univ _) hh
end GlobalTheory.TwU.LawAll

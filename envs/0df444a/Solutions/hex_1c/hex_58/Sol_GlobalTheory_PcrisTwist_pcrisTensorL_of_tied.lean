-- Prove2me | solution 1 for GlobalTheory.PcrisTwist.pcrisTensorL_of_tied
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T13:03:11.194874+00:00
-- url     : https://prove2.me/submissions/52ad43c5-b7de-464b-99c7-82dc9c1316e8

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_2f.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CentralIdemCoeff
import Definitions.hex_c1.hex_58.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FontaineFormalismOfRegular
import Definitions.hex_5f.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgClosureTensorBcrisToBdRInjective
import Definitions.hex_23.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BcrisRegularOfTensorInj
import Definitions.hex_27.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TateTwistMultiplicationIntertwines
import Theorems.hex_41.hex_cb.Thm_GlobalTheory_PcrisTwist_inertia_twist
import Theorems.hex_61.hex_8d.Thm_GlobalTheory_PcrisTwist_inertia_dual
import Theorems.hex_62.hex_7c.Thm_GlobalTheory_MemLoc_FitsEx_exists_fits
import Theorems.hex_e1.hex_f0.Thm_GlobalTheory_MemLoc_TensorInj_tensorInj
import Theorems.hex_31.hex_b3.Thm_GlobalTheory_MemLoc_core_regular
import Theorems.hex_fa.hex_56.Thm_GlobalTheory_Published_FontaineBcris_tensorInj
import Theorems.hex_e1.hex_05.Thm_GlobalTheory_RegularRing_fracInv
import Theorems.hex_d7.hex_22.Thm_GlobalTheory_RegularRing_isDomain_of_tied
import Theorems.hex_5a.hex_b9.Thm_GlobalTheory_RegularRing_lineUnit


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module TensorProduct GlobalTheory.Pass GlobalTheory.IndefiniteRowSideFullHecke.CrystallineSubrepresentation GlobalTheory.FontCmp
open GlobalTheory.RegularRing
open GlobalTheory GlobalTheory.PcrisTwist
namespace GlobalTheory.PcrisTwist
theorem _root_.solution : ∀ (L : LocTheory) (A : ∀ (l : ℕ) [Fact l.Prime], LocAinf l (L l)),
    (∀ (l : ℕ) [Fact l.Prime], Nonempty (LocTied l (L l) (A l))) → PcrisTensorL L := by
  intro L AI hT l _ K K' LL h hN hF hS A A' Sig Sig' hA hI
  obtain ⟨T⟩ := hT l
  obtain ⟨C, hfit⟩ := GlobalTheory.MemLoc.FitsEx.exists_fits l (L l) (AI l) T
  haveI := LL.2
  haveI := isDomain_of_tied T K
  have hf : FracInv (pc (L l) h hN hF hS).PD' := fun b b' hb hg =>
    fracInv hfit (GlobalTheory.MemLoc.TensorInj.tensorInj l C) K' b b' hb fun g => by
      obtain ⟨g, rfl⟩ := (GKinEquiv h).surjective g
      exact hg g
  have hu : LineUnit (pc (L l) h hN hF hS).PD' := fun b hb hg =>
    lineUnit hfit (GlobalTheory.MemLoc.core_regular l C) K' b hb fun g => by
      obtain ⟨g, rfl⟩ := (GKinEquiv h).surjective g
      exact hg g
  exact ⟨inertia_twist _ hf hu hA hI, inertia_dual _ hf hu hA hI⟩
end GlobalTheory.PcrisTwist

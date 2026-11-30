-- Prove2me | solution 1 for GlobalTheory.NModHigh.smulTot_mem_MMHigh
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T15:43:50.455799+00:00
-- url     : https://prove2.me/submissions/d64bb758-b820-4326-b404-71cd16b62c5c

import Mathlib
import Definitions.hex_cd.hex_4a.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ImageStableDegreeBounds
import Definitions.hex_a7.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilRingModHighDegreePropertyStatement
import Definitions.hex_47.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MonodromyReductionModuloHighDegree
import Theorems.hex_62.hex_87.Thm_GlobalTheory_BK_A_le_S
import Theorems.hex_86.hex_e3.Thm_GlobalTheory_BK_Hom_onPol_cls
import Theorems.hex_cf.hex_99.Thm_GlobalTheory_BK_PhiMod_smul_tot_mem_ext
import Theorems.hex_34.hex_0d.Thm_GlobalTheory_BK_coe_Eunit
import Theorems.hex_3a.hex_31.Thm_GlobalTheory_BK_hat_coe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.BK.Hom.onPol_cls
attribute [local simp] GlobalTheory.BK.coe_Eunit
attribute [local simp] GlobalTheory.BK.hat_coe



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NModHigh
open PowerSeries GlobalTheory.BK GlobalTheory.IndefiniteRowSideFullHecke.ImageStableDegreeBounds Matrix
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K]
  [IsUnitBall O K] {l e a : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] [NeZero a] [TameDescentExponentData K l e a]
attribute [local instance] GlobalTheory.NModHigh._p2m_local_instance_17695aa011_404
namespace GlobalTheory.NModHigh
theorem _root_.solution (P : PhiMod O K l e a ι) {f : ZMod a → K⟦X⟧} (hf : ∀ τ, f τ ∈ A O K)
    {v : Vec K a ι} (hv : v ∈ MMHigh P) : f • v ∈ MMHigh P := by
  change v ∈ SHigh O K l e • P.MM at hv
  change _ ∈ SHigh O K l e • P.MM
  refine Submodule.smul_induction_on (p := fun v => f • v ∈ SHigh O K l e • P.MM) hv ?_ ?_
  · intro s hs m hm
    have h1 : f • (s • m) = s • (f • m) := by
      funext τ i
      simp only [Pi.smul_apply', Pi.smul_apply, Subalgebra.smul_def, smul_eq_mul]
      ring
    rw [h1]
    exact Submodule.smul_mem_smul hs (P.smul_tot_mem_ext (fun τ => A_le_S l e (hf τ)) hm)
  · intro x y hx hy
    rw [smul_add]
    exact add_mem hx hy
end GlobalTheory.NModHigh

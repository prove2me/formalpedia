-- Prove2me | solution 1 for GlobalTheory.NModHigh.conn_mem_MMHigh
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T03:58:02.401337+00:00
-- url     : https://prove2.me/submissions/c793f9ed-ce82-4003-8e2f-45f0868dfbec

import Mathlib
import Definitions.hex_cd.hex_4a.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ImageStableDegreeBounds
import Definitions.hex_a7.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilRingModHighDegreePropertyStatement
import Definitions.hex_47.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MonodromyReductionModuloHighDegree
import Theorems.hex_86.hex_e3.Thm_GlobalTheory_BK_Hom_onPol_cls
import Theorems.hex_af.hex_51.Thm_GlobalTheory_BK_PhiMod_conn_smul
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
variable [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero a] [NeZero e]
namespace GlobalTheory.NModHigh
theorem _root_.solution (hR : RingModHigh O K l e) (P : PhiMod O K l e a ι)
    (hMM : ∀ m ∈ P.MM, P.conn m ∈ P.MM) {v : Vec K a ι} (hv : v ∈ MMHigh P) :
    P.conn v ∈ MMHigh P := by
  change v ∈ SHigh O K l e • P.MM at hv
  change _ ∈ SHigh O K l e • P.MM
  refine Submodule.smul_induction_on (p := fun v => P.conn v ∈ SHigh O K l e • P.MM) hv ?_ ?_
  · intro s hs m hm
    obtain ⟨g, hg, hgN⟩ := hR.N_stable s hs
    have h1 : P.conn (s • m) = g • m + s • P.conn m := by
      simp only [Subalgebra.smul_def, P.conn_smul, hgN]
    rw [h1]
    exact add_mem (Submodule.smul_mem_smul hg hm) (Submodule.smul_mem_smul hs (hMM m hm))
  · intro x y hx hy
    rw [map_add]
    exact add_mem hx hy
end GlobalTheory.NModHigh

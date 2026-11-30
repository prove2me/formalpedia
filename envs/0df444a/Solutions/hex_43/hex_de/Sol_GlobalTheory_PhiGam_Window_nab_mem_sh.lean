-- Prove2me | solution 1 for GlobalTheory.PhiGam.Window.nab_mem_sh
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:52:02.832187+00:00
-- url     : https://prove2.me/submissions/775aabe1-48ef-4d3e-a711-a3236344c80b

import Mathlib
import Definitions.hex_5d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PowerSeriesOneAddConstMulXMulInv
import Definitions.hex_e2.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NabBijectiveWindow
import Theorems.hex_e5.hex_cb.Thm_GlobalTheory_PhiGam_Window_mem_sh_iff
import Theorems.hex_69.hex_c8.Thm_GlobalTheory_PhiGam_Window_v_smul_mem
import Theorems.hex_fa.hex_f9.Thm_GlobalTheory_PhiGam_Window_nab_mem
import Theorems.hex_9f.hex_4d.Thm_GlobalTheory_PhiGam_Window_nab_shift

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PhiGam GlobalTheory.PhiGam.Window
open GlobalTheory.PhiGam
open scoped LaurentSeries PowerSeries
variable {k : Type} [Field k]
variable {V : Type} [AddCommGroup V] [Module k⸨X⸩ V] [Module k⟦X⟧ V] [Module k V]
  [IsScalarTower k⟦X⟧ k⸨X⸩ V] [IsScalarTower k k⸨X⸩ V] [IsScalarTower k k⟦X⟧ V]
namespace GlobalTheory.PhiGam.Window
theorem _root_.solution {l : ℕ} (R : RingPG k l) {g : V →ₗ[k] V} (hg : Semi R.γ g) {N : Submodule k⟦X⟧ V}
    (hC : CondC g N) (b : ℤ) {x : V} (hx : x ∈ sh b N) : nab g x ∈ sh b N := by
  obtain ⟨n, hn, rfl⟩ := mem_sh_iff.mp hx
  obtain ⟨n', hn', h⟩ := nab_shift R hg hC b hn
  refine mem_sh_iff.mpr ⟨_, ?_, h.symm⟩
  exact N.add_mem (N.sub_mem (nab_mem hC hn) ((N.restrictScalars k).smul_mem _ hn)) (v_smul_mem hn')
end GlobalTheory.PhiGam.Window

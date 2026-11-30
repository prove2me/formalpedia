-- Prove2me | solution 1 for GlobalTheory.PsiShiftProof.psiK_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:26:29.971186+00:00
-- url     : https://prove2.me/submissions/e14392c7-6f17-432d-ad33-602d9443e5da

import Mathlib
import Definitions.hex_d9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_OnePlusPowerAssembly
import Definitions.hex_8c.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemOfAssembleMem
import Definitions.hex_be.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPullBasis
import Theorems.hex_61.hex_22.Thm_GlobalTheory_PsiShiftProof_iota_mem
import Theorems.hex_90.hex_03.Thm_GlobalTheory_PsiShiftProof_mem_of_iota_mem
import Theorems.hex_67.hex_4a.Thm_GlobalTheory_PsiShiftProof_psi_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PsiShiftProof
open scoped LaurentSeries PowerSeries
open GlobalTheory.PhiGam GlobalTheory.PhiGam.Inh GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.OnePlusPowerCharacters GlobalTheory.PsiLemmaCompare
variable {k : Type} [Field k] {l : ℕ} [hl : Fact l.Prime] [CharP k l]
  {R : RingPG k l} {ι : k⸨X⸩ →ₐ[k] k⸨X⸩} (hι : IsCyclotomic R ι)
include hι
variable {ψ : k⸨X⸩ →ₗ[k] k⸨X⸩} (hψ : ∀ x, ι (ψ x) = psiPi k l (ι x))
include hψ
namespace GlobalTheory.PsiShiftProof
theorem _root_.solution {a : ℤ} (ha : 2 - (l : ℤ) ≤ a) {x : k⸨X⸩} (hx : x ∈ Dp k a) : ψ x ∈ Dp k 0 := by
  have h2 : (2 : ℤ) ≤ l := by exact_mod_cast hl.out.two_le
  refine mem_of_iota_mem hι (s := 2 - l) (by linarith) ?_
  rw [hψ]
  exact psi_mem k l (by nlinarith) (iota_mem hι hx)
end GlobalTheory.PsiShiftProof

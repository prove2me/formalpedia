-- Prove2me | solution 1 for GlobalTheory.PsiShiftProof.psiRing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T19:03:44.883822+00:00
-- url     : https://prove2.me/submissions/9380088f-92d9-4eb1-946a-0460f2c168a5

import Mathlib
import Definitions.hex_d9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_OnePlusPowerAssembly
import Definitions.hex_8c.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemOfAssembleMem
import Definitions.hex_be.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPullBasis
import Theorems.hex_64.hex_1a.Thm_GlobalTheory_PsiShiftProof_iota_gam
import Theorems.hex_a3.hex_2b.Thm_GlobalTheory_PsiShiftProof_psiK_phi_mul
import Theorems.hex_0f.hex_33.Thm_GlobalTheory_PsiShiftProof_psiK_mem
import Theorems.hex_b0.hex_67.Thm_GlobalTheory_PsiShiftProof_psiK_vv
import Theorems.hex_42.hex_c8.Thm_GlobalTheory_PsiShiftProof_Dp_mul
import Theorems.hex_ff.hex_9b.Thm_GlobalTheory_PsiShiftProof_coe_mem
import Theorems.hex_ee.hex_46.Thm_GlobalTheory_PsiShiftProof_mem_Dp
import Theorems.hex_a6.hex_22.Thm_GlobalTheory_PsiShiftProof_mem_Dp_zero
import Theorems.hex_98.hex_3e.Thm_GlobalTheory_PsiShiftProof_psi_gam
import Theorems.hex_58.hex_de.Thm_GlobalTheory_PsiShiftProof_psi_pow_mul
import Theorems.hex_bb.hex_e9.Thm_GlobalTheory_PsiShiftProof_zpow_mem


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
theorem _root_.solution : PsiRing R ψ := by
  refine ⟨psiK_phi_mul hι hψ, fun a => ι.injective ?_, fun x => ι.injective ?_, fun a h1 h2 => ?_⟩
  · change ι _ = ι _
    rw [hψ, hι.2.2.2.1]
    simpa using psi_pow_mul k l hl.out.pos (ι a)
  · change ι _ = ι _
    rw [hψ, iota_gam hι, iota_gam hι, psi_gam, hψ]
  · ext y
    simp only [Set.mem_image, Set.mem_setOf_eq, ← mem_Dp, ← mem_Dp_zero]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact psiK_mem hι hψ h1 hx
    · intro hy
      obtain ⟨b, rfl⟩ := mem_Dp_zero.1 hy
      obtain ⟨d, hd⟩ := psiK_vv hι hψ
      obtain ⟨e, he⟩ := R.φ_int (b * d)
      refine ⟨R.φ (b * d : k⟦X⟧) * vv k, ?_, ?_⟩
      · rw [he]
        simpa using Dp_mul (coe_mem e) (zpow_mem 1) (u := a) (by omega)
      · rw [psiK_phi_mul hι hψ, map_mul, mul_assoc, hd, mul_one]
end GlobalTheory.PsiShiftProof

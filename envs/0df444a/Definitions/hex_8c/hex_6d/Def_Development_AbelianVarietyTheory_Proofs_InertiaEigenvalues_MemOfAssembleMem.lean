-- Prove2me | Definitions.hex_8c.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemOfAssembleMem
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemOfAssembleMem
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T11:37:02.811054+00:00
-- url     : https://prove2.me/theorems/8c6d33ce-c571-4578-a293-a2f816703bed
-- title:
--   Mem Of Assemble Mem
-- statement:
--   Definitions and structural lemmas for Mem Of Assemble Mem, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemOfAssembleMem.lean

import Mathlib
import Definitions.hex_d9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_OnePlusPowerAssembly
import Definitions.hex_37.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicExistsIff
import Definitions.hex_fb.hex_86.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZpowSmulMem
import Definitions.hex_7e.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompOneAddPowMul
import Theorems.hex_43.hex_13.Thm_GlobalTheory_PsiLemmaCompare_binom_const
import Theorems.hex_40.hex_43.Thm_GlobalTheory_PsiLemmaCompare_binom_unit_ne
import Theorems.hex_12.hex_5b.Thm_GlobalTheory_PsiLemmaCompare_gam_const
import Theorems.hex_1b.hex_74.Thm_GlobalTheory_PsiLemmaCompare_gam_ne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.PsiShiftProof
open scoped LaurentSeries PowerSeries
open GlobalTheory.PhiGam GlobalTheory.PhiGam.Inh GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.OnePlusPowerCharacters GlobalTheory.PsiLemmaCompare
section Filt
variable {k : Type} [Field k]
def Dp (k : Type) [Field k] (s : ℤ) : Submodule k⟦X⟧ k⸨X⸩ := sh s (stdLat k)
end Filt
section Psi
variable (k : Type) [Field k] (l : ℕ) [hl : Fact l.Prime]
def psiPi : k⸨X⸩ →ₗ[k] k⸨X⸩ := PsiBasis.psi l hl.out.pos
variable [CharP k l]
end Psi
section Delta
variable {k : Type} [Field k] {l : ℕ} [hl : Fact l.Prime] [CharP k l]
def delPi (k : Type) [Field k] [CharP k l] (t : ℤ_[l]ˣ) : k⸨X⸩ →+* k⸨X⸩ :=
  substHom (onePlusPow k l t - 1) (binom_const _) (binom_unit_ne t)
theorem frob_eq : ((1 + PowerSeries.X : k⟦X⟧) ^ l - 1) = PowerSeries.X ^ l := by
  haveI : CharP k⟦X⟧ l := charP_of_injective_algebraMap (algebraMap k k⟦X⟧).injective l
  rw [add_pow_char]; simp
theorem frob_ne : ((1 + PowerSeries.X : k⟦X⟧) ^ l - 1) ≠ 0 := by
  rw [frob_eq]; exact pow_ne_zero _ PowerSeries.X_ne_zero
def gamPi (k : Type) [Field k] (l : ℕ) [Fact l.Prime] [CharP k l] : k⸨X⸩ →ₐ[k] k⸨X⸩ :=
  extend (PowerSeries.substAlgHom (PowerSeries.HasSubst.of_constantCoeff_zero' (gam_const (k := k) (l := l))))
    (by rw [PowerSeries.substAlgHom_X]; exact gam_ne)
end Delta
section Core
variable {k : Type} [Field k] {l : ℕ} [hl : Fact l.Prime] [CharP k l] {n : ℕ}
def piLat (k : Type) [Field k] (n : ℕ) : Submodule k⟦X⟧ (Fin n → k⸨X⸩) :=
  Submodule.pi Set.univ fun _ => stdLat k
def semiOp (σ : k⸨X⸩ →ₐ[k] k⸨X⸩) (H : Matrix (Fin n) (Fin n) k⸨X⸩) : (Fin n → k⸨X⸩) →ₗ[k] (Fin n → k⸨X⸩) :=
  ((Matrix.toLin' H).restrictScalars k) ∘ₗ (lin σ).compLeft (Fin n)
variable (h5 : 5 ≤ l) (H : Matrix (Fin n) (Fin n) k⸨X⸩) (hH : ∀ i m, (H - 1) i m ∈ Dp k 2)
include h5 hH
end Core
end GlobalTheory.PsiShiftProof



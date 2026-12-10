-- Prove2me | solution 1 for Formalism.L2.Col.xp_baseLb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-10T15:18:08.871163+00:00
-- url     : https://prove2.me/submissions/350a1709-c9b6-4c62-8c4c-555fa7f792ca

import Definitions.hex_7d.hex_41.Def_Formalism_LocalToGlobal_Columns_TiedXpW
import Definitions.hex_19.hex_21.Def_Formalism_LocalToGlobal_Columns_TiedXpX
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_cd.hex_f0.Thm_Formalism_L2_Col_padL_apply
import Theorems.hex_2e.hex_14.Thm_Formalism_L2_Col_rll_mem_baseLb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG Formalism.L2.Forms
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {E : Type} [Field E] [NumberField E] [StarRing E]
namespace Formalism.L2.Col
theorem _root_.solution {N n : ℕ} (hN : N = n + 1) [NeZero N] [NeZero n] {ST : Finset (Pl E)} {π : 𝓞 E} (hB : BasePi ST π) :
    baseLb E N ST = (baseLb E n ∅).map ((padL E n N).restrictScalars (𝓞 E)) ⊔
      Submodule.span (𝓞 E) {(Pi.single (lastIdx N) (algebraMap (𝓞 E) E π) : Fin N → E)} := by
  have hlast : ∀ j : Fin N, ¬ (j : ℕ) < n → j = lastIdx N := fun j hj => Fin.ext (by
    have := j.2
    show (j : ℕ) = N - 1
    omega)
  have hlv : ¬ ((lastIdx N : Fin N) : ℕ) < n := by
    show ¬ N - 1 < n
    omega
  have hlt : ∀ i : Fin n, (i : ℕ) < N := fun i => by have := i.2; omega
  ext x
  rw [rll_mem_baseLb, Submodule.mem_sup]
  constructor
  · rintro ⟨r, hr, hP⟩
    obtain ⟨q, hq⟩ := (hB.dvd _).1 hP
    refine ⟨padL E n N (fun i => algebraMap (𝓞 E) E (r ⟨i, hlt i⟩)), Submodule.mem_map_of_mem (by
      rw [rll_mem_baseLb]
      exact ⟨fun i => r ⟨i, hlt i⟩, fun _ => rfl, fun P hP => absurd hP (Finset.notMem_empty P)⟩),
      q • (Pi.single (lastIdx N) (algebraMap (𝓞 E) E π) : Fin N → E),
      Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _), ?_⟩
    funext j
    rw [Pi.add_apply, Pi.smul_apply, padL_apply]
    by_cases hj : (j : ℕ) < n
    · have hne : j ≠ lastIdx N := fun e => hlv (e ▸ hj)
      rw [dif_pos hj, Pi.single_eq_of_ne hne, smul_zero, add_zero]
      exact hr j
    · rw [dif_neg hj, zero_add, hlast j hj, Pi.single_eq_same, Algebra.smul_def, ← map_mul, mul_comm, ← hq]
      exact hr _
  · rintro ⟨y, hy, z, hz, rfl⟩
    obtain ⟨y', hy', rfl⟩ := hy
    rw [SetLike.mem_coe, rll_mem_baseLb] at hy'
    obtain ⟨r', hr', -⟩ := hy'
    obtain ⟨q, rfl⟩ := Submodule.mem_span_singleton.1 hz
    refine ⟨fun j => if h : (j : ℕ) < n then r' ⟨j, h⟩ else q * π, fun j => ?_, fun P hP => ?_⟩
    · show _ = padL E n N y' j + (q • (Pi.single (lastIdx N) (algebraMap (𝓞 E) E π) : Fin N → E)) j
      rw [Pi.smul_apply, padL_apply]
      beta_reduce
      by_cases hj : (j : ℕ) < n
      · have hne : j ≠ lastIdx N := fun e => hlv (e ▸ hj)
        rw [dif_pos hj, dif_pos hj, Pi.single_eq_of_ne hne, smul_zero, add_zero]
        exact hr' _
      · rw [dif_neg hj, dif_neg hj, zero_add, hlast j hj, Pi.single_eq_same, Algebra.smul_def, map_mul]
    · beta_reduce
      rw [dif_neg hlv]
      exact Ideal.mul_mem_left _ _ ((hB.dvd π).2 (dvd_refl π) P hP)
end Formalism.L2.Col

-- Prove2me | solution 1 for GlobalTheory.PlaneSkewIdeal.count_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:25:43.110745+00:00
-- url     : https://prove2.me/submissions/80b46144-38db-4875-8a8c-f57dbf150850

import Mathlib
import Definitions.hex_41.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCharEqValZpow
import Definitions.hex_25.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentCoprimeAtGoodPlacesStatement
import Definitions.hex_a1.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneSkewIdealCoprimeLt
import Theorems.hex_57.hex_bb.Thm_GlobalTheory_PlaneSkewIdeal_count_span_eq_zero
import Theorems.hex_3f.hex_79.Thm_GlobalTheory_PlaneSkewIdeal_exists_den
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.UnrEuler Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU
open scoped nonZeroDivisors Matrix TensorProduct
open Formalism.L2.Host (aboveF)
noncomputable section
open GlobalTheory GlobalTheory.PlaneSkewIdeal
variable {E : Type} [Field E] [NumberField E] (w : HeightOneSpectrum (𝓞 E))
theorem solution {I : FractionalIdeal (𝓞 E)⁰ E} (h : ∀ s ∈ I, w.valuation E s ≤ 1) {u : E} (hu : u ∈ I)
    (hu1 : w.valuation E u = 1) : FractionalIdeal.count E w I = 0 := by
  have hu0 : u ≠ 0 := fun e => by simp [e] at hu1
  have hI : I ≠ 0 := fun e => hu0 (by simpa [e] using hu)
  have hne : ∀ r : 𝓞 E, r ∉ w.asIdeal → FractionalIdeal.spanSingleton (𝓞 E)⁰ (algebraMap (𝓞 E) E r) ≠ 0 :=
    fun r hr => FractionalIdeal.spanSingleton_ne_zero_iff.2 fun e =>
      hr ((RingOfIntegers.coe_eq_zero_iff.1 e) ▸ zero_mem _)
  apply le_antisymm
  · obtain ⟨m, d, e⟩ := w.exists_primeCompl_mul_eq_of_integer u hu1.le
    have hm : m ∉ w.asIdeal := by
      rw [← w.valuation_eq_one_iff_notMem (K := E), ← e, map_mul, hu1, one_mul]
      exact (w.valuation_eq_one_iff_notMem (K := E)).2 d.2
    have hmI : algebraMap (𝓞 E) E m ∈ I := by
      rw [← e, mul_comm, ← Algebra.smul_def]
      exact (I : Submodule (𝓞 E) E).smul_mem _ hu
    rw [← count_span_eq_zero w hm]
    exact FractionalIdeal.count_mono E w (hne m hm) (FractionalIdeal.spanSingleton_le_iff_mem.2 hmI)
  · obtain ⟨d, hd, hdI⟩ := exists_den w (FractionalIdeal.fg_of_isNoetherianRing le_rfl I) h
    have hle : FractionalIdeal.spanSingleton (𝓞 E)⁰ (algebraMap (𝓞 E) E d) * I ≤ 1 := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := FractionalIdeal.mem_singleton_mul.1 hx
      obtain ⟨m, hm⟩ := hdI y hy
      exact (FractionalIdeal.mem_one_iff _).2 ⟨m, hm.symm⟩
    have := FractionalIdeal.count_mono E w (mul_ne_zero (hne d hd) hI) hle
    rwa [FractionalIdeal.count_mul E w (hne d hd) hI, count_span_eq_zero w hd, zero_add,
      FractionalIdeal.count_one] at this

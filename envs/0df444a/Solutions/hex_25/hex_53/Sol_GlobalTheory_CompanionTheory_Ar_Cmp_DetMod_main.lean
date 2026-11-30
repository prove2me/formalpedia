-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cmp.DetMod.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T05:00:28.629688+00:00
-- url     : https://prove2.me/submissions/ebe3a41d-9e19-4f8e-9dab-edfdb26d8d17

import Mathlib
import Definitions.hex_87.hex_76.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MultilinearSubMem
import Theorems.hex_36.hex_8a.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_DetMod_multilinear_sub_mem
import Theorems.hex_73.hex_41.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_DetMod_mem_of_smul_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Filter Topology
open scoped Pointwise ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Cmp.DetMod
namespace GlobalTheory.CompanionTheory.Ar.Cmp.DetMod
theorem _root_.solution : ∀ (O K : Type) [CommRing O] [IsDedekindDomain O] [Field K] [Algebra O K] [IsFractionRing O K] (N : ℕ) (Λ : Submodule O (Fin N → K)) (𝔞 : Ideal O) (γ : Matrix (Fin N) (Fin N) K), Λ.FG → Submodule.span K (Λ : Set (Fin N → K)) = ⊤ → (∀ x ∈ Λ, γ *ᵥ x - x ∈ 𝔞 • Λ) → ∃ a ∈ 𝔞, γ.det = 1 + algebraMap O K a := by
  intro O K _ _ _ _ _ N Λ 𝔞 γ hfg hsp hγ
  let f : MultilinearMap O (fun _ : Fin N => (Fin N → K)) K :=
    (Matrix.detRowAlternating (n := Fin N) (R := K)).toMultilinearMap.restrictScalars O
  have hf : ∀ z, f z = (Matrix.of z).det := fun z => rfl
  let I : Submodule O K := Submodule.span O {t | ∃ z : Fin N → Fin N → K, (∀ i, z i ∈ Λ) ∧ f z = t}
  have hI : ∀ z : Fin N → Fin N → K, (∀ i, z i ∈ Λ) → f z ∈ I :=
    fun z hz => Submodule.subset_span ⟨z, hz, rfl⟩

  obtain ⟨d, hd⟩ : ∃ d : nonZeroDivisors O, ∀ x ∈ Λ, ∀ j,
      IsLocalization.IsInteger O ((d : O) • x j) := by
    obtain ⟨S, rfl⟩ := hfg
    obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors O)
      (fun p : S × Fin N => (p.1 : Fin N → K) p.2)
    refine ⟨d, fun x hx j => ?_⟩
    induction hx using Submodule.span_induction with
    | mem x hx => exact hd (⟨x, hx⟩, j)
    | zero => simpa using IsLocalization.isInteger_zero
    | add x y _ _ hx hy =>
      rw [Pi.add_apply, smul_add]; exact IsLocalization.isInteger_add hx hy
    | smul a x _ hx =>
      rw [Pi.smul_apply, smul_comm]; exact IsLocalization.isInteger_smul hx
  have hfrac : IsFractional (nonZeroDivisors O) I := by
    rw [FractionalIdeal.isFractional_span_iff]
    refine ⟨(d : O) ^ N, pow_mem d.2 N, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    choose m hm using fun i j => hd _ (hz i) j
    refine ⟨(Matrix.of m).det, ?_⟩
    rw [RingHom.map_det, hf, Algebra.smul_def, map_pow]
    have : (algebraMap O K).mapMatrix (Matrix.of m) = algebraMap O K d • Matrix.of z := by
      ext i j
      simp [hm, Algebra.smul_def]
    rw [this, Matrix.det_smul]
    simp
  have hI0 : I ≠ ⊥ := by
    intro h0
    obtain ⟨s, hs, hsp', hli⟩ := exists_linearIndependent K (Λ : Set (Fin N → K))
    rw [hsp] at hsp'
    let b : Module.Basis s K (Fin N → K) := Module.Basis.mk hli (by simp [hsp'])
    let e : s ≃ Fin N := b.indexEquiv (Pi.basisFun K (Fin N))
    let b' := b.reindex e
    have hb' : ∀ i, b' i ∈ Λ := fun i => by
      simp only [b', b, Module.Basis.reindex_apply, Module.Basis.mk_apply]
      exact hs (e.symm i).2
    have h1 := hI b' hb'
    rw [h0, Submodule.mem_bot, hf] at h1
    have h2 : IsUnit (Matrix.of (b' : Fin N → Fin N → K)) :=
      Matrix.linearIndependent_rows_iff_isUnit.mp b'.linearIndependent
    rw [Matrix.isUnit_iff_isUnit_det, h1] at h2
    exact not_isUnit_zero h2
  obtain ⟨a, ha, hδ⟩ := mem_of_smul_le I hfrac hI0 𝔞 (γ.det - 1) (by
    intro t ht
    induction ht using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨z, hz, rfl⟩ := hx
      have h1 := multilinear_sub_mem f Λ I 𝔞 hI z (fun i => γ *ᵥ z i) hz (fun i => hγ _ (hz i))
      have h2 : Matrix.of (fun i => γ *ᵥ z i) = Matrix.of z * γᵀ := by
        ext i j
        simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]
      rw [hf, h2, Matrix.det_mul, Matrix.det_transpose, ← hf] at h1
      convert h1 using 1
      ring
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
    | smul a x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hx)
  exact ⟨a, ha, by rw [← hδ]; ring⟩
end GlobalTheory.CompanionTheory.Ar.Cmp.DetMod

-- Prove2me | solution 1 for GlobalTheory.PlaneSkewIdeal.exists_den
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:03:30.395649+00:00
-- url     : https://prove2.me/submissions/614bf68b-8144-42cb-abaa-1c178073e612

import Mathlib
import Definitions.hex_41.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCharEqValZpow
import Definitions.hex_25.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentCoprimeAtGoodPlacesStatement
import Definitions.hex_a1.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneSkewIdealCoprimeLt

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
theorem solution {N : Submodule (𝓞 E) E} (hN : N.FG) (h : ∀ s ∈ N, w.valuation E s ≤ 1) :
    ∃ d : 𝓞 E, d ∉ w.asIdeal ∧ ∀ s ∈ N, ∃ m : 𝓞 E, (d : E) * s = m := by
  obtain ⟨S, rfl⟩ := hN
  have h1 : ∀ s : S, ∃ d : w.asIdeal.primeCompl, ∃ m : 𝓞 E, ((d : 𝓞 E) : E) * s = m := fun s => by
    obtain ⟨m, d, e⟩ := w.exists_primeCompl_mul_eq_of_integer (s : E) (h _ (Submodule.subset_span s.2))
    exact ⟨d, m, by rw [mul_comm]; exact e⟩
  choose d m hd using h1
  classical
  refine ⟨((∏ s, d s : w.asIdeal.primeCompl) : 𝓞 E), (∏ s, d s).2, fun s hs => ?_⟩
  induction hs using Submodule.span_induction with
  | mem x hx =>
    refine ⟨((∏ s ∈ Finset.univ.erase ⟨x, hx⟩, d s : w.asIdeal.primeCompl) : 𝓞 E) * m ⟨x, hx⟩, ?_⟩
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ (⟨x, hx⟩ : S))]
    have := hd ⟨x, hx⟩
    push_cast at this ⊢
    rw [mul_assoc, this]
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, by rw [mul_add, ha, hb]; simp⟩
  | smul c x _ hx =>
    obtain ⟨a, ha⟩ := hx
    exact ⟨c * a, by rw [mul_smul_comm, ha, Algebra.smul_def]; simp⟩

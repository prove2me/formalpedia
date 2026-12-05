-- Prove2me | solution 1 for GlobalTheory.UnrEuler.IdealPart.hasProd_idealPart
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:15:42.505617+00:00
-- url     : https://prove2.me/submissions/6e09dd39-2185-482b-ae59-594e60225c58

import Mathlib
import Definitions.hex_41.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCharEqValZpow
import Definitions.hex_9c.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateGroupPointsInjectiveMul
import Theorems.hex_41.hex_9e.Thm_GlobalTheory_LFun_mem_aboveF
import Theorems.hex_99.hex_e9.Thm_GlobalTheory_UnrEuler_IdealPart_nrm_cpow_eq_prod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.UnrEuler Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped nonZeroDivisors
open Formalism.L2.Host (aboveF)
open GlobalTheory GlobalTheory.UnrEuler GlobalTheory.UnrEuler.IdealPart
theorem solution : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (ν : Chr F E) (T : Set (Pl F)) (𝔞 : FractionalIdeal (𝓞 E)⁰ E), 𝔞 ≠ 0 → (∀ w : HeightOneSpectrum (𝓞 E), w.under (𝓞 F) ∈ T → FractionalIdeal.count E w 𝔞 = 0) → ∀ s : ℂ, HasProd (fun v : {v : Pl F // v ∉ T} => ∏ w ∈ aboveF (L := E) F v.1, ((val ν w ^ FractionalIdeal.count E w 𝔞 : ℂˣ) : ℂ) * npow w (-(s * (FractionalIdeal.count E w 𝔞 : ℂ)))) (((idealVal ν 𝔞 : ℂˣ) : ℂ) * (nrm 𝔞 : ℂ) ^ (-s)) := by
  intro F E _ _ _ _ _ ν T 𝔞 h hT s
  classical
  have hfin := Filter.eventually_cofinite.1 (FractionalIdeal.finite_factors (K := E) 𝔞)
  have hfin' : {v : {v : Pl F // v ∉ T} | v.1 ∈ (fun w : HeightOneSpectrum (𝓞 E) => w.under (𝓞 F)) ''
      {w | ¬ FractionalIdeal.count E w 𝔞 = 0}}.Finite :=
    (hfin.image _).preimage Subtype.val_injective.injOn
  set V := hfin'.toFinset with hV
  set S := V.biUnion (fun v => aboveF (L := E) F v.1) with hSdef
  have hS : ∀ w, FractionalIdeal.count E w 𝔞 ≠ 0 → w ∈ S := fun w hw =>
    Finset.mem_biUnion.2 ⟨⟨w.under (𝓞 F), fun hh => hw (hT w hh)⟩, hfin'.mem_toFinset.2 ⟨w, hw, rfl⟩,
      GlobalTheory.LFun.mem_aboveF.2 rfl⟩
  have hval : idealVal ν 𝔞 = ∏ w ∈ S, val ν w ^ FractionalIdeal.count E w 𝔞 := by
    unfold idealVal
    refine finprod_eq_prod_of_mulSupport_subset _ fun w hw => Finset.mem_coe.2 (hS w fun h0 => hw ?_)
    simp [h0]
  rw [hval, nrm_cpow_eq_prod h S hS s, Units.coe_prod, ← Finset.prod_mul_distrib, hSdef, Finset.prod_biUnion]
  · refine hasProd_prod_of_ne_finset_one fun v hv => Finset.prod_eq_one fun w hw => ?_
    have h0 : FractionalIdeal.count E w 𝔞 = 0 := by
      by_contra h0
      exact hv (hfin'.mem_toFinset.2 ⟨w, h0, GlobalTheory.LFun.mem_aboveF.1 hw⟩)
    simp [h0, npow]
  · intro v _ v' _ hne
    refine Finset.disjoint_left.2 fun w h1 h2 => hne (Subtype.ext ?_)
    exact (GlobalTheory.LFun.mem_aboveF.1 h1).symm.trans (GlobalTheory.LFun.mem_aboveF.1 h2)

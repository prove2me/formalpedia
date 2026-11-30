-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.DegCurve.deg_quot_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:42:46.044703+00:00
-- url     : https://prove2.me/submissions/81c7edf8-5e72-4cc6-881e-78a6f89e93fc

import Mathlib
import Definitions.hex_47.hex_28.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsSplitGaussChars
import Definitions.hex_55.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TwistApply
import Definitions.hex_96.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ShortExactFirstTermBundle
import Definitions.hex_da.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LinearIndependentMapVec
import Definitions.hex_e6.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_EigenProjectorsSplitAction
import Definitions.hex_30.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FilteredExactSequenceProjectorBundlesStatement
import Definitions.hex_90.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ModuleBasisLatticeBundleFreeStatement
import Definitions.hex_40.hex_34.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AlgebraActionBundleFiltrationStepStatement
import Definitions.hex_34.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IdealDescendingOneDimQuotientStatement
import Definitions.hex_53.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SplitHermitianGeneratorsExist
import Theorems.hex_ac.hex_89.Thm_GlobalTheory_CompanionTheory_Ar_Flat_DegCurve_exists_idem
import Theorems.hex_f9.hex_de.Thm_GlobalTheory_CompanionTheory_Ar_Flat_DegCurve_idealV_ker
import Theorems.hex_af.hex_60.Thm_GlobalTheory_CompanionTheory_Ar_Flat_DegCurve_exists_finite_subfield
import Theorems.hex_81.hex_a9.Thm_GlobalTheory_CompanionTheory_Ar_Flat_DegCurve_act_isHom
import Theorems.hex_a5.hex_9d.Thm_GlobalTheory_CompanionTheory_Ar_Flat_DegCurve_vanish
import Theorems.hex_83.hex_4b.Thm_GlobalTheory_CompanionTheory_Ar_Flat_DegCurve_deg_count
import Theorems.hex_65.hex_f0.Thm_GlobalTheory_CompanionTheory_Ar_Flat_DegCurve_v_le_one_of_finite
import Theorems.hex_b7.hex_cd.Thm_GlobalTheory_CompanionTheory_Ar_Flat_DegCurve_act_tmul
import Theorems.hex_cd.hex_a2.Thm_GlobalTheory_T_module_basis_lattice_bundle_free


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.DegCurve
open GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Crv.SplitProj
open NumberField
namespace GlobalTheory.CompanionTheory.Ar.Flat.DegCurve
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [StarRing (𝓞 E)] (K : Type) [Field K] (C : ACurve K) (p : ℕ) [Fact p.Prime] [CharP K p] (d r : ℕ) (D : ConjData C p (𝓞 E) d) (χ : 𝓞 E →+* K), (∀ a : 𝓞 E, ((Algebra.lmul ℤ (𝓞 E) a : Module.End ℤ (𝓞 E)).charpoly.map (Int.castRingHom K)).Splits) → (∀ i, ∃ x : Fin r → (Fin d → K) × (Fin d → K), LinearIndependent K (fun q : Fin r × Module.Free.ChooseBasisIndex ℤ (𝓞 E) => D.ρH (RingOfIntegers.basis E q.2) (x q.1)) ∧ ∀ y, y ∈ D.H i ↔ ∃ c : Fin r × Module.Free.ChooseBasisIndex ℤ (𝓞 E) → K, (∀ q, C.v i (c q) ≤ 1) ∧ y = ∑ q, c q • D.ρH (RingOfIntegers.basis E q.2) (x q.1)) → deg C (quot C D.H (⨆ a : 𝓞 E, LinearMap.range (D.ρH a - χ a • LinearMap.id))) = 0 := by
  intro E _ _ _ K _ C p _ _ d r D χ _ hfr
  obtain ⟨k, hfin, hχ⟩ := exists_finite_subfield K (𝓞 E) p χ
  haveI : CharP k p := (RingHom.charP_iff (algebraMap k K) (algebraMap k K).injective p).2 inferInstance
  let χ₀ : 𝓞 E →+* k := χ.codRestrict k hχ
  have hχ₀ : ∀ a, algebraMap k K (χ₀ a) = χ a := fun a => rfl
  have hk : ∀ i (c : k), C.v i (algebraMap k K c) ≤ 1 := fun i c => v_le_one_of_finite C k i c
  haveI : Finite (TensorProduct ℤ k (𝓞 E)) := Module.finite_of_finite k
  obtain ⟨e, he, h1e, hnil⟩ := exists_idem (TensorProduct ℤ k (𝓞 E)) (RingHom.ker (chiT χ₀))
  have h1 : chiT χ₀ e = 1 := by
    have : chiT χ₀ (1 - e) = 0 := h1e
    rw [map_sub, map_one, sub_eq_zero] at this
    exact this.symm
  obtain ⟨n, hn, hc⟩ := deg_count C D.H k (TensorProduct ℤ k (𝓞 E)) (act k D.ρH) r (chiT χ₀) e
    D.H_bun (act_isHom C D.H_bun hk _ D.ρH_hom)
    (fun c x => by
      rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self_apply, act_tmul]
      simp)
    hk (fun i => GlobalTheory.T.module_basis_lattice_bundle_free K C _ D.H _ _ k (RingOfIntegers.basis E) D.ρH r i D.H_bun (hk i) (hfr i))
    he h1 hnil
  rw [vanish D k hk e he, idealV_ker K k (𝓞 E) _ D.ρH χ₀] at hc
  change _ = _ * deg C (quot C D.H (⨆ a : 𝓞 E, LinearMap.range (D.ρH a - χ a • LinearMap.id))) at hc
  rcases mul_eq_zero.1 hc.symm with h | h
  · exact absurd h (by exact_mod_cast hn.ne')
  · exact h
end GlobalTheory.CompanionTheory.Ar.Flat.DegCurve

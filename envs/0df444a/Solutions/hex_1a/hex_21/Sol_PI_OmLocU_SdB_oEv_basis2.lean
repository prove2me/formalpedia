-- Prove2me | solution 1 for PI.OmLocU.SdB.oEv_basis2
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T08:50:38.192202+00:00
-- url     : https://prove2.me/submissions/291fbe19-c299-43a8-a932-c4cd277e25ea

import Definitions.hex_97.hex_3c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_HermitianBasisBelowSecond
import Definitions.hex_cb.hex_ed.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_SigRSmulF
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open PI PI.OmLocU PI.OmLocU.SdB
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain PI.OmLocU PI.VolStabSW
open scoped TensorProduct

section
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (v : HeightOneSpectrum (𝓞 F))

theorem aux_basis : ∃ β : Fin (Module.finrank F E) → Fv F v ⊗[F] E, LinearIndependent (Fv F v) β ∧
    ∀ x, x ∈ OEv (E := E) v ↔ ∃ c : Fin (Module.finrank F E) → v.adicCompletionIntegers F,
      x = ∑ i, (c i : Fv F v) • β i := by
  set O := v.adicCompletionIntegers F with hO
  set M : Submodule O (Fv F v ⊗[F] E) :=
    Submodule.span O ((fun x : 𝓞 E => inclR (F := F) (Fv F v) (x : E)) '' Set.univ) with hM
  have hfg : M.FG := by
    obtain ⟨s, hs⟩ := (Module.Finite.fg_top (R := ℤ) (M := 𝓞 E))
    refine Submodule.fg_def.mpr ⟨(fun x : 𝓞 E => inclR (F := F) (Fv F v) (x : E)) '' (s : Set (𝓞 E)),
      (s.finite_toSet).image _, le_antisymm (Submodule.span_mono (Set.image_mono (Set.subset_univ _))) ?_⟩
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, -, rfl⟩
    have hx : x ∈ Submodule.span ℤ (s : Set (𝓞 E)) := by rw [hs]; trivial
    induction hx using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span ⟨y, hy, rfl⟩
    | zero => simp
    | add y z _ _ hy hz =>
      have : (((y + z : 𝓞 E)) : E) = (y : E) + (z : E) := rfl
      show inclR (F := F) (Fv F v) (((y + z : 𝓞 E)) : E) ∈ _
      rw [this, map_add]; exact Submodule.add_mem _ hy hz
    | smul r y _ hy =>
      have : (((r • y : 𝓞 E)) : E) = r • (y : E) := by
        simp only [zsmul_eq_mul]; push_cast; rfl
      show inclR (F := F) (Fv F v) (((r • y : 𝓞 E)) : E) ∈ _
      rw [this, map_zsmul]; exact zsmul_mem hy r
  haveI : Module.Finite O M := Module.Finite.iff_fg.mpr hfg
  haveI : Module.IsTorsionFree O (Fv F v ⊗[F] E) := by
    haveI : FaithfulSMul O (Fv F v) := (faithfulSMul_iff_algebraMap_injective O (Fv F v)).mpr Subtype.val_injective
    exact Module.IsTorsionFree.trans_faithfulSMul O (Fv F v) (Fv F v ⊗[F] E)
  let b := Module.Free.chooseBasis O M
  let ι := Module.Free.ChooseBasisIndex O M
  set β : ι → Fv F v ⊗[F] E := fun i => (b i : Fv F v ⊗[F] E) with hβ
  have li : LinearIndependent O β := b.linearIndependent.map' M.subtype (Submodule.ker_subtype M)
  have liK : LinearIndependent (Fv F v) β := (LinearIndependent.iff_fractionRing O (Fv F v)).mp li
  have spanO : Submodule.span O (Set.range β) = M := by
    have : Set.range β = M.subtype '' Set.range b := by
      rw [← Set.range_comp]; rfl
    rw [this, Submodule.span_image, b.span_eq, Submodule.map_top, Submodule.range_subtype]
  have memM : ∀ x ∈ M, x ∈ Submodule.span (Fv F v) (Set.range β) := by
    intro x hx
    rw [← spanO] at hx
    exact Submodule.span_le_restrictScalars O (Fv F v) _ hx
  have spanK : ⊤ ≤ Submodule.span (Fv F v) (Set.range β) := by
    intro t _
    have int : ∀ x : E, IsIntegral ℤ x → (1 : Fv F v) ⊗ₜ[F] x ∈ Submodule.span (Fv F v) (Set.range β) := by
      intro x hx
      exact memM _ (Submodule.subset_span ⟨⟨x, hx⟩, Set.mem_univ _, rfl⟩)
    have all : ∀ x : E, (1 : Fv F v) ⊗ₜ[F] x ∈ Submodule.span (Fv F v) (Set.range β) := by
      intro x
      have halg : IsAlgebraic ℤ x := by
        have h1 : IsAlgebraic ℚ x := (Algebra.IsAlgebraic.isAlgebraic x)
        exact (IsFractionRing.isAlgebraic_iff ℤ ℚ E).mpr h1
      obtain ⟨d, hd, hi⟩ := halg.exists_integral_multiple
      have h1 := int _ hi
      have hdF : ((d : ℤ) : Fv F v) ≠ 0 := by
        have : ((d : ℤ) : F) ≠ 0 := Int.cast_ne_zero.mpr hd
        have h2 := (algebraMap F (Fv F v)).injective.ne this
        rwa [map_intCast, map_zero] at h2
      have e : (1 : Fv F v) ⊗ₜ[F] (d • x) = ((d : ℤ) : Fv F v) • ((1 : Fv F v) ⊗ₜ[F] x) := by
        rw [TensorProduct.tmul_smul, Int.cast_smul_eq_zsmul]
      rw [e] at h1
      have h3 := Submodule.smul_mem _ ((d : ℤ) : Fv F v)⁻¹ h1
      rwa [inv_smul_smul₀ hdF] at h3
    induction t using TensorProduct.induction_on with
    | zero => exact Submodule.zero_mem _
    | tmul a x =>
      have : a ⊗ₜ[F] x = a • ((1 : Fv F v) ⊗ₜ[F] x) := by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [this]; exact Submodule.smul_mem _ _ (all x)
    | add y z hy hz => exact Submodule.add_mem _ (hy trivial) (hz trivial)
  let B : Module.Basis ι (Fv F v) (Fv F v ⊗[F] E) := Module.Basis.mk liK spanK
  have card : Fintype.card ι = Module.finrank F E := by
    rw [← Module.finrank_eq_card_basis B, Module.finrank_baseChange]
  let e : Fin (Module.finrank F E) ≃ ι := (finCongr card.symm).trans (Fintype.equivFin ι).symm
  refine ⟨β ∘ e, liK.comp _ e.injective, fun x => ?_⟩
  have OEeq : x ∈ OEv (E := E) v ↔ x ∈ M := Iff.rfl
  rw [OEeq, ← spanO, ← EquivLike.range_comp β e, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, hc.symm⟩
  · rintro ⟨c, hc⟩
    exact ⟨c, hc.symm⟩
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.OmLocU PI.OmLocU.SdB
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain PI.OmLocU PI.VolStabSW
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (ψ : AddChar (AF F) ℂ)
  (v : HeightOneSpectrum (𝓞 F))
theorem _root_.solution (hfin : Module.finrank F E = 2) : ∃ β : Fin 2 → Fv F v ⊗[F] E, LinearIndependent (Fv F v) β ∧
    ∀ x, x ∈ OEv (E := E) v ↔ ∃ c : Fin 2 → v.adicCompletionIntegers F, x = ∑ i, (c i : Fv F v) • β i  := by
  have h := aux_basis (E := E) v
  rw [hfin] at h
  exact h


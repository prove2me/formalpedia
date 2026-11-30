-- Prove2me | solution 2 for PI.OmLocU.UnN.sigR_mem
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-30T02:57:24.749327+00:00
-- url     : https://prove2.me/submissions/c0401548-1b24-460b-8ddc-ba03341523bf

import Mathlib
import Definitions.hex_2b.hex_91.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_OrbAllOfNorm
import Definitions.hex_7b.hex_cd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_SigRAlgebraMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.OmLocU PI.OmLocU.UnN
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain Matrix Formalism.UG PI.OmLocU.Orb
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (ψ : AddChar (AF F) ℂ)
  (v : HeightOneSpectrum (𝓞 F)) (Λ : Set (Fin n → E))

theorem solution {z : Fv F v ⊗[F] E} (hz : z ∈ OEv (E := E) v) : sigR (Fv F v) σ z ∈ OEv (E := E) v := by
  have hsm : ∀ (a : v.adicCompletionIntegers F) (x : Fv F v ⊗[F] E),
      sigR (Fv F v) σ (a • x) = a • sigR (Fv F v) σ x := by
    intro a x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul r e =>
      rw [TensorProduct.smul_tmul']
      simp [Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.sigR, TensorProduct.smul_tmul']
    | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, smul_add]
  change z ∈ Submodule.span (v.adicCompletionIntegers F)
    ((fun x : 𝓞 E => inclR (F := F) (Fv F v) (x : E)) '' Set.univ) at hz
  change sigR (Fv F v) σ z ∈ Submodule.span (v.adicCompletionIntegers F)
    ((fun x : 𝓞 E => inclR (F := F) (Fv F v) (x : E)) '' Set.univ)
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨y, -, rfl⟩ := hx
    apply Submodule.subset_span
    refine ⟨RingOfIntegers.mapRingHom (σ : E →+* E) y, trivial, ?_⟩
    simp [Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.sigR, inclR, RingOfIntegers.mapRingHom]
    rfl
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [hsm]; exact Submodule.smul_mem _ a hx


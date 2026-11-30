-- Prove2me | solution 1 for PI.VolStabS.DeterminantAdmissible.isCompact_finite_adele_box
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:49:52.515047+00:00
-- url     : https://prove2.me/submissions/8c5e4ee6-79e5-4b5c-b9e3-972672efdf7a

import Mathlib
import Definitions.hex_63.hex_3c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_NuInvSt
import Definitions.hex_b5.hex_6e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_PosNear
import Definitions.hex_89.hex_59.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_TopoAF
import Definitions.hex_db.hex_5b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_TopoPolish
import Definitions.hex_3d.hex_18.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DetAdmA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabS PI.VolStabS.DeterminantAdmissible
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain MeasureTheory Topology Filter Set
  PI.VolStabS.PositiveNearLattice MeasurableSpace
open scoped TensorProduct ENNReal RestrictedProduct
variable {F : Type} [Field F] [NumberField F]
namespace PI.VolStabS.DeterminantAdmissible
theorem _root_.solution {D : ∀ v : HeightOneSpectrum (𝓞 F), Set (Fv F v)}
    (hc : ∀ v, IsCompact (D v))
    (hf : ∀ᶠ v in cofinite, D v = (v.adicCompletionIntegers F : Set (Fv F v))) :
    IsCompact {x : Af F | ∀ v, x v ∈ D v} := by
  classical
  set S' : Set (HeightOneSpectrum (𝓞 F)) := {v | D v = (v.adicCompletionIntegers F : Set (Fv F v))} with hS'
  have hS : Filter.cofinite ≤ Filter.principal S' := Filter.le_principal_iff.2 hf
  have hBY : IsCompact {y : RestrictedProduct (fun v : HeightOneSpectrum (𝓞 F) => Fv F v)
      (fun v => (v.adicCompletionIntegers F : Set (Fv F v))) (Filter.principal S') | ∀ v, y v ∈ D v} := by
    rw [RestrictedProduct.isEmbedding_coe_of_principal.isCompact_iff]
    have e : (DFunLike.coe '' {y : RestrictedProduct (fun v : HeightOneSpectrum (𝓞 F) => Fv F v)
        (fun v => (v.adicCompletionIntegers F : Set (Fv F v))) (Filter.principal S') | ∀ v, y v ∈ D v}) =
        Set.pi Set.univ D := by
      ext f
      constructor
      · rintro ⟨y, hy, rfl⟩ v _
        exact hy v
      · intro hf'
        refine ⟨⟨f, Filter.eventually_principal.2 (fun v hv => ?_)⟩, fun v => hf' v (Set.mem_univ _), rfl⟩
        have h1 := hf' v (Set.mem_univ _)
        rw [show D v = _ from hv] at h1
        exact h1
    rw [e]
    exact isCompact_univ_pi hc
  have himg : {x : Af F | ∀ v, x v ∈ D v} = RestrictedProduct.inclusion _ _ hS ''
      {y : RestrictedProduct (fun v : HeightOneSpectrum (𝓞 F) => Fv F v)
        (fun v => (v.adicCompletionIntegers F : Set (Fv F v))) (Filter.principal S') | ∀ v, y v ∈ D v} := by
    ext x
    constructor
    · intro hx
      refine ⟨⟨x.1, Filter.eventually_principal.2 (fun v hv => ?_)⟩, fun v => hx v, rfl⟩
      have h1 := hx v
      rw [show D v = _ from hv] at h1
      exact h1
    · rintro ⟨y, hy, rfl⟩ v
      exact hy v
  rw [himg]
  exact hBY.image (RestrictedProduct.continuous_inclusion hS)
end PI.VolStabS.DeterminantAdmissible

-- Prove2me | solution 1 for DiscreteGroups.T1.Desc.Swap3.burnside
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T00:45:51.947741+00:00
-- url     : https://prove2.me/submissions/1cee3214-0980-4665-a22b-ef662a758f66

import Mathlib
import Definitions.hex_7f.hex_e6.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_TraceUniqueMatrix
import Definitions.hex_e0.hex_d2.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_TraceUnique
import Theorems.hex_1d.hex_8b.Thm_DiscreteGroups_T1_Desc_Swap3_schur

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
noncomputable section
open DiscreteGroups DiscreteGroups.T1 DiscreteGroups.T1.Desc DiscreteGroups.T1.Desc.Swap3
open DiscreteGroups.T1.Desc.TraceUniqueU3
variable {Y : Type} [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y]
namespace DiscreteGroups.T1.Desc.Swap3
theorem _root_.solution [Nontrivial Y] {R : Type} [Ring R] [Algebra ℂ R] (φ : R →ₐ[ℂ] Module.End ℂ Y)
    (hirr : ∀ W : Submodule ℂ Y, (∀ r, ∀ y ∈ W, φ r y ∈ W) → W = ⊥ ∨ W = ⊤) :
    Function.Surjective φ := by
  classical
  letI : Module R Y := Module.compHom Y φ.toRingHom
  have hsmul : ∀ (r : R) (y : Y), r • y = φ r y := fun r y => rfl
  have hc : ∀ (c : ℂ) (y : Y), (algebraMap ℂ R c) • y = c • y := fun c y => by
    rw [hsmul, AlgHom.commutes, Module.algebraMap_end_apply]
  have hnt : Nontrivial (Submodule R Y) := by
    refine ⟨⟨⊥, ⊤, fun h => ?_⟩⟩
    obtain ⟨y, hy⟩ := exists_ne (0 : Y)
    have : y ∈ (⊥ : Submodule R Y) := h ▸ Submodule.mem_top
    exact hy ((Submodule.mem_bot R).1 this)
  have hsimple : IsSimpleModule R Y := by
    refine { exists_pair_ne := hnt.exists_pair_ne, eq_bot_or_eq_top := fun W => ?_ }
    let W' : Submodule ℂ Y :=
      { carrier := W
        add_mem' := W.add_mem
        zero_mem' := W.zero_mem
        smul_mem' := fun c y hy => by
          rw [← hc]
          exact W.smul_mem _ hy }
    rcases hirr W' (fun r y hy => by
        rw [← hsmul]
        exact W.smul_mem r hy) with h | h
    · left
      exact (Submodule.eq_bot_iff W).2 fun y hy => (Submodule.eq_bot_iff W').1 h y hy
    · right
      exact Submodule.eq_top_iff'.2 fun y => Submodule.eq_top_iff'.1 h y
  have hsc : ∀ ψ : Module.End R Y, ∃ μ : ℂ, ∀ y, ψ y = μ • y := fun ψ => by
    let ψc : Module.End ℂ Y :=
      { toFun := ψ
        map_add' := ψ.map_add
        map_smul' := fun c y => by
          rw [RingHom.id_apply, ← hc, ψ.map_smul, hc] }
    refine schur (Set.range φ) (fun W hW => hirr W fun r y hy => hW _ ⟨r, rfl⟩ y hy) ψc ?_
    rintro _ ⟨r, rfl⟩
    refine LinearMap.ext fun y => ?_
    show ψ (φ r y) = φ r (ψ y)
    rw [← hsmul, ψ.map_smul, hsmul]
  intro g
  let G : Module.End (Module.End R Y) Y :=
    { toFun := g
      map_add' := g.map_add
      map_smul' := fun ψ y => by
        obtain ⟨μ, hμ⟩ := hsc ψ
        simp only [Module.End.smul_def, RingHom.id_apply]
        rw [hμ, hμ, g.map_smul] }
  let b := Module.finBasis ℂ Y
  obtain ⟨r, hr⟩ := jacobson_density G (Finset.univ.image b)
  refine ⟨r, (Module.Basis.ext b fun i => ?_).symm⟩
  exact hr (b i) (Finset.mem_image_of_mem b (Finset.mem_univ i))
end DiscreteGroups.T1.Desc.Swap3

-- Prove2me | solution 1 for LevelTowerAlt.family_rank
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T09:11:38.667476+00:00
-- url     : https://prove2.me/submissions/a3fc04a8-9fb4-4139-a699-10406836bcad

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_f5.hex_6f.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_EmbEquivSymmApply
import Definitions.hex_5c.hex_98.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_FiniteOfTorsion
import Theorems.hex_d5.hex_a1.Thm_LevelTowerAlt_family_nsmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open NumberField Matrix GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexConjugate ComplexOrder
noncomputable section
namespace LevelTowerAlt
section Index
variable {E : Type} [Field E] [NumberField E] {M N : Type} [AddCommGroup M] [Module (𝓞 E) M] [AddCommGroup N]
  [Module (𝓞 E) N]
private theorem mem_span_range_subtype_iff {R N : Type} [CommRing R] [AddCommGroup N] [Module R N] {I : Submodule R N}
    {r : ℕ} (v : Fin r → I) (z : I) :
    z ∈ Submodule.span R (Set.range v) ↔ (z : N) ∈ Submodule.span R (Set.range fun a => (v a : N)) := by
  have hmap : (Submodule.span R (Set.range v)).map I.subtype =
      Submodule.span R (Set.range fun a => (v a : N)) := by
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  rw [← hmap, Submodule.mem_map]
  constructor
  · intro h
    exact ⟨z, h, rfl⟩
  · rintro ⟨y, hy, hyz⟩
    rwa [← Subtype.ext hyz]
end Index
section Riem
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {g : ℕ} {Λ : Type} [AddCommGroup Λ] [Module (𝓞 E) Λ]
  {Ψ : Type} [Fintype Ψ] (R : RiemLat E g Λ)
end Riem
end LevelTowerAlt
end
end

set_option autoImplicit false
open NumberField Matrix GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexConjugate ComplexOrder
noncomputable section
open LevelTowerAlt
variable {E : Type} [Field E] [NumberField E] {M N : Type} [AddCommGroup M] [Module (𝓞 E) M] [AddCommGroup N]
  [Module (𝓞 E) N]
namespace LevelTowerAlt
theorem _root_.solution [Module.Free ℤ M] [Module.Finite ℤ M] {I : Submodule (𝓞 E) M} {r : ℕ} {v : Fin r → M}
    (hv : IsNzFamily I r v) : r = Module.finrank (𝓞 E) I := by
  obtain ⟨h1, hmem, hli, hidx⟩ := hv
  let v' : Fin r → I := fun a => ⟨v a, hmem a⟩
  have hli' : LinearIndependent (𝓞 E) v' := LinearIndependent.of_comp I.subtype hli
  set N := (Submodule.span (𝓞 E) (Set.range v)).toAddSubgroup.relIndex I.toAddSubgroup with hN
  have htor : Module.rank (𝓞 E) (I ⧸ Submodule.span (𝓞 E) (Set.range v')) = 0 := by
    rw [rank_eq_zero_iff]
    intro q
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    refine ⟨((N : ℕ) : 𝓞 E), by exact_mod_cast hidx, ?_⟩
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, mem_span_range_subtype_iff v']
    exact family_nsmul y.2
  have hsum := rank_quotient_add_rank_of_isDomain (Submodule.span (𝓞 E) (Set.range v'))
  rw [htor, zero_add, rank_span hli'] at hsum
  rw [Module.finrank, ← hsum, Cardinal.mk_range_eq v' hli'.injective]
  simp
end LevelTowerAlt

-- Prove2me | solution 1 for LevelTowerAlt.nzOf_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:23:16.067551+00:00
-- url     : https://prove2.me/submissions/7dc613ef-fe07-4058-96db-71699c0fccac

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_f5.hex_6f.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_EmbEquivSymmApply
import Definitions.hex_5c.hex_98.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_FiniteOfTorsion
import Theorems.hex_75.hex_d0.Thm_LevelTowerAlt_eq_zero_of_smul
import Theorems.hex_d5.hex_a1.Thm_LevelTowerAlt_family_nsmul
import Theorems.hex_3b.hex_b8.Thm_LevelTowerAlt_family_rank
import Theorems.hex_dc.hex_2f.Thm_LevelTowerAlt_nzOf_of_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexConjugate ComplexOrder
noncomputable section
open LevelTowerAlt
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {g : ℕ} {Λ : Type} [AddCommGroup Λ] [Module (𝓞 E) Λ]
  {Ψ : Type} [Fintype Ψ] (R : RiemLat E g Λ)
namespace LevelTowerAlt
theorem _root_.solution {σ : Ψ → (𝓞 E →+* ℂ)} (hσ : IsCMFam σ) {I : Submodule (𝓞 E) Λ} {r r' : ℕ} {v : Fin r → Λ}
    {w : Fin r' → Λ} (hv : IsNzFamily I r v) (hw : IsNzFamily I r' w) : R.nzOf σ I w = R.nzOf σ I v := by
  haveI := R.free
  haveI := R.fin
  have hr := family_rank hv
  have hr' := family_rank hw
  obtain rfl : r' = r := hr'.trans hr.symm
  set n : ℕ := (Submodule.span (𝓞 E) (Set.range v)).toAddSubgroup.relIndex I.toAddSubgroup with hn
  have hn0 : (n : 𝓞 E) ≠ 0 := Nat.cast_ne_zero.2 hv.2.2.2
  let f : Λ →ₗ[𝓞 E] Λ := (n : 𝓞 E) • LinearMap.id
  have hf : LinearMap.ker f = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro m hm
    exact eq_zero_of_smul hn0 (by simpa [f] using hm)
  have hli : LinearIndependent (𝓞 E) (f ∘ w) := hw.2.2.1.map' f hf
  have h1 : R.nzOf σ I (f ∘ w) = R.nzOf σ I v :=
    nzOf_of_le R hσ hv hli (fun b => by simpa [f] using family_nsmul (v := v) (hw.2.1 b))
  have h2 : R.nzOf σ I (f ∘ w) = R.nzOf σ I w :=
    nzOf_of_le R hσ hw hli (fun b => by
      simpa [f] using Submodule.smul_mem (Submodule.span (𝓞 E) (Set.range w)) (n : 𝓞 E)
        (Submodule.subset_span (Set.mem_range_self b)))
  rw [← h2, h1]
end LevelTowerAlt

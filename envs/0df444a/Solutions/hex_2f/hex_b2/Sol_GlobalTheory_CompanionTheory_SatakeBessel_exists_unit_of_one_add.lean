-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SatakeBessel.exists_unit_of_one_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T15:52:25.873726+00:00
-- url     : https://prove2.me/submissions/364852a2-fd10-4682-9f8b-f9d92149fbd8

import Mathlib
import Definitions.hex_18.hex_02.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_FormQuasiInvariantMirabolic
import Definitions.hex_d9.hex_de.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUnitOfOneAdd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.Automorphic GroundTheory.Automorphic.GLnLocal GroundTheory.Automorphic.Iwasawa
  GroundTheory.Automorphic.Spherical PositivityTheory.JacquetShalikaLocal
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SatakeBessel
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
namespace GlobalTheory.CompanionTheory.SatakeBessel
theorem _root_.solution (y : F) (hy : y ∈ 𝒪[F]) :
    ∃ e : (𝒪[F])ˣ, ((e : 𝒪[F]) : F) = 1 + (uniformizer F : F) * y := by
  have hp := irreducible_uniformizer F
  have hm : uniformizer F * (⟨y, hy⟩ : 𝒪[F]) ∈ IsLocalRing.maximalIdeal 𝒪[F] :=
    Ideal.mul_mem_right _ _ ((IsLocalRing.mem_maximalIdeal _).2 hp.not_isUnit)
  have hu : IsUnit (1 + uniformizer F * (⟨y, hy⟩ : 𝒪[F])) := by
    by_contra hne
    have h1 : (1 + uniformizer F * (⟨y, hy⟩ : 𝒪[F])) ∈ IsLocalRing.maximalIdeal 𝒪[F] :=
      (IsLocalRing.mem_maximalIdeal _).2 hne
    have h2 := (IsLocalRing.maximalIdeal 𝒪[F]).sub_mem h1 hm
    rw [add_sub_cancel_right] at h2
    exact (Ideal.ne_top_iff_one _).1 (IsLocalRing.maximalIdeal.isMaximal _).ne_top h2
  obtain ⟨e, he⟩ := hu
  exact ⟨e, by rw [he]; rfl⟩
end GlobalTheory.CompanionTheory.SatakeBessel

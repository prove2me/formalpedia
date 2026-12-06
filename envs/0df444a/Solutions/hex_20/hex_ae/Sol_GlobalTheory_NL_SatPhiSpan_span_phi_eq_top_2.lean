-- Prove2me | solution 2 for GlobalTheory.NL.SatPhiSpan.span_phi_eq_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T18:48:32.831482+00:00
-- url     : https://prove2.me/submissions/eb8cb76f-190e-48f8-84cc-85733e7aef10

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_78.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemSatMOfSmul
import Definitions.hex_aa.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachSaturationQPowerMemFrobeniusSpan
import Theorems.hex_57.hex_a0.Thm_GlobalTheory_NL_SatPhiSpan_isUnit_Q
import Theorems.hex_5f.hex_71.Thm_GlobalTheory_NL_SatPhiSpan_phi_mem_span
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.SatPhiSpan
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices GlobalTheory.NL.Coker
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n)
variable {W}
namespace GlobalTheory.NL.SatPhiSpan
theorem _root_.solution {T : LocLat G Qp LL O} {r : ℕ} (β : Module.Basis (Fin r) W.EE (W.DD T))
    (hβ : ∀ j, ∃ m : ℕ, W.Q ^ m • β j ∈ Submodule.span (LetA O n) (Set.range (W.φD T))) :
    Submodule.span W.EE (Set.range fun i => W.φD T (β i)) = ⊤ := by
  set P := Submodule.span W.EE (Set.range fun i => W.φD T (β i)) with hP
  have hrange : Submodule.span (LetA O n) (Set.range (W.φD T)) ≤ P.restrictScalars (LetA O n) := by
    rw [Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    exact phi_mem_span β x
  rw [eq_top_iff, ← β.span_eq, Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  obtain ⟨m, hm⟩ := hβ j
  have h1 : algebraMap (LetA O n) W.EE (W.Q ^ m) • β j ∈ P := by
    rw [algebraMap_smul]; exact hrange hm
  obtain ⟨u, hu⟩ := (isUnit_Q W).pow m
  rw [map_pow, ← hu] at h1
  have := P.smul_mem ((u⁻¹ : W.EEˣ) : W.EE) h1
  rwa [smul_smul, Units.inv_mul, one_smul] at this
end GlobalTheory.NL.SatPhiSpan

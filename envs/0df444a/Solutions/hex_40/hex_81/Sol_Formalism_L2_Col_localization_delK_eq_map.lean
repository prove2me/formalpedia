-- Prove2me | solution 1 for Formalism.L2.Col.localization_delK_eq_map
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:10:02.77697+00:00
-- url     : https://prove2.me/submissions/9d3e782e-f3b8-40aa-880b-67cbe0973e5e

import Mathlib
import Definitions.hex_45.hex_92.Def_Formalism_LocalToGlobal_Columns_BrpAevalScaleMonomial
import Definitions.hex_45.hex_e0.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ImageLcv
import Definitions.hex_94.hex_8d.Def_Formalism_LocalToGlobal_Columns_BrpColLatOneSpan
import Theorems.hex_fe.hex_b4.Thm_Formalism_L2_Col_brp_act_inv_mem
import Theorems.hex_02.hex_22.Thm_Formalism_L2_Col_localization_comap
import Theorems.hex_bd.hex_74.Thm_Formalism_L2_DIV_nabDelLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.HN Formalism.HermitianLatticesTheory
variable (K : Type) [Field K] [NumberField K] [StarRing K] {n : ℕ}
theorem solution (lam : DomWeight n) (M : Submodule (𝓞 K) (Fin n → K)) (hM : Submodule.IsLattice K M)
    (w : HeightOneSpectrum (𝓞 K)) (B : GL (Fin n) K) (hB : IsBasisAt w M B) :
    localization₂ w.asIdeal (delK (oneW lam) fun _ => M) =
      (localization₂ w.asIdeal (stdDelL K lam)).map ((rhoK (oneW lam) (fun _ => B)).restrictScalars (𝓞 K)) := by
  have h := (nabDelLoc K Unit n (oneW lam) (fun _ => M) (fun _ => hM) w (fun _ => B) (fun _ => hB)).2
  unfold delK stdDelL
  rw [localization_comap, localization_comap, h]
  ext x
  simp only [Submodule.mem_comap, Submodule.mem_map, LinearMap.restrictScalars_apply, Submodule.subtype_apply]
  constructor
  · rintro ⟨y, hy, hyx⟩
    have hyV : y ∈ VV K (oneW lam) := brp_act_inv_mem K lam B y (by rw [hyx]; exact x.2)
    refine ⟨⟨y, hyV⟩, hy, ?_⟩
    apply Subtype.ext
    exact hyx
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z.1, hz, rfl⟩

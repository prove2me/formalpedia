-- Prove2me | solution 1 for GroundTheory.Automorphic.Spherical.isSatakeParameter_principalSeries
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T09:05:40.190738+00:00
-- url     : https://prove2.me/submissions/24c49f90-ed69-455d-a102-b4f248bf6ff6

import Mathlib
import Definitions.hex_ea.hex_ec.Def_GroundTheory_AutomorphicForms_SatakeTriangular
import Definitions.hex_69.hex_22.Def_GroundTheory_AutomorphicForms_Spherical
import Definitions.hex_d1.hex_9b.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsSideLast
import Definitions.hex_74.hex_40.Def_GroundTheory_AutomorphicForms_Satake
import Theorems.hex_48.hex_be.Thm_GroundTheory_Automorphic_Parabolic_isSmooth_parabolicInd
import Theorems.hex_ca.hex_fd.Thm_GroundTheory_Automorphic_Spherical_fixedVectors_eq_span
import Theorems.hex_4d.hex_29.Thm_GroundTheory_Automorphic_Spherical_sphericalCharacter_apply
import Theorems.hex_35.hex_61.Thm_GroundTheory_Automorphic_Spherical_sphericalCharacter_paramChar


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
universe u
open GroundTheory GroundTheory.Automorphic
open MeasureTheory GLnLocal Iwasawa HeckeAlgebra HeckeAlgebraLevel AddMonoidAlgebra
open GroundTheory.Automorphic.Spherical
variable {n : ℕ}
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
  {μ : Measure (GL (Fin n) F)} [μ.IsHaarMeasure]
namespace GroundTheory.Automorphic.Spherical
theorem _root_.solution (z : Fin n → ℂˣ) :
    IsSatakeParameter (principalSeries F n (paramChar F z)) μ z := by
  intro h v hv
  have hχ := isUnramified_paramChar (F := F) z
  rw [fixedVectors_eq_span hχ, Submodule.mem_span_singleton] at hv
  obtain ⟨c, rfl⟩ := hv
  have hs := Parabolic.isSmooth_parabolicInd (F := F) (n := n) (β := (id : Fin n → Fin n))
    (charRep (paramChar F z))
  rw [heckeAct_smul_right (h : HeckeAlgebra μ).mem c (hs _), heckeAct_sphericalVector hχ,
    ← sphericalCharacter_apply hχ, sphericalCharacter_paramChar, smul_comm]
end GroundTheory.Automorphic.Spherical

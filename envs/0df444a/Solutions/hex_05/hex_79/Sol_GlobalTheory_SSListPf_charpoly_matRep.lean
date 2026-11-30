-- Prove2me | solution 1 for GlobalTheory.SSListPf.charpoly_matRep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T15:46:13.790893+00:00
-- url     : https://prove2.me/submissions/d95d406a-c536-424c-b8b0-22ea04eeb3cf

import Mathlib
import Definitions.hex_0f.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeCharEqOfLAdicRealisation
import Definitions.hex_68.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIrreducibleConstituentsCharpolyProduct
import Theorems.hex_91.hex_3d.Thm_GlobalTheory_SSListPf_matRep_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SSListPf
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions Formalism.MainNotions.N Polynomial GlobalTheory.StringRepresentationDecomposition
open scoped Matrix
variable {Γ : Type} [Group Γ] {K : Type} [Field K]
namespace GlobalTheory.SSListPf
theorem _root_.solution {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V] {m : ℕ}
    (ρ : Γ →* Module.End K V) (b : Module.Basis (Fin m) K V) (g : Γ) :
    ((matRep ρ b g : GL _ _) : Matrix (Fin m) (Fin m) K).charpoly = (ρ g).charpoly := by
  rw [matRep_val, LinearMap.charpoly_toMatrix]
end GlobalTheory.SSListPf

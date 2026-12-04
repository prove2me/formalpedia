-- Prove2me | solution 1 for GlobalTheory.StringDecomp.exists_cast
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:28:45.487852+00:00
-- url     : https://prove2.me/submissions/f01e33f0-704f-4f44-af22-53cfc9f823bb

import Mathlib
import Definitions.hex_0f.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeCharEqOfLAdicRealisation
import Definitions.hex_5e.hex_80.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AwayRepIsoLoc
import Definitions.hex_21.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CharpolyEqOfEqOnDense
import Definitions.hex_b6.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsHeckeGaloisQOfIsHeckeGalois
import Definitions.hex_48.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SixthDecomposition

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions Formalism.MainNotions.N Polynomial NumberField IsDedekindDomain ReciprocityTheory.Gal GlobalTheory.StringRepresentationDecomposition
noncomputable section
open GlobalTheory GlobalTheory.StringDecomp
open Formalism.MainNotions.SumRepresentations.At Topology
variable {Γ : Type} [Group Γ] {K : Type} [Field K]
namespace GlobalTheory.StringDecomp
theorem _root_.solution [TopologicalSpace Γ] [TopologicalSpace K] {m n : ℕ} (h : m = n) (ρ : Γ →* GL (Fin m) K) :
    ∃ ρ' : Γ →* GL (Fin n) K, ((Continuous fun g => ((ρ g : GL _ K) : Matrix (Fin m) (Fin m) K)) →
      Continuous fun g => ((ρ' g : GL _ K) : Matrix (Fin n) (Fin n) K)) ∧
      ∀ g, ((ρ' g : GL _ K) : Matrix (Fin n) (Fin n) K).charpoly =
        ((ρ g : GL _ K) : Matrix (Fin m) (Fin m) K).charpoly := by
  subst h
  exact ⟨ρ, id, fun _ => rfl⟩
end GlobalTheory.StringDecomp

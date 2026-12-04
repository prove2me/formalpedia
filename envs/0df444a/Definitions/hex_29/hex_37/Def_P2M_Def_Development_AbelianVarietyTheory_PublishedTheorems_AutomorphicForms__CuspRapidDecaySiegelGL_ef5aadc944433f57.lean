-- Prove2me | Definitions.hex_29.hex_37.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspRapidDecaySiegelGL_ef5aadc944433f57
-- name    : P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspRapidDecaySiegelGL_ef5aadc944433f57
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T09:30:50.282494+00:00
-- url     : https://prove2.me/theorems/2937b797-daf4-5d43-865a-583eb03b402c
-- title:
--   Cusp Rapid Decay Siegel GL
-- statement:
--   Definitions and structural lemmas for Cusp Rapid Decay Siegel GL, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/AutomorphicForms₂/CuspRapidDecaySiegelGL.lean

import Mathlib
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Definitions.hex_75.hex_0d.Def_GroundTheory_AutomorphicForms_ReductionSiegel
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.Reduction
namespace GlobalTheory.Published
def CuspRapidDecaySiegelGL : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (φ : Sm E a), IsCuspForm φ →
    ∀ ω : Set (AdelicGLn.AdelicGL E a), IsCompact ω →
      ω ⊆ (adelicBorel (K := E) (n := a) : Set (AdelicGLn.AdelicGL E a)) →
      (∀ b ∈ ω, (IdeleGroup.ideleModule E (Matrix.GeneralLinearGroup.det b) : ℝ) = 1) →
      ∀ t : ℝ, 0 < t → ∀ lam : Fin a → ℝ, ∃ C : ℝ,
        ∀ b ∈ ω, ∀ (r : Fin a → ℝ) (hr : ∀ i, 0 < r i), (∀ i j : Fin a, (j : ℕ) = i + 1 → t * r j ≤ r i) →
          ∏ i, r i = 1 → ∀ k ∈ maxCompact (K := E) (n := a),
            ‖φ.1 (b * diagUnits a (fun i => posIdele (r i) (hr i)) * k)‖ ≤ C * ∏ i, r i ^ lam i
end GlobalTheory.Published
end



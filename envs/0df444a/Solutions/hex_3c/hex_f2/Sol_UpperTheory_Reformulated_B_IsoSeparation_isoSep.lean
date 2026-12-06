-- Prove2me | solution 1 for UpperTheory.Reformulated.B.IsoSeparation.isoSep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:32:26.931389+00:00
-- url     : https://prove2.me/submissions/463a09fe-bcf8-44f3-b8d2-2f29d2e4f04e

import Mathlib
import Definitions.hex_d2.hex_40.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_CoefficientRepTrivialOnUnramified
import Definitions.hex_f3.hex_3f.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IrreducibleProjectionExists
import Definitions.hex_aa.hex_b1.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IsoSeparation
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_78.hex_77.Thm_UpperTheory_irreducible_projection_exists


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace UpperTheory.Reformulated.B.IsoSeparation
theorem _root_.solution :
    ∀ {H M : Type} [inst : Group H] [inst_1 : TopologicalSpace H] [inst_2 : IsTopologicalGroup H] [inst_3 : AddCommGroup M]
      [inst_4 : _root_.Module ℂ M] {ρ : Representation ℂ H M} {Y : Submodule ℂ M} {σ : GlobalTheory.CuspRep.SmIrr H},
      UpperTheory.V.Hi.IsoSum ρ Y σ →
        ∀ {F : M},
          F ∈ Y →
            F ≠ (0 : M) →
              ∃ (p : M →ₗ[ℂ] σ.V),
                (∀ (g : H),
                    ∀ y ∈ Y,
                      (p : M → σ.V) (((ρ : H → M →ₗ[ℂ] M) g : M → M) y) =
                        ((σ.ρ : H → σ.V →ₗ[ℂ] σ.V) g : σ.V → σ.V) ((p : M → σ.V) y)) ∧
                  (p : M → σ.V) F ≠ (0 : σ.V) := by
  intro H M _ _ _ _ _ ρ Y σ h F hF h0
  cases σ with
  | mk V ρ' hs hi => exact UpperTheory.irreducible_projection_exists ρ' ρ hi Y h hF h0
end UpperTheory.Reformulated.B.IsoSeparation

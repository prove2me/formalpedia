-- Prove2me | Definitions.hex_b8.hex_de.Def_Formalism_PeriodIntegrals_LatIdxDet
-- name    : Formalism_PeriodIntegrals_LatIdxDet
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-23T04:44:56.55486+00:00
-- url     : https://prove2.me/theorems/b8def9e3-be40-48ff-8692-fd82649b9bc9
-- title:
--   Lat Idx Det
-- statement:
--   Definitions and structural lemmas for Lat Idx Det, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/LatIdxDet.lean

import Mathlib
import Definitions.hex_2a.hex_d3.Def_Formalism_HermitianLattices_StatementLat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
namespace PI
def LatIdxDet : Prop :=
  ∀ (K V : Type) [Field K] [NumberField K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] (w : HeightOneSpectrum (𝓞 K)) (A B : Submodule (𝓞 K) V)
    (γ : V ≃ₗ[K] V), Submodule.IsLattice K A →
    Formalism.HermitianLatticesTheory.localization₂ w.asIdeal (A.map ((γ : V →ₗ[K] V).restrictScalars (𝓞 K))) = Formalism.HermitianLatticesTheory.localization₂ w.asIdeal B →
    Formalism.HermitianLatticesTheory.lidx w.asIdeal A B = - WithZero.log (w.valuation K (LinearMap.det (γ : V →ₗ[K] V)))
end PI



-- Prove2me | Definitions.hex_3b.hex_95.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_ModelLatA
-- name    : ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_ModelLatA
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T04:51:22.291446+00:00
-- url     : https://prove2.me/theorems/3b9584fc-0ad7-4a3b-ac72-0a8beadf2816
-- title:
--   Model Lat A
-- statement:
--   Definitions and structural lemmas for Model Lat A, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/HolomorphicFamilies/ModelLatA.lean

import Definitions.hex_f2.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostInt
import Definitions.hex_b0.hex_49.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_Signature
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace ReciprocityTheory.ChartRestriction.G.PullbackSections.PfModelLatA
open NumberField Formalism.BasicNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.FD FractionalIdeal
variable {r : ℕ}
abbrev Dinv (D : D7) : FractionalIdeal (nonZeroDivisors (𝓞 D.host.E)) D.host.E :=
  dual ℤ ℚ (1 : FractionalIdeal (nonZeroDivisors (𝓞 D.host.E)) D.host.E)
def lattice₂ (D : D7) (Λ : Submodule (𝓞 D.host.E) (Fin r → D.host.E)) : Submodule (𝓞 D.host.E) (Fin r → D.host.E) where
  carrier := {v | ∀ a ∈ D.host.AA, a • v ∈ Λ}
  add_mem' := by
    intro v w hv hw a ha
    rw [smul_add]
    exact Λ.add_mem (hv a ha) (hw a ha)
  zero_mem' := by
    intro a _
    rw [smul_zero]
    exact Λ.zero_mem
  smul_mem' := by
    intro c v hv a ha
    show a • (c • v) ∈ Λ
    rw [← algebraMap_smul D.host.E c v, smul_smul, mul_comm a, ← smul_smul, algebraMap_smul]
    exact Λ.smul_mem c (hv a ha)
section Dual
variable (hP : FactPrincipalDatum) {D : D7} (G : Matrix (Fin r) (Fin r) D.host.E)
  (Λ : Submodule (𝓞 D.host.E) (Fin r → D.host.E))
  (hF : ∀ y, y ∈ Λ ↔ ∀ z ∈ Λ, D.host.xi0 * herm G y z ∈ Dinv D)
include hP hF
end Dual
end ReciprocityTheory.ChartRestriction.G.PullbackSections.PfModelLatA



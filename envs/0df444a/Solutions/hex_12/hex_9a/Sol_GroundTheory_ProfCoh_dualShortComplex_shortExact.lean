-- Prove2me | solution 1 for GroundTheory.ProfCoh.dualShortComplex_shortExact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T11:08:08.067905+00:00
-- url     : https://prove2.me/submissions/aec3c81e-70ca-49c4-908f-a7619fef1715

import Mathlib
import Definitions.hex_ca.hex_1e.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_NsmulEqZeroOfNonemptyAddEquiv
import Definitions.hex_ec.hex_0f.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Torsion
import Definitions.hex_87.hex_ec.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_TensorHomZmodDualIsoZmodMulPairing
import Theorems.hex_b5.hex_22.Thm_GroundTheory_ProfCoh_dualShortComplex_injective_f
import Theorems.hex_25.hex_4b.Thm_GroundTheory_ProfCoh_dualShortComplex_exact
import Theorems.hex_a6.hex_b8.Thm_GroundTheory_ProfCoh_dualShortComplex_surjective_g

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory
universe u
attribute [local instance 2000] Rep.hV2
attribute [local instance 3000] zmodULiftModule
variable {G : Type u} [Group G] {n : ℕ}
attribute [local instance 3000] Submodule.Quotient.module
variable (D : Rep.{u} (ULift.{u} ℤ) G)
variable {D}
namespace GroundTheory.ProfCoh
theorem _root_.solution [NeZero n] (hD : Nonempty (D ≃+ ZMod n))
    {S : ShortComplex (Rep.{u} (ULift.{u} ℤ) G)} (hS : S.ShortExact)
    (hn : ∀ x : S.X₂, n • x = 0) : (dualShortComplex D S).ShortExact where
  exact := dualShortComplex_exact hS
  mono_f := (Rep.mono_iff_injective _).2 (dualShortComplex_injective_f hS)
  epi_g := (Rep.epi_iff_surjective _).2 (dualShortComplex_surjective_g hD hS hn)
end GroundTheory.ProfCoh

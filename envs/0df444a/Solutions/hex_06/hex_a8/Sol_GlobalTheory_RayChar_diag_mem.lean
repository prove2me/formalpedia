-- Prove2me | solution 1 for GlobalTheory.RayChar.diag_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T04:01:24.914695+00:00
-- url     : https://prove2.me/submissions/dc3e48e7-c1d3-4b1d-8e1f-2d705b1a4b2e

import Mathlib
import Definitions.hex_38.hex_d9.Def_ReciprocityTheory_GaloisValuations_Global
import Definitions.hex_4f.hex_4a.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_RayPrincipalIdeals
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_f1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitOpenAndCongrOpen
import Definitions.hex_8d.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteIndexUnitIdlSup
import Definitions.hex_e6.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DenseRangeUnits
import Definitions.hex_8d.hex_c8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsIdealsPrimeToEqSpan_24d5071d8cd4efff
import Theorems.hex_d4.hex_0c.Thm_GlobalTheory_RayChar_mem_iff_at
import Theorems.hex_58.hex_df.Thm_P2M_GlobalTheory_RayChar_at__sub_one_114e35453150
import Theorems.hex_e7.hex_49.Thm_GlobalTheory_RayChar_mem_congrIdl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.IndefiniteRowSideFullHecke.RayPrincipalIdeals
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.RayChar
open Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.HeckeGal GlobalTheory.Mem.Chr GlobalTheory.Mem.UnitIndex GlobalTheory.Idele WithZero
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.RayChar
theorem _root_.solution {𝔪 : Ideal (𝓞 E)} (hm : 𝔪 ≠ ⊥) {x : 𝓞 E} (hx : x - 1 ∈ 𝔪) (h0 : (x : E) ≠ 0) :
    diagUnits E (Units.mk0 (x : E) h0) ∈ congrIdl 𝔪 :=
  (mem_congrIdl hm).2 fun v hv => by
    have := (mem_iff_at hm _).1 hx v hv
    rwa [at'_sub_one] at this
end GlobalTheory.RayChar

-- Prove2me | solution 1 for GlobalTheory.LieSmooth.norm_le_one_of_isIntegral_ultra
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-17T23:38:41.210191+00:00
-- url     : https://prove2.me/submissions/6e3c2714-91fe-4f84-9fa2-c7180f158c29

import Mathlib
import Definitions.hex_36.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LnStepFalse
import Definitions.hex_b8.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteNormEqDrViaPower
import Definitions.hex_19.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealSupNormLocalRescale
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections ReciprocityTheory.GeometryOfNumbersTheory Formalism.L2.Pj
open GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.Toroidal GlobalTheory.LocM.Frm GlobalTheory.HeightParts
open GlobalTheory.GradedNorm GlobalTheory.LieHt
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.LieSmooth
open GlobalTheory GlobalTheory.LieSmooth
namespace GlobalTheory.LieSmooth
theorem _root_.solution {C : Type} [NormedField C] [IsUltrametricDist C] {x : C}
    (hx : IsIntegral ℤ x) : ‖x‖ ≤ 1 := by
  have h : x ∈ (NormedField.valuation (K := C)).integer :=
    (Valuation.integer.integers (NormedField.valuation (K := C))).mem_of_integral hx.tower_top
  rw [Valuation.mem_integer_iff] at h
  exact_mod_cast h
end GlobalTheory.LieSmooth

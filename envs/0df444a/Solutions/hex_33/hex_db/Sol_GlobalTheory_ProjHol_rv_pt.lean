-- Prove2me | solution 1 for GlobalTheory.ProjHol.rv_pt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T08:09:21.027011+00:00
-- url     : https://prove2.me/submissions/9664f292-7721-4f1d-992e-503083fa31f3

import Mathlib
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_99.hex_36.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HolomorphicHomDetermined
import Definitions.hex_90.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyNhdsNEInChart
import Theorems.hex_1f.hex_ac.Thm_GlobalTheory_ProjHol_rv_eq
import Theorems.hex_00.hex_0b.Thm_GlobalTheory_ProjHol_inChart_pt
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Filter Topology
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ProjSpace
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ProjHol
variable {N : ℕ}
namespace GlobalTheory.ProjHol
theorem _root_.solution (c : ℂ →+* ℂ) (v : Fin (N + 1) → ℂ) (hv : Ideal.span (Set.range v) = ⊤) {i : Fin (N + 1)}
    (hi : v i ≠ 0) (j : Fin (N + 1)) : rv (pt c v hv) i j = v j / v i := by
  have h := inChart_pt c v hv hi
  have e : ∀ a : ℂ, (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom.hom (fnOn ⊤ a) = a := fun a => by
    have : fnOn (A := ℂ) ⊤ a = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom a :=
      GlobalTheory.Cartier.resG_self (X := Sp ℂ) le_top _
    rw [this]
    exact (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv_hom_id_apply a
  rw [rv_eq h, eq_div_iff hi, ← e (v i), ← e (v j), ← map_mul, pullRatio_pt_mul]
end GlobalTheory.ProjHol

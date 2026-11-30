-- Prove2me | solution 1 for GlobalTheory.AmpleLocal.loc_sv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T09:10:13.97435+00:00
-- url     : https://prove2.me/submissions/889ef31d-6230-4188-849d-c3ca8baed031

import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsOneAddKill
import Definitions.hex_97.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_RelAmpleOfLocallyOnBase
import Theorems.hex_70.hex_b8.Thm_GlobalTheory_AmpleLocal_sec_tr
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_64.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_nonzeroLocus


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AmpleLocal
variable {X Y Z : Scheme.{0}}
variable {P : LB Y}
variable {γ : Y → P.ι} (hγ : ∀ y, y ∈ P.U (γ y))
include hγ
namespace GlobalTheory.AmpleLocal
theorem _root_.solution (s : LB.Sec P) : IsLoc (nonzeroLocus s) ⊤ (sv γ s) := fun y =>
  (mem_nonzeroLocus s y).trans ⟨fun ⟨k, hk, hu⟩ => ⟨trivial, by
    rw [sec_tr s y hk (hγ y)] at hu; exact isUnit_of_mul_isUnit_right hu⟩, fun hu => ⟨γ y, hγ y, hu.2⟩⟩
end GlobalTheory.AmpleLocal

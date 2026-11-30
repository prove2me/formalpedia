-- Prove2me | solution 1 for GlobalTheory.AmpleLocal.pack_push
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:20:03.506991+00:00
-- url     : https://prove2.me/submissions/662534a2-2f9a-4541-a94e-f82d67cf69ba

import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsOneAddKill
import Definitions.hex_97.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_RelAmpleOfLocallyOnBase
import Theorems.hex_2e.hex_81.Thm_GlobalTheory_AmpleLocal_pb_unit
import Theorems.hex_2a.hex_9d.Thm_GlobalTheory_AmpleLocal_pb_inv
import Theorems.hex_bd.hex_55.Thm_GlobalTheory_AmpleLocal_pb_surj
import Theorems.hex_f9.hex_42.Thm_GlobalTheory_AmpleLocal_reg_push
import Theorems.hex_51.hex_9a.Thm_GlobalTheory_AmpleLocal_gen_push
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_44.hex_00.Thm_GlobalTheory_AmpleLocal_reg_mono
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
variable (h : Y ⟶ Z) [IsOpenImmersion h]
namespace GlobalTheory.AmpleLocal
theorem _root_.solution {ι : Type} {U : ι → Z.Opens} {G : ι → Fn Z} {S : Set (Fn Z)}
    (H : Pack (fun i => h ⁻¹ᵁ U i) (fun i => pb h (G i)) ⊤ (pb h '' S)) : Pack U G (h ''ᵁ ⊤) S := by
  obtain ⟨N, hN, M, s, D, hs, hD, cov, aff, gen⟩ := H
  choose s' e using fun j => pb_surj h (s j)
  obtain rfl : s = fun j => pb h (s' j) := funext fun j => (e j).symm
  refine ⟨N, hN, M, s', fun j => h ''ᵁ D j, fun j i => ?_, fun j z => ⟨?_, ?_⟩, ?_,
    fun j => (aff j).image_of_isOpenImmersion h, fun j => gen_push h ?_⟩
  · refine reg_mono ?_ (reg_push h (V := ⊤ ⊓ h ⁻¹ᵁ U i) (by rw [map_mul, map_pow]; exact hs j i))
    rintro _ ⟨⟨y, -, rfl⟩, hy⟩
    exact ⟨y, ⟨trivial, hy⟩, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨⟨y, trivial, rfl⟩, (pb_unit h _ y).1 ((hD j).unit hy)⟩
  · rintro ⟨⟨y, -, rfl⟩, hy⟩
    exact ⟨y, (hD j y).2 ⟨trivial, (pb_unit h _ y).2 hy⟩, rfl⟩
  · rintro _ ⟨y, -, rfl⟩
    obtain ⟨j, hj⟩ := cov y trivial
    exact ⟨j, y, hj, rfl⟩
  · have := gen j
    simpa only [Set.image_union, ← Set.range_comp', map_mul, pb_inv] using this
end GlobalTheory.AmpleLocal

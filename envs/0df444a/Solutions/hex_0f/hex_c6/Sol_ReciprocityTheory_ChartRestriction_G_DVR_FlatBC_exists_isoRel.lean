-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.DVR.FlatBC.exists_isoRel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T09:41:02.616293+00:00
-- url     : https://prove2.me/submissions/b12603a5-86a9-4e32-b36d-d3d5dc7d7573

import Mathlib
import Definitions.hex_c4.hex_53.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBTransport
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_3e.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FlatBCSec
import Theorems.hex_59.hex_6e.Thm_ReciprocityTheory_ChartRestriction_G_DVR_FlatBC_gs_sec
import Theorems.hex_df.hex_39.Thm_ReciprocityTheory_ChartRestriction_G_DVR_FlatBC_gm_wgen
import Theorems.hex_69.hex_c6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_FlatBC_unit_alg
import Theorems.hex_af.hex_25.Thm_ReciprocityTheory_ChartRestriction_G_DVR_sec_glue
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_a3.hex_86.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_self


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
open TensorProduct
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.FlatBC
variable {R S M N : Type*} [CommRing R] [CommRing S] [Algebra R S] [Module.Flat R S]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
open AlgebraicGeometry CategoryTheory TopologicalSpace ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {Y : Scheme.{0}} {L M : LB Y}
namespace ReciprocityTheory.ChartRestriction.G.DVR.FlatBC
theorem _root_.solution (hL : L.IsLB) (hM : M.IsLB) {w : LB.Iso L M} (hw : w.IsGen) (s : LB.Sec L) :
    ∃ s' : LB.Sec M, IsoRel w s s' := by
  classical
  have hcovi : ∀ i, M.U i ≤ ⨆ k, M.U i ⊓ L.U k := fun i y hy => by
    obtain ⟨k, hk⟩ := exists_chart hL y
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨k, hy, hk⟩
  let cand : ∀ i k, Γ(Y, M.U i ⊓ L.U k) := fun i k =>
    (show Γ(Y, M.U i ⊓ L.U k) from (w.s (i, k) : Γ(Y, (LB.div M L).U (i, k)))) * rs inf_le_right (s.f k)
  have gcand : ∀ i k y (hy : y ∈ M.U i ⊓ L.U k), gs (𝟙 Y) y _ (cand i k) =
      (gm (𝟙 Y) y ((LB.div M L).U (i, k)) (w.s (i, k))).val * gs (𝟙 Y) y (L.U k) (s.f k) := fun i k y hy => by
    simp only [cand]
    erw [gs_mul _ y _ hy, gs_res _ y _ hy]
    congr 1
    exact gs_unit _ y _ hy _
  have hcompat : ∀ i k k', rs (inf_le_left : (M.U i ⊓ L.U k) ⊓ (M.U i ⊓ L.U k') ≤ _) (cand i k) =
      rs (inf_le_right : (M.U i ⊓ L.U k) ⊓ (M.U i ⊓ L.U k') ≤ _) (cand i k') := fun i k k' => fn_ext fun y hy => by
    rw [gs_res _ y _ hy, gs_res _ y _ hy, gcand i k y hy.1, gcand i k' y hy.2,
      gm_wgen hw i i k k' y hy.1.1 hy.1.1 hy.1.2 hy.2.2, gm_self hM (𝟙 Y) y hy.1.1, one_mul,
      gs_sec L s k k' y hy.1.2 hy.2.2]
    exact unit_alg _ _ _
  choose F hF _ using fun i => sec_glue (M.U i) (fun k => M.U i ⊓ L.U k) (fun _ => inf_le_left) (hcovi i)
    (cand i) (hcompat i)
  have gF : ∀ i k y (hyi : y ∈ M.U i) (hyk : y ∈ L.U k), gs (𝟙 Y) y (M.U i) (F i) =
      (gm (𝟙 Y) y ((LB.div M L).U (i, k)) (w.s (i, k))).val * gs (𝟙 Y) y (L.U k) (s.f k) := fun i k y hyi hyk => by
    have hyik : y ∈ M.U i ⊓ L.U k := ⟨hyi, hyk⟩
    have e := congrArg (gs (𝟙 Y) y (M.U i ⊓ L.U k)) (hF i k)
    rw [gs_res _ y _ hyik] at e
    rw [e, gcand i k y hyik]
  refine ⟨⟨F, fun i i' => fn_ext fun y hy => ?_⟩, fun i k => fn_ext fun y hy => ?_⟩
  · obtain ⟨k, hk⟩ := exists_chart hL y
    rw [gs_res _ y _ hy, gs_mul _ y _ hy, gs_res _ y _ hy, gs_unit _ y _ hy, gF i k y hy.1 hk, gF i' k y hy.2 hk,
      gm_wgen hw i i' k k y hy.1 hy.2 hk hk, gm_self hL (𝟙 Y) y hk, inv_one, mul_one, Units.val_mul, mul_assoc]
  · rw [gs_res _ y _ hy, gs_mul _ y _ hy, gs_res _ y _ hy, gF i k y hy.1 hy.2]
    congr 1
    exact (gs_unit _ y _ hy _).symm
end ReciprocityTheory.ChartRestriction.G.DVR.FlatBC

-- Prove2me | solution 1 for ThreeSum.LightArgumentTable.meets
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T09:10:31.880574+00:00
-- url     : https://prove2.me/submissions/04e138c5-5c0e-4c7e-9dd4-3675cf75943b

import Definitions.hex_e6.hex_53.Def_Submission_ThreeSum_LightFiniteTable
import Definitions.hex_c6.hex_03.Def_Submission_ThreeSum_LightArgumentTable
import Theorems.hex_b6.hex_3f.Thm_ThreeSum_LightArgumentTable_stores_ends
import Theorems.hex_0d.hex_4d.Thm_Light_Ends_mono
import Theorems.hex_7f.hex_25.Thm_Light_Meets_mono
import Theorems.hex_d3.hex_51.Thm_Light_Meets_of_body
import Theorems.hex_7e.hex_a9.Thm_Light_SameOn_mono
import Theorems.hex_f9.hex_af.Thm_Light_SameOutside_mono
import Theorems.hex_12.hex_8f.Thm_Light_getElem_powList
import Theorems.hex_1a.hex_92.Thm_Light_length_powList
import Theorems.hex_6a.hex_65.Thm_Light_sameFrame_cons_cons
import Theorems.hex_28.hex_2d.Thm_Light_sameFrame_cons_nil
import Theorems.hex_23.hex_a8.Thm_Light_sameFrame_nil
import Theorems.hex_fb.hex_aa.Thm_Light_sameFrame_nil_cons
import Theorems.hex_db.hex_15.Thm_Light_toNat_natCast_add_natCast
import Theorems.hex_1c.hex_44.Thm_ThreeSum_LightFiniteTable_stores_ends
import Theorems.hex_7b.hex_92.Thm_ThreeSum_SubsetAddress_isMask_zero
import Theorems.hex_3b.hex_95.Thm_ThreeSum_SubsetAddress_layerOffset_zero
import Theorems.hex_75.hex_0d.Thm_ThreeSum_SubsetAddress_natPositions_card
import Theorems.hex_28.hex_92.Thm_ThreeSum_SubsetAddress_weight_zero
attribute [local simp] Light.getElem_powList
attribute [local simp] Light.length_powList
attribute [local simp] Light.sameFrame_cons_cons
attribute [local simp] Light.sameFrame_cons_nil
attribute [local simp] Light.sameFrame_nil
attribute [local simp] Light.sameFrame_nil_cons
attribute [local simp] Light.toNat_natCast_add_natCast
attribute [local simp] ThreeSum.SubsetAddress.isMask_zero
attribute [local simp] ThreeSum.SubsetAddress.layerOffset_zero
attribute [local simp] ThreeSum.SubsetAddress.natPositions_card
attribute [local simp] ThreeSum.SubsetAddress.weight_zero



set_option autoImplicit false
open ThreeSum ThreeSum.LightArgumentTable
open Light
variable {lim : Limits} {P : Program} {depth : ℕ}
namespace ThreeSum.LightArgumentTable
theorem _root_.solution {proc N : ℕ} (hp : P[proc]?=some (stores 0 N))
    (xs : List ℤ) (hlen : xs.length=N) (base : ℕ) (μ : ℕ → ℤ)
    (hw : (lim.space : ℤ)≤lim.word) (hspace : base+N≤lim.space) :
    Meets lim P proc depth ((base : ℤ)::xs) μ (5*N)
      (fun z ν => z=(base : ℤ) ∧ Seg ν base xs ∧ SameOutside μ ν base N) := by
  apply Meets.of_body hp
  have hh := stores_ends (P := P) (depth := depth) xs base 0 (frame ((base : ℤ)::xs)) μ rfl
    (fun i hi => by simp [frame]) hw (by simpa [hlen] using hspace)
  rw [hlen] at hh
  apply hh.mono le_rfl
  rintro σ ⟨hloc,hseg,hkeep⟩
  refine ⟨?_,by simpa using hseg,by simpa using hkeep⟩
  rw [hloc]
  rfl
end ThreeSum.LightArgumentTable

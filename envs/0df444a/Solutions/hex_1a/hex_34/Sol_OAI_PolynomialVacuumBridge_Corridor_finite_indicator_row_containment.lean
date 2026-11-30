-- Prove2me | solution 1 for OAI.PolynomialVacuumBridge.Corridor.finite_indicator_row_containment
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-10-18T13:09:44.456916+00:00
-- url     : https://prove2.me/submissions/029d55ba-d66b-45aa-ad1d-2bbaa014ff01

-- Generated from openai/math@1581d4c lean/OAI/Combinatorics/HoneycombCorridor/BoundaryContainment.lean:L64-L113
-- (upload_full_project.md Phase 4): solution for node OAI.PolynomialVacuumBridge.Corridor.finite_indicator_row_containment. The node keeps its source
-- declaration (inside its namespace, so name resolution is unchanged) next to the proof-only
-- helpers it needs; the top-level `theorem solution` has its type (`type_of%`) and is proved by it.
import Mathlib
import Definitions.hex_67.hex_8d.Def_HoneycombBridgeFiniteness
import Definitions.hex_1a.hex_ef.Def_OAI_Combinatorics_HoneycombCorridor_Basic
import Definitions.hex_a3.hex_71.Def_OAI_Combinatorics_HoneycombCorridor_Excursions
import Definitions.hex_e4.hex_3b.Def_OAI_Combinatorics_HoneycombCorridor_IntegerPotential
import Definitions.hex_4c.hex_b6.Def_OAI_Combinatorics_HoneycombCorridor_EdgeFlow
import Definitions.hex_db.hex_58.Def_OAI_Combinatorics_HoneycombCorridor_Contours
import Definitions.hex_21.hex_9b.Def_OAI_Combinatorics_HoneycombCorridor_Cells
import Definitions.hex_05.hex_2b.Def_OAI_Combinatorics_HoneycombCorridor_RationalPotential
import Definitions.hex_f7.hex_61.Def_OAI_Combinatorics_HoneycombCorridor_Currents
import Definitions.hex_82.hex_c0.Def_OAI_Combinatorics_HoneycombCorridor_PotentialSupport
import Definitions.hex_6e.hex_d4.Def_OAI_Combinatorics_HoneycombCorridor_Incidence
import Definitions.hex_db.hex_9d.Def_OAI_Combinatorics_HoneycombCorridor_Curvature
import Definitions.hex_31.hex_05.Def_OAI_Combinatorics_HoneycombCorridor_Polygons
import Definitions.hex_c0.hex_29.Def_OAI_Combinatorics_HoneycombCorridor_CollisionPhase
import Definitions.hex_b6.hex_91.Def_OAI_Combinatorics_HoneycombCorridor_CycleSplice
import Definitions.hex_e6.hex_b8.Def_OAI_Combinatorics_HoneycombCorridor_CollisionHistories
import Definitions.hex_c0.hex_cf.Def_OAI_Combinatorics_HoneycombCorridor_PolygonGeometry
import Definitions.hex_e5.hex_9c.Def_OAI_Combinatorics_HoneycombCorridor_CollisionCancellation
import Definitions.hex_fd.hex_e1.Def_OAI_Combinatorics_HoneycombCorridor_Traversals
import Definitions.hex_7e.hex_6f.Def_OAI_Combinatorics_HoneycombCorridor_ReturnCycles
import Definitions.hex_03.hex_c8.Def_OAI_Combinatorics_HoneycombCorridor_CollisionStems
import Definitions.hex_ba.hex_88.Def_OAI_Combinatorics_HoneycombCorridor_CollisionGrouping
import Definitions.hex_f5.hex_e7.Def_OAI_Combinatorics_HoneycombCorridor_Convexity
import Definitions.hex_73.hex_93.Def_OAI_Combinatorics_HoneycombCorridor_FaceBoundary
import Definitions.hex_6c.hex_de.Def_OAI_Combinatorics_HoneycombCorridor_BoundaryCharge
import Definitions.hex_4e.hex_5c.Def_OAI_Combinatorics_HoneycombCorridor_BoundaryContainment

-- ---- from OAI.Combinatorics.HoneycombCorridor.BoundaryContainment ----
-- Lean 4.33.1 equivalents of the upstream Lean 4.34 theorem names.
private theorem ite_eq_right.{u} {c : Prop} {h : Decidable c} (hc : ¬c) {α : Sort u} {t e : α} : (ite c t e) = e := @if_neg c h hc α t e

namespace OAI

noncomputable section

namespace PolynomialVacuumBridge.Corridor

theorem finite_indicator_row_containment (p : FaceIndex →₀ ℤ) (S : Finset FaceIndex)
    (hval : ∀ a, p a = 0 ∨ p a = 1)
    (hgrad : ∀ i j : ℤ, p (i,j) ≠ p (i-1,j) →
      p (i,j) - p (i-1,j) = faceIndicator S (i,j) - faceIndicator S (i-1,j))
    (hrow : ∀ i₁ i i₂ j : ℤ, i₁ ≤ i → i ≤ i₂ → (i₁,j) ∈ S → (i₂,j) ∈ S →
      (i,j) ∈ S) : p.support ⊆ S := by
  classical
  rintro ⟨i,j⟩ ha
  let R := (p.support.filter fun a => a.2 = j).image Prod.fst
  have hRmem (x : ℤ) : x ∈ R ↔ p (x,j) ≠ 0 := by
    simp only [R,Finset.mem_image,Finset.mem_filter,Finsupp.mem_support_iff]
    constructor
    · rintro ⟨⟨u,v⟩,⟨hp,hj⟩,hi⟩
      dsimp at hj hi
      subst v; subst u
      exact hp
    · intro hx
      exact ⟨(x,j),⟨hx,rfl⟩,rfl⟩
  have hi : i ∈ R := (hRmem i).mpr (Finsupp.mem_support_iff.mp ha)
  have hne : R.Nonempty := ⟨i,hi⟩
  let a := R.min' hne
  let b := R.max' hne
  have haR : a ∈ R := R.min'_mem hne
  have hbR : b ∈ R := R.max'_mem hne
  have hpa : p (a,j) = 1 := (hval _).resolve_left ((hRmem a).mp haR)
  have hpb : p (b,j) = 1 := (hval _).resolve_left ((hRmem b).mp hbR)
  have hpa' : p (a-1,j) = 0 := by
    by_contra hz
    have hm := R.min'_le (a-1) ((hRmem _).mpr hz)
    change a ≤ a-1 at hm
    omega
  have hpb' : p (b+1,j) = 0 := by
    by_contra hz
    have hm := R.le_max' (b+1) ((hRmem _).mpr hz)
    change b+1 ≤ b at hm
    omega
  have haS : (a,j) ∈ S := by
    have h := hgrad a j (by omega)
    rw [hpa,hpa'] at h
    by_contra hn
    simp only [faceIndicator,ite_eq_right hn] at h
    split_ifs at h <;> omega
  have hbS : (b,j) ∈ S := by
    have he : b+1-1 = b := by omega
    have h := hgrad (b+1) j (by rw [he,hpb,hpb']; norm_num)
    rw [he,hpb,hpb'] at h
    by_contra hn
    simp only [faceIndicator,ite_eq_right hn] at h
    split_ifs at h <;> omega
  exact hrow a i b j (R.min'_le _ hi) (R.le_max' _ hi) haS hbS

end PolynomialVacuumBridge.Corridor

end

end OAI

-- ---- platform node ----
open OAI OAI.PolynomialVacuumBridge OAI.PolynomialVacuumBridge.Corridor


theorem solution : type_of% @_root_.OAI.PolynomialVacuumBridge.Corridor.finite_indicator_row_containment := @_root_.OAI.PolynomialVacuumBridge.Corridor.finite_indicator_row_containment

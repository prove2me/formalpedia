-- Prove2me | solution 1 for ThreeFlow.Inst.five_core
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:48:01.346007+00:00
-- url     : https://prove2.me/submissions/4bca00ab-74cf-4d83-89b7-1412fdbc39df

module
public import Definitions.hex_54.hex_1a.Def_ThreeFlowLib_ThreeFlowSix
public import Definitions.hex_bc.hex_6e.Def_ThreeFlowLib_ThreeFlowFive
public import Theorems.hex_a7.hex_d5.Thm_ThreeFlow_Inst_five_t4
public import Theorems.hex_54.hex_9b.Thm_ThreeFlow_Inst_five_heavy_contra
public import Theorems.hex_05.hex_e7.Thm_ThreeFlow_Inst_five_pair
public import Theorems.hex_36.hex_48.Thm_ThreeFlow_Inst_five_third
public import Theorems.hex_de.hex_6f.Thm_ThreeFlow_Inst_five_countX
public import Theorems.hex_70.hex_38.Thm_ThreeFlow_Inst_contrRoot_z
public import Theorems.hex_cb.hex_a4.Thm_ThreeFlow_Inst_contrW_z
public import Theorems.hex_ad.hex_83.Thm_ThreeFlow_Inst_flip_M
public import Theorems.hex_0b.hex_46.Thm_ThreeFlow_Inst_flip_S
public import Theorems.hex_c1.hex_7d.Thm_ThreeFlow_Inst_flip_z
public import Theorems.hex_06.hex_5d.Thm_ThreeFlow_Inst_forty_z
public import Theorems.hex_90.hex_b0.Thm_ThreeFlow_ebtw_comm
public import Theorems.hex_ed.hex_45.Thm_ThreeFlow_ebtw_mono_right
attribute [local simp] ThreeFlow.Inst.contrRoot_z
attribute [local simp] ThreeFlow.Inst.contrW_z
attribute [local simp] ThreeFlow.Inst.flip_M
attribute [local simp] ThreeFlow.Inst.flip_S
attribute [local simp] ThreeFlow.Inst.flip_z
attribute [local simp] ThreeFlow.Inst.forty_z



set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
open ThreeFlow.Inst
variable {I : Inst V E}
variable (hI : I.Good) (hR : I.NoTight)
  (htype : ∀ w ∈ I.W, (I.d {w} = 5 ∧ I.β w = 1) ∨ (I.d {w} = 6 ∧ I.β w = -1))
  {x : V} (hx : x ∈ I.W) (hdx : I.d {x} = 5) (hβx : I.β x = 1)
include hI hR htype hx hdx hβx
namespace ThreeFlow.Inst
theorem _root_.solution (hW' : I.d (I.W.erase x) = 8 ∧ I.bs (I.W.erase x) = 0) {a1 a2 a3 a4 : V}
    (ha2 : a2 ∈ I.W.erase x) (ha3 : a3 ∈ I.W.erase x) (ha4 : a4 ∈ I.W.erase x)
    (hx1 : 1 ≤ ebtw I.M {x} {a1})
    (h4 : ∀ Y ⊆ I.W.erase x, a1 ∈ Y → a2 ∈ Y → a3 ∈ Y → a4 ∈ Y → 4 ≤ ebtw I.M {x} Y)
    (h3 : ∀ Y ⊆ I.W.erase x, a1 ∈ Y → ((a2 ∈ Y ∧ a3 ∈ Y) ∨ (a2 ∈ Y ∧ a4 ∈ Y) ∨
      (a3 ∈ Y ∧ a4 ∈ Y)) → 3 ≤ ebtw I.M {x} Y)
    {B2 B3 B4 : Finset V} (hB2 : Dang I x B2) (hB3 : Dang I x B3) (hB4 : Dang I x B4)
    (h12 : a1 ∈ B2) (h13 : a1 ∈ B3) (h14 : a1 ∈ B4) (h22 : a2 ∈ B2) (h33 : a3 ∈ B3)
    (h44 : a4 ∈ B4)
    (hm2 : ∀ B', Dang I x B' → B2 ⊆ B' → B' = B2) (hm3 : ∀ B', Dang I x B' → B3 ⊆ B' → B' = B3)
    (hm4 : ∀ B', Dang I x B' → B4 ⊆ B' → B' = B4) : False := by
  have hx1' : 1 ≤ ebtw I.M {a1} {x} := by rw [ebtw_comm]; exact hx1
  have hne : ∀ {B B' : Finset V}, a1 ∈ B → a1 ∈ B' → (B ∩ B').Nonempty :=
    fun h h' => ⟨a1, mem_inter.mpr ⟨h, h'⟩⟩
  have hUW : ∀ {B B' : Finset V}, Dang I x B → Dang I x B' → B ∪ B' ⊆ I.W.erase x :=
    fun h h' => union_subset h.1 h'.1
  -- each `Bj` contains exactly `a1` and `aj` among the neighbours
  have n32 : a3 ∉ B2 := fun h => five_t4 hR htype hx hdx hβx hW' hB2 hB4 (hne h12 h14)
    (h4 _ (hUW hB2 hB4) (mem_union_left _ h12) (mem_union_left _ h22) (mem_union_left _ h)
      (mem_union_right _ h44))
  have n42 : a4 ∉ B2 := fun h => five_t4 hR htype hx hdx hβx hW' hB2 hB3 (hne h12 h13)
    (h4 _ (hUW hB2 hB3) (mem_union_left _ h12) (mem_union_left _ h22) (mem_union_right _ h33)
      (mem_union_left _ h))
  have n23 : a2 ∉ B3 := fun h => five_t4 hR htype hx hdx hβx hW' hB3 hB4 (hne h13 h14)
    (h4 _ (hUW hB3 hB4) (mem_union_left _ h13) (mem_union_left _ h) (mem_union_left _ h33)
      (mem_union_right _ h44))
  have n43 : a4 ∉ B3 := fun h => five_t4 hR htype hx hdx hβx hW' hB3 hB2 (hne h13 h12)
    (h4 _ (hUW hB3 hB2) (mem_union_left _ h13) (mem_union_right _ h22) (mem_union_left _ h33)
      (mem_union_left _ h))
  have n24 : a2 ∉ B4 := fun h => five_t4 hR htype hx hdx hβx hW' hB4 hB3 (hne h14 h13)
    (h4 _ (hUW hB4 hB3) (mem_union_left _ h14) (mem_union_left _ h) (mem_union_right _ h33)
      (mem_union_left _ h44))
  have n34 : a3 ∉ B4 := fun h => five_t4 hR htype hx hdx hβx hW' hB4 hB2 (hne h14 h12)
    (h4 _ (hUW hB4 hB2) (mem_union_left _ h14) (mem_union_right _ h22) (mem_union_left _ h)
      (mem_union_left _ h44))
  have hUne : ∀ {B B' : Finset V} {w : V}, w ∈ I.W.erase x → w ∉ B → w ∉ B' →
      B ∪ B' ≠ I.W.erase x := fun hw h h' hU => by
    rw [← hU, mem_union] at hw
    tauto
  have hU7 : ∀ {B B' : Finset V} {w : V}, Dang I x B → Dang I x B' →
      (∀ B'', Dang I x B'' → B ⊆ B'' → B'' = B) → w ∈ B' → w ∉ B → B ∪ B' ≠ I.W.erase x →
      ¬ (I.d (B ∪ B') = 7 ∧ I.bs (B ∪ B') = -1) := fun hB hB' hm hw hwB hU h7 => by
    have := hm _ ⟨hUW hB hB', hU, Or.inr h7⟩ subset_union_left
    rw [← this] at hwB
    exact hwB (mem_union_right _ hw)
  -- all three pairwise intersections are large
  have alpha : ∀ {B B' : Finset V} {w' u : V}, Dang I x B → Dang I x B' → a1 ∈ B → a1 ∈ B' →
      (∀ B'', Dang I x B'' → B ⊆ B'' → B'' = B) → w' ∈ B' → w' ∉ B →
      u ∈ I.W.erase x → u ∉ B → u ∉ B' → 3 ≤ ebtw I.M {x} (B ∪ B') →
      2 ≤ (B ∩ B').card ∧ I.d (B ∩ B') = 6 ∧ I.bs (B ∩ B') = 0 ∧ I.d B = 7 ∧ I.d B' = 7 :=
    fun hB hB' h1 h1' hm hw' hw'B hu huB huB' ht => by
    have hU := hUne hu huB huB'
    rcases five_pair hI hR htype hx hdx hβx hB hB' h1 h1' hU (hU7 hB hB' hm hw' hw'B hU) ht with
      h | ⟨hZ, h5⟩
    · exact h
    · exact (five_heavy_contra hR htype hx h5 hx1' hB.1 hB'.1 h1 h1' hB.2.2 hB'.2.2 hZ).elim
  obtain ⟨c23, d23, b23, e2, e3⟩ := alpha hB2 hB3 h12 h13 hm2 h33 n32 ha4 n42 n43
    (h3 _ (hUW hB2 hB3) (mem_union_left _ h12) (Or.inl ⟨mem_union_left _ h22,
      mem_union_right _ h33⟩))
  obtain ⟨c24, d24, b24, -, e4⟩ := alpha hB2 hB4 h12 h14 hm2 h44 n42 ha3 n32 n34
    (h3 _ (hUW hB2 hB4) (mem_union_left _ h12) (Or.inr (Or.inl ⟨mem_union_left _ h22,
      mem_union_right _ h44⟩)))
  obtain ⟨c34, d34, b34, -, -⟩ := alpha hB3 hB4 h13 h14 hm3 h44 n43 ha2 n23 n24
    (h3 _ (hUW hB3 hB4) (mem_union_left _ h13) (Or.inr (Or.inr ⟨mem_union_left _ h33,
      mem_union_right _ h44⟩)))
  have hmax : ∀ {X B : Finset V}, (∀ B', Dang I x B' → B ⊆ B' → B' = B) →
      Dang I x (X ∪ B) → X ⊆ B := fun hm hD => by
    have := hm _ hD subset_union_right
    rw [← this]
    exact subset_union_left
  have i1 : a1 ∈ B2 ∩ B3 := mem_inter.mpr ⟨h12, h13⟩
  have i2 : a1 ∈ B2 ∩ B4 := mem_inter.mpr ⟨h12, h14⟩
  have i3 : a1 ∈ B3 ∩ B4 := mem_inter.mpr ⟨h13, h14⟩
  have s23 : B2 ∩ B3 ⊆ I.W.erase x := inter_subset_left.trans hB2.1
  have s24 : B2 ∩ B4 ⊆ I.W.erase x := inter_subset_left.trans hB2.1
  have s34 : B3 ∩ B4 ⊆ I.W.erase x := inter_subset_left.trans hB3.1
  rcases five_third hR htype hx s23 c23 d23 b23 hB4 i1 h14
    (hUne ha2 (fun h => n23 (mem_inter.mp h).2) n24) (hmax hm4) with hsub | ⟨hZ, h5⟩
  · -- the three pairwise intersections coincide
    have hX24 : B2 ∩ B4 = B2 ∩ B3 := by
      rcases five_third hR htype hx s24 c24 d24 b24 hB3 i2 h13
          (hUne ha4 (fun h => n42 (mem_inter.mp h).1) n43) (hmax hm3) with h | ⟨hZ, -⟩
      · refine subset_antisymm (subset_inter inter_subset_left h) ?_
        exact subset_inter inter_subset_left hsub
      · have : B2 ∩ B3 ⊆ (B2 ∩ B4) ∩ B3 :=
          subset_inter (subset_inter inter_subset_left hsub) inter_subset_right
        rw [hZ] at this
        have := card_le_card this
        simp at this
        omega
    have hX34 : B3 ∩ B4 = B2 ∩ B3 := by
      rcases five_third hR htype hx s34 c34 d34 b34 hB2 i3 h12
          (hUne ha3 (fun h => n34 (mem_inter.mp h).2) n32) (hmax hm2) with h | ⟨hZ, -⟩
      · refine subset_antisymm (subset_inter h inter_subset_left) ?_
        exact subset_inter inter_subset_right hsub
      · have : B2 ∩ B3 ⊆ (B3 ∩ B4) ∩ B2 :=
          subset_inter (subset_inter inter_subset_right hsub) inter_subset_left
        rw [hZ] at this
        have := card_le_card this
        simp at this
        omega
    have hxX : 1 ≤ ebtw I.M (B2 ∩ B3) {x} := by
      rw [ebtw_comm]
      exact hx1.trans (ebtw_mono_right _ _ (singleton_subset_iff.mpr i1))
    exact five_countX hR htype hx d23 hxX hB2.1 hB3.1 hB4.1 inter_subset_left inter_subset_right
      hsub rfl hX24 hX34 e2 e3 e4
  · -- the intersections `B2 ∩ B3` and `B2 ∩ B4` meet only in `a1`
    refine five_heavy_contra hR htype hx h5 hx1' s23 s24 i1 i2 (Or.inl ⟨d23, b23⟩)
      (Or.inl ⟨d24, b24⟩) ?_
    rw [← hZ]
    ext w
    simp only [mem_inter]
    tauto
end ThreeFlow.Inst

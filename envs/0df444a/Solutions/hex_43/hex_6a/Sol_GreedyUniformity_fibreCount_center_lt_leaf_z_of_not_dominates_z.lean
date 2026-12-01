-- Prove2me | solution 1 for GreedyUniformity.fibreCount_center_lt_leaf_z_of_not_dominates_z
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T19:02:57.159679+00:00
-- url     : https://prove2.me/submissions/087adb48-d70a-4c5a-9e6f-6d6234879bce

module
public import Definitions.hex_5d.hex_71.Def_GreedyUniformity_MultiLeaf
public import Definitions.hex_25.hex_87.Def_GreedyUniformity_OneLeaf
public import Theorems.hex_bd.hex_62.Thm_GreedyUniformity_center_insert_maximal_of_maximalOn_pendantF
public import Theorems.hex_9e.hex_6f.Thm_GreedyUniformity_leaf_z_insert_maximal_of_not_dominates_z
public import Theorems.hex_a5.hex_10.Thm_GreedyUniformity_exists_fibre_order_with_adjacent_prefix
public import Theorems.hex_69.hex_29.Thm_GreedyUniformity_mem_image_map_swap_iff
public import Theorems.hex_8b.hex_41.Thm_GreedyUniformity_swap_center_fibre_to_leaf_z_of_not_dominates_z
public import Theorems.hex_da.hex_91.Thm_GreedyUniformity_fibre_mem_iff
public import Theorems.hex_ff.hex_02.Thm_GreedyUniformity_greedyScan_subset
public import Theorems.hex_2e.hex_2f.Thm_GreedyUniformity_mem_maximalIndependentSetsContaining_iff
public import Theorems.hex_da.hex_ad.Thm_GreedyUniformity_mem_maximalIndependentSetsExcluding_iff
public import Theorems.hex_6a.hex_18.Thm_GreedyUniformity_mem_maximalIndependentSets_iff
public import Theorems.hex_6d.hex_7c.Thm_GreedyUniformity_mem_pendantF_iff
public import Theorems.hex_39.hex_e1.Thm_GreedyUniformity_mem_pendantLeaves_iff
attribute [local simp] GreedyUniformity.mem_maximalIndependentSetsContaining_iff
attribute [local simp] GreedyUniformity.mem_maximalIndependentSetsExcluding_iff
attribute [local simp] GreedyUniformity.mem_maximalIndependentSets_iff



set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
namespace GreedyUniformity
theorem _root_.solution
    {y z x : V} (hyz : G.Adj y z)
    (hleaf : ∀ q : V, G.Adj y q → q ≠ z → G.degree q = 1)
    (hx : x ∈ pendantLeaves G y z)
    (hcard : (pendantLeaves G y z).card = 1)
    {A : Finset V}
    (hA : IsMaximalIndependentOn G (pendantF G y z) A)
    (hdom : ¬ ∃ a ∈ A, G.Adj a z) :
    fibreCount G (insert y A) <
      fibreCount G (insert x (insert z A)) := by
  classical
  let σ : Equiv.Perm V := Equiv.swap x y
  let S : Finset (List V) :=
    (fibre G (insert y A)).image (fun q => q.map σ)
  have hxz : x ≠ z := (mem_pendantLeaves_iff G).1 hx |>.1
  have hxy : x ≠ y := ((mem_pendantLeaves_iff G).1 hx |>.2).ne.symm
  have hyA : y ∉ A := by
    intro hyA
    exact ((mem_pendantF_iff G).1 (hA.1 hyA)).2.1 rfl
  have hzA : z ∉ A := by
    intro hzA
    exact ((mem_pendantF_iff G).1 (hA.1 hzA)).1 rfl
  have hIx : IsMaximalIndependent G (insert x (insert z A)) :=
    leaf_z_insert_maximal_of_not_dominates_z
      G hyz hleaf hx hcard hA hdom
  have hyIx : y ∉ insert x (insert z A) := by
    simp [hxy.symm, hyz.ne, hyA]
  obtain ⟨l, hlbig, t, hlt⟩ :=
    exists_fibre_order_with_adjacent_prefix
      G hIx (v := z) (w := y) (by simp) hyIx (G.adj_symm hyz)
  have hfixz : σ z = z :=
    Equiv.swap_apply_of_ne_of_ne hxz.symm hyz.ne.symm
  have hmapshape : l.map σ = z :: x :: t.map σ := by
    rw [hlt]
    simp [σ, hfixz]
  have hIy : IsMaximalIndependent G (insert y A) :=
    center_insert_maximal_of_maximalOn_pendantF G hyz hA
  have hzIy : z ∉ insert y A := by
    simp [hyz.ne.symm, hzA]
  have hbad : l.map σ ∉ fibre G (insert y A) := by
    intro hmem
    have hout := (fibre_mem_iff G (insert y A) (l.map σ)).1 hmem |>.2
    have hzout : z ∈ greedyOutput G (l.map σ) := by
      classical
      letI : DecidableRel G.Adj := Classical.decRel _
      have hzstep : z ∈ greedyStep G (∅ : Finset V) z := by
        simp [greedyStep]
      have hzscan : z ∈ greedyList G (z :: x :: t.map σ) := by
        change z ∈ greedyScan G ∅ (z :: x :: t.map σ)
        simp only [greedyScan]
        exact greedyScan_subset G (greedyStep G ∅ z)
          (x :: t.map σ) hzstep
      rw [hmapshape]
      simpa [greedyOutput] using hzscan
    have hzsmall : z ∈ insert y A := by
      rw [← hout]
      exact hzout
    exact hzIy hzsmall
  have hsub : S ⊆ fibre G (insert x (insert z A)) := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨r, hr, rfl⟩
    exact swap_center_fibre_to_leaf_z_of_not_dominates_z
      G hyz hleaf hx hcard hA hdom hr
  have hmiss : l ∉ S := by
    intro hlS
    have hlSwap :
        l.map (Equiv.swap x y) ∈ fibre G (insert y A) :=
      (mem_image_map_swap_iff x y (fibre G (insert y A)) l).1
        (by simpa [S, σ] using hlS)
    exact hbad (by simpa [σ] using hlSwap)
  have hproper : S ⊂ fibre G (insert x (insert z A)) := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨hsub, ?_⟩
    intro heq
    exact hmiss (heq ▸ hlbig)
  have hltCard : S.card < (fibre G (insert x (insert z A))).card :=
    Finset.card_lt_card hproper
  have hcardS : S.card = (fibre G (insert y A)).card := by
    dsimp [S]
    exact Finset.card_image_of_injective _
      (List.map_injective_iff.mpr σ.injective)
  rw [hcardS] at hltCard
  simpa [fibreCount] using hltCard
end GreedyUniformity

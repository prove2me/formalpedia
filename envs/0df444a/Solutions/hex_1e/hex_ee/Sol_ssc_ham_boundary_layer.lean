-- Prove2me | solution 1 for ssc_ham_boundary_layer
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:57:04.42979+00:00
-- url     : https://prove2.me/submissions/6858766f-862d-46ef-8959-085c65d087a2

import Definitions.hex_0d.hex_25.Def_SscHamBoundaries
import Theorems.hex_cd.hex_57.Thm_ssc_ham_boundary_fiber
import Mathlib.Data.Nat.Choose.Sum
open Ssc Ssc.HamCuts

theorem solution {m n j : ℕ} (src dst : Fin m → Fin n) (root : Fin n) (G : Finset (Fin m))
    (pos : 0<j) (F : Finset (Finset (Fin m))) (chosen : ∀ S∈F, BoundaryMinimum src dst root G S)
    (size : ∀ S∈F, S.card=j) :
    F.card≤(n.choose j)^2 * 2^(2*j-1) := by
  classical
  let side := (Finset.univ : Finset (Fin n)).powersetCard j
  let pairs := side.product side
  let footprint := fun S : Finset (Fin m) => (S.image src,S.image dst)
  have maps : (↑F : Set (Finset (Fin m))).MapsTo footprint pairs := by
    intro S hs
    have v := (chosen S hs).1
    have a : (S.image src).card=j := (Finset.card_image_of_injOn v.2.1).trans (size S hs)
    have b : (S.image dst).card=j := (Finset.card_image_of_injOn v.2.2).trans (size S hs)
    simp [pairs,side,footprint,a,b]
  have cap (p) (hp : p∈pairs) : (F.filter (fun S=>footprint S=p)).card≤2^(2*j-1) := by
    obtain ⟨left,right⟩ := Finset.mem_product.mp hp
    have sizA := (Finset.mem_powersetCard.mp left).2
    have sizB := (Finset.mem_powersetCard.mp right).2
    have live : p.1.Nonempty := Finset.card_pos.mp (sizA ▸ pos)
    have bounds := ssc_ham_boundary_fiber src dst root G p.1 p.2 (live.mono Finset.subset_union_left)
      (F.filter fun S=>footprint S=p) (fun S hs=>chosen _ (Finset.mem_filter.mp hs).1)
      (fun S hs=>congrArg Prod.fst (Finset.mem_filter.mp hs).2) (fun S hs=>congrArg Prod.snd (Finset.mem_filter.mp hs).2)
    apply bounds.trans
    apply Nat.pow_le_pow_right (by decide)
    have card := Finset.card_union_le p.1 p.2
    omega
  have count : pairs.card=(n.choose j)^2 := by simp [pairs,side,Finset.card_product,Finset.card_powersetCard,pow_two]
  calc
    F.card = ∑ p∈pairs, (F.filter (fun S=>footprint S=p)).card := Finset.card_eq_sum_card_fiberwise maps
    _ ≤ ∑ _p∈pairs, 2^(2*j-1) := Finset.sum_le_sum cap
    _ = _ := by simp [count]

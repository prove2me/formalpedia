-- Prove2me | Definitions.hex_49.hex_47.Def_Prove2MeGrowingRectanglePartitions
-- name    : Prove2MeGrowingRectanglePartitions
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T07:37:04.594012+00:00
-- url     : https://prove2.me/theorems/4947113d-0fa4-5c6a-b59f-03e3c9d8d65f
-- title:
--   Uniform logarithmic asymptotic for partitions of growing rectangles — definitions
-- statement:
--   Each block has positive integer side lengths and real coordinates. The closed blocks cover exactly the board and distinct interiors are disjoint. Sort each pair of side lengths to identify rotations and take the cardinality of feasible multisets.
-- source:
--   Gajdzica and Zakarczemny, Remark 5.9, https://arxiv.org/pdf/2608.08762#page=16

import Mathlib

namespace Prove2MeGrowingRectanglePartitions

structure Block where
  x : ℝ
  y : ℝ
  height : ℕ
  width : ℕ

def closed (B : Block) : Set (ℝ × ℝ) :=
  Set.Icc B.x (B.x+(B.height : ℝ)) ×ˢ Set.Icc B.y (B.y+(B.width : ℝ))

def inside (B : Block) : Set (ℝ × ℝ) :=
  Set.Ioo B.x (B.x+(B.height : ℝ)) ×ˢ Set.Ioo B.y (B.y+(B.width : ℝ))

def HasTiling (h w : ℕ) (parts : Multiset (ℕ × ℕ)) : Prop :=
  ∃ m : ℕ, ∃ B : Fin m → Block,
    (∀ i, 0 < (B i).height ∧ 0 < (B i).width) ∧
    (∀ i j, i ≠ j → Disjoint (inside (B i)) (inside (B j))) ∧
    (⋃ i, closed (B i))=Set.Icc (0 : ℝ) (h : ℝ) ×ˢ Set.Icc (0 : ℝ) (w : ℝ) ∧
    (↑(List.ofFn (fun i => (min (B i).height (B i).width,max (B i).height (B i).width))) :
      Multiset (ℕ × ℕ))=parts

noncomputable def rectangleCount (h w : ℕ) : ℕ := Set.ncard {P | HasTiling h w P}

noncomputable def scale (h w : ℕ) : ℝ :=
  let area := (h : ℝ)*w
  Real.sqrt (area*Real.log (min (h : ℝ) (area^((1 : ℝ)/4))))

end Prove2MeGrowingRectanglePartitions



-- Prove2me | solution 1 for FanoBlock.local_transfer_classification
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-11-29T11:35:46.078971+00:00
-- url     : https://prove2.me/submissions/8850effd-89e3-4f39-8737-40585d813993

import Definitions.hex_60.hex_21.Def_FanoBlockTransfer

open FanoBlock

private theorem fanoNecessary {α : Type} [DecidableEq α] (a : α)
    (m : BitVec 6) (i : Fin 3) (j : Fin 5) :
    realizable a m i j → table m i j = true := by
  intro h
  obtain ⟨u, v, w, p, q, r, s, hadm, hobs⟩ := h
  simp only [admissible] at hadm
  simp only [observed] at hobs
  grind (splits := 1000) (gen := 1000) [table, edge, FanoBlock.flip, port]

/-- One seven-vertex witness per feasible cell. Rows are six-bit masks; entries
within a row are ordered by input port and then observation. Each base-four
digit is a colour (`2 * pair + sign`), least significant vertex first.
Entries for forbidden cells are unused. The proof checks the data rather
than trusting how the witnesses were generated. -/
private def witnessCodes : Array Nat := #[
  5376, 4676, 4360, 1616, 1616, 385, 4613, 4361, 1553, 1553, 5122, 5126, 5130, 5138, 5138,
  5376, 1412, 4360, 4496, 4496, 897, 1157, 4361, 4241, 4241, 5378, 4870, 4362, 1810, 1810,
  5376, 4676, 4360, 1616, 1616, 385, 4613, 4361, 1553, 1553, 4418, 4614, 4362, 1554, 1554,
  5376, 1412, 4360, 4496, 4496, 897, 1157, 4361, 4241, 4241, 4930, 4870, 4362, 1810, 1810,
  5376, 4676, 5384, 1616, 1616, 1409, 4613, 7433, 1553, 1553, 5122, 5126, 5130, 5138, 5138,
  5376, 3460, 5384, 1936, 1936, 1921, 901, 7433, 7313, 7313, 5378, 4870, 5386, 1810, 1810,
  5376, 4676, 5384, 1616, 1616, 1409, 4613, 3465, 1553, 1553, 4418, 4614, 4426, 1554, 1554,
  5376, 4996, 5384, 1936, 1936, 1921, 901, 3977, 1937, 1937, 4930, 4870, 4938, 1810, 1810,
  5376, 1156, 5192, 4240, 4240, 385, 1157, 3465, 4241, 4241, 5122, 5126, 5130, 5138, 5138,
  5376, 1412, 5192, 4496, 4496, 4993, 1157, 12169, 4241, 4241, 5378, 838, 5194, 5906, 5906,
  5376, 1156, 5192, 4240, 4240, 385, 1157, 3465, 4241, 4241, 4418, 12870, 13386, 13842, 13842,
  5376, 1412, 5192, 4496, 4496, 4993, 1157, 12169, 4241, 4241, 4930, 1926, 13386, 5010, 5010,
  5376, 3460, 3400, 5264, 5264, 1409, 389, 3465, 7313, 7313, 5122, 5126, 5130, 5138, 5138,
  5376, 3460, 3400, 6032, 6032, 8065, 901, 12169, 7313, 7313, 5378, 838, 9034, 5906, 5906,
  5376, 12164, 12104, 5264, 5264, 1409, 389, 3465, 12177, 12177, 4418, 12870, 12618, 13842, 13842,
  5376, 12164, 12168, 6032, 6032, 12161, 901, 12169, 12177, 12177, 4930, 12166, 13130, 12178, 12178,
  5376, 4676, 4360, 1616, 1616, 4481, 4613, 4361, 1553, 1553, 5122, 5126, 5130, 5138, 5138,
  5376, 4996, 4360, 1936, 1936, 4993, 4997, 4361, 913, 913, 5378, 4870, 4362, 1810, 1810,
  5376, 4676, 4360, 1616, 1616, 4481, 4613, 4361, 1553, 1553, 4418, 4614, 4362, 1554, 1554,
  5376, 4996, 4360, 1936, 1936, 4993, 4997, 4361, 913, 913, 4930, 4870, 4362, 1810, 1810,
  5376, 4676, 5384, 1616, 1616, 7553, 4613, 7433, 1553, 1553, 5122, 5126, 5130, 5138, 5138,
  5376, 4996, 5384, 1936, 1936, 8065, 4997, 7433, 1937, 1937, 5378, 4870, 5386, 1810, 1810,
  5376, 4676, 5384, 1616, 1616, 1553, 4613, 11721, 1553, 1553, 4418, 4614, 4426, 1554, 1554,
  5376, 4996, 5384, 1936, 1936, 1937, 4997, 1049, 1937, 1937, 4930, 4870, 4938, 1810, 1810,
  5376, 5252, 5192, 13968, 13968, 4481, 12933, 15753, 401, 401, 5122, 5126, 5130, 5138, 5138,
  5376, 1940, 5192, 1940, 1940, 4993, 21, 16265, 21, 21, 5378, 838, 5194, 5906, 5906,
  5376, 5252, 5192, 14992, 14992, 4481, 14981, 12233, 401, 401, 4418, 12230, 1354, 12242, 12242,
  5376, 1940, 5192, 1940, 1940, 4993, 21, 4121, 21, 21, 4930, 12230, 16266, 12242, 12242,
  5376, 16004, 3400, 13968, 13968, 7553, 12933, 15753, 16017, 16017, 5122, 5126, 5130, 5138, 5138,
  5376, 3988, 3400, 3988, 3988, 8065, 21, 16265, 21, 21, 5378, 838, 16266, 5906, 5906,
  5376, 0, 12232, 12232, 12248, 0, 21, 12233, 21, 21, 4418, 4118, 16266, 4118, 4118,
  5376, 0, 14824, 14824, 0, 0, 21, 14569, 21, 21, 4930, 1814, 16266, 1814, 1814,
  5376, 1156, 4360, 3664, 3664, 385, 7685, 4361, 4241, 4241, 5122, 5126, 5130, 5138, 5138,
  5376, 1412, 4360, 4496, 4496, 1921, 1157, 4361, 4241, 4241, 5378, 5894, 4362, 850, 850,
  5376, 1156, 4360, 4240, 4240, 385, 1157, 4361, 4241, 4241, 4418, 1926, 4362, 5010, 5010,
  5376, 1412, 4360, 4496, 4496, 1921, 1157, 4361, 4241, 4241, 1858, 1926, 4362, 5010, 5010,
  5376, 3716, 5384, 5264, 5264, 1409, 389, 16009, 3729, 3729, 5122, 5126, 5130, 5138, 5138,
  5376, 5012, 5384, 5012, 5012, 1921, 21, 16073, 21, 21, 5378, 5894, 5386, 850, 850,
  5376, 7812, 5384, 5264, 5264, 1409, 389, 3017, 3729, 3729, 4418, 15302, 4426, 15314, 15314,
  5376, 5012, 5384, 5012, 5012, 1921, 21, 1049, 21, 21, 1858, 15302, 16074, 15314, 15314,
  5376, 1156, 5192, 4240, 4240, 385, 1157, 16009, 4241, 4241, 5122, 5126, 5130, 5138, 5138,
  5376, 1412, 5192, 4496, 4496, 7041, 1157, 16073, 4241, 4241, 5378, 1926, 5194, 5010, 5010,
  5376, 1156, 5192, 4240, 4240, 385, 1157, 457, 4241, 4241, 4418, 1926, 13386, 5010, 5010,
  5376, 1412, 5192, 4496, 4496, 4241, 1157, 4121, 4241, 4241, 14018, 1926, 13386, 5010, 5010,
  5376, 3716, 15944, 5264, 5264, 1409, 389, 16009, 7825, 7825, 5122, 5126, 5130, 5138, 5138,
  5376, 0, 16072, 16072, 16088, 0, 21, 16073, 21, 21, 5378, 278, 16074, 278, 278,
  5376, 4244, 15304, 5264, 5264, 1409, 389, 15305, 389, 389, 4418, 4118, 12618, 4118, 4118,
  5376, 0, 7272, 7272, 0, 0, 21, 3369, 21, 21, 14018, 13014, 16074, 13014, 13014,
  5376, 5252, 4360, 3664, 3664, 4481, 7685, 4361, 401, 401, 5122, 5126, 5130, 5138, 5138,
  5376, 6020, 4360, 2960, 2960, 7041, 7045, 4361, 913, 913, 5378, 5894, 4362, 850, 850,
  5376, 5252, 4360, 15248, 15248, 4481, 15237, 4361, 401, 401, 4418, 14214, 4362, 13202, 13202,
  5376, 6020, 4360, 15248, 15248, 15233, 15237, 4361, 913, 913, 1858, 14214, 4362, 13202, 13202,
  5376, 7812, 5384, 3728, 3728, 7809, 7813, 16009, 3729, 3729, 5122, 5126, 5130, 5138, 5138,
  5376, 16292, 5384, 16292, 10744, 16289, 21, 1049, 21, 21, 5378, 5894, 5386, 850, 850,
  5376, 7812, 5384, 7812, 7812, 3729, 21, 1049, 3729, 3729, 4418, 4118, 4426, 4118, 4118,
  5376, 0, 5384, 5384, 0, 0, 21, 1049, 21, 21, 1858, 4886, 15658, 4886, 4886,
  5376, 5252, 5192, 16016, 16016, 4481, 16005, 16009, 401, 401, 5122, 5126, 5130, 5138, 5138,
  5376, 2964, 5192, 2964, 2964, 7041, 21, 4121, 21, 21, 5378, 10182, 5194, 9170, 9170,
  5376, 5252, 5192, 5252, 5252, 4481, 21, 4121, 401, 401, 4418, 4118, 1354, 4118, 4118,
  5376, 0, 5192, 5192, 0, 0, 21, 4121, 21, 21, 16098, 16102, 12586, 16102, 0,
  5376, 16004, 16008, 16016, 16016, 7809, 16005, 16009, 16017, 16017, 5122, 5126, 5130, 5138, 5138,
  5376, 0, 15656, 15656, 0, 0, 21, 7209, 21, 21, 5378, 278, 15658, 278, 278,
  5376, 0, 15336, 15336, 0, 0, 21, 15337, 21, 21, 4418, 4118, 13354, 4118, 4118,
  5376, 0, 0, 0, 0, 0, 21, 0, 21, 21, 0, 0, 15658, 15658, 0
]
private def vertexColour (w h : Nat) : Color Bool := (w.testBit (2*h+1), w.testBit (2*h))
private def chosenWitnessFits (m : BitVec 6) (i : Fin 3) (j : Fin 5) : Prop :=
 let w := witnessCodes[15*m.toNat+5*i.val+j.val]?.getD 0
 let f := vertexColour w
 admissible m (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) ∧ observed false i j (f 0) (f 1) (f 2)
private instance decidableChosenWitness (m : BitVec 6) (i : Fin 3) (j : Fin 5) : Decidable (chosenWitnessFits m i j) := by
  unfold chosenWitnessFits admissible observed edge
  infer_instance
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem allPositiveCells : ∀ (m : BitVec 6) (i : Fin 3) (j : Fin 5), table m i j = true → chosenWitnessFits m i j := by decide +kernel
private theorem realizableOnTwoPairs (m : BitVec 6) (i : Fin 3) (j : Fin 5) (h : table m i j = true) : realizable false m i j := by
 let w := witnessCodes[15*m.toNat+5*i.val+j.val]?.getD 0
 let f := vertexColour w
 exact ⟨f 0, f 1, f 2, f 3, f 4, f 5, f 6, allPositiveCells m i j h⟩

private def twoColours {α : Type} (a b : α) (x : FanoBlock.Color Bool) : FanoBlock.Color α :=
  (if x.1 then b else a, x.2)

private theorem twoColours_eq {α : Type} (a b : α) (h : b ≠ a) (x y : FanoBlock.Color Bool) :
    twoColours a b x = twoColours a b y ↔ x = y := by
  obtain ⟨t,u⟩ := x
  obtain ⟨v,w⟩ := y
  cases t <;> cases v <;> simp_all [twoColours, Prod.mk.injEq, Ne.symm h]

private theorem twoColours_edge {α : Type} (a b : α) (h : b ≠ a) (mark : Bool) (x y z : FanoBlock.Color Bool) :
    FanoBlock.edge mark (twoColours a b x) (twoColours a b y) (twoColours a b z) ↔ FanoBlock.edge mark x y z := by
  have hf : FanoBlock.flip (twoColours a b z) = twoColours a b (FanoBlock.flip z) := rfl
  cases mark <;> simp [FanoBlock.edge, hf, twoColours_eq a b h]

private theorem twoColours_port {α : Type} [DecidableEq α] (a b : α) (h : b ≠ a) (x : FanoBlock.Color Bool) :
    FanoBlock.port a (twoColours a b x) = FanoBlock.port false x := by
  obtain ⟨t,u⟩ := x
  cases t <;> cases u <;> simp [FanoBlock.port, twoColours, h]

private theorem transferOfPositive {α : Type} [DecidableEq α] (a b : α) (h : b ≠ a)
    (m : BitVec 6) (i : Fin 3) (j : Fin 5) (ok : FanoBlock.table m i j = true) :
    FanoBlock.realizable a m i j := by
  obtain ⟨u,v,w,p,q,r,s, he, ho⟩ := realizableOnTwoPairs m i j ok
  let e := twoColours a b
  refine ⟨e u,e v,e w,e p,e q,e r,e s,?_,?_⟩
  · simpa only [e, FanoBlock.admissible, twoColours_edge a b h] using he
  · change FanoBlock.port a (e u) = i.val ∧ (if j.val < 3 then FanoBlock.port a (e v) = j.val else FanoBlock.edge (decide (j.val = 4)) (e (false,false)) (e v) (e w))
    simpa only [e, FanoBlock.observed, twoColours_port a b h, twoColours_edge a b h] using ho

theorem solution {α : Type} [DecidableEq α]
    (a b : α) (hab : b ≠ a) (m : BitVec 6) (i : Fin 3) (j : Fin 5) :
    FanoBlock.realizable a m i j ↔ FanoBlock.table m i j = true :=
  ⟨fanoNecessary a m i j, transferOfPositive a b hab m i j⟩

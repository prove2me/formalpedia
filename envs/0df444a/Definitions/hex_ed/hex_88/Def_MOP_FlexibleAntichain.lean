-- Prove2me | Definitions.hex_ed.hex_88.Def_MOP_FlexibleAntichain
-- name    : MOP_FlexibleAntichain
-- status  : Definition
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T22:36:14.532384+00:00
-- url     : https://prove2.me/theorems/ed88e5fa-98a3-573c-8941-aa2775e89a3e
-- title:
--   Sunflower code built from maximum weight and singleton activities
-- statement:
--   Maximum weight is defined by an upper bound on the number of elements of every word together with its attainment. The new code consists of the original words, all original labels, the new label alone, and each pair of the new label with one original label.
-- source:
--   R. Amzi Jeffs, Morphisms, Minors, and Minimal Obstructions to Convexity of Neural Codes, PhD thesis, University of Washington (2021), https://www.math.cmu.edu/~amzij/pdf/Amzi_Jeffs_Thesis.pdf . Definition 5.8.1, specialized to base codes containing all singleton sets, and the canonical E/min family of Proposition 5.8.4 and Remark 5.8.5. The maximum word weight is dim(Delta(C))+1 for the nonempty codes in the goal.

import Definitions.hex_1c.hex_de.Def_MOP_MinimalSimplicial
import Mathlib.Data.Fin.Embedding

noncomputable section

namespace MindUploadOpen.FlexibleAntichain

open MindUploadOpen.ConvexCodes

def MaxWeight {m : ℕ} (C : Code m) (k : ℕ) : Prop :=
  (∀ c ∈ C, c.card ≤ k) ∧ ∃ c ∈ C, c.card = k

def singletonSunflower {m : ℕ} (C : Code m) : Code (m + 1) :=
  {s | (∃ c ∈ C, s = c.map Fin.castSuccEmb) ∨
    s = (Finset.univ : Finset (Fin m)).map Fin.castSuccEmb ∨
    s = {Fin.last m} ∨
    ∃ i : Fin m, s = {i.castSucc, Fin.last m}}

end MindUploadOpen.FlexibleAntichain



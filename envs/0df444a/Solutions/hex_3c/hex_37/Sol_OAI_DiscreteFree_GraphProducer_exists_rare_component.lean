-- Prove2me | solution 1 for OAI.DiscreteFree.GraphProducer.exists_rare_component
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-10-15T10:59:16.666102+00:00
-- url     : https://prove2.me/submissions/404270f4-b1ac-46cf-a546-319e7a8755d9

-- Generated from openai/math@1581d4c lean/OAI/Analysis/LipschitzFree/GraphSequence.lean:L17-L63
-- (upload_full_project.md Phase 4): solution for node OAI.DiscreteFree.GraphProducer.exists_rare_component. The node keeps its source
-- declaration (inside its namespace, so name resolution is unchanged) next to the proof-only
-- helpers it needs; the top-level `theorem solution` has its type (`type_of%`) and is proved by it.
import Mathlib
import Definitions.hex_3f.hex_71.Def_DiscreteLipschitzFree
import Definitions.hex_22.hex_69.Def_OAI_Analysis_LipschitzFree_PortGraphs
import Definitions.hex_fd.hex_95.Def_OAI_Analysis_LipschitzFree_RenormingModel
import Definitions.hex_c9.hex_7a.Def_OAI_Analysis_LipschitzFree_Model
import Definitions.hex_d0.hex_c3.Def_OAI_Analysis_LipschitzFree_Parameters
import Definitions.hex_98.hex_70.Def_OAI_Analysis_LipschitzFree_BoxLabels
import Definitions.hex_ce.hex_58.Def_OAI_Analysis_LipschitzFree_MetricClosure
import Definitions.hex_33.hex_36.Def_OAI_Analysis_LipschitzFree_MetricBlock
import Definitions.hex_4f.hex_27.Def_OAI_Analysis_LipschitzFree_Attachment
import Definitions.hex_18.hex_5b.Def_OAI_Analysis_LipschitzFree_Words
import Definitions.hex_5f.hex_ce.Def_OAI_Analysis_LipschitzFree_StatePaths
import Definitions.hex_16.hex_d9.Def_OAI_Analysis_LipschitzFree_SignedTests
import Definitions.hex_02.hex_95.Def_OAI_Analysis_LipschitzFree_GraphWalks
import Definitions.hex_0d.hex_6a.Def_OAI_Analysis_LipschitzFree_Evaluation
import Definitions.hex_d4.hex_76.Def_OAI_Analysis_LipschitzFree_Coordinates
import Definitions.hex_78.hex_ae.Def_OAI_Analysis_LipschitzFree_AffineWeights
import Definitions.hex_2b.hex_ac.Def_OAI_Analysis_LipschitzFree_LabelBumps
import Definitions.hex_45.hex_29.Def_OAI_Analysis_LipschitzFree_ScalarTests
import Definitions.hex_fa.hex_71.Def_OAI_Analysis_LipschitzFree_FiniteQuotients
import Definitions.hex_8c.hex_e6.Def_OAI_Analysis_LipschitzFree_GraphGirth
import Definitions.hex_22.hex_e6.Def_OAI_Analysis_LipschitzFree_ColorCounting
import Definitions.hex_5c.hex_78.Def_OAI_Analysis_LipschitzFree_GraphColoring
import Theorems.hex_c3.hex_b7.Thm_OAI_DiscreteFree_GraphProducer_rare_matched_bound

-- ---- from OAI.Analysis.LipschitzFree.GraphColoring ----
namespace OAI

/-!
# Rare matched walks and the fixed all-colorings graph sequence
-/

noncomputable section
open scoped BigOperators ENNReal

noncomputable section
namespace DiscreteFree.GraphProducer
open scoped Classical
variable (A : Type*) [Fintype A] [DecidableEq A]
    (C S : Type*) [Fintype C] [Fintype S]

end DiscreteFree.GraphProducer
end

noncomputable section
namespace DiscreteFree.GraphProducer
open scoped Classical
variable (A C : Type*) [Fintype A] [DecidableEq A] [Fintype C]

variable {S : Type*}

omit [Fintype C] in

theorem sequence_matched (compatible : Vertex A C → S → Prop) (trans : S → S → Prop)
    (N : ℕ) (z : (Cayley A N → C) × Cayley A N) (j : S) (w : List (A × Bool)) :
    (sequenceGraph A C).Matched compatible trans (intoSequence A C N z) j w ↔
      (allColoringsGraph A C N).Matched (fun z => compatible (intoSequence A C N z)) trans z j w := by
  induction w generalizing z j with
  | nil => rfl
  | cons e w ih =>
    simp only [PortGraph.Matched, sequence_move, ih]

omit [Fintype C] in
theorem sequence_good (compatible : Vertex A C → S → Prop) (trans : S → S → Prop)
    (n N : ℕ) (z : (Cayley A N → C) × Cayley A N) :
    (sequenceGraph A C).Good compatible trans n (intoSequence A C N z) ↔
      (allColoringsGraph A C N).Good (fun z => compatible (intoSequence A C N z)) trans n z := by
  simp only [PortGraph.Good, sequence_matched]
  rfl

end DiscreteFree.GraphProducer
end

end

end OAI

-- ---- from OAI.Analysis.LipschitzFree.GraphSequence ----
namespace OAI

/-!
# Good-vertex density in the all-colorings sequence
-/

noncomputable section
open scoped BigOperators ENNReal

noncomputable section
namespace DiscreteFree.GraphProducer
open scoped Classical
variable (A C S : Type*) [Fintype A] [DecidableEq A] [Fintype C] [Nonempty C] [Fintype S]

theorem exists_rare_component (Q H V : ℕ) (hQpos : 0 < Q) (hHpos : 0 < H)
    (hDpos : 0 < Nat.card (A × Bool))
    (hk : 2 * Nat.card (A × Bool) * Q * H < Nat.card C)
    (compatible : Vertex A C → S → Prop) (trans : S → S → Prop) (P : S → Finset C)
    (hP : ∀ j, (P j).card ≤ H)
    (hcolor : ∀ z j, compatible z j → sequenceColor A C z ∈ P j)
    (hQ : ∀ j, Fintype.card {k : S // trans j k} ≤ Q) :
    ∃ n : ℕ, 2 ≤ n ∧
      20 * V * Nat.card {z : (Cayley A n → C) × Cayley A n //
        ¬ (sequenceGraph A C).Good compatible trans n (intoSequence A C n z)} <
      Nat.card ((Cayley A n → C) × Cayley A n) := by
  let d := Nat.card (A × Bool)
  let k := Nat.card C
  let s := Nat.card S
  let q := d*Q*H
  have hq : 0 < q := Nat.mul_pos (Nat.mul_pos hDpos hQpos) hHpos
  have hk' : 2*q < k := by simpa only [q, d, k, Nat.mul_assoc] using hk
  have hkp : 0 < k := lt_trans (by omega) hk'
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (20*V*s*H) (by norm_num : 1 < (2 : ℕ))
  let n := m+2
  have hn : 20*V*s*H < 2^n := hm.trans_le (Nat.pow_le_pow_right (by omega) (by dsimp [n]; omega))
  have hcoeff : 20*V*(d^n*(s*Q^n)*H^(n+1)) < k^(n+1) := by
    calc
      _ = (20*V*s*H) * q^n := by dsimp [q]; simp only [mul_pow, pow_succ]; ring
      _ < 2^n * q^n := Nat.mul_lt_mul_of_pos_right hn (pow_pos hq n)
      _ = (2*q)^n := (mul_pow ..).symm
      _ ≤ k^n := Nat.pow_le_pow_left hk'.le n
      _ ≤ k^(n+1) := Nat.pow_le_pow_right hkp (Nat.le_succ _)
  have hcount := rare_matched_bound A C S n n Q H le_rfl
    (fun z => compatible (intoSequence A C n z)) trans P hP
    (fun z j hj => hcolor _ _ hj) hQ
  have heq : {z : (Cayley A n → C) × Cayley A n //
      ¬ (allColoringsGraph A C n).Good (fun z => compatible (intoSequence A C n z)) trans n z} =
      {z : (Cayley A n → C) × Cayley A n //
      ¬ (sequenceGraph A C).Good compatible trans n (intoSequence A C n z)} := by
    congr 1
    funext z
    exact propext (not_congr (sequence_good A C compatible trans n n z).symm)
  rw [heq] at hcount
  change _ * k^(n+1) ≤ d^n*(s*Q^n)*H^(n+1)*_ at hcount
  have hroot : 0 < Nat.card ((Cayley A n → C) × Cayley A n) := Nat.card_pos
  refine ⟨n, by dsimp [n]; omega, ?_⟩
  by_contra h
  have hh := Nat.mul_le_mul_right (k^(n+1)) (Nat.le_of_not_gt h)
  have hc := Nat.mul_le_mul_left (20*V) hcount
  have hf := Nat.mul_lt_mul_of_pos_right hcoeff hroot
  nlinarith

end DiscreteFree.GraphProducer
end

end

end OAI

-- ---- platform node ----
open OAI OAI.DiscreteFree OAI.DiscreteFree.GraphProducer
open scoped BigOperators ENNReal
open scoped Classical


theorem solution : type_of% @_root_.OAI.DiscreteFree.GraphProducer.exists_rare_component := @_root_.OAI.DiscreteFree.GraphProducer.exists_rare_component

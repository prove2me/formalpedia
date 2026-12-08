-- Prove2me | Definitions.hex_f2.hex_d2.Def_Prove2MeMulticolorSteinerSails
-- name    : Prove2MeMulticolorSteinerSails
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T06:16:06.653759+00:00
-- url     : https://prove2.me/theorems/f2d22768-47ae-5183-b034-2ff5b3be3c15
-- title:
--   Dense monochromatic sails in almost every multicolored Steiner triple system — definitions
-- statement:
--   A linear triple system has three-vertex blocks and allows a pair in at most one block. A Steiner system covers every pair. A sail is counted once by its center and transversal block. Each vertex of the transversal joins the center through its unique same-colored spoke, and all vertices lie in the chosen subset. Finite cardinality ratios give the uniform labeled probability.
-- source:
--   Granath–Gyárfás–Hardee–Watson–Wu, multicolor sail question, https://users.renyi.hu/~gyarfas/Cikkek/182_jcd1.pdf

import Mathlib

namespace Prove2MeMulticolorSteinerSails

abbrev System (n : ℕ) := Finset (Finset (Fin n))
abbrev Block {n : ℕ} (F : System n) := {B : Finset (Fin n) // B ∈ F}

def Linear {n : ℕ} (F : System n) : Prop :=
  (∀ B ∈ F, B.card=3) ∧ ∀ B ∈ F, ∀ D ∈ F, B ≠ D → (B ∩ D).card ≤ 1

def Steiner {n : ℕ} (F : System n) : Prop :=
  Linear F ∧ ∀ x y : Fin n, x ≠ y → ∃ B ∈ F, x ∈ B ∧ y ∈ B

def Sail {n t : ℕ} {F : System n} (color : Block F → Fin t)
    (W : Finset (Fin n)) (p : Fin n) (D : Block F) : Prop :=
  p ∈ W ∧ p ∉ D.val ∧ D.val ⊆ W ∧
  ∀ x ∈ D.val, ∃ B : Block F,
    p ∈ B.val ∧ x ∈ B.val ∧ B.val ⊆ W ∧ color B=color D

noncomputable def sailCount {n t : ℕ} {F : System n} (color : Block F → Fin t)
    (W : Finset (Fin n)) : ℕ :=
  Set.ncard {z : Fin n × Block F | Sail color W z.1 z.2}

def HasDensity {n t : ℕ} (F : System n) (δ c : ℝ) : Prop :=
  ∀ color : Block F → Fin t, ∀ W : Finset (Fin n),
    δ*n ≤ (W.card : ℝ) → c*(n : ℝ)^3 ≤ (sailCount color W : ℝ)

noncomputable def goodFraction (n t : ℕ) (δ c : ℝ) : ℝ :=
  (Set.ncard {F : System n | Steiner F ∧ HasDensity (t := t) F δ c} : ℝ) /
    (Set.ncard {F : System n | Steiner F} : ℝ)

end Prove2MeMulticolorSteinerSails



-- Prove2me | Definitions.hex_dd.hex_20.Def_MetricTSPSublinear_alg91be
-- name    : MetricTSPSublinear_alg91be
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T12:43:37.373017+00:00
-- url     : https://prove2.me/theorems/dd208d2a-1470-4635-89bf-63d8d8b3e5d5
-- title:
--   Analysis objects for the algorithm of Lemma 9.1 (explicit edge code)
-- statement:
--   Supplementary definitions for the analysis of the algorithm of Lemma 9.1 (untimed), on top of `MetricTSPSublinear_alg91e`.
--
--   1. The fragment relation and fragments of a rooted forest (`MTSPFR.FragRel`, `MTSPFR.frag`): two non-split vertices are related when one is the parent of the other, and a fragment is an equivalence class of this relation.
--   2. The algorithm-side quantities of the contracted cells: the local weights $A_P$ and their total $A$, the target value $L=\sum_{\text{regular }P}K_P+\sum_{\text{contracted }P}(A_P-\tau_P)$ (`Lpap`) and its variant with $2\tau_P$ (`Lobj`), the accuracy event of the two estimators (`EstOK`), and the good-base-sample event (`BaseGood`: nonempty root sample, short Prim explorations, small candidate degrees and fragments, small filter set).
--   3. Probability helpers on the finite random-choice spaces (`prob_*`, `prob_nested`, Markov), the parameter predicate `Par.Ok`, the error budget `errAlg` of the analysis, the early-exit lemmas of the refinement loop, and the success predicate `Succ` ($0\le\widehat L\le K$ and $D\le\varepsilon M\Rightarrow\widehat L\ge\frac{1+\varepsilon}2\widehat M$).
--
--   These are the objects in terms of which the intermediate theorems of the reduction of Lemma 9.1 are stated.
-- source:
--   Azarmehr–Behnezhad 2026, https://arxiv.org/abs/2611.04283, §5.1, §7, §9.2–9.3 (pp.15, 21–24, 36–42).

import Mathlib
import Definitions.hex_b7.hex_83.Def_MetricTSPSublinear_alg91e

/-! Additional definitions for the analysis of Lemma 9.1 (fragment relation, success events, error budget).
E variant of `Def_MetricTSPSublinear_alg91b` over `Def_MetricTSPSublinear_alg91e` (namespaces suffixed by `E`). -/

section
namespace MTSPFRE
open Finset
noncomputable section
open Classical
variable {n : ℕ}

def FragRel (par : Fin n → Fin n) (F : Finset (Fin n)) (a b : Fin n) : Prop :=
  a ∉ F ∧ b ∉ F ∧ par a = b

def frag (par : Fin n → Fin n) (F : Finset (Fin n)) (u : Fin n) : Finset (Fin n) :=
  univ.filter (fun w => Relation.EqvGen (FragRel par F) u w)


end
end MTSPFRE
end

section ASM28
-- from Solutions.S9v2.Spec2

open scoped Classical
set_option linter.unusedSectionVars false

namespace MTSPS9E
open SimpleGraph TreeCoverLB MetricTSPSublinear Finset

instance instNeZeroPow2 (m : ℕ) : NeZero (2 ^ m) := ⟨by positivity⟩

namespace ACells
variable {n : ℕ} {Co : ACore n} (Δ : ACells Co) (d : Fin n → Fin n → ℝ) (St : Stage n)

noncomputable def AP (t : Δ.FIdx d St → Fin n → ℝ) (P : Δ.Idx) : ℝ :=
  ∑ j ∈ univ.filter (fun j => Δ.fcell d St j = P), St.aF (t j)

noncomputable def Atot (t : Δ.FIdx d St → Fin n → ℝ) : ℝ :=
  ∑ P ∈ univ.filter (fun P => Δ.Contracted d St P), Δ.AP d St t P

end ACells

namespace Impl
variable {P : Par} {n : ℕ} {d : Fin n → Fin n → ℝ} (im : Impl P d)

noncomputable def A (St : Stage n) (ωc : ΩC P n) : ℝ := (im.cells St ωc).Atot d St (im.short St ωc)

noncomputable def Lpap (St : Stage n) (ωc : ΩC P n) : ℝ := im.Lreg St ωc + im.A St ωc - im.tau St ωc

noncomputable def Lobj (St : Stage n) (ωc : ΩC P n) : ℝ := im.Lreg St ωc + im.A St ωc - 2 * im.tau St ωc

end Impl

section Output
variable (P : Par) {n : ℕ} (d : Fin n → Fin n → ℝ) (Mhat : ℝ) (im : Impl P d)

def EstOK (St : Stage n) (ωc : ΩC P n) (ωe : ΩE P n) : Prop :=
  |AhatAlg P d Mhat im St ωc ωe.1 - im.A St ωc| ≤ P.ε * Mhat ∧
    im.tau St ωc / 2 - P.ε * Mhat ≤ tauHat P d Mhat im St ωc ωe.2 ∧ tauHat P d Mhat im St ωc ωe.2 ≤ im.tau St ωc

end Output

def BaseGood (P : Par) {n : ℕ} (d : Fin n → Fin n → ℝ) (ωb : ΩB P n) : Prop :=
  let S0 : Finset (Fin n) := ptsOf ωb.1
  let S1 : Finset (Fin n) := ptsOf ωb.2.1
  let R := Sroot d S0 S1
  let Ssp : Finset (Fin n) := ptsOf ωb.2.2
  let L : ℝ := npow n P.a0 * 16 * lg n
  R.Nonempty ∧
  ((R ∪ Ssp).card : ℝ) ≤ 16 * (n : ℝ) / L * (16 * lg n) ^ 2 ∧
  ∑ v, dS d R v ≤ 2 * L * DoublingMST.mstWeight d ∧
  (∀ v, ((RootedKruskalE.primPath d R v).length : ℝ) ≤ L) ∧
  (∀ u, u ∉ MTSPFRE.Fsplit (parR d R) R Ssp →
    ((MTSPFRE.frag (parR d R) (MTSPFRE.Fsplit (parR d R) R Ssp) u).card : ℝ) ≤ L) ∧
  (∀ v, v ∉ R → ((univ.filter (fun u => IsCand d S0 v u)).card : ℝ) ≤ npow n (2 * P.a0))

end MTSPS9E

end ASM28


section ASM29
-- from Solutions.S9v2.Base

open scoped Classical
set_option linter.unusedSectionVars false

namespace MTSPS9E
open SimpleGraph TreeCoverLB MetricTSPSublinear Finset

section Prob
variable {A B : Type*} [Fintype A] [Fintype B]

lemma prob_nonneg (E : A → Prop) : 0 ≤ prob E := by unfold prob; positivity

lemma prob_mono {E F : A → Prop} (h : ∀ x, E x → F x) : prob E ≤ prob F := by
  unfold prob
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card (fun x hx => by
    simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, h x hx.2⟩)

lemma prob_or_le (E F : A → Prop) : prob (fun x => E x ∨ F x) ≤ prob E + prob F := by
  unfold prob
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast (Finset.card_le_card (fun x hx => by
    simp only [Finset.mem_filter, Finset.mem_union] at hx ⊢
    rcases hx.2 with h | h
    · exact Or.inl ⟨hx.1, h⟩
    · exact Or.inr ⟨hx.1, h⟩)).trans (Finset.card_union_le _ _)

lemma prob_false : prob (fun _ : A => False) = 0 := by simp [prob]

lemma prob_eq_sum (E : A → Prop) : prob E = (∑ x, if E x then (1 : ℝ) else 0) / Fintype.card A := by
  unfold prob
  congr 1
  rw [Finset.card_filter]; push_cast; rfl

lemma prob_not [Nonempty A] (E : A → Prop) : prob (fun x => ¬ E x) = 1 - prob E := by
  have hc : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  rw [prob_eq_sum, prob_eq_sum, eq_sub_iff_add_eq, ← add_div, ← Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ)) (fun x _ => by split_ifs <;> simp_all)]
  simp [hc.ne']

lemma prob_prod (E : A × B → Prop) :
    prob E = (∑ a, prob (fun b => E (a, b))) / Fintype.card A := by
  rw [prob_eq_sum, Fintype.card_prod, Fintype.sum_prod_type]
  simp only [prob_eq_sum]
  rw [← Finset.sum_div]
  push_cast
  rw [div_div, mul_comm]

lemma avg_le_of_le [Nonempty A] {f : A → ℝ} {p : ℝ} (h : ∀ a, f a ≤ p) : (∑ a, f a) / Fintype.card A ≤ p := by
  have hc : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  rw [div_le_iff₀ hc]
  calc ∑ a, f a ≤ ∑ _a : A, p := Finset.sum_le_sum fun a _ => h a
    _ = p * Fintype.card A := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

lemma prob_level [Nonempty A] (G : A × B → Prop) (Bad : A → Prop) (p q : ℝ) (hq : 0 ≤ q)
    (hp : prob Bad ≤ p) (hG : ∀ a, ¬ Bad a → 1 - q ≤ prob (fun b => G (a, b))) :
    1 - p - q ≤ prob G := by
  rw [prob_prod]
  have key : ∀ a, 1 - q - (if Bad a then (1 : ℝ) else 0) ≤ prob (fun b => G (a, b)) := by
    intro a
    by_cases h : Bad a
    · rw [if_pos h]; linarith [prob_nonneg (fun b => G (a, b))]
    · rw [if_neg h]; linarith [hG a h]
  have hc : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have h1 : (∑ a, (1 - q - (if Bad a then (1 : ℝ) else 0))) / Fintype.card A = 1 - q - prob Bad := by
    rw [prob_eq_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sub_div]
    field_simp
  have h2 : (∑ a, (1 - q - (if Bad a then (1 : ℝ) else 0))) / Fintype.card A ≤
      (∑ a, prob (fun b => G (a, b))) / Fintype.card A :=
    div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ => key a) hc.le
  linarith

theorem prob_nested {C : Type*} [Fintype C] [Nonempty A] [Nonempty B] [Nonempty C]
    (Good : A × B × C → Prop) (Ba : A → Prop) (Bb : A → B → Prop) (Bc : A → B → C → Prop)
    (pa pb pc : ℝ) (hpb : 0 ≤ pb) (hpc : 0 ≤ pc)
    (ha : prob Ba ≤ pa) (hb : ∀ a, ¬ Ba a → prob (Bb a) ≤ pb)
    (hc : ∀ a b, ¬ Ba a → ¬ Bb a b → prob (Bc a b) ≤ pc)
    (hG : ∀ a b c, ¬ Ba a → ¬ Bb a b → ¬ Bc a b c → Good (a, b, c)) :
    1 - pa - pb - pc ≤ prob Good := by
  have := prob_level Good Ba pa (pb + pc) (by linarith) ha ?_
  · linarith
  intro a hBa
  have h2 := prob_level (fun x : B × C => Good (a, x)) (Bb a) pb pc hpc (hb a hBa) ?_
  · linarith
  intro b hBb
  have h3 : prob (fun c => ¬ Bc a b c) ≤ prob (fun c => Good (a, (b, c))) :=
    prob_mono fun c hc' => hG a b c hBa hBb hc'
  rw [prob_not] at h3
  linarith [hc a b hBa hBb]

theorem markov48 [Nonempty A] (Y : A → ℝ) (hY : ∀ x, 0 ≤ Y x) (b : ℝ) (hb : 0 ≤ b)
    (havg : MTSPS8E.avg Y ≤ b / 48) : prob (fun x => b < 4 * Y x) ≤ 1 / 12 := by
  set E := univ.filter (fun x => b < 4 * Y x) with hE
  have hc : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  unfold MTSPS8E.avg at havg
  rw [div_le_iff₀ hc] at havg
  rcases E.eq_empty_or_nonempty with h0 | hne
  · unfold prob; rw [← hE, h0]; simp
  have hsub : ∑ x ∈ E, Y x ≤ ∑ x, Y x :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun x _ _ => hY x)
  have hlow : (E.card : ℝ) * (b / 4) < ∑ x ∈ E, Y x := by
    have : ∑ x ∈ E, b / 4 < ∑ x ∈ E, Y x :=
      Finset.sum_lt_sum_of_nonempty hne fun x hx => by
        have := (Finset.mem_filter.mp hx).2; linarith
    simpa [Finset.sum_const, nsmul_eq_mul] using this
  have hbpos : 0 < b := by
    rcases hb.lt_or_eq with h | h
    · exact h
    · subst h; nlinarith
  unfold prob
  rw [← hE, div_le_iff₀ hc]
  nlinarith

end Prob

structure Par.Ok (c : ℝ) (P : Par) : Prop where
  hc : 0 < c
  hε : 0 < P.ε
  hε7 : P.ε ≤ 1 / 10 ^ 7
  hcε : c * P.ε ≤ 1 / 10
  hQ : P.Q = 400
  hlam : P.lam = 400
  hstd : ∃ a, 0 < a ∧ a ≤ amax P.ε ∧ P = Par.std P.ε a

noncomputable def errAlg (P : Par) {n : ℕ} (d : Fin n → Fin n → ℝ) (Mhat : ℝ) : ℝ :=
  let M := DoublingMST.mstWeight d
  let D := M - cutLP d univ
  107 * D + 18 * (P.ε * Mhat) + P.Q * 13 * (6 * D + P.ε * Mhat) + 2 * M / P.Q + M / P.lam + P.ε * Mhat

section Glue
variable {n : ℕ} {d : Fin n → Fin n → ℝ}

theorem loop_early (P : Par) (Mhat : ℝ) :
    ∀ (f : ℕ) (S : Finset (Fin n)) (k : ℕ) (v : ℝ), loop P d Mhat f S k = .early v →
      (1 + P.ε) / 2 * Mhat < v ∧ ∃ S' : Finset (Fin n), v = cutLP d S' := by
  intro f
  induction f with
  | zero => intro S k v h; simp [loop] at h
  | succ f ih =>
    intro S k v h
    simp only [loop] at h
    split_ifs at h with h1 h2
    · cases h; exact ⟨h1, S, rfl⟩
    · exact ih _ _ _ h

theorem outcome_early (P : Par) (Mhat : ℝ) (ωb : ΩB P n) (v : ℝ) (h : outcome P d Mhat ωb = .early v) :
    (1 + P.ε) / 2 * Mhat < v ∧ ∃ S' : Finset (Fin n), v = cutLP d S' := by
  simp only [outcome] at h
  split_ifs at h with hR
  generalize hl : loop P d Mhat P.fuel _ 0 = l at h
  cases l with
  | early w => cases h; exact loop_early P Mhat _ _ _ _ hl
  | fin S N k => cases h
  | fail => cases h

def Succ (ε : ℝ) (d : Fin n → Fin n → ℝ) (Mhat L : ℝ) : Prop :=
  0 ≤ L ∧ L ≤ cutLP d univ ∧
    (DoublingMST.mstWeight d - cutLP d univ ≤ ε * DoublingMST.mstWeight d → (1 + ε) / 2 * Mhat ≤ L)

end Glue

end MTSPS9E

end ASM29



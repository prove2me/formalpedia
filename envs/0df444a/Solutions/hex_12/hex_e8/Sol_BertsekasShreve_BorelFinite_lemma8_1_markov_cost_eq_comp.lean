-- Prove2me | solution 1 for BertsekasShreve.BorelFinite.lemma8_1_markov_cost_eq_comp
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T08:19:36.518559+00:00
-- url     : https://prove2.me/submissions/3d8f4140-b3d6-4355-9118-7989f2cad055

import Mathlib
import Definitions.hex_02.hex_1c.Def_BertsekasShreve_BorelFinite_Model
import Definitions.hex_4c.hex_ad.Def_BertsekasShreve_BorelFinite_Policy
import Definitions.hex_e6.hex_f5.Def_BertsekasShreve_BorelFinite_Operators
import Definitions.hex_bd.hex_76.Def_BertsekasShreve_BorelFinite_CondCost
import Theorems.hex_aa.hex_44.Thm_BertsekasShreve_BorelFinite_J_eq_condCost

namespace BertsekasShreve.BorelFinite.L81

open MeasureTheory Set ENNReal
open BertsekasShreve.BorelFinite
open BertsekasShreve.FiniteHorizon (badd)

lemma tE (r : ℝ) : ((r : EReal)).toENNReal = ENNReal.ofReal r := by
  rw [EReal.toENNReal_of_ne_top (EReal.coe_ne_top r), EReal.toReal_coe]

lemma esub_fin {A B : ℝ≥0∞} (hA : A ≠ ⊤) (hB : B ≠ ⊤) :
    (A : EReal) - B = ((A.toReal - B.toReal : ℝ) : EReal) := by
  rw [EReal.coe_sub, EReal.coe_ennreal_toReal hA, EReal.coe_ennreal_toReal hB]

lemma toENNReal_coe_mul_pos {c : ℝ} (hc : 0 < c) (e : EReal) :
    (((c : ℝ) : EReal) * e).toENNReal = ENNReal.ofReal c * e.toENNReal := by
  induction e using EReal.rec with
  | bot => simp [EReal.coe_mul_bot_of_pos hc]
  | top => simp [EReal.coe_mul_top_of_pos hc, hc]
  | coe r =>
    rw [← EReal.coe_mul, tE, tE, ENNReal.ofReal_mul hc.le]

lemma toENNReal_neg_coe_mul_pos {c : ℝ} (hc : 0 < c) (e : EReal) :
    (-(((c : ℝ) : EReal) * e)).toENNReal = ENNReal.ofReal c * (-e).toENNReal := by
  rw [← mul_neg, toENNReal_coe_mul_pos hc]

lemma smul_arith {c : ℝ} (hc : 0 < c) (P N : ℝ≥0∞) :
    (if ENNReal.ofReal c * P = ⊤ then ⊤ else
      ((ENNReal.ofReal c * P : ℝ≥0∞) : EReal) - ((ENNReal.ofReal c * N : ℝ≥0∞) : EReal)) =
    (c : EReal) * (if P = ⊤ then ⊤ else (P : EReal) - N) := by
  rcases eq_or_ne P ⊤ with rfl | hP
  · simp [ENNReal.mul_top (ENNReal.ofReal_pos.2 hc).ne', EReal.coe_mul_top_of_pos hc]
  have hcP : ENNReal.ofReal c * P ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hP
  rw [if_neg hcP, if_neg hP]
  rcases eq_or_ne N ⊤ with rfl | hN
  · rw [ENNReal.mul_top (ENNReal.ofReal_pos.2 hc).ne']
    obtain ⟨a, ha⟩ : ∃ a : NNReal, ENNReal.ofReal c * P = a :=
      ⟨_, (ENNReal.coe_toNNReal hcP).symm⟩
    rw [ha]
    lift P to NNReal using hP
    simp [EReal.coe_mul_bot_of_pos hc]
  · have hcN : ENNReal.ofReal c * N ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hN
    rw [esub_fin hcP hcN, esub_fin hP hN, ← EReal.coe_mul, EReal.coe_eq_coe_iff,
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le]
    ring

lemma extInt_smul {X : Type*} [MeasurableSpace X] (ν : Measure X) {c : ℝ} (hc : 0 < c)
    (f : X → EReal) :
    extInt (fun φ => ∫⁻ x, φ x ∂ν) (fun x => (c : EReal) * f x) =
      (c : EReal) * extInt (fun φ => ∫⁻ x, φ x ∂ν) f := by
  have h1 : ∫⁻ x, BertsekasShreve.BorelFinite.posPart (fun x => (c : EReal) * f x) x ∂ν =
      ENNReal.ofReal c * ∫⁻ x, BertsekasShreve.BorelFinite.posPart f x ∂ν := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_congr fun x => toENNReal_coe_mul_pos hc _
  have h2 : ∫⁻ x, BertsekasShreve.BorelFinite.negPart (fun x => (c : EReal) * f x) x ∂ν =
      ENNReal.ofReal c * ∫⁻ x, BertsekasShreve.BorelFinite.negPart f x ∂ν := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_congr fun x => toENNReal_neg_coe_mul_pos hc _
  unfold extInt; beta_reduce; rw [h1, h2]
  exact smul_arith hc _ _

lemma badd_smul {c : ℝ} (hc : 0 < c) (a b : EReal) :
    badd ((c : EReal) * a) ((c : EReal) * b) = (c : EReal) * badd a b := by
  have hct : ∀ e : EReal, (c : EReal) * e = ⊤ ↔ e = ⊤ := by
    intro e
    induction e using EReal.rec with
    | bot => simp [EReal.coe_mul_bot_of_pos hc]
    | top => simp [EReal.coe_mul_top_of_pos hc]
    | coe r => simp [← EReal.coe_mul]
  unfold badd
  simp only [hct]
  split_ifs with h
  · simp [EReal.coe_mul_top_of_pos hc]
  · push Not at h
    obtain ⟨ha, hb⟩ := h
    induction a using EReal.rec with
    | top => exact absurd rfl ha
    | bot =>
      induction b using EReal.rec with
      | top => exact absurd rfl hb
      | bot => simp [EReal.coe_mul_bot_of_pos hc]
      | coe r => simp [EReal.coe_mul_bot_of_pos hc, ← EReal.coe_mul]
    | coe s =>
      induction b using EReal.rec with
      | top => exact absurd rfl hb
      | bot => simp [EReal.coe_mul_bot_of_pos hc, ← EReal.coe_mul]
      | coe r => rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_add,
          ← EReal.coe_mul]; congr 1; ring

variable {S C W : Type*} [TopologicalSpace S] [MeasurableSpace S]
    [TopologicalSpace C] [MeasurableSpace C] [MeasurableSpace W]

lemma filter_finRange_lt_eq {n K : ℕ} (hKN : K ≤ n) :
    (List.finRange n).filter (fun k : Fin n => (k : ℕ) < K) =
      List.ofFn (fun i : Fin K => Fin.castLE hKN i) := by
  apply List.Pairwise.eq_of_mem_iff (r := (· < ·))
  · exact (List.pairwise_lt_finRange n).filter _
  · exact List.pairwise_ofFn.2 (fun i j hij => Fin.lt_def.2 (Fin.lt_def.1 hij))
  · intro a
    simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, List.mem_ofFn]
    constructor
    · intro ha; exact ⟨⟨a, ha⟩, Fin.ext rfl⟩
    · rintro ⟨i, rfl⟩; simp

lemma TmuComp_eq (M : Model S C W) (ν : Fin M.N → UCS M) (K : ℕ) (hKN : K ≤ M.N) (J : S → EReal) :
    TmuComp M ν K J = (List.ofFn (fun i : Fin K => Fin.castLE hKN i)).foldr
      (fun k J' => Tmu M (ν k) J') J := by
  unfold TmuComp; rw [filter_finRange_lt_eq hKN]


lemma kernel_eq (M : Model S C W) (π : Policy M) {n : ℕ} (hn : n < M.N) (h : Hist S C n) :
    π.kernel n h = (π.μ ⟨n, hn⟩).toFun h := by
  simp only [Policy.kernel, dif_pos hn]

/-- The Markov kernels extended to all stages. -/
noncomputable def nuE (M : Model S C W) (ν : Fin M.N → UCS M) (k : ℕ) : UCS M :=
  if h : k < M.N then ν ⟨k, h⟩ else ν ⟨0, M.N_pos⟩

/-- `T_{μ_n} ⋯ T_{μ_{n+j-1}} (J₀)`. -/
noncomputable def Comp (M : Model S C W) (ν : Fin M.N → UCS M) (n j : ℕ) : S → EReal :=
  (List.ofFn (fun i : Fin j => nuE M ν (n + i))).foldr (fun μ J' => Tmu M μ J') (J0 S)

lemma Comp_succ (M : Model S C W) (ν : Fin M.N → UCS M) (n j : ℕ) :
    Comp M ν n (j + 1) = Tmu M (nuE M ν n) (Comp M ν (n + 1) j) := by
  simp only [Comp, List.ofFn_succ, List.foldr_cons, Fin.val_zero, add_zero, Fin.val_succ]
  congr 2
  apply List.ofFn_inj.2
  funext i; congr 1; omega

lemma condCost_markov (M : Model S C W) (π : Policy M) (ν : Fin M.N → UCS M)
    (hπ : π.IsMarkovWith ν) : ∀ j n (h : Hist S C n), n + j ≤ M.N →
      condCost M π j n h = ((M.α ^ n : ℝ) : EReal) * Comp M ν n j h.2
  | 0, n, h, _ => by simp [condCost, Comp, J0]
  | j + 1, n, h, hnj => by
    have hn : n < M.N := by omega
    have hpos : ∀ m : ℕ, 0 < M.α ^ m := fun m => pow_pos M.α_pos m
    have e1 : ∀ u : C, extInt (fun φ => ∫⁻ y, φ y ∂(M.t (h.2, u)))
        (fun y => condCost M π j (n + 1)
          ((Fin.snoc (α := fun _ => S × C) h.1 (h.2, u), y) : Hist S C (n + 1))) =
        ((M.α ^ (n + 1) : ℝ) : EReal) *
          extInt (fun φ => ∫⁻ y, φ y ∂(M.t (h.2, u))) (Comp M ν (n + 1) j) := by
      intro u
      rw [← extInt_smul _ (hpos (n + 1))]
      congr 1; funext y
      exact condCost_markov M π ν hπ j (n + 1) _ (by omega)
    have e2 : ∀ u : C, badd (((M.α ^ n : ℝ) : EReal) * M.g (h.2, u))
        (((M.α ^ (n + 1) : ℝ) : EReal) *
          extInt (fun φ => ∫⁻ y, φ y ∂(M.t (h.2, u))) (Comp M ν (n + 1) j)) =
        ((M.α ^ n : ℝ) : EReal) * H M (Comp M ν (n + 1) j) (h.2, u) := by
      intro u
      rw [pow_succ, EReal.coe_mul, mul_assoc, badd_smul (hpos n)]
      rfl
    have e3 : condCost M π (j + 1) n h = extInt (fun φ => ∫⁻ u, φ u ∂(π.kernel n h))
        (fun u => ((M.α ^ n : ℝ) : EReal) * H M (Comp M ν (n + 1) j) (h.2, u)) := by
      show extInt _ (fun u => badd _ _) = _
      congr 1; funext u
      rw [e1 u, e2 u]
    rw [e3, extInt_smul _ (hpos n), Comp_succ]
    congr 1
    have hk : π.kernel n h = (nuE M ν n).1.toFun h.2 := by
      rw [kernel_eq M π hn, hπ ⟨n, hn⟩ h, nuE, dif_pos hn]
    rw [hk]
    rfl

end BertsekasShreve.BorelFinite.L81

open BertsekasShreve.BorelFinite BertsekasShreve.BorelFinite.L81

theorem solution {S C W : Type*}
    [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S] [BertsekasShreve.AnalyticSelection.IsBorelSpace S] [Nonempty S]
    [TopologicalSpace C] [MeasurableSpace C] [BorelSpace C] [BertsekasShreve.AnalyticSelection.IsBorelSpace C] [Nonempty C]
    [TopologicalSpace W] [MeasurableSpace W] [BorelSpace W] [BertsekasShreve.AnalyticSelection.IsBorelSpace W] [Nonempty W]
    (M : Model S C W)
    (hF : FPlus M ∨ FMinus M) (π : Policy M) (ν : Fin M.N → UCS M) (hπ : π.IsMarkovWith ν)
    (K : ℕ) (hK1 : 1 ≤ K) (hKN : K ≤ M.N) :
    J M K π = TmuComp M ν K (J0 S) := by
  funext x
  rw [J_eq_condCost M hF π K hKN x]
  refine (condCost_markov M π ν hπ K 0 ((Fin.elim0, x) : Hist S C 0) (by omega)).trans ?_
  rw [TmuComp_eq M ν K hKN]
  simp only [pow_zero, EReal.coe_one, one_mul, Comp, zero_add]
  have e : (List.ofFn fun i : Fin K => nuE M ν i) =
      (List.ofFn fun i : Fin K => Fin.castLE hKN i).map ν := by
    rw [List.map_ofFn]
    apply List.ofFn_inj.2
    funext i
    simp [nuE, Fin.castLE, show (i : ℕ) < M.N by omega]
  rw [e, List.foldr_map]

-- Prove2me | Definitions.hex_bc.hex_8f.Def_SubsetSumPartialMatch_SubsetSum_TOPLib_F
-- name    : SubsetSumPartialMatch_SubsetSum_TOPLib_F
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T00:25:16.420937+00:00
-- url     : https://prove2.me/theorems/bc8fed09-56e3-4f88-b35f-b2249af94f3b
-- title:
--   Whole program of Theorem 2.2: composition of all phases
-- statement:
--   Library part F for the composition of Theorem 2.2.
--
--   It composes the prologue, all virtual-machine phases and the epilogue into one program `Wprog PRE ATT`, and it proves `spec_W`: the output is one of the following.
--
--   1. The preprocessing output, if it is not the continuation word.
--   2. *No solution*, if every attempt failed.
--   3. The output of an attempt that did not fail.
--
--   The cost is bounded by an explicit sum of the phase costs.
--
--   **Formalization Note** All statements are proved.
-- source:
--   Infrastructure for the proof of Theorem 2.2 (pp. 10-15) of the mission source paper; RAM model of Def_SubsetSumPartialMatch_SubsetSum_RAM

import Mathlib
import Definitions.hex_30.hex_b9.Def_SubsetSumPartialMatch_SubsetSum_TOPLib_E

namespace SubsetSumPartialMatch.SubsetSum
namespace TOP

def VTa (K : ℕ) (low : ℕ → ℤ) (ω : ℕ → Bool) (B : Block) (P Q : Sk → Prop) (C : ℝ) : Prop :=
  VTc K low ω B P (fun _ s' => Q s') (fun _ => C)

section VTa
variable {K : ℕ} {low : ℕ → ℤ} {ω : ℕ → Bool}

theorem VTa_seq {B₁ B₂ : Block} {P Q R : Sk → Prop} {C₁ C₂ : ℝ}
    (h₁ : VTa K low ω B₁ P Q C₁) (h₂ : VTa K low ω B₂ Q R C₂) :
    VTa K low ω (B₁.seq B₂) P R (C₁ + C₂) :=
  (VTc_seq h₁ h₂ (fun _ _ _ h => h) (fun _ => C₁ + C₂) (fun _ _ _ _ => le_rfl)).conseq
    (fun _ h => h) (fun _ _ _ ⟨_, _, h⟩ => h) (fun _ _ => le_rfl)

theorem VTa_of_VT {B : Block} {P : St → Prop} {Q : St → St → Prop} {C : ℝ}
    (h : VT K low ω B P Q (fun _ => C)) (P' Q' : Sk → Prop)
    (hP : ∀ s, P' s → P s.1) (hQ : ∀ s s', P' s → Q s.1 s'.1 → s'.2 = s.2 → Q' s') :
    VTa K low ω B P' Q' C :=
  (VTc_of_VT h).conseq hP (fun s s' hp ⟨h1, h2⟩ => hQ s s' hp h1 h2) (fun _ _ => le_rfl)

theorem VTa_exists {α : Type} {B : Block} {P : α → Sk → Prop} {Q : Sk → Prop} {C : ℝ}
    (h : ∀ a, VTa K low ω B (P a) Q C) : VTa K low ω B (fun s => ∃ a, P a s) Q C := by
  intro Pr b hP c hpc ⟨hc, a, ha⟩
  exact h a Pr b hP c hpc ⟨hc, ha⟩

theorem VTa_prop {q : Prop} {B : Block} {P Q : Sk → Prop} {C : ℝ}
    (h : q → VTa K low ω B P Q C) : VTa K low ω B (fun s => q ∧ P s) Q C := by
  intro Pr b hP c hpc ⟨hc, hq, hp⟩
  exact h hq Pr b hP c hpc ⟨hc, hp⟩

theorem VTa.mono {B : Block} {P P' Q Q' : Sk → Prop} {C C' : ℝ} (h : VTa K low ω B P Q C)
    (hP : ∀ s, P' s → P s) (hQ : ∀ s, Q s → Q' s) (hC : C ≤ C') : VTa K low ω B P' Q' C' :=
  VTc.conseq h hP (fun _ _ _ h => hQ _ h) (fun _ _ => hC)

end VTa

def F5 (σ : St) : Prop := ∀ i, σ 5 i = if i = 0 then 1 else 0

theorem outputOf_F5 {σ : St} (h : F5 σ) : outputOf ⟨0, σ 5, 0, 0⟩ = [0] := by
  unfold outputOf; dsimp only; rw [h 0]; simp [h 1]

def G0 (L : ℕ) (s : Sk) : Prop :=
  s.1 1 10 = L ∧ s.1 1 44 = 0 ∧ (∀ t, t ≠ 1 → ∀ i, s.1 t i = 0) ∧ s.2 = 0
def G1 (L : ℕ) (s : Sk) : Prop := Kregs L s.1 ∧ s.1 2 0 = L ∧ s.1 5 0 = 1 ∧
  (∀ t i, t ≠ 1 → ¬ (t = 2 ∧ i = 0) → ¬ (t = 5 ∧ i = 0) → s.1 t i = 0) ∧ s.2 = 0
def G2 (inp : List ℤ) (s : Sk) : Prop := Kregs inp.length s.1 ∧ (∀ i, s.1 2 i = initMem inp i) ∧
  F5 s.1 ∧ (∀ t i, t ≠ 1 → t ≠ 2 → t ≠ 5 → s.1 t i = 0) ∧ s.2 = 0
def G3 (inp outP : List ℤ) (s : Sk) : Prop := Kregs inp.length s.1 ∧
  (∀ i, s.1 2 i = initMem inp i) ∧ outputOf ⟨0, s.1 3, 0, 0⟩ = outP ∧ F5 s.1 ∧
  (∀ t i, t ≠ 1 → t ≠ 2 → t ≠ 3 → t ≠ 5 → s.1 t i = 0) ∧ s.2 = 0
def RR (inp outP : List ℤ) (u' B' M' t0 : ℕ) (σ : St) : Prop :=
  σ 1 16 = u' ∧ σ 1 17 = B' ∧ σ 1 18 = M' ∧ σ 1 42 = 2 * (u' : ℤ) ∧ σ 1 20 = t0 ∧
  (∀ i, σ 2 i = initMem inp i) ∧ outputOf ⟨0, σ 3, 0, 0⟩ = outP ∧ F5 σ ∧
  (∀ t i, t ≠ 1 → t ≠ 2 → t ≠ 3 → t ≠ 4 → t ≠ 5 → σ t i = 0)
def G4 (inp outP : List ℤ) (u' B' M' t0 : ℕ) (s : Sk) : Prop := Kregs inp.length s.1 ∧
  RR inp outP u' B' M' t0 s.1 ∧ s.1 1 19 = ((2 * u' * M' : ℕ) : ℤ) ∧ (∀ i, s.1 4 i = 0) ∧ s.2 = 0
def G5 (inp outP : List ℤ) (ω : ℕ → Bool) (u' B' M' t0 : ℕ) (s : Sk) : Prop :=
  Kregs inp.length s.1 ∧ RR inp outP u' B' M' t0 s.1 ∧
  (∀ i, s.1 4 i = if i < 2 * u' * M' then bitv (ω i) else 0) ∧ s.2 = 2 * u' * M'
def Outcome (outP : List ℤ) (oA : ℕ → List ℤ) (M' t0 : ℕ) (X : List ℤ) : Prop :=
  (t0 = 3 ∧ X = outP) ∨ (t0 = 5 ∧ X = [0] ∧ ∀ j < M', oA j = [0]) ∨
    (∃ j < M', X = oA j ∧ oA j ≠ [0])
def G6c (L V Lx : ℕ) (outP : List ℤ) (oA : ℕ → List ℤ) (u' M' t0 : ℕ) (p : ℕ × List ℤ)
    (s : Sk) : Prop :=
  (1 < p.1 ∧ p.1 ≠ 6 ∧ p.1 ≤ M' + 7 ∧ p.2 ≠ [] ∧ Outcome outP oA M' t0 p.2 ∧
    p.2.length ≤ Lx ∧ p.2.length + M' + 27 ≤ V ∧ ∀ x ∈ p.2, x.natAbs ≤ V) ∧
  (Kregs L s.1 ∧ s.1 1 20 = p.1 ∧ outputOf ⟨0, s.1 p.1, 0, 0⟩ = p.2 ∧ (∀ i, s.1 6 i = 0) ∧
    s.2 = 2 * u' * M')
def G7 (L V Lx : ℕ) (outP : List ℤ) (oA : ℕ → List ℤ) (u' M' t0 : ℕ) (s : Sk) : Prop :=
  Kregs L s.1 ∧ s.2 = 2 * u' * M' ∧ ∃ X : List ℤ, X ≠ [] ∧ Outcome outP oA M' t0 X ∧
    X.length ≤ Lx ∧ X.length + M' + 27 ≤ V ∧ (∀ x ∈ X, x.natAbs ≤ V) ∧
    s.1 1 47 = ((X.length - 9 : ℕ) : ℤ) ∧ s.1 6 0 = X.length ∧
    (∀ i (hi : i < X.length), s.1 6 (i + 1) = X[i]) ∧ (∀ i, X.length < i → s.1 6 i = 0)

section Stages
variable {K : ℕ} {low : ℕ → ℤ} {ω : ℕ → Bool}

theorem stA_setup (L V Wb : ℕ) (hL : 2 ≤ L) (hK : 100 ≤ K) (hV : 8 * L + 8 ≤ V)
    (hVW : wordLen (V : ℤ) ≤ Wb) (hW : 10 ≤ Wb) :
    VTa K low ω (opsB setupOps) (G0 L) (G1 L) (16 * U K Wb) := by
  refine VTa_of_VT (VT_setup L V Wb hL hK hV hVW hW) _ _ ?_ ?_
  · rintro s ⟨h1, h2, h3, _⟩; exact ⟨h1, h2, h3⟩
  · rintro s s' ⟨_, _, _, hc⟩ ⟨a, b, c, d⟩ hc'; exact ⟨a, b, c, d, by rw [hc', hc]⟩

theorem stA_in (inp : List ℤ) (V Wb : ℕ) (hL : 2 ≤ inp.length) (hK : 8 * inp.length + 20 ≤ K)
    (hlowA : ∀ k, 1 ≤ k → k ≤ 9 → low (8 * inp.length - 1 + k) = initMem inp k)
    (hlowB : ∀ k, 10 ≤ k → k < 10 + inp.length → low k = initMem inp k)
    (hinp : ∀ k, (initMem inp k).natAbs ≤ V)
    (hV : 8 * inp.length + 20 ≤ V) (hVW : wordLen (V : ℤ) ≤ Wb) (hW : 10 ≤ Wb) :
    VTa K low ω P_in (G1 inp.length) (G2 inp)
      ((inp.length + 9) * (3 * U K Wb + oFor K Wb) + 4 * oFor K Wb + 3 * U K Wb) := by
  refine VTa_of_VT (VT_in inp V Wb hL hK hlowA hlowB hinp hV hVW hW) _ _ ?_ ?_
  · rintro s ⟨hk, h2, _, hz, _⟩
    exact ⟨hk, h2, fun i hi => hz 2 i (by omega) (fun h => hi h.2) (by omega)⟩
  · rintro s s' ⟨_, _, h5, hz, hc⟩ ⟨hk, h2, hfr⟩ hc'
    refine ⟨hk, h2, fun i => ?_, fun t i h1 h2' h5' => ?_, by rw [hc', hc]⟩
    · rw [hfr 5 i (by omega) (by omega)]
      split_ifs with h
      · subst h; exact h5
      · exact hz 5 i (by omega) (by omega) (fun h' => h h'.2)
    · rw [hfr t i h1 h2']; exact hz t i h1 (fun h => h2' h.1) (fun h => h5' h.1)

theorem stA_pre (inp : List ℤ) (V Wb : ℕ) (hL : 2 ≤ inp.length) (hK : 8 * inp.length + 20 ≤ K)
    (hinp : ∀ k, (initMem inp k).natAbs ≤ V)
    (hV : 8 * inp.length + 20 ≤ V) (hVW : wordLen (V : ℤ) ≤ Wb) (hW : 10 ≤ Wb)
    {Q : Program} (hQ : Deterministic Q) {out : List ℤ} {T : ℝ}
    (ho : Outputs Q blankTape inp out) (hct : CostWithin Q blankTape inp T) :
    VTa K low ω (P_pre Q) (G2 inp) (G3 inp out)
      (2 * U K Wb + ((inp.length + 1) * (2 * U K Wb + oFor K Wb) + 2 * oFor K Wb) +
        (3 * Pc K (wordLen (3 : ℤ)) + 200 * (2 * wordLen (K : ℤ) + 20) * T)) := by
  refine VTa_of_VT (VT_pre_call inp V Wb hL hK hinp hV hVW hW hQ ho hct) _ _ ?_ ?_
  · rintro s ⟨hk, h2, _, hz, _⟩
    exact ⟨hk, h2, fun i => hz 3 i (by omega) (by omega) (by omega)⟩
  · rintro s s' ⟨_, _, h5, hz, hc⟩ ⟨hk, h2, ho3, hfr⟩ hc'
    refine ⟨hk, h2, ho3, fun i => ?_, fun t i h1 h2' h3 h5' => ?_, by rw [hc', hc]⟩
    · rw [hfr 5 i (by omega) (by omega)]; exact h5 i
    · rw [hfr t i h1 h3]; exact hz t i h1 h2' h5'

theorem stA_dec (inp outP : List ℤ) (u A B u' B' M' t0 V Wb : ℕ) (hK : 100 ≤ K)
    (hshape : outP = [0] ∨ (∃ rest, outP = 1 :: rest) ∨
      outP = [2, (u : ℤ), (A : ℤ), (B : ℤ)])
    (hcV : 2 * u * (A * B) + 2 * u + A * B + A + B + 10 ≤ V) (hVW : wordLen (V : ℤ) ≤ Wb)
    (hW : 10 ≤ Wb)
    (hcase : (outP = [2, (u : ℤ), (A : ℤ), (B : ℤ)] ∧ u' = u ∧ B' = B ∧ M' = A * B ∧ t0 = 5) ∨
      (outP ≠ [2, (u : ℤ), (A : ℤ), (B : ℤ)] ∧ u' = 0 ∧ B' = 1 ∧ M' = 0 ∧ t0 = 3)) :
    VTa K low ω P_dec (G3 inp outP) (G4 inp outP u' B' M' t0)
      (2 * U K Wb + (5 * Pc K Wb + 10 * U K Wb)) := by
  refine VTa_of_VT (VT_dec inp.length u A B V Wb outP hK hshape hcV hVW hW) _ _ ?_ ?_
  · rintro s ⟨hk, _, ho, _⟩; exact ⟨hk, ho⟩
  · rintro s s' ⟨_, h2, ho3, h5, hz, hc⟩ ⟨hk, hd, hfr⟩ hc'
    obtain ⟨d16, d17, d18, d42, d19, d20⟩ := hd
    have hfr' : ∀ t i, t ≠ 1 → s'.1 t i = s.1 t i := hfr
    refine ⟨hk, ⟨?_, ?_, ?_, ?_, ?_, fun i => by rw [hfr' 2 i (by omega)]; exact h2 i, ?_,
      fun i => by rw [hfr' 5 i (by omega)]; exact h5 i,
      fun t i h1 h2' h3 _ h5' => by rw [hfr' t i h1]; exact hz t i h1 h2' h3 h5'⟩, ?_,
      fun i => by rw [hfr' 4 i (by omega)]; exact hz 4 i (by omega) (by omega) (by omega) (by omega),
      by rw [hc', hc]⟩
    · rcases hcase with ⟨hc0, e1, -, -, -, -⟩ | ⟨hc0, e1, -, -, -, -⟩
      · rw [d16, if_pos hc0, e1]
      · rw [d16, if_neg hc0, e1]; simp
    · rcases hcase with ⟨hc0, -, e1, -, -, -⟩ | ⟨hc0, -, e1, -, -, -⟩
      · rw [d17, if_pos hc0, e1]
      · rw [d17, if_neg hc0, e1]; simp
    · rcases hcase with ⟨hc0, -, -, e1, -⟩ | ⟨hc0, -, -, e1, -⟩
      · rw [d18, if_pos hc0, e1]; push_cast; ring
      · rw [d18, if_neg hc0, e1]; simp
    · rcases hcase with ⟨hc0, e1, -, -, -⟩ | ⟨hc0, e1, -, -, -⟩
      · rw [d42, if_pos hc0, e1]
      · rw [d42, if_neg hc0, e1]; simp
    · rcases hcase with ⟨hc0, -, -, -, e1⟩ | ⟨hc0, -, -, -, e1⟩
      · rw [d20, if_pos hc0, e1]; rfl
      · rw [d20, if_neg hc0, e1]; rfl
    · show outputOf ⟨0, s'.1 3, 0, 0⟩ = outP
      have : s'.1 3 = s.1 3 := funext fun i => hfr' 3 i (by omega)
      rw [this]; exact ho3
    · rcases hcase with ⟨hc0, e1, -, e2, -⟩ | ⟨hc0, e1, -, e2, -⟩
      · rw [d19, if_pos hc0, e1, e2]; push_cast; ring
      · rw [d19, if_neg hc0, e1, e2]; simp

theorem oFor_nonneg (K Wb : ℕ) : 0 ≤ oFor K Wb := by unfold oFor; positivity

theorem stA_rand (inp outP : List ℤ) (u' B' M' t0 V Wb : ℕ) (hK : 100 ≤ K)
    (hNB : 2 * u' * M' ≤ V) (hV10 : 10 ≤ V) (hVW : wordLen (V : ℤ) ≤ Wb) (hW : 10 ≤ Wb) :
    VTa K low ω P_rand (G4 inp outP u' B' M' t0) (G5 inp outP ω u' B' M' t0)
      (2 * U K Wb + (7 * (2 * u' * M') + 2) * U K Wb) := by
  have hR : ∀ σ σ', RR inp outP u' B' M' t0 σ → RAgr σ σ' [26, 27, 25] →
      (∀ t i, t ≠ 1 → t ≠ 4 → σ' t i = σ t i) → RR inp outP u' B' M' t0 σ' := by
    rintro σ σ' ⟨r16, r17, r18, r42, r20, f2, o3, f5, hz⟩ hA hfr
    refine ⟨by rw [hA 16 (by simp)]; exact r16, by rw [hA 17 (by simp)]; exact r17,
      by rw [hA 18 (by simp)]; exact r18, by rw [hA 42 (by simp)]; exact r42,
      by rw [hA 20 (by simp)]; exact r20, fun i => by rw [hfr 2 i (by omega) (by omega)]; exact f2 i,
      ?_, fun i => by rw [hfr 5 i (by omega) (by omega)]; exact f5 i,
      fun t i h1 h2 h3 h4 h5 => by rw [hfr t i h1 h4]; exact hz t i h1 h2 h3 h4 h5⟩
    have : σ' 3 = σ 3 := funext fun i => hfr 3 i (by omega) (by omega)
    rw [this]; exact o3
  refine (VTc_rand_phase (K := K) (low := low) (ω := ω) inp.length (2 * u' * M') V Wb hK hNB hV10
    hVW hW _ hR).conseq ?_ ?_ (fun _ _ => by push_cast; rfl)
  · rintro s ⟨hk, hr, h19, h4, _⟩; exact ⟨hk, hr, h19, h4⟩
  · rintro s s' ⟨_, _, _, _, hc⟩ ⟨hk, hr, hb, _, hc'⟩
    refine ⟨hk, hr, fun i => by rw [hb i, hc, zero_add], by rw [hc', hc, zero_add]⟩

theorem stA_att (inp outP : List ℤ) (u' B' M' t0 V Wb Pu Lx : ℕ) (hL : 2 ≤ inp.length)
    (hK : 8 * inp.length + 20 + M' ≤ K) (hPu : 2 ^ u' ≤ Pu)
    (hV : 2 * u' * M' + 2 * u' + Pu + M' + B' + 8 * inp.length + 20 ≤ V)
    (hinp : ∀ i, (initMem inp i).natAbs ≤ V) (hVW : wordLen (V : ℤ) ≤ Wb) (hW : 10 ≤ Wb)
    (hWu : u' + 3 ≤ Wb) {Q : Program} (hQ : Deterministic Q) (oA : ℕ → List ℤ) {T : ℝ}
    (hT : 0 ≤ T)
    (hA : ∀ k < M', Outputs Q blankTape (attIn inp ω u' B' k) (oA k) ∧
      CostWithin Q blankTape (attIn inp ω u' B' k) T)
    (hsh : ∀ k < M', oA k = [0] ∨ ∃ rest, oA k = 1 :: rest)
    (ht0 : t0 = 3 ∨ t0 = 5)
    (h3 : t0 = 3 → outP ≠ [] ∧ outP.length ≤ Lx ∧ outP.length + M' + 27 ≤ V ∧
      ∀ x ∈ outP, x.natAbs ≤ V)
    (hAV : ∀ k < M', (oA k).length ≤ Lx ∧ (oA k).length + M' + 27 ≤ V ∧
      ∀ x ∈ oA k, x.natAbs ≤ V) (hLx : 1 ≤ Lx) :
    VTa K low ω (P_att Q) (G5 inp outP ω u' B' M' t0)
      (fun s => ∃ p, G6c inp.length V Lx outP oA u' M' t0 p s)
      (2 * U K Wb + (M' * (attCost K Wb inp.length u' T + oFor K Wb) + 2 * oFor K Wb)) := by
  refine VTa_of_VT (VT_att_phase inp u' B' M' V Wb Pu (t0 : ℤ) hL hK hPu hV hinp hVW hW hWu hQ oA
    hT hA hsh) _ _ ?_ ?_
  · rintro s ⟨hk, ⟨r16, r17, r18, r42, r20, f2, _, _, hz⟩, hb, _⟩
    exact ⟨hk, r16, r17, r18, r42, r20, hb, f2,
      fun t ht i => hz t i (by omega) (by omega) (by omega) (by omega) (by omega)⟩
  · rintro s s' ⟨_, ⟨_, _, _, _, _, _, o3, f5, hz⟩, _, hc⟩ ⟨hk, hfr, hout, hR⟩ hc'
    have hP1 : 1 ≤ Pu := le_trans (Nat.one_le_two_pow) hPu
    have z6 : ∀ i, s'.1 6 i = 0 := fun i => by
      rw [hfr 6 i (by omega) (by omega)]; exact hz 6 i (by omega) (by omega) (by omega) (by omega) (by omega)
    have hcc : s'.2 = 2 * u' * M' := by rw [hc', hc]
    rcases hR with ⟨r20, hall⟩ | ⟨j, hj, r20, hne⟩
    · rcases ht0 with rfl | rfl
      · obtain ⟨hne, hlx, hlen, hab⟩ := h3 rfl
        refine ⟨(3, outP), ⟨by omega, by omega, by omega, hne, Or.inl ⟨rfl, rfl⟩, hlx, hlen, hab⟩,
          hk, r20, ?_, z6, hcc⟩
        have : s'.1 3 = s.1 3 := funext fun i => hfr 3 i (by omega) (by omega)
        show outputOf ⟨0, s'.1 3, 0, 0⟩ = outP
        rw [this]; exact o3
      · refine ⟨(5, [0]), ⟨by omega, by omega, by omega, by simp,
          Or.inr (Or.inl ⟨rfl, rfl, hall⟩), by simp; omega, by simp; omega, by simp⟩, hk, r20, ?_, z6, hcc⟩
        have : s'.1 5 = s.1 5 := funext fun i => hfr 5 i (by omega) (by omega)
        show outputOf ⟨0, s'.1 5, 0, 0⟩ = [0]
        rw [this]; exact outputOf_F5 f5
    · obtain ⟨hlx, hlen, hab⟩ := hAV j hj
      have hne' : oA j ≠ [] := by rcases hsh j hj with h | ⟨r, h⟩ <;> rw [h] <;> simp
      refine ⟨(j + 7, oA j), ⟨by omega, by omega, by omega, hne',
        Or.inr (Or.inr ⟨j, hj, rfl, hne⟩), hlx, hlen, hab⟩, hk, r20, ?_, z6, hcc⟩
      show outputOf ⟨0, s'.1 (j + 7), 0, 0⟩ = oA j
      rw [show j + 7 = 7 + j by omega]; exact hout j hj

theorem stA_out (inp outP : List ℤ) (oA : ℕ → List ℤ) (u' M' t0 V Wb Lx : ℕ)
    (hK : M' + 17 ≤ K) (hVW : wordLen (V : ℤ) ≤ Wb) (hW : 10 ≤ Wb) :
    VTa K low ω P_out (fun s => ∃ p, G6c inp.length V Lx outP oA u' M' t0 p s)
      (G7 inp.length V Lx outP oA u' M' t0)
      (5 * U K Wb + ((Lx + 1) * (2 * U K Wb + oFor K Wb) + 2 * oFor K Wb) +
        (5 * Pc K Wb + U K Wb)) := by
  refine VTa_exists fun p => VTa_prop fun ⟨h1, h6, h7, hne, hO, hlx, hlen, hab⟩ => ?_
  refine (VTa_of_VT (VT_out inp.length p.1 V Wb p.2 hne h1 h6 (by omega) (by omega) hab hVW hW) _
    (G7 inp.length V Lx outP oA u' M' t0) ?_ ?_).mono (fun _ h => h) (fun _ h => h) ?_
  · rintro s ⟨hk, h20, ho, h6', _⟩; exact ⟨hk, h20, ho, h6'⟩
  · rintro s s' ⟨_, _, _, _, hc⟩ ⟨hk, h47, h60, hi, hz⟩ hc'
    exact ⟨hk, by rw [hc', hc], p.2, hne, hO, hlx, hlen, hab, h47, h60, hi, hz⟩
  · have := U_nonneg (K := K) Wb; have := oFor_nonneg K Wb
    have : (p.2.length : ℝ) ≤ Lx := by exact_mod_cast hlx
    nlinarith

def VMblock (PRE ATT : Program) : Block :=
  (((((((opsB setupOps).seq P_in).seq (P_pre PRE)).seq P_dec).seq P_rand).seq (P_att ATT)).seq P_out)

def Cvm (K Wb L u' M' Lx : ℕ) (TP TA : ℝ) : ℝ :=
  16 * U K Wb + ((L + 9) * (3 * U K Wb + oFor K Wb) + 4 * oFor K Wb + 3 * U K Wb) +
  (2 * U K Wb + ((L + 1) * (2 * U K Wb + oFor K Wb) + 2 * oFor K Wb) +
    (3 * Pc K (wordLen (3 : ℤ)) + 200 * (2 * wordLen (K : ℤ) + 20) * TP)) +
  (2 * U K Wb + (5 * Pc K Wb + 10 * U K Wb)) +
  (2 * U K Wb + (7 * (2 * u' * M') + 2) * U K Wb) +
  (2 * U K Wb + (M' * (attCost K Wb L u' TA + oFor K Wb) + 2 * oFor K Wb)) +
  (5 * U K Wb + ((Lx + 1) * (2 * U K Wb + oFor K Wb) + 2 * oFor K Wb) + (5 * Pc K Wb + U K Wb))

theorem stA_all (inp outP : List ℤ) (oA : ℕ → List ℤ) (u A B u' B' M' t0 V Wb Pu Lx : ℕ)
    (hL : 2 ≤ inp.length) (hK : 8 * inp.length + 20 + M' + 17 ≤ K) (hK100 : 100 ≤ K)
    (hlowA : ∀ k, 1 ≤ k → k ≤ 9 → low (8 * inp.length - 1 + k) = initMem inp k)
    (hlowB : ∀ k, 10 ≤ k → k < 10 + inp.length → low k = initMem inp k)
    (hinp : ∀ k, (initMem inp k).natAbs ≤ V) (hPu : 2 ^ u' ≤ Pu)
    (hV : 2 * u * (A * B) + 2 * u + A * B + A + B + 10 ≤ V)
    (hV' : 2 * u' * M' + 2 * u' + Pu + M' + B' + 8 * inp.length + 20 ≤ V)
    (hVW : wordLen (V : ℤ) ≤ Wb) (hW : 10 ≤ Wb) (hWu : u' + 3 ≤ Wb)
    {PRE ATT : Program} (hPd : Deterministic PRE) (hAd : Deterministic ATT) {TP TA : ℝ}
    (hTA : 0 ≤ TA) (hPo : Outputs PRE blankTape inp outP) (hPc : CostWithin PRE blankTape inp TP)
    (hshape : outP = [0] ∨ (∃ rest, outP = 1 :: rest) ∨
      outP = [2, (u : ℤ), (A : ℤ), (B : ℤ)])
    (hcase : (outP = [2, (u : ℤ), (A : ℤ), (B : ℤ)] ∧ u' = u ∧ B' = B ∧ M' = A * B ∧ t0 = 5) ∨
      (outP ≠ [2, (u : ℤ), (A : ℤ), (B : ℤ)] ∧ u' = 0 ∧ B' = 1 ∧ M' = 0 ∧ t0 = 3))
    (hAo : ∀ k < M', Outputs ATT blankTape (attIn inp ω u' B' k) (oA k) ∧
      CostWithin ATT blankTape (attIn inp ω u' B' k) TA)
    (hsh : ∀ k < M', oA k = [0] ∨ ∃ rest, oA k = 1 :: rest)
    (h3 : t0 = 3 → outP ≠ [] ∧ outP.length ≤ Lx ∧ outP.length + M' + 27 ≤ V ∧
      ∀ x ∈ outP, x.natAbs ≤ V)
    (hAV : ∀ k < M', (oA k).length ≤ Lx ∧ (oA k).length + M' + 27 ≤ V ∧
      ∀ x ∈ oA k, x.natAbs ≤ V) (hLx : 1 ≤ Lx) :
    VTa K low ω (VMblock PRE ATT) (G0 inp.length) (G7 inp.length V Lx outP oA u' M' t0)
      (Cvm K Wb inp.length u' M' Lx TP TA) := by
  have ht0 : t0 = 3 ∨ t0 = 5 := by rcases hcase with ⟨-, -, -, -, h⟩ | ⟨-, -, -, -, h⟩ <;> omega
  unfold VMblock Cvm
  have s1 := stA_setup (K := K) (low := low) (ω := ω) inp.length V Wb hL hK100 (by omega) hVW hW
  have s2 := stA_in (K := K) (low := low) (ω := ω) inp V Wb hL (by omega) hlowA hlowB hinp
    (by omega) hVW hW
  have s3 := stA_pre (K := K) (low := low) (ω := ω) inp V Wb hL (by omega) hinp (by omega) hVW hW
    hPd hPo hPc
  have s4 := stA_dec (K := K) (low := low) (ω := ω) inp outP u A B u' B' M' t0 V Wb hK100 hshape
    hV hVW hW hcase
  have s5 := stA_rand (K := K) (low := low) (ω := ω) inp outP u' B' M' t0 V Wb hK100 (by omega)
    (by omega) hVW hW
  have s6 := stA_att (K := K) (low := low) (ω := ω) inp outP u' B' M' t0 V Wb Pu Lx hL (by omega)
    hPu hV' hinp hVW hW hWu hAd oA hTA hAo hsh ht0 h3 hAV hLx
  have s7 := stA_out (K := K) (low := low) (ω := ω) inp outP oA u' M' t0 V Wb Lx (by omega) hVW hW
  exact VTa_seq (VTa_seq (VTa_seq (VTa_seq (VTa_seq (VTa_seq s1 s2) s3) s4) s5) s6) s7
end Stages

def Wprog (PRE ATT : Program) : Block :=
  (Block.straight proCode).seq ((VMblock PRE ATT).seq (epiCode 47 46))

def Cepi (K Wb Lx : ℕ) : ℕ := 3 * Pc K Wb + 3 * Pc K Wb +
  8 * wordLen ((frameAddr K 6 10 : ℕ) : ℤ) + 300 +
  (Lx * (7 * wordLen (((Lx + 13) * K : ℕ) : ℤ) + 2 * Wb + 300 + forCost 7 4 Lx) + (adrLen 7 + 3)) +
  40 * (wordLen ((frameAddr K 6 9 : ℕ) : ℤ) + Wb + 100)

def Cpro (L W : ℕ) : ℕ := 50 * (wordLen ((12 * Kof L : ℕ) : ℤ) + W + 30) ^ 2

theorem initMem_big (inp : List ℤ) (a : ℕ) (ha : inp.length < a) : initMem inp a = 0 := by
  cases a with
  | zero => omega
  | succ i => exact List.getD_eq_default _ _ (by omega)

theorem Kof_ge (L : ℕ) : 4096 ≤ Kof L := by
  unfold Kof; exact le_trans (by norm_num) (Nat.pow_le_pow_left (show 16 ≤ L + 16 by omega) 3)

theorem frameAddr_ge (K t i : ℕ) : K ≤ frameAddr K t i := by
  unfold frameAddr; nlinarith

theorem pro_ctx (ω : ℕ → Bool) (inp : List ℤ) (hL : 2 ≤ inp.length) :
    CtxM (Kof inp.length) (execs proCode ω (initConfig inp)).mem
        (execs proCode ω (initConfig inp)).mem ∧
      G0 inp.length (VS (Kof inp.length) (execs proCode ω (initConfig inp))) ∧
      (∀ k, 1 ≤ k → k ≤ 9 →
        (execs proCode ω (initConfig inp)).mem (8 * inp.length - 1 + k) = initMem inp k) ∧
      (∀ k, 10 ≤ k → k < 10 + inp.length →
        (execs proCode ω (initConfig inp)).mem k = initMem inp k) := by
  obtain ⟨h0, hm, hc, -⟩ := pro_exec ω inp hL
  generalize execs proCode ω (initConfig inp) = c at *
  generalize hK : Kof inp.length = K at *
  have hK8 : 8 * inp.length + 8 < K := hK ▸ Kof_gt inp.length
  have hK4 : 4096 ≤ K := hK ▸ Kof_ge inp.length
  have hfa : ∀ t i, t < K → t ≠ 1 ∨ i ≠ 10 → c.mem (frameAddr K t i) = 0 := by
    intro t i ht hti
    have hge := frameAddr_ge K t i
    have hne : frameAddr K t i ≠ 11 * K + 1 := by
      have e : 11 * K + 1 = frameAddr K 1 10 := by unfold frameAddr; ring
      rw [e, Ne, frameAddr_eq_iff ht (by omega)]; omega
    rw [hm _ (by omega), if_neg hne, if_neg (by omega)]
    exact initMem_big inp _ (by omega)
  refine ⟨⟨h0, by omega, fun _ _ _ => rfl⟩, ⟨?_, ?_, ?_, hc⟩, ?_, ?_⟩
  · show Vm K c.mem 1 10 = _
    unfold Vm; rw [if_pos (by omega), show frameAddr K 1 10 = 11 * K + 1 by unfold frameAddr; ring,
      hm _ (by omega), if_pos rfl]
  · show Vm K c.mem 1 44 = _
    unfold Vm; rw [if_pos (by omega)]; exact hfa 1 44 (by omega) (by omega)
  · intro t ht i
    show Vm K c.mem t i = 0
    unfold Vm; split_ifs with h
    · exact hfa t i h (Or.inl ht)
    · rfl
  · intro k hk1 hk9
    rw [hm _ (by omega), if_neg (by omega), if_pos ⟨by omega, by omega⟩]
    congr 1; omega
  · intro k hk1 hk2
    rw [hm _ (by omega), if_neg (by omega), if_neg (by omega)]

theorem nonJump_proCode : ∀ i ∈ proCode, i.NonJump := by
  simp [proCode, pro1, pro2a, pro2b, saveCode, Instr.NonJump]

theorem spec_W (ω : ℕ → Bool) (inp outP : List ℤ) (oA : ℕ → List ℤ)
    (u A B u' B' M' t0 V Wb Pu Lx : ℕ)
    (hL : 2 ≤ inp.length) (hK : 8 * inp.length + 20 + M' + 17 + Lx ≤ Kof inp.length)
    (hinp : ∀ k, (initMem inp k).natAbs ≤ V) (hPu : 2 ^ u' ≤ Pu)
    (hV : 2 * u * (A * B) + 2 * u + A * B + A + B + 10 ≤ V)
    (hV' : 2 * u' * M' + 2 * u' + Pu + M' + B' + 8 * inp.length + 20 ≤ V)
    (hVW : wordLen (V : ℤ) ≤ Wb) (hW : 10 ≤ Wb) (hWu : u' + 3 ≤ Wb)
    {PRE ATT : Program} (hPd : Deterministic PRE) (hAd : Deterministic ATT) {TP TA : ℝ}
    (hTA : 0 ≤ TA) (hPo : Outputs PRE blankTape inp outP) (hPc : CostWithin PRE blankTape inp TP)
    (hshape : outP = [0] ∨ (∃ rest, outP = 1 :: rest) ∨
      outP = [2, (u : ℤ), (A : ℤ), (B : ℤ)])
    (hcase : (outP = [2, (u : ℤ), (A : ℤ), (B : ℤ)] ∧ u' = u ∧ B' = B ∧ M' = A * B ∧ t0 = 5) ∨
      (outP ≠ [2, (u : ℤ), (A : ℤ), (B : ℤ)] ∧ u' = 0 ∧ B' = 1 ∧ M' = 0 ∧ t0 = 3))
    (hAo : ∀ k < M', Outputs ATT blankTape (attIn inp ω u' B' k) (oA k) ∧
      CostWithin ATT blankTape (attIn inp ω u' B' k) TA)
    (hsh : ∀ k < M', oA k = [0] ∨ ∃ rest, oA k = 1 :: rest)
    (h3 : t0 = 3 → outP ≠ [] ∧ outP.length ≤ Lx ∧ outP.length + M' + 27 ≤ V ∧
      ∀ x ∈ outP, x.natAbs ≤ V)
    (hAV : ∀ k < M', (oA k).length ≤ Lx ∧ (oA k).length + M' + 27 ≤ V ∧
      ∀ x ∈ oA k, x.natAbs ≤ V) (hLx : 1 ≤ Lx) :
    Spec ω (Wprog PRE ATT) (fun c => c = initConfig inp)
      (fun _ c' => (∃ X, Outcome outP oA M' t0 X ∧ outputOf c' = X) ∧
        (c'.cost : ℝ) ≤ (Cpro inp.length (wordsLen inp) : ℝ) +
          Cvm (Kof inp.length) Wb inp.length u' M' Lx TP TA + (Cepi (Kof inp.length) Wb Lx : ℝ)) := by
  obtain ⟨hctx, hG0, hlA, hlB⟩ := pro_ctx ω inp hL
  have hpc := (pro_exec ω inp hL).2.2.2
  generalize hc1 : execs proCode ω (initConfig inp) = c1 at *
  generalize hK' : Kof inp.length = K at *
  have hK4 : 4096 ≤ K := hK' ▸ Kof_ge inp.length
  have hvm := stA_all (K := K) (low := c1.mem) (ω := ω) inp outP oA u A B u' B' M' t0 V Wb Pu Lx hL
    (by omega) (by omega) hlA hlB hinp hPu hV hV' hVW hW hWu hPd hAd hTA hPo hPc hshape hcase hAo
    hsh h3 hAV hLx
  unfold VTa VTc at hvm
  have hepi : Spec ω (epiCode 47 46)
      (fun c => CtxM K c1.mem c.mem ∧ G7 inp.length V Lx outP oA u' M' t0 (VS K c))
      (fun c c' => (∃ X, Outcome outP oA M' t0 X ∧ outputOf c' = X) ∧
        c'.cost ≤ c.cost + Cepi K Wb Lx) := by
    apply Spec.of_forall
    rintro c₀ - ⟨hctx0, hk, -, X, hne, hO, hlx, hlen, hab, h47, h60, hi, hz⟩
    have hv : ∀ t i, t < K → c₀.mem (frameAddr K t i) = (VS K c₀).1 t i := fun t i ht =>
      Vm_frame c₀.mem i ht
    refine (spec_epiCode ω K 47 46 (X.length - 9) 6 X.length Wb (by norm_num) (by norm_num)
      (by omega) (by omega) (by omega) (by omega)).conseq ?_ ?_
    · rintro c - rfl
      refine ⟨hctx0.1, by rw [hv 1 47 (by omega)]; exact h47,
        by rw [hv 1 46 (by omega)]; exact hk.2.2.2.2.2.2.1, by rw [hv 6 0 (by omega)]; exact h60,
        fun i _ => ?_⟩
      rw [hv 6 i (by omega)]
      rcases Nat.lt_trichotomy i 0 with h | h | h
      · omega
      · subst h; rw [h60]; exact wl_le (by simp; omega) hVW
      · by_cases hil : i ≤ X.length
        · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
          rw [hi j (by omega)]; exact wl_le (hab _ (List.getElem_mem _)) hVW
        · rw [hz i (by omega)]; simp [wordLen_zero]; omega
    · rintro c c' - - rfl ⟨hout, -, hcost⟩
      refine ⟨⟨X, hO, ?_⟩, le_trans hcost ?_⟩
      · rw [hout]
        apply List.ext_getElem (by simp)
        intro i h1 h2
        simp only [List.getElem_map, List.getElem_range]
        rw [hv 6 (i + 1) (by omega)]; exact hi i h2
      · have hn9 : X.length - 9 ≤ Lx := by omega
        have w1 : wordLen ((X.length - 9 : ℕ) : ℤ) ≤ Wb := wl_le (by simp; omega) hVW
        have w2 : wordLen ((6 : ℕ) : ℤ) ≤ Wb := wl_le (by simp; omega) hVW
        have w3 := wl_nat_mono (show (X.length - 9 + 13) * K ≤ (Lx + 13) * K from
          Nat.mul_le_mul_right _ (by omega))
        have w4 : forCost 7 4 (X.length - 9) ≤ forCost 7 4 Lx := by
          unfold forCost; have := wl_nat_mono hn9; omega
        have p1 := Pc_mono (K := K) w1
        have p2 := Pc_mono (K := K) w2
        unfold Cepi
        have : (X.length - 9) * (7 * wordLen ((((X.length - 9) + 13) * K : ℕ) : ℤ) + 2 * Wb + 300 +
            forCost 7 4 (X.length - 9)) ≤ Lx * (7 * wordLen (((Lx + 13) * K : ℕ) : ℤ) + 2 * Wb +
            300 + forCost 7 4 Lx) := Nat.mul_le_mul hn9 (by omega)
        linarith
  have hpro : Spec ω (Block.straight proCode) (fun c => c = initConfig inp)
      (fun _ c' => c' = { c1 with pc := 0 }) :=
    (spec_straight ω proCode nonJump_proCode).conseq (fun _ _ _ => trivial)
      (fun c c' _ _ hc h => by rw [h, hc, hc1])
  refine (spec_seq hpro (spec_seq hvm hepi (fun c c' _ _ _ ⟨h1, h2, _⟩ => ⟨h1, h2⟩))
    (fun c c' _ _ _ h => by subst h; exact ⟨hctx, by simpa using hG0⟩)).conseq
    (fun _ _ h => h) ?_
  rintro c c'' - - rfl ⟨c', -, rfl, c2, -, ⟨-, -, hk2⟩, hX, hk3⟩
  refine ⟨hX, ?_⟩
  have e1 : ({ c1 with pc := 0 } : Config).cost = c1.cost := rfl
  have hk3' : (c''.cost : ℝ) ≤ c2.cost + (Cepi K Wb Lx : ℝ) := by exact_mod_cast hk3
  have hpc' : (c1.cost : ℝ) ≤ (Cpro inp.length (wordsLen inp) : ℝ) := by
    unfold Cpro; rw [hK']; exact_mod_cast hpc
  rw [e1] at hk2
  simp only [VS_pc] at hk2
  linarith

end TOP
end SubsetSumPartialMatch.SubsetSum



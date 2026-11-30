-- Prove2me | Definitions.hex_58.hex_f6.Def_KCF_RAM_Lib
-- name    : KCF_RAM_Lib
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T18:54:11.716794+00:00
-- url     : https://prove2.me/theorems/58f6d4ef-fa54-4a9b-8ccc-22be646ad85c
-- title:
--   For-loops, conditionals and weakest preconditions for statements
-- statement:
--   Derived statement forms and rules: a counted for-loop $\mathrm{forL}$ with an invariant rule and cost $\mathrm{forCost}$, equality and less-or-equal conditionals, and a weakest-precondition calculus for loop-free statements together with its soundness theorem.
--
--   **Formalization Note** This file is part of a machine-checked library; it contains definitions together with the supporting lemmas they need, and is sorry-free.
-- source:
--   Infrastructure for the CongruencyTU RAM model used by the mission's algorithmic statements (Definitions.Def_KColoringFaster_ListBootstrap_Algorithms: DetPolyComputes, RunBounded, outputAfter).

import Mathlib
import Definitions.hex_e2.hex_02.Def_KCF_RAM_Stmt

open Classical

/-! # Derived statements: `for` loops and conditionals -/

namespace KColoringFaster.RAM

/-- `for i in [0, hi) do body` (the bound `hi` is re-evaluated each round). -/
def St.forL (i : ℕ) (hi : Ex) (body : St) : St :=
  .seq (.asg i (.c 0)) (.loop (.v i) (.sub hi (.c 1)) (.seq body (.asg i (.add (.v i) (.c 1)))))

def forCost (N S Tb : ℕ) : ℕ := 2 + (1 + (S + 2) + (N * (Tb + 4 + (1 + (S + 2)) + 2) + 2))

/-- `if a = b then s1 else s2`. -/
def St.ifEq (a b : Ex) (s1 s2 : St) : St := .ite a b (.ite b a s1 s2) s2

/-- `if a ≤ b then s`. -/
def St.ifLe (a b : Ex) (s : St) : St := .ite a b s .skip

namespace SHT

variable {W : ℕ}

theorem forL {i : ℕ} {hi : Ex} {body : St} {P : (ℕ → ℤ) → Prop} (N : ℕ)
    (Inv : ℕ → (ℕ → ℤ) → Prop) {Tb : ℕ}
    (h16 : 16 ≤ i) (hdi : hi.depth ≤ 14) (hN : N + 2 < 2 ^ W)
    (hP : ∀ σ, P σ → Inv 0 (Function.update σ i 0))
    (hInv : ∀ j σ, j ≤ N → Inv j σ → hi.ok W σ ∧ hi.eval σ = N)
    (hupd : ∀ j σ (z : ℤ), Inv j σ → Inv j (Function.update σ i z))
    (hbody : ∀ j, j < N → SHT W body (fun σ => Inv j σ ∧ σ i = j)
      (fun σ => Inv (j + 1) σ ∧ σ i = j) Tb) :
    SHT W (St.forL i hi body) P (fun σ => Inv N σ ∧ σ i = N) (forCost N hi.size Tb) := by
  have hN' : (N : ℤ).natAbs < 2 ^ W := by simp; omega
  have hW0 : W ≠ 0 := by rintro rfl; simp at hN
  have h1 : SHT W (.asg i (.c 0)) P (fun σ => Inv 0 σ ∧ σ i = 0) (1 + 1) := by
    apply asg (by simp [Ex.depth])
    intro σ hσ
    exact ⟨h16, by simp [Ex.ok], hP σ hσ, by simp [Ex.eval]⟩
  let LI : ℕ → (ℕ → ℤ) → Prop := fun k σ => k ≤ N ∧ Inv (N - k) σ ∧ σ i = ((N - k : ℕ) : ℤ)
  have hl := loop (W := W) (a := .v i) (b := .sub hi (.c 1)) (s := .seq body (.asg i (.add (.v i) (.c 1))))
    LI (Tb := Tb + 4) (by simp [Ex.depth]) (by simp [Ex.depth]; omega)
    (fun k σ hh => by
      obtain ⟨hk, hI, _⟩ := hh
      obtain ⟨ho, he⟩ := hInv (N - k) σ (by omega) hI
      refine ⟨h16, ho, by simp [Ex.ok, hW0], ?_⟩
      simp only [Ex.eval, he]
      have : (N : ℤ) - 1 = ((N - 1 : ℕ) : ℤ) ∨ N = 0 := by omega
      rcases this with h | h
      · rw [h]; simp; omega
      · subst h; simp [hW0])
    (fun σ hh => by
      obtain ⟨hk, hI, hi'⟩ := hh
      obtain ⟨_, he⟩ := hInv (N - 0) σ (by omega) hI
      simp only [Ex.eval, he, hi']; push_cast; omega)
    (fun k σ hh => by
      obtain ⟨hk, hI, hi'⟩ := hh
      obtain ⟨_, he⟩ := hInv (N - (k + 1)) σ (by omega) hI
      simp only [Ex.eval, he, hi']; push_cast; omega)
    (fun k => by
      intro σ0 hh
      obtain ⟨hk, hI, hi'⟩ := hh
      have hb := hbody (N - (k + 1)) (by omega)
      have hinc : SHT W (.asg i (.add (.v i) (.c 1)))
          (fun σ => Inv (N - (k + 1) + 1) σ ∧ σ i = ((N - (k + 1) : ℕ) : ℤ)) (LI k) 4 := by
        apply asg (by simp [Ex.depth])
        rintro σ ⟨hI', hi''⟩
        refine ⟨h16, ⟨h16, by simp [Ex.ok, hW0], ?_⟩, by omega, ?_, ?_⟩
        · simp only [Ex.eval, hi'']; push_cast
          have : ((N - (k + 1) : ℕ) : ℤ) + 1 = ((N - (k + 1) + 1 : ℕ) : ℤ) := by push_cast; ring
          rw [this, Int.natAbs_natCast]; omega
        · have := hupd _ σ (Ex.eval σ ((Ex.v i).add (Ex.c 1))) hI'
          rwa [show N - (k + 1) + 1 = N - k by omega] at this
        · simp only [Function.update_self, Ex.eval, hi'']; push_cast; try omega
      exact (seq hb hinc) σ0 ⟨hI, hi'⟩) N
  have h2 := hl.mono (P' := fun σ => Inv 0 σ ∧ σ i = 0) (Q' := fun σ => Inv N σ ∧ σ i = N)
    (fun σ ⟨hI, hi'⟩ => ⟨le_rfl, by simpa using hI, by simpa using hi'⟩)
    (fun σ ⟨_, hI, hi'⟩ => ⟨by simpa using hI, by simpa using hi'⟩) le_rfl
  refine (seq h1 h2).mono (fun _ h => h) (fun _ h => h) (le_of_eq ?_)
  simp only [forCost, Ex.size]

theorem ifEq {a b : Ex} {s1 s2 : St} {P Q : (ℕ → ℤ) → Prop} {T1 T2 : ℕ}
    (hda : a.depth ≤ 15) (hdb : b.depth ≤ 15)
    (hok : ∀ σ, P σ → a.ok W σ ∧ b.ok W σ)
    (h1 : SHT W s1 (fun σ => P σ ∧ a.eval σ = b.eval σ) Q T1)
    (h2 : SHT W s2 (fun σ => P σ ∧ a.eval σ ≠ b.eval σ) Q T2) :
    SHT W (St.ifEq a b s1 s2) P Q (a.size + b.size + ((b.size + a.size + (T1 + T2 + 2)) + T2 + 2)) := by
  apply ite (by omega) hdb hok
  · apply ite (by omega) (by omega) (fun σ ⟨h, _⟩ => ⟨(hok σ h).2, (hok σ h).1⟩)
    · exact h1.mono (fun σ ⟨⟨h, h1⟩, h2⟩ => ⟨h, le_antisymm h1 h2⟩) (fun _ h => h) le_rfl
    · exact h2.mono (fun σ ⟨⟨h, _⟩, h2⟩ => ⟨h, fun e => h2 (e ▸ le_rfl)⟩) (fun _ h => h) le_rfl
  · exact h2.mono (fun σ ⟨h, h2⟩ => ⟨h, fun e => h2 (e ▸ le_rfl)⟩) (fun _ h => h) le_rfl

theorem ifLe {a b : Ex} {s : St} {P Q : (ℕ → ℤ) → Prop} {T : ℕ}
    (hda : a.depth ≤ 16) (hdb : b.depth ≤ 15)
    (hok : ∀ σ, P σ → a.ok W σ ∧ b.ok W σ)
    (h1 : SHT W s (fun σ => P σ ∧ a.eval σ ≤ b.eval σ) Q T)
    (h2 : ∀ σ, P σ → ¬ a.eval σ ≤ b.eval σ → Q σ) :
    SHT W (St.ifLe a b s) P Q (a.size + b.size + (T + 0 + 2)) :=
  ite hda hdb hok h1 ((skip _).mono (fun σ ⟨h, h'⟩ => h2 σ h h') (fun _ h => h) le_rfl)

theorem cost_le {s : St} {P Q : (ℕ → ℤ) → Prop} {T T' : ℕ} (h : SHT W s P Q T) (hT : T ≤ T') :
    SHT W s P Q T' := h.mono (fun _ h => h) (fun _ h => h) hT

end SHT

end KColoringFaster.RAM

namespace KColoringFaster.RAM

/-- Weakest precondition for loop-free statements (`False` for loops). -/
def wp (W : ℕ) : St → ((ℕ → ℤ) → Prop) → (ℕ → ℤ) → Prop
  | .skip, Q => Q
  | .asg i e, Q => fun σ => 16 ≤ i ∧ e.ok W σ ∧ Q (Function.update σ i (e.eval σ))
  | .wr a v, Q => fun σ => a.ok W σ ∧ v.ok W σ ∧ 16 ≤ a.eval σ ∧
      Q (Function.update σ (a.eval σ).toNat (v.eval σ))
  | .seq s1 s2, Q => wp W s1 (wp W s2 Q)
  | .ite a b s1 s2, Q => fun σ => a.ok W σ ∧ b.ok W σ ∧
      (a.eval σ ≤ b.eval σ → wp W s1 Q σ) ∧ (¬ a.eval σ ≤ b.eval σ → wp W s2 Q σ)
  | .loop _ _ _, _ => fun _ => False

/-- Depth side conditions. -/
def St.dok : St → Bool
  | .skip => true
  | .asg _ e => decide (e.depth ≤ 16)
  | .wr a v => decide (a.depth ≤ 16) && decide (v.depth ≤ 15)
  | .seq s1 s2 => s1.dok && s2.dok
  | .ite a b s1 s2 => decide (a.depth ≤ 16) && decide (b.depth ≤ 15) && s1.dok && s2.dok
  | .loop a b s => decide (a.depth ≤ 16) && decide (b.depth ≤ 15) && s.dok

/-- Cost of a loop-free statement. -/
def St.cost : St → ℕ
  | .skip => 0
  | .asg _ e => e.size + 1
  | .wr a v => a.size + v.size + 1
  | .seq s1 s2 => s1.cost + s2.cost
  | .ite a b s1 s2 => a.size + b.size + (s1.cost + s2.cost + 2)
  | .loop _ _ _ => 0

theorem SHT.wp_sound {W : ℕ} : ∀ (s : St) (Q : (ℕ → ℤ) → Prop), s.dok = true →
    SHT W s (wp W s Q) Q s.cost
  | .skip, Q, _ => SHT.skip Q
  | .asg i e, Q, h => by
    simp only [St.dok, decide_eq_true_eq] at h
    exact SHT.asg h (fun σ hσ => hσ)
  | .wr a v, Q, h => by
    simp only [St.dok, Bool.and_eq_true, decide_eq_true_eq] at h
    exact SHT.wr h.1 h.2 (fun σ hσ => hσ)
  | .seq s1 s2, Q, h => by
    simp only [St.dok, Bool.and_eq_true] at h
    exact SHT.seq (wp_sound s1 _ h.1) (wp_sound s2 Q h.2)
  | .ite a b s1 s2, Q, h => by
    simp only [St.dok, Bool.and_eq_true, decide_eq_true_eq] at h
    exact SHT.ite h.1.1.1 h.1.1.2 (fun σ hσ => ⟨hσ.1, hσ.2.1⟩)
      ((wp_sound s1 Q h.1.2).mono (fun σ ⟨hσ, hle⟩ => hσ.2.2.1 hle) (fun _ h => h) le_rfl)
      ((wp_sound s2 Q h.2).mono (fun σ ⟨hσ, hle⟩ => hσ.2.2.2 hle) (fun _ h => h) le_rfl)
  | .loop _ _ _, Q, _ => fun σ hσ => absurd hσ (by simp [wp])

theorem SHT.of_wp {W : ℕ} {s : St} {P Q : (ℕ → ℤ) → Prop} {T : ℕ} (hd : s.dok = true)
    (h : ∀ σ, P σ → wp W s Q σ) (hT : s.cost ≤ T) : SHT W s P Q T :=
  (SHT.wp_sound s Q hd).mono h (fun _ h => h) hT

theorem wp_mono {W : ℕ} : ∀ (s : St) {Q Q' : (ℕ → ℤ) → Prop}, (∀ σ, Q σ → Q' σ) →
    ∀ σ, wp W s Q σ → wp W s Q' σ
  | .skip, _, _, h, σ, hσ => h σ hσ
  | .asg _ _, _, _, h, σ, ⟨h1, h2, h3⟩ => ⟨h1, h2, h _ h3⟩
  | .wr _ _, _, _, h, σ, ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, h _ h4⟩
  | .seq s1 s2, _, _, h, σ, hσ => wp_mono s1 (wp_mono s2 h) σ hσ
  | .ite _ _ s1 s2, _, _, h, σ, ⟨h1, h2, h3, h4⟩ =>
      ⟨h1, h2, fun e => wp_mono s1 h σ (h3 e), fun e => wp_mono s2 h σ (h4 e)⟩
  | .loop _ _ _, _, _, _, _, hσ => hσ

/-- Sequential composition of a list of statements. -/
def St.seqs : List St → St
  | [] => .skip
  | [s] => s
  | s :: l => .seq s (St.seqs l)

/-- Simp lemma for address normalization. -/
theorem zc1 : (1:ℤ) = ((1:ℕ):ℤ) := rfl

end KColoringFaster.RAM



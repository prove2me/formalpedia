-- Prove2me | Definitions.hex_ac.hex_42.Def_KCF_PT_B
-- name    : KCF_PT_B
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T23:47:56.299412+00:00
-- url     : https://prove2.me/theorems/ac42d2f7-7e62-40d2-96d9-651c1e27caaa
-- title:
--   Probabilistic statement language
-- statement:
--   A small structured language of probabilistic statements over the RAM: deterministic statements, coin flips, calls of an arbitrary program as a subroutine, sequencing, conditionals and loops, together with their compilation to RAM code. Expectation triples are lifted to this language, with rules for each construct.
--
--   **Formalization Note** This file is part of a machine-checked library for the RAM model of Section 3.2; it contains definitions together with the supporting lemmas they need, and is sorry-free.
-- source:
--   Zamir et al., k-Coloring is Faster than Computing the Chromatic Number, arXiv:2607.25973, Section 3.2 (Lemma 3.1, decision-to-search for List Coloring), p. 8

import Mathlib
import Definitions.hex_13.hex_2b.Def_KCF_PT_A

open Classical

namespace KColoringFaster.RAM
open CongruencyTU

inductive PS where
  | st (s : St)
  | coin (i : ℕ)
  | call (P : Program)
  | seq (a b : PS)
  | ite (a b : Ex) (s1 s2 : PS)
  | loop (a b : Ex) (s : PS)

def PS.code : PS → Code
  | .st s => s.code
  | .coin i => .seq (.op (.coin 0)) (.op (.copy i 0))
  | .call P => .seq (Code.ofList (simInit P)) (SIM P)
  | .seq a b => .seq a.code b.code
  | .ite a b s1 s2 => .seq (.seq (cexp a 0) (cexp b 1)) (.ite 0 1 s1.code s2.code)
  | .loop a b s => .seq (.seq (cexp a 0) (cexp b 1))
      (.loop 0 1 (.seq s.code (.seq (cexp a 0) (cexp b 1))))

def Inv16 (f : (ℕ → ℤ) → ℝ) : Prop := ∀ r r', A16 r r' → f r = f r'

def Lift (P : (ℕ → ℤ) → Prop) (r : ℕ → ℤ) : Prop := ∃ σ, P σ ∧ A16 σ r

def PSHT (W : ℕ) (s : PS) (P Q : (ℕ → ℤ) → Prop) (f g : (ℕ → ℤ) → ℝ) (K T : ℕ) : Prop :=
  PT W s.code (Lift P) (Lift Q) f g K T

theorem A16.symm {a b : ℕ → ℤ} (h : A16 a b) : A16 b a := fun j hj => (h j hj).symm

theorem A16.trans {a b c : ℕ → ℤ} (h1 : A16 a b) (h2 : A16 b c) : A16 a c :=
  fun j hj => (h1 j hj).trans (h2 j hj)

theorem Inv16.const (a : ℝ) : Inv16 (fun _ => a) := fun _ _ _ => rfl

namespace PSHT

variable {W : ℕ}

theorem mono {s : PS} {P P' Q Q' : (ℕ → ℤ) → Prop} {f f' g g' : (ℕ → ℤ) → ℝ} {K K' T T' : ℕ}
    (h : PSHT W s P Q f g K T) (hP : ∀ σ, P' σ → P σ) (hQ : ∀ σ, Q σ → Q' σ)
    (hf : Inv16 f) (hf' : Inv16 f') (hg : Inv16 g) (hg' : Inv16 g')
    (hff : ∀ σ, Q σ → f σ ≤ f' σ) (hgg : ∀ σ, P' σ → g' σ ≤ g σ) (hK : K ≤ K') (hT : T ≤ T') :
    PSHT W s P' Q' f' g' K' T' := by
  refine (PT.mono h (fun r ⟨σ, h1, h2⟩ => ⟨σ, hP σ h1, h2⟩) (fun r ⟨σ, h1, h2⟩ => ⟨σ, hQ σ h1, h2⟩)
    ?_ ?_ hT).coinsK hK
  · rintro r ⟨σ, h1, h2⟩
    rw [← hf σ r h2, ← hf' σ r h2]; exact hff σ h1
  · rintro r ⟨σ, h1, h2⟩
    rw [← hg σ r h2, ← hg' σ r h2]; exact hgg σ h1

theorem seq {a b : PS} {P R Q : (ℕ → ℤ) → Prop} {f h g : (ℕ → ℤ) → ℝ} {K1 K2 T1 T2 : ℕ}
    (h1 : PSHT W a P R h g K1 T1) (h2 : PSHT W b R Q f h K2 T2) :
    PSHT W (.seq a b) P Q f g (K1 + K2) (T1 + T2) := PT.seq h1 h2

theorem st {s : St} {P Q : (ℕ → ℤ) → Prop} {f g : (ℕ → ℤ) → ℝ} {T : ℕ}
    (h : ∀ σ0, P σ0 → SHT W s (· = σ0) (fun σ => Q σ ∧ g σ0 ≤ f σ) T)
    (hf : Inv16 f) (hg : Inv16 g) : PSHT W (.st s) P Q f g 0 T := by
  apply PT.of_HT
  rintro r0 ⟨σ0, hP, hA⟩
  refine ((h σ0 hP σ0 rfl).pre (fun r e => by rw [e]; exact hA)).post ?_
  rintro r ⟨σ', ⟨hq, hle⟩, hA'⟩
  exact ⟨⟨σ', hq, hA'⟩, by rw [← hg σ0 r0 hA, ← hf σ' r hA']; exact hle⟩

theorem st' {s : St} {P Q : (ℕ → ℤ) → Prop} {f : (ℕ → ℤ) → ℝ} {T : ℕ}
    (h : SHT W s P Q T) (hf : Inv16 f) (hpres : ∀ σ0, P σ0 → SHT W s (· = σ0) (fun σ => f σ0 ≤ f σ) T) :
    PSHT W (.st s) P Q f f 0 T := by
  apply st _ hf hf
  intro σ0 hP σ hσ
  subst hσ
  intro c m hm
  obtain ⟨m', e, ⟨σ1, hq, hA1⟩, hc, hk⟩ := h σ hP c m hm
  obtain ⟨m'', e', ⟨σ2, hf2, hA2⟩, _, _⟩ := hpres σ hP σ rfl c m hm
  have := Exec.det e e'
  subst this
  refine ⟨m', e, ⟨σ1, ⟨hq, ?_⟩, hA1⟩, hc, hk⟩
  rw [hf σ1 m'.reg hA1, ← hf σ2 m'.reg hA2]; exact hf2

theorem of_cexp01 (a b : Ex) (Pσ : (ℕ → ℤ) → Prop) (g : (ℕ → ℤ) → ℝ) (hg : Inv16 g)
    (hda : a.depth ≤ 16) (hdb : b.depth ≤ 15) (hok : ∀ σ, Pσ σ → a.ok W σ ∧ b.ok W σ) :
    PT W (.seq (cexp a 0) (cexp b 1)) (Lift Pσ)
      (fun r => ∃ σ, Pσ σ ∧ A16 σ r ∧ r 0 = a.eval σ ∧ r 1 = b.eval σ) g g 0 (a.size + b.size) := by
  apply PT.of_HT
  rintro r0 ⟨σ, hP, hA⟩
  obtain ⟨hoa, hob⟩ := hok σ hP
  refine ((SHT.cexp01 a b σ hda hdb hoa hob).pre (fun r e => by rw [e]; exact hA)).post ?_
  rintro r ⟨hA', h0, h1⟩
  exact ⟨⟨σ, hP, hA', h0, h1⟩, le_of_eq (hg _ _ (hA.symm.trans hA'))⟩

theorem ite {a b : Ex} {s1 s2 : PS} {P Q : (ℕ → ℤ) → Prop} {f g : (ℕ → ℤ) → ℝ} {K T1 T2 : ℕ}
    (hg : Inv16 g)
    (hda : a.depth ≤ 16) (hdb : b.depth ≤ 15) (hok : ∀ σ, P σ → a.ok W σ ∧ b.ok W σ)
    (h1 : PSHT W s1 (fun σ => P σ ∧ a.eval σ ≤ b.eval σ) Q f g K T1)
    (h2 : PSHT W s2 (fun σ => P σ ∧ ¬ a.eval σ ≤ b.eval σ) Q f g K T2) :
    PSHT W (.ite a b s1 s2) P Q f g K (a.size + b.size + (T1 + T2 + 2)) := by
  have h0 := of_cexp01 a b P g hg hda hdb hok
  have hi : PT W (.ite 0 1 s1.code s2.code)
      (fun r => ∃ σ, P σ ∧ A16 σ r ∧ r 0 = a.eval σ ∧ r 1 = b.eval σ) (Lift Q) f g K
      (T1 + T2 + 2) := by
    apply PT.ite
    · exact PT.mono h1 (fun r ⟨⟨σ, hP, hA, e0, e1⟩, hle⟩ => ⟨σ, ⟨hP, by rw [← e0, ← e1]; exact hle⟩, hA⟩)
        (fun _ h => h) (fun _ _ => le_rfl) (fun _ _ => le_rfl) le_rfl
    · exact PT.mono h2 (fun r ⟨⟨σ, hP, hA, e0, e1⟩, hle⟩ => ⟨σ, ⟨hP, by rw [← e0, ← e1]; exact hle⟩, hA⟩)
        (fun _ h => h) (fun _ _ => le_rfl) (fun _ _ => le_rfl) le_rfl
  have := PT.seq h0 hi
  rw [Nat.zero_add] at this
  exact this

theorem loop {a b : Ex} {s : PS} (Inv : ℕ → (ℕ → ℤ) → Prop) (g : ℕ → (ℕ → ℤ) → ℝ) {Kb Tb : ℕ}
    (hda : a.depth ≤ 16) (hdb : b.depth ≤ 15)
    (hok : ∀ k σ, Inv k σ → a.ok W σ ∧ b.ok W σ)
    (hstop : ∀ σ, Inv 0 σ → ¬ a.eval σ ≤ b.eval σ)
    (hgo : ∀ k σ, Inv (k + 1) σ → a.eval σ ≤ b.eval σ)
    (hg : ∀ k, Inv16 (g k))
    (hbody : ∀ k, PSHT W s (Inv (k + 1)) (Inv k) (g k) (g (k + 1)) Kb Tb) (k : ℕ) :
    PSHT W (.loop a b s) (Inv k) (Inv 0) (g 0) (g k) (k * Kb)
      (a.size + b.size + (k * (Tb + (a.size + b.size) + 2) + 2)) := by
  let I' : ℕ → (ℕ → ℤ) → Prop := fun k r =>
    ∃ σ, Inv k σ ∧ A16 σ r ∧ r 0 = a.eval σ ∧ r 1 = b.eval σ
  have hb : ∀ k, PT W (.seq s.code (.seq (cexp a 0) (cexp b 1))) (I' (k + 1)) (I' k) (g k)
      (g (k + 1)) Kb (Tb + (a.size + b.size)) := by
    intro k
    have h1 : PT W s.code (I' (k + 1)) (Lift (Inv k)) (g k) (g (k + 1)) Kb Tb :=
      PT.mono (hbody k) (fun r ⟨σ, hI, hA, _, _⟩ => ⟨σ, hI, hA⟩) (fun _ h => h) (fun _ _ => le_rfl)
        (fun _ _ => le_rfl) le_rfl
    have h2 := of_cexp01 a b (Inv k) (g k) (hg k) hda hdb (hok k)
    exact (PT.seq h1 h2).coinsK (by omega)
  have hl := PT.loop (x := 0) (y := 1) I' g
    (fun r ⟨σ, hI, _, h0, h1⟩ => by rw [h0, h1]; exact hstop σ hI)
    (fun k r ⟨σ, hI, _, h0, h1⟩ => by rw [h0, h1]; exact hgo k σ hI) hb k
  have h0 := of_cexp01 a b (Inv k) (g k) (hg k) hda hdb (hok k)
  have := PT.seq h0 (PT.mono (Q' := Lift (Inv 0)) (P' := I' k) (f' := g 0) (g' := g k) hl
    (fun _ h => h) (by rintro r ⟨σ, hI, hA, _⟩; exact ⟨σ, hI, hA⟩)
    (fun _ _ => le_rfl) (fun _ _ => le_rfl) le_rfl)
  rw [Nat.zero_add] at this
  exact this

end PSHT

end KColoringFaster.RAM



-- Prove2me | Definitions.hex_e2.hex_02.Def_KCF_RAM_Stmt
-- name    : KCF_RAM_Stmt
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T18:18:45.742748+00:00
-- url     : https://prove2.me/theorems/e202765c-edfa-4e0d-bac8-101c2c61b232
-- title:
--   A statement language over abstract register files
-- statement:
--   A statement language for RAM programs: expressions (constants, variables, $+$, $-$, $\times$, division, modulus, memory reads) and statements (assignment, memory write, sequencing, conditional on $a \le b$, while loop on $a \le b$), compiled to structured RAM code with registers $0, \dots, 15$ used as scratch.
--
--   Statement-level Hoare triples $\mathrm{SHT}_W(s, P, Q, T)$ are stated over abstract register files that agree with the machine on all addresses $\ge 16$. The rules for every construct are proved, with explicit cost bounds and word-size side conditions.
--
--   **Formalization Note** This file is part of a machine-checked library; it contains definitions together with the supporting lemmas they need, and is sorry-free.
-- source:
--   Infrastructure for the CongruencyTU RAM model used by the mission's algorithmic statements (Definitions.Def_KColoringFaster_ListBootstrap_Algorithms: DetPolyComputes, RunBounded, outputAfter).

import Mathlib
import Definitions.hex_e6.hex_47.Def_KCF_RAM_Hoare

open Classical

/-! # A statement layer: expressions compiled through scratch registers `0..15`

Registers `0..15` are compiler scratch. Program variables live in registers `≥ 16`, heap cells
are registers at computed addresses `≥ 16`. Hoare triples `SHT` are stated over *abstract* register
files: a concrete file only has to agree with the abstract one on registers `≥ 16`. -/

namespace KColoringFaster.RAM

open CongruencyTU

inductive Ex where
  | c (z : ℤ)
  | v (i : ℕ)
  | add (a b : Ex)
  | sub (a b : Ex)
  | mul (a b : Ex)
  | div (a b : Ex)
  | mod (a b : Ex)
  | rd (a : Ex)

namespace Ex

def eval (r : ℕ → ℤ) : Ex → ℤ
  | c z => z
  | v i => r i
  | add a b => eval r a + eval r b
  | sub a b => eval r a - eval r b
  | mul a b => eval r a * eval r b
  | div a b => eval r a / eval r b
  | mod a b => eval r a % eval r b
  | rd a => r (eval r a).toNat

/-- Well-formed and width-safe in `r`. -/
def ok (W : ℕ) (r : ℕ → ℤ) : Ex → Prop
  | c z => z.natAbs < 2 ^ W
  | v i => 16 ≤ i
  | add a b => ok W r a ∧ ok W r b ∧ (eval r a + eval r b).natAbs < 2 ^ W
  | sub a b => ok W r a ∧ ok W r b ∧ (eval r a - eval r b).natAbs < 2 ^ W
  | mul a b => ok W r a ∧ ok W r b ∧ (eval r a * eval r b).natAbs < 2 ^ W
  | div a b => ok W r a ∧ ok W r b ∧ (eval r a / eval r b).natAbs < 2 ^ W
  | mod a b => ok W r a ∧ ok W r b ∧ (eval r a % eval r b).natAbs < 2 ^ W
  | rd a => ok W r a ∧ 16 ≤ eval r a

def size : Ex → ℕ
  | c _ => 1
  | v _ => 1
  | add a b => size a + size b + 1
  | sub a b => size a + size b + 1
  | mul a b => size a + size b + 1
  | div a b => size a + size b + 1
  | mod a b => size a + size b + 1
  | rd a => size a + 1

def depth : Ex → ℕ
  | c _ => 1
  | v _ => 1
  | add a b => max (depth a) (depth b + 1)
  | sub a b => max (depth a) (depth b + 1)
  | mul a b => max (depth a) (depth b + 1)
  | div a b => max (depth a) (depth b + 1)
  | mod a b => max (depth a) (depth b + 1)
  | rd a => depth a

theorem one_le_depth : ∀ e : Ex, 1 ≤ e.depth
  | c _ => le_rfl
  | v _ => le_rfl
  | add a _ => le_max_of_le_left (one_le_depth a)
  | sub a _ => le_max_of_le_left (one_le_depth a)
  | mul a _ => le_max_of_le_left (one_le_depth a)
  | div a _ => le_max_of_le_left (one_le_depth a)
  | mod a _ => le_max_of_le_left (one_le_depth a)
  | rd a => one_le_depth a

/-- Evaluation only reads registers `≥ 16`. -/
theorem congr (W : ℕ) {r r' : ℕ → ℤ} (h : ∀ j, 16 ≤ j → r j = r' j) :
    ∀ e : Ex, ok W r e → eval r' e = eval r e ∧ ok W r' e
  | c _, h1 => ⟨rfl, h1⟩
  | v i, h1 => ⟨(h i h1).symm, h1⟩
  | add a b, ⟨ha, hb, hw⟩ => by
    obtain ⟨ea, oa⟩ := congr W h a ha; obtain ⟨eb, ob⟩ := congr W h b hb
    exact ⟨by simp [eval, ea, eb], oa, ob, by simpa [ea, eb] using hw⟩
  | sub a b, ⟨ha, hb, hw⟩ => by
    obtain ⟨ea, oa⟩ := congr W h a ha; obtain ⟨eb, ob⟩ := congr W h b hb
    exact ⟨by simp [eval, ea, eb], oa, ob, by simpa [ea, eb] using hw⟩
  | mul a b, ⟨ha, hb, hw⟩ => by
    obtain ⟨ea, oa⟩ := congr W h a ha; obtain ⟨eb, ob⟩ := congr W h b hb
    exact ⟨by simp [eval, ea, eb], oa, ob, by simpa [ea, eb] using hw⟩
  | div a b, ⟨ha, hb, hw⟩ => by
    obtain ⟨ea, oa⟩ := congr W h a ha; obtain ⟨eb, ob⟩ := congr W h b hb
    exact ⟨by simp [eval, ea, eb], oa, ob, by simpa [ea, eb] using hw⟩
  | mod a b, ⟨ha, hb, hw⟩ => by
    obtain ⟨ea, oa⟩ := congr W h a ha; obtain ⟨eb, ob⟩ := congr W h b hb
    exact ⟨by simp [eval, ea, eb], oa, ob, by simpa [ea, eb] using hw⟩
  | rd a, ⟨ha, h16⟩ => by
    obtain ⟨ea, oa⟩ := congr W h a ha
    refine ⟨?_, oa, by rw [ea]; exact h16⟩
    simp only [eval, ea]; exact (h _ (by omega)).symm

end Ex

/-- Compile `e` into scratch register `t`, using scratch registers `t, t+1, …`. -/
def cexp : Ex → ℕ → Code
  | .c z, t => .op (.const t z)
  | .v i, t => .op (.copy t i)
  | .add a b, t => .seq (cexp a t) (.seq (cexp b (t + 1)) (.op (.add t t (t + 1))))
  | .sub a b, t => .seq (cexp a t) (.seq (cexp b (t + 1)) (.op (.sub t t (t + 1))))
  | .mul a b, t => .seq (cexp a t) (.seq (cexp b (t + 1)) (.op (.mul t t (t + 1))))
  | .div a b, t => .seq (cexp a t) (.seq (cexp b (t + 1)) (.op (.div t t (t + 1))))
  | .mod a b, t => .seq (cexp a t) (.seq (cexp b (t + 1)) (.op (.mod t t (t + 1))))
  | .rd a, t => .seq (cexp a t) (.op (.load t t))

/-- Agreement below `t` and from `16` on. -/
def Agr (t : ℕ) (a b : ℕ → ℤ) : Prop := ∀ j, (j < t ∨ 16 ≤ j) → a j = b j

theorem HT.exists_pre {W : ℕ} {α : Type*} {a : Code} {P : α → (ℕ → ℤ) → Prop}
    {Q : (ℕ → ℤ) → Prop} {T : ℕ} (h : ∀ x, HT W a (P x) Q T) :
    HT W a (fun r => ∃ x, P x r) Q T := by
  intro c m ⟨x, hx⟩; exact h x c m hx

theorem allBnd_upd_lt {W : ℕ} {r : ℕ → ℤ} (d : ℕ) (v : ℤ) (hv : v.natAbs < 2 ^ W) :
    AllBnd W r → AllBnd W (Function.update r d v) :=
  fun h => allBnd_update h d v (Nat.size_le.mpr hv)

theorem cexp_bin (W : ℕ) (a b : Ex) (t : ℕ) (σ : ℕ → ℤ) (mk : ℕ → ℕ → ℕ → Instr)
    (f : ℤ → ℤ → ℤ) (hmk : ∀ d x y r, HT.regOp (mk d x y) r = Function.update r d (f (r x) (r y)))
    (hdet : ∀ d x y, HT.isDet (mk d x y) = true)
    (ht : t + 1 + b.depth ≤ 16) (hw : (f (a.eval σ) (b.eval σ)).natAbs < 2 ^ W)
    (ha : HT W (cexp a t) (fun r => Agr t σ r) (fun r => Agr t σ r ∧ r t = a.eval σ) a.size)
    (hb : ∀ σ' : ℕ → ℤ, (∀ j, 16 ≤ j → σ j = σ' j) →
      HT W (cexp b (t + 1)) (fun r => Agr (t + 1) σ' r)
        (fun r => Agr (t + 1) σ' r ∧ r (t + 1) = b.eval σ) b.size) :
    HT W (.seq (cexp a t) (.seq (cexp b (t + 1)) (.op (mk t t (t + 1)))))
      (fun r => Agr t σ r) (fun r => Agr t σ r ∧ r t = f (a.eval σ) (b.eval σ))
      (a.size + b.size + 1) := by
  have h2 : HT W (cexp b (t + 1)) (fun r => Agr t σ r ∧ r t = a.eval σ)
      (fun r => Agr t σ r ∧ r t = a.eval σ ∧ r (t + 1) = b.eval σ) b.size := by
    apply HT.of_forall
    rintro r1 ⟨h1, h1t⟩
    refine (hb r1 (fun j hj => h1 j (Or.inr hj))).mono (fun r hr j _ => by rw [hr]) ?_ le_rfl
    rintro r ⟨hr, hrt⟩
    refine ⟨fun j hj => (h1 j hj).trans (hr j (by omega)), ?_, hrt⟩
    rw [← hr t (by omega), h1t]
  have h3 : HT W (.op (mk t t (t + 1))) (fun r => Agr t σ r ∧ r t = a.eval σ ∧ r (t + 1) = b.eval σ)
      (fun r => Agr t σ r ∧ r t = f (a.eval σ) (b.eval σ)) 1 := by
    apply HT.op (hdet _ _ _)
    · rintro r ⟨hr, h1, h2⟩
      rw [hmk]
      refine ⟨fun j hj => ?_, by simp [h1, h2]⟩
      rw [Function.update_of_ne (by omega)]; exact hr j hj
    · rintro r ⟨_, h1, h2⟩ hb'
      rw [hmk]; exact allBnd_upd_lt _ _ (by rw [h1, h2]; exact hw) hb'
  exact (ha.seq (h2.seq h3)).cost (by omega)

theorem cexp_ht (W : ℕ) : ∀ (e : Ex) (t : ℕ) (σ : ℕ → ℤ), t + e.depth ≤ 16 → e.ok W σ →
    HT W (cexp e t) (fun r => Agr t σ r) (fun r => Agr t σ r ∧ r t = e.eval σ) e.size
  | .c z, t, σ, ht, hok => by
    apply HT.op (by rfl)
    · intro r hr
      refine ⟨fun j hj => ?_, by simp [HT.regOp, Ex.eval]⟩
      simp only [HT.regOp]; rw [Function.update_of_ne (by simp [Ex.depth] at ht; omega)]; exact hr j hj
    · intro r _ hb; exact allBnd_upd_lt _ _ hok hb
  | .v i, t, σ, ht, hok => by
    apply HT.op (by rfl)
    · intro r hr
      refine ⟨fun j hj => ?_, by simp [HT.regOp, Ex.eval, hr i (Or.inr hok)]⟩
      simp only [HT.regOp]; rw [Function.update_of_ne (by simp [Ex.depth] at ht; omega)]; exact hr j hj
    · intro r _ hb; exact allBnd_regOp_auto _ r hb (Or.inl ⟨_, _, rfl⟩)
  | .add a b, t, σ, ht, ⟨ha, hb, hw⟩ => by
    simp only [Ex.depth] at ht
    exact cexp_bin W a b t σ .add (· + ·) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) (by omega) hw
      (cexp_ht W a t σ (by omega) ha)
      (fun σ' h => (cexp_ht W b (t+1) σ' (by omega) (Ex.congr W h b hb).2).post
        (fun r hr => ⟨hr.1, by rw [hr.2, (Ex.congr W h b hb).1]⟩))
  | .sub a b, t, σ, ht, ⟨ha, hb, hw⟩ => by
    simp only [Ex.depth] at ht
    exact cexp_bin W a b t σ .sub (· - ·) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) (by omega) hw
      (cexp_ht W a t σ (by omega) ha)
      (fun σ' h => (cexp_ht W b (t+1) σ' (by omega) (Ex.congr W h b hb).2).post
        (fun r hr => ⟨hr.1, by rw [hr.2, (Ex.congr W h b hb).1]⟩))
  | .mul a b, t, σ, ht, ⟨ha, hb, hw⟩ => by
    simp only [Ex.depth] at ht
    exact cexp_bin W a b t σ .mul (· * ·) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) (by omega) hw
      (cexp_ht W a t σ (by omega) ha)
      (fun σ' h => (cexp_ht W b (t+1) σ' (by omega) (Ex.congr W h b hb).2).post
        (fun r hr => ⟨hr.1, by rw [hr.2, (Ex.congr W h b hb).1]⟩))
  | .div a b, t, σ, ht, ⟨ha, hb, hw⟩ => by
    simp only [Ex.depth] at ht
    exact cexp_bin W a b t σ .div (· / ·) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) (by omega) hw
      (cexp_ht W a t σ (by omega) ha)
      (fun σ' h => (cexp_ht W b (t+1) σ' (by omega) (Ex.congr W h b hb).2).post
        (fun r hr => ⟨hr.1, by rw [hr.2, (Ex.congr W h b hb).1]⟩))
  | .mod a b, t, σ, ht, ⟨ha, hb, hw⟩ => by
    simp only [Ex.depth] at ht
    exact cexp_bin W a b t σ .mod (· % ·) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) (by omega) hw
      (cexp_ht W a t σ (by omega) ha)
      (fun σ' h => (cexp_ht W b (t+1) σ' (by omega) (Ex.congr W h b hb).2).post
        (fun r hr => ⟨hr.1, by rw [hr.2, (Ex.congr W h b hb).1]⟩))
  | .rd a, t, σ, ht, ⟨ha, h16⟩ => by
    simp only [Ex.depth] at ht
    have h1 := cexp_ht W a t σ ht ha
    have h2 : HT W (.op (.load t t)) (fun r => Agr t σ r ∧ r t = a.eval σ)
        (fun r => Agr t σ r ∧ r t = (Ex.rd a).eval σ) 1 := by
      apply HT.op (by rfl)
      · rintro r ⟨hr, hrt⟩
        have := Ex.one_le_depth a
        refine ⟨fun j hj => ?_, ?_⟩
        · simp only [HT.regOp]; rw [Function.update_of_ne (by omega)]; exact hr j hj
        · simp only [HT.regOp, Function.update_self, hrt, Ex.eval]
          exact (hr _ (Or.inr (by omega))).symm
      · intro r _ hb; exact allBnd_regOp_auto _ r hb (Or.inr (Or.inl ⟨_, _, rfl⟩))
    exact (h1.seq h2).cost (by simp [Ex.size])

/-! ## Statements -/

inductive St where
  | skip
  | asg (i : ℕ) (e : Ex)
  | wr (a v : Ex)
  | seq (s1 s2 : St)
  | ite (a b : Ex) (s1 s2 : St)
  | loop (a b : Ex) (s : St)

namespace St

def code : St → Code
  | skip => .skip
  | asg i e => .seq (cexp e 0) (.op (.copy i 0))
  | wr a v => .seq (.seq (cexp a 0) (cexp v 1)) (.op (.store 0 1))
  | seq s1 s2 => .seq s1.code s2.code
  | ite a b s1 s2 => .seq (.seq (cexp a 0) (cexp b 1)) (.ite 0 1 s1.code s2.code)
  | loop a b s => .seq (.seq (cexp a 0) (cexp b 1))
      (.loop 0 1 (.seq s.code (.seq (cexp a 0) (cexp b 1))))

end St

/-- Agreement from register `16` on. -/
def A16 (a b : ℕ → ℤ) : Prop := ∀ j, 16 ≤ j → a j = b j

/-- Statement-level Hoare triple over abstract register files. -/
def SHT (W : ℕ) (s : St) (P Q : (ℕ → ℤ) → Prop) (T : ℕ) : Prop :=
  ∀ σ, P σ → HT W s.code (A16 σ) (fun r => ∃ σ', Q σ' ∧ A16 σ' r) T

namespace SHT

variable {W : ℕ}

theorem mono {s : St} {P P' Q Q' : (ℕ → ℤ) → Prop} {T T' : ℕ} (h : SHT W s P Q T)
    (hP : ∀ σ, P' σ → P σ) (hQ : ∀ σ, Q σ → Q' σ) (hT : T ≤ T') : SHT W s P' Q' T' := by
  intro σ hσ
  exact (h σ (hP σ hσ)).mono (fun _ h => h) (fun r ⟨σ', h1, h2⟩ => ⟨σ', hQ σ' h1, h2⟩) hT

theorem skip (P : (ℕ → ℤ) → Prop) : SHT W .skip P P 0 := by
  intro σ hσ
  exact (HT.skip _).post (fun r hr => ⟨σ, hσ, hr⟩)

theorem seq {s1 s2 : St} {P R Q : (ℕ → ℤ) → Prop} {T1 T2 : ℕ} (h1 : SHT W s1 P R T1)
    (h2 : SHT W s2 R Q T2) : SHT W (.seq s1 s2) P Q (T1 + T2) := by
  intro σ hσ
  exact (h1 σ hσ).seq (HT.exists_pre fun σ' => by
    show HT W s2.code (fun r => R σ' ∧ A16 σ' r) _ T2
    apply HT.of_forall; rintro r0 ⟨hR, _⟩
    exact (h2 σ' hR).pre (fun r hr => by rw [hr]; assumption))

theorem cexp0 (e : Ex) (σ : ℕ → ℤ) (hd : e.depth ≤ 16) (hok : e.ok W σ) :
    HT W (cexp e 0) (A16 σ) (fun r => A16 σ r ∧ r 0 = e.eval σ) e.size :=
  (cexp_ht W e 0 σ (by omega) hok).mono (fun r hr j hj => hr j (by omega))
    (fun r hr => ⟨fun j hj => hr.1 j (Or.inr hj), hr.2⟩) le_rfl

theorem cexp01 (a b : Ex) (σ : ℕ → ℤ) (hda : a.depth ≤ 16) (hdb : b.depth ≤ 15)
    (hoa : a.ok W σ) (hob : b.ok W σ) :
    HT W (.seq (cexp a 0) (cexp b 1)) (A16 σ)
      (fun r => A16 σ r ∧ r 0 = a.eval σ ∧ r 1 = b.eval σ) (a.size + b.size) := by
  refine (cexp0 a σ hda hoa).seq ?_
  apply HT.of_forall
  rintro r1 ⟨h1, h10⟩
  refine ((cexp_ht W b 1 r1 (by omega) (Ex.congr W h1 b hob).2).mono
    (fun r hr j _ => by rw [hr]) ?_ le_rfl)
  rintro r ⟨hr, hr1⟩
  refine ⟨fun j hj => (h1 j hj).trans (hr j (Or.inr hj)), ?_, ?_⟩
  · rw [← hr 0 (Or.inl (by omega)), h10]
  · rw [hr1, (Ex.congr W h1 b hob).1]

theorem asg {i : ℕ} {e : Ex} {P Q : (ℕ → ℤ) → Prop} (hd : e.depth ≤ 16)
    (h : ∀ σ, P σ → 16 ≤ i ∧ e.ok W σ ∧ Q (Function.update σ i (e.eval σ))) :
    SHT W (.asg i e) P Q (e.size + 1) := by
  intro σ hσ
  obtain ⟨hi, hok, hQ⟩ := h σ hσ
  refine (cexp0 e σ hd hok).seq ?_
  apply HT.op (by rfl)
  · rintro r ⟨hr, h0⟩
    refine ⟨_, hQ, fun j hj => ?_⟩
    simp only [HT.regOp]
    by_cases hji : j = i
    · subst hji; simp [h0]
    · rw [Function.update_of_ne hji, Function.update_of_ne hji]; exact hr j hj
  · intro r _ hb; exact allBnd_regOp_auto _ r hb (Or.inl ⟨_, _, rfl⟩)

theorem wr {a v : Ex} {P Q : (ℕ → ℤ) → Prop} (hda : a.depth ≤ 16) (hdv : v.depth ≤ 15)
    (h : ∀ σ, P σ → a.ok W σ ∧ v.ok W σ ∧ 16 ≤ a.eval σ ∧
      Q (Function.update σ (a.eval σ).toNat (v.eval σ))) :
    SHT W (.wr a v) P Q (a.size + v.size + 1) := by
  intro σ hσ
  obtain ⟨hoa, hov, h16, hQ⟩ := h σ hσ
  have h12 := cexp01 a v σ hda hdv hoa hov
  refine h12.seq ?_
  apply HT.op (by rfl)
  · rintro r ⟨hr, h0, h1⟩
    refine ⟨_, hQ, fun j hj => ?_⟩
    simp only [HT.regOp, h0, h1]
    by_cases hji : j = (a.eval σ).toNat
    · subst hji; simp
    · rw [Function.update_of_ne hji, Function.update_of_ne hji]; exact hr j hj
  · intro r _ hb; exact allBnd_regOp_auto _ r hb (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩)))

theorem ite {a b : Ex} {s1 s2 : St} {P Q : (ℕ → ℤ) → Prop} {T1 T2 : ℕ}
    (hda : a.depth ≤ 16) (hdb : b.depth ≤ 15)
    (hok : ∀ σ, P σ → a.ok W σ ∧ b.ok W σ)
    (h1 : SHT W s1 (fun σ => P σ ∧ a.eval σ ≤ b.eval σ) Q T1)
    (h2 : SHT W s2 (fun σ => P σ ∧ ¬ a.eval σ ≤ b.eval σ) Q T2) :
    SHT W (.ite a b s1 s2) P Q (a.size + b.size + (T1 + T2 + 2)) := by
  intro σ hσ
  obtain ⟨hoa, hob⟩ := hok σ hσ
  refine (cexp01 a b σ hda hdb hoa hob).seq ?_
  apply HT.ite (T1 := T1) (T2 := T2)
  · apply HT.of_forall; rintro r0 ⟨⟨hr, h0, h1'⟩, hle⟩
    exact (h1 σ ⟨hσ, by rw [← h0, ← h1']; exact hle⟩).pre (fun r e => by rw [e]; exact hr)
  · apply HT.of_forall; rintro r0 ⟨⟨hr, h0, h1'⟩, hle⟩
    exact (h2 σ ⟨hσ, by rw [← h0, ← h1']; exact hle⟩).pre (fun r e => by rw [e]; exact hr)
  · omega
  · omega

theorem loop {a b : Ex} {s : St} (Inv : ℕ → (ℕ → ℤ) → Prop) {Tb : ℕ}
    (hda : a.depth ≤ 16) (hdb : b.depth ≤ 15)
    (hok : ∀ k σ, Inv k σ → a.ok W σ ∧ b.ok W σ)
    (hstop : ∀ σ, Inv 0 σ → ¬ a.eval σ ≤ b.eval σ)
    (hgo : ∀ k σ, Inv (k + 1) σ → a.eval σ ≤ b.eval σ)
    (hbody : ∀ k, SHT W s (Inv (k + 1)) (Inv k) Tb) (k : ℕ) :
    SHT W (.loop a b s) (Inv k) (Inv 0)
      (a.size + b.size + (k * (Tb + (a.size + b.size) + 2) + 2)) := by
  intro σ hσ
  obtain ⟨hoa, hob⟩ := hok k σ hσ
  let I' : ℕ → (ℕ → ℤ) → Prop := fun k r =>
    ∃ σ, Inv k σ ∧ A16 σ r ∧ r 0 = a.eval σ ∧ r 1 = b.eval σ
  have hl := HT.loop (W := W) (x := 0) (y := 1) (Tb := Tb + (a.size + b.size))
    (body := .seq s.code (.seq (cexp a 0) (cexp b 1))) I'
    (fun r ⟨σ, hI, _, h0, h1⟩ => by rw [h0, h1]; exact hstop σ hI)
    (fun k r ⟨σ, hI, _, h0, h1⟩ => by rw [h0, h1]; exact hgo k σ hI)
    (fun k => by
      apply HT.exists_pre; intro σ1
      apply HT.of_forall; rintro r0 ⟨hI, hA, _, _⟩
      refine ((hbody k σ1 hI).pre (fun r e => by rw [e]; exact hA)).seq (T2 := a.size + b.size) ?_
      apply HT.exists_pre; intro σ2
      apply HT.of_forall; rintro r1 ⟨hI2, hA2⟩
      obtain ⟨hoa2, hob2⟩ := hok k σ2 hI2
      exact ((cexp01 a b σ2 hda hdb hoa2 hob2).pre (fun r e => by rw [e]; exact hA2)).post
        (fun r ⟨hA3, h0, h1⟩ => ⟨σ2, hI2, hA3, h0, h1⟩)) k
  refine (cexp01 a b σ hda hdb hoa hob).seq ?_
  refine (hl.mono (fun r ⟨hA, h0, h1⟩ => ⟨σ, hσ, hA, h0, h1⟩)
    (fun r ⟨σ', hI, hA, _⟩ => ⟨σ', hI, hA⟩) le_rfl)

end SHT

end KColoringFaster.RAM



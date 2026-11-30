-- Prove2me | Definitions.hex_28.hex_af.Def_KCF_ZBX_2
-- name    : KCF_ZBX_2
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T04:38:24.998218+00:00
-- url     : https://prove2.me/theorems/28af340c-845f-4bf8-abb8-7ae758486129
-- title:
--   Zamir's bounded-degree list colouring: residual tests and zeta-table rows
-- statement:
--   RAM phases of Zamir's algorithm for a fixed precolouring $t$ of $V_0$: properness of the precolouring, residual-list membership and nonemptiness, the colour masks $D_j\subseteq U$ and $S_j\subseteq S'$ of each colour $j$, the list $T(x)$ of members of $S'$ adjacent to a subset $x\subseteq U$, and the initialisation and zeta-transform steps of one row of the per-colour table $Z_j(T,V)$ over pairs with $T\subseteq T(V)$. Each phase is specified by a Hoare triple with an explicit cost.
--
--   **Formalization Note** This file is part of a machine-checked library for the RAM-model algorithm of Theorem 3.5; it bundles definitions together with the supporting lemmas they need, and is sorry-free.
-- source:
--   Zamir, Breaking the 2^n barrier for 5-coloring and 6-coloring (ICALP 2021), Theorem 1.3, as Theorem 3.5 of Zamir et al., k-Coloring is Faster than Computing the Chromatic Number, arXiv:2607.25973, p. 10

import Mathlib
import Definitions.hex_06.hex_ec.Def_KCF_ZBX_1

section
open Classical

namespace KColoringFaster.ZB
open KColoringFaster.ListBootstrap KColoringFaster.ListBootstrap.Enc KColoringFaster.RAM KColoringFaster.TB

theorem sum_bits_lt {f : ℕ → ℤ} (h : ∀ i, B01 (f i)) (k : ℕ) :
    0 ≤ ∑ i ∈ Finset.range k, f i * 2 ^ i ∧ ∑ i ∈ Finset.range k, f i * 2 ^ i < 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    rcases h k with hk | hk <;> rw [hk] <;> constructor <;> nlinarith [pow_pos (two_pos : (0:ℤ) < 2) k]

variable (cx : Cx) (Δ' d : ℕ)

noncomputable def hasc (t u p : ℕ) : ℤ :=
  ∑ e ∈ Finset.range (NE cx.I), eqZ (own cx.I e) u * eqZ (val cx.I e) (val cx.I p) * rff cx Δ' d t e

noncomputable def hasf (t u p : ℕ) : ℤ := if 1 ≤ hasc cx Δ' d t u p then 1 else 0

def SHas (a : ℕ) : Prop := a = 37 ∨ a = 39 ∨ a = 40 ∨ a = 41 ∨ a = 44

noncomputable def HASc (N : ℕ) : ℕ := 2 + forCost N 1 85 + 8

theorem has_ht {C D : ℕ} (hRm : Room cx C D) (σ0 : ℕ → ℤ) (hB0 : Base cx σ0) (t u p : ℕ)
    (hu : u < cx.I.n) (hp : p < NE cx.I) (h38 : σ0 38 = u) (h35 : σ0 35 = p) (h23 : σ0 23 = NE cx.I)
    (hown : ∀ e < NE cx.I, σ0 (cx.ar 11 e) = own cx.I e)
    (hcol : ∀ e < NE cx.I, σ0 (cx.ar 12 e) = val cx.I e)
    (hrf : Arr cx 24 (NE cx.I) (rff cx Δ' d t) σ0) :
    SHT cx.W HAS (· = σ0) (fun σ => Fr σ0 SHas σ ∧ σ 40 = hasf cx Δ' d t u p) (HASc (NE cx.I)) := by
  have hZ := cx.Z_eq; have hnL := cx.n_le_L; have hNE := cx.NE_le
  have hR := hRm.roomA; unfold RoomA at hR
  let P : (ℕ → ℤ) → Prop := fun σ => Fr σ0 SHas σ
  have hfr : ∀ σ, P σ → ∀ a, a < 37 ∨ a = 38 ∨ cx.Z ≤ a → σ a = σ0 a :=
    fun σ h a ha => h a (by unfold SHas; omega)
  have hBP : ∀ σ, P σ → Base cx σ := fun σ h => h.base hB0 (fun a ha => by unfold Wr SHas at *; omega)
  let acc : ℕ → ℤ := fun e => ∑ e' ∈ Finset.range e,
    eqZ (own cx.I e') u * eqZ (val cx.I e') (val cx.I p) * rff cx Δ' d t e'
  have hb : ∀ e ≤ NE cx.I, 0 ≤ acc e ∧ acc e ≤ e := fun e he =>
    sum_01_le (k := NE cx.I) _ (fun i _ => ((B01.ite _).mul (B01.ite _)).mul (rff_01 cx Δ' d t i)) e he
  have s1 : SHT cx.W (.asg 41 (.c 0)) (· = σ0) (fun σ => P σ ∧ σ 41 = acc 0) 2 := by
    apply SHT.asgV (by simp [Ex.depth]); rintro σ rfl
    exact ⟨by norm_num, 0, EV.c0, Fr.rfl'.upd (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) _, by simp [acc]⟩
  have s2 := foldS_ht (W := cx.W) (i := 37) (r := 41) (hi := .v 23) (B := HASB) (Tb := 85) (NE cx.I) P acc
    (by norm_num) (by norm_num) (by simp [Ex.depth]) (by omega)
    (fun σ z h => h.upd (Or.inl rfl) z)
    (fun σ h => ⟨by norm_num [Ex.ok], by simp [Ex.eval, hfr σ h 23 (Or.inl (by norm_num)), h23]⟩)
    (by
      intro e he
      refine SHT.pin ?_
      rintro σ1 ⟨⟨hP, h41⟩, h37⟩
      have hB1 := hBP σ1 hP
      obtain ⟨σ2, hσ2⟩ : ∃ σ2, σ2 = Function.update σ1 39 (eqZ (own cx.I e) u) := ⟨_, rfl⟩
      have t1 : SHT cx.W (EQT 39 (RA 11 37) (.v 38)) (· = σ1) (· = σ2) 28 := by
        refine (eqt_ht (x := (own cx.I e : ℤ)) (y := (u : ℤ)) (by norm_num)
          (by simp [RA_depth]) (by simp [Ex.depth]) (by omega)
          (fun σ h => h ▸ EV_RA hB1 (by norm_num) h37 (by unfold Cx.ar; omega)
            ((hfr σ1 hP _ (Or.inr (Or.inr (by unfold Cx.ar; omega)))).trans (hown e he)))
          (fun σ h => h ▸ EV.v (by norm_num) ((hfr σ1 hP 38 (Or.inr (Or.inl rfl))).trans h38))
          (fun σ h => by rw [h, hσ2]; congr 1; unfold eqZ; split_ifs <;> simp_all)).cost_le
          (by simp [RA, AR, Ex.size])
      have hP2 : P σ2 := hσ2 ▸ hP.upd (Or.inr (Or.inl rfl)) _
      have hB2 := hBP σ2 hP2
      obtain ⟨σ3, hσ3⟩ : ∃ σ3, σ3 = Function.update σ2 44 (eqZ (val cx.I e) (val cx.I p)) := ⟨_, rfl⟩
      have r37 : σ2 37 = e := by rw [hσ2, upd_ne (by norm_num)]; exact h37
      have t2 : SHT cx.W (EQT 44 (RA 12 37) (RA 12 35)) (· = σ2) (· = σ3) 42 := by
        refine (eqt_ht (x := (val cx.I e : ℤ)) (y := (val cx.I p : ℤ)) (by norm_num)
          (by simp [RA_depth]) (by simp [RA_depth]) (by omega)
          (fun σ h => h ▸ EV_RA hB2 (by norm_num) r37 (by unfold Cx.ar; omega)
            ((hfr σ2 hP2 _ (Or.inr (Or.inr (by unfold Cx.ar; omega)))).trans (hcol e he)))
          (fun σ h => h ▸ EV_RA hB2 (by norm_num) ((hfr σ2 hP2 35 (Or.inl (by norm_num))).trans h35)
            (by unfold Cx.ar; omega)
            ((hfr σ2 hP2 _ (Or.inr (Or.inr (by unfold Cx.ar; omega)))).trans (hcol p hp)))
          (fun σ h => by rw [h, hσ3]; congr 1; unfold eqZ; split_ifs <;> simp_all)).cost_le
          (by simp [RA, AR, Ex.size])
      have hP3 : P σ3 := hσ3 ▸ hP2.upd (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) _
      have hB3 := hBP σ3 hP3
      have g3 : ∀ x, x ≠ 39 → x ≠ 44 → σ3 x = σ1 x := fun x h1 h2 => by rw [hσ3, upd_ne h2, hσ2, upd_ne h1]
      have t3 : SHT cx.W (.asg 41 (.add (.v 41) (.mul (.mul (.v 39) (.v 44)) (RA 24 37)))) (· = σ3)
          (fun σ => (P σ ∧ σ 41 = acc (e + 1)) ∧ σ 37 = e) 15 := by
        refine (SHT.asgV (by simp [RA_depth, Ex.depth]) ?_).cost_le (by simp [RA, AR, Ex.size])
        intro σ hσ; rw [hσ]
        have er : EV cx.W σ3 (RA 24 37) (rff cx Δ' d t e) :=
          EV_RA hB3 (by norm_num) (by rw [g3 37 (by norm_num) (by norm_num)]; exact h37) (by unfold Cx.ar; omega)
            ((hfr σ3 hP3 _ (Or.inr (Or.inr (by unfold Cx.ar; omega)))).trans (hrf e he))
        have e39 : EV cx.W σ3 (.v 39) (eqZ (own cx.I e) u) :=
          EV.v (by norm_num) (by rw [hσ3, upd_ne (by norm_num), hσ2, Function.update_self])
        have e44 : EV cx.W σ3 (.v 44) (eqZ (val cx.I e) (val cx.I p)) :=
          EV.v (by norm_num) (by rw [hσ3, Function.update_self])
        have em1 := EV.mul e39 e44 (B01.nab (show B01 (eqZ (own cx.I e) u * eqZ (val cx.I e) (val cx.I p)) from
          (B01.ite _).mul (B01.ite _)) (by omega))
        have em := EV.mul em1 er (B01.nab (show B01 (eqZ (own cx.I e) u * eqZ (val cx.I e) (val cx.I p) *
          rff cx Δ' d t e) from ((B01.ite _).mul (B01.ite _)).mul (rff_01 cx Δ' d t e)) (by omega))
        have hbe := hb (e + 1) (by omega)
        refine ⟨by norm_num, acc (e + 1), (EV.add (EV.v (z := acc e) (by norm_num)
          ((g3 41 (by norm_num) (by norm_num)).trans h41)) em ?_).eq ?_, ?_⟩
        · have : acc e + eqZ (own cx.I e) u * eqZ (val cx.I e) (val cx.I p) * rff cx Δ' d t e = acc (e + 1) := by
            simp only [acc, Finset.sum_range_succ]
          rw [this]; exact nabN (B := e + 1) hbe.1 hbe.2 (by omega)
        · simp only [acc, Finset.sum_range_succ]
        · exact ⟨⟨hP3.upd (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) _, Function.update_self _ _ _⟩,
            by rw [upd_ne (by norm_num), g3 37 (by norm_num) (by norm_num)]; exact h37⟩
      simp only [HASB, St.seqs]
      exact (SHT.seq t1 (SHT.seq t2 t3)).cost_le (by norm_num))
  have s3 : SHT cx.W (.ite (.c 1) (.v 41) (.asg 40 (.c 1)) (.asg 40 (.c 0)))
      (fun σ => (P σ ∧ σ 41 = acc (NE cx.I)) ∧ σ 37 = NE cx.I)
      (fun σ => Fr σ0 SHas σ ∧ σ 40 = hasf cx Δ' d t u p) 8 := by
    refine (SHT.ite (T1 := 2) (T2 := 2) (by simp [Ex.depth]) (by simp [Ex.depth])
      (fun σ _ => ⟨(EV.c1 (W := cx.W) (σ := σ) (by omega)).1, by norm_num [Ex.ok]⟩) ?_ ?_).cost_le
      (by simp [Ex.size])
    · apply SHT.asgV (by simp [Ex.depth])
      rintro σ ⟨⟨⟨hP, h41⟩, _⟩, hle⟩
      simp only [Ex.eval, h41] at hle
      refine ⟨by norm_num, 1, EV.c1 (by omega), hP.upd (Or.inr (Or.inr (Or.inl rfl))) _, ?_⟩
      rw [Function.update_self]; unfold hasf; rw [if_pos (by exact hle)]
    · apply SHT.asgV (by simp [Ex.depth])
      rintro σ ⟨⟨⟨hP, h41⟩, _⟩, hle⟩
      simp only [Ex.eval, h41] at hle
      refine ⟨by norm_num, 0, EV.c0, hP.upd (Or.inr (Or.inr (Or.inl rfl))) _, ?_⟩
      rw [Function.update_self]; unfold hasf; rw [if_neg (by exact hle)]
  simp only [HAS, St.seqs]
  exact (SHT.seq s1 (SHT.seq s2 s3)).cost_le (by simp only [HASc, Ex.size]; omega)

def HF (t : ℕ) (σ : ℕ → ℤ) : Prop :=
  Base cx σ ∧ σ 23 = NE cx.I ∧ (∀ e < NE cx.I, σ (cx.ar 11 e) = own cx.I e) ∧
    (∀ e < NE cx.I, σ (cx.ar 12 e) = val cx.I e) ∧ Arr cx 24 (NE cx.I) (rff cx Δ' d t) σ ∧
    Arr cx 18 (cx.I.n + 1) (fun i => (2 : ℤ) ^ i) σ

theorem HF.fr {t : ℕ} {σ1 σ : ℕ → ℤ} {S : ℕ → Prop} (h : HF cx Δ' d t σ1) (hF : Fr σ1 S σ)
    (hS : ∀ a, S a → (35 ≤ a ∧ a < 64) ∨ cx.ar 26 0 ≤ a) : HF cx Δ' d t σ := by
  have hZ := cx.Z_eq; have hNE := cx.NE_le; have hn1 : cx.I.n + 1 ≤ cx.L := by nlinarith [cx.L_ge]
  obtain ⟨hB, h23, ho, hc, hr, hp⟩ := h
  have g : ∀ a, a < 35 ∨ (64 ≤ a ∧ a < cx.ar 26 0) → σ a = σ1 a := fun a ha => hF a (fun h' => by
    have := hS a h'; unfold Cx.ar at *; omega)
  refine ⟨hB.transfer (fun a ha => g a (by unfold Wr at ha; unfold Cx.ar; omega)), (g 23 (by omega)).trans h23,
    fun e he => (g _ (Or.inr (by unfold Cx.ar; omega))).trans (ho e he),
    fun e he => (g _ (Or.inr (by unfold Cx.ar; omega))).trans (hc e he),
    fun e he => (g _ (Or.inr (by unfold Cx.ar; omega))).trans (hr e he),
    fun e he => (g _ (Or.inr (by unfold Cx.ar; omega))).trans (hp e he)⟩

noncomputable def mskf (t : ℕ) (S : Finset ℕ) (p k : ℕ) : ℤ :=
  ∑ i ∈ Finset.range k, hasf cx Δ' d t (atIn S i) p * 2 ^ i

theorem hasf_01 (t u p : ℕ) : B01 (hasf cx Δ' d t u p) := B01.ite _

theorem mloop_ht {C D : ℕ} (hRm : Room cx C D) (t p : ℕ) (hp : p < NE cx.I) (S : Finset ℕ)
    (hS : S ⊆ Finset.range cx.I.n) (j r cr : ℕ) (hj : j < 26) (hr : r = 42 ∨ r = 43) (hcr : 16 ≤ cr ∧ cr < 35)
    (P : (ℕ → ℤ) → Prop)
    (hPF : ∀ σ1 σ, P σ1 → Fr σ1 (fun a => SHas a ∨ a = 36 ∨ a = 38 ∨ a = r) σ → P σ)
    (hread : ∀ σ, P σ → HF cx Δ' d t σ ∧ σ 35 = p ∧ σ cr = S.card ∧
      Arr cx j S.card (fun i => (atIn S i : ℤ)) σ) :
    SHT cx.W (St.forL 36 (.v cr) (St.seqs [.asg 38 (RA j 36), HAS,
        .asg r (.add (.v r) (.mul (.v 40) (P2 36)))]))
      (fun σ => P σ ∧ σ r = mskf cx Δ' d t S p 0)
      (fun σ => (P σ ∧ σ r = mskf cx Δ' d t S p S.card) ∧ σ 36 = S.card)
      (forCost S.card 1 (9 + HASc (NE cx.I) + 13)) := by
  have hZ := cx.Z_eq; have hnL := cx.n_le_L; have hNE := cx.NE_le
  have hR := hRm.roomA; unfold RoomA at hR
  have hn1 : cx.I.n + 1 ≤ cx.L := by nlinarith [cx.L_ge]
  have hcS : S.card ≤ cx.I.n := by have := Finset.card_le_card hS; simpa using this
  have hpw : ∀ e ≤ cx.I.n, 2 ^ e < 2 ^ cx.W := fun e he => hRm.pw (by nlinarith)
  have hPu : ∀ σ a (z : ℤ), (SHas a ∨ a = 36 ∨ a = 38 ∨ a = r) → P σ → P (Function.update σ a z) :=
    fun σ a z ha h => hPF σ _ h (Fr.rfl'.upd ha z)
  have hjL : ∀ i < S.card, atIn S i < cx.I.n := fun i hi => Finset.mem_range.1 (hS (atIn_spec hi).1)
  refine foldS_ht (W := cx.W) (i := 36) (r := r) (hi := .v cr) (Tb := 9 + HASc (NE cx.I) + 13) S.card P
    (mskf cx Δ' d t S p) (by norm_num) (by omega) (by simp [Ex.depth]) (by have := hpw 0 (by omega); omega)
    (fun σ z h => hPu σ 36 z (Or.inr (Or.inl rfl)) h)
    (fun σ h => ⟨by simp [Ex.ok]; omega, by simp [Ex.eval, (hread σ h).2.2.1]⟩) ?_
  intro i hi
  refine SHT.pin ?_
  rintro σ1 ⟨⟨hP, hr1⟩, h36⟩
  obtain ⟨hHF, h35, hcr', hA⟩ := hread σ1 hP
  have hu := hjL i hi
  have hB1 := hHF.1
  have hjL' : j * cx.L ≤ 25 * cx.L := Nat.mul_le_mul_right _ (by omega)
  have e38 : EV cx.W σ1 (RA j 36) (atIn S i : ℕ) :=
    EV_RA hB1 (by norm_num) h36 (by unfold Cx.ar; omega) (hA i hi)
  obtain ⟨σ2, hσ2⟩ : ∃ σ2, σ2 = Function.update σ1 38 (atIn S i : ℕ) := ⟨_, rfl⟩
  have t1 : SHT cx.W (.asg 38 (RA j 36)) (· = σ1) (· = σ2) 9 := by
    apply SHT.asgV (by simp [RA_depth]); rintro σ rfl; exact ⟨by norm_num, _, e38, hσ2.symm⟩
  have hF2 : Fr σ1 (fun a => SHas a ∨ a = 36 ∨ a = 38 ∨ a = r) σ2 :=
    hσ2 ▸ Fr.rfl'.upd (Or.inr (Or.inr (Or.inl rfl))) _
  have hHF2 : HF cx Δ' d t σ2 := hHF.fr cx Δ' d (S := fun a => a = 38) (hσ2 ▸ Fr.rfl'.upd (S := fun a => a = 38) (a := 38) rfl _)
    (fun a ha => Or.inl (by omega))
  obtain ⟨hB2, h23, ho, hc, hrf, hpw2⟩ := hHF2
  have t2 := has_ht cx Δ' d hRm σ2 hB2 t (atIn S i) p hu hp (by rw [hσ2, Function.update_self])
    (by rw [hσ2, upd_ne (by norm_num)]; exact h35) h23 ho hc hrf
  have t3 : SHT cx.W (.asg r (.add (.v r) (.mul (.v 40) (P2 36))))
      (fun σ => Fr σ2 SHas σ ∧ σ 40 = hasf cx Δ' d t (atIn S i) p)
      (fun σ => (P σ ∧ σ r = mskf cx Δ' d t S p (i + 1)) ∧ σ 36 = i) 13 := by
    refine (SHT.asgV (by simp [P2, RA, AR, Ex.depth]) ?_).cost_le (by simp [P2, RA, AR, Ex.size])
    rintro σ ⟨hF, h40⟩
    have g : ∀ a, ¬ SHas a → a ≠ 38 → σ a = σ1 a := fun a h1 h2 => by
      rw [hF a h1, hσ2, upd_ne h2]
    have r36 : σ 36 = i := by rw [g 36 (by unfold SHas; omega) (by norm_num)]; exact h36
    have hB := hB2.transfer (fun a ha => hF a (by unfold SHas; unfold Wr at ha; omega))
    have ep : EV cx.W σ (P2 36) ((2 : ℤ) ^ i) :=
      EV_RA hB (by norm_num) r36 (by unfold Cx.ar; omega)
        ((hF _ (by unfold SHas Cx.ar; omega)).trans (hpw2 i (by omega)))
    have hbd := sum_bits_lt (fun k => hasf_01 cx Δ' d t (atIn S k) p) (i + 1)
    have hpi := hpw (i + 1) (by omega)
    have em := EV.mul (EV.v (r := 40) (by norm_num) h40) ep (by
      rcases hasf_01 cx Δ' d t (atIn S i) p with h | h <;> rw [h]
      · simp
      · rw [one_mul, show ((2 : ℤ) ^ i) = ((2 ^ i : ℕ) : ℤ) by push_cast; rfl, Int.natAbs_natCast]
        have := Nat.pow_lt_pow_right (a := 2) (by norm_num) (show i < i + 1 by omega); omega)
    refine ⟨by omega, mskf cx Δ' d t S p (i + 1), (EV.add (EV.v (z := mskf cx Δ' d t S p i) (by omega)
      (by rw [g r (by unfold SHas; omega) (by omega)]; exact hr1)) em ?_).eq ?_, ?_⟩
    · have : mskf cx Δ' d t S p i + hasf cx Δ' d t (atIn S i) p * 2 ^ i = mskf cx Δ' d t S p (i + 1) := by
        simp only [mskf, Finset.sum_range_succ]
      rw [this]; unfold mskf
      exact nabN (B := 2 ^ (i + 1)) hbd.1 (by push_cast; linarith [hbd.2]) hpi
    · simp only [mskf, Finset.sum_range_succ]
    · refine ⟨⟨hPF σ1 _ hP (fun a ha => ?_), Function.update_self _ _ _⟩, by rw [upd_ne (by omega)]; exact r36⟩
      rcases Classical.em (a = r) with h | h
      · exact absurd (Or.inr (Or.inr (Or.inr h))) ha
      rw [upd_ne h]
      exact g a (fun h' => ha (Or.inl h')) (fun h' => ha (Or.inr (Or.inr (Or.inl h'))))
  simp only [St.seqs]
  exact (SHT.seq t1 (SHT.seq t2 t3)).cost_le (by omega)

noncomputable def dxf (t p : ℕ) : ℤ := mskf cx Δ' d t (CS cx Δ' d 0) p (CS cx Δ' d 0).card
noncomputable def sxf (t p : ℕ) : ℤ := mskf cx Δ' d t (CS cx Δ' d 1) p (CS cx Δ' d 1).card

def SCols (a : ℕ) : Prop := (35 ≤ a ∧ a ≤ 44) ∨ Sl cx 26 a ∨ Sl cx 27 a

noncomputable def COLBc (n N : ℕ) : ℕ := 2 + (forCost n 1 (9 + HASc N + 13) + (2 + (forCost n 1 (9 + HASc N + 13) +
  (9 + 9))))

theorem cols_ht {C D : ℕ} (hRm : Room cx C D) (σ0 : ℕ → ℤ) (t : ℕ) (hHF : HF cx Δ' d t σ0)
    (h27 : σ0 27 = (CS cx Δ' d 0).card) (h28 : σ0 28 = (CS cx Δ' d 1).card)
    (hl0 : Arr cx 14 (CS cx Δ' d 0).card (fun i => (atIn (CS cx Δ' d 0) i : ℤ)) σ0)
    (hl1 : Arr cx 16 (CS cx Δ' d 1).card (fun i => (atIn (CS cx Δ' d 1) i : ℤ)) σ0) :
    SHT cx.W COLS (· = σ0) (fun σ => Fr σ0 (SCols cx) σ ∧ Arr cx 26 (NE cx.I) (dxf cx Δ' d t) σ ∧
      Arr cx 27 (NE cx.I) (sxf cx Δ' d t) σ)
      (forCost (NE cx.I) 1 (COLBc cx.I.n (NE cx.I))) := by
  have hZ := cx.Z_eq; have hnL := cx.n_le_L; have hNE := cx.NE_le
  have hR := hRm.roomA; unfold RoomA at hR
  have hn1 : cx.I.n + 1 ≤ cx.L := by nlinarith [cx.L_ge]
  have hc0 := CS_card_le cx Δ' d 0; have hc1 := CS_card_le cx Δ' d 1
  have hpw : ∀ e ≤ cx.I.n, 2 ^ e < 2 ^ cx.W := fun e he => hRm.pw (by nlinarith)
  have hSc : ∀ a, SCols cx a → (35 ≤ a ∧ a < 64) ∨ cx.ar 26 0 ≤ a := fun a h => by
    rcases h with h | h | h
    · left; omega
    · right; exact h.1
    · right; unfold Sl Cx.ar at h; unfold Cx.ar; omega
  have hlo : ∀ σ, Fr σ0 (SCols cx) σ → ∀ a, a < 35 ∨ (cx.Z ≤ a ∧ a < cx.ar 26 0) → σ a = σ0 a :=
    fun σ h a ha => h a (by unfold SCols Sl Cx.ar; unfold Cx.ar at ha; omega)
  let Inv : ℕ → (ℕ → ℤ) → Prop := fun k σ => Fr σ0 (SCols cx) σ ∧ Arr cx 26 k (dxf cx Δ' d t) σ ∧
    Arr cx 27 k (sxf cx Δ' d t) σ
  refine (SHT.forL (NE cx.I) Inv (Tb := COLBc cx.I.n (NE cx.I)) (by norm_num) (by simp [Ex.depth]) (by omega)
    ?_ ?_ ?_ ?_).mono (fun σ h => h) (fun σ h => h.1) le_rfl
  · rintro σ rfl
    exact ⟨Fr.rfl'.upd (Or.inl (by norm_num)) _, fun i hi => absurd hi (Nat.not_lt_zero _),
      fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  · rintro k σ _ ⟨hF, _⟩
    exact ⟨by norm_num [Ex.ok], by simp [Ex.eval, hlo σ hF 23 (Or.inl (by norm_num)), hHF.2.1]⟩
  · rintro k σ z ⟨hF, h1, h2⟩
    exact ⟨hF.upd (Or.inl (by norm_num)) _, h1.upd (fun i hi => by unfold Cx.ar; omega) _,
      h2.upd (fun i hi => by unfold Cx.ar; omega) _⟩
  intro p hp
  refine SHT.pin ?_
  rintro σ1 ⟨⟨hF1, hD1, hS1⟩, h35⟩
  have hHF1 : HF cx Δ' d t σ1 := hHF.fr cx Δ' d hF1 hSc
  let SCB : ℕ → Prop := fun a => 36 ≤ a ∧ a ≤ 44
  have hfrB : ∀ σ, Fr σ1 SCB σ → ∀ a, a < 36 ∨ 44 < a → σ a = σ1 a := fun σ h a ha => h a (by omega)
  have hFtot : ∀ σ, Fr σ1 SCB σ → Fr σ0 (SCols cx) σ := fun σ h =>
    hF1.trans (h.mono (fun a ha => Or.inl (by omega)))
  have rd0 : ∀ σ, Fr σ1 SCB σ → ∀ a, a < 35 ∨ (cx.Z ≤ a ∧ a < cx.ar 26 0) → σ a = σ0 a :=
    fun σ h a ha => hlo σ (hFtot σ h) a ha

  have sa : SHT cx.W (.asg 42 (.c 0)) (· = σ1)
      (fun σ => Fr σ1 SCB σ ∧ σ 42 = mskf cx Δ' d t (CS cx Δ' d 0) p 0) 2 := by
    apply SHT.asgV (by simp [Ex.depth]); rintro σ rfl
    exact ⟨by norm_num, 0, EV.c0, Fr.rfl'.upd (show SCB 42 by simp [SCB]) _, by simp [mskf]⟩
  have sb := mloop_ht cx Δ' d hRm t p hp (CS cx Δ' d 0) (CS_sub cx Δ' d 0) 14 42 27 (by norm_num) (Or.inl rfl)
    (by norm_num) (fun σ => Fr σ1 SCB σ)
    (fun σ' σ h h' => h.trans (h'.mono (fun a ha => by
      rcases ha with h | h | h | h
      · unfold SHas at h; show 36 ≤ a ∧ a ≤ 44; omega
      all_goals show 36 ≤ a ∧ a ≤ 44; omega)))
    (fun σ h => ⟨hHF1.fr cx Δ' d h (fun a ha => Or.inl (by simp only [SCB] at ha; omega)),
      by rw [hfrB σ h 35 (Or.inl (by norm_num))]; exact h35,
      by rw [rd0 σ h 27 (Or.inl (by norm_num))]; exact h27,
      fun i hi => (rd0 σ h _ (Or.inr (by unfold Cx.ar; omega))).trans (hl0 i hi)⟩)

  have sc : SHT cx.W (.asg 43 (.c 0))
      (fun σ => (Fr σ1 SCB σ ∧ σ 42 = dxf cx Δ' d t p) ∧ σ 36 = (CS cx Δ' d 0).card)
      (fun σ => (Fr σ1 SCB σ ∧ σ 42 = dxf cx Δ' d t p) ∧ σ 43 = mskf cx Δ' d t (CS cx Δ' d 1) p 0) 2 := by
    apply SHT.asgV (by simp [Ex.depth]); rintro σ ⟨⟨hF, h42⟩, _⟩
    exact ⟨by norm_num, 0, EV.c0, ⟨hF.upd (show SCB 43 by simp [SCB]) _, by rw [upd_ne (by norm_num)]; exact h42⟩,
      by simp [mskf]⟩
  have sd := mloop_ht cx Δ' d hRm t p hp (CS cx Δ' d 1) (CS_sub cx Δ' d 1) 16 43 28 (by norm_num) (Or.inr rfl)
    (by norm_num) (fun σ => Fr σ1 SCB σ ∧ σ 42 = dxf cx Δ' d t p)
    (fun σ' σ h h' => ⟨h.1.trans (h'.mono (fun a ha => by
      rcases ha with h | h | h | h
      · unfold SHas at h; show 36 ≤ a ∧ a ≤ 44; omega
      all_goals show 36 ≤ a ∧ a ≤ 44; omega)), by
        rw [h' 42 (by unfold SHas; omega)]; exact h.2⟩)
    (fun σ h => ⟨hHF1.fr cx Δ' d h.1 (fun a ha => Or.inl (by simp only [SCB] at ha; omega)),
      by rw [hfrB σ h.1 35 (Or.inl (by norm_num))]; exact h35,
      by rw [rd0 σ h.1 28 (Or.inl (by norm_num))]; exact h28,
      fun i hi => (rd0 σ h.1 _ (Or.inr (by unfold Cx.ar; omega))).trans (hl1 i hi)⟩)

  have se : SHT cx.W (.seq (WA 26 35 (.v 42)) (WA 27 35 (.v 43)))
      (fun σ => ((Fr σ1 SCB σ ∧ σ 42 = dxf cx Δ' d t p) ∧ σ 43 = sxf cx Δ' d t p) ∧ σ 36 = (CS cx Δ' d 1).card)
      (fun σ => Inv (p + 1) σ ∧ σ 35 = p) (9 + 9) := by
    refine SHT.seq (R := fun σ => (Fr σ0 (SCols cx) σ ∧ Arr cx 26 (p + 1) (dxf cx Δ' d t) σ ∧
      Arr cx 27 p (sxf cx Δ' d t) σ ∧ σ 35 = p) ∧ σ 43 = sxf cx Δ' d t p)
      (SHT.waV (by simp [Ex.depth]) ?_) (SHT.waV (by simp [Ex.depth]) ?_)
    · rintro σ ⟨⟨⟨hF, h42⟩, h43⟩, _⟩
      have hFt := hFtot σ hF
      have hB := hHF1.1.transfer (fun a ha => hF a (by unfold Wr at ha; omega))
      have r35 : σ 35 = p := by rw [hfrB σ hF 35 (Or.inl (by norm_num))]; exact h35
      refine ⟨hB, by norm_num, p, _, r35, by unfold Cx.ar; omega, EV.v (by norm_num) h42,
        ⟨⟨hFt.upd (Or.inr (Or.inl (Sl_ar cx (by omega)))) _, ?_, ?_, by rw [upd_ne (by unfold Cx.ar; omega)]; exact r35⟩,
          by rw [upd_ne (by unfold Cx.ar; omega)]; exact h43⟩⟩
      · exact Arr.snoc (fun i hi => (hF _ (by simp only [SCB]; unfold Cx.ar; omega)).trans (hD1 i hi)) rfl
      · exact Arr.upd (show Arr cx 27 p (sxf cx Δ' d t) σ from
          fun i hi => (hF _ (by simp only [SCB]; unfold Cx.ar; omega)).trans (hS1 i hi))
          (fun i hi => by unfold Cx.ar; omega) _
    · rintro σ ⟨⟨hFt, hD, hS, r35⟩, h43⟩
      have hB := hHF.1.transfer (fun a ha => hFt a (fun h => by have := hSc a h; unfold Wr at ha; unfold Cx.ar at this; omega))
      refine ⟨hB, by norm_num, p, _, r35, by unfold Cx.ar; omega, EV.v (by norm_num) h43,
        ⟨hFt.upd (Or.inr (Or.inr (Sl_ar cx (by omega)))) _, hD.upd (fun i hi => by unfold Cx.ar; omega) _,
          hS.snoc rfl⟩, by rw [upd_ne (by unfold Cx.ar; omega)]; exact r35⟩
  simp only [COLB, St.seqs]
  refine (SHT.seq sa (SHT.seq (sb.mono (fun σ h => h) (fun σ h => h) le_rfl) (SHT.seq sc
    (SHT.seq sd se)))).cost_le ?_
  have := forCost_monoN' (S := 1) (T := 9 + HASc (NE cx.I) + 13) hc0
  have := forCost_monoN' (S := 1) (T := 9 + HASc (NE cx.I) + 13) hc1
  unfold COLBc; omega

end KColoringFaster.ZB
end

section
open Classical

namespace KColoringFaster.ZB
open KColoringFaster.ListBootstrap KColoringFaster.ListBootstrap.Enc KColoringFaster.RAM KColoringFaster.TB

def bz (a i : ℕ) : ℤ := if a.testBit i then 1 else 0

theorem bz_01 (a i : ℕ) : B01 (bz a i) := B01.ite _

theorem EV_BIT {W : ℕ} {σ : ℕ → ℤ} {e p : Ex} {a i : ℕ} (he : EV W σ e (a : ℤ))
    (hp : EV W σ p ((2 ^ i : ℕ) : ℤ)) (ha : a < 2 ^ W) (hW : 2 < 2 ^ W) : EV W σ (BIT e p) (bz a i) := by
  have hd : EV W σ (.div e p) ((a / 2 ^ i : ℕ) : ℤ) :=
    (EV.div he hp (by rw [← Int.natCast_div, Int.natAbs_natCast]; have := Nat.div_le_self a (2 ^ i); omega)).eq
      (by push_cast; rfl)
  refine (EV.mod hd (EV.c (z := 2) (by rw [show (2:ℤ).natAbs = 2 from rfl]; omega))
    (B01.nab (by rw [Int.natCast_div, KColoringFaster.IE.bit_eval]; unfold B01; split_ifs <;> simp) (by omega))).eq ?_
  rw [Int.natCast_div, KColoringFaster.IE.bit_eval]; unfold bz; split_ifs <;> simp

variable (cx : Cx) (Δ' d : ℕ)

noncomputable def uL (i : ℕ) : ℕ := atIn (CS cx Δ' d 0) i
noncomputable def sL (i : ℕ) : ℕ := atIn (CS cx Δ' d 1) i

structure RC (σ : ℕ → ℤ) : Prop where
  base : Base cx σ
  r27 : σ 27 = (CS cx Δ' d 0).card
  r28 : σ 28 = (CS cx Δ' d 1).card
  l0 : Arr cx 14 (CS cx Δ' d 0).card (fun i => (uL cx Δ' d i : ℤ)) σ
  l1 : Arr cx 16 (CS cx Δ' d 1).card (fun i => (sL cx Δ' d i : ℤ)) σ
  pw : Arr cx 18 (cx.I.n + 1) (fun i => (2 : ℤ) ^ i) σ

theorem RC.fr {σ1 σ : ℕ → ℤ} {S : ℕ → Prop} (h : RC cx Δ' d σ1) (hF : Fr σ1 S σ)
    (hS : ∀ a, S a → (35 ≤ a ∧ a < 64) ∨ cx.ar 22 0 ≤ a) : RC cx Δ' d σ := by
  have hZ := cx.Z_eq; have hn1 : cx.I.n + 1 ≤ cx.L := by nlinarith [cx.L_ge]
  have hc0 := CS_card_le cx Δ' d 0; have hc1 := CS_card_le cx Δ' d 1
  have g : ∀ a, a < 35 ∨ (64 ≤ a ∧ a < cx.ar 22 0) → σ a = σ1 a := fun a ha => hF a (fun h' => by
    have := hS a h'; unfold Cx.ar at *; omega)
  exact ⟨h.base.transfer (fun a ha => g a (by unfold Wr at ha; unfold Cx.ar; omega)),
    (g 27 (by omega)).trans h.r27, (g 28 (by omega)).trans h.r28,
    fun e he => (g _ (Or.inr (by unfold Cx.ar; omega))).trans (h.l0 e he),
    fun e he => (g _ (Or.inr (by unfold Cx.ar; omega))).trans (h.l1 e he),
    fun e he => (g _ (Or.inr (by unfold Cx.ar; omega))).trans (h.pw e he)⟩

theorem RC.P2 {σ : ℕ → ℤ} (h : RC cx Δ' d σ) {C D : ℕ} (hRm : Room cx C D) {r i : ℕ} (hr : 16 ≤ r)
    (hri : σ r = i) (hi : i ≤ cx.I.n) : EV cx.W σ (P2 r) ((2 ^ i : ℕ) : ℤ) := by
  have hZ := cx.Z_eq; have hn1 : cx.I.n + 1 ≤ cx.L := by nlinarith [cx.L_ge]
  have hR := hRm.roomA; unfold RoomA at hR
  exact EV_RA h.base hr hri (by unfold Cx.ar; omega) ((h.pw i (by omega)).trans (by push_cast; rfl))

noncomputable def g0a (x DX k : ℕ) : ℤ := ∏ i ∈ Finset.range k, (1 - bz x i * (1 - bz DX i))
noncomputable def g0r (x a k : ℕ) : ℤ :=
  ∏ b ∈ Finset.range k, (1 - bz x a * bz x b * adjZ cx (uL cx Δ' d a) (uL cx Δ' d b))
noncomputable def g0f (x DX : ℕ) : ℤ :=
  g0a x DX (CS cx Δ' d 0).card *
    ∏ a ∈ Finset.range (CS cx Δ' d 0).card, g0r cx Δ' d x a (CS cx Δ' d 0).card

theorem g0a_01 (x DX k : ℕ) : B01 (g0a x DX k) :=
  B01_prod fun i _ => ((bz_01 x i).mul (bz_01 DX i).one_sub).one_sub
theorem g0r_01 (x a k : ℕ) : B01 (g0r cx Δ' d x a k) :=
  B01_prod fun i _ => (((bz_01 x a).mul (bz_01 x i)).mul (B01.ite _)).one_sub

theorem g0_ht {C D : ℕ} (hRm : Room cx C D) (x DX : ℕ) (hx : x < 2 ^ (CS cx Δ' d 0).card)
    (hDX : DX < 2 ^ (CS cx Δ' d 0).card) (P : (ℕ → ℤ) → Prop)
    (hPF : ∀ σ1 σ, P σ1 → Fr σ1 (fun a => 39 ≤ a ∧ a ≤ 44) σ → P σ)
    (hread : ∀ σ, P σ → RC cx Δ' d σ ∧ σ 36 = x ∧ σ 57 = DX) :
    SHT cx.W G0 P (fun σ => P σ ∧ σ 40 = g0f cx Δ' d x DX)
      (2 + forCost (CS cx Δ' d 0).card 1 32 + forCost (CS cx Δ' d 0).card 1 (forCost (CS cx Δ' d 0).card 1 71)) := by
  have hZ := cx.Z_eq; have hnL := cx.n_le_L
  have hR := hRm.roomA; unfold RoomA at hR
  have hn1 : cx.I.n + 1 ≤ cx.L := by nlinarith [cx.L_ge]
  have hc0 := CS_card_le cx Δ' d 0
  set m := (CS cx Δ' d 0).card with hm
  have hpw : ∀ e ≤ cx.I.n, 2 ^ e < 2 ^ cx.W := fun e he => hRm.pw (by nlinarith)
  have hxW : x < 2 ^ cx.W := lt_of_lt_of_le hx (le_of_lt (hpw m hc0))
  have hDW : DX < 2 ^ cx.W := lt_of_lt_of_le hDX (le_of_lt (hpw m hc0))
  have hPu : ∀ σ a (z : ℤ), 39 ≤ a → a ≤ 44 → P σ → P (Function.update σ a z) :=
    fun σ a z h1 h2 h => hPF σ _ h (Fr.rfl'.upd (S := fun a => 39 ≤ a ∧ a ≤ 44) ⟨h1, h2⟩ z)
  have hP40 : ∀ σ (z : ℤ), P σ → P (Function.update σ 40 z) := fun σ z h => hPu σ 40 z (by norm_num) (by norm_num) h
  have s1 : SHT cx.W (.asg 40 (.c 1)) P (fun σ => P σ ∧ σ 40 = g0a x DX 0) 2 := by
    apply SHT.asgV (by simp [Ex.depth]); intro σ h
    exact ⟨by norm_num, 1, EV.c1 (by omega), hP40 σ 1 h, by simp [g0a]⟩
  have s2 := fold_ht (W := cx.W) (i := 39) (r := 40) (hi := .v 27)
    (E := .mul (.v 40) (.sub (.c 1) (.mul (BIT (.v 36) (P2 39)) (.sub (.c 1) (BIT (.v 57) (P2 39))))))
    m P (g0a x DX) (by norm_num) (by norm_num) (by norm_num) (by simp [Ex.depth])
    (by simp [BIT, P2, RA, AR, Ex.depth]) (by have := hpw 0 (by omega); omega)
    (fun σ z h => hPu σ 39 z le_rfl (by norm_num) h) hP40
    (fun σ h => ⟨by norm_num [Ex.ok], by simp only [Ex.eval, (hread σ h).1.r27, hm]⟩)
    (by
      intro i hi σ hP h39 h40
      obtain ⟨hRC, h36, h57⟩ := hread σ hP
      have ep := hRC.P2 cx Δ' d hRm (by norm_num) h39 (by omega)
      have bx := EV_BIT (EV.v (W := cx.W) (r := 36) (by norm_num) h36) ep hxW (by omega)
      have bd := EV_BIT (EV.v (W := cx.W) (r := 57) (by norm_num) h57) ep hDW (by omega)
      have e1 := EV.sub (EV.c1 (W := cx.W) (σ := σ) (by omega)) bd (B01.nab (bz_01 DX i).one_sub (by omega))
      have e2 := EV.mul bx e1 (B01.nab ((bz_01 x i).mul (bz_01 DX i).one_sub) (by omega))
      have e3 := EV.sub (EV.c1 (W := cx.W) (σ := σ) (by omega)) e2
        (B01.nab ((bz_01 x i).mul (bz_01 DX i).one_sub).one_sub (by omega))
      refine (EV.mul (EV.v (by norm_num) h40) e3 ?_).eq ?_
      · have : g0a x DX i * (1 - bz x i * (1 - bz DX i)) = g0a x DX (i + 1) := by
          simp only [g0a, Finset.prod_range_succ]
        rw [this]; exact B01.nab (g0a_01 x DX _) (by omega)
      · simp only [g0a, Finset.prod_range_succ])
  let acc : ℕ → ℤ := fun a => g0a x DX m * ∏ a' ∈ Finset.range a, g0r cx Δ' d x a' m
  have hacc : ∀ a, B01 (acc a) := fun a => (g0a_01 x DX m).mul (B01_prod fun i _ => g0r_01 cx Δ' d x i m)
  have s3 := foldS_ht (W := cx.W) (i := 39) (r := 40) (hi := .v 27) (B := St.forL 41 (.v 27)
    (St.seqs [.asg 42 (RA 14 39), .asg 43 (RA 14 41), .asg 44 (.mul (BIT (.v 36) (P2 39)) (BIT (.v 36) (P2 41))),
      .asg 40 (.mul (.v 40) (.sub (.c 1) (.mul (.v 44) (ADJ 42 43))))])) (Tb := forCost m 1 71) m P acc
    (by norm_num) (by norm_num) (by simp [Ex.depth]) (by have := hpw 0 (by omega); omega)
    (fun σ z h => hPu σ 39 z le_rfl (by norm_num) h)
    (fun σ h => ⟨by norm_num [Ex.ok], by simp only [Ex.eval, (hread σ h).1.r27, hm]⟩)
    (by
      intro a ha
      let acc' : ℕ → ℤ := fun b => acc a * g0r cx Δ' d x a b
      refine (foldS_ht (W := cx.W) (i := 41) (r := 40) (hi := .v 27) (Tb := 71) m (fun σ => P σ ∧ σ 39 = a) acc'
        (by norm_num) (by norm_num) (by simp [Ex.depth]) (by have := hpw 0 (by omega); omega)
        (fun σ z h => ⟨hPu σ 41 z (by norm_num) (by norm_num) h.1, by rw [upd_ne (by norm_num)]; exact h.2⟩)
        (fun σ h => ⟨by norm_num [Ex.ok], by simp only [Ex.eval, (hread σ h.1).1.r27, hm]⟩) ?_).mono
        (fun σ h => ⟨⟨h.1.1, h.2⟩, by rw [h.1.2]; simp [acc', g0r]⟩)
        (fun σ h => ⟨⟨h.1.1.1, by rw [h.1.2]; simp only [acc', acc, Finset.prod_range_succ]; ring⟩, h.1.1.2⟩) le_rfl
      intro b hb
      refine SHT.pin ?_
      rintro σ1 ⟨⟨⟨hP, h39⟩, h40⟩, h41⟩
      obtain ⟨hRC, h36, _⟩ := hread σ1 hP
      have hB := hRC.base
      have hua : uL cx Δ' d a < cx.I.n := atIn_lt cx Δ' d 0 ha
      have hub : uL cx Δ' d b < cx.I.n := atIn_lt cx Δ' d 0 hb
      obtain ⟨σ2, hσ2⟩ : ∃ σ2, σ2 = Function.update σ1 42 (uL cx Δ' d a : ℕ) := ⟨_, rfl⟩
      have t1 : SHT cx.W (.asg 42 (RA 14 39)) (· = σ1) (· = σ2) 9 := by
        apply SHT.asgV (by simp [RA_depth]); intro σ hσ; rw [hσ]
        exact ⟨by norm_num, _, EV_RA hB (by norm_num) h39 (by unfold Cx.ar; omega) (hRC.l0 a ha), hσ2.symm⟩
      have hP2 : P σ2 := hσ2 ▸ hPu σ1 42 _ (by norm_num) (by norm_num) hP
      obtain ⟨σ3, hσ3⟩ : ∃ σ3, σ3 = Function.update σ2 43 (uL cx Δ' d b : ℕ) := ⟨_, rfl⟩
      have t2 : SHT cx.W (.asg 43 (RA 14 41)) (· = σ2) (· = σ3) 9 := by
        apply SHT.asgV (by simp [RA_depth]); intro σ hσ; rw [hσ]
        have hRC2 := (hread σ2 hP2).1
        exact ⟨by norm_num, _, EV_RA hRC2.base (by norm_num) (by rw [hσ2, upd_ne (by norm_num)]; exact h41)
          (by unfold Cx.ar; omega) (hRC2.l0 b hb), hσ3.symm⟩
      have hP3 : P σ3 := hσ3 ▸ hPu σ2 43 _ (by norm_num) (by norm_num) hP2
      have g3 : ∀ y, y ≠ 42 → y ≠ 43 → σ3 y = σ1 y := fun y h1 h2 => by rw [hσ3, upd_ne h2, hσ2, upd_ne h1]
      obtain ⟨σ4, hσ4⟩ : ∃ σ4, σ4 = Function.update σ3 44 (bz x a * bz x b) := ⟨_, rfl⟩
      have t3 : SHT cx.W (.asg 44 (.mul (BIT (.v 36) (P2 39)) (BIT (.v 36) (P2 41)))) (· = σ3) (· = σ4) 26 := by
        refine (SHT.asgV (by simp [BIT, P2, RA, AR, Ex.depth]) ?_).cost_le (by simp [BIT, P2, RA, AR, Ex.size])
        intro σ hσ; rw [hσ]
        have hRC3 := (hread σ3 hP3).1
        have x3 : σ3 36 = x := by rw [g3 36 (by norm_num) (by norm_num)]; exact h36
        have ba := EV_BIT (EV.v (W := cx.W) (r := 36) (by norm_num) x3)
          (hRC3.P2 cx Δ' d hRm (r := 39) (by norm_num) (by rw [g3 39 (by norm_num) (by norm_num)]; exact h39) (by omega))
          hxW (by omega)
        have bb := EV_BIT (EV.v (W := cx.W) (r := 36) (by norm_num) x3)
          (hRC3.P2 cx Δ' d hRm (r := 41) (by norm_num) (by rw [g3 41 (by norm_num) (by norm_num)]; exact h41) (by omega))
          hxW (by omega)
        exact ⟨by norm_num, _, EV.mul ba bb (B01.nab ((bz_01 x a).mul (bz_01 x b)) (by omega)), hσ4.symm⟩
      have hP4 : P σ4 := hσ4 ▸ hPu σ3 44 _ (by norm_num) (by norm_num) hP3
      have g4 : ∀ y, y ≠ 42 → y ≠ 43 → y ≠ 44 → σ4 y = σ1 y := fun y h1 h2 h3 => by
        rw [hσ4, upd_ne h3, g3 y h1 h2]
      have hB4 := (hread σ4 hP4).1.base
      have t4 : SHT cx.W (.asg 40 (.mul (.v 40) (.sub (.c 1) (.mul (.v 44) (ADJ 42 43))))) (· = σ4)
          (fun σ => ((P σ ∧ σ 39 = a) ∧ σ 40 = acc' (b + 1)) ∧ σ 41 = b) 18 := by
        refine (SHT.asgV (by simp [ADJ, Ex.depth]) ?_).cost_le (by simp [ADJ, Ex.size])
        intro σ hσ; rw [hσ]
        have eadj : EV cx.W σ4 (ADJ 42 43) (adjZ cx (uL cx Δ' d a) (uL cx Δ' d b)) :=
          EV_ADJ hB4 42 43 _ _ (by norm_num)
            (by rw [hσ4, upd_ne (by norm_num), hσ3, upd_ne (by norm_num), hσ2, Function.update_self])
            (by rw [hσ4, upd_ne (by norm_num), hσ3, Function.update_self]) hua hub (by omega)
        have e44 : EV cx.W σ4 (.v 44) (bz x a * bz x b) := EV.v (by norm_num) (by rw [hσ4, Function.update_self])
        have hm := EV.mul e44 eadj (B01.nab (((bz_01 x a).mul (bz_01 x b)).mul (B01.ite _)) (by omega))
        have hs := EV.sub (EV.c1 (W := cx.W) (σ := σ4) (by omega)) hm
          (B01.nab (((bz_01 x a).mul (bz_01 x b)).mul (B01.ite _)).one_sub (by omega))
        have hacc' : ∀ k, B01 (acc' k) := fun k => (hacc a).mul (g0r_01 cx Δ' d x a k)
        refine ⟨by norm_num, acc' (b + 1), (EV.mul (EV.v (z := acc' b) (by norm_num)
          ((g4 40 (by norm_num) (by norm_num) (by norm_num)).trans h40)) hs ?_).eq ?_, ?_⟩
        · have : acc' b * (1 - bz x a * bz x b * adjZ cx (uL cx Δ' d a) (uL cx Δ' d b)) = acc' (b + 1) := by
            simp only [acc', g0r, Finset.prod_range_succ]; ring
          rw [this]; exact B01.nab (hacc' _) (by omega)
        · simp only [acc', g0r, Finset.prod_range_succ]; ring
        · refine ⟨⟨⟨hP40 σ4 _ hP4, ?_⟩, Function.update_self _ _ _⟩, ?_⟩
          · rw [upd_ne (by norm_num), g4 39 (by norm_num) (by norm_num) (by norm_num)]; exact h39
          · rw [upd_ne (by norm_num), g4 41 (by norm_num) (by norm_num) (by norm_num)]; exact h41
      simp only [St.seqs]
      exact (SHT.seq t1 (SHT.seq t2 (SHT.seq t3 t4))).cost_le (by norm_num))
  simp only [G0, St.seqs]
  refine (SHT.seq s1 (SHT.seq (s2.mono (fun σ h => h) (fun σ h => ⟨h.1.1, by rw [h.1.2]; simp [acc]⟩) le_rfl)
    (s3.mono (fun σ h => h) (fun σ h => ⟨h.1.1, by rw [h.1.2]; rfl⟩) le_rfl))).cost_le ?_
  simp [BIT, P2, RA, AR, Ex.size]; omega

end KColoringFaster.ZB
end

section
open Classical

namespace KColoringFaster.ZB
open KColoringFaster.ListBootstrap KColoringFaster.ListBootstrap.Enc KColoringFaster.RAM KColoringFaster.TB

variable (cx : Cx) (Δ' d : ℕ)

noncomputable def tcnt (x s : ℕ) : ℤ :=
  ∑ u ∈ Finset.range (CS cx Δ' d 0).card, bz x u * adjZ cx (sL cx Δ' d s) (uL cx Δ' d u)

noncomputable def TLset (x M : ℕ) : Finset ℕ :=
  (Finset.range (CS cx Δ' d 1).card).filter (fun s => M.testBit s ∧ 1 ≤ tcnt cx Δ' d x s)

def STL (a : ℕ) : Prop := a = 39 ∨ a = 41 ∨ a = 42 ∨ a = 43 ∨ a = 44 ∨ a = 59 ∨ a = 63 ∨ Sl cx 28 a

noncomputable def TLBc (m : ℕ) : ℕ := 13 + (2 + (9 + (forCost m 1 35 + 19)))

theorem tlist_ht {C D : ℕ} (hRm : Room cx C D) (x Mv M : ℕ) (hM : 16 ≤ M ∧ M < 64 ∧ ¬ STL cx M)
    (hx : x < 2 ^ (CS cx Δ' d 0).card) (hMv : Mv < 2 ^ (CS cx Δ' d 1).card) (P : (ℕ → ℤ) → Prop)
    (hPF : ∀ σ1 σ, P σ1 → Fr σ1 (STL cx) σ → P σ)
    (hread : ∀ σ, P σ → RC cx Δ' d σ ∧ σ 36 = x ∧ σ M = Mv) :
    SHT cx.W (TLIST M) P
      (fun σ => P σ ∧ Arr cx 28 (TLset cx Δ' d x Mv).card (fun i => (atIn (TLset cx Δ' d x Mv) i : ℤ)) σ ∧
        σ 59 = (TLset cx Δ' d x Mv).card)
      (2 + forCost (CS cx Δ' d 1).card 1 (TLBc (CS cx Δ' d 0).card)) := by
  have hZ := cx.Z_eq; have hnL := cx.n_le_L
  have hR := hRm.roomA; unfold RoomA at hR
  have hn1 : cx.I.n + 1 ≤ cx.L := by nlinarith [cx.L_ge]
  have hc0 := CS_card_le cx Δ' d 0; have hc1 := CS_card_le cx Δ' d 1
  set m := (CS cx Δ' d 0).card with hm
  set q := (CS cx Δ' d 1).card with hq
  have hpw : ∀ e ≤ cx.I.n, 2 ^ e < 2 ^ cx.W := fun e he => hRm.pw (by nlinarith)
  have hxW : x < 2 ^ cx.W := lt_of_lt_of_le hx (le_of_lt (hpw m hc0))
  have hMW : Mv < 2 ^ cx.W := lt_of_lt_of_le hMv (le_of_lt (hpw q hc1))
  have hPu : ∀ σ a (z : ℤ), STL cx a → P σ → P (Function.update σ a z) :=
    fun σ a z ha h => hPF σ _ h (Fr.rfl'.upd ha z)
  set S := TLset cx Δ' d x Mv with hS
  have hSq : S ⊆ Finset.range q := Finset.filter_subset _ _
  have hpos : ∀ v, posIn S v ≤ v := fun v => by
    unfold posIn
    calc (S.filter (· < v)).card ≤ (Finset.range v).card :=
          Finset.card_le_card (fun y hy => Finset.mem_range.2 (Finset.mem_filter.1 hy).2)
      _ = v := Finset.card_range v
  let Inv : ℕ → (ℕ → ℤ) → Prop := fun v σ => P σ ∧
    Arr cx 28 (posIn S v) (fun i => (atIn S i : ℤ)) σ ∧ σ 59 = posIn S v
  have hInvu : ∀ v σ a (z : ℤ), (a = 39 ∨ a = 41 ∨ a = 42 ∨ a = 43 ∨ a = 44 ∨ a = 63) →
      Inv v σ → Inv v (Function.update σ a z) := fun v σ a z ha ⟨h1, h2, h3⟩ =>
    ⟨hPu σ a z (by unfold STL; omega) h1, h2.upd (fun i hi => by unfold Cx.ar; omega) _,
      by rw [upd_ne (by omega)]; exact h3⟩
  refine SHT.seq (R := fun σ => Inv 0 σ) (SHT.asgV (by simp [Ex.depth]) ?_)
    ((SHT.forL q Inv (Tb := TLBc m) (by norm_num) (by simp [Ex.depth]) (by have := hpw 0 (by omega); omega)
      ?_ ?_ ?_ ?_).mono (fun σ h => h) ?_ le_rfl)
  · intro σ h
    refine ⟨by norm_num, 0, EV.c0, hPu σ 59 0 (by unfold STL; omega) h, fun i hi => absurd hi (by simp [posIn]), ?_⟩
    rw [Function.update_self]; simp [posIn]
  · intro σ h; exact hInvu 0 σ 39 0 (Or.inl rfl) h
  · rintro k σ _ ⟨hP, _⟩
    exact ⟨by norm_num [Ex.ok], by simp only [Ex.eval, (hread σ hP).1.r28, hq]⟩
  · intro k σ z hI; exact hInvu k σ 39 z (Or.inl rfl) hI
  · intro s hs
    refine SHT.pin ?_
    rintro σ1 ⟨⟨hP, hA, h59⟩, h39⟩
    obtain ⟨hRC, h36, hMv'⟩ := hread σ1 hP
    have hB := hRC.base
    have hsn : sL cx Δ' d s < cx.I.n := atIn_lt cx Δ' d 1 hs
    let Q : (ℕ → ℤ) → Prop := fun σ => Inv s σ ∧ σ 39 = s ∧ σ 44 = bz Mv s ∧ σ 42 = sL cx Δ' d s
    have hQu : ∀ σ a (z : ℤ), (a = 41 ∨ a = 43 ∨ a = 63) → Q σ → Q (Function.update σ a z) :=
      fun σ a z ha ⟨h1, h2, h3, h4⟩ => ⟨hInvu s σ a z (by omega) h1, by rw [upd_ne (by omega)]; exact h2,
        by rw [upd_ne (by omega)]; exact h3, by rw [upd_ne (by omega)]; exact h4⟩
    obtain ⟨σ2, hσ2⟩ : ∃ σ2, σ2 = Function.update σ1 44 (bz Mv s) := ⟨_, rfl⟩
    have t1 : SHT cx.W (.asg 44 (BIT (.v M) (P2 39))) (· = σ1) (· = σ2) 13 := by
      refine (SHT.asgV (by simp [BIT, P2, RA, AR, Ex.depth]) ?_).cost_le (by simp [BIT, P2, RA, AR, Ex.size])
      intro σ hσ; rw [hσ]
      exact ⟨by norm_num, _, EV_BIT (EV.v (W := cx.W) (r := M) hM.1 hMv')
        (hRC.P2 cx Δ' d hRm (by norm_num) h39 (by omega)) hMW (by omega), hσ2.symm⟩
    obtain ⟨σ3, hσ3⟩ : ∃ σ3, σ3 = Function.update σ2 41 0 := ⟨_, rfl⟩
    have t2 : SHT cx.W (.asg 41 (.c 0)) (· = σ2) (· = σ3) 2 := by
      apply SHT.asgV (by simp [Ex.depth]); intro σ hσ; rw [hσ]
      exact ⟨by norm_num, 0, EV.c0, hσ3.symm⟩
    have hI2 : Inv s σ2 := hσ2 ▸ hInvu s σ1 44 _ (by omega) ⟨hP, hA, h59⟩
    have hI3 : Inv s σ3 := hσ3 ▸ hInvu s σ2 41 _ (by omega) hI2
    have g3 : ∀ y, y ≠ 41 → y ≠ 44 → σ3 y = σ1 y := fun y h1 h2 => by rw [hσ3, upd_ne h1, hσ2, upd_ne h2]
    obtain ⟨σ4, hσ4⟩ : ∃ σ4, σ4 = Function.update σ3 42 (sL cx Δ' d s : ℕ) := ⟨_, rfl⟩
    have t3 : SHT cx.W (.asg 42 (RA 16 39)) (· = σ3) (· = σ4) 9 := by
      apply SHT.asgV (by simp [RA_depth]); intro σ hσ; rw [hσ]
      have hRC3 := (hread σ3 hI3.1).1
      exact ⟨by norm_num, _, EV_RA hRC3.base (by norm_num) (by rw [g3 39 (by norm_num) (by norm_num)]; exact h39)
        (by unfold Cx.ar; omega) (hRC3.l1 s hs), hσ4.symm⟩
    have hQ4 : Q σ4 := ⟨hσ4 ▸ hInvu s σ3 42 _ (by omega) hI3,
      by rw [hσ4, upd_ne (by norm_num), g3 39 (by norm_num) (by norm_num)]; exact h39,
      by rw [hσ4, upd_ne (by norm_num), hσ3, upd_ne (by norm_num), hσ2, Function.update_self],
      by rw [hσ4, Function.update_self]⟩
    let acc : ℕ → ℤ := fun k => ∑ u ∈ Finset.range k, bz x u * adjZ cx (sL cx Δ' d s) (uL cx Δ' d u)
    have hacc : ∀ k, 0 ≤ acc k ∧ acc k ≤ k := by
      intro k; induction k with
      | zero => simp [acc]
      | succ k ih =>
        have hb : B01 (bz x k * adjZ cx (sL cx Δ' d s) (uL cx Δ' d k)) := (bz_01 x k).mul (B01.ite _)
        simp only [acc, Finset.sum_range_succ] at ih ⊢
        rcases hb with h | h <;> rw [h] <;> push_cast <;> omega
    have s4 := foldS_ht (W := cx.W) (i := 43) (r := 41) (hi := .v 27)
      (B := .seq (.asg 63 (RA 14 43)) (.asg 41 (.add (.v 41) (.mul (BIT (.v 36) (P2 43)) (ADJ 42 63)))))
      (Tb := 35) m Q acc (by norm_num) (by norm_num) (by simp [Ex.depth]) (by have := hpw 0 (by omega); omega)
      (fun σ z h => hQu σ 43 z (by omega) h)
      (fun σ h => ⟨by norm_num [Ex.ok], by simp only [Ex.eval, (hread σ h.1.1).1.r27, hm]⟩) (by
        intro u hu
        refine SHT.pin ?_
        rintro τ1 ⟨⟨hQ, h41⟩, h43⟩
        have hRC1 := (hread τ1 hQ.1.1).1
        have hun : uL cx Δ' d u < cx.I.n := atIn_lt cx Δ' d 0 hu
        obtain ⟨τ2, hτ2⟩ : ∃ τ2, τ2 = Function.update τ1 63 (uL cx Δ' d u : ℕ) := ⟨_, rfl⟩
        have hQ2 : Q τ2 := hτ2 ▸ hQu τ1 63 _ (by omega) hQ
        have hRC2 := (hread τ2 hQ2.1.1).1
        have g2 : ∀ y, y ≠ 63 → τ2 y = τ1 y := fun y h => by rw [hτ2, upd_ne h]
        refine (SHT.seq (R := (· = τ2)) (SHT.asgV (by simp [RA_depth]) ?_)
          (SHT.asgV (by simp [BIT, P2, RA, AR, ADJ, Ex.depth]) ?_)).cost_le
          (by simp [BIT, P2, RA, AR, ADJ, Ex.size])
        · intro σ hσ; rw [hσ]
          exact ⟨by norm_num, _, EV_RA hRC1.base (by norm_num) h43 (by unfold Cx.ar; omega) (hRC1.l0 u hu), hτ2.symm⟩
        · intro σ hσ; rw [hσ]
          have bx := EV_BIT (EV.v (W := cx.W) (r := 36) (by norm_num) ((hread τ2 hQ2.1.1).2.1))
            (hRC2.P2 cx Δ' d hRm (r := 43) (by norm_num) (by rw [g2 43 (by norm_num)]; exact h43) (by omega))
            hxW (by omega)
          have eadj : EV cx.W τ2 (ADJ 42 63) (adjZ cx (sL cx Δ' d s) (uL cx Δ' d u)) :=
            EV_ADJ hRC2.base 42 63 _ _ (by norm_num) (by rw [g2 42 (by norm_num)]; exact hQ.2.2.2)
              (by rw [hτ2, Function.update_self]) hsn hun (by omega)
          have hb : B01 (bz x u * adjZ cx (sL cx Δ' d s) (uL cx Δ' d u)) := (bz_01 x u).mul (B01.ite _)
          have hm' := EV.mul bx eadj (B01.nab hb (by omega))
          have hsucc : acc u + bz x u * adjZ cx (sL cx Δ' d s) (uL cx Δ' d u) = acc (u + 1) := by
            simp only [acc, Finset.sum_range_succ]
          have hau := hacc (u + 1)
          refine ⟨by norm_num, acc (u + 1), (EV.add (EV.v (z := acc u) (by norm_num)
            (by rw [g2 41 (by norm_num)]; exact h41)) hm' ?_).eq hsucc, ?_⟩
          · rw [hsucc]; exact nabN hau.1 hau.2 (by have := hpw 0 (by omega); omega)
          · refine ⟨⟨hQu τ2 41 _ (by omega) hQ2, Function.update_self _ _ _⟩, ?_⟩
            rw [upd_ne (by norm_num), g2 43 (by norm_num)]; exact h43)
    have key : 1 ≤ bz Mv s * acc m ↔ s ∈ S := by
      rw [hS, TLset, Finset.mem_filter]
      simp only [Finset.mem_range]
      show _ ↔ s < q ∧ Mv.testBit s = true ∧ 1 ≤ acc m
      simp only [hs, true_and]
      unfold bz; split_ifs with hb <;> simp [hb]
    have hps := hpos s
    have t5 : SHT cx.W (.ite (.c 1) (.mul (.v 44) (.v 41)) (.seq (WA 28 59 (.v 39)) (.asg 59 (.add (.v 59) (.c 1)))) .skip)
        (fun σ => (Q σ ∧ σ 41 = acc m) ∧ σ 43 = m) (fun σ => Inv (s + 1) σ ∧ σ 39 = s) 19 := by
      have hev : ∀ σ, (Q σ ∧ σ 41 = acc m) ∧ σ 43 = m → EV cx.W σ (.mul (.v 44) (.v 41)) (bz Mv s * acc m) :=
        fun σ h => EV.mul (EV.v (by norm_num) h.1.1.2.2.1) (EV.v (by norm_num) h.1.2) (by
          have hb := bz_01 Mv s; have ha := hacc m
          rcases hb with hb | hb <;> rw [hb] <;> simp <;> have := hpw 0 (by omega) <;> omega)
      refine (SHT.ite (T1 := 13) (T2 := 0) (by simp [Ex.depth]) (by simp [Ex.depth])
        (fun σ h => ⟨(EV.c1 (W := cx.W) (σ := σ) (by omega)).1, (hev σ h).1⟩) ?_ ?_).cost_le
        (by simp [Ex.size])
      · refine SHT.pin ?_
        rintro σ ⟨⟨⟨⟨hI, h39', _, _⟩, _⟩, _⟩, hc⟩
        rw [(hev σ ⟨⟨⟨hI, h39', ‹_›, ‹_›⟩, ‹_›⟩, ‹_›⟩).2] at hc
        have hvS : s ∈ S := key.1 (by simpa [Ex.eval] using hc)
        have hps1 : posIn S (s + 1) = posIn S s + 1 := by rw [posIn_succ, if_pos hvS]
        obtain ⟨hPσ, hAσ, h59σ⟩ := hI
        have hBσ := (hread σ hPσ).1.base
        refine (SHT.seq (R := fun τ => τ = Function.update σ (cx.ar 28 (posIn S s)) s)
          (SHT.waV (cx := cx) (j := 28) (r := 59) (v := .v 39) (by simp [Ex.depth]) ?_)
          (SHT.asgV (i := 59) (e := .add (.v 59) (.c 1)) (by simp [Ex.depth]) ?_)).cost_le
          (by simp [AR, Ex.size])
        · intro τ hτ; subst hτ
          exact ⟨hBσ, by omega, posIn S s, s, h59σ, by unfold Cx.ar; omega, EV.v (by norm_num) h39', rfl⟩
        · rintro τ rfl
          have hrr : Function.update σ (cx.ar 28 (posIn S s)) (s : ℤ) 59 = posIn S s := by
            rw [upd_ne (by unfold Cx.ar; omega)]; exact h59σ
          refine ⟨by omega, _, EV.addN (EV.v (by omega) hrr) (EV.one (by omega)) (by omega), ?_, ?_⟩
          · refine ⟨hPu _ 59 _ (by unfold STL; omega) (hPu _ _ _ (by
              unfold STL; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Sl_ar cx (by omega)))))))))
              hPσ), ?_, ?_⟩
            · rw [hps1]
              refine (hAσ.snoc (z := (s : ℤ)) ?_).upd (fun i hi => by unfold Cx.ar; omega) _
              show (s : ℤ) = (atIn S (posIn S s) : ℤ); rw [atIn_posIn hvS]
            · rw [Function.update_self, hps1]
          · rw [upd_ne (by norm_num), upd_ne (by unfold Cx.ar; omega)]; exact h39'
      · apply (SHT.skip _).mono _ (fun _ h => h) le_rfl
        rintro σ ⟨⟨⟨⟨hI, h39', h44', h42'⟩, h41'⟩, h43'⟩, hc⟩
        rw [(hev σ ⟨⟨⟨hI, h39', h44', h42'⟩, h41'⟩, h43'⟩).2] at hc
        have hvS : s ∉ S := fun h => hc (by simpa [Ex.eval] using key.2 h)
        have hps1 : posIn S (s + 1) = posIn S s := by rw [posIn_succ, if_neg hvS]; rfl
        obtain ⟨hPσ, hAσ, h59σ⟩ := hI
        exact ⟨⟨hPσ, by rw [hps1]; exact hAσ, by rw [hps1]; exact h59σ⟩, h39'⟩
    simp only [TLB, St.seqs]
    refine (SHT.seq t1 (SHT.seq t2 (SHT.seq t3 (SHT.seq (R := fun σ => (Q σ ∧ σ 41 = acc m) ∧ σ 43 = m)
      (s4.mono (fun σ h => ⟨h ▸ hQ4, by rw [h, hσ4, upd_ne (by norm_num), hσ3, Function.update_self]; simp [acc]⟩) (fun σ h => h) le_rfl) t5)))).cost_le ?_
    · unfold TLBc; simp [Ex.size]
  · rintro σ ⟨⟨hP, hA, h59⟩, _⟩
    have : posIn S q = S.card := posIn_of_subset hSq
    rw [this] at hA h59
    exact ⟨hP, hA, h59⟩

noncomputable def tmf (τ F : ℕ) (TL : ℕ → ℕ) (k : ℕ) : ℤ :=
  ∑ i ∈ Finset.range k, bz τ i * bz F (TL i) * (2 : ℤ) ^ TL i

def STM (a : ℕ) : Prop := a = 39 ∨ a = 41 ∨ a = 42 ∨ a = 44 ∨ a = 60

theorem tmf_bnd (n τ F : ℕ) (TL : ℕ → ℕ) (len : ℕ) (hTL : ∀ i < len, TL i ≤ n) :
    ∀ k ≤ len, 0 ≤ tmf τ F TL k ∧ tmf τ F TL k ≤ ((k * 2 ^ n : ℕ) : ℤ) := by
  intro k; induction k with
  | zero => intro _; simp [tmf]
  | succ k ih =>
    intro hk
    obtain ⟨i1, i2⟩ := ih (by omega)
    have hp : (2:ℤ) ^ TL k ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) (hTL k (by omega))
    have hp0 : (0:ℤ) ≤ 2 ^ TL k := by positivity
    rw [tmf, Finset.sum_range_succ]; rw [tmf] at i1 i2
    push_cast at i2 ⊢
    refine ⟨?_, ?_⟩ <;>
    rcases bz_01 τ k with h | h <;> rcases bz_01 F (TL k) with h' | h' <;> rw [h, h'] <;> nlinarith

theorem tm_ht {C D : ℕ} (hRm : Room cx C D) (τ Fv F len : ℕ) (TL : ℕ → ℕ) (hF : 16 ≤ F ∧ ¬ STM F)
    (hlen : len ≤ cx.I.n) (hTL : ∀ i < len, TL i ≤ cx.I.n) (hτ : τ < 2 ^ cx.W) (hFv : Fv < 2 ^ cx.W)
    (P : (ℕ → ℤ) → Prop) (hPF : ∀ σ1 σ, P σ1 → Fr σ1 STM σ → P σ)
    (hread : ∀ σ, P σ → RC cx Δ' d σ ∧ σ 37 = τ ∧ σ F = Fv ∧ σ 59 = len ∧
      Arr cx 28 len (fun i => (TL i : ℤ)) σ) :
    SHT cx.W (TM F) P (fun σ => P σ ∧ σ 60 = tmf τ Fv TL len) (2 + forCost len 1 50) := by
  have hZ := cx.Z_eq; have hnL := cx.n_le_L
  have hR := hRm.roomA; unfold RoomA at hR
  have hn1 : cx.I.n + 1 ≤ cx.L := by nlinarith [cx.L_ge]
  have hpw : ∀ e ≤ cx.I.n, 2 ^ e < 2 ^ cx.W := fun e he => hRm.pw (by nlinarith)
  have hPu : ∀ σ a (z : ℤ), STM a → P σ → P (Function.update σ a z) :=
    fun σ a z ha h => hPF σ _ h (Fr.rfl'.upd ha z)
  have hbig : cx.I.n * 2 ^ cx.I.n + 2 ^ cx.I.n < 2 ^ cx.W := by
    have h1 : cx.I.n + 1 ≤ 2 ^ cx.I.n := Nat.lt_two_pow_self
    have h2 : 2 ^ cx.I.n * 2 ^ cx.I.n < 2 ^ cx.W := by rw [← pow_add]; exact hRm.pw (by nlinarith)
    nlinarith
  have hFn : ¬ (F = 39 ∨ F = 41 ∨ F = 42 ∨ F = 44 ∨ F = 60) := hF.2
  have s1 : SHT cx.W (.asg 60 (.c 0)) P (fun σ => P σ ∧ σ 60 = tmf τ Fv TL 0) 2 := by
    apply SHT.asgV (by simp [Ex.depth]); intro σ h
    exact ⟨by norm_num, 0, EV.c0, hPu σ 60 0 (by unfold STM; omega) h, by simp [tmf]⟩
  have s2 := foldS_ht (W := cx.W) (i := 39) (r := 60) (hi := .v 59) (B := TMB F) (Tb := 50) len P
    (tmf τ Fv TL) (by norm_num) (by norm_num) (by simp [Ex.depth]) (by have := hpw 0 (by omega); omega)
    (fun σ z h => hPu σ 39 z (by unfold STM; omega) h)
    (fun σ h => ⟨by norm_num [Ex.ok], by simp only [Ex.eval, (hread σ h).2.2.2.1]⟩) (by
      intro i hi
      refine SHT.pin ?_
      rintro σ1 ⟨⟨hP, h60⟩, h39⟩
      obtain ⟨hRC, h37, hFv', h59, hA⟩ := hread σ1 hP
      have hTi := hTL i hi
      obtain ⟨σ2, hσ2⟩ : ∃ σ2, σ2 = Function.update σ1 41 (TL i : ℕ) := ⟨_, rfl⟩
      have t1 : SHT cx.W (.asg 41 (RA 28 39)) (· = σ1) (· = σ2) 9 := by
        apply SHT.asgV (by simp [RA_depth]); intro σ hσ; rw [hσ]
        exact ⟨by norm_num, _, EV_RA hRC.base (by norm_num) h39 (by unfold Cx.ar; omega) (hA i hi), hσ2.symm⟩
      have hP2 : P σ2 := hσ2 ▸ hPu σ1 41 _ (by unfold STM; omega) hP
      have hRC2 := (hread σ2 hP2).1
      obtain ⟨σ3, hσ3⟩ : ∃ σ3, σ3 = Function.update σ2 42 (bz τ i) := ⟨_, rfl⟩
      have t2 : SHT cx.W (.asg 42 (BIT (.v 37) (P2 39))) (· = σ2) (· = σ3) 13 := by
        refine (SHT.asgV (by simp [BIT, P2, RA, AR, Ex.depth]) ?_).cost_le (by simp [BIT, P2, RA, AR, Ex.size])
        intro σ hσ; rw [hσ]
        exact ⟨by norm_num, _, EV_BIT (EV.v (W := cx.W) (r := 37) (by norm_num)
          (by rw [hσ2, upd_ne (by norm_num)]; exact h37))
          (hRC2.P2 cx Δ' d hRm (r := 39) (by norm_num) (by rw [hσ2, upd_ne (by norm_num)]; exact h39) (by omega))
          hτ (by omega), hσ3.symm⟩
      have hP3 : P σ3 := hσ3 ▸ hPu σ2 42 _ (by unfold STM; omega) hP2
      have hRC3 := (hread σ3 hP3).1
      have g3 : ∀ y, y ≠ 41 → y ≠ 42 → σ3 y = σ1 y := fun y h1 h2 => by rw [hσ3, upd_ne h2, hσ2, upd_ne h1]
      obtain ⟨σ4, hσ4⟩ : ∃ σ4, σ4 = Function.update σ3 44 (bz Fv (TL i)) := ⟨_, rfl⟩
      have t3 : SHT cx.W (.asg 44 (BIT (.v F) (P2 41))) (· = σ3) (· = σ4) 13 := by
        refine (SHT.asgV (by simp [BIT, P2, RA, AR, Ex.depth]) ?_).cost_le (by simp [BIT, P2, RA, AR, Ex.size])
        intro σ hσ; rw [hσ]
        exact ⟨by norm_num, _, EV_BIT (EV.v (W := cx.W) (r := F) hF.1
          (by rw [g3 F (by omega) (by omega)]; exact hFv'))
          (hRC3.P2 cx Δ' d hRm (r := 41) (by norm_num) (by rw [hσ3, upd_ne (by norm_num), hσ2, Function.update_self])
            hTi) hFv (by omega), hσ4.symm⟩
      have hP4 : P σ4 := hσ4 ▸ hPu σ3 44 _ (by unfold STM; omega) hP3
      have hRC4 := (hread σ4 hP4).1
      have hb := tmf_bnd cx.I.n τ Fv TL len hTL (i + 1) hi
      have hsucc : tmf τ Fv TL i + bz τ i * bz Fv (TL i) * ((2 ^ TL i : ℕ) : ℤ) = tmf τ Fv TL (i + 1) := by
        simp only [tmf, Finset.sum_range_succ]; push_cast; ring
      have hpi : 2 ^ TL i < 2 ^ cx.W := hpw _ hTi
      have t4 : SHT cx.W (.asg 60 (.add (.v 60) (.mul (.mul (.v 42) (.v 44)) (P2 41)))) (· = σ4)
          (fun σ => (P σ ∧ σ 60 = tmf τ Fv TL (i + 1)) ∧ σ 39 = i) 15 := by
        refine (SHT.asgV (by simp [P2, RA, AR, Ex.depth]) ?_).cost_le (by simp [P2, RA, AR, Ex.size])
        intro σ hσ; rw [hσ]
        have e42 : EV cx.W σ4 (.v 42) (bz τ i) := EV.v (by norm_num) (by rw [hσ4, upd_ne (by norm_num), hσ3, Function.update_self])
        have e44 : EV cx.W σ4 (.v 44) (bz Fv (TL i)) := EV.v (by norm_num) (by rw [hσ4, Function.update_self])
        have ep := hRC4.P2 cx Δ' d hRm (r := 41) (by norm_num)
          (by rw [hσ4, upd_ne (by norm_num), hσ3, upd_ne (by norm_num), hσ2, Function.update_self]) hTi
        have hb2 : B01 (bz τ i * bz Fv (TL i)) := (bz_01 τ i).mul (bz_01 Fv (TL i))
        have em := EV.mul (EV.mul e42 e44 (B01.nab hb2 (by omega))) ep (by
          rcases hb2 with h | h <;> rw [h] <;> simp <;> omega)
        refine ⟨by norm_num, _, (EV.add (EV.v (z := tmf τ Fv TL i) (by norm_num)
          (by rw [hσ4, upd_ne (by norm_num), g3 60 (by norm_num) (by norm_num)]; exact h60)) em ?_).eq hsucc, ?_⟩
        · rw [hsucc]; exact nabN hb.1 hb.2 (by nlinarith)
        · refine ⟨⟨hPu σ4 60 _ (by unfold STM; omega) hP4, Function.update_self _ _ _⟩, ?_⟩
          rw [upd_ne (by norm_num), hσ4, upd_ne (by norm_num), g3 39 (by norm_num) (by norm_num)]; exact h39
      simp only [TMB, St.seqs]
      exact (SHT.seq t1 (SHT.seq t2 (SHT.seq t3 t4))).cost_le (by norm_num))
  unfold TM
  exact (SHT.seq s1 (s2.mono (fun σ h => h) (fun σ h => h.1) le_rfl)).cost_le (by simp [Ex.size])

end KColoringFaster.ZB
end

section
open Classical

namespace KColoringFaster.ZB
open Finset KColoringFaster.ListBootstrap KColoringFaster.ListBootstrap.Enc KColoringFaster.RAM KColoringFaster.TB
open KColoringFaster.IE (bits mem_bits bits_subset_range)

theorem bits_sum (B : Finset ℕ) : bits (∑ i ∈ B, 2 ^ i) = B := by simp [bits_eq]
theorem sum_bits (x : ℕ) : ∑ i ∈ bits x, 2 ^ i = x := by simp [bits_eq]

theorem Fr.ext {σ0 σ1 σ : ℕ → ℤ} {S S' : ℕ → Prop} (h1 : Fr σ0 S σ1) (h2 : Fr σ1 S' σ)
    (h : ∀ a, S' a → S a) : Fr σ0 S σ := fun a ha => (h2 a (fun h' => ha (h a h'))).trans (h1 a ha)

noncomputable def encN (S : Finset ℕ) (τ : ℕ) : ℕ := ∑ i ∈ bits τ, 2 ^ atIn S i

theorem atIn_inj' (S : Finset ℕ) {i j : ℕ} (hi : i < S.card) (hj : j < S.card) (h : atIn S i = atIn S j) :
    i = j := by
  rw [← (atIn_spec hi).2, h, (atIn_spec hj).2]

theorem encN_eq (S : Finset ℕ) {τ : ℕ} (hτ : τ < 2 ^ S.card) :
    encN S τ = ∑ t ∈ (bits τ).image (atIn S), 2 ^ t := by
  unfold encN; rw [sum_image]
  intro i hi j hj h
  exact atIn_inj' S (mem_range.1 (bits_subset_range hτ hi)) (mem_range.1 (bits_subset_range hτ hj)) h

theorem bits_encN (S : Finset ℕ) {τ : ℕ} (hτ : τ < 2 ^ S.card) : bits (encN S τ) = (bits τ).image (atIn S) := by
  rw [encN_eq S hτ, bits_sum]

theorem bits_encN_sub (S : Finset ℕ) {τ : ℕ} (hτ : τ < 2 ^ S.card) : bits (encN S τ) ⊆ S := by
  rw [bits_encN S hτ]; intro t ht
  obtain ⟨i, hi, rfl⟩ := mem_image.1 ht
  exact (atIn_spec (mem_range.1 (bits_subset_range hτ hi))).1

theorem img_back (S : Finset ℕ) {τ : ℕ} (hτ : τ < 2 ^ S.card) :
    ((bits τ).image (atIn S)).image (posIn S) = bits τ := by
  rw [image_image]; conv_rhs => rw [← image_id (s := bits τ)]
  apply image_congr; intro i hi; exact (atIn_spec (mem_range.1 (bits_subset_range hτ hi))).2

theorem encN_inj (S : Finset ℕ) {τ1 τ2 : ℕ} (h1 : τ1 < 2 ^ S.card) (h2 : τ2 < 2 ^ S.card)
    (h : encN S τ1 = encN S τ2) : τ1 = τ2 := by
  have e : bits τ1 = bits τ2 := by
    rw [← img_back S h1, ← img_back S h2, ← bits_encN S h1, ← bits_encN S h2, h]
  rw [← sum_bits τ1, ← sum_bits τ2, e]

theorem encN_surj (S : Finset ℕ) {t : ℕ} (ht : bits t ⊆ S) : ∃ τ < 2 ^ S.card, encN S τ = t := by
  have hB : (bits t).image (posIn S) ⊆ range S.card := by
    intro i hi; obtain ⟨s, hs, rfl⟩ := mem_image.1 hi; exact mem_range.2 (posIn_lt (ht hs))
  refine ⟨∑ i ∈ (bits t).image (posIn S), 2 ^ i, Nat.geomSum_lt le_rfl (fun i hi => mem_range.1 (hB hi)), ?_⟩
  have hl : ∑ i ∈ (bits t).image (posIn S), 2 ^ i < 2 ^ S.card :=
    Nat.geomSum_lt le_rfl (fun i hi => mem_range.1 (hB hi))
  rw [encN_eq S hl, bits_sum, image_image]
  conv_rhs => rw [← sum_bits t]
  apply sum_congr _ (fun _ _ => rfl)
  conv_rhs => rw [← image_id (s := bits t)]
  apply image_congr; intro s hs; exact atIn_posIn (ht hs)

theorem encN_lt (S : Finset ℕ) {q τ : ℕ} (hS : S ⊆ range q) (hτ : τ < 2 ^ S.card) : encN S τ < 2 ^ q := by
  rw [encN_eq S hτ]
  exact Nat.geomSum_lt le_rfl (fun t ht => mem_range.1 (hS (bits_encN_sub S hτ (by rw [bits_encN S hτ]; exact ht))))

theorem tmf_enc (S : Finset ℕ) (F τ : ℕ) (hF : ∀ s ∈ S, F.testBit s = true) (hτ : τ < 2 ^ S.card) :
    tmf τ F (atIn S) S.card = (encN S τ : ℤ) := by
  unfold tmf encN
  push_cast
  rw [← sum_filter_add_sum_filter_not (range S.card) (fun i => τ.testBit i = true)]
  have h1 : (range S.card).filter (fun i => τ.testBit i = true) = bits τ := by
    ext i; simp only [mem_filter, mem_range, mem_bits]; constructor
    · exact fun h => h.2
    · intro h; exact ⟨mem_range.1 (bits_subset_range hτ (mem_bits.2 h)), h⟩
  rw [h1, sum_eq_zero (s := (range S.card).filter _) (fun i hi => by simp [bz, (mem_filter.1 hi).2]), add_zero]
  apply sum_congr rfl; intro i hi
  have hiS := (atIn_spec (mem_range.1 (bits_subset_range hτ hi))).1
  simp [bz, mem_bits.1 hi, hF _ hiS]

variable (cx : Cx) (Δ' d : ℕ)

theorem TLset_sub (x M : ℕ) : TLset cx Δ' d x M ⊆ range (CS cx Δ' d 1).card := filter_subset _ _
theorem TLset_bit (x M : ℕ) : ∀ s ∈ TLset cx Δ' d x M, M.testBit s = true :=
  fun _ hs => (mem_filter.1 hs).2.1

def SIX (b x : ℕ) (a : ℕ) : Prop :=
  (a = 37 ∨ (39 ≤ a ∧ a ≤ 44)) ∨ (59 ≤ a ∧ a ≤ 63) ∨ Sl cx 28 a ∨
    ∃ t < 2 ^ (CS cx Δ' d 1).card, a = b + t * 2 ^ (CS cx Δ' d 0).card + x

noncomputable def G0c (m : ℕ) : ℕ := 2 + forCost m 1 32 + forCost m 1 (forCost m 1 71)
noncomputable def TLc (m q : ℕ) : ℕ := 2 + forCost q 1 (TLBc m)
noncomputable def INITXc (m q len : ℕ) : ℕ :=
  G0c m + (TLc m q + forCost (2 ^ len) 8 (2 + forCost len 1 50 + 9))

theorem initx_ht {C D : ℕ} (hRm : Room cx C D) (x b DX SX : ℕ) (hx : x < 2 ^ (CS cx Δ' d 0).card)
    (hDX : DX < 2 ^ (CS cx Δ' d 0).card) (hSX : SX < 2 ^ (CS cx Δ' d 1).card) (σ0 : ℕ → ℤ)
    (hRC : RC cx Δ' d σ0) (h36 : σ0 36 = x) (h56 : σ0 56 = b) (h57 : σ0 57 = DX) (h58 : σ0 58 = SX)
    (h32 : σ0 32 = 2 ^ (CS cx Δ' d 0).card) (hb : cx.ar 64 0 ≤ b)
    (hbW : b + 2 ^ (CS cx Δ' d 1).card * 2 ^ (CS cx Δ' d 0).card < 2 ^ cx.W) :
    SHT cx.W INITX (· = σ0)
      (fun σ => Fr σ0 (SIX cx Δ' d b x) σ ∧ ∀ t < 2 ^ (CS cx Δ' d 1).card,
        σ (b + t * 2 ^ (CS cx Δ' d 0).card + x) =
          if bits t ⊆ TLset cx Δ' d x SX then g0f cx Δ' d x DX else σ0 (b + t * 2 ^ (CS cx Δ' d 0).card + x))
      (INITXc (CS cx Δ' d 0).card (CS cx Δ' d 1).card (TLset cx Δ' d x SX).card) := by
  have hZ := cx.Z_eq; have hnL := cx.n_le_L
  have hR := hRm.roomA; unfold RoomA at hR
  have hn1 : cx.I.n + 1 ≤ cx.L := by nlinarith [cx.L_ge]
  have hc0 := CS_card_le cx Δ' d 0; have hc1 := CS_card_le cx Δ' d 1
  set m := (CS cx Δ' d 0).card with hm
  set q := (CS cx Δ' d 1).card with hq
  set S := TLset cx Δ' d x SX with hS
  set len := S.card with hlen
  have hpw : ∀ e ≤ cx.I.n, 2 ^ e < 2 ^ cx.W := fun e he => hRm.pw (by nlinarith)
  have hSq : S ⊆ range q := TLset_sub cx Δ' d x SX
  have hlq : len ≤ q := by have := card_le_card hSq; simpa using this
  have hbig : b + 2 ^ q * 2 ^ m < 2 ^ cx.W := hbW
  have hb64 : 64 ≤ b := by unfold Cx.ar at hb; omega
  have hcell : ∀ t x', b + t * 2 ^ m + x' = b + t * 2 ^ m + x' := fun _ _ => rfl
  have hSIX : ∀ a, SIX cx Δ' d b x a → (35 ≤ a ∧ a < 64) ∨ cx.ar 22 0 ≤ a := by
    intro a ha; rcases ha with h | h | h | ⟨t, _, rfl⟩
    · left; omega
    · left; omega
    · right; unfold Sl at h; unfold Cx.ar at h ⊢; nlinarith [h.1]
    · right; unfold Cx.ar at hb ⊢; omega
  have hcne : ∀ t a, a < 64 → b + t * 2 ^ m + x ≠ a := fun t a ha => by omega

  have cinj : ∀ t t', b + t * 2 ^ m + x = b + t' * 2 ^ m + x → t = t' := fun t t' h => by
    have : t * 2 ^ m = t' * 2 ^ m := by omega
    exact Nat.eq_of_mul_eq_mul_right (by positivity) this

  have hcSl : ∀ t, ¬ Sl cx 28 (b + t * 2 ^ m + x) := fun t h => by unfold Sl at h; unfold Cx.ar at h hb; omega
  let P1 : (ℕ → ℤ) → Prop := fun σ => Fr σ0 (SIX cx Δ' d b x) σ ∧
    ∀ t, σ (b + t * 2 ^ m + x) = σ0 (b + t * 2 ^ m + x)
  have s1 := g0_ht cx Δ' d hRm x DX hx hDX P1
    (fun σ1 σ h1 h2 => ⟨Fr.ext h1.1 h2 (fun a ha => Or.inl (by omega)),
      fun t => by rw [h2 _ (by omega)]; exact h1.2 t⟩)
    (fun σ h => ⟨hRC.fr cx Δ' d h.1 hSIX, by rw [h.1 36 (by unfold SIX Sl Cx.ar; omega)]; exact h36,
      by rw [h.1 57 (by unfold SIX Sl Cx.ar; omega)]; exact h57⟩)

  let P2' : (ℕ → ℤ) → Prop := fun σ => Fr σ0 (SIX cx Δ' d b x) σ ∧ σ 40 = g0f cx Δ' d x DX
  have s2 := tlist_ht cx Δ' d hRm x SX 58 ⟨by norm_num, by norm_num, by unfold STL Sl Cx.ar; omega⟩ hx hSX
    (fun σ => P1 σ ∧ σ 40 = g0f cx Δ' d x DX)
    (fun σ1 σ h1 h2 => ⟨⟨Fr.ext h1.1.1 h2 (fun a ha => by
        unfold STL at ha; unfold SIX; rcases ha with h | h | h | h | h | h | h | h <;> first | omega | (right; right; left; exact h)),
        fun t => by
          rw [h2 _ (by unfold STL; intro h; rcases h with h | h | h | h | h | h | h | h <;> first | omega | exact hcSl t h)]
          exact h1.1.2 t⟩,
      by rw [h2 40 (by unfold STL Sl Cx.ar; omega)]; exact h1.2⟩)
    (fun σ h => ⟨hRC.fr cx Δ' d h.1.1 hSIX, by rw [h.1.1 36 (by unfold SIX Sl Cx.ar; omega)]; exact h36,
      by rw [h.1.1 58 (by unfold SIX Sl Cx.ar; omega)]; exact h58⟩)

  let Inv : ℕ → (ℕ → ℤ) → Prop := fun τ σ => (P2' σ ∧
    Arr cx 28 len (fun i => (atIn S i : ℤ)) σ ∧ σ 59 = len) ∧
    ∀ t < 2 ^ q, σ (b + t * 2 ^ m + x) =
      if ∃ τ' < τ, encN S τ' = t then g0f cx Δ' d x DX else σ0 (b + t * 2 ^ m + x)
  have hInvR : ∀ τ σ a (z : ℤ), (a = 37 ∨ STM a) → Inv τ σ → Inv τ (Function.update σ a z) := by
    intro τ σ a z ha ⟨⟨⟨hF, h40⟩, hA, h59⟩, hc⟩
    have ha64 : a < 64 := by unfold STM at ha; omega
    refine ⟨⟨⟨hF.upd (by unfold SIX; unfold STM at ha; omega) z, by rw [upd_ne (by unfold STM at ha; omega)]; exact h40⟩,
      hA.upd (fun i hi => by unfold Cx.ar; omega) z, by rw [upd_ne (by unfold STM at ha; omega)]; exact h59⟩, ?_⟩
    intro t ht; rw [upd_ne (hcne t a ha64)]; exact hc t ht
  have hRCI : ∀ τ σ, Inv τ σ → RC cx Δ' d σ := fun τ σ h => hRC.fr cx Δ' d h.1.1.1 hSIX
  have hrd : ∀ σ, Fr σ0 (SIX cx Δ' d b x) σ → σ 36 = x ∧ σ 56 = b ∧ σ 58 = SX ∧ σ 32 = 2 ^ m := fun σ h =>
    ⟨by rw [h 36 (by unfold SIX Sl Cx.ar; omega)]; exact h36, by rw [h 56 (by unfold SIX Sl Cx.ar; omega)]; exact h56,
     by rw [h 58 (by unfold SIX Sl Cx.ar; omega)]; exact h58, by rw [h 32 (by unfold SIX Sl Cx.ar; omega)]; exact h32⟩
  have s3 : SHT cx.W (St.forL 37 (P2 59) (.seq (TM 58) (.wr CELL (.v 40)))) (Inv 0)
      (fun σ => Inv (2 ^ len) σ ∧ σ 37 = 2 ^ len) (forCost (2 ^ len) 8 (2 + forCost len 1 50 + 9)) := by
    refine (SHT.forL (2 ^ len) Inv (Tb := 2 + forCost len 1 50 + 9) (by norm_num) (by simp [P2, RA, AR, Ex.depth])
      (by have := hRm.pw (e := len + 2) (by nlinarith); have h4 : 2 ^ (len + 2) = 2 ^ len * 4 := by
            rw [pow_add]; norm_num
          have := Nat.one_le_two_pow (n := len); omega) ?_ ?_ ?_ ?_).cost_le (by simp [P2, RA, AR, Ex.size])
    · intro σ h; exact hInvR 0 σ 37 0 (Or.inl rfl) h
    · intro τ σ _ h
      have e := (hRCI τ σ h).P2 cx Δ' d hRm (r := 59) (by norm_num) h.1.2.2 (by omega)
      exact ⟨e.1, by rw [e.2]; try push_cast⟩
    · intro τ σ z h; exact hInvR τ σ 37 z (Or.inl rfl) h
    · intro τ hτ
      have hτW : τ < 2 ^ cx.W := lt_trans hτ (hpw len (by omega))
      have hTL : ∀ i < len, atIn S i ≤ cx.I.n := fun i hi => by
        have := mem_range.1 (hSq (atIn_spec hi).1); omega
      have tm := tm_ht cx Δ' d hRm τ SX 58 len (atIn S) ⟨by norm_num, by unfold STM; omega⟩ (by omega) hTL hτW
        (lt_trans hSX (hpw q hc1)) (fun σ => Inv τ σ ∧ σ 37 = τ)
        (fun σ1 σ h1 h2 => by
          refine ⟨⟨⟨⟨Fr.ext h1.1.1.1.1 h2 (fun a ha => by unfold SIX; unfold STM at ha; omega),
            by rw [h2 40 (by unfold STM; omega)]; exact h1.1.1.1.2⟩,
            h1.1.1.2.1.fr h2 (fun i hi => by unfold STM Cx.ar; omega),
            by rw [h2 59 (by unfold STM; omega)]; exact h1.1.1.2.2⟩, fun t ht => ?_⟩,
            by rw [h2 37 (by unfold STM; omega)]; exact h1.2⟩
          rw [h2 _ (by unfold STM; omega)]; exact h1.1.2 t ht)
        (fun σ h => ⟨hRCI τ σ h.1, h.2, (hrd σ h.1.1.1.1).2.2.1, h.1.1.2.2, h.1.1.2.1⟩)
      have henc : tmf τ SX (atIn S) len = (encN S τ : ℤ) := tmf_enc S SX τ (TLset_bit cx Δ' d x SX) hτ
      have hencq : encN S τ < 2 ^ q := encN_lt S hSq hτ
      refine (SHT.seq tm (SHT.wrV (by simp [CELL, Ex.depth]) (by simp [Ex.depth]) ?_)).cost_le
        (by simp [CELL, Ex.size])
      rintro σ ⟨⟨hI, h37⟩, h60⟩
      obtain ⟨r36, r56, r58, r32⟩ := hrd σ hI.1.1.1
      have hA : b + encN S τ * 2 ^ m + x < 2 ^ cx.W := by
        have : encN S τ * 2 ^ m + x < 2 ^ q * 2 ^ m := by
          have := Nat.mul_le_mul_right (2 ^ m) (show encN S τ + 1 ≤ 2 ^ q by omega); rw [add_mul] at this; omega
        omega
      refine ⟨b + encN S τ * 2 ^ m + x, g0f cx Δ' d x DX, ?_, EV.v (by norm_num) hI.1.1.2, by omega, ?_⟩
      · have e60 : σ 60 = ((encN S τ : ℕ) : ℤ) := by rw [h60, henc]
        have e32 : σ 32 = ((2 ^ m : ℕ) : ℤ) := by rw [r32]; push_cast; rfl
        unfold CELL
        exact EV.addN (EV.addN (EV.v (by norm_num) r56) (EV.mulN (EV.v (by norm_num) e60) (EV.v (by norm_num) e32)
          (by omega)) (by omega)) (EV.v (by norm_num) r36) hA
      · obtain ⟨⟨⟨hF, h40⟩, hAr, h59⟩, hc⟩ := hI
        refine ⟨⟨⟨⟨hF.upd (Or.inr (Or.inr (Or.inr ⟨encN S τ, hencq, rfl⟩))) _,
          by rw [upd_ne (by omega)]; exact h40⟩, hAr.upd (fun i hi => by
            intro h; unfold Cx.ar at h hb; omega) _,
          by rw [upd_ne (by omega)]; exact h59⟩, fun t ht => ?_⟩, by rw [upd_ne (by omega)]; exact h37⟩
        by_cases hte : t = encN S τ
        · subst hte; rw [Function.update_self, if_pos ⟨τ, by omega, rfl⟩]
        · rw [upd_ne (fun h => hte (cinj _ _ h)), hc t ht]
          congr 1; apply propext; constructor
          · rintro ⟨τ', h1, h2⟩; exact ⟨τ', by omega, h2⟩
          · rintro ⟨τ', h1, h2⟩
            rcases Nat.lt_succ_iff_lt_or_eq.1 h1 with h | h
            · exact ⟨τ', h, h2⟩
            · exact absurd (h ▸ h2).symm hte
  simp only [INITX, St.seqs]
  refine (SHT.seq (s1.mono (fun σ h => ⟨by rw [h]; exact Fr.rfl', fun t => by rw [h]⟩) (fun σ h => h) le_rfl)
    (SHT.seq s2 (s3.mono (fun σ h => ⟨⟨⟨h.1.1.1, h.1.2⟩, h.2.1, h.2.2⟩, fun t _ => by
      rw [if_neg (by rintro ⟨τ', h', _⟩; omega)]; exact h.1.1.2 t⟩) (fun σ h => h) le_rfl))).mono
    (fun σ h => h) ?_ ?_
  · rintro σ ⟨⟨⟨⟨hF, _⟩, _, _⟩, hc⟩, _⟩
    refine ⟨hF, fun t ht => ?_⟩
    rw [hc t ht]
    congr 1; apply propext; constructor
    · rintro ⟨τ', h1, rfl⟩; exact bits_encN_sub S h1
    · intro h; exact encN_surj S h
  · unfold INITXc TLc G0c; simp only [← hm, ← hq]; omega

end KColoringFaster.ZB
end

section
open Classical

namespace KColoringFaster.ZB
open Finset KColoringFaster.ListBootstrap KColoringFaster.ListBootstrap.Enc KColoringFaster.RAM KColoringFaster.TB
open KColoringFaster.IE (bits mem_bits bits_subset_range)

theorem cell_inj {M t t' x x' : ℕ} (hx : x < M) (hx' : x' < M) (h : t * M + x = t' * M + x') :
    t = t' ∧ x = x' := by
  rcases lt_trichotomy t t' with h1 | h1 | h1
  · have : (t + 1) * M ≤ t' * M := Nat.mul_le_mul_right _ h1
    nlinarith
  · subst h1; omega
  · have : (t' + 1) * M ≤ t * M := Nat.mul_le_mul_right _ h1
    nlinarith

variable (cx : Cx) (Δ' d : ℕ)

noncomputable def ZETAXc (m q len : ℕ) : ℕ :=
  13 + (1 + 1 + ((TLc m q + forCost (2 ^ len) 8 (2 + forCost len 1 50 + (8 + 16))) + 0 + 2))

theorem zetax_ht {C D : ℕ} (hRm : Room cx C D) (x b SX k : ℕ) (hx : x < 2 ^ (CS cx Δ' d 0).card)
    (hk : k < (CS cx Δ' d 0).card) (hSX : SX < 2 ^ (CS cx Δ' d 1).card) (σ0 : ℕ → ℤ)
    (hRC : RC cx Δ' d σ0) (h36 : σ0 36 = x) (h38 : σ0 38 = k) (h56 : σ0 56 = b) (h58 : σ0 58 = SX)
    (h32 : σ0 32 = 2 ^ (CS cx Δ' d 0).card) (hb : cx.ar 64 0 ≤ b)
    (hbW : b + 2 ^ (CS cx Δ' d 1).card * 2 ^ (CS cx Δ' d 0).card < 2 ^ cx.W)
    (hval : x.testBit k = true → ∀ t < 2 ^ (CS cx Δ' d 1).card,
      (σ0 (b + t * 2 ^ (CS cx Δ' d 0).card + x) +
        σ0 (b + t * 2 ^ (CS cx Δ' d 0).card + (x - 2 ^ k))).natAbs < 2 ^ cx.W) :
    SHT cx.W ZETAX (· = σ0)
      (fun σ => Fr σ0 (SIX cx Δ' d b x) σ ∧ ∀ t < 2 ^ (CS cx Δ' d 1).card,
        σ (b + t * 2 ^ (CS cx Δ' d 0).card + x) =
          if x.testBit k = true ∧ bits t ⊆ TLset cx Δ' d x SX then
            σ0 (b + t * 2 ^ (CS cx Δ' d 0).card + x) + σ0 (b + t * 2 ^ (CS cx Δ' d 0).card + (x - 2 ^ k))
          else σ0 (b + t * 2 ^ (CS cx Δ' d 0).card + x))
      (ZETAXc (CS cx Δ' d 0).card (CS cx Δ' d 1).card (TLset cx Δ' d x SX).card) := by
  have hZ := cx.Z_eq; have hnL := cx.n_le_L
  have hR := hRm.roomA; unfold RoomA at hR
  have hn1 : cx.I.n + 1 ≤ cx.L := by nlinarith [cx.L_ge]
  have hc0 := CS_card_le cx Δ' d 0; have hc1 := CS_card_le cx Δ' d 1
  set m := (CS cx Δ' d 0).card with hm
  set q := (CS cx Δ' d 1).card with hq
  set S := TLset cx Δ' d x SX with hS
  set len := S.card with hlen
  have hpw : ∀ e ≤ cx.I.n, 2 ^ e < 2 ^ cx.W := fun e he => hRm.pw (by nlinarith)
  have hSq : S ⊆ range q := TLset_sub cx Δ' d x SX
  have hlq : len ≤ q := by have := card_le_card hSq; simpa using this
  have hbig : b + 2 ^ q * 2 ^ m < 2 ^ cx.W := hbW
  have hb64 : 64 ≤ b := by unfold Cx.ar at hb; omega
  have hSIX : ∀ a, SIX cx Δ' d b x a → (35 ≤ a ∧ a < 64) ∨ cx.ar 22 0 ≤ a := by
    intro a ha; rcases ha with h | h | h | ⟨t, _, rfl⟩
    · left; omega
    · left; omega
    · right; unfold Sl at h; unfold Cx.ar at h ⊢; nlinarith [h.1]
    · right; unfold Cx.ar at hb ⊢; omega
  have hcne : ∀ t a, a < 64 → b + t * 2 ^ m + x ≠ a := fun t a ha => by omega
  have cinj : ∀ t t', b + t * 2 ^ m + x = b + t' * 2 ^ m + x → t = t' := fun t t' h => by
    have : t * 2 ^ m = t' * 2 ^ m := by omega
    exact Nat.eq_of_mul_eq_mul_right (by positivity) this
  have hcSl : ∀ t x', ¬ Sl cx 28 (b + t * 2 ^ m + x') := fun t x' h => by
    unfold Sl at h; unfold Cx.ar at h hb; omega
  have hk2 : 2 ^ k ≤ cx.I.n → True := fun _ => trivial
  have hrd : ∀ σ, Fr σ0 (SIX cx Δ' d b x) σ → σ 36 = x ∧ σ 56 = b ∧ σ 58 = SX ∧ σ 32 = 2 ^ m ∧ σ 38 = k :=
    fun σ h =>
    ⟨by rw [h 36 (by unfold SIX Sl Cx.ar; omega)]; exact h36, by rw [h 56 (by unfold SIX Sl Cx.ar; omega)]; exact h56,
     by rw [h 58 (by unfold SIX Sl Cx.ar; omega)]; exact h58, by rw [h 32 (by unfold SIX Sl Cx.ar; omega)]; exact h32,
     by rw [h 38 (by unfold SIX Sl Cx.ar; omega)]; exact h38⟩
  obtain ⟨σ1, hσ1⟩ : ∃ σ1, σ1 = Function.update σ0 61 (bz x k) := ⟨_, rfl⟩
  have hF1 : Fr σ0 (SIX cx Δ' d b x) σ1 := hσ1 ▸ Fr.rfl'.upd (by unfold SIX; omega) _
  have hc1' : ∀ t x', σ1 (b + t * 2 ^ m + x') = σ0 (b + t * 2 ^ m + x') := fun t x' => by
    rw [hσ1, upd_ne (by omega)]
  have t1 : SHT cx.W (.asg 61 (BIT (.v 36) (P2 38))) (· = σ0) (· = σ1) 13 := by
    refine (SHT.asgV (by simp [BIT, P2, RA, AR, Ex.depth]) ?_).cost_le (by simp [BIT, P2, RA, AR, Ex.size])
    intro σ hσ; rw [hσ]
    exact ⟨by norm_num, _, EV_BIT (EV.v (W := cx.W) (r := 36) (by norm_num) h36)
      (hRC.P2 cx Δ' d hRm (r := 38) (by norm_num) h38 (by omega)) (lt_trans hx (hpw m hc0)) (by omega), hσ1.symm⟩
  have hx2 : x < 2 ^ cx.W := lt_trans hx (hpw m hc0)

  have tb : x.testBit k = true → SHT cx.W (.seq (TLIST 58) (St.forL 37 (P2 59) (St.seqs [TM 58, .asg 62 CELL,
      .wr (.v 62) (.add (.rd (.v 62)) (.rd (.sub (.v 62) (P2 38))))]))) (· = σ1)
      (fun σ => Fr σ0 (SIX cx Δ' d b x) σ ∧ ∀ t < 2 ^ q, σ (b + t * 2 ^ m + x) =
          if x.testBit k = true ∧ bits t ⊆ S then
            σ0 (b + t * 2 ^ m + x) + σ0 (b + t * 2 ^ m + (x - 2 ^ k))
          else σ0 (b + t * 2 ^ m + x))
      (TLc m q + forCost (2 ^ len) 8 (2 + forCost len 1 50 + (8 + 16))) := by
    intro hbit
    have hxk : 2 ^ k ≤ x := Nat.ge_two_pow_of_testBit hbit
    have hk1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    let P1 : (ℕ → ℤ) → Prop := fun σ => Fr σ0 (SIX cx Δ' d b x) σ ∧
      ∀ t, σ (b + t * 2 ^ m + x) = σ0 (b + t * 2 ^ m + x)
    have s2 := tlist_ht cx Δ' d hRm x SX 58 ⟨by norm_num, by norm_num, by unfold STL Sl Cx.ar; omega⟩ hx hSX P1
      (fun σ1 σ h1 h2 => ⟨Fr.ext h1.1 h2 (fun a ha => by
          unfold STL at ha; unfold SIX; rcases ha with h | h | h | h | h | h | h | h <;> first | omega | (right; right; left; exact h)),
          fun t => by
            rw [h2 _ (by unfold STL; intro h; rcases h with h | h | h | h | h | h | h | h <;> first | omega | exact hcSl t x h)]
            exact h1.2 t⟩)
      (fun σ h => ⟨hRC.fr cx Δ' d h.1 hSIX, (hrd σ h.1).1, (hrd σ h.1).2.2.1⟩)
    let Inv : ℕ → (ℕ → ℤ) → Prop := fun τ σ => (Fr σ0 (SIX cx Δ' d b x) σ ∧
      Arr cx 28 len (fun i => (atIn S i : ℤ)) σ ∧ σ 59 = len) ∧
      ∀ t < 2 ^ q, σ (b + t * 2 ^ m + x) =
        if ∃ τ' < τ, encN S τ' = t then σ0 (b + t * 2 ^ m + x) + σ0 (b + t * 2 ^ m + (x - 2 ^ k))
        else σ0 (b + t * 2 ^ m + x)
    have hInvR : ∀ τ σ a (z : ℤ), (a = 37 ∨ a = 62 ∨ STM a) → Inv τ σ → Inv τ (Function.update σ a z) := by
      intro τ σ a z ha ⟨⟨hF, hA, h59⟩, hc⟩
      have ha64 : a < 64 := by unfold STM at ha; omega
      refine ⟨⟨hF.upd (by unfold SIX; unfold STM at ha; omega) z,
        hA.upd (fun i hi => by unfold Cx.ar; omega) z, by rw [upd_ne (by unfold STM at ha; omega)]; exact h59⟩, ?_⟩
      intro t ht; rw [upd_ne (hcne t a ha64)]; exact hc t ht
    have hRCI : ∀ τ σ, Inv τ σ → RC cx Δ' d σ := fun τ σ h => hRC.fr cx Δ' d h.1.1 hSIX
    have hoth : ∀ σ, Fr σ0 (SIX cx Δ' d b x) σ → ∀ t, σ (b + t * 2 ^ m + (x - 2 ^ k)) =
        σ0 (b + t * 2 ^ m + (x - 2 ^ k)) := fun σ h t => h _ (by
      intro h'; rcases h' with h' | h' | h' | ⟨t', _, h'⟩
      · omega
      · omega
      · exact hcSl t _ h'
      · rw [← hm] at h'
        have := cell_inj (M := 2 ^ m) (t := t) (t' := t') (show x - 2 ^ k < 2 ^ m by omega) hx (by omega); omega)
    have hNl : 2 ^ len + 2 < 2 ^ cx.W := by
      have h1 : len ≤ cx.L := by omega
      have h2 : 0 ≤ 4 * cx.L ^ 2 := by positivity
      have := hRm.pw (e := len + 2) (by omega)
      have h4 : 2 ^ (len + 2) = 2 ^ len * 4 := by rw [pow_add]; norm_num
      have := Nat.one_le_two_pow (n := len); omega
    have s3 : SHT cx.W (St.forL 37 (P2 59) (St.seqs [TM 58, .asg 62 CELL,
        .wr (.v 62) (.add (.rd (.v 62)) (.rd (.sub (.v 62) (P2 38))))])) (Inv 0)
        (fun σ => Inv (2 ^ len) σ ∧ σ 37 = 2 ^ len) (forCost (2 ^ len) 8 (2 + forCost len 1 50 + (8 + 16))) := by
      refine (SHT.forL (2 ^ len) Inv (Tb := 2 + forCost len 1 50 + (8 + 16)) (by norm_num)
        (by simp [P2, RA, AR, Ex.depth])
        hNl ?_ ?_ ?_ ?_).cost_le (by simp [P2, RA, AR, Ex.size])
      · intro σ h; exact hInvR 0 σ 37 0 (Or.inl rfl) h
      · intro τ σ _ h
        have e := (hRCI τ σ h).P2 cx Δ' d hRm (r := 59) (by norm_num) h.1.2.2 (by omega)
        exact ⟨e.1, by rw [e.2]; try push_cast⟩
      · intro τ σ z h; exact hInvR τ σ 37 z (Or.inl rfl) h
      · intro τ hτ
        have hτW : τ < 2 ^ cx.W := lt_trans hτ (hpw len (by omega))
        have hTL : ∀ i < len, atIn S i ≤ cx.I.n := fun i hi => by
          have := mem_range.1 (hSq (atIn_spec hi).1); omega
        have tm := tm_ht cx Δ' d hRm τ SX 58 len (atIn S) ⟨by norm_num, by unfold STM; omega⟩ (by omega) hTL hτW
          (lt_trans hSX (hpw q hc1)) (fun σ => Inv τ σ ∧ σ 37 = τ)
          (fun σ1 σ h1 h2 => by
            refine ⟨⟨⟨Fr.ext h1.1.1.1 h2 (fun a ha => by unfold SIX; unfold STM at ha; omega),
              h1.1.1.2.1.fr h2 (fun i hi => by unfold STM Cx.ar; omega),
              by rw [h2 59 (by unfold STM; omega)]; exact h1.1.1.2.2⟩, fun t ht => ?_⟩,
              by rw [h2 37 (by unfold STM; omega)]; exact h1.2⟩
            rw [h2 _ (by unfold STM; omega)]; exact h1.1.2 t ht)
          (fun σ h => ⟨hRCI τ σ h.1, h.2, (hrd σ h.1.1.1).2.2.1, h.1.1.2.2, h.1.1.2.1⟩)
        have henc : tmf τ SX (atIn S) len = (encN S τ : ℤ) := tmf_enc S SX τ (TLset_bit cx Δ' d x SX) hτ
        have hencq : encN S τ < 2 ^ q := encN_lt S hSq hτ
        set A := b + encN S τ * 2 ^ m + x with hAdef
        have hA : A < 2 ^ cx.W := by
          have : encN S τ * 2 ^ m + x < 2 ^ q * 2 ^ m := by
            have := Nat.mul_le_mul_right (2 ^ m) (show encN S τ + 1 ≤ 2 ^ q by omega); rw [add_mul] at this; omega
          omega
        have hA' : A - 2 ^ k = b + encN S τ * 2 ^ m + (x - 2 ^ k) := by omega
        refine SHT.seq tm ?_
        refine SHT.pin ?_
        rintro σ2 ⟨⟨hI, h37⟩, h60⟩
        obtain ⟨r36, r56, r58, r32, r38⟩ := hrd σ2 hI.1.1
        obtain ⟨σ3, hσ3⟩ : ∃ σ3, σ3 = Function.update σ2 62 (A : ℤ) := ⟨_, rfl⟩
        have t2 : SHT cx.W (.asg 62 CELL) (· = σ2) (· = σ3) 8 := by
          refine (SHT.asgV (by simp [CELL, Ex.depth]) ?_).cost_le (by simp [CELL, Ex.size])
          intro σ hσ; rw [hσ]
          have e60 : σ2 60 = ((encN S τ : ℕ) : ℤ) := by rw [h60, henc]
          have e32 : σ2 32 = ((2 ^ m : ℕ) : ℤ) := by rw [r32]; push_cast; rfl
          unfold CELL
          exact ⟨by norm_num, _, EV.addN (EV.addN (EV.v (by norm_num) r56) (EV.mulN (EV.v (by norm_num) e60)
            (EV.v (by norm_num) e32) (by omega)) (by omega)) (EV.v (by norm_num) r36) hA, hσ3.symm⟩
        have hI3 : Inv τ σ3 := hσ3 ▸ hInvR τ σ2 62 _ (Or.inr (Or.inl rfl)) hI
        obtain ⟨r36', r56', r58', r32', r38'⟩ := hrd σ3 hI3.1.1
        have hRC3 := hRCI τ σ3 hI3
        have hold : σ3 A = σ0 A := by
          rw [hI3.2 _ hencq, if_neg]
          rintro ⟨τ', h1, h2⟩
          have := encN_inj S (τ1 := τ') (lt_trans h1 hτ) hτ h2; omega
        have hold2 : σ3 (A - 2 ^ k) = σ0 (A - 2 ^ k) := by rw [hA']; exact hoth σ3 hI3.1.1 _
        have hvb := hval hbit (encN S τ) hencq
        have t3 : SHT cx.W (.wr (.v 62) (.add (.rd (.v 62)) (.rd (.sub (.v 62) (P2 38))))) (· = σ3)
            (fun σ => Inv (τ + 1) σ ∧ σ 37 = τ) 16 := by
          refine (SHT.wrV (by simp [P2, RA, AR, Ex.depth]) (by simp [P2, RA, AR, Ex.depth]) ?_).cost_le
            (by simp [P2, RA, AR, Ex.size])
          intro σ hσ; rw [hσ]
          have e62 : EV cx.W σ3 (.v 62) ((A : ℕ) : ℤ) := EV.v (by norm_num) (by rw [hσ3, Function.update_self])
          have ep := hRC3.P2 cx Δ' d hRm (r := 38) (by norm_num) r38' (by omega)
          have er1 : EV cx.W σ3 (.rd (.v 62)) (σ0 A) := EV.rd e62 (by omega) hold
          have er2 : EV cx.W σ3 (.rd (.sub (.v 62) (P2 38))) (σ0 (A - 2 ^ k)) :=
            EV.rd (EV.subN e62 ep (by omega) hA) (by omega) hold2
          refine ⟨A, σ0 A + σ0 (A - 2 ^ k), e62, EV.add er1 er2 (by rw [hA']; exact hvb), by omega, ?_⟩
          obtain ⟨⟨hF, hAr, h59⟩, hc⟩ := hI3
          refine ⟨⟨⟨hF.upd (Or.inr (Or.inr (Or.inr ⟨encN S τ, hencq, rfl⟩))) _,
            hAr.upd (fun i hi => by intro h; unfold Cx.ar at h hb; omega) _,
            by rw [upd_ne (by omega)]; exact h59⟩, fun t ht => ?_⟩, ?_⟩
          · by_cases hte : t = encN S τ
            · subst hte; rw [Function.update_self, if_pos ⟨τ, by omega, rfl⟩, hA']
            · rw [upd_ne (fun h => hte (cinj _ _ h)), hc t ht]
              congr 1; apply propext; constructor
              · rintro ⟨τ', h1, h2⟩; exact ⟨τ', by omega, h2⟩
              · rintro ⟨τ', h1, h2⟩
                rcases Nat.lt_succ_iff_lt_or_eq.1 h1 with h | h
                · exact ⟨τ', h, h2⟩
                · exact absurd (h ▸ h2).symm hte
          · rw [upd_ne (by omega), hσ3, upd_ne (by norm_num)]; exact h37
        simp only [St.seqs]
        exact (SHT.seq t2 t3).cost_le (by norm_num)
    refine (SHT.seq (s2.mono (fun σ h => ⟨by rw [h]; exact hF1, fun t => by rw [h]; exact hc1' t x⟩)
      (fun σ h => h) le_rfl) (s3.mono (fun σ h => ⟨⟨h.1.1, h.2.1, h.2.2⟩, fun t _ => by
        rw [if_neg (by rintro ⟨τ', h', _⟩; omega)]; exact h.1.2 t⟩) (fun σ h => h) le_rfl)).mono
      (fun σ h => h) ?_ ?_
    · rintro σ ⟨⟨⟨hF, _, _⟩, hc⟩, _⟩
      refine ⟨hF, fun t ht => ?_⟩
      rw [hc t ht]
      congr 1; apply propext; simp only [hbit, true_and]; constructor
      · rintro ⟨τ', h1, rfl⟩; exact bits_encN_sub S h1
      · intro h; exact encN_surj S h
    · unfold TLc; simp only [← hm, ← hq]; omega
  unfold ZETAX
  refine (SHT.seq t1 (SHT.ite (T1 := TLc m q + forCost (2 ^ len) 8 (2 + forCost len 1 50 + (8 + 16))) (T2 := 0)
    (by simp [Ex.depth]) (by simp [Ex.depth])
    (fun σ h => ⟨(EV.c1 (W := cx.W) (σ := σ) (by omega)).1, by norm_num [Ex.ok]⟩) ?_ ?_)).cost_le ?_
  · refine SHT.pin ?_
    rintro σ ⟨hσ, hc⟩
    have hbit : x.testBit k = true := by
      simp only [Ex.eval, hσ, hσ1, Function.update_self] at hc
      unfold bz at hc; split_ifs at hc with h; exact h; norm_num at hc
    exact (tb hbit).mono (fun σ' h => h.trans hσ) (fun _ h => h) le_rfl
  · apply (SHT.skip _).mono _ (fun _ h => h) le_rfl
    rintro σ ⟨hσ, hc⟩
    have hbit : ¬ x.testBit k = true := by
      simp only [Ex.eval, hσ, hσ1, Function.update_self] at hc
      unfold bz at hc; split_ifs at hc with h; norm_num at hc; exact h
    refine ⟨hσ ▸ hF1, fun t ht => ?_⟩
    rw [if_neg (fun h => hbit h.1), hσ, hc1']
  · unfold ZETAXc; simp only [← hm, ← hq, Ex.size]; omega

end KColoringFaster.ZB
end



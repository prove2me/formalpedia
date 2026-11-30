-- Prove2me | Definitions.hex_7d.hex_2a.Def_ForgetAltPkC_L01_000
-- name    : ForgetAltPkC_L01_000
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T10:16:58.942764+00:00
-- url     : https://prove2.me/theorems/7d2a110e-6d63-5ad6-a9bb-a2c36d45fabe
-- title:
--   Forgetting Alternation packaged proof, part 01_000
-- statement:
--   Packaged Lean module bundle of the verified reduction from shortest augmenting paths to double paths (Izumi–Kitamura–Yamaguchi, *Forgetting Alternation and Blossoms*, Theorem 1.1): Light-language programs, their specifications and correctness proofs, the word-RAM emulator, and the glue to the word RAM `EndStatement`. This bundle is part `ForgetAltPkC_L01_000` of a dependency-ordered chain; it contains only definitions and proved lemmas (no `sorry`).
-- source:
--   Izumi–Kitamura–Yamaguchi, Forgetting Alternation and Blossoms, STOC 2027 submission #1676, Theorem 1.1 (pp. 3–4) and Section 3

import Definitions.hex_3d.hex_43.Def_ForgetAltPkA_L01_000
import Mathlib
import Definitions.hex_2c.hex_e8.Def_ForgetAltPkA_L01_004
set_option autoImplicit false
section
set_option autoImplicit false
namespace ForgetAlt.FA.MIE
open Light ECL ForgetAlt.FA
def cmax : Expr → ℕ
  | .const n => n
  | .var _ => 0
  | .op _ a b => max (cmax a) (cmax b)
  | .load a => cmax a
theorem cle_of {B : ℤ} (hB : 2048 ≤ B) : ∀ e : Expr, cmax e ≤ 2048 → e.eclCLe B
  | .const n, h => by simp only [cmax] at h; simp only [Expr.eclCLe]; omega
  | .var _, _ => trivial
  | .op _ a b, h => by
      simp only [cmax, max_le_iff] at h; exact ⟨cle_of hB a h.1, cle_of hB b h.2⟩
  | .load a, h => cle_of hB a h
def eok (e : Expr) : Bool := e.faOK && decide (cmax e ≤ 2048)
theorem sfe {c : Ctx} {σ : State} (h : PB c.B σ) (e : Expr) (he : eok e = true) :
    e.Safe c.lim σ := by
  simp only [eok, Bool.and_eq_true, decide_eq_true_eq] at he
  exact Expr.safe h c.hl e he.1 (cle_of c.B_ge e he.2)
def cok : Cond → Bool
  | .lt a b => eok a && eok b
  | .eq a b => eok a && eok b
theorem sfc {c : Ctx} {σ : State} (h : PB c.B σ) (k : Cond) (hk : cok k = true) :
    k.Safe c.lim σ := by
  cases k with
  | lt a b =>
    simp only [cok, Bool.and_eq_true] at hk
    exact ⟨sfe h a hk.1, sfe h b hk.2⟩
  | eq a b =>
    simp only [cok, Bool.and_eq_true] at hk
    exact ⟨sfe h a hk.1, sfe h b hk.2⟩
theorem safeC (c : Ctx) (σ : State) (k : ℕ) (hk : k ≤ 2048) : (C k).Safe c.lim σ := by
  show (k : ℤ) ≤ c.lim.word
  have := c.B4; have := c.B_ge; omega
theorem Ends.whileV {lim : Limits} {P : Program} {d : ℕ} {c : Cond} {s : Stmt}
    {Q : State → Prop} (I : State → Prop) (Vf : State → ℕ) (Tb : ℕ)
    (h : ∀ σ, I σ → c.Safe lim σ ∧
      (c.Holds σ → Ends lim P d s σ Tb (fun σ' => I σ' ∧ Vf σ' < Vf σ)) ∧
      (¬ c.Holds σ → Q σ)) :
    ∀ σ, I σ → Ends lim P d (.while c s) σ ((Vf σ + 1) * (Tb + c.cost + 1)) Q := by
  intro σ hI
  induction hv : Vf σ using Nat.strong_induction_on generalizing σ with
  | _ n ih =>
    obtain ⟨hs, hb, hq⟩ := h σ hI
    by_cases hc : c.Holds σ
    · obtain ⟨σ', k₁, he₁, hk₁, hI', hlt⟩ := hb hc
      have := ih (Vf σ') (by omega) σ' hI' rfl
      obtain ⟨σ'', k₂, he₂, hk₂, hq'⟩ := this
      refine ⟨σ'', _, .whileTrue hs hc he₁ he₂, ?_, hq'⟩
      have : (Vf σ' + 1) * (Tb + c.cost + 1) + (Tb + c.cost + 1) ≤ (n + 1) * (Tb + c.cost + 1) := by
        have : Vf σ' + 1 + 1 ≤ n + 1 := by omega
        nlinarith
      nlinarith
    · exact ⟨σ, _, .whileFalse hs hc, by nlinarith, hq hc⟩
theorem Ends.whileV' {lim : Limits} {P : Program} {d : ℕ} {c : Cond} {s : Stmt}
    {Q : State → Prop} {σ : State} {T : ℕ} (I : State → Prop) (Vf : State → ℕ) (Tb : ℕ)
    (hI : I σ)
    (h : ∀ σ, I σ → c.Safe lim σ ∧
      (c.Holds σ → Ends lim P d s σ Tb (fun σ' => I σ' ∧ Vf σ' < Vf σ)) ∧
      (¬ c.Holds σ → Q σ))
    (hT : (Vf σ + 1) * (Tb + c.cost + 1) ≤ T) :
    Ends lim P d (.while c s) σ T Q :=
  Ends.mono' (Ends.whileV I Vf Tb h σ hI) hT (fun _ h => h)
theorem PB.set {B : ℤ} {σ : State} (h : PB B σ) (x : ℕ) {v : ℤ} (h0 : 0 ≤ v) (h1 : v ≤ B) :
    PB B { σ with loc := Function.update σ.loc x v } :=
  ⟨locs_update h.1 x h0 h1, h.2⟩
theorem PB.store {B : ℤ} {σ : State} (h : PB B σ) (a : ℕ) {v : ℤ} (h0 : 0 ≤ v) (h1 : v ≤ B) :
    PB B { σ with mem := Function.update σ.mem a v } :=
  ⟨h.1, MB.store (B := B) h.2 a h0 h1⟩
theorem PB.of_std {c : Ctx} {σ : State} (hl : ∀ x, 0 ≤ σ.loc x ∧ σ.loc x ≤ c.B)
    (hs : Std c σ.mem) : PB c.B σ := ⟨hl, hs.1⟩
theorem Ends.wr {c : Ctx} {P : Program} {d : ℕ} {σ : State} {T : ℕ} {r : ℕ} {e v : Expr} {i : ℕ}
    {Q : State → Prop} (hPB : PB c.B σ) (h4 : σ.mem 4 = (BASE c.m : ℤ)) (hr : r < 64)
    (ha : eok (A r e) = true) (hv : eok v = true) (hi : e.val σ = i) (hiB : (i : ℤ) ≤ c.B)
    (hT : (A r e).cost + v.cost + 1 ≤ T)
    (hQ : Q { σ with mem := Function.update σ.mem (cell c.m r i) (v.val σ) }) :
    Ends c.lim P d (wr r e v) σ T Q := by
  have haddr : (A r e).val σ = (cell c.m r i : ℤ) := val_A h4 r e i hi
  refine Ends.store' (sfe hPB _ ha) (sfe hPB _ hv) (by rw [haddr]; exact c.addr hr hiB) hT ?_
  rw [haddr, Int.toNat_natCast]; exact hQ
theorem Std.store_arr' {c : Ctx} {μ : ℕ → ℤ} (h : Std c μ) (r i : ℕ) {v : ℤ} (hv0 : 0 ≤ v)
    (hvB : v ≤ c.B) : Std c (Function.update μ (cell c.m r i) v) := h.store_arr hv0 hvB
theorem rd_val {c : Ctx} {σ : State} (h4 : σ.mem 4 = (BASE c.m : ℤ)) (r : ℕ) (e : Expr) (i : ℕ)
    (hi : e.val σ = i) : (rdE r e).val σ = ar c.m σ.mem r i := val_rdE h4 r e i hi
def arN (m : ℕ) (μ : ℕ → ℤ) (r i : ℕ) : ℕ := (ar m μ r i).toNat
theorem arN_eq {c : Ctx} {μ : ℕ → ℤ} (hs : Std c μ) (r i : ℕ) : (arN c.m μ r i : ℤ) = ar c.m μ r i :=
  Int.toNat_of_nonneg (hs.1 _).1
theorem ar_nonneg {c : Ctx} {μ : ℕ → ℤ} (hs : Std c μ) (r i : ℕ) : 0 ≤ ar c.m μ r i := (hs.1 _).1
theorem ar_le {c : Ctx} {μ : ℕ → ℤ} (hs : Std c μ) (r i : ℕ) : ar c.m μ r i ≤ c.B := (hs.1 _).2
theorem Ends.seqR {lim : Limits} {P : Program} {d : ℕ} {s₁ s₂ : Stmt} {σ : State} {T₁ T₂ T : ℕ}
    {Q : State → Prop} (R : State → Prop) (h1 : Ends lim P d s₁ σ T₁ R)
    (h2 : ∀ σ', R σ' → Ends lim P d s₂ σ' T₂ Q) (hT : T₁ + T₂ ≤ T) :
    Ends lim P d (.seq s₁ s₂) σ T Q :=
  Ends.seq' T₁ T₂ (Ends.mono' h1 le_rfl h2) hT
theorem call1 {c : Ctx} {P : Program} {h : ℕ} {body : Stmt} {a : ℤ} {Pre : (ℕ → ℤ) → Prop}
    {T : (ℕ → ℤ) → ℕ} {Post : (ℕ → ℤ) → (ℕ → ℤ) → ℤ → Prop}
    (hs : SpecP c P h body [a] Pre T Post) {d : ℕ} {σ : State} {p : ℕ} {e : Expr} {x : ℕ}
    {Q : State → Prop} {TT : ℕ}
    (hp : P[p]? = some body) (hd : d + 1 + h ≤ c.lim.depth) (hd' : d < c.lim.depth)
    (hPB : PB c.B σ) (he : eok e = true) (hv : e.val σ = a) (ha0 : 0 ≤ a) (haB : a ≤ c.B)
    (hstd : Std c σ.mem) (hpre : Pre σ.mem)
    (hQ : ∀ μ' r, Std c μ' → 0 ≤ r → r ≤ c.B → Post σ.mem μ' r →
      Q ⟨Function.update σ.loc x r, μ'⟩)
    (hT : e.cost + 3 + T σ.mem ≤ TT) :
    Ends c.lim P d (.call p [C 0, e] x) σ TT Q := by
  refine hs.call (argsE := [e]) hp hd hd' (by simpa using sfe hPB e he) (by simp [hv])
    (by simpa using ⟨ha0, haB⟩) hstd hpre hQ (by simpa using hT)
theorem call0 {c : Ctx} {P : Program} {h : ℕ} {body : Stmt} {Pre : (ℕ → ℤ) → Prop}
    {T : (ℕ → ℤ) → ℕ} {Post : (ℕ → ℤ) → (ℕ → ℤ) → ℤ → Prop}
    (hs : SpecP c P h body [] Pre T Post) {d : ℕ} {σ : State} {p : ℕ} {x : ℕ}
    {Q : State → Prop} {TT : ℕ}
    (hp : P[p]? = some body) (hd : d + 1 + h ≤ c.lim.depth) (hd' : d < c.lim.depth)
    (hstd : Std c σ.mem) (hpre : Pre σ.mem)
    (hQ : ∀ μ' r, Std c μ' → 0 ≤ r → r ≤ c.B → Post σ.mem μ' r →
      Q ⟨Function.update σ.loc x r, μ'⟩)
    (hT : 3 + T σ.mem ≤ TT) :
    Ends c.lim P d (.call p [C 0] x) σ TT Q := by
  refine hs.call (argsE := []) hp hd hd' (by simp) (by simp) (by simp) hstd hpre hQ (by simpa using hT)
end ForgetAlt.FA.MIE
end
section
set_option autoImplicit false
namespace ForgetAlt.FA.MIE
structure UFI (K : ℕ) (ufp sz Rt : ℕ → ℕ) : Prop where
  rt_le : ∀ i ≤ K, Rt i ≤ K
  rt_idem : ∀ i ≤ K, Rt (Rt i) = Rt i
  root_iff : ∀ i ≤ K, ufp i = 0 ↔ Rt i = i
  par_le : ∀ i ≤ K, ufp i ≠ 0 → ufp i - 1 ≤ K
  par_rt : ∀ i ≤ K, ufp i ≠ 0 → Rt (ufp i - 1) = Rt i
  sz_dbl : ∀ i ≤ K, ufp i ≠ 0 → 2 * sz i ≤ sz (ufp i - 1)
  sz_pos : ∀ i ≤ K, 1 ≤ sz i
  sz_le : ∀ i ≤ K, sz i ≤ K + 1
  sz_card : ∀ r ≤ K, Rt r = r → sz r = ((Finset.range (K + 1)).filter (fun i => Rt i = r)).card
theorem UFI.init (K : ℕ) : UFI K (fun _ => 0) (fun _ => 1) id := by
  refine ⟨fun i hi => hi, fun _ _ => rfl, fun _ _ => by simp, fun _ _ h => absurd rfl h,
    fun _ _ h => absurd rfl h, fun _ _ h => absurd rfl h, fun _ _ => le_rfl, fun _ _ => by omega, ?_⟩
  intro r hr _
  have : (Finset.range (K + 1)).filter (fun i => id i = r) = {r} := by
    ext i; simp only [Finset.mem_filter, Finset.mem_range, id, Finset.mem_singleton]; omega
  rw [this, Finset.card_singleton]
def relink (Rt : ℕ → ℕ) (ra rb : ℕ) : ℕ → ℕ := fun i => if Rt i = ra then rb else Rt i
theorem UFI.link {K : ℕ} {ufp sz Rt : ℕ → ℕ} (h : UFI K ufp sz Rt) {ra rb : ℕ} (ha : ra ≤ K)
    (hb : rb ≤ K) (hra : Rt ra = ra) (hrb : Rt rb = rb) (hne : ra ≠ rb) (hsz : sz ra ≤ sz rb) :
    UFI K (Function.update ufp ra (rb + 1)) (Function.update sz rb (sz ra + sz rb))
      (relink Rt ra rb) := by
  have hcard : ∀ r, ((Finset.range (K + 1)).filter (fun i => Rt i = r)).card ≤ K + 1 := by
    intro r; exact (Finset.card_filter_le _ _).trans (by simp)
  have rt' : ∀ i, relink Rt ra rb i = if Rt i = ra then rb else Rt i := fun _ => rfl
  constructor
  · intro i hi; rw [rt']; split_ifs <;> [exact hb; exact h.rt_le i hi]
  · intro i hi; simp only [rt']
    by_cases h1 : Rt i = ra
    · rw [if_pos h1, if_neg (by rw [hrb]; exact Ne.symm hne), hrb]
    · rw [if_neg h1, h.rt_idem i hi, if_neg h1]
  · intro i hi
    rw [rt']
    by_cases hia : i = ra
    · subst hia; simp [hra, Ne.symm hne]
    · rw [Function.update_of_ne hia, h.root_iff i hi]
      split_ifs with h1
      · constructor
        · intro h2; exact absurd (h1.symm.trans h2) (Ne.symm hia)
        · intro h2; subst h2; rw [hrb] at h1; exact absurd h1 (Ne.symm hne)
      · exact Iff.rfl
  · intro i hi hu
    by_cases hia : i = ra
    · subst hia; simp only [Function.update_self, Nat.add_sub_cancel]; exact hb
    · rw [Function.update_of_ne hia] at hu ⊢; exact h.par_le i hi hu
  · intro i hi hu
    by_cases hia : i = ra
    · subst hia; simp only [Function.update_self, Nat.add_sub_cancel, rt', hra, hrb, if_true]
      rw [if_neg (Ne.symm hne)]
    · rw [Function.update_of_ne hia] at hu ⊢
      rw [rt', rt', h.par_rt i hi hu]
  · intro i hi hu
    by_cases hia : i = ra
    · subst hia
      simp only [Function.update_self, Nat.add_sub_cancel]
      rw [Function.update_of_ne hne]; omega
    · rw [Function.update_of_ne hia] at hu ⊢
      have hib : i ≠ rb := by
        rintro rfl; exact hu ((h.root_iff i hi).2 hrb)
      rw [Function.update_of_ne hib]
      have := h.sz_dbl i hi hu
      by_cases hp : ufp i - 1 = rb
      · rw [hp, Function.update_self]; rw [hp] at this; omega
      · rw [Function.update_of_ne hp]; exact this
  · intro i hi
    by_cases hib : i = rb
    · subst hib; simp only [Function.update_self]; have := h.sz_pos ra ha; omega
    · rw [Function.update_of_ne hib]; exact h.sz_pos i hi
  · intro i hi
    by_cases hib : i = rb
    · subst hib; simp only [Function.update_self]
      rw [h.sz_card ra ha hra, h.sz_card i hi hrb, ← Finset.card_union_of_disjoint]
      · exact (Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
          (Finset.filter_subset _ _))).trans (by simp)
      · rw [Finset.disjoint_filter]; intro j _ h1 h2; exact hne (h1.symm.trans h2)
    · rw [Function.update_of_ne hib]; exact h.sz_le i hi
  · intro r hr hrr
    rw [rt'] at hrr
    have hra' : r ≠ ra := by
      rintro rfl; rw [if_pos hra] at hrr; exact hne hrr.symm
    by_cases hrb' : r = rb
    · subst hrb'
      simp only [Function.update_self]
      rw [h.sz_card ra ha hra, h.sz_card r hr hrb, ← Finset.card_union_of_disjoint]
      · congr 1; ext i
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, rt']
        constructor
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact ⟨h1, by rw [if_pos h2]⟩
          · exact ⟨h1, by rw [if_neg (by rw [h2]; exact hne.symm)]; exact h2⟩
        · rintro ⟨h1, h2⟩
          split_ifs at h2 with h3
          · exact Or.inl ⟨h1, h3⟩
          · exact Or.inr ⟨h1, h2⟩
      · rw [Finset.disjoint_filter]; intro j _ h1 h2; exact hne (h1.symm.trans h2)
    · have hx : ¬ Rt r = ra := fun hx => hrb' (by rw [if_pos hx] at hrr; exact hrr.symm)
      rw [if_neg hx] at hrr
      rw [Function.update_of_ne hrb', h.sz_card r hr hrr]
      congr 1; ext i
      simp only [Finset.mem_filter, Finset.mem_range, rt']
      constructor
      · rintro ⟨h1, h2⟩; refine ⟨h1, ?_⟩
        rw [if_neg (by rintro h3; exact hra' (h2 ▸ h3))]; exact h2
      · rintro ⟨h1, h2⟩
        split_ifs at h2 with h3
        · exact absurd h2.symm hrb'
        · exact ⟨h1, h2⟩
theorem UFI.log_step {K : ℕ} {ufp sz Rt : ℕ → ℕ} (h : UFI K ufp sz Rt) {i : ℕ} (hi : i ≤ K)
    (hu : ufp i ≠ 0) : Nat.log 2 (sz i) < Nat.log 2 (sz (ufp i - 1)) := by
  have h1 := h.sz_dbl i hi hu
  have h2 := h.sz_pos i hi
  have : Nat.log 2 (sz i * 2) = Nat.log 2 (sz i) + 1 := Nat.log_mul_base (by norm_num) (by omega)
  have h3 : Nat.log 2 (sz i * 2) ≤ Nat.log 2 (sz (ufp i - 1)) := Nat.log_mono_right (by omega)
  omega
theorem UFI.log_le {K : ℕ} {ufp sz Rt : ℕ → ℕ} (h : UFI K ufp sz Rt) {i : ℕ} (hi : i ≤ K) :
    Nat.log 2 (sz i) ≤ Nat.log 2 (K + 1) := Nat.log_mono_right (h.sz_le i hi)
section tree
variable (up dk : ℕ → ℕ) (Rs : ℕ → Prop) (vt : ℕ)
structure TreeH : Prop where
  up_vt : up vt = vt
  nR_vt : ¬ Rs vt
  up_R : ∀ i, Rs i → up i = vt ∨ Rs (up i)
  dk_lt : ∀ i, Rs i → dk (up i) < dk i
  dk_vt : dk vt = 0
def Dom (i : ℕ) : Prop := Rs i ∨ i = vt
def Anc (t i : ℕ) : Prop := ∃ k, up^[k] i = t
variable {up dk Rs vt}
theorem TreeH.dom_up (hT : TreeH up dk Rs vt) {i : ℕ} (hi : Dom Rs vt i) : Dom Rs vt (up i) := by
  rcases hi with hi | rfl
  · rcases hT.up_R i hi with h | h
    · exact Or.inr h
    · exact Or.inl h
  · exact Or.inr hT.up_vt
theorem TreeH.dom_iter (hT : TreeH up dk Rs vt) {i : ℕ} (hi : Dom Rs vt i) (k : ℕ) :
    Dom Rs vt (up^[k] i) := by
  induction k generalizing i with
  | zero => exact hi
  | succ k ih => rw [Function.iterate_succ_apply]; exact ih (hT.dom_up hi)
theorem TreeH.dk_pos (hT : TreeH up dk Rs vt) {i : ℕ} (hi : Rs i) : 1 ≤ dk i := by
  have := hT.dk_lt i hi; omega
theorem TreeH.dk_iter_le (hT : TreeH up dk Rs vt) {i : ℕ} (hi : Dom Rs vt i) (k : ℕ) :
    dk (up^[k] i) ≤ dk i := by
  induction k generalizing i with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    refine (ih (hT.dom_up hi)).trans ?_
    rcases hi with hi | rfl
    · exact (hT.dk_lt i hi).le
    · rw [hT.up_vt]
theorem TreeH.dk_iter_lt (hT : TreeH up dk Rs vt) {i : ℕ} (hi : Dom Rs vt i) (k : ℕ)
    (hne : up^[k] i ≠ i) : dk (up^[k] i) < dk i := by
  cases k with
  | zero => exact absurd rfl hne
  | succ k =>
    rcases hi with hi | rfl
    · rw [Function.iterate_succ_apply]
      exact lt_of_le_of_lt (hT.dk_iter_le (hT.dom_up (Or.inl hi)) k) (hT.dk_lt i hi)
    · exact absurd (Function.iterate_fixed hT.up_vt _) hne
theorem TreeH.anc_vt (hT : TreeH up dk Rs vt) {i : ℕ} (hi : Dom Rs vt i) : ∃ k, up^[k] i = vt := by
  induction hd : dk i using Nat.strong_induction_on generalizing i with
  | _ n ih =>
    rcases hi with hi | rfl
    · obtain ⟨k, hk⟩ := ih (dk (up i)) (by rw [← hd]; exact hT.dk_lt i hi) (hT.dom_up (Or.inl hi)) rfl
      exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩
    · exact ⟨0, rfl⟩
noncomputable def nua (up : ℕ → ℕ) (As : ℕ → Prop) (i : ℕ) : ℕ :=
  open Classical in if h : ∃ k, ¬ As (up^[k] i) then up^[Nat.find h] i else i
theorem nua_spec {As : ℕ → Prop} {i : ℕ} (h : ∃ k, ¬ As (up^[k] i)) :
    ∃ k, nua up As i = up^[k] i ∧ ¬ As (up^[k] i) ∧ ∀ k' < k, As (up^[k'] i) := by
  classical
  refine ⟨Nat.find h, ?_, Nat.find_spec h, fun k' hk' => ?_⟩
  · unfold nua; rw [dif_pos h]
  · have := Nat.find_min h hk'; push Not at this; exact this
theorem nua_eq {As : ℕ → Prop} {i t : ℕ} (k : ℕ) (hk : up^[k] i = t) (ht : ¬ As t)
    (hb : ∀ k' < k, As (up^[k'] i)) : nua up As i = t := by
  have h : ∃ k, ¬ As (up^[k] i) := ⟨k, hk ▸ ht⟩
  obtain ⟨k0, h0, h1, h2⟩ := nua_spec h
  rcases lt_trichotomy k0 k with hl | rfl | hl
  · exact absurd (hb k0 hl) h1
  · rw [h0, hk]
  · exact absurd (hk ▸ h2 k hl) ht
theorem nua_self {As : ℕ → Prop} {i : ℕ} (h : ¬ As i) : nua up As i = i :=
  nua_eq 0 rfl h (fun _ h' => absurd h' (Nat.not_lt_zero _))
def AsOK (Rs As : ℕ → Prop) : Prop := ∀ i, As i → Rs i
theorem TreeH.nua_ex (hT : TreeH up dk Rs vt) {As : ℕ → Prop} (hA : AsOK Rs As) {i : ℕ}
    (hi : Dom Rs vt i) : ∃ k, ¬ As (up^[k] i) := by
  obtain ⟨k, hk⟩ := hT.anc_vt hi
  exact ⟨k, fun h => hT.nR_vt (hA _ (hk ▸ h))⟩
theorem TreeH.nua_props (hT : TreeH up dk Rs vt) {As : ℕ → Prop} (hA : AsOK Rs As) {i : ℕ}
    (hi : Dom Rs vt i) :
    ∃ k, nua up As i = up^[k] i ∧ ¬ As (nua up As i) ∧ (∀ k' < k, As (up^[k'] i)) ∧
      Dom Rs vt (nua up As i) := by
  obtain ⟨k, h1, h2, h3⟩ := nua_spec (hT.nua_ex hA hi)
  exact ⟨k, h1, h1 ▸ h2, h3, h1 ▸ hT.dom_iter hi k⟩
theorem TreeH.nua_insert (hT : TreeH up dk Rs vt) {As : ℕ → Prop} (hA : AsOK Rs As) {a : ℕ}
    (ha : Rs a) (haA : ¬ As a) {i : ℕ} (hi : Dom Rs vt i) :
    nua up (fun j => As j ∨ j = a) i =
      if nua up As i = a then nua up As (up a) else nua up As i := by
  obtain ⟨k0, h0, h0n, h0b, -⟩ := hT.nua_props hA hi
  split_ifs with hia
  · obtain ⟨k1, h1, h1n, h1b, h1d⟩ := hT.nua_props hA (hT.dom_up (Or.inl ha))
    have hne : nua up As (up a) ≠ a := by
      intro he
      have : dk (up^[k1] (up a)) ≤ dk (up a) := hT.dk_iter_le (hT.dom_up (Or.inl ha)) k1
      rw [← h1, he] at this
      have := hT.dk_lt a ha; omega
    refine nua_eq (k1 + 1 + k0) ?_ ?_ ?_
    · rw [Function.iterate_add_apply, ← h0, hia, Function.iterate_add_apply]; exact h1.symm
    · rintro (h | h)
      · exact h1n h
      · exact hne h
    · intro k' hk'
      by_cases hlt : k' < k0
      · exact Or.inl (h0b k' hlt)
      · by_cases heq : k' = k0
        · subst heq; exact Or.inr (h0.symm.trans hia)
        · left
          obtain ⟨j, rfl⟩ : ∃ j, k' = j + 1 + k0 := ⟨k' - k0 - 1, by omega⟩
          rw [Function.iterate_add_apply, ← h0, hia, Function.iterate_add_apply]
          exact h1b j (by omega)
  · refine nua_eq k0 h0.symm ?_ (fun k' hk' => Or.inl (h0b k' hk'))
    rintro (h | h)
    · exact h0n h
    · exact hia h
theorem TreeH.anc_dk_le (hT : TreeH up dk Rs vt) {t i : ℕ} (hi : Dom Rs vt i) (h : Anc up t i) :
    dk t ≤ dk i := by
  obtain ⟨k, rfl⟩ := h; exact hT.dk_iter_le hi k
theorem TreeH.anc_dk_lt (hT : TreeH up dk Rs vt) {t i : ℕ} (hi : Dom Rs vt i) (h : Anc up t i)
    (hne : t ≠ i) : dk t < dk i := by
  obtain ⟨k, rfl⟩ := h; exact hT.dk_iter_lt hi k hne
theorem TreeH.step (hT : TreeH up dk Rs vt) {As : ℕ → Prop} (hA : AsOK Rs As) {y z : ℕ}
    (hy : Dom Rs vt y) (hz : Dom Rs vt z) (hne : nua up As y ≠ nua up As z)
    (hle : dk (nua up As z) ≤ dk (nua up As y)) :
    Rs (nua up As y) ∧ ¬ As (nua up As y) ∧ Anc up (nua up As y) y ∧ ¬ Anc up (nua up As y) z := by
  obtain ⟨ka, ha, han, hab, had⟩ := hT.nua_props hA hy
  obtain ⟨kb, hb, hbn, hbb, hbd⟩ := hT.nua_props hA hz
  have hRa : Rs (nua up As y) := by
    rcases had with h | h
    · exact h
    · exfalso
      rw [h, hT.dk_vt] at hle
      rcases hbd with h' | h'
      · have := hT.dk_pos h'; omega
      · exact hne (h.trans h'.symm)
  refine ⟨hRa, han, ⟨ka, ha.symm⟩, ?_⟩
  rintro ⟨k, hk⟩
  have hkb : kb ≤ k := by
    by_contra hc; push Not at hc
    exact han (hk ▸ hbb k hc)
  have : Anc up (nua up As y) (nua up As z) := by
    refine ⟨k - kb, ?_⟩
    rw [hb, ← Function.iterate_add_apply, Nat.sub_add_cancel hkb, hk]
  have := hT.anc_dk_lt hbd this hne
  omega
theorem TreeH.done (hT : TreeH up dk Rs vt) {As : ℕ → Prop} (hA : AsOK Rs As) {y z : ℕ}
    (hy : Dom Rs vt y) (hz : Dom Rs vt z) (heq : nua up As y = nua up As z) {t : ℕ}
    (hty : Anc up t y) (htz : ¬ Anc up t z) : As t := by
  by_contra htA
  obtain ⟨ka, ha, -, hab, -⟩ := hT.nua_props hA hy
  obtain ⟨kb, hb, -, -, -⟩ := hT.nua_props hA hz
  obtain ⟨k, hk⟩ := hty
  have hka : ka ≤ k := by
    by_contra hc; push Not at hc
    exact htA (hk ▸ hab k hc)
  apply htz
  refine ⟨k - ka + kb, ?_⟩
  rw [Function.iterate_add_apply, ← hb, ← heq, ha, ← Function.iterate_add_apply,
    Nat.sub_add_cancel hka, hk]
end tree
def TopI (K : ℕ) (up : ℕ → ℕ) (As : ℕ → Prop) (top Rt : ℕ → ℕ) : Prop :=
  (∀ i ≤ K, top (Rt i) = nua up As i) ∧
  ∀ i ≤ K, ∀ j ≤ K, nua up As i = nua up As j → Rt i = Rt j
section link
variable {up dk : ℕ → ℕ} {Rs : ℕ → Prop} {vt K : ℕ}
theorem nua_of_not_dom {As : ℕ → Prop} (hA : AsOK Rs As) {i : ℕ} (hi : ¬ Rs i) :
    nua up As i = i := nua_self (fun h => hi (hA i h))
theorem TreeH.nua_ins_all (hT : TreeH up dk Rs vt) {As : ℕ → Prop} (hA : AsOK Rs As) {a : ℕ}
    (ha : Rs a) (haA : ¬ As a) (i : ℕ) :
    nua up (fun j => As j ∨ j = a) i =
      if nua up As i = a then nua up As (up a) else nua up As i := by
  by_cases hi : Dom Rs vt i
  · exact hT.nua_insert hA ha haA hi
  · have hiR : ¬ Rs i := fun h => hi (Or.inl h)
    have hA' : AsOK Rs (fun j => As j ∨ j = a) := by
      rintro j (h | rfl); exact hA j h; exact ha
    rw [nua_of_not_dom hA' hiR, nua_of_not_dom hA hiR]
    rw [if_neg]; rintro rfl; exact hiR ha
theorem TreeH.up_nua_ne (hT : TreeH up dk Rs vt) {As : ℕ → Prop} (hA : AsOK Rs As) {a : ℕ}
    (ha : Rs a) : nua up As (up a) ≠ a := by
  obtain ⟨k1, h1, -, -, -⟩ := hT.nua_props hA (hT.dom_up (Or.inl ha))
  intro he
  have : dk (up^[k1] (up a)) ≤ dk (up a) := hT.dk_iter_le (hT.dom_up (Or.inl ha)) k1
  rw [← h1, he] at this
  have := hT.dk_lt a ha; omega
theorem TopI.link1 (hT : TreeH up dk Rs vt) {As : ℕ → Prop} (hA : AsOK Rs As) {top Rt : ℕ → ℕ}
    (h : TopI K up As top Rt) {a : ℕ} (ha : Rs a) (haK : a ≤ K) (hupK : up a ≤ K)
    (haA : ¬ As a) :
    TopI K up (fun j => As j ∨ j = a) top (relink Rt (Rt a) (Rt (up a))) := by
  have hna : nua up As a = a := nua_self haA
  have hne := hT.up_nua_ne hA ha
  have key : ∀ i ≤ K, (nua up As i = a ↔ Rt i = Rt a) := by
    intro i hi
    constructor
    · intro h1; exact h.2 i hi a haK (h1.trans hna.symm)
    · intro h1; rw [← h.1 i hi, h1, h.1 a haK, hna]
  refine ⟨fun i hi => ?_, fun i hi j hj hij => ?_⟩
  · rw [hT.nua_ins_all hA ha haA]
    simp only [relink]
    by_cases h1 : Rt i = Rt a
    · rw [if_pos h1, if_pos ((key i hi).2 h1), h.1 _ hupK]
    · rw [if_neg h1, if_neg (fun h2 => h1 ((key i hi).1 h2)), h.1 i hi]
  · rw [hT.nua_ins_all hA ha haA, hT.nua_ins_all hA ha haA] at hij
    simp only [relink]
    by_cases h1 : Rt i = Rt a <;> by_cases h2 : Rt j = Rt a
    · rw [if_pos h1, if_pos h2]
    · rw [if_pos ((key i hi).2 h1), if_neg (fun h3 => h2 ((key j hj).1 h3))] at hij
      rw [if_pos h1, if_neg h2, h.2 _ hupK j hj hij]
    · rw [if_neg (fun h3 => h1 ((key i hi).1 h3)), if_pos ((key j hj).2 h2)] at hij
      rw [if_neg h1, if_pos h2, h.2 i hi _ hupK hij]
    · rw [if_neg (fun h3 => h1 ((key i hi).1 h3)), if_neg (fun h3 => h2 ((key j hj).1 h3))] at hij
      rw [if_neg h1, if_neg h2]; exact h.2 i hi j hj hij
theorem TopI.link2 (hT : TreeH up dk Rs vt) {As : ℕ → Prop} (hA : AsOK Rs As) {top Rt : ℕ → ℕ}
    (h : TopI K up As top Rt) {a : ℕ} (ha : Rs a) (haK : a ≤ K) (hupK : up a ≤ K)
    (haA : ¬ As a) :
    TopI K up (fun j => As j ∨ j = a) (Function.update top (Rt a) (top (Rt (up a))))
      (relink Rt (Rt (up a)) (Rt a)) := by
  have hna : nua up As a = a := nua_self haA
  have hne := hT.up_nua_ne hA ha
  have key : ∀ i ≤ K, (nua up As i = a ↔ Rt i = Rt a) := by
    intro i hi
    constructor
    · intro h1; exact h.2 i hi a haK (h1.trans hna.symm)
    · intro h1; rw [← h.1 i hi, h1, h.1 a haK, hna]
  have key2 : ∀ i ≤ K, (Rt i = Rt (up a) ↔ nua up As i = nua up As (up a)) := by
    intro i hi
    constructor
    · intro h1; rw [← h.1 i hi, h1, h.1 _ hupK]
    · intro h1; exact h.2 i hi _ hupK h1
  have hrab : Rt a ≠ Rt (up a) := by
    intro h1; apply hne; rw [← h.1 _ hupK, ← h1, h.1 a haK, hna]
  refine ⟨fun i hi => ?_, fun i hi j hj hij => ?_⟩
  · rw [hT.nua_ins_all hA ha haA]
    simp only [relink]
    by_cases h1 : Rt i = Rt (up a)
    · rw [if_pos h1, Function.update_self, h.1 _ hupK]
      have : nua up As i ≠ a := fun h2 => hrab (((key i hi).1 h2).symm.trans h1)
      rw [if_neg this, (key2 i hi).1 h1]
    · rw [if_neg h1]
      by_cases h3 : Rt i = Rt a
      · rw [h3, Function.update_self, h.1 _ hupK, if_pos ((key i hi).2 h3)]
      · rw [Function.update_of_ne h3, if_neg (fun h2 => h3 ((key i hi).1 h2)), h.1 i hi]
  · rw [hT.nua_ins_all hA ha haA, hT.nua_ins_all hA ha haA] at hij
    simp only [relink]
    have e1 : ∀ i ≤ K, (if nua up As i = a then nua up As (up a) else nua up As i) =
        nua up As (up a) → (Rt i = Rt a ∨ Rt i = Rt (up a)) := by
      intro i hi h1
      split_ifs at h1 with h2
      · exact Or.inl ((key i hi).1 h2)
      · exact Or.inr ((key2 i hi).2 h1)
    by_cases hi1 : nua up As i = a
    · rw [if_pos hi1] at hij
      have hj' := e1 j hj hij.symm
      have hi' : Rt i = Rt a := (key i hi).1 hi1
      rcases hj' with hj' | hj'
      · rw [hi', hj']
      · rw [if_neg (show ¬ Rt i = Rt (up a) from fun h4 => hrab (hi'.symm.trans h4)), if_pos hj',
          hi']
    · rw [if_neg hi1] at hij
      by_cases hj1 : nua up As j = a
      · rw [if_pos hj1] at hij
        have hi' := (key2 i hi).2 hij
        rw [if_pos hi', (key j hj).1 hj1, if_neg hrab]
      · rw [if_neg hj1] at hij
        rw [h.2 i hi j hj hij]
end link
end ForgetAlt.FA.MIE
end
section
set_option autoImplicit false
namespace ForgetAlt.FA.MIE
open Light ECL ForgetAlt.FA
theorem arN_upd_same (m : ℕ) (μ : ℕ → ℤ) (r i : ℕ) (v : ℤ) :
    arN m (Function.update μ (cell m r i) v) r = Function.update (arN m μ r) i v.toNat := by
  funext j
  by_cases hj : j = i
  · subst hj; simp [arN, ar_update_same]
  · rw [Function.update_of_ne hj]
    simp only [arN, ar]
    rw [Function.update_of_ne]
    intro h; apply hj
    unfold cell at h; omega
theorem arN_upd_ne (m : ℕ) (μ : ℕ → ℤ) {r r' : ℕ} (i : ℕ) (v : ℤ) (hr : r < 64) (hr' : r' < 64)
    (hne : r' ≠ r) : arN m (Function.update μ (cell m r i) v) r' = arN m μ r' := by
  funext j
  simp only [arN]
  rw [ar_update_ne hr hr' μ v (Or.inl hne)]
def findB : Stmt :=
  .seq (.while (.lt (C 0) (rdE 44 (V 1))) (.set 1 (subE (rdE 44 (V 1)) (C 1)))) (.set 0 (V 1))
theorem find_spec (c : Ctx) (P : Program) (K : ℕ) (hK : (K : ℤ) + 1 ≤ c.B) (Rt : ℕ → ℕ) (i : ℕ)
    (hi : i ≤ K) :
    SpecP c P 0 findB [(i : ℤ)] (fun μ => UFI K (arN c.m μ 44) (arN c.m μ 45) Rt)
      (fun _ => 30 * Nat.log 2 (K + 1) + 30) (fun μ μ' r => μ' = μ ∧ r = Rt i) := by
  intro hargs d μ _ hstd hpre
  have hB0 := c.B_nonneg
  let I : State → Prop := fun σ => σ.mem = μ ∧ (∀ x, 0 ≤ σ.loc x ∧ σ.loc x ≤ c.B) ∧
    ∃ u, u ≤ K ∧ σ.loc 1 = u ∧ Rt u = Rt i
  let Vf : State → ℕ := fun σ => Nat.log 2 (K + 1) - Nat.log 2 (arN c.m μ 45 (σ.loc 1).toNat)
  have hI0 : I ⟨frame [0, (i : ℤ)], μ⟩ :=
    ⟨rfl, frame_bnd _ (by
      intro a ha; simp at ha; rcases ha with rfl | rfl <;> constructor <;> push_cast <;> omega) hB0,
      i, hi, rfl, rfl⟩
  have hV0 : Vf ⟨frame [0, (i : ℤ)], μ⟩ ≤ Nat.log 2 (K + 1) := Nat.sub_le _ _
  refine Ends.seq' ((Nat.log 2 (K + 1) + 1) * (12 + 11 + 1)) 2
    (Ends.whileV' I Vf 12 hI0 ?_ ?_) (by dsimp only; omega)
  · rintro σ ⟨hm, hl, u, hu, hu1, hur⟩
    have hPB : PB c.B σ := ⟨hl, hm ▸ hstd.1⟩
    have h4 : σ.mem 4 = (BASE c.m : ℤ) := hm ▸ hstd.2
    have hrd : (rdE 44 (V 1)).val σ = ar c.m μ 44 u := by
      rw [rd_val h4 44 (V 1) u (by simp [hu1]), hm]
    refine ⟨sfc hPB _ rfl, fun hc => ?_, fun hc => ?_⟩
    · 
      simp only [Cond.Holds, val_C, hrd] at hc
      have hpos : arN c.m μ 44 u ≠ 0 := by
        have := arN_eq hstd 44 u; omega
      have hval : (subE (rdE 44 (V 1)) (C 1)).val σ = ((arN c.m μ 44 u - 1 : ℕ) : ℤ) := by
        simp only [val_sub, hrd, val_C]
        have := arN_eq hstd 44 u; push_cast [Nat.one_le_iff_ne_zero.2 hpos]; omega
      refine Ends.set' (sfe hPB _ rfl) le_rfl ?_
      have hle := hpre.par_le u hu hpos
      refine ⟨⟨hm, ?_, arN c.m μ 44 u - 1, hle, ?_, ?_⟩, ?_⟩
      · rw [hval]; exact locs_update hl 1 (by positivity) (by push_cast; omega)
      · simp [hval]
      · rw [hpre.par_rt u hu hpos, hur]
      · simp only [Vf, Function.update_self, hval, Int.toNat_natCast, hu1, Int.toNat_natCast]
        have h1 := hpre.log_step hu hpos
        have h2 := hpre.log_le hle
        omega
    · 
      simp only [Cond.Holds, val_C, hrd, not_lt] at hc
      have hz : arN c.m μ 44 u = 0 := by
        have := arN_eq hstd 44 u; have := ar_nonneg hstd 44 u; omega
      have hroot : Rt u = u := (hpre.root_iff u hu).1 hz
      refine Ends.set' trivial le_rfl ?_
      refine ⟨hm ▸ hstd, ?_, ?_, hm, ?_⟩
      · simp only [Function.update_self, val_V]; exact (hl 1).1
      · simp only [Function.update_self, val_V]; exact (hl 1).2
      · simp only [Function.update_self, val_V, hu1]; rw [← hur, hroot]
  · have : (Vf ⟨frame [0, (i : ℤ)], μ⟩ + 1) * (12 + (Cond.lt (C 0) (rdE 44 (V 1))).cost + 1) ≤
        (Nat.log 2 (K + 1) + 1) * (12 + 11 + 1) := by
      have hc : (Cond.lt (C 0) (rdE 44 (V 1))).cost = 11 := rfl
      rw [hc]; nlinarith
    exact this
end ForgetAlt.FA.MIE
namespace ForgetAlt.FA.MIE
open Light ECL ForgetAlt.FA
def TF (K : ℕ) : ℕ := 30 * Nat.log 2 (K + 1) + 30
def unionB : Stmt :=
  .seq (.call 67 [C 0, V 1] 2)
  (.seq (.ite (.eq (V 1) (mulE (C 2) (hdE 5))) (.set 3 (addE (mulE (C 2) (hdE 5)) (C 1)))
      (.set 3 (rdE 36 (V 1))))
  (.seq (.call 67 [C 0, V 3] 4)
  (.seq (.set 5 (rdE 46 (V 4)))
  (.seq (.ite (.lt (rdE 45 (V 2)) (addE (rdE 45 (V 4)) (C 1)))
      (.seq (wr 44 (V 2) (addE (V 4) (C 1))) (wr 45 (V 4) (addE (rdE 45 (V 2)) (rdE 45 (V 4)))))
      (.seq (wr 44 (V 4) (addE (V 2) (C 1)))
        (.seq (wr 45 (V 2) (addE (rdE 45 (V 2)) (rdE 45 (V 4)))) (wr 46 (V 2) (V 5)))))
  (.set 0 (V 5))))))
def upM (m N : ℕ) (μ : ℕ → ℤ) (a : ℕ) : ℕ := if a = 2 * N then 2 * N + 1 else arN m μ 36 a
theorem union_spec (c : Ctx) (P : Program) (hP : P[67]? = some findB) (N : ℕ)
    (hK : ((2 * N + 1 : ℕ) : ℤ) + 1 ≤ c.B) {up dk : ℕ → ℕ} {Rs : ℕ → Prop}
    (hT : TreeH up dk Rs (2 * N + 1)) (As : ℕ → Prop) (Rt : ℕ → ℕ) (a : ℕ) :
    SpecP c P 1 unionB [(a : ℤ)]
      (fun μ => μ 5 = N ∧ UFI (2 * N + 1) (arN c.m μ 44) (arN c.m μ 45) Rt ∧
        TopI (2 * N + 1) up As (arN c.m μ 46) Rt ∧ AsOK Rs As ∧ Rs a ∧ ¬ As a ∧ a ≤ 2 * N + 1 ∧
        up a = upM c.m N μ a ∧ up a ≤ 2 * N + 1)
      (fun _ => 2 * TF (2 * N + 1) + 200)
      (fun μ μ' r => (∃ Rt', UFI (2 * N + 1) (arN c.m μ' 44) (arN c.m μ' 45) Rt' ∧
          TopI (2 * N + 1) up (fun j => As j ∨ j = a) (arN c.m μ' 46) Rt') ∧
        r = (nua up As (up a) : ℤ) ∧ Same c [] [44, 45, 46] (fun _ => False) μ μ') := by
  intro hargs d μ hd hstd ⟨h5, hU, hTI, hA, ha, haA, haK, hupa, hupK⟩
  set K := 2 * N + 1 with hKdef
  have hB0 := c.B_nonneg
  have hBK : (K : ℤ) ≤ c.B := by omega
  have hl0 : ∀ x, 0 ≤ frame [0, (a : ℤ)] x ∧ frame [0, (a : ℤ)] x ≤ c.B :=
    frame_bnd _ (by intro v hv; simp at hv; rcases hv with rfl | rfl <;> constructor <;> push_cast <;> omega) hB0
  have h4 : μ 4 = (BASE c.m : ℤ) := hstd.2
  have hra := hU.rt_le a haK
  have hrb := hU.rt_le (up a) hupK
  have hna : nua up As a = a := nua_self haA
  have htra : arN c.m μ 46 (Rt a) = a := by rw [hTI.1 a haK, hna]
  have htrb : arN c.m μ 46 (Rt (up a)) = nua up As (up a) := hTI.1 _ hupK
  have hne : Rt a ≠ Rt (up a) := by
    intro h; apply hT.up_nua_ne hA ha; rw [← htrb, ← h, htra]
  refine Ends.seqR (fun σ => σ.mem = μ ∧ σ.loc 1 = a ∧ σ.loc 2 = Rt a ∧
      ∀ x, 0 ≤ σ.loc x ∧ σ.loc x ≤ c.B) (T₁ := TF K + 4) (T₂ := TF K + 196)
    (call1 (find_spec c P K (by omega) Rt a haK) hP (by omega) (by omega) ⟨hl0, hstd.1⟩ rfl rfl
      (by positivity) (by omega) hstd hU ?_ (by simp only [TF, V, Expr.cost]; omega)) ?_
      (by dsimp only; omega)
  · rintro μ' r - h0 h1 ⟨rfl, rfl⟩
    refine ⟨rfl, by simp, by simp, locs_update hl0 2 h0 h1⟩
  rintro σ1 ⟨hm1, h11, h12, hl1⟩
  have hPB1 : PB c.B σ1 := ⟨hl1, hm1 ▸ hstd.1⟩
  have h41 : σ1.mem 4 = (BASE c.m : ℤ) := hm1 ▸ h4
  refine Ends.seqR (fun σ => σ.mem = μ ∧ σ.loc 1 = a ∧ σ.loc 2 = Rt a ∧ σ.loc 3 = up a ∧
      ∀ x, 0 ≤ σ.loc x ∧ σ.loc x ≤ c.B) (T₁ := 30) (T₂ := TF K + 166) ?_ ?_ (by omega)
  · refine Ends.ite' 12 (sfc hPB1 _ rfl) (fun hc => ?_) (fun hc => ?_) (by decide)
    · simp only [Cond.Holds, val_V, val_mul, val_C, val_hdE, hm1, h5, h11] at hc
      have haf : a = 2 * N := by exact_mod_cast hc
      refine Ends.set' (sfe hPB1 _ rfl) (by decide) ⟨hm1, by simp [h11], by simp [h12], ?_, ?_⟩
      · simp only [Function.update_self, val_add, val_mul, val_C, val_hdE, hm1, h5, hupa, upM,
          if_pos haf]; push_cast; ring
      · refine locs_update hl1 3 ?_ ?_ <;>
          simp only [val_add, val_mul, val_C, val_hdE, hm1, h5] <;> push_cast <;> omega
    · simp only [Cond.Holds, val_V, val_mul, val_C, val_hdE, hm1, h5, h11] at hc
      have haf : a ≠ 2 * N := by intro h; apply hc; rw [h]; push_cast; ring
      have hrd := rd_val h41 36 (V 1) a (by simp [h11])
      refine Ends.set' (sfe hPB1 _ rfl) (by decide) ⟨hm1, by simp [h11], by simp [h12], ?_, ?_⟩
      · simp only [Function.update_self, hrd, hm1, hupa, upM, if_neg haf]
        rw [arN_eq hstd]
      · rw [hrd, hm1]; exact locs_update hl1 3 (ar_nonneg hstd _ _) (ar_le hstd _ _)
  rintro σ2 ⟨hm2, h21, h22, h23, hl2⟩
  have hPB2 : PB c.B σ2 := ⟨hl2, hm2 ▸ hstd.1⟩
  have h42 : σ2.mem 4 = (BASE c.m : ℤ) := hm2 ▸ h4
  refine Ends.seqR (fun σ => σ.mem = μ ∧ σ.loc 1 = a ∧ σ.loc 2 = Rt a ∧ σ.loc 3 = up a ∧
      σ.loc 4 = Rt (up a) ∧ ∀ x, 0 ≤ σ.loc x ∧ σ.loc x ≤ c.B) (T₁ := TF K + 4) (T₂ := 162)
    (call1 (find_spec c P K (by omega) Rt (up a) hupK) hP (by omega) (by omega) hPB2 rfl
      (by simp [h23]) (by positivity) (by omega) (hm2 ▸ hstd) (hm2 ▸ hU) ?_
      (by simp only [TF, V, Expr.cost]; omega)) ?_ (by omega)
  · rintro μ' r - h0 h1 ⟨h3, rfl⟩
    refine ⟨h3.trans hm2, by simp [h21], by simp [h22], by simp [h23], by simp,
      locs_update hl2 4 h0 h1⟩
  rintro σ3 ⟨hm3, h31, h32, h33, h34, hl3⟩
  have hPB3 : PB c.B σ3 := ⟨hl3, hm3 ▸ hstd.1⟩
  have h43 : σ3.mem 4 = (BASE c.m : ℤ) := hm3 ▸ h4
  have hrdt := rd_val h43 46 (V 4) (Rt (up a)) (by simp [h34])
  refine Ends.seqR (fun σ => σ.mem = μ ∧ σ.loc 1 = a ∧ σ.loc 2 = Rt a ∧ σ.loc 3 = up a ∧
      σ.loc 4 = Rt (up a) ∧ σ.loc 5 = nua up As (up a) ∧
      ∀ x, 0 ≤ σ.loc x ∧ σ.loc x ≤ c.B) (T₁ := 12) (T₂ := 150)
    (Ends.set' (sfe hPB3 _ rfl) (by decide) ?_) ?_ (by omega)
  · refine ⟨hm3, by simp [h31], by simp [h32], by simp [h33], by simp [h34], ?_, ?_⟩
    · simp only [Function.update_self, hrdt, hm3, ← htrb]; rw [arN_eq hstd]
    · rw [hrdt, hm3]; exact locs_update hl3 5 (ar_nonneg hstd _ _) (ar_le hstd _ _)
  rintro σ4 ⟨hm4, h41', h42', h43', h44, h45, hl4⟩
  have hPB4 : PB c.B σ4 := ⟨hl4, hm4 ▸ hstd.1⟩
  have h44' : σ4.mem 4 = (BASE c.m : ℤ) := hm4 ▸ h4
  set ra := Rt a with hra_def
  set rb := Rt (up a) with hrb_def
  have hrra : Rt ra = ra := hU.rt_idem a haK
  have hrrb : Rt rb = rb := hU.rt_idem _ hupK
  have hsa := rd_val h44' 45 (V 2) ra (by simp [h42'])
  have hsb := rd_val h44' 45 (V 4) rb (by simp [h44])
  rw [hm4] at hsa hsb
  have esa := arN_eq hstd 45 ra
  have esb := arN_eq hstd 45 rb
  have hfin : ∀ μ', Std c μ' → Same c [] [44, 45, 46] (fun _ => False) μ μ' →
      (∃ Rt', UFI K (arN c.m μ' 44) (arN c.m μ' 45) Rt' ∧
        TopI K up (fun j => As j ∨ j = a) (arN c.m μ' 46) Rt') →
      Ends c.lim P d (.set 0 (V 5)) ⟨σ4.loc, μ'⟩ 2
        (fun σ' => Std c σ'.mem ∧ 0 ≤ σ'.loc 0 ∧ σ'.loc 0 ≤ c.B ∧
          (∃ Rt', UFI K (arN c.m σ'.mem 44) (arN c.m σ'.mem 45) Rt' ∧
            TopI K up (fun j => As j ∨ j = a) (arN c.m σ'.mem 46) Rt') ∧
          σ'.loc 0 = (nua up As (up a) : ℤ) ∧ Same c [] [44, 45, 46] (fun _ => False) μ σ'.mem) := by
    intro μ' hs' hsame hex
    refine Ends.set' trivial le_rfl ⟨hs', ?_, ?_, hex, ?_, hsame⟩ <;>
      simp only [Function.update_self, val_V]
    · exact (hl4 5).1
    · exact (hl4 5).2
    · exact h45
  refine Ends.seqR _ (T₁ := 130) (T₂ := 2) (Ends.ite' 100 (sfc hPB4 _ rfl) (fun hc => ?_) (fun hc => ?_)
    (by decide)) (fun σ hσ => hσ) (by omega)
  · 
    simp only [Cond.Holds, hsa, hsb, val_add, val_C] at hc
    have hle : arN c.m μ 45 ra ≤ arN c.m μ 45 rb := by omega
    have hL := hU.link hra hrb hrra hrrb hne hle
    have hszle := hL.sz_le rb hrb
    simp only [Function.update_self] at hszle
    unfold wr
    refine Ends.seq' 40 38 ?_ (by omega)
    refine Ends.wr (r := 44) (i := ra) hPB4 h44' (by norm_num) rfl rfl (by simp [h42']) (by omega) (by decide) ?_
    have hv1 : (addE (V 4) (C 1)).val σ4 = (rb : ℤ) + 1 := by simp [h44]
    rw [hv1]
    set μ1 := Function.update σ4.mem (cell c.m 44 ra) ((rb : ℤ) + 1) with hμ1
    have hs1 : Std c μ1 := Std.store_arr (hm4 ▸ hstd) (by positivity) (by omega)
    have hPB5 : PB c.B ⟨σ4.loc, μ1⟩ := ⟨hl4, hs1.1⟩
    have hsa' : (rdE 45 (V 2)).val ⟨σ4.loc, μ1⟩ = ar c.m μ 45 ra := by
      rw [rd_val hs1.2 45 (V 2) ra (by simp [h42']), ar_update_ne (by norm_num) (by norm_num) _ _
        (Or.inl (by norm_num)), hm4]
    have hsb' : (rdE 45 (V 4)).val ⟨σ4.loc, μ1⟩ = ar c.m μ 45 rb := by
      rw [rd_val hs1.2 45 (V 4) rb (by simp [h44]), ar_update_ne (by norm_num) (by norm_num) _ _
        (Or.inl (by norm_num)), hm4]
    refine Ends.wr (r := 45) (i := rb) (σ := ⟨σ4.loc, μ1⟩) hPB5 hs1.2 (by norm_num) rfl rfl (by simp [h44])
      (by omega) (by decide) ?_
    refine hfin _ ?_ ?_ ?_
    · refine Std.store_arr hs1 ?_ ?_ <;> simp only [val_add, hsa', hsb'] <;> omega
    · intro x hx1 hx2 _
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hx2
      rw [Function.update_of_ne (hx2.2.1 rb)]
      show μ1 x = μ x
      rw [hμ1, Function.update_of_ne (hx2.1 ra), hm4]
    · refine ⟨relink Rt ra rb, ?_, ?_⟩
      · have e44 : arN c.m (Function.update μ1 (cell c.m 45 rb)
            ((addE (rdE 45 (V 2)) (rdE 45 (V 4))).val ⟨σ4.loc, μ1⟩)) 44 =
            Function.update (arN c.m μ 44) ra (rb + 1) := by
          rw [arN_upd_ne _ _ _ _ (by norm_num) (by norm_num) (by norm_num), arN_upd_same, hm4]
          congr 1
        have e45 : arN c.m (Function.update μ1 (cell c.m 45 rb)
            ((addE (rdE 45 (V 2)) (rdE 45 (V 4))).val ⟨σ4.loc, μ1⟩)) 45 =
            Function.update (arN c.m μ 45) rb (arN c.m μ 45 ra + arN c.m μ 45 rb) := by
          rw [arN_upd_same, arN_upd_ne _ _ _ _ (by norm_num) (by norm_num) (by norm_num), hm4]
          simp only [val_add, hsa', hsb']
          congr 1; omega
        rw [e44, e45]; exact hL
      · have e46 : arN c.m (Function.update μ1 (cell c.m 45 rb)
            ((addE (rdE 45 (V 2)) (rdE 45 (V 4))).val ⟨σ4.loc, μ1⟩)) 46 = arN c.m μ 46 := by
          rw [arN_upd_ne _ _ _ _ (by norm_num) (by norm_num) (by norm_num),
            arN_upd_ne _ _ _ _ (by norm_num) (by norm_num) (by norm_num), hm4]
        rw [e46]
        exact hTI.link1 hT hA ha haK hupK haA
  · 
    simp only [Cond.Holds, hsa, hsb, val_add, val_C, not_lt] at hc
    have hle : arN c.m μ 45 rb ≤ arN c.m μ 45 ra := by omega
    have hL := hU.link hrb hra hrrb hrra (Ne.symm hne) hle
    have hszle := hL.sz_le ra hra
    simp only [Function.update_self] at hszle
    unfold wr
    refine Ends.seq' 20 58 ?_ (by omega)
    refine Ends.wr (r := 44) (i := rb) hPB4 h44' (by norm_num) rfl rfl (by simp [h44]) (by omega) (by decide) ?_
    have hv1 : (addE (V 2) (C 1)).val σ4 = (ra : ℤ) + 1 := by simp [h42']
    rw [hv1]
    set μ1 := Function.update σ4.mem (cell c.m 44 rb) ((ra : ℤ) + 1) with hμ1
    have hs1 : Std c μ1 := Std.store_arr (hm4 ▸ hstd) (by positivity) (by omega)
    have hPB5 : PB c.B ⟨σ4.loc, μ1⟩ := ⟨hl4, hs1.1⟩
    have hsa' : (rdE 45 (V 2)).val ⟨σ4.loc, μ1⟩ = ar c.m μ 45 ra := by
      rw [rd_val hs1.2 45 (V 2) ra (by simp [h42']), ar_update_ne (by norm_num) (by norm_num) _ _
        (Or.inl (by norm_num)), hm4]
    have hsb' : (rdE 45 (V 4)).val ⟨σ4.loc, μ1⟩ = ar c.m μ 45 rb := by
      rw [rd_val hs1.2 45 (V 4) rb (by simp [h44]), ar_update_ne (by norm_num) (by norm_num) _ _
        (Or.inl (by norm_num)), hm4]
    refine Ends.seq' 38 20 ?_ (by omega)
    refine Ends.wr (r := 45) (i := ra) (σ := ⟨σ4.loc, μ1⟩) hPB5 hs1.2 (by norm_num) rfl rfl (by simp [h42'])
      (by omega) (by decide) ?_
    have hv2 : (addE (rdE 45 (V 2)) (rdE 45 (V 4))).val ⟨σ4.loc, μ1⟩ =
        ((arN c.m μ 45 ra + arN c.m μ 45 rb : ℕ) : ℤ) := by
      simp only [val_add, hsa', hsb']; push_cast; omega
    rw [hv2]
    set μ2 := Function.update μ1 (cell c.m 45 ra) ((arN c.m μ 45 ra + arN c.m μ 45 rb : ℕ) : ℤ) with hμ2
    have hs2 : Std c μ2 := Std.store_arr hs1 (by positivity) (by push_cast; omega)
    have hPB6 : PB c.B ⟨σ4.loc, μ2⟩ := ⟨hl4, hs2.1⟩
    refine Ends.wr (r := 46) (i := ra) (σ := ⟨σ4.loc, μ2⟩) hPB6 hs2.2 (by norm_num) rfl rfl (by simp [h42'])
      (by omega) (by decide) ?_
    have hv3 : (V 5).val ⟨σ4.loc, μ2⟩ = ((nua up As (up a) : ℕ) : ℤ) := by simp [h45]
    rw [hv3]
    refine hfin _ ?_ ?_ ?_
    · refine Std.store_arr hs2 (by positivity) ?_
      rw [← htrb, arN_eq hstd]; exact ar_le hstd _ _
    · intro x hx1 hx2 _
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hx2
      rw [Function.update_of_ne (hx2.2.2 ra)]
      show μ2 x = μ x
      rw [hμ2, Function.update_of_ne (hx2.2.1 ra), hμ1, Function.update_of_ne (hx2.1 rb), hm4]
    · refine ⟨relink Rt rb ra, ?_, ?_⟩
      · have e44 : arN c.m (Function.update μ2 (cell c.m 46 ra) ((nua up As (up a) : ℕ) : ℤ)) 44 =
            Function.update (arN c.m μ 44) rb (ra + 1) := by
          rw [arN_upd_ne _ _ _ _ (by norm_num) (by norm_num) (by norm_num),
            arN_upd_ne _ _ _ _ (by norm_num) (by norm_num) (by norm_num), arN_upd_same, hm4]
          congr 1
        have e45 : arN c.m (Function.update μ2 (cell c.m 46 ra) ((nua up As (up a) : ℕ) : ℤ)) 45 =
            Function.update (arN c.m μ 45) ra (arN c.m μ 45 rb + arN c.m μ 45 ra) := by
          rw [arN_upd_ne _ _ _ _ (by norm_num) (by norm_num) (by norm_num), arN_upd_same,
            arN_upd_ne _ _ _ _ (by norm_num) (by norm_num) (by norm_num), hm4]
          congr 1; simp only [Int.toNat_natCast]; omega
        rw [e44, e45]; exact hL
      · have e46 : arN c.m (Function.update μ2 (cell c.m 46 ra) ((nua up As (up a) : ℕ) : ℤ)) 46 =
            Function.update (arN c.m μ 46) ra (arN c.m μ 46 rb) := by
          rw [arN_upd_same, arN_upd_ne _ _ _ _ (by norm_num) (by norm_num) (by norm_num),
            arN_upd_ne _ _ _ _ (by norm_num) (by norm_num) (by norm_num), hm4, htrb]
          simp
        rw [e46]
        exact hTI.link2 hT hA ha haK hupK haA
end ForgetAlt.FA.MIE
end
section
set_option autoImplicit false
namespace ForgetAlt.FA.MIE
open ForgetAlt BergeMatching.Core ForgetAlt.FA ForgetAlt.IKYA
variable {N : ℕ}
theorem extIdx_lt (v : ExtV (Fin N)) : extIdx v < 2 * N + 1 := by
  cases v with
  | f => simp only [extIdx]; omega
  | orig v => simp only [extIdx]; have := v.2; omega
  | aux u => simp only [extIdx]; have := u.2; omega
theorem eV_extIdx (v : ExtV (Fin N)) : eV N (extIdx v) = v := by
  unfold eV
  rw [dif_pos (extIdx_lt v)]
  cases v with
  | f =>
    have h1 : ¬ (2 * N < N) := by omega
    simp [extOfIdx, extIdx, h1]
  | orig v => simp [extOfIdx, extIdx, v.2]
  | aux u =>
    have h1 : ¬ (N + u.1 < N) := by omega
    have h2 : N + u.1 < 2 * N := by have := u.2; omega
    simp [extOfIdx, extIdx, h1, h2]
theorem extIdx_eV {i : ℕ} (hi : i < 2 * N + 1) : extIdx (eV N i) = i := by
  unfold eV extOfIdx
  rw [dif_pos hi]
  by_cases h1 : i < N
  · rw [dif_pos h1]; rfl
  · rw [dif_neg h1]
    by_cases h2 : i < 2 * N
    · rw [dif_pos h2]; simp only [extIdx]; omega
    · rw [dif_neg h2]; simp only [extIdx]; omega
theorem eV_inj {i j : ℕ} (hi : i < 2 * N + 1) (hj : j < 2 * N + 1) (h : eV N i = eV N j) :
    i = j := by
  rw [← extIdx_eV hi, ← extIdx_eV hj, h]
theorem eV_f : eV N (2 * N) = .f := by
  rw [← eV_extIdx (.f : ExtV (Fin N))]; rfl
theorem eV_eq_f {i : ℕ} (hi : i < 2 * N + 1) : eV N i = .f ↔ i = 2 * N := by
  constructor
  · intro h; exact eV_inj hi (by omega) (h.trans eV_f.symm)
  · rintro rfl; exact eV_f
theorem exists_eV (v : ExtV (Fin N)) : ∃ i, i < 2 * N + 1 ∧ v = eV N i :=
  ⟨extIdx v, extIdx_lt v, (eV_extIdx v).symm⟩
theorem enatCode_top : enatCode ⊤ = 0 := by simp [enatCode]
theorem enatCode_of_ne {d : ℕ∞} (h : d ≠ ⊤) : enatCode d = (d.toNat : ℤ) + 1 := by
  simp [enatCode, h]
theorem enatCode_coe (n : ℕ) : enatCode (n : ℕ∞) = (n : ℤ) + 1 := by
  simp [enatCode]
theorem enatCode_eq_zero {d : ℕ∞} : enatCode d = 0 ↔ d = ⊤ := by
  unfold enatCode; split_ifs with h <;> simp [h]; omega
theorem enatCode_nonneg (d : ℕ∞) : 0 ≤ enatCode d := by
  unfold enatCode; split_ifs <;> omega
section dist
variable {G : SimpleGraph (Fin N)} {M : G.Subgraph}
theorem dist_le_2N {θ : Parity} {v : ExtV (Fin N)} (h : dist G M θ v < ⊤) :
    (dist G M θ v).toNat ≤ 2 * N := by
  obtain ⟨p, hp, -, hl⟩ := dist_attain h
  rw [← hl, ENat.toNat_natCast]
  have hnd : (p.support.map extIdx).Nodup :=
    hp.1.support_nodup.map (fun a b hab => by rw [← eV_extIdx a, ← eV_extIdx b, hab])
  have hsub : (p.support.map extIdx).toFinset ⊆ Finset.range (2 * N + 1) := by
    intro i hi
    simp only [List.mem_toFinset, List.mem_map] at hi
    obtain ⟨v, -, rfl⟩ := hi
    exact Finset.mem_range.2 (extIdx_lt v)
  have := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnd, List.length_map, SimpleGraph.Walk.length_support,
    Finset.card_range] at this
  omega
theorem enatCode_dist_le (θ : Parity) (v : ExtV (Fin N)) :
    enatCode (dist G M θ v) ≤ 2 * N + 1 := by
  by_cases h : dist G M θ v = ⊤
  · rw [h, enatCode_top]; omega
  · rw [enatCode_of_ne h]
    have := dist_le_2N (lt_top_iff_ne_top.2 h); omega
theorem distA_ne_top_iff (v : ExtV (Fin N)) : distA G M v ≠ ⊤ ↔ Reach G M v := by
  unfold Reach; exact lt_top_iff_ne_top.symm
theorem enatCode_distA (v : ExtV (Fin N)) :
    enatCode (distA G M v) =
      if enatCode (dist G M .even v) = 0 then enatCode (dist G M .odd v)
      else if enatCode (dist G M .odd v) = 0 then enatCode (dist G M .even v)
      else if enatCode (dist G M .even v) < enatCode (dist G M .odd v) then
        enatCode (dist G M .even v) else enatCode (dist G M .odd v) := by
  unfold distA
  by_cases he : dist G M .even v = ⊤
  · rw [he, enatCode_top, if_pos rfl, min_top_right]
  · rw [if_neg (by rw [enatCode_eq_zero]; exact he)]
    by_cases ho : dist G M .odd v = ⊤
    · rw [ho, enatCode_top, if_pos rfl, min_top_left]
    · rw [if_neg (by rw [enatCode_eq_zero]; exact ho)]
      obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.1 ho
      obtain ⟨b, hb⟩ := ENat.ne_top_iff_exists.1 he
      rw [← ha, ← hb, enatCode_coe, enatCode_coe]
      rcases le_total a b with hab | hab
      · rw [min_eq_left (by exact_mod_cast hab), enatCode_coe]
        split_ifs with h <;> omega
      · rw [min_eq_right (by exact_mod_cast hab), enatCode_coe]
        split_ifs with h <;> omega
end dist
theorem reach_of_cand {G : SimpleGraph (Fin N)} {M : G.Subgraph} {u u' : ExtV (Fin N)}
    (h : u' ∈ candParents G M u) : Reach G M u' :=
  lt_top_of_lt (candParents_dist_lt h)
theorem parT_f' (par : ExtV (Fin N) → ExtV (Fin N)) : parT par .f = .f := rfl
theorem parT_ne (par : ExtV (Fin N) → ExtV (Fin N)) {v : ExtV (Fin N)} (hv : v ≠ .f) :
    parT par v = par v := by
  cases v
  · exact absurd rfl hv
  · rfl
  · rfl
section forest
variable (G : SimpleGraph (Fin N)) (M : G.Subgraph) (arr : ℕ → ℤ)
def upI (N : ℕ) (arr : ℕ → ℤ) (i : ℕ) : ℕ := if i < 2 * N then (arr i).toNat else 2 * N + 1
noncomputable def dkI (i : ℕ) : ℕ :=
  if i < 2 * N + 1 then (enatCode (distA G M (eV N i))).toNat else 0
def RsI (i : ℕ) : Prop := i < 2 * N + 1 ∧ Reach G M (eV N i)
variable {G M arr}
theorem dkI_of_reach {i : ℕ} (h : RsI G M i) :
    (dkI G M i : ℤ) = ((distA G M (eV N i)).toNat : ℤ) + 1 := by
  unfold dkI; rw [if_pos h.1, enatCode_of_ne h.2.ne]; omega
theorem parOf_eV (hb : ∀ i < 2 * N + 1, 0 ≤ arr i ∧ arr i ≤ 2 * N) {i : ℕ} (hi : i < 2 * N + 1) :
    parOf N arr (eV N i) = eV N (arr i).toNat := by
  unfold parOf; rw [extIdx_eV hi]
theorem treeH (hb : ∀ i < 2 * N + 1, 0 ≤ arr i ∧ arr i ≤ 2 * N) (hT : IsABT G M (parOf N arr)) :
    TreeH (upI N arr) (dkI G M) (RsI G M) (2 * N + 1) := by
  have hdkvt : dkI G M (2 * N + 1) = 0 := by unfold dkI; rw [if_neg (by omega)]
  refine ⟨by unfold upI; rw [if_neg (by omega)], fun h => by have := h.1; omega, ?_, ?_, hdkvt⟩
  · intro i hi
    unfold upI
    split_ifs with h2
    · right
      have hne : eV N i ≠ .f := by rw [ne_eq, eV_eq_f hi.1]; omega
      have hc := hT _ hne hi.2
      rw [parOf_eV hb hi.1] at hc
      have := hb i hi.1
      exact ⟨by omega, reach_of_cand hc⟩
    · left; rfl
  · intro i hi
    have hdi := dkI_of_reach hi
    unfold upI
    split_ifs with h2
    · have hne : eV N i ≠ .f := by rw [ne_eq, eV_eq_f hi.1]; omega
      have hc := hT _ hne hi.2
      rw [parOf_eV hb hi.1] at hc
      have hlt := candParents_dist_lt hc
      have hp := hb i hi.1
      have hR : RsI G M (arr i).toNat := ⟨by omega, reach_of_cand hc⟩
      have hdp := dkI_of_reach hR
      have : (distA G M (eV N (arr i).toNat)).toNat < (distA G M (eV N i)).toNat := by
        have h1 := hR.2.ne; have h2 := hi.2.ne
        rw [← ENat.natCast_lt_natCast, ENat.natCast_toNat h1, ENat.natCast_toNat h2]; exact hlt
      omega
    · rw [hdkvt]; omega
theorem rsI_upI (hb : ∀ i < 2 * N + 1, 0 ≤ arr i ∧ arr i ≤ 2 * N) (hT : IsABT G M (parOf N arr))
    {i : ℕ} (hi : RsI G M i) (hne : i ≠ 2 * N) : RsI G M (upI N arr i) ∧
      parT (parOf N arr) (eV N i) = eV N (upI N arr i) := by
  have hi2 : i < 2 * N := by have := hi.1; omega
  have hne' : eV N i ≠ .f := by rw [ne_eq, eV_eq_f hi.1]; exact hne
  have hc := hT _ hne' hi.2
  rw [parOf_eV hb hi.1] at hc
  have hp := hb i hi.1
  unfold upI; rw [if_pos hi2]
  refine ⟨⟨by omega, reach_of_cand hc⟩, ?_⟩
  rw [parT_ne _ hne', parOf_eV hb hi.1]
theorem inSub_iff (hb : ∀ i < 2 * N + 1, 0 ≤ arr i ∧ arr i ≤ 2 * N) (hT : IsABT G M (parOf N arr))
    {t w : ℕ} (ht : t < 2 * N + 1) (hw : w < 2 * N + 1) :
    InSubtree G M (parOf N arr) (eV N t) (eV N w) ↔ RsI G M w ∧ Anc (upI N arr) t w := by
  have hTr := treeH hb hT
  constructor
  · rintro ⟨hr, k, hk⟩
    refine ⟨⟨hw, hr⟩, ?_⟩
    have key : ∀ k w', RsI G M w' → (parT (parOf N arr))^[k] (eV N w') = eV N t →
        Anc (upI N arr) t w' := by
      intro k
      induction k with
      | zero =>
        intro w' hw' h
        exact ⟨0, (eV_inj hw'.1 ht h)⟩
      | succ k ih =>
        intro w' hw' h
        by_cases hf : w' = 2 * N
        · subst hf
          rw [Function.iterate_succ_apply, eV_f, parT_f', Function.iterate_fixed (parT_f' _),
            ← eV_f] at h
          exact ⟨0, (eV_inj (i := 2 * N) (by omega) ht h : 2 * N = t)⟩
        · obtain ⟨hr', hp⟩ := rsI_upI hb hT hw' hf
          rw [Function.iterate_succ_apply, hp] at h
          obtain ⟨k', hk'⟩ := ih _ hr' h
          exact ⟨k' + 1, by rw [Function.iterate_succ_apply]; exact hk'⟩
    exact key k w ⟨hw, hr⟩ hk
  · rintro ⟨hr, k, hk⟩
    refine ⟨hr.2, k, ?_⟩
    have key : ∀ k w', RsI G M w' → (upI N arr)^[k] w' < 2 * N + 1 →
        (parT (parOf N arr))^[k] (eV N w') = eV N ((upI N arr)^[k] w') := by
      intro k
      induction k with
      | zero => intro _ _ _; rfl
      | succ k ih =>
        intro w' hw' h
        by_cases hf : w' = 2 * N
        · subst hf
          exfalso
          rw [Function.iterate_succ_apply] at h
          have hu : upI N arr (2 * N) = 2 * N + 1 := by unfold upI; rw [if_neg (by omega)]
          rw [hu, Function.iterate_fixed hTr.up_vt] at h
          omega
        · obtain ⟨hr', hp⟩ := rsI_upI hb hT hw' hf
          rw [Function.iterate_succ_apply, hp, ih _ hr' (by rw [← Function.iterate_succ_apply]; exact h),
            Function.iterate_succ_apply]
    rw [key k w hr (by rw [hk]; exact ht), hk]
noncomputable def endpt (Rs : ℕ → Prop) (N y : ℕ) : ℕ := open Classical in if Rs y then y else 2 * N + 1
theorem endpt_dom {Rs : ℕ → Prop} {y : ℕ} :
    Dom Rs (2 * N + 1) (endpt Rs N y) := by
  unfold endpt; split_ifs with h
  · exact Or.inl h
  · exact Or.inr rfl
theorem inSub_iff_endpt (hb : ∀ i < 2 * N + 1, 0 ≤ arr i ∧ arr i ≤ 2 * N)
    (hT : IsABT G M (parOf N arr)) {t y : ℕ} (ht : RsI G M t) (hy : y < 2 * N + 1) :
    InSubtree G M (parOf N arr) (eV N t) (eV N y) ↔ Anc (upI N arr) t (endpt (RsI G M) N y) := by
  rw [inSub_iff hb hT ht.1 hy]
  unfold endpt
  split_ifs with h
  · simp [h]
  · simp only [h, false_and, false_iff]
    rintro ⟨k, hk⟩
    rw [Function.iterate_fixed (treeH hb hT).up_vt] at hk
    have := ht.1; omega
end forest
end ForgetAlt.FA.MIE
end
section
set_option autoImplicit false
namespace ForgetAlt.FA.MIE
def sortK (R : ℕ) (κ : ℕ → ℕ) (l : List ℕ) : List ℕ :=
  (List.range R).flatMap (fun k => l.filter (fun e => κ e = k))
def cntK (κ : ℕ → ℕ) (l : List ℕ) (k : ℕ) : ℕ := (l.filter (fun e => κ e = k)).length
def stK (κ : ℕ → ℕ) (l : List ℕ) (k : ℕ) : ℕ := ∑ k' ∈ Finset.range k, cntK κ l k'
theorem stK_succ (κ : ℕ → ℕ) (l : List ℕ) (k : ℕ) : stK κ l (k + 1) = stK κ l k + cntK κ l k := by
  unfold stK; rw [Finset.sum_range_succ]
theorem stK_mono (κ : ℕ → ℕ) (l : List ℕ) {a b : ℕ} (h : a ≤ b) : stK κ l a ≤ stK κ l b := by
  unfold stK; exact Finset.sum_le_sum_of_subset (Finset.range_mono h)
theorem stK_lt_of_lt (κ : ℕ → ℕ) (l : List ℕ) {a b : ℕ} (h : a < b) (r : ℕ) (hr : r < cntK κ l a) :
    stK κ l a + r < stK κ l b := by
  have := stK_mono κ l (show a + 1 ≤ b by omega); rw [stK_succ] at this; omega
theorem flatMap_range_len (R : ℕ) (f : ℕ → List ℕ) :
    ((List.range R).flatMap f).length = ∑ k ∈ Finset.range R, (f k).length := by
  induction R with
  | zero => simp
  | succ R ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih,
      Finset.sum_range_succ]; simp
theorem flatMap_range_get (R : ℕ) (f : ℕ → List ℕ) {k r : ℕ} (hk : k < R) (hr : r < (f k).length) :
    ∃ h, ((List.range R).flatMap f)[(∑ k' ∈ Finset.range k, (f k').length) + r]'h = (f k)[r] := by
  induction R with
  | zero => omega
  | succ R ih =>
    have hlen : ((List.range R).flatMap f).length = ∑ k' ∈ Finset.range R, (f k').length :=
      flatMap_range_len R f
    simp only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    by_cases hkR : k < R
    · obtain ⟨h1, h2⟩ := ih hkR
      refine ⟨by rw [List.length_append]; omega, ?_⟩
      rw [List.getElem_append_left h1]; exact h2
    · have hk' : k = R := by omega
      subst hk'
      have hl : ((List.range k).flatMap f).length ≤ ∑ k' ∈ Finset.range k, (f k').length + r := by
        omega
      refine ⟨by rw [List.length_append]; omega, ?_⟩
      rw [List.getElem_append_right hl]
      congr 1; omega
theorem sortK_succ (R : ℕ) (κ : ℕ → ℕ) (l : List ℕ) :
    sortK (R + 1) κ l = sortK R κ l ++ l.filter (fun e => κ e = R) := by
  simp [sortK, List.range_succ, List.flatMap_append]
theorem count_sortK (R : ℕ) (κ : ℕ → ℕ) (l : List ℕ) (a : ℕ) :
    (sortK R κ l).count a = if κ a < R then l.count a else 0 := by
  induction R with
  | zero => simp [sortK]
  | succ R ih =>
    rw [sortK_succ, List.count_append, ih]
    by_cases h : κ a = R
    · rw [List.count_filter (by simpa using h)]
      rw [if_neg (by omega), if_pos (by omega)]; simp
    · have hz : (l.filter (fun e => κ e = R)).count a = 0 :=
        List.count_eq_zero.2 (fun hm => h (by simp at hm; exact hm.2))
      rw [hz]
      by_cases h2 : κ a < R
      · rw [if_pos h2, if_pos (by omega)]; simp
      · rw [if_neg h2, if_neg (by omega)]
theorem sortK_perm (R : ℕ) (κ : ℕ → ℕ) (l : List ℕ) (hκ : ∀ e ∈ l, κ e < R) :
    (sortK R κ l).Perm l := by
  rw [List.perm_iff_count]
  intro a
  rw [count_sortK]
  split_ifs with h
  · rfl
  · symm; rw [List.count_eq_zero]; intro ha; exact h (hκ a ha)
theorem sortK_length (R : ℕ) (κ : ℕ → ℕ) (l : List ℕ) (hκ : ∀ e ∈ l, κ e < R) :
    (sortK R κ l).length = l.length := (sortK_perm R κ l hκ).length_eq
theorem sortK_mem (R : ℕ) (κ : ℕ → ℕ) (l : List ℕ) (hκ : ∀ e ∈ l, κ e < R) (e : ℕ) :
    e ∈ sortK R κ l ↔ e ∈ l := (sortK_perm R κ l hκ).mem_iff
theorem sortK_pairwise (R : ℕ) (κ : ℕ → ℕ) (l : List ℕ) (r : ℕ → ℕ → Prop) (hl : l.Pairwise r) :
    (sortK R κ l).Pairwise (fun a b => κ a < κ b ∨ (κ a = κ b ∧ r a b)) := by
  unfold sortK
  rw [List.pairwise_flatMap]
  constructor
  · intro k _
    refine (hl.filter _).imp_of_mem ?_
    intro a b ha hb hab
    rw [List.mem_filter] at ha hb
    simp only [decide_eq_true_eq] at ha hb
    exact Or.inr ⟨ha.2.trans hb.2.symm, hab⟩
  · refine List.pairwise_lt_range.imp ?_
    intro k1 k2 hk a ha b hb
    rw [List.mem_filter] at ha hb
    simp only [decide_eq_true_eq] at ha hb
    left; rw [ha.2, hb.2]; exact hk
theorem cntK_sum (R : ℕ) (κ : ℕ → ℕ) (l : List ℕ) (hκ : ∀ e ∈ l, κ e < R) :
    stK κ l R = l.length := by
  have := flatMap_range_len R (fun k => l.filter (fun e => κ e = k))
  rw [← sortK_length R κ l hκ]
  exact this.symm
theorem sortK_get (R : ℕ) (κ : ℕ → ℕ) (l : List ℕ) {k r : ℕ} (hk : k < R) (hr : r < cntK κ l k) :
    ∃ h, (sortK R κ l)[stK κ l k + r]'h = (l.filter (fun e => κ e = k))[r]'hr :=
  flatMap_range_get R (fun k => l.filter (fun e => κ e = k)) hk hr
theorem pos_block (R : ℕ) (κ : ℕ → ℕ) (l : List ℕ) (hκ : ∀ e ∈ l, κ e < R) {p : ℕ}
    (hp : p < l.length) : ∃ k < R, ∃ r < cntK κ l k, p = stK κ l k + r := by
  have hR : stK κ l R = l.length := cntK_sum R κ l hκ
  have hex : ∃ k, p < stK κ l k := ⟨R, by omega⟩
  classical
  let k1 := Nat.find hex
  have hk1 : p < stK κ l k1 := Nat.find_spec hex
  have hk1pos : k1 ≠ 0 := by
    intro h0; rw [h0] at hk1; simp [stK] at hk1
  obtain ⟨k, hk⟩ : ∃ k, k1 = k + 1 := ⟨k1 - 1, by omega⟩
  have hkle : stK κ l k ≤ p := by
    have := Nat.find_min hex (show k < k1 by omega); omega
  have hkR : k < R := by
    by_contra hc
    have := stK_mono κ l (show R ≤ k by omega); omega
  rw [hk, stK_succ] at hk1
  exact ⟨k, hkR, p - stK κ l k, by omega, by omega⟩
end ForgetAlt.FA.MIE
end



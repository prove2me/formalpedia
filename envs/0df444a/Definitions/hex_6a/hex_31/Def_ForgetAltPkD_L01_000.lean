-- Prove2me | Definitions.hex_6a.hex_31.Def_ForgetAltPkD_L01_000
-- name    : ForgetAltPkD_L01_000
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T10:29:07.682169+00:00
-- url     : https://prove2.me/theorems/6a31ca92-4eb8-5177-b99a-924d18ead807
-- title:
--   Forgetting Alternation packaged proof, part 01_000
-- statement:
--   Packaged Lean module bundle of the verified reduction from shortest augmenting paths to double paths (Izumi–Kitamura–Yamaguchi, *Forgetting Alternation and Blossoms*, Theorem 1.1): Light-language programs, their specifications and correctness proofs, the word-RAM emulator, and the glue to the word RAM `EndStatement`. This bundle is part `ForgetAltPkD_L01_000` of a dependency-ordered chain; it contains only definitions and proved lemmas (no `sorry`).
-- source:
--   Izumi–Kitamura–Yamaguchi, Forgetting Alternation and Blossoms, STOC 2027 submission #1676, Theorem 1.1 (pp. 3–4) and Section 3

import Definitions.hex_3d.hex_43.Def_ForgetAltPkA_L01_000
import Definitions.hex_2c.hex_e8.Def_ForgetAltPkA_L01_004
set_option autoImplicit false
section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace ForgetAlt.FA.CDR
open Light ECL ForgetAlt BergeMatching.Core
def mcE : Expr → ℕ
  | .const n => n
  | .var _ => 0
  | .op _ a b => max (mcE a) (mcE b)
  | .load a => mcE a
theorem cle_of_mc {B : ℤ} (hB : 2048 ≤ B) : ∀ e : Expr, mcE e ≤ 2048 → e.eclCLe B
  | .const n, h => by simp only [mcE] at h; simp only [Expr.eclCLe]; omega
  | .var _, _ => trivial
  | .op _ a b, h => by
      simp only [mcE] at h
      exact ⟨cle_of_mc hB a (by omega), cle_of_mc hB b (by omega)⟩
  | .load a, h => by simp only [mcE] at h; exact cle_of_mc hB a h
def okE (e : Expr) : Bool := e.faOK && decide (mcE e ≤ 2048)
theorem safeE {c : Ctx} {σ : State} (hPB : PB c.B σ) {e : Expr} (h : okE e = true) :
    e.Safe c.lim σ := by
  simp only [okE, Bool.and_eq_true, decide_eq_true_eq] at h
  exact Expr.safe hPB c.hl e h.1 (cle_of_mc c.B_ge e h.2)
def okC : Cond → Bool
  | .lt a b => okE a && okE b
  | .eq a b => okE a && okE b
theorem safeC {c : Ctx} {σ : State} (hPB : PB c.B σ) {cd : Cond} (h : okC cd = true) :
    cd.Safe c.lim σ := by
  cases cd with
  | lt a b =>
    simp only [okC, Bool.and_eq_true] at h
    exact ⟨safeE hPB h.1, safeE hPB h.2⟩
  | eq a b =>
    simp only [okC, Bool.and_eq_true] at h
    exact ⟨safeE hPB h.1, safeE hPB h.2⟩
def Ok (c : Ctx) (σ : State) : Prop := PB c.B σ ∧ σ.mem 4 = (BASE c.m : ℤ)
theorem Ok.setl {c : Ctx} {σ : State} (h : Ok c σ) (x : ℕ) {v : ℤ} (h0 : 0 ≤ v) (h1 : v ≤ c.B) :
    Ok c ⟨Function.update σ.loc x v, σ.mem⟩ :=
  ⟨⟨locs_update h.1.1 x h0 h1, h.1.2⟩, h.2⟩
theorem Ok.setm {c : Ctx} {σ : State} (h : Ok c σ) {a : ℕ} (ha : a ≠ 4) {v : ℤ} (h0 : 0 ≤ v)
    (h1 : v ≤ c.B) : Ok c ⟨σ.loc, Function.update σ.mem a v⟩ :=
  ⟨⟨h.1.1, MB.store h.1.2 a h0 h1⟩, by
    show Function.update σ.mem a v 4 = _
    rw [Function.update_of_ne (Ne.symm ha)]; exact h.2⟩
theorem Ok.std {c : Ctx} {σ : State} (h : Ok c σ) : Std c σ.mem := ⟨h.1.2, h.2⟩
theorem Ok.of_std {c : Ctx} {σ : State} (hl : ∀ x, 0 ≤ σ.loc x ∧ σ.loc x ≤ c.B) (h : Std c σ.mem) :
    Ok c σ := ⟨⟨hl, h.1⟩, h.2⟩
theorem Ok.loc {c : Ctx} {σ : State} (h : Ok c σ) (x : ℕ) : 0 ≤ σ.loc x ∧ σ.loc x ≤ c.B := h.1.1 x
theorem Ok.mem {c : Ctx} {σ : State} (h : Ok c σ) (a : ℕ) : 0 ≤ σ.mem a ∧ σ.mem a ≤ c.B := h.1.2 a
theorem cell_ne4 {m r i : ℕ} : cell m r i ≠ 4 := by have := @cell_ge m r i; omega
theorem vrd {σ : State} {m : ℕ} (h4 : σ.mem 4 = (BASE m : ℤ)) (r : ℕ) {e : Expr} {i : ℕ}
    (hi : e.val σ = i) : (rdE r e).val σ = ar m σ.mem r i := val_rdE h4 r e i hi
def AD (t e : Expr) : Expr := addE (addE (hdE 4) (addE (C 16) t)) (mulE (C 64) e)
theorem val_AD {σ : State} {m : ℕ} (h4 : σ.mem 4 = (BASE m : ℤ)) {t e : Expr} {j i : ℕ}
    (ht : t.val σ = j) (hi : e.val σ = i) : (AD t e).val σ = (cell m (16 + j) i : ℤ) := by
  simp only [AD, val_add, val_hdE, val_C, val_mul, h4, ht, hi, cell]; push_cast; ring
theorem vrdD {σ : State} {m : ℕ} (h4 : σ.mem 4 = (BASE m : ℤ)) {t e : Expr} {j i : ℕ}
    (ht : t.val σ = j) (hi : e.val σ = i) : (ldE (AD t e)).val σ = ar m σ.mem (16 + j) i := by
  simp only [ldE, Expr.val]; rw [val_AD h4 ht hi]; simp [ar]
section steps
variable {c : Ctx} {P : Program} {d : ℕ}
theorem X_set {σ : State} {x : ℕ} {e : Expr} (v : ℤ) {rest : Stmt} {T : ℕ} {Q : State → Prop}
    (hσ : Ok c σ) (h : okE e = true) (hc : e.cost + 1 ≤ 50) (hv : e.val σ = v) (h0 : 0 ≤ v)
    (h1 : v ≤ c.B) (hT : 50 ≤ T)
    (k : Ok c ⟨Function.update σ.loc x v, σ.mem⟩ →
      Ends c.lim P d rest ⟨Function.update σ.loc x v, σ.mem⟩ (T - 50) Q) :
    Ends c.lim P d (.seq (.set x e) rest) σ T Q := by
  refine Ends.seq' 50 (T - 50) (Ends.set' (safeE hσ.1 h) hc ?_) (by omega)
  rw [hv]; exact k (hσ.setl x h0 h1)
theorem X_set1 {σ : State} {x : ℕ} {e : Expr} (v : ℤ) {T : ℕ} {Q : State → Prop}
    (hσ : Ok c σ) (h : okE e = true) (hc : e.cost + 1 ≤ T) (hv : e.val σ = v) (h0 : 0 ≤ v)
    (h1 : v ≤ c.B) (k : Ok c ⟨Function.update σ.loc x v, σ.mem⟩ → Q ⟨Function.update σ.loc x v, σ.mem⟩) :
    Ends c.lim P d (.set x e) σ T Q :=
  Ends.set' (safeE hσ.1 h) hc (by rw [hv]; exact k (hσ.setl x h0 h1))
theorem X_store1 {σ : State} {a e : Expr} (addr : ℕ) (v : ℤ) {T : ℕ} {Q : State → Prop}
    (hσ : Ok c σ) (ha : okE a = true) (he : okE e = true) (hc : a.cost + e.cost + 1 ≤ T)
    (hav : a.val σ = addr) (hA : c.lim.Addr (addr : ℤ)) (h4 : addr ≠ 4)
    (hv : e.val σ = v) (h0 : 0 ≤ v) (h1 : v ≤ c.B)
    (k : Ok c ⟨σ.loc, Function.update σ.mem addr v⟩ → Q ⟨σ.loc, Function.update σ.mem addr v⟩) :
    Ends c.lim P d (.store a e) σ T Q := by
  refine Ends.store' (safeE hσ.1 ha) (safeE hσ.1 he) (by rw [hav]; exact hA) hc ?_
  rw [hav, hv, Int.toNat_natCast]; exact k (hσ.setm h4 h0 h1)
theorem X_store {σ : State} {a e : Expr} (addr : ℕ) (v : ℤ) {rest : Stmt} {T : ℕ} {Q : State → Prop}
    (hσ : Ok c σ) (ha : okE a = true) (he : okE e = true) (hc : a.cost + e.cost + 1 ≤ 50)
    (hav : a.val σ = addr) (hA : c.lim.Addr (addr : ℤ)) (h4 : addr ≠ 4)
    (hv : e.val σ = v) (h0 : 0 ≤ v) (h1 : v ≤ c.B) (hT : 50 ≤ T)
    (k : Ok c ⟨σ.loc, Function.update σ.mem addr v⟩ →
      Ends c.lim P d rest ⟨σ.loc, Function.update σ.mem addr v⟩ (T - 50) Q) :
    Ends c.lim P d (.seq (.store a e) rest) σ T Q :=
  Ends.seq' 50 (T - 50) (X_store1 addr v hσ ha he hc hav hA h4 hv h0 h1 k) (by omega)
theorem X_wr {σ : State} {r : ℕ} {ie e : Expr} (i : ℕ) (v : ℤ) {rest : Stmt} {T : ℕ}
    {Q : State → Prop} (hr : r < 64)
    (hσ : Ok c σ) (ha : okE (A r ie) = true) (he : okE e = true)
    (hc : (A r ie).cost + e.cost + 1 ≤ 50) (hi : ie.val σ = i) (hiB : (i : ℤ) ≤ c.B)
    (hv : e.val σ = v) (h0 : 0 ≤ v) (h1 : v ≤ c.B) (hT : 50 ≤ T)
    (k : Ok c ⟨σ.loc, Function.update σ.mem (cell c.m r i) v⟩ →
      Ends c.lim P d rest ⟨σ.loc, Function.update σ.mem (cell c.m r i) v⟩ (T - 50) Q) :
    Ends c.lim P d (.seq (wr r ie e) rest) σ T Q :=
  X_store (cell c.m r i) v hσ ha he hc (val_A hσ.2 r ie i hi) (c.addr hr hiB) cell_ne4 hv h0 h1 hT k
theorem X_wr1 {σ : State} {r : ℕ} {ie e : Expr} (i : ℕ) (v : ℤ) {T : ℕ}
    {Q : State → Prop} (hr : r < 64)
    (hσ : Ok c σ) (ha : okE (A r ie) = true) (he : okE e = true)
    (hc : (A r ie).cost + e.cost + 1 ≤ T) (hi : ie.val σ = i) (hiB : (i : ℤ) ≤ c.B)
    (hv : e.val σ = v) (h0 : 0 ≤ v) (h1 : v ≤ c.B)
    (k : Ok c ⟨σ.loc, Function.update σ.mem (cell c.m r i) v⟩ →
      Q ⟨σ.loc, Function.update σ.mem (cell c.m r i) v⟩) :
    Ends c.lim P d (wr r ie e) σ T Q :=
  X_store1 (cell c.m r i) v hσ ha he hc (val_A hσ.2 r ie i hi) (c.addr hr hiB) cell_ne4 hv h0 h1 k
theorem X_wrD {σ : State} {t ie e : Expr} (j i : ℕ) (v : ℤ) {rest : Stmt} {T : ℕ}
    {Q : State → Prop} (hj : j ≤ 1)
    (hσ : Ok c σ) (ha : okE (AD t ie) = true) (he : okE e = true)
    (hc : (AD t ie).cost + e.cost + 1 ≤ 50) (ht : t.val σ = j) (hi : ie.val σ = i)
    (hiB : (i : ℤ) ≤ c.B)
    (hv : e.val σ = v) (h0 : 0 ≤ v) (h1 : v ≤ c.B) (hT : 50 ≤ T)
    (k : Ok c ⟨σ.loc, Function.update σ.mem (cell c.m (16 + j) i) v⟩ →
      Ends c.lim P d rest ⟨σ.loc, Function.update σ.mem (cell c.m (16 + j) i) v⟩ (T - 50) Q) :
    Ends c.lim P d (.seq (.store (AD t ie) e) rest) σ T Q :=
  X_store _ v hσ ha he hc (val_AD hσ.2 ht hi) (c.addr (by omega) hiB) cell_ne4 hv h0 h1 hT k
theorem X_sth {σ : State} {h : ℕ} {e : Expr} (v : ℤ) {rest : Stmt} {T : ℕ} {Q : State → Prop}
    (hh : h < 64) (h4 : h ≠ 4) (hσ : Ok c σ) (he : okE e = true) (hc : 1 + e.cost + 1 ≤ 50)
    (hv : e.val σ = v) (h0 : 0 ≤ v) (h1 : v ≤ c.B) (hT : 50 ≤ T)
    (k : Ok c ⟨σ.loc, Function.update σ.mem h v⟩ →
      Ends c.lim P d rest ⟨σ.loc, Function.update σ.mem h v⟩ (T - 50) Q) :
    Ends c.lim P d (.seq (.store (C h) e) rest) σ T Q := by
  refine X_store h v hσ (by simp only [okE, mcE, C, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨rfl, by omega⟩) he (by simpa [C, Expr.cost] using hc)
    rfl (c.addr_lt (by have := c.B_ge; push_cast; omega)) h4 hv h0 h1 hT k
theorem X_sth1 {σ : State} {h : ℕ} {e : Expr} (v : ℤ) {T : ℕ} {Q : State → Prop}
    (hh : h < 64) (h4 : h ≠ 4) (hσ : Ok c σ) (he : okE e = true) (hc : 1 + e.cost + 1 ≤ T)
    (hv : e.val σ = v) (h0 : 0 ≤ v) (h1 : v ≤ c.B)
    (k : Ok c ⟨σ.loc, Function.update σ.mem h v⟩ → Q ⟨σ.loc, Function.update σ.mem h v⟩) :
    Ends c.lim P d (.store (C h) e) σ T Q :=
  X_store1 h v hσ (by simp only [okE, mcE, C, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨rfl, by omega⟩) he (by simpa [C, Expr.cost] using hc)
    rfl (c.addr_lt (by have := c.B_ge; push_cast; omega)) h4 hv h0 h1 k
theorem X_ite {σ : State} {cd : Cond} {s₁ s₂ : Stmt} {T : ℕ} {Q : State → Prop}
    (hσ : Ok c σ) (h : okC cd = true) (hc : cd.cost + 1 ≤ 50) (hT : 50 ≤ T)
    (h₁ : cd.Holds σ → Ends c.lim P d s₁ σ (T - 50) Q)
    (h₂ : ¬ cd.Holds σ → Ends c.lim P d s₂ σ (T - 50) Q) :
    Ends c.lim P d (.ite cd s₁ s₂) σ T Q :=
  Ends.ite' (T - 50) (safeC hσ.1 h) h₁ h₂ (by omega)
theorem X_iteS {σ : State} {cd : Cond} {s₁ s₂ rest : Stmt} {T : ℕ} {Q : State → Prop}
    (hσ : Ok c σ) (h : okC cd = true) (hc : cd.cost + 1 ≤ 50) (hT : 150 ≤ T)
    (h₁ : cd.Holds σ → Ends c.lim P d s₁ σ 50 (fun σ' => Ends c.lim P d rest σ' (T - 150) Q))
    (h₂ : ¬ cd.Holds σ → Ends c.lim P d s₂ σ 50 (fun σ' => Ends c.lim P d rest σ' (T - 150) Q)) :
    Ends c.lim P d (.seq (.ite cd s₁ s₂) rest) σ T Q :=
  Ends.seq' 100 (T - 150 + 50) (Ends.ite' 50 (safeC hσ.1 h)
    (fun hh => Ends.mono' (h₁ hh) le_rfl (fun σ' h' => Ends.mono' h' (by omega) (fun _ h => h)))
    (fun hh => Ends.mono' (h₂ hh) le_rfl (fun σ' h' => Ends.mono' h' (by omega) (fun _ h => h)))
    (by omega)) (by omega)
theorem X_skip {σ : State} {T : ℕ} {Q : State → Prop} (hQ : Q σ) : Ends c.lim P d .skip σ T Q :=
  Ends.skip' hQ
theorem X_seq {σ : State} {s₁ s₂ : Stmt} {T : ℕ} {Q : State → Prop} (T₁ : ℕ) (hT : T₁ ≤ T)
    (h : Ends c.lim P d s₁ σ T₁ fun σ' => Ends c.lim P d s₂ σ' (T - T₁) Q) :
    Ends c.lim P d (.seq s₁ s₂) σ T Q :=
  Ends.seq' T₁ (T - T₁) h (by omega)
end steps
theorem whileP {lim : Limits} {P : Program} {d : ℕ} {cd : Cond} {s : Stmt} {Q : State → Prop}
    (J : ℕ → State → Prop)
    (hs : ∀ φ σ, J φ σ → cd.Safe lim σ ∧
      (cd.Holds σ → ∃ t, Ends lim P d s σ t
        (fun σ' => ∃ φ', J φ' σ' ∧ φ' + t + cd.cost + 1 ≤ φ)) ∧
      (¬ cd.Holds σ → Q σ)) :
    ∀ φ σ, J φ σ → Ends lim P d (.while cd s) σ (φ + cd.cost + 1) Q := by
  intro φ
  induction φ using Nat.strong_induction_on with
  | _ φ ih =>
    intro σ hJ
    obtain ⟨hsafe, hstep, hstop⟩ := hs φ σ hJ
    by_cases hc : cd.Holds σ
    · obtain ⟨t, σ', k1, he1, hk1, φ', hJ', hle⟩ := hstep hc
      obtain ⟨σ'', k2, he2, hk2, hq⟩ := ih φ' (by omega) σ' hJ'
      exact ⟨σ'', _, Exec.whileTrue hsafe hc he1 he2, by simp only [Cond.cost] at *; omega, hq⟩
    · exact ⟨σ, _, Exec.whileFalse hsafe hc, by omega, hstop hc⟩
theorem arf_ne {m r r' i : ℕ} (hr : r < 64) (hr' : r' < 64) (hne : r ≠ r') (μ : ℕ → ℤ) (v : ℤ) :
    ar m (Function.update μ (cell m r i) v) r' = ar m μ r' := by
  funext j; exact ar_update_ne hr hr' _ _ (Or.inl (Ne.symm hne))
theorem arf_same {m r i : ℕ} (hr : r < 64) (μ : ℕ → ℤ) (v : ℤ) :
    ar m (Function.update μ (cell m r i) v) r = Function.update (ar m μ r) i v := by
  funext j
  by_cases hj : j = i
  · subst hj; simp [ar_update_same]
  · rw [Function.update_of_ne hj]; exact ar_update_ne hr hr _ _ (Or.inr hj)
theorem arf_hdr {m r a : ℕ} (ha : a < 200) (μ : ℕ → ℤ) (v : ℤ) :
    ar m (Function.update μ a v) r = ar m μ r := by
  funext j; exact ar_update_hdr (by omega) _ _
theorem hdr_cell {m r i a : ℕ} (ha : a < 200) (μ : ℕ → ℤ) (v : ℤ) :
    Function.update μ (cell m r i) v a = μ a := by
  rw [Function.update_of_ne]; have := @cell_ge m r i; omega
theorem Same.arr {c : Ctx} {hs rs : List ℕ} {μ μ' : ℕ → ℤ}
    (h : Same c hs rs (fun _ => False) μ μ') (hhs : ∀ a ∈ hs, a < 200) (hrs : ∀ r ∈ rs, r < 64)
    {r : ℕ} (hr : r < 64) (hrn : r ∉ rs) (i : ℕ) : ar c.m μ' r i = ar c.m μ r i := by
  apply h
  · intro hm; have := hhs _ hm; have := @cell_ge c.m r i; omega
  · intro r' hr' i' he
    have := cell_inj hr (hrs r' hr') he
    exact hrn (this.1 ▸ hr')
  · exact id
theorem Same.hdr {c : Ctx} {hs rs : List ℕ} {μ μ' : ℕ → ℤ}
    (h : Same c hs rs (fun _ => False) μ μ') {a : ℕ} (ha : a ∉ hs) (ha2 : a < 200) :
    μ' a = μ a := by
  apply h a ha
  · intro r _ i he; have := @cell_ge c.m r i; omega
  · exact id
end ForgetAlt.FA.CDR
end
section
set_option autoImplicit false
namespace ForgetAlt.FA.CDR
open Light ECL ForgetAlt
def MP1E : Expr := addE (mulE (C 2) (hdE 6)) (C 3)
def findB : Stmt :=
  .seq (.while (.lt (C 0) (rdE 20 (V 1))) (.set 1 (subE (rdE 20 (V 1)) (C 1)))) (.set 0 (V 1))
def pushB : Stmt :=
  .seq (.set 6 (hdE 20)) (.seq (wr 24 (V 6) (V 1)) (.seq (wr 25 (V 6) (V 2))
  (.seq (wr 26 (V 6) (V 3)) (.seq (wr 27 (V 6) (V 4)) (.seq (wr 28 (V 6) (rdE 23 (V 5)))
  (.seq (wr 23 (V 5) (addE (V 6) (C 1))) (.store (C 20) (addE (V 6) (C 1)))))))))
def pushDisc : Stmt := .call 23 [C 0, C 0, V 7, V 1, addE (V 3) (C 1), V 8] 9
def pushEdge : Stmt := .seq (.call 23 [C 0, C 1, V 1, V 7, C 0, V 8] 9) (wr 29 (V 4) (C 1))
def qD : Expr := addE (mulE (C 2) (V 3)) (C 2)
def qE : Expr := addE (V 3) (V 9)
def handleR : Stmt :=
  .ite (.eq (rdE 8 (V 4)) (V 2))
    (.ite (.eq (rdE 19 (V 7)) (C 0))
      (.ite (.lt qD MP1E)
        (.ite (.lt qD (hdE 21)) (.seq (.set 8 (hdE 21)) pushDisc) (.seq (.set 8 qD) pushDisc))
        .skip)
      (.seq (.set 9 (ldE (AD (V 2) (V 7))))
        (.ite (.eq (V 9) (C 0)) .skip
        (.ite (.eq (rdE 18 (V 1)) (V 7)) .skip
        (.ite (.eq (rdE 18 (V 7)) (V 1)) .skip
        (.ite (.eq (rdE 29 (V 4)) (C 0))
          (.ite (.lt qE MP1E)
            (.ite (.lt qE (hdE 21)) (.seq (.set 8 (hdE 21)) pushEdge) (.seq (.set 8 qE) pushEdge))
            .skip)
          .skip))))))
    .skip
def handleB : Stmt :=
  .seq (.set 5 (rdE 6 (V 4))) (.seq (.set 6 (rdE 7 (V 4)))
    (.ite (.eq (V 5) (V 1)) (.seq (.set 7 (V 6)) handleR) (.seq (.set 7 (V 5)) handleR)))
def notifyB : Stmt :=
  .seq (.set 4 (rdE 11 (V 1))) (.seq (.set 5 (rdE 10 (V 1)))
    (forL 6 (C 0) (V 5) (.seq (.set 7 (rdE 12 (addE (V 4) (V 6))))
      (.call 28 [C 0, V 1, V 2, V 3, V 7] 8))))
def mergeB : Stmt :=
  .seq (.set 4 (rdE 21 (V 1))) (.seq (.set 5 (rdE 21 (V 2)))
    (.ite (.lt (V 4) (V 5))
      (.seq (wr 20 (V 1) (addE (V 2) (C 1))) (.seq (wr 21 (V 2) (addE (V 4) (V 5))) (wr 22 (V 2) (V 3))))
      (.seq (wr 20 (V 2) (addE (V 1) (C 1))) (.seq (wr 21 (V 1) (addE (V 4) (V 5))) (wr 22 (V 1) (V 3))))))
def ABORT : Stmt := .store (C 22) (C 0)
def walkR : Stmt :=
  .seq (.set 6 (rdE 19 (V 4)))
    (.ite (.eq (V 6) (C 0)) ABORT
      (.seq (.set 7 (subE (V 6) (C 1)))
      (.seq (.set 8 (subE (C 1) (rdE 30 (V 7))))
      (.ite (.eq (ldE (AD (V 8) (V 4))) (C 0))
        (.seq (.call 22 [C 0, rdE 18 (V 4)] 9)
        (.seq (.set 10 (rdE 22 (V 9)))
          (.ite (.eq (V 10) (V 4)) ABORT
            (.ite (.lt (V 3) (V 7)) ABORT
              (.seq (.store (AD (V 8) (V 4)) (addE (subE (V 3) (V 7)) (C 1)))
              (.seq (.call 22 [C 0, V 4] 11)
              (.seq (.call 27 [C 0, V 11, V 9, V 10] 12)
              (.seq (.store (C 23) (V 10))
              (.seq (.store (C 24) (V 5))
                (.call 24 [C 0, V 4, V 8, subE (V 3) (V 7)] 12))))))))))
        ABORT))))
def walkXY : Stmt := .seq (.set 4 (V 1)) (.seq (.set 5 (V 2)) walkR)
def walkYX : Stmt := .seq (.set 4 (V 2)) (.seq (.set 5 (V 1)) walkR)
def walkB : Stmt :=
  .seq (.set 1 (hdE 23)) (.seq (.set 2 (hdE 24)) (.seq (.set 3 (hdE 25))
    (.ite (.eq (V 1) (V 2)) ABORT
      (.seq (.set 6 (rdE 19 (V 1))) (.seq (.set 7 (rdE 19 (V 2)))
        (.ite (.eq (V 6) (C 0)) walkXY
          (.ite (.eq (V 7) (C 0)) walkYX
            (.ite (.lt (V 6) (V 7)) walkYX walkXY))))))))
def discB : Stmt :=
  .seq (wr 19 (V 3) (addE (V 5) (C 1))) (.seq (wr 18 (V 3) (V 4)) (.seq (.set 6 (rdE 30 (V 5)))
    (.seq (.store (AD (V 6) (V 3)) (addE (V 5) (C 1))) (.call 24 [C 0, V 3, V 6, V 5] 7))))
def edgeB : Stmt :=
  .seq (.call 22 [C 0, V 3] 5) (.seq (.call 22 [C 0, V 4] 6)
    (.seq (.store (C 23) (rdE 22 (V 5))) (.seq (.store (C 24) (rdE 22 (V 6)))
    (.seq (.store (C 25) (hdE 21)) (.store (C 22) (C 1))))))
def popB : Stmt :=
  .seq (.set 1 (rdE 23 (hdE 21)))
    (.ite (.eq (V 1) (C 0)) (.store (C 21) (addE (hdE 21) (C 1)))
      (.seq (.set 2 (subE (V 1) (C 1)))
      (.seq (wr 23 (hdE 21) (rdE 28 (V 2)))
      (.seq (.set 3 (rdE 25 (V 2)))
      (.seq (.set 4 (rdE 26 (V 2)))
        (.ite (.eq (rdE 24 (V 2)) (C 0))
          (.seq (.set 5 (rdE 27 (V 2))) (.ite (.eq (rdE 19 (V 3)) (C 0)) discB .skip))
          edgeB))))))
def iterB : Stmt := .ite (.eq (hdE 22) (C 0)) popB walkB
def loopC : Cond := .lt (hdE 21) (addE MP1E (hdE 22))
def initB : Stmt :=
  .seq (forL 1 (C 0) (hdE 6) (.seq (wr 19 (V 1) (C 0)) (.seq (wr 16 (V 1) (C 0))
    (.seq (wr 17 (V 1) (C 0)) (.seq (wr 18 (V 1) (V 1)) (.seq (wr 20 (V 1) (C 0))
    (.seq (wr 21 (V 1) (C 1)) (wr 22 (V 1) (V 1)))))))))
  (.seq (forL 1 (C 0) MP1E (wr 23 (V 1) (C 0)))
  (.seq (forL 1 (C 0) (hdE 7) (wr 29 (V 1) (C 0)))
  (.seq (wr 30 (C 0) (C 0))
  (.seq (forL 1 (C 0) MP1E (wr 30 (addE (V 1) (C 1)) (subE (C 1) (rdE 30 (V 1)))))
  (.seq (wr 24 (C 0) (C 0)) (.seq (wr 25 (C 0) (mulE (C 2) (hdE 5)))
  (.seq (wr 26 (C 0) (mulE (C 2) (hdE 5))) (.seq (wr 27 (C 0) (C 0)) (.seq (wr 28 (C 0) (C 0))
  (.seq (wr 23 (C 0) (C 1))
  (.seq (.store (C 20) (C 1)) (.seq (.store (C 21) (C 0)) (.store (C 22) (C 0))))))))))))))
def mainB : Stmt := .seq (.call 21 [C 0] 1) (.while loopC iterB)
def bodies : List (ℕ × Stmt) :=
  [(20, mainB), (21, initB), (22, findB), (23, pushB), (24, notifyB), (27, mergeB), (28, handleB)]
end ForgetAlt.FA.CDR
end
section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace ForgetAlt.FA.CDR
open Light ECL ForgetAlt BergeMatching.Core
theorem extIdx_lt {N : ℕ} (v : ExtV (Fin N)) : extIdx v < 2 * N + 1 := by
  cases v with
  | f => simp [extIdx]
  | orig v => simp only [extIdx]; omega
  | aux u => simp only [extIdx]; omega
theorem extIdx_inj {N : ℕ} {v w : ExtV (Fin N)} (h : extIdx v = extIdx w) : v = w := by
  rcases v with _ | ⟨a, ha⟩ | ⟨a, ha⟩ <;> rcases w with _ | ⟨b, hb⟩ | ⟨b, hb⟩ <;>
    simp only [extIdx] at h
  all_goals first
    | rfl
    | (exfalso; omega)
    | (have hab : a = b := by omega
       subst hab; rfl)
theorem extIdx_eV {N i : ℕ} (hi : i < 2 * N + 1) : extIdx (eV N i) = i := by
  unfold eV extOfIdx
  rw [dif_pos hi]
  by_cases h1 : i < N
  · rw [dif_pos h1]; rfl
  · rw [dif_neg h1]
    by_cases h2 : i < 2 * N
    · rw [dif_pos h2]; simp only [extIdx]; omega
    · rw [dif_neg h2]; simp only [extIdx]; omega
theorem eV_extIdx {N : ℕ} (v : ExtV (Fin N)) : eV N (extIdx v) = v :=
  extIdx_inj (extIdx_eV (extIdx_lt v))
theorem eV_inj {N i j : ℕ} (hi : i < 2 * N + 1) (hj : j < 2 * N + 1) (h : eV N i = eV N j) :
    i = j := by
  rw [← extIdx_eV hi, ← extIdx_eV hj, h]
def pc : Parity → ℕ
  | .even => 0
  | .odd => 1
theorem pc_le (θ : Parity) : pc θ ≤ 1 := by cases θ <;> simp [pc]
theorem pc_inj {θ θ' : Parity} (h : pc θ = pc θ') : θ = θ' := by
  cases θ <;> cases θ' <;> simp_all [pc]
theorem parCode_pc (θ : Parity) : parCode θ = (pc θ : ℤ) := by cases θ <;> rfl
theorem pc_flip (θ : Parity) : pc θ.flip = 1 - pc θ := by cases θ <;> rfl
theorem enatCode_nonneg (d : ℕ∞) : 0 ≤ enatCode d := by
  unfold enatCode; split_ifs <;> positivity
theorem enatCode_eq_zero {d : ℕ∞} : enatCode d = 0 ↔ d = ⊤ := by
  unfold enatCode; split_ifs with h
  · simp [h]
  · simp only [h, iff_false]; omega
theorem enatCode_of_ne {d : ℕ∞} (h : d ≠ ⊤) : enatCode d = (d.toNat : ℤ) + 1 := by
  unfold enatCode; rw [if_neg h]
theorem enatCode_nat (k : ℕ) : enatCode (k : ℕ∞) = (k : ℤ) + 1 := by
  rw [enatCode_of_ne (by simp)]; simp
def lst (nx : ℕ → ℕ) (h : ℕ) : List ℕ :=
  if h0 : h = 0 then [] else
    (h - 1) :: (if hh : nx (h - 1) < h then lst nx (nx (h - 1)) else [])
termination_by h
theorem lst_zero (nx : ℕ → ℕ) : lst nx 0 = [] := by
  rw [lst.eq_1]; simp
theorem lst_succ (nx : ℕ → ℕ) (h : ℕ) (hh : nx h ≤ h) : lst nx (h + 1) = h :: lst nx (nx h) := by
  rw [lst.eq_1 nx (h + 1)]; simp only [Nat.add_one_ne_zero, ↓reduceDIte, Nat.add_sub_cancel, List.cons.injEq,
    true_and]
  rw [dif_pos (by omega)]
theorem lst_lt (nx : ℕ → ℕ) : ∀ h, ∀ e ∈ lst nx h, e < h := by
  intro h
  induction h using Nat.strong_induction_on with
  | _ h ih =>
    intro e he
    rw [lst.eq_1] at he
    split_ifs at he with h0 hh
    · simp at he
    · rcases List.mem_cons.mp he with rfl | he
      · omega
      · exact lt_trans (ih _ hh e he) hh
    · simp at he; omega
theorem lst_congr {nx nx' : ℕ → ℕ} : ∀ h, (∀ e < h, nx e = nx' e) → lst nx h = lst nx' h := by
  intro h
  induction h using Nat.strong_induction_on with
  | _ h ih =>
    intro hc
    rw [lst.eq_1 nx h, lst.eq_1 nx' h]
    split_ifs with h0 hh hh' hh'
    · rfl
    · rw [ih _ hh (fun e he => hc e (by omega)), hc (h - 1) (by omega)]
    · exfalso; have := hc (h - 1) (by omega); omega
    · exfalso; have := hc (h - 1) (by omega); omega
    · rfl
section rep
variable {n : ℕ} (x : AugInstance n)
abbrev NN : ℕ := 2 * n0 x + 1
abbrev mpv : ℕ := 4 * n0 x + 4
abbrev ev (i : ℕ) : ExtV (Fin (n0 x)) := eV (n0 x) i
def capC : ℕ := 1 + 4 * mE x
abbrev St := ACD.St (Fin (n0 x))
def nxOf (m : ℕ) (μ : ℕ → ℤ) : ℕ → ℕ := fun e => (ar m μ 28 e).toNat
def decE (m : ℕ) (μ : ℕ → ℤ) (e : ℕ) : ACD.Ent (Fin (n0 x)) :=
  if ar m μ 24 e = 0 then .disc (ev x (ar m μ 25 e).toNat) (ev x (ar m μ 26 e).toNat) (ar m μ 27 e).toNat
  else .edge (ev x (ar m μ 25 e).toNat) (ev x (ar m μ 26 e).toNat)
def bq (m : ℕ) (μ : ℕ → ℤ) (b : ℕ) : Multiset (ℕ × ACD.Ent (Fin (n0 x))) :=
  (((lst (nxOf m μ) (ar m μ 23 b).toNat).map (fun e => (b, decE x m μ e)) : List _) : Multiset _)
def Qof (m : ℕ) (μ : ℕ → ℤ) : Multiset (ℕ × ACD.Ent (Fin (n0 x))) :=
  ∑ b ∈ Finset.range (mpv x + 1), bq x m μ b
def insOf (m : ℕ) (μ : ℕ → ℤ) : Set (Sym2 (ExtV (Fin (n0 x)))) :=
  {z | ∃ e < mE x, xp x e ∧ ar m μ 29 e = 1 ∧ z = s(ev x (xu x e), ev x (xv x e))}
def cls (rt : ℕ → ℕ) (i : ℕ) : ℕ := ((Finset.range (NN x)).filter (fun j => rt j = rt i)).card
structure UFI (m : ℕ) (μ : ℕ → ℤ) (top : ExtV (Fin (n0 x)) → ExtV (Fin (n0 x)))
    (rt dp : ℕ → ℕ) : Prop where
  rt_lt : ∀ i < NN x, rt i < NN x
  rt_rt : ∀ i < NN x, rt (rt i) = rt i
  up0 : ∀ i < NN x, ar m μ 20 i = 0 ↔ rt i = i
  upp : ∀ i < NN x, ar m μ 20 i ≠ 0 → ∃ j < NN x, ar m μ 20 i = (j : ℤ) + 1 ∧ rt j = rt i ∧ dp i = dp j + 1
  dp0 : ∀ i < NN x, ar m μ 20 i = 0 → dp i = 0
  dpb : ∀ i < NN x, 2 ^ dp i ≤ cls x rt i
  sz : ∀ i < NN x, ar m μ 21 (rt i) = cls x rt i
  ctop : ∀ i < NN x, ar m μ 22 (rt i) = extIdx (top (ev x i))
  ctop_rt : ∀ i < NN x, rt (extIdx (top (ev x i))) = rt i
def WRep (μ : ℕ → ℤ) (s : St x) : Prop :=
  (μ 22 = 0 ∧ s.walk = none) ∨
  (μ 22 = 1 ∧ s.cur ≤ mpv x ∧ ∃ a b w : ℕ, a < NN x ∧ b < NN x ∧ w ≤ mpv x ∧
    s.walk = some (ev x a, ev x b, w) ∧ μ 23 = a ∧ μ 24 = b ∧ μ 25 = w ∧
    s.top (ev x a) = ev x a ∧ s.top (ev x b) = ev x b)
def EntOK (m : ℕ) (μ : ℕ → ℤ) (e : ℕ) : Prop :=
  ar m μ 28 e ≤ e ∧ (ar m μ 24 e = 0 ∨ ar m μ 24 e = 1) ∧ ar m μ 25 e < NN x ∧
    ar m μ 26 e < NN x ∧ ar m μ 27 e ≤ mpv x
def hsCD : List ℕ := [20, 21, 22, 23, 24, 25, 26, 27]
def rsCD : List ℕ := (List.range 16).map (· + 16)
structure Rep (c : Ctx) (μ0 μ : ℕ → ℤ) (s : St x) : Prop where
  st1 : St1 c x μ0
  same : Same c hsCD rsCD (fun _ => False) μ0 μ
  aa : ∀ i < NN x, ar c.m μ 19 i = enatCode (s.A (ev x i)) ∧ ar c.m μ 19 i ≤ mpv x + 1
  dd : ∀ θ, ∀ i < NN x, ar c.m μ (16 + pc θ) i = enatCode (s.D θ (ev x i)) ∧
    ar c.m μ (16 + pc θ) i ≤ mpv x + 1
  par : ∀ i < NN x, ar c.m μ 18 i = extIdx (s.par (ev x i))
  uf : ∃ rt dp, UFI x c.m μ s.top rt dp
  cur : μ 21 = s.cur
  curb : s.cur ≤ mpv x + 1
  cnt : ∃ k : ℕ, μ 20 = k ∧ k ≤ capC x ∧ (∀ b ≤ mpv x, ar c.m μ 23 b ≤ k) ∧
    ∀ e < k, EntOK x c.m μ e
  q : s.Q = Qof x c.m μ
  ins01 : ∀ e < mE x, ar c.m μ 29 e = 0 ∨ ar c.m μ 29 e = 1
  ins : s.ins = insOf x c.m μ
  pt : ∀ k ≤ mpv x + 1, ar c.m μ 30 k = pc (parityOf k)
end rep
end ForgetAlt.FA.CDR
end
section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace ForgetAlt.FA.CDR
open Light ECL ForgetAlt BergeMatching.Core
section uf
variable {n : ℕ} (x : AugInstance n)
theorem cls_le (rt : ℕ → ℕ) (i : ℕ) : cls x rt i ≤ NN x := by
  unfold cls
  exact (Finset.card_filter_le _ _).trans (by simp)
theorem cls_pos (rt : ℕ → ℕ) {i : ℕ} (hi : i < NN x) : 1 ≤ cls x rt i := by
  unfold cls
  exact Finset.card_pos.mpr ⟨i, by simp [hi]⟩
variable {x}
theorem UFI.dp_le {m : ℕ} {μ : ℕ → ℤ} {top : ExtV (Fin (n0 x)) → ExtV (Fin (n0 x))} {rt dp : ℕ → ℕ}
    (h : UFI x m μ top rt dp) {i : ℕ} (hi : i < NN x) : dp i ≤ Nat.log 2 (NN x) := by
  have := (h.dpb i hi).trans (cls_le x rt i)
  exact Nat.le_log_of_pow_le (by norm_num) this
theorem UFI.top_top {m : ℕ} {μ : ℕ → ℤ} {top : ExtV (Fin (n0 x)) → ExtV (Fin (n0 x))} {rt dp : ℕ → ℕ}
    (h : UFI x m μ top rt dp) (v : ExtV (Fin (n0 x))) : top (top v) = top v := by
  have hi := extIdx_lt v
  have ht := extIdx_lt (top v)
  have e1 := h.ctop _ hi
  have e2 := h.ctop _ ht
  have e3 := h.ctop_rt _ hi
  simp only [ev, eV_extIdx] at e1 e2 e3
  rw [e3, e1] at e2
  exact (extIdx_inj (by exact_mod_cast e2)).symm
theorem UFI.top_idx {m : ℕ} {μ : ℕ → ℤ} {top : ExtV (Fin (n0 x)) → ExtV (Fin (n0 x))} {rt dp : ℕ → ℕ}
    (h : UFI x m μ top rt dp) {i : ℕ} (hi : i < NN x) :
    top (ev x i) = ev x (ar m μ 22 (rt i)).toNat := by
  rw [h.ctop i hi]; simp [eV_extIdx]
theorem UFI.union {m : ℕ} {μ μ' : ℕ → ℤ} {top top' : ExtV (Fin (n0 x)) → ExtV (Fin (n0 x))}
    {rt dp : ℕ → ℕ} (h : UFI x m μ top rt dp) {r1 r2 p : ℕ} (hr1 : r1 < NN x) (hr2 : r2 < NN x)
    (h1 : rt r1 = r1) (h2 : rt r2 = r2) (hne : r1 ≠ r2) (hsz : cls x rt r1 ≤ cls x rt r2)
    (hpr : rt p = r1 ∨ rt p = r2)
    (hup : ∀ i, ar m μ' 20 i = if i = r1 then (r2 : ℤ) + 1 else ar m μ 20 i)
    (hsz' : ∀ i, ar m μ' 21 i = if i = r2 then ((cls x rt r1 + cls x rt r2 : ℕ) : ℤ) else ar m μ 21 i)
    (hct : ∀ i, ar m μ' 22 i = if i = r2 then (p : ℤ) else ar m μ 22 i)
    (htop : ∀ i < NN x, extIdx (top' (ev x i)) = if rt i = r1 ∨ rt i = r2 then p else extIdx (top (ev x i))) :
    UFI x m μ' top' (fun i => if rt i = r1 ∨ rt i = r2 then r2 else rt i)
      (fun i => if rt i = r1 then dp i + 1 else dp i) := by
  have hcls_m : ∀ i, (rt i = r1 ∨ rt i = r2) →
      cls x (fun i => if rt i = r1 ∨ rt i = r2 then r2 else rt i) i = cls x rt r1 + cls x rt r2 := by
    intro i hi
    unfold cls
    simp only [if_pos hi, h1, h2]
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hj, hj'⟩
        split_ifs at hj' with hc
        · rcases hc with hc | hc
          · exact Or.inl ⟨hj, hc⟩
          · exact Or.inr ⟨hj, hc⟩
        · exfalso; apply hc; right; exact hj'
      · rintro (⟨hj, hc⟩ | ⟨hj, hc⟩)
        · exact ⟨hj, by rw [if_pos (Or.inl hc)]⟩
        · exact ⟨hj, by rw [if_pos (Or.inr hc)]⟩
    · rw [Finset.disjoint_filter]; intro j _ h1' h2'; exact hne (h1'.symm.trans h2')
  have hcls_o : ∀ i, ¬ (rt i = r1 ∨ rt i = r2) →
      cls x (fun i => if rt i = r1 ∨ rt i = r2 then r2 else rt i) i = cls x rt i := by
    intro i hi
    unfold cls
    simp only [if_neg hi]
    congr 1; ext j; simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hj, hj'⟩
      split_ifs at hj' with hc
      · exfalso; apply hi; right; exact hj'.symm
      · exact ⟨hj, hj'⟩
    · rintro ⟨hj, hj'⟩
      refine ⟨hj, ?_⟩
      rw [if_neg (by rw [hj']; exact hi)]; exact hj'
  have hcr1 : cls x rt r1 = ((Finset.range (NN x)).filter (fun j => rt j = r1)).card := by
    unfold cls; rw [h1]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi; split_ifs
    · exact hr2
    · exact h.rt_lt i hi
  · intro i hi
    by_cases hc : rt i = r1 ∨ rt i = r2
    · simp only [if_pos hc, h2, or_true, if_true]
    · simp only [if_neg hc, h.rt_rt i hi]
  · intro i hi
    rw [hup i]
    by_cases hi1 : i = r1
    · subst hi1; rw [if_pos rfl, if_pos (Or.inl h1)]; constructor <;> intro h' <;> omega
    · rw [if_neg hi1, h.up0 i hi]
      by_cases hc : rt i = r1 ∨ rt i = r2
      · rw [if_pos hc]
        constructor
        · intro hii; rcases hc with hc | hc
          · exact absurd (hii.symm.trans hc) hi1
          · exact hc.symm.trans hii
        · intro hii; rw [← hii, h2]
      · rw [if_neg hc]
  · intro i hi hne0
    rw [hup i] at hne0 ⊢
    by_cases hi1 : i = r1
    · subst hi1
      refine ⟨r2, hr2, by simp, ?_, ?_⟩
      · simp [h1, h2]
      · have hd1 : dp i = 0 := h.dp0 _ hr1 ((h.up0 _ hr1).mpr h1)
        have hd2 : dp r2 = 0 := h.dp0 _ hr2 ((h.up0 _ hr2).mpr h2)
        simp only [h1, if_true, h2, if_neg (Ne.symm hne), hd1, hd2]
    · rw [if_neg hi1] at hne0 ⊢
      obtain ⟨j, hj, hj1, hj2, hj3⟩ := h.upp i hi hne0
      refine ⟨j, hj, hj1, by simp only [hj2], ?_⟩
      simp only [hj2]; split_ifs <;> omega
  · intro i hi h0
    rw [hup i] at h0
    by_cases hi1 : i = r1
    · subst hi1; simp at h0; omega
    · rw [if_neg hi1] at h0
      have hr := (h.up0 i hi).mp h0
      have hd := h.dp0 i hi h0
      rw [if_neg (by rw [hr]; exact hi1)]; exact hd
  · intro i hi
    by_cases hc : rt i = r1 ∨ rt i = r2
    · rw [hcls_m i hc]
      have hb := h.dpb i hi
      by_cases hc1 : rt i = r1
      · rw [if_pos hc1, pow_succ]
        have : cls x rt i = cls x rt r1 := by unfold cls; rw [hc1, h1]
        omega
      · rw [if_neg hc1]
        have hc2 : rt i = r2 := hc.resolve_left hc1
        have : cls x rt i = cls x rt r2 := by unfold cls; rw [hc2, h2]
        omega
    · rw [hcls_o i hc, if_neg (fun h' => hc (Or.inl h'))]; exact h.dpb i hi
  · intro i hi
    by_cases hc : rt i = r1 ∨ rt i = r2
    · simp only [if_pos hc]; rw [hsz' r2, if_pos rfl, hcls_m i hc]
    · simp only [if_neg hc]
      rw [hsz' (rt i), if_neg (fun h' => hc (Or.inr h')), hcls_o i hc]; exact h.sz i hi
  · intro i hi
    rw [htop i hi]
    by_cases hc : rt i = r1 ∨ rt i = r2
    · simp only [if_pos hc]; rw [hct r2, if_pos rfl]
    · simp only [if_neg hc]; rw [hct (rt i), if_neg (fun h' => hc (Or.inr h'))]; exact h.ctop i hi
  · intro i hi
    rw [htop i hi]
    by_cases hc : rt i = r1 ∨ rt i = r2
    · simp only [if_pos hc]; rw [if_pos hpr]
    · simp only [if_neg hc]; rw [h.ctop_rt i hi, if_neg hc]
end uf
section queue
variable {n : ℕ} (x : AugInstance n)
theorem sum_cons_at {α : Type} {S : Finset ℕ} {f g : ℕ → Multiset α} {b0 : ℕ} (a : α)
    (hb0 : b0 ∈ S) (h : ∀ b ∈ S, b ≠ b0 → g b = f b) (h0 : g b0 = a ::ₘ f b0) :
    ∑ b ∈ S, g b = a ::ₘ ∑ b ∈ S, f b := by
  rw [← Finset.add_sum_erase S g hb0, ← Finset.add_sum_erase S f hb0, h0,
    Finset.sum_congr rfl (fun b hb => h b (Finset.mem_of_mem_erase hb) (Finset.ne_of_mem_erase hb))]
  simp [Multiset.cons_add]
theorem bq_congr {m : ℕ} {μ μ' : ℕ → ℤ} {b t : ℕ} (hh : ar m μ' 23 b = ar m μ 23 b)
    (hle : (ar m μ 23 b).toNat ≤ t)
    (he : ∀ e < t, ∀ r, 24 ≤ r → r ≤ 28 → ar m μ' r e = ar m μ r e) :
    bq x m μ' b = bq x m μ b := by
  unfold bq
  rw [hh]
  have hl : lst (nxOf m μ') (ar m μ 23 b).toNat = lst (nxOf m μ) (ar m μ 23 b).toNat :=
    lst_congr _ (fun e he' => by simp only [nxOf, he e (by omega) 28 (by norm_num) le_rfl])
  rw [hl]
  congr 1
  apply List.map_congr_left
  intro e hem
  have := lst_lt _ _ e hem
  have hd : decE x m μ' e = decE x m μ e := by
    unfold decE
    rw [he e (by omega) 24 le_rfl (by norm_num), he e (by omega) 25 (by norm_num) (by norm_num),
      he e (by omega) 26 (by norm_num) (by norm_num), he e (by omega) 27 (by norm_num) (by norm_num)]
  rw [hd]
theorem Qof_push {m : ℕ} {μ μ' : ℕ → ℤ} {t bk : ℕ} (hbk : bk ≤ mpv x)
    (hheads : ∀ b ≤ mpv x, 0 ≤ ar m μ 23 b ∧ ar m μ 23 b ≤ t)
    (hh' : ∀ b, b ≠ bk → ar m μ' 23 b = ar m μ 23 b) (hbk' : ar m μ' 23 bk = (t : ℤ) + 1)
    (he : ∀ e < t, ∀ r, 24 ≤ r → r ≤ 28 → ar m μ' r e = ar m μ r e)
    (hnx : ar m μ' 28 t = ar m μ 23 bk) :
    Qof x m μ' = (bk, decE x m μ' t) ::ₘ Qof x m μ := by
  unfold Qof
  refine sum_cons_at _ (by simp; omega) (fun b hb hne => ?_) ?_
  · have hb' : b ≤ mpv x := by simp at hb; omega
    exact bq_congr x (hh' b hne) (by have := hheads b hb'; omega) he
  · unfold bq
    rw [hbk', show ((t : ℤ) + 1).toNat = t + 1 by omega]
    have h0 := hheads bk hbk
    rw [lst_succ _ _ (by simp only [nxOf]; rw [hnx]; omega)]
    simp only [List.map_cons, Multiset.cons_coe]
    congr 2
    have hl : lst (nxOf m μ') (nxOf m μ' t) = lst (nxOf m μ) (ar m μ 23 bk).toNat := by
      have : nxOf m μ' t = (ar m μ 23 bk).toNat := by simp only [nxOf, hnx]
      rw [this]
      exact lst_congr _ (fun e he' => by simp only [nxOf, he e (by omega) 28 (by norm_num) le_rfl])
    rw [hl]
    apply List.map_congr_left
    intro e hem
    have := lst_lt _ _ e hem
    have hd : decE x m μ' e = decE x m μ e := by
      unfold decE
      rw [he e (by omega) 24 le_rfl (by norm_num), he e (by omega) 25 (by norm_num) (by norm_num),
        he e (by omega) 26 (by norm_num) (by norm_num), he e (by omega) 27 (by norm_num) (by norm_num)]
    rw [hd]
theorem nxOf_upd23 {m cb : ℕ} {μ : ℕ → ℤ} {v : ℤ} :
    nxOf m (Function.update μ (cell m 23 cb) v) = nxOf m μ := by
  funext e; simp only [nxOf]; rw [ar_update_ne (by norm_num) (by norm_num) _ _ (Or.inl (by norm_num))]
theorem decE_upd23 {m cb : ℕ} {μ : ℕ → ℤ} {v : ℤ} :
    decE x m (Function.update μ (cell m 23 cb) v) = decE x m μ := by
  funext e; unfold decE
  simp only [ar_update_ne (by norm_num : 23 < 64) (by norm_num : 24 < 64) _ _ (Or.inl (by norm_num)),
    ar_update_ne (by norm_num : 23 < 64) (by norm_num : 25 < 64) _ _ (Or.inl (by norm_num)),
    ar_update_ne (by norm_num : 23 < 64) (by norm_num : 26 < 64) _ _ (Or.inl (by norm_num)),
    ar_update_ne (by norm_num : 23 < 64) (by norm_num : 27 < 64) _ _ (Or.inl (by norm_num))]
theorem Qof_pop {m : ℕ} {μ : ℕ → ℤ} {t cb : ℕ} (hcb : cb ≤ mpv x)
    (hh : ar m μ 23 cb = (t : ℤ) + 1) (hnx0 : 0 ≤ ar m μ 28 t) (hnx : ar m μ 28 t ≤ t) :
    Qof x m μ = (cb, decE x m μ t) ::ₘ Qof x m (Function.update μ (cell m 23 cb) (ar m μ 28 t)) := by
  unfold Qof
  symm
  refine (sum_cons_at _ (by simp; omega) (fun b hb hne => ?_) ?_).symm
  · unfold bq
    rw [ar_update_ne (by norm_num) (by norm_num) _ _ (Or.inr hne), nxOf_upd23, decE_upd23]
  · unfold bq
    rw [hh, show ((t : ℤ) + 1).toNat = t + 1 by omega, ar_update_same, nxOf_upd23, decE_upd23,
      lst_succ _ _ (by simp only [nxOf]; omega)]
    simp only [List.map_cons, Multiset.cons_coe, nxOf]
end queue
end ForgetAlt.FA.CDR
end
section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace ForgetAlt.FA.CDR
open Light ECL ForgetAlt BergeMatching.Core
section graph
variable {n : ℕ} (x : AugInstance n)
def lv (m : ℕ) (μ : ℕ → ℤ) (v : ℕ) : List ℕ :=
  (List.range (ar m μ 10 v).toNat).map (fun k => (ar m μ 12 ((ar m μ 11 v).toNat + k)).toNat)
def oth (e v : ℕ) : ℕ := if xu x e = v then xv x e else xu x e
variable {x}
theorem St1.h5 {c : Ctx} {μ : ℕ → ℤ} (h : St1 c x μ) : μ 5 = n0 x := h.2.2.2.1
theorem St1.h6 {c : Ctx} {μ : ℕ → ℤ} (h : St1 c x μ) : μ 6 = 2 * n0 x + 1 := h.2.2.2.2.1
theorem St1.h7 {c : Ctx} {μ : ℕ → ℤ} (h : St1 c x μ) : μ 7 = mE x := h.2.2.2.2.2.1
theorem St1.xa {c : Ctx} {μ : ℕ → ℤ} (h : St1 c x μ) {e : ℕ} (he : e < mE x) :
    ar c.m μ rXU e = xu x e ∧ ar c.m μ rXV e = xv x e ∧
    ar c.m μ rXM e = (if xm x e then 1 else 0) := by
  have := h.2.2.2.2.2.2.2.2.1 e he
  exact ⟨this.1, this.2.1, this.2.2.1⟩
theorem St1.csr {c : Ctx} {μ : ℕ → ℤ} (h : St1 c x μ) {i : ℕ} (hi : i < NN x) :
    0 ≤ ar c.m μ rSTART i ∧ 0 ≤ ar c.m μ rDEG i ∧
    ar c.m μ rSTART i + ar c.m μ rDEG i ≤ 2 * mE x ∧ (lv c.m μ i).Nodup ∧
    ∀ e, e ∈ lv c.m μ i ↔ (e < mE x ∧ xp x e ∧ (xu x e = i ∨ xv x e = i)) :=
  h.2.2.2.2.2.2.2.2.2 i hi
theorem lv_length {m : ℕ} {μ : ℕ → ℤ} {v : ℕ} : (lv m μ v).length = (ar m μ 10 v).toNat := by
  simp [lv]
theorem lv_get {m : ℕ} {μ : ℕ → ℤ} {v k : ℕ} (hk : k < (lv m μ v).length) :
    (lv m μ v)[k] = (ar m μ 12 ((ar m μ 11 v).toNat + k)).toNat := by
  simp [lv]
variable (hER : M_extRep) (hx : x.Valid)
include hER hx
theorem ext_adj {i j : ℕ} (hi : i < NN x) (hj : j < NN x) :
    (extGraph (G0 x) (M0 x)).Adj (ev x i) (ev x j) ↔
      ∃ e < mE x, xp x e ∧ ((xu x e = i ∧ xv x e = j) ∨ (xu x e = j ∧ xv x e = i)) :=
  (hER x hx).1 i j hi hj
theorem ext_slot {e : ℕ} (he : e < mE x) (hp : xp x e) :
    xu x e < NN x ∧ xv x e < NN x ∧ xu x e ≠ xv x e ∧
      (xm x e = true ↔ s(ev x (xu x e), ev x (xv x e)) ∈ extMatching (G0 x) (M0 x)) :=
  (hER x hx).2.1 e he hp
theorem ext_uniq {e e' : ℕ} (he : e < mE x) (he' : e' < mE x) (hp : xp x e) (hp' : xp x e')
    (h : s(xu x e, xv x e) = s(xu x e', xv x e')) : e = e' :=
  (hER x hx).2.2 e e' he he' hp hp' h
variable {c : Ctx} {μ : ℕ → ℤ} (h1 : St1 c x μ) {v : ℕ} (hv : v < NN x)
include h1 hv
theorem mem_lv {e : ℕ} : e ∈ lv c.m μ v ↔ (e < mE x ∧ xp x e ∧ (xu x e = v ∨ xv x e = v)) :=
  (St1.csr h1 hv).2.2.2.2 e
theorem oth_facts {e : ℕ} (he : e ∈ lv c.m μ v) :
    e < mE x ∧ xp x e ∧ oth x e v < NN x ∧ oth x e v ≠ v ∧
      s(xu x e, xv x e) = s(v, oth x e v) := by
  obtain ⟨he1, he2, he3⟩ := (mem_lv hER hx h1 hv).mp he
  obtain ⟨hu, hv', hne, -⟩ := ext_slot hER hx he1 he2
  refine ⟨he1, he2, ?_, ?_, ?_⟩
  · unfold oth; split_ifs <;> assumption
  · unfold oth; split_ifs with h
    · rw [← h]; exact Ne.symm hne
    · rcases he3 with h' | h'
      · exact absurd h' h
      · rw [← h']; exact hne
  · unfold oth; split_ifs with h
    · rw [h]
    · rcases he3 with h' | h'
      · exact absurd h' h
      · rw [h', Sym2.eq_swap]
theorem adj_oth {e : ℕ} (he : e ∈ lv c.m μ v) :
    (extGraph (G0 x) (M0 x)).Adj (ev x v) (ev x (oth x e v)) := by
  obtain ⟨he1, he2, hlt, -, hs⟩ := oth_facts hER hx h1 hv he
  refine (ext_adj hER hx hv hlt).mpr ⟨e, he1, he2, ?_⟩
  rcases Sym2.eq_iff.mp hs with ⟨a, b⟩ | ⟨a, b⟩
  · exact Or.inl ⟨a, b⟩
  · exact Or.inr ⟨a, b⟩
theorem sym_ev {e : ℕ} (he : e ∈ lv c.m μ v) :
    s(ev x (xu x e), ev x (xv x e)) = s(ev x v, ev x (oth x e v)) := by
  obtain ⟨-, -, -, -, hs⟩ := oth_facts hER hx h1 hv he
  rcases Sym2.eq_iff.mp hs with ⟨a, b⟩ | ⟨a, b⟩
  · rw [a, b]
  · rw [a, b, Sym2.eq_swap]
theorem rho_oth {e : ℕ} (he : e ∈ lv c.m μ v) :
    rho (G0 x) (M0 x) s(ev x v, ev x (oth x e v)) = if xm x e then .odd else .even := by
  obtain ⟨he1, he2, -⟩ := (mem_lv hER hx h1 hv).mp he
  have hm := (ext_slot hER hx he1 he2).2.2.2
  rw [sym_ev hER hx h1 hv he] at hm
  unfold rho
  by_cases hxm : xm x e = true
  · rw [if_pos (hm.mp hxm), if_pos hxm]
  · rw [if_neg (fun h' => hxm (hm.mpr h')), if_neg hxm]
theorem nbr_ex {y : ExtV (Fin (n0 x))} (hy : (extGraph (G0 x) (M0 x)).Adj (ev x v) y) :
    ∃ e ∈ lv c.m μ v, ev x (oth x e v) = y := by
  have hy' : (extGraph (G0 x) (M0 x)).Adj (ev x v) (ev x (extIdx y)) := by
    simpa [eV_extIdx] using hy
  obtain ⟨e, he, hp, hc⟩ := (ext_adj hER hx hv (extIdx_lt y)).mp hy'
  have hmem : e ∈ lv c.m μ v := (mem_lv hER hx h1 hv).mpr ⟨he, hp, by tauto⟩
  refine ⟨e, hmem, ?_⟩
  have : oth x e v = extIdx y := by
    unfold oth
    rcases hc with ⟨a, b⟩ | ⟨a, b⟩
    · rw [if_pos a, b]
    · have hne := (ext_slot hER hx he hp).2.2.1
      rw [if_neg (by rw [a]; intro h'; rw [h'] at a; exact hne (a.trans b.symm)), a]
  rw [this]; exact eV_extIdx y
theorem slot_uniq {e e' : ℕ} (he : e ∈ lv c.m μ v) (he' : e' < mE x) (hp' : xp x e')
    (h : s(ev x (xu x e'), ev x (xv x e')) = s(ev x v, ev x (oth x e v))) : e' = e := by
  obtain ⟨he1, he2, hlt, -, hs⟩ := oth_facts hER hx h1 hv he
  obtain ⟨hu', hv'', -⟩ := ext_slot hER hx he' hp'
  apply ext_uniq hER hx he' he1 hp' he2
  rw [hs]
  rcases Sym2.eq_iff.mp h with ⟨a, b⟩ | ⟨a, b⟩
  · rw [eV_inj hu' hv a, eV_inj hv'' hlt b]
  · rw [eV_inj hu' hlt a, eV_inj hv'' hv b, Sym2.eq_swap]
theorem oth_inj {e e' : ℕ} (he : e ∈ lv c.m μ v) (he' : e' ∈ lv c.m μ v)
    (h : ev x (oth x e v) = ev x (oth x e' v)) : e = e' := by
  obtain ⟨he1, he2, -⟩ := oth_facts hER hx h1 hv he
  refine slot_uniq hER hx h1 hv he' he1 he2 ?_
  rw [sym_ev hER hx h1 hv he, h]
theorem sum_nbrs {β : Type} (f : ExtV (Fin (n0 x)) → Multiset β)
    (hf : ∀ y, ¬ (extGraph (G0 x) (M0 x)).Adj (ev x v) y → f y = 0) :
    ∑ y : ExtV (Fin (n0 x)), f y = ((lv c.m μ v).map (fun e => f (ev x (oth x e v)))).sum := by
  classical
  have hnd := (St1.csr h1 hv).2.2.2.1
  rw [← List.sum_toFinset _ hnd]
  rw [← Finset.sum_image (g := fun e => ev x (oth x e v)) (f := f)]
  · symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro y _ hy
    apply hf
    intro hadj
    obtain ⟨e, he, rfl⟩ := nbr_ex hER hx h1 hv hadj
    exact hy (Finset.mem_image_of_mem _ (List.mem_toFinset.mpr he))
  · intro e he e' he' hee
    exact oth_inj hER hx h1 hv (List.mem_toFinset.mp he) (List.mem_toFinset.mp he') hee
end graph
end ForgetAlt.FA.CDR
end
section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace ForgetAlt.FA.CDR
open Light ECL ForgetAlt BergeMatching.Core
theorem ar_upd {m r r' i j : ℕ} (hr : r < 64) (hr' : r' < 64) (μ : ℕ → ℤ) (v : ℤ) :
    ar m (Function.update μ (cell m r i) v) r' j = if r' = r ∧ j = i then v else ar m μ r' j := by
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h; exact ar_update_same _ _
  · exact ar_update_ne hr hr' _ _ (by tauto)
theorem ar_hupd {m r j a : ℕ} (ha : a < 200) (μ : ℕ → ℤ) (v : ℤ) :
    ar m (Function.update μ a v) r j = ar m μ r j := ar_update_hdr (by omega) _ _
theorem Same.updA {c : Ctx} {μ0 μ : ℕ → ℤ} (h : Same c hsCD rsCD (fun _ => False) μ0 μ)
    {r : ℕ} (hr : r ∈ rsCD) (i : ℕ) (v : ℤ) :
    Same c hsCD rsCD (fun _ => False) μ0 (Function.update μ (cell c.m r i) v) :=
  h.trans (Same.store_arr hr μ v)
theorem Same.updH {c : Ctx} {μ0 μ : ℕ → ℤ} (h : Same c hsCD rsCD (fun _ => False) μ0 μ)
    {a : ℕ} (ha : a ∈ hsCD) (v : ℤ) :
    Same c hsCD rsCD (fun _ => False) μ0 (Function.update μ a v) :=
  h.trans (Same.store_hdr ha μ v)
theorem mem_rsCD {r : ℕ} (h1 : 16 ≤ r) (h2 : r < 32) : r ∈ rsCD := by
  simp only [rsCD, List.mem_map, List.mem_range]; exact ⟨r - 16, by omega, by omega⟩
section ops
variable {n : ℕ} {x : AugInstance n} {c : Ctx} {μ0 μ : ℕ → ℤ} {s : St x}
theorem UFI.congr {m : ℕ} {μ μ' : ℕ → ℤ} {top : ExtV (Fin (n0 x)) → ExtV (Fin (n0 x))} {rt dp : ℕ → ℕ}
    (h : UFI x m μ top rt dp) (h20 : ∀ i, ar m μ' 20 i = ar m μ 20 i)
    (h21 : ∀ i, ar m μ' 21 i = ar m μ 21 i) (h22 : ∀ i, ar m μ' 22 i = ar m μ 22 i) :
    UFI x m μ' top rt dp :=
  ⟨h.rt_lt, h.rt_rt, fun i hi => by rw [h20]; exact h.up0 i hi,
    fun i hi hne => by rw [h20] at hne ⊢; exact h.upp i hi hne,
    fun i hi h0 => by rw [h20] at h0; exact h.dp0 i hi h0, h.dpb,
    fun i hi => by rw [h21]; exact h.sz i hi, fun i hi => by rw [h22]; exact h.ctop i hi, h.ctop_rt⟩
theorem Rep.transfer {μ' : ℕ → ℤ} {s' : St x} (h : Rep x c μ0 μ s)
    (hsame : Same c hsCD rsCD (fun _ => False) μ0 μ')
    (haa : ∀ i < NN x, ar c.m μ' 19 i = enatCode (s'.A (ev x i)) ∧ ar c.m μ' 19 i ≤ mpv x + 1)
    (hdd : ∀ θ, ∀ i < NN x, ar c.m μ' (16 + pc θ) i = enatCode (s'.D θ (ev x i)) ∧
      ar c.m μ' (16 + pc θ) i ≤ mpv x + 1)
    (hpar : ∀ i < NN x, ar c.m μ' 18 i = extIdx (s'.par (ev x i)))
    (huf : ∃ rt dp, UFI x c.m μ' s'.top rt dp)
    (hcur : μ' 21 = s'.cur) (hcurb : s'.cur ≤ mpv x + 1)
    (hcnt : ∃ k : ℕ, μ' 20 = k ∧ k ≤ capC x ∧ (∀ b ≤ mpv x, ar c.m μ' 23 b ≤ k) ∧
      ∀ e < k, EntOK x c.m μ' e)
    (hq : s'.Q = Qof x c.m μ')
    (hins01 : ∀ e < mE x, ar c.m μ' 29 e = 0 ∨ ar c.m μ' 29 e = 1)
    (hins : s'.ins = insOf x c.m μ')
    (hpt : ∀ k ≤ mpv x + 1, ar c.m μ' 30 k = pc (parityOf k)) :
    Rep x c μ0 μ' s' :=
  ⟨h.st1, hsame, haa, hdd, hpar, huf, hcur, hcurb, hcnt, hq, hins01, hins, hpt⟩
def pushMem (m : ℕ) (μ : ℕ → ℤ) (t kind a b k bk : ℕ) : ℕ → ℤ :=
  Function.update (Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update μ (cell m 24 t) kind) (cell m 25 t) a) (cell m 26 t) b)
    (cell m 27 t) k) (cell m 28 t) (ar m μ 23 bk)) (cell m 23 bk) ((t : ℤ) + 1)) 20 ((t : ℤ) + 1)
theorem ar_pushMem {m : ℕ} {μ : ℕ → ℤ} {t kind a b k bk r j : ℕ} (hr : r < 64) :
    ar m (pushMem m μ t kind a b k bk) r j =
      if r = 23 ∧ j = bk then (t : ℤ) + 1 else if r = 28 ∧ j = t then ar m μ 23 bk
      else if r = 27 ∧ j = t then (k : ℤ) else if r = 26 ∧ j = t then (b : ℤ)
      else if r = 25 ∧ j = t then (a : ℤ) else if r = 24 ∧ j = t then (kind : ℤ) else ar m μ r j := by
  simp only [pushMem, ar_hupd (show 20 < 200 by norm_num), ar_upd (by norm_num : 23 < 64) hr,
    ar_upd (by norm_num : 28 < 64) hr, ar_upd (by norm_num : 27 < 64) hr,
    ar_upd (by norm_num : 26 < 64) hr, ar_upd (by norm_num : 25 < 64) hr,
    ar_upd (by norm_num : 24 < 64) hr]
theorem pushMem_hdr {m : ℕ} {μ : ℕ → ℤ} {t kind a b k bk h : ℕ} (hh : h < 200) (h20 : h ≠ 20) :
    pushMem m μ t kind a b k bk h = μ h := by
  simp only [pushMem]
  rw [Function.update_of_ne h20]
  simp only [hdr_cell hh]
def entOf (x : AugInstance n) (kind a b k : ℕ) : ACD.Ent (Fin (n0 x)) :=
  if kind = 0 then .disc (ev x a) (ev x b) k else .edge (ev x a) (ev x b)
theorem Rep.push (h : Rep x c μ0 μ s) {t kind a b k bk : ℕ} (ht : μ 20 = t) (htc : t < capC x)
    (hk : kind = 0 ∨ kind = 1) (ha : a < NN x) (hb : b < NN x) (hkk : k ≤ mpv x)
    (hbk : bk ≤ mpv x) (hstd : MB c.B μ) :
    Rep x c μ0 (pushMem c.m μ t kind a b k bk) { s with Q := (bk, entOf x kind a b k) ::ₘ s.Q } := by
  have hpm : ∀ r, r < 64 → r ≠ 23 → r < 24 ∨ 28 < r → ∀ j, ar c.m (pushMem c.m μ t kind a b k bk) r j = ar c.m μ r j := by
    intro r hr h23 hr2 j
    rw [ar_pushMem hr]
    simp only [show r ≠ 23 from h23, false_and, if_false]
    split_ifs <;> omega
  obtain ⟨k0, hk0, hk0c, hheads, hents⟩ := h.cnt
  have hkt : k0 = t := by rw [ht] at hk0; exact_mod_cast hk0.symm
  subst hkt
  refine h.transfer ?_ ?_ ?_ ?_ ?_ ?_ h.curb ?_ ?_ ?_ ?_ ?_
  · simp only [pushMem]
    refine Same.updH (Same.updA (Same.updA (Same.updA (Same.updA (Same.updA (Same.updA h.same
      (mem_rsCD (by norm_num) (by norm_num)) _ _) (mem_rsCD (by norm_num) (by norm_num)) _ _)
      (mem_rsCD (by norm_num) (by norm_num)) _ _) (mem_rsCD (by norm_num) (by norm_num)) _ _)
      (mem_rsCD (by norm_num) (by norm_num)) _ _) (mem_rsCD (by norm_num) (by norm_num)) _ _)
      (by simp [hsCD]) _
  · intro i hi; rw [hpm 19 (by norm_num) (by norm_num) (by norm_num)]; exact h.aa i hi
  · intro θ i hi
    rw [hpm _ (by have := pc_le θ; omega) (by have := pc_le θ; omega) (by have := pc_le θ; omega)]
    exact h.dd θ i hi
  · intro i hi; rw [hpm 18 (by norm_num) (by norm_num) (by norm_num)]; exact h.par i hi
  · obtain ⟨rt, dp, hu⟩ := h.uf
    exact ⟨rt, dp, hu.congr (hpm 20 (by norm_num) (by norm_num) (by norm_num))
      (hpm 21 (by norm_num) (by norm_num) (by norm_num)) (hpm 22 (by norm_num) (by norm_num) (by norm_num))⟩
  · rw [pushMem_hdr (by norm_num) (by norm_num)]; exact h.cur
  · refine ⟨k0 + 1, by simp [pushMem], by omega, fun b' hb' => ?_, fun e he => ?_⟩
    · rw [ar_pushMem (by norm_num)]
      have := hheads b' hb'
      split_ifs <;> push_cast <;> omega
    · unfold EntOK
      simp only [ar_pushMem (by norm_num : 28 < 64), ar_pushMem (by norm_num : 24 < 64),
        ar_pushMem (by norm_num : 25 < 64), ar_pushMem (by norm_num : 26 < 64),
        ar_pushMem (by norm_num : 27 < 64)]
      simp only [show (28 : ℕ) ≠ 23 by norm_num, show (24 : ℕ) ≠ 23 by norm_num,
        show (25 : ℕ) ≠ 23 by norm_num, show (26 : ℕ) ≠ 23 by norm_num,
        show (27 : ℕ) ≠ 23 by norm_num, false_and, if_false, true_and]
      by_cases het : e = k0
      · subst het
        simp only [if_true, show (24:ℕ) ≠ 28 by norm_num, show (25:ℕ) ≠ 28 by norm_num,
          show (26:ℕ) ≠ 28 by norm_num, show (27:ℕ) ≠ 28 by norm_num, false_and, if_false,
          show (24:ℕ) ≠ 27 by norm_num, show (25:ℕ) ≠ 27 by norm_num, show (26:ℕ) ≠ 27 by norm_num,
          show (24:ℕ) ≠ 26 by norm_num, show (25:ℕ) ≠ 26 by norm_num, show (24:ℕ) ≠ 25 by norm_num]
        have := hheads bk hbk
        refine ⟨this, ?_, by exact_mod_cast ha, by exact_mod_cast hb, by exact_mod_cast hkk⟩
        rcases hk with hk | hk <;> simp [hk]
      · simp only [het, and_false, if_false]
        exact hents e (by omega)
  · simp only
    rw [h.q, Qof_push x (μ' := pushMem c.m μ k0 kind a b k bk) hbk (fun b' hb' => ⟨(hstd _).1, hheads b' hb'⟩)
      (fun b' hb' => by rw [ar_pushMem (by norm_num)]; simp [hb'])
      (by rw [ar_pushMem (by norm_num)]; simp)
      (fun e he r hr1 hr2 => by
        rw [ar_pushMem (by omega)]
        have : e ≠ k0 := by omega
        simp only [this, and_false, if_false]
        split_ifs <;> first | rfl | omega)
      (by rw [ar_pushMem (by norm_num)]; simp)]
    congr 2
    unfold decE entOf
    simp only [ar_pushMem (by norm_num : 24 < 64), ar_pushMem (by norm_num : 25 < 64),
      ar_pushMem (by norm_num : 26 < 64), ar_pushMem (by norm_num : 27 < 64)]
    simp only [show (24 : ℕ) ≠ 23 by norm_num, show (25 : ℕ) ≠ 23 by norm_num,
      show (26 : ℕ) ≠ 23 by norm_num, show (27 : ℕ) ≠ 23 by norm_num,
      show (24:ℕ) ≠ 28 by norm_num, show (25:ℕ) ≠ 28 by norm_num,
      show (26:ℕ) ≠ 28 by norm_num, show (27:ℕ) ≠ 28 by norm_num,
      show (24:ℕ) ≠ 27 by norm_num, show (25:ℕ) ≠ 27 by norm_num, show (26:ℕ) ≠ 27 by norm_num,
      show (24:ℕ) ≠ 26 by norm_num, show (25:ℕ) ≠ 26 by norm_num, show (24:ℕ) ≠ 25 by norm_num,
      false_and, if_false, and_self, if_true, Int.toNat_natCast]
    rcases hk with hk | hk <;> simp [hk]
  · intro e he; rw [hpm 29 (by norm_num) (by norm_num) (by norm_num)]; exact h.ins01 e he
  · simp only; rw [h.ins]; unfold insOf
    simp only [hpm 29 (by norm_num) (by norm_num) (by norm_num)]
  · intro k' hk'; rw [hpm 30 (by norm_num) (by norm_num) (by norm_num)]; exact h.pt k' hk'
theorem ar_upd_ne' {m r r' i : ℕ} (hr : r < 64) (hr' : r' < 64) (hne : r' ≠ r) (μ : ℕ → ℤ) (v : ℤ)
    (j : ℕ) : ar m (Function.update μ (cell m r i) v) r' j = ar m μ r' j :=
  ar_update_ne hr hr' _ _ (Or.inl hne)
theorem Rep.pop (h : Rep x c μ0 μ s) {t cb : ℕ} (hcb : s.cur = cb) (hcm : cb ≤ mpv x)
    (hh : ar c.m μ 23 cb = (t : ℤ) + 1) (hstd : MB c.B μ) :
    (cb, decE x c.m μ t) ∈ s.Q ∧
    Rep x c μ0 (Function.update μ (cell c.m 23 cb) (ar c.m μ 28 t))
      { s with Q := s.Q.erase (cb, decE x c.m μ t) } := by
  obtain ⟨k0, hk0, hk0c, hheads, hents⟩ := h.cnt
  have htk : t < k0 := by have := hheads cb hcm; omega
  have hent := hents t htk
  have hQ := Qof_pop x hcm hh (hstd _).1 hent.1
  have hne : ∀ r, r < 64 → r ≠ 23 → ∀ j, ar c.m (Function.update μ (cell c.m 23 cb) (ar c.m μ 28 t)) r j = ar c.m μ r j :=
    fun r hr h23 j => ar_upd_ne' (by norm_num) hr h23 _ _ j
  refine ⟨by rw [h.q, hQ]; exact Multiset.mem_cons_self _ _, ?_⟩
  refine h.transfer (Same.updA h.same (mem_rsCD (by norm_num) (by norm_num)) _ _) ?_ ?_ ?_ ?_ ?_ h.curb ?_ ?_ ?_ ?_ ?_
  · intro i hi; rw [hne 19 (by norm_num) (by norm_num)]; exact h.aa i hi
  · intro θ i hi
    rw [hne _ (by have := pc_le θ; omega) (by have := pc_le θ; omega)]; exact h.dd θ i hi
  · intro i hi; rw [hne 18 (by norm_num) (by norm_num)]; exact h.par i hi
  · obtain ⟨rt, dp, hu⟩ := h.uf
    exact ⟨rt, dp, hu.congr (hne 20 (by norm_num) (by norm_num)) (hne 21 (by norm_num) (by norm_num))
      (hne 22 (by norm_num) (by norm_num))⟩
  · rw [hdr_cell (by norm_num)]; exact h.cur
  · refine ⟨k0, by rw [hdr_cell (by norm_num)]; exact hk0, hk0c, fun b hb => ?_, fun e he => ?_⟩
    · rw [ar_upd (by norm_num) (by norm_num)]
      split_ifs
      · have := hent.1; omega
      · exact hheads b hb
    · have := hents e he
      unfold EntOK at this ⊢
      simp only [hne 28 (by norm_num) (by norm_num), hne 24 (by norm_num) (by norm_num),
        hne 25 (by norm_num) (by norm_num), hne 26 (by norm_num) (by norm_num),
        hne 27 (by norm_num) (by norm_num)]
      exact this
  · simp only; rw [h.q, hQ, Multiset.erase_cons_head]
  · intro e he; rw [hne 29 (by norm_num) (by norm_num)]; exact h.ins01 e he
  · simp only; rw [h.ins]; unfold insOf; simp only [hne 29 (by norm_num) (by norm_num)]
  · intro k' hk'; rw [hne 30 (by norm_num) (by norm_num)]; exact h.pt k' hk'
theorem Rep.hdr (h : Rep x c μ0 μ s) {a : ℕ} (ha : 22 ≤ a) (ha' : a ≤ 25) (v : ℤ) :
    Rep x c μ0 (Function.update μ a v) s := by
  have hne : ∀ r j, ar c.m (Function.update μ a v) r j = ar c.m μ r j :=
    fun r j => ar_hupd (by omega) _ _
  obtain ⟨k0, hk0, hk0c, hheads, hents⟩ := h.cnt
  refine h.transfer (Same.updH h.same (by simp [hsCD]; omega) _) ?_ ?_ ?_ ?_ ?_ h.curb ?_ ?_ ?_ ?_ ?_
  · intro i hi; rw [hne]; exact h.aa i hi
  · intro θ i hi; rw [hne]; exact h.dd θ i hi
  · intro i hi; rw [hne]; exact h.par i hi
  · obtain ⟨rt, dp, hu⟩ := h.uf
    exact ⟨rt, dp, hu.congr (hne 20) (hne 21) (hne 22)⟩
  · rw [Function.update_of_ne (by omega)]; exact h.cur
  · refine ⟨k0, by rw [Function.update_of_ne (by omega)]; exact hk0, hk0c, fun b hb => ?_, fun e he => ?_⟩
    · rw [hne]; exact hheads b hb
    · have := hents e he; unfold EntOK at this ⊢; simp only [hne]; exact this
  · rw [h.q]; unfold Qof bq decE nxOf; simp only [hne]
  · intro e he; rw [hne]; exact h.ins01 e he
  · rw [h.ins]; unfold insOf; simp only [hne]
  · intro k' hk'; rw [hne]; exact h.pt k' hk'
theorem Rep.adv (h : Rep x c μ0 μ s) (hc : s.cur ≤ mpv x) :
    Rep x c μ0 (Function.update μ 21 ((s.cur : ℤ) + 1)) { s with cur := s.cur + 1 } := by
  have hne : ∀ r j, ar c.m (Function.update μ 21 ((s.cur : ℤ) + 1)) r j = ar c.m μ r j :=
    fun r j => ar_hupd (by omega) _ _
  obtain ⟨k0, hk0, hk0c, hheads, hents⟩ := h.cnt
  refine h.transfer (Same.updH h.same (by simp [hsCD]) _) ?_ ?_ ?_ ?_ ?_ (by simp only; omega) ?_ ?_ ?_ ?_ ?_
  · intro i hi; rw [hne]; exact h.aa i hi
  · intro θ i hi; rw [hne]; exact h.dd θ i hi
  · intro i hi; rw [hne]; exact h.par i hi
  · obtain ⟨rt, dp, hu⟩ := h.uf
    exact ⟨rt, dp, hu.congr (hne 20) (hne 21) (hne 22)⟩
  · simp
  · refine ⟨k0, by rw [Function.update_of_ne (by omega)]; exact hk0, hk0c, fun b hb => ?_, fun e he => ?_⟩
    · rw [hne]; exact hheads b hb
    · have := hents e he; unfold EntOK at this ⊢; simp only [hne]; exact this
  · simp only; rw [h.q]; unfold Qof bq decE nxOf; simp only [hne]
  · intro e he; rw [hne]; exact h.ins01 e he
  · simp only; rw [h.ins]; unfold insOf; simp only [hne]
  · intro k' hk'; rw [hne]; exact h.pt k' hk'
theorem Rep.setIns (h : Rep x c μ0 μ s) {e : ℕ} (he : e < mE x) (hp : xp x e) :
    Rep x c μ0 (Function.update μ (cell c.m 29 e) 1)
      { s with ins := s.ins ∪ {s(ev x (xu x e), ev x (xv x e))} } := by
  have hne : ∀ r, r < 64 → r ≠ 29 → ∀ j, ar c.m (Function.update μ (cell c.m 29 e) 1) r j = ar c.m μ r j :=
    fun r hr h29 j => ar_upd_ne' (by norm_num) hr h29 _ _ j
  obtain ⟨k0, hk0, hk0c, hheads, hents⟩ := h.cnt
  refine h.transfer (Same.updA h.same (mem_rsCD (by norm_num) (by norm_num)) _ _) ?_ ?_ ?_ ?_ ?_ h.curb ?_ ?_ ?_ ?_ ?_
  · intro i hi; rw [hne 19 (by norm_num) (by norm_num)]; exact h.aa i hi
  · intro θ i hi
    rw [hne _ (by have := pc_le θ; omega) (by have := pc_le θ; omega)]; exact h.dd θ i hi
  · intro i hi; rw [hne 18 (by norm_num) (by norm_num)]; exact h.par i hi
  · obtain ⟨rt, dp, hu⟩ := h.uf
    exact ⟨rt, dp, hu.congr (hne 20 (by norm_num) (by norm_num)) (hne 21 (by norm_num) (by norm_num))
      (hne 22 (by norm_num) (by norm_num))⟩
  · rw [hdr_cell (by norm_num)]; exact h.cur
  · refine ⟨k0, by rw [hdr_cell (by norm_num)]; exact hk0, hk0c, fun b hb => ?_, fun e' he' => ?_⟩
    · rw [hne 23 (by norm_num) (by norm_num)]; exact hheads b hb
    · have := hents e' he'
      unfold EntOK at this ⊢
      simp only [hne 28 (by norm_num) (by norm_num), hne 24 (by norm_num) (by norm_num),
        hne 25 (by norm_num) (by norm_num), hne 26 (by norm_num) (by norm_num),
        hne 27 (by norm_num) (by norm_num)]
      exact this
  · simp only; rw [h.q]; unfold Qof bq decE nxOf
    simp only [hne 28 (by norm_num) (by norm_num), hne 24 (by norm_num) (by norm_num),
        hne 25 (by norm_num) (by norm_num), hne 26 (by norm_num) (by norm_num),
        hne 27 (by norm_num) (by norm_num), hne 23 (by norm_num) (by norm_num)]
  · intro e' he'; rw [ar_upd (by norm_num) (by norm_num)]
    split_ifs
    · right; rfl
    · exact h.ins01 e' he'
  · simp only; rw [h.ins]; unfold insOf
    ext z
    simp only [Set.mem_union, Set.mem_setOf_eq, Set.mem_singleton_iff, ar_upd (by norm_num : 29 < 64) (by norm_num : 29 < 64)]
    constructor
    · rintro (⟨e', he', hp', h1, rfl⟩ | rfl)
      · by_cases hee : e' = e
        · subst hee; exact ⟨e', he', hp', by simp, rfl⟩
        · exact ⟨e', he', hp', by simp [hee, h1], rfl⟩
      · exact ⟨e, he, hp, by simp, rfl⟩
    · rintro ⟨e', he', hp', h1, rfl⟩
      by_cases hee : e' = e
      · subst hee; right; rfl
      · left; exact ⟨e', he', hp', by simpa [hee] using h1, rfl⟩
  · intro k' hk'; rw [hne 30 (by norm_num) (by norm_num)]; exact h.pt k' hk'
theorem Rep.setD (h : Rep x c μ0 μ s) {v d : ℕ} (θ : Parity) (hv : v < NN x) (hd : d ≤ mpv x) :
    Rep x c μ0 (Function.update μ (cell c.m (16 + pc θ) v) ((d : ℤ) + 1))
      { s with D := fun θ' u => if θ' = θ ∧ u = ev x v then (d : ℕ∞) else s.D θ' u } := by
  have hθ := pc_le θ
  have hne : ∀ r, r < 64 → r ≠ 16 + pc θ → ∀ j,
      ar c.m (Function.update μ (cell c.m (16 + pc θ) v) ((d : ℤ) + 1)) r j = ar c.m μ r j :=
    fun r hr h' j => ar_upd_ne' (by omega) hr h' _ _ j
  obtain ⟨k0, hk0, hk0c, hheads, hents⟩ := h.cnt
  refine h.transfer (Same.updA h.same (mem_rsCD (by omega) (by omega)) _ _) ?_ ?_ ?_ ?_ ?_ h.curb ?_ ?_ ?_ ?_ ?_
  · intro i hi; rw [hne 19 (by norm_num) (by omega)]; exact h.aa i hi
  · intro θ' i hi
    rw [ar_upd (by omega) (by have := pc_le θ'; omega)]
    by_cases hc : θ' = θ ∧ ev x i = ev x v
    · obtain ⟨rfl, hiv⟩ := hc
      have hiv' := eV_inj hi hv hiv
      subst hiv'
      rw [if_pos ⟨rfl, rfl⟩]; dsimp only; rw [if_pos ⟨rfl, rfl⟩, enatCode_nat]
      exact ⟨rfl, by have : (d : ℤ) ≤ mpv x := by exact_mod_cast hd
                     linarith⟩
    · simp only [if_neg hc]
      have : ¬ (16 + pc θ' = 16 + pc θ ∧ i = v) := by
        rintro ⟨h1', rfl⟩; exact hc ⟨pc_inj (by omega), rfl⟩
      simp only [if_neg this]
      exact h.dd θ' i hi
  · intro i hi; rw [hne 18 (by norm_num) (by omega)]; exact h.par i hi
  · obtain ⟨rt, dp, hu⟩ := h.uf
    exact ⟨rt, dp, hu.congr (hne 20 (by norm_num) (by omega)) (hne 21 (by norm_num) (by omega))
      (hne 22 (by norm_num) (by omega))⟩
  · rw [hdr_cell (by norm_num)]; exact h.cur
  · refine ⟨k0, by rw [hdr_cell (by norm_num)]; exact hk0, hk0c, fun b hb => ?_, fun e' he' => ?_⟩
    · rw [hne 23 (by norm_num) (by omega)]; exact hheads b hb
    · have := hents e' he'
      unfold EntOK at this ⊢
      simp only [hne 28 (by norm_num) (by omega), hne 24 (by norm_num) (by omega),
        hne 25 (by norm_num) (by omega), hne 26 (by norm_num) (by omega),
        hne 27 (by norm_num) (by omega)]
      exact this
  · simp only; rw [h.q]; unfold Qof bq decE nxOf
    simp only [hne 28 (by norm_num) (by omega), hne 24 (by norm_num) (by omega),
        hne 25 (by norm_num) (by omega), hne 26 (by norm_num) (by omega),
        hne 27 (by norm_num) (by omega), hne 23 (by norm_num) (by omega)]
  · intro e' he'; rw [hne 29 (by norm_num) (by omega)]; exact h.ins01 e' he'
  · simp only; rw [h.ins]; unfold insOf; simp only [hne 29 (by norm_num) (by omega)]
  · intro k' hk'; rw [hne 30 (by norm_num) (by omega)]; exact h.pt k' hk'
theorem Rep.setAP (h : Rep x c μ0 μ s) {v p k : ℕ} (hv : v < NN x) (hp : p < NN x)
    (hk : k ≤ mpv x) :
    Rep x c μ0 (Function.update (Function.update μ (cell c.m 19 v) ((k : ℤ) + 1)) (cell c.m 18 v) p)
      { s with A := Function.update s.A (ev x v) (k : ℕ∞),
               par := Function.update s.par (ev x v) (ev x p) } := by
  have hne : ∀ r, r < 64 → r ≠ 19 → r ≠ 18 → ∀ j,
      ar c.m (Function.update (Function.update μ (cell c.m 19 v) ((k : ℤ) + 1)) (cell c.m 18 v) p) r j
        = ar c.m μ r j :=
    fun r hr h1 h2 j => by rw [ar_upd_ne' (by norm_num) hr h2, ar_upd_ne' (by norm_num) hr h1]
  obtain ⟨k0, hk0, hk0c, hheads, hents⟩ := h.cnt
  refine h.transfer (Same.updA (Same.updA h.same (mem_rsCD (by norm_num) (by norm_num)) _ _)
    (mem_rsCD (by norm_num) (by norm_num)) _ _) ?_ ?_ ?_ ?_ ?_ h.curb ?_ ?_ ?_ ?_ ?_
  · intro i hi
    rw [ar_upd_ne' (by norm_num) (by norm_num) (by norm_num), ar_upd (by norm_num) (by norm_num)]
    by_cases hiv : i = v
    · subst hiv
      rw [if_pos ⟨rfl, rfl⟩]; dsimp only; rw [Function.update_self, enatCode_nat]
      exact ⟨rfl, by have : (k : ℤ) ≤ mpv x := by exact_mod_cast hk
                     linarith⟩
    · have : ev x i ≠ ev x v := fun h' => hiv (eV_inj hi hv h')
      simp only [hiv, and_false, if_false, Function.update_of_ne this]; exact h.aa i hi
  · intro θ i hi
    have := pc_le θ
    rw [hne _ (by omega) (by omega) (by omega)]; exact h.dd θ i hi
  · intro i hi
    rw [ar_upd (by norm_num) (by norm_num)]
    by_cases hiv : i = v
    · subst hiv; simp [extIdx_eV hp]
    · have : ev x i ≠ ev x v := fun h' => hiv (eV_inj hi hv h')
      simp only [hiv, and_false, if_false, Function.update_of_ne this]
      rw [ar_upd_ne' (by norm_num) (by norm_num) (by norm_num)]; exact h.par i hi
  · obtain ⟨rt, dp, hu⟩ := h.uf
    exact ⟨rt, dp, hu.congr (hne 20 (by norm_num) (by norm_num) (by norm_num))
      (hne 21 (by norm_num) (by norm_num) (by norm_num)) (hne 22 (by norm_num) (by norm_num) (by norm_num))⟩
  · rw [hdr_cell (by norm_num), hdr_cell (by norm_num)]; exact h.cur
  · refine ⟨k0, by rw [hdr_cell (by norm_num), hdr_cell (by norm_num)]; exact hk0, hk0c,
      fun b hb => ?_, fun e' he' => ?_⟩
    · rw [hne 23 (by norm_num) (by norm_num) (by norm_num)]; exact hheads b hb
    · have := hents e' he'
      unfold EntOK at this ⊢
      simp only [hne 28 (by norm_num) (by norm_num) (by norm_num), hne 24 (by norm_num) (by norm_num) (by norm_num),
        hne 25 (by norm_num) (by norm_num) (by norm_num), hne 26 (by norm_num) (by norm_num) (by norm_num),
        hne 27 (by norm_num) (by norm_num) (by norm_num)]
      exact this
  · simp only; rw [h.q]; unfold Qof bq decE nxOf
    simp only [hne 28 (by norm_num) (by norm_num) (by norm_num), hne 24 (by norm_num) (by norm_num) (by norm_num),
        hne 25 (by norm_num) (by norm_num) (by norm_num), hne 26 (by norm_num) (by norm_num) (by norm_num),
        hne 27 (by norm_num) (by norm_num) (by norm_num), hne 23 (by norm_num) (by norm_num) (by norm_num)]
  · intro e' he'; rw [hne 29 (by norm_num) (by norm_num) (by norm_num)]; exact h.ins01 e' he'
  · simp only; rw [h.ins]; unfold insOf; simp only [hne 29 (by norm_num) (by norm_num) (by norm_num)]
  · intro k' hk'; rw [hne 30 (by norm_num) (by norm_num) (by norm_num)]; exact h.pt k' hk'
theorem Rep.disc (h : Rep x c μ0 μ s) {v p k : ℕ} (hv : v < NN x) (hp : p < NN x)
    (hk : k ≤ mpv x) :
    Rep x c μ0 (Function.update (Function.update (Function.update μ (cell c.m 19 v) ((k : ℤ) + 1))
      (cell c.m 18 v) p) (cell c.m (16 + pc (parityOf k)) v) ((k : ℤ) + 1))
      (ACD.discover s (ev x v) (ev x p) k) :=
  (h.setAP hv hp hk).setD (parityOf k) hv hk
def mergeMem (m : ℕ) (μ : ℕ → ℤ) (r1 r2 p : ℕ) (sz : ℤ) : ℕ → ℤ :=
  Function.update (Function.update (Function.update μ (cell m 20 r1) ((r2 : ℤ) + 1))
    (cell m 21 r2) sz) (cell m 22 r2) p
theorem ar_mergeMem {m : ℕ} {μ : ℕ → ℤ} {r1 r2 p : ℕ} {sz : ℤ} {r j : ℕ} (hr : r < 64) :
    ar m (mergeMem m μ r1 r2 p sz) r j =
      if r = 22 ∧ j = r2 then (p : ℤ) else if r = 21 ∧ j = r2 then sz
      else if r = 20 ∧ j = r1 then (r2 : ℤ) + 1 else ar m μ r j := by
  simp only [mergeMem, ar_upd (by norm_num : 22 < 64) hr, ar_upd (by norm_num : 21 < 64) hr,
    ar_upd (by norm_num : 20 < 64) hr]
theorem Rep.union (h : Rep x c μ0 μ s) {xi p r1 r2 : ℕ} {sz : ℤ} (hxi : xi < NN x) (hp : p < NN x)
    (hxt : s.top (ev x xi) = ev x xi) (hpt : s.top (ev x p) = ev x p) (hne : xi ≠ p)
    (hroots : ∀ rt dp, UFI x c.m μ s.top rt dp →
      (rt xi = r1 ∧ rt p = r2 ∨ rt xi = r2 ∧ rt p = r1) ∧
      ar c.m μ 21 r1 ≤ ar c.m μ 21 r2 ∧ sz = ar c.m μ 21 r1 + ar c.m μ 21 r2) :
    Rep x c μ0 (mergeMem c.m μ r1 r2 p sz)
      { s with top := fun u => if s.top u = ev x xi then ev x p else s.top u } := by
  have hne' : ∀ r, r < 64 → r ≠ 20 → r ≠ 21 → r ≠ 22 → ∀ j,
      ar c.m (mergeMem c.m μ r1 r2 p sz) r j = ar c.m μ r j := by
    intro r hr h0 h1 h2 j; rw [ar_mergeMem hr]; simp [h0, h1, h2]
  obtain ⟨rt, dp, hu⟩ := h.uf
  obtain ⟨hrr, hsz, hszv⟩ := hroots rt dp hu
  have hrx : rt (rt xi) = rt xi := hu.rt_rt xi hxi
  have hrp : rt (rt p) = rt p := hu.rt_rt p hp
  have hcx : ar c.m μ 22 (rt xi) = xi := by rw [hu.ctop xi hxi, hxt, extIdx_eV hxi]
  have hcp : ar c.m μ 22 (rt p) = p := by rw [hu.ctop p hp, hpt, extIdx_eV hp]
  have hxp : rt xi ≠ rt p := by
    intro he; rw [he] at hcx; rw [hcx] at hcp; exact hne (by exact_mod_cast hcp)
  have key1 : ∀ i < NN x, (s.top (ev x i) = ev x xi ↔ rt i = rt xi) := by
    intro i hi
    constructor
    · intro he
      have := hu.ctop_rt i hi
      rw [he, extIdx_eV hxi] at this; exact this.symm
    · intro he; rw [hu.top_idx hi, he, hcx]; simp
  have key2 : ∀ i < NN x, rt i = rt p → s.top (ev x i) = ev x p := by
    intro i hi he; rw [hu.top_idx hi, he, hcp]; simp
  have htop : ∀ i < NN x, extIdx ((fun u => if s.top u = ev x xi then ev x p else s.top u) (ev x i)) =
      if rt i = r1 ∨ rt i = r2 then p else extIdx (s.top (ev x i)) := by
    intro i hi
    have hor : (rt i = r1 ∨ rt i = r2) ↔ (rt i = rt xi ∨ rt i = rt p) := by
      rcases hrr with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] <;> tauto
    dsimp only
    by_cases h1 : rt i = rt xi
    · rw [if_pos ((key1 i hi).mpr h1), if_pos (hor.mpr (Or.inl h1)), extIdx_eV hp]
    · rw [if_neg (fun h' => h1 ((key1 i hi).mp h'))]
      by_cases h2 : rt i = rt p
      · rw [if_pos (hor.mpr (Or.inr h2)), key2 i hi h2, extIdx_eV hp]
      · rw [if_neg (fun h' => by rcases hor.mp h' with h' | h' <;> contradiction)]
  have hr1 : r1 < NN x ∧ rt r1 = r1 := by
    rcases hrr with ⟨a, b⟩ | ⟨a, b⟩
    · rw [← a]; exact ⟨hu.rt_lt xi hxi, hrx⟩
    · rw [← b]; exact ⟨hu.rt_lt p hp, hrp⟩
  have hr2 : r2 < NN x ∧ rt r2 = r2 := by
    rcases hrr with ⟨a, b⟩ | ⟨a, b⟩
    · rw [← b]; exact ⟨hu.rt_lt p hp, hrp⟩
    · rw [← a]; exact ⟨hu.rt_lt xi hxi, hrx⟩
  have hr12 : r1 ≠ r2 := by
    rcases hrr with ⟨a, b⟩ | ⟨a, b⟩
    · rw [← a, ← b]; exact hxp
    · rw [← a, ← b]; exact Ne.symm hxp
  have hcls1 : ar c.m μ 21 r1 = cls x rt r1 := by
    have := hu.sz r1 hr1.1; rw [hr1.2] at this; exact this
  have hcls2 : ar c.m μ 21 r2 = cls x rt r2 := by
    have := hu.sz r2 hr2.1; rw [hr2.2] at this; exact this
  have hu' := hu.union (μ' := mergeMem c.m μ r1 r2 p sz) (top' := fun u => if s.top u = ev x xi then ev x p else s.top u)
    hr1.1 hr2.1 hr1.2 hr2.2 hr12 (by rw [hcls1, hcls2] at hsz; exact_mod_cast hsz)
    (by rcases hrr with ⟨a, b⟩ | ⟨a, b⟩
        · right; exact b
        · left; exact b)
    (fun i => by rw [ar_mergeMem (by norm_num)]; simp only [show (20:ℕ) ≠ 22 by norm_num,
      show (20:ℕ) ≠ 21 by norm_num, false_and, if_false, true_and])
    (fun i => by rw [ar_mergeMem (by norm_num), hszv, hcls1, hcls2]; push_cast
                 simp only [show (21:ℕ) ≠ 22 by norm_num, false_and, if_false, true_and])
    (fun i => by rw [ar_mergeMem (by norm_num)]
                 simp only [show (22:ℕ) ≠ 21 by norm_num, show (22:ℕ) ≠ 20 by norm_num, false_and,
                   if_false, true_and])
    htop
  obtain ⟨k0, hk0, hk0c, hheads, hents⟩ := h.cnt
  have h22 : ∀ a < 200, mergeMem c.m μ r1 r2 p sz a = μ a := by
    intro a ha; simp only [mergeMem]; rw [hdr_cell ha, hdr_cell ha, hdr_cell ha]
  refine h.transfer (Same.updA (Same.updA (Same.updA h.same (mem_rsCD (by norm_num) (by norm_num)) _ _)
    (mem_rsCD (by norm_num) (by norm_num)) _ _) (mem_rsCD (by norm_num) (by norm_num)) _ _)
    ?_ ?_ ?_ ⟨_, _, hu'⟩ ?_ h.curb ?_ ?_ ?_ ?_ ?_
  · intro i hi; rw [hne' 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; exact h.aa i hi
  · intro θ i hi
    have := pc_le θ
    rw [hne' _ (by omega) (by omega) (by omega) (by omega)]; exact h.dd θ i hi
  · intro i hi; rw [hne' 18 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; exact h.par i hi
  · rw [h22 21 (by norm_num)]; exact h.cur
  · refine ⟨k0, by rw [h22 20 (by norm_num)]; exact hk0, hk0c, fun b hb => ?_, fun e' he' => ?_⟩
    · rw [hne' 23 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; exact hheads b hb
    · have := hents e' he'
      unfold EntOK at this ⊢
      simp only [hne' 28 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        hne' 24 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        hne' 25 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        hne' 26 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        hne' 27 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
      exact this
  · simp only; rw [h.q]; unfold Qof bq decE nxOf
    simp only [hne' 28 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        hne' 24 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        hne' 25 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        hne' 26 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        hne' 27 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        hne' 23 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  · intro e' he'; rw [hne' 29 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; exact h.ins01 e' he'
  · simp only; rw [h.ins]; unfold insOf
    simp only [hne' 29 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  · intro k' hk'; rw [hne' 30 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; exact h.pt k' hk'
end ops
end ForgetAlt.FA.CDR
end
section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace ForgetAlt.FA.CDR
open Light ECL ForgetAlt BergeMatching.Core
section
variable {n : ℕ}
theorem foldl_addV_len : ∀ (l acc : List (Fin n)), (l.foldl addV acc).length ≤ acc.length + l.length
  | [], acc => by simp
  | a :: l, acc => by
    simp only [List.foldl_cons, List.length_cons]
    have := foldl_addV_len l (addV acc a)
    have h2 : (addV acc a).length ≤ acc.length + 1 := by
      unfold addV; split_ifs <;> simp
    omega
theorem foldl_addV_nodup : ∀ (l acc : List (Fin n)), acc.Nodup → (l.foldl addV acc).Nodup
  | [], acc, h => by simpa using h
  | a :: l, acc, h => by
    simp only [List.foldl_cons]
    apply foldl_addV_nodup
    unfold addV; split_ifs with ha
    · exact h
    · rw [List.nodup_append]
      refine ⟨h, by simp, ?_⟩
      intro b hb b' hb' he; simp at hb'; subst hb'; exact ha (he ▸ hb)
theorem endpts_len (x : AugInstance n) : (endpts x).length = 2 * x.edges.length := by
  unfold endpts
  induction x.edges with
  | nil => simp
  | cons a l ih => simp only [List.flatMap_cons, List.length_append, ih]; simp; ring
theorem n0_le2m (x : AugInstance n) : n0 x ≤ 2 * x.edges.length := by
  have := foldl_addV_len (endpts x) []
  rw [endpts_len] at this; unfold n0 vertsOf; simpa using this
theorem n0_le_n (x : AugInstance n) : n0 x ≤ n := by
  have := (foldl_addV_nodup (endpts x) [] List.nodup_nil).length_le_card
  unfold n0 vertsOf; simpa using this
variable {x : AugInstance n} {c : Ctx}
theorem bnd_all (hm : c.m = x.edges.length) :
    (capC x : ℤ) + 4 * NN x + 4 * mpv x + 100 ≤ c.B ∧ (mE x : ℤ) * 5 + 100 ≤ c.B := by
  have h1 := n0_le2m x
  have hB := c.hB
  rw [← hm] at h1
  unfold capC mE
  constructor
  · push_cast; rw [← hm]; push_cast at h1 ⊢; nlinarith
  · push_cast; rw [← hm]; push_cast at h1 ⊢; nlinarith
theorem bnd_NN (hm : c.m = x.edges.length) : (NN x : ℤ) * 4 + 100 ≤ c.B := by
  have := bnd_all (c := c) hm; have : (0 : ℤ) ≤ capC x := by positivity
  have : (0 : ℤ) ≤ mpv x := by positivity
  omega
theorem bnd_mp (hm : c.m = x.edges.length) : (mpv x : ℤ) * 4 + 100 ≤ c.B := by
  have := bnd_all (c := c) hm; have : (0 : ℤ) ≤ capC x := by positivity
  have : (0 : ℤ) ≤ NN x := by positivity
  omega
theorem bnd_cap (hm : c.m = x.edges.length) : (capC x : ℤ) + 100 ≤ c.B := by
  have := bnd_all (c := c) hm; have : (0 : ℤ) ≤ mpv x := by positivity
  have : (0 : ℤ) ≤ NN x := by positivity
  omega
theorem bnd_mE (hm : c.m = x.edges.length) : (mE x : ℤ) * 5 + 100 ≤ c.B := (bnd_all hm).2
end
end ForgetAlt.FA.CDR
end
section
set_option autoImplicit false
namespace ForgetAlt.FA.CDR
open ForgetAlt BergeMatching.Core
variable {n : ℕ}
theorem rl_inj' (x : AugInstance n) {p q : Fin n} (hp : p ∈ vertsOf x) (_hq : q ∈ vertsOf x)
    (h : rl x p = rl x q) : p = q := by
  unfold rl at h
  exact (List.idxOf_inj hp).mp h
theorem M0_adj' (x : AugInstance n) (v w : Fin (n0 x)) (h : (M0 x).Adj v w) :
    ∃ e0 ∈ x.edges, e0.2.2 = true ∧
      ((rl x e0.1 = v ∧ rl x e0.2.1 = w) ∨ (rl x e0.1 = w ∧ rl x e0.2.1 = v)) := by
  change (x0 x).matchGraph.Adj v w at h
  simp only [AugInstance.matchGraph, SimpleGraph.fromRel_adj] at h
  obtain ⟨_, ⟨e, he, hf, h1, h2⟩ | ⟨e, he, hf, h1, h2⟩⟩ := h
  · simp only [x0, List.mem_map, List.mem_attach, true_and, Subtype.exists] at he
    obtain ⟨e0, he0, rfl⟩ := he
    exact ⟨e0, he0, hf, Or.inl ⟨by rw [← h1], by rw [← h2]⟩⟩
  · simp only [x0, List.mem_map, List.mem_attach, true_and, Subtype.exists] at he
    obtain ⟨e0, he0, rfl⟩ := he
    exact ⟨e0, he0, hf, Or.inr ⟨by rw [← h1], by rw [← h2]⟩⟩
theorem pw_forall' {α : Type} {R : α → α → Prop} (hs : ∀ a b, R a b → R b a) {l : List α}
    (h : l.Pairwise R) {a b : α} (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) : R a b := by
  have : Std.Symm R := ⟨hs⟩
  exact h.forall ha hb hab
theorem M0_isMatching' (x : AugInstance n) (hx : x.Valid) : (M0 x).IsMatching := by
  intro v hv
  obtain ⟨w, hw⟩ := hv
  refine ⟨w, hw, fun w' hw' => ?_⟩
  have hvw : v ≠ w := (M0 x).adj_sub hw |>.ne
  have hvw' : v ≠ w' := (M0 x).adj_sub hw' |>.ne
  obtain ⟨e, he, hf, he'⟩ := M0_adj' x v w hw
  obtain ⟨e', he2, hf', he2'⟩ := M0_adj' x v w' hw'
  have hV := fun (y : Fin n × Fin n × Bool) (hy : y ∈ x.edges) => mem_vertsOf_of_edge (x := x) hy
  by_cases hee : e = e'
  · subst hee
    apply Fin.ext
    rcases he' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases he2' with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · rw [← h4, ← h2]
    · exfalso; apply hvw'; apply Fin.ext; rw [← h1, ← h3]
    · exfalso; apply hvw; apply Fin.ext; rw [← h1, ← h3]
    · rw [← h3, ← h1]
  · exfalso
    have hF := hx.2.2
    have hme : e ∈ x.edges.filter (fun e => e.2.2) := by simp [he, hf]
    have hme' : e' ∈ x.edges.filter (fun e => e.2.2) := by simp [he2, hf']
    have hR := pw_forall' (by
      intro a b ⟨h1, h2, h3, h4⟩; exact ⟨h1.symm, h3.symm, h2.symm, h4.symm⟩) hF hme hme' hee
    obtain ⟨r1, r2, r3, r4⟩ := hR
    have hv1 := hV e he
    have hv2 := hV e' he2
    rcases he' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases he2' with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact r1 (rl_inj' x hv1.1 hv2.1 (by rw [h1, h3]))
    · exact r2 (rl_inj' x hv1.1 hv2.2 (by rw [h1, h4]))
    · exact r3 (rl_inj' x hv1.2 hv2.1 (by rw [h2, h3]))
    · exact r4 (rl_inj' x hv1.2 hv2.2 (by rw [h2, h4]))
end ForgetAlt.FA.CDR
end



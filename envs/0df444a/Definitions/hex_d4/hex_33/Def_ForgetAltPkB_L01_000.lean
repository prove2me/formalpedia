-- Prove2me | Definitions.hex_d4.hex_33.Def_ForgetAltPkB_L01_000
-- name    : ForgetAltPkB_L01_000
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T10:15:11.074052+00:00
-- url     : https://prove2.me/theorems/d433d7ca-6b18-538b-bbb4-e4dce108e580
-- title:
--   Forgetting Alternation packaged proof, part 01_000
-- statement:
--   Packaged Lean module bundle of the verified reduction from shortest augmenting paths to double paths (Izumi–Kitamura–Yamaguchi, *Forgetting Alternation and Blossoms*, Theorem 1.1): Light-language programs, their specifications and correctness proofs, the word-RAM emulator, and the glue to the word RAM `EndStatement`. This bundle is part `ForgetAltPkB_L01_000` of a dependency-ordered chain; it contains only definitions and proved lemmas (no `sorry`).
-- source:
--   Izumi–Kitamura–Yamaguchi, Forgetting Alternation and Blossoms, STOC 2027 submission #1676, Theorem 1.1 (pp. 3–4) and Section 3

import Definitions.hex_3d.hex_43.Def_ForgetAltPkA_L01_000
import Theorems.hex_77.hex_cf.Thm_ForgetAlt_lemma_3_3
import Theorems.hex_5a.hex_1e.Thm_ForgetAlt_lemma_3_8
set_option autoImplicit false
section
set_option autoImplicit false
namespace ForgetAlt.FA.ABD
open Light ECL
def _root_.Light.Expr.cmax : Expr → ℕ
  | .const n => n
  | .var _ => 0
  | .load a => a.cmax
  | .op _ a b => max a.cmax b.cmax
theorem cle_of_cmax {B : ℤ} (hB : 2048 ≤ B) : ∀ e : Expr, e.cmax ≤ 2048 → e.eclCLe B
  | .const n, h => by
      simp only [Expr.cmax] at h; simp only [Expr.eclCLe]; omega
  | .var _, _ => trivial
  | .load a, h => cle_of_cmax hB a h
  | .op _ a b, h => by
      simp only [Expr.cmax, max_le_iff] at h
      exact ⟨cle_of_cmax hB a h.1, cle_of_cmax hB b h.2⟩
theorem sfe {c : Ctx} {σ : State} (h : PB c.B σ) (e : Expr) (h1 : e.faOK = true)
    (h2 : e.cmax ≤ 2048) : e.Safe c.lim σ :=
  Expr.safe h c.hl e h1 (cle_of_cmax c.B_ge e h2)
theorem sfq {c : Ctx} {σ : State} (h : PB c.B σ) (a b : Expr) (h1 : a.faOK = true)
    (h2 : a.cmax ≤ 2048) (h3 : b.faOK = true) (h4 : b.cmax ≤ 2048) : (Cond.eq a b).Safe c.lim σ :=
  ⟨sfe h a h1 h2, sfe h b h3 h4⟩
theorem sfl {c : Ctx} {σ : State} (h : PB c.B σ) (a b : Expr) (h1 : a.faOK = true)
    (h2 : a.cmax ≤ 2048) (h3 : b.faOK = true) (h4 : b.cmax ≤ 2048) : (Cond.lt a b).Safe c.lim σ :=
  ⟨sfe h a h1 h2, sfe h b h3 h4⟩
theorem PB_set {B : ℤ} {σ : State} (h : PB B σ) (x : ℕ) {v : ℤ} (h0 : 0 ≤ v) (h1 : v ≤ B) :
    PB B ⟨Function.update σ.loc x v, σ.mem⟩ :=
  ⟨locs_update h.1 x h0 h1, h.2⟩
theorem PB_store {B : ℤ} {σ : State} (h : PB B σ) (a : ℕ) {v : ℤ} (h0 : 0 ≤ v) (h1 : v ≤ B) :
    PB B ⟨σ.loc, Function.update σ.mem a v⟩ :=
  ⟨h.1, MB.store (B := B) h.2 a h0 h1⟩
theorem PB_mk {c : Ctx} {l : ℕ → ℤ} {μ : ℕ → ℤ} (hl : ∀ x, 0 ≤ l x ∧ l x ≤ c.B) (hμ : Std c μ) :
    PB c.B ⟨l, μ⟩ := ⟨hl, hμ.1⟩
theorem PB_frame {c : Ctx} (args : List ℤ) (h : ∀ a ∈ args, 0 ≤ a ∧ a ≤ c.B) {μ : ℕ → ℤ}
    (hμ : Std c μ) : PB c.B ⟨frame (0 :: args), μ⟩ :=
  ⟨frame_bnd _ (by
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨le_rfl, c.B_nonneg⟩
    · exact h a ha) c.B_nonneg, hμ.1⟩
theorem Std_hdr {c : Ctx} {μ : ℕ → ℤ} (h : Std c μ) {a : ℕ} (ha : a ≠ 4) {v : ℤ} (h0 : 0 ≤ v)
    (h1 : v ≤ c.B) : Std c (Function.update μ a v) :=
  ⟨h.1.store a h0 h1, by rw [Function.update_of_ne (Ne.symm ha)]; exact h.2⟩
section
variable {c : Ctx} {P : Program} {d : ℕ}
theorem e_set {σ : State} {x : ℕ} {e : Expr} {v : ℤ} {Q : State → Prop} {T : ℕ}
    (hPB : PB c.B σ) (h1 : e.faOK = true) (h2 : e.cmax ≤ 2048) (hv : e.val σ = v)
    (hT : e.cost + 1 ≤ T) (hQ : Q ⟨Function.update σ.loc x v, σ.mem⟩) :
    Ends c.lim P d (.set x e) σ T Q :=
  Ends.set' (sfe hPB e h1 h2) hT (by rw [hv]; exact hQ)
theorem e_wr {σ : State} {r : ℕ} (hr : r < 64) {e v : Expr} {i : ℕ} {w : ℤ} {Q : State → Prop}
    {T : ℕ} (hPB : PB c.B σ) (h4 : σ.mem 4 = BASE c.m) (h1 : (A r e).faOK = true)
    (h2 : (A r e).cmax ≤ 2048) (h3 : v.faOK = true) (h3' : v.cmax ≤ 2048) (hi : e.val σ = i)
    (hiB : (i : ℤ) ≤ c.B) (hw : v.val σ = w) (hT : (A r e).cost + v.cost + 1 ≤ T)
    (hQ : Q ⟨σ.loc, Function.update σ.mem (cell c.m r i) w⟩) :
    Ends c.lim P d (wr r e v) σ T Q := by
  have haddr : (A r e).val σ = (cell c.m r i : ℤ) := val_A h4 r e i hi
  unfold wr
  refine Ends.store' (sfe hPB _ h1 h2) (sfe hPB _ h3 h3') (by rw [haddr]; exact c.addr hr hiB) hT ?_
  rw [haddr, Int.toNat_natCast, hw]
  exact hQ
theorem e_sth {σ : State} {h : ℕ} (hh : h < 64) {v : Expr} {w : ℤ} {Q : State → Prop} {T : ℕ}
    (hPB : PB c.B σ) (h3 : v.faOK = true) (h3' : v.cmax ≤ 2048) (hw : v.val σ = w)
    (hT : 1 + v.cost + 1 ≤ T) (hQ : Q ⟨σ.loc, Function.update σ.mem h w⟩) :
    Ends c.lim P d (.store (C h) v) σ T Q := by
  refine Ends.store' (sfe hPB (C h) rfl (by simp only [C, Expr.cmax]; omega)) (sfe hPB _ h3 h3')
    (c.addr_lt (a := h) (by have := c.B_ge; push_cast; omega)) (by simpa [C] using hT) ?_
  show Q ⟨σ.loc, Function.update σ.mem ((C h).val σ).toNat (v.val σ)⟩
  rw [val_C, Int.toNat_natCast, hw]
  exact hQ
end
@[simp] theorem upd_same (f : ℕ → ℤ) (a : ℕ) (v : ℤ) : Function.update f a v a = v := by simp
theorem upd_ne (f : ℕ → ℤ) {a b : ℕ} (h : b ≠ a) (v : ℤ) : Function.update f a v b = f b := by
  simp [h]
end ForgetAlt.FA.ABD
end
section
set_option autoImplicit false
namespace ForgetAlt.FA.ABD
open ForgetAlt BergeMatching.Core
variable {n : ℕ}
theorem x0_len (x : AugInstance n) : (x0 x).edges.length = x.edges.length := by
  simp [x0]
theorem x0_get (x : AugInstance n) (j : ℕ) (hj : j < (x0 x).edges.length) :
    ((x0 x).edges[j].1 : ℕ) = rl x (x.edges[j]'(by rw [x0_len] at hj; exact hj)).1 ∧
    ((x0 x).edges[j].2.1 : ℕ) = rl x (x.edges[j]'(by rw [x0_len] at hj; exact hj)).2.1 ∧
    (x0 x).edges[j].2.2 = (x.edges[j]'(by rw [x0_len] at hj; exact hj)).2.2 := by
  simp [x0]
theorem xu_eq (x : AugInstance n) (j : ℕ) (hj : j < (x0 x).edges.length) :
    xu x j = ((x0 x).edges[j].1 : ℕ) := by
  simp [xu, List.getElem?_eq_getElem hj]
theorem xv_eq (x : AugInstance n) (j : ℕ) (hj : j < (x0 x).edges.length) :
    xv x j = ((x0 x).edges[j].2.1 : ℕ) := by
  simp [xv, List.getElem?_eq_getElem hj]
theorem xm_eq (x : AugInstance n) (j : ℕ) (hj : j < (x0 x).edges.length) :
    xm x j = (x0 x).edges[j].2.2 := by
  simp [xm, List.getElem?_eq_getElem hj]
theorem xp_of (x : AugInstance n) (j : ℕ) (hj : j < x.edges.length) : xp x j := Or.inl hj
theorem eV_orig {N0 : ℕ} (u : ℕ) (hu : u < N0) : eV N0 u = .orig ⟨u, hu⟩ := by
  simp [eV, extOfIdx, hu, show u < 2 * N0 + 1 by omega]
theorem extIdx_orig {N0 : ℕ} (u : Fin N0) : extIdx (ExtV.orig u) = (u : ℕ) := rfl
theorem length_foldl_addV (l acc : List (Fin n)) :
    (l.foldl addV acc).length ≤ acc.length + l.length := by
  induction l generalizing acc with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons, List.length_cons]
    have := ih (addV acc a)
    have h2 : (addV acc a).length ≤ acc.length + 1 := by
      unfold addV; split_ifs <;> simp
    omega
theorem n0_le (x : AugInstance n) : n0 x ≤ 2 * x.edges.length := by
  have h := length_foldl_addV (endpts x) []
  have h2 : (endpts x).length = 2 * x.edges.length := by
    unfold endpts
    induction x.edges with
    | nil => simp
    | cons e l ih => simp [List.flatMap_cons] at ih ⊢; omega
  unfold n0 vertsOf; simp at h; omega
theorem nodup_foldl_addV (l acc : List (Fin n)) (h : acc.Nodup) : (l.foldl addV acc).Nodup := by
  induction l generalizing acc with
  | nil => simpa
  | cons a l ih =>
    apply ih
    unfold addV; split_ifs with ha
    · exact h
    · exact h.append (List.nodup_singleton a) (by simpa using ha)
theorem n0_le_n (x : AugInstance n) : n0 x ≤ n := by
  have := (nodup_foldl_addV (endpts x) [] List.nodup_nil).length_le_card
  simpa [n0, vertsOf] using this
theorem rl_inj (x : AugInstance n) {p q : Fin n} (hp : p ∈ vertsOf x) (_hq : q ∈ vertsOf x)
    (h : rl x p = rl x q) : p = q := by
  unfold rl at h
  exact (List.idxOf_inj hp).mp h
theorem M0_adj (x : AugInstance n) (v w : Fin (n0 x)) (h : (M0 x).Adj v w) :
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
theorem pw_forall {α : Type} {R : α → α → Prop} (hs : ∀ a b, R a b → R b a) {l : List α}
    (h : l.Pairwise R) {a b : α} (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) : R a b := by
  have : Std.Symm R := ⟨hs⟩
  exact h.forall ha hb hab
theorem M0_isMatching (x : AugInstance n) (hx : x.Valid) : (M0 x).IsMatching := by
  intro v hv
  obtain ⟨w, hw⟩ := hv
  refine ⟨w, hw, fun w' hw' => ?_⟩
  have hvw : v ≠ w := (M0 x).adj_sub hw |>.ne
  have hvw' : v ≠ w' := (M0 x).adj_sub hw' |>.ne
  obtain ⟨e, he, hf, he'⟩ := M0_adj x v w hw
  obtain ⟨e', he2, hf', he2'⟩ := M0_adj x v w' hw'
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
    have hR := pw_forall (by
      intro a b ⟨h1, h2, h3, h4⟩; exact ⟨h1.symm, h3.symm, h2.symm, h4.symm⟩) hF hme hme' hee
    obtain ⟨r1, r2, r3, r4⟩ := hR
    have hv1 := hV e he
    have hv2 := hV e' he2
    rcases he' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases he2' with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact r1 (rl_inj x hv1.1 hv2.1 (by rw [h1, h3]))
    · exact r2 (rl_inj x hv1.1 hv2.2 (by rw [h1, h4]))
    · exact r3 (rl_inj x hv1.2 hv2.1 (by rw [h2, h3]))
    · exact r4 (rl_inj x hv1.2 hv2.2 (by rw [h2, h4]))
@[simp] theorem enatCode_top : enatCode ⊤ = 0 := by simp [enatCode]
@[simp] theorem enatCode_coe (k : ℕ) : enatCode (k : ℕ∞) = (k : ℤ) + 1 := by simp [enatCode]
theorem enatCode_nonneg (d : ℕ∞) : 0 ≤ enatCode d := by
  induction d using ENat.recTopCoe <;> simp; omega
def codeArc (ea oa eb ob mf : ℤ) : Bool :=
  if oa ≠ 0 ∧ (ea = 0 ∨ oa < ea) then decide (mf = 0 ∧ eb ≠ 0 ∧ eb + 1 = oa)
  else decide (mf = 1 ∧ ob ≠ 0 ∧ ob + 1 = ea)
theorem c_lt (a b : ℕ∞) : a < b ↔ enatCode a ≠ 0 ∧ (enatCode b = 0 ∨ enatCode a < enatCode b) := by
  induction a using ENat.recTopCoe <;> induction b using ENat.recTopCoe <;> simp <;> omega
theorem c_top (a : ℕ∞) : a < ⊤ ↔ enatCode a ≠ 0 := by
  induction a using ENat.recTopCoe <;> simp <;> omega
theorem c_eq1 (a b : ℕ∞) : a + 1 = b ↔ (enatCode a = 0 ∧ enatCode b = 0) ∨ (enatCode a ≠ 0 ∧ enatCode a + 1 = enatCode b) := by
  induction a using ENat.recTopCoe with
  | top => induction b using ENat.recTopCoe <;> simp <;> omega
  | coe a =>
    induction b using ENat.recTopCoe with
    | top => simp; omega
    | coe b =>
      have : ((a : ℕ∞) + 1 = b) ↔ a + 1 = b := by norm_cast
      rw [this]; simp; omega
theorem c_nn (a : ℕ∞) : 0 ≤ enatCode a := enatCode_nonneg a
theorem key_arc (Ea Oa : ℕ∞) (D : Parity → ℕ∞) (α r : Parity) (mf : ℤ)
    (hα1 : Oa < Ea → α = .odd) (hα2 : ¬ Oa < Ea → α = .even)
    (hr : r = if mf = 1 then .odd else .even) (hmf : mf = 0 ∨ mf = 1) :
    (min Oa Ea < ⊤ ∧ r = α.flip ∧ D α.flip + 1 = min Oa Ea) ↔
      codeArc (enatCode Ea) (enatCode Oa) (enatCode (D .even)) (enatCode (D .odd)) mf = true := by
  subst hr
  have h1 := c_nn Ea; have h2 := c_nn Oa; have h3 := c_nn (D .even); have h4 := c_nn (D .odd)
  by_cases h : Oa < Ea
  · rw [hα1 h, min_eq_left h.le]; rw [c_lt] at h
    simp only [Parity.flip, c_top, c_eq1, codeArc]
    rcases hmf with rfl | rfl <;> simp <;> omega
  · rw [hα2 h, min_eq_right (not_lt.mp h)]; rw [c_lt] at h
    simp only [Parity.flip, c_top, c_eq1, codeArc]
    rcases hmf with rfl | rfl <;> simp <;> omega
theorem abdArc_code {V : Type} [Finite V] (G : SimpleGraph V) (M : G.Subgraph) (hM : M.IsMatching)
    (u u' : ExtV V) (hadj : (extGraph G M).Adj u' u) (mf : ℤ)
    (hr : rho G M s(u', u) = if mf = 1 then .odd else .even) (hmf : mf = 0 ∨ mf = 1) :
    abdArc G M u u' ↔ codeArc (enatCode (dist G M .even u)) (enatCode (dist G M .odd u))
      (enatCode (dist G M .even u')) (enatCode (dist G M .odd u')) mf = true := by
  rw [← key_arc (dist G M .even u) (dist G M .odd u) (fun θ => dist G M θ u') (alpha G M u)
    (rho G M s(u', u)) mf (fun h => by simp [alpha, h]) (fun h => by simp [alpha, h]) hr hmf]
  constructor
  · rintro ⟨hR, hc⟩
    have := ((lemma_3_3 G M hM u hR).2.1 u' hadj).mp hc
    exact ⟨hR, this.1, this.2⟩
  · rintro ⟨hR, h1, h2⟩
    exact ⟨hR, ((lemma_3_3 G M hM u hR).2.1 u' hadj).mpr ⟨h1, h2⟩⟩
theorem code_vlevel (d1 d2 : ℕ∞) (L : ℕ) :
    (enatCode d1 ≠ 0 ∧ enatCode d2 ≠ 0 ∧ enatCode d1 + enatCode d2 = (L : ℤ) + 1) ↔
      d1 + d2 + 1 = (L : ℕ∞) := by
  induction d1 using ENat.recTopCoe with
  | top => simp
  | coe a =>
    induction d2 using ENat.recTopCoe with
    | top => simp
    | coe b =>
      have : ((a : ℕ∞) + b + 1 = L) ↔ a + b + 1 = L := by norm_cast
      rw [this]; simp; omega
theorem vlevelE_mk {V : Type} (G : SimpleGraph V) (M : G.Subgraph) (y z : ExtV V) :
    vlevelE G M s(y, z) = dist G M (rho G M s(y, z)) y + dist G M (rho G M s(y, z)) z + 1 := by
  simp [vlevelE]
theorem InABD_mk {V : Type} (G : SimpleGraph V) (M : G.Subgraph) (u v : ExtV V) :
    InABD G M s(u, v) ↔ abdArc G M u v ∨ abdArc G M v u := by
  constructor
  · rintro ⟨a, b, h, he⟩
    rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | h)
    · exact ⟨u, v, h, rfl⟩
    · exact ⟨v, u, h, Sym2.eq_swap⟩
theorem exists_shortest {V : Type} {G : SimpleGraph V} (M : G.Subgraph) (hH : HasAugPath M) :
    ∃ (a b : V) (p : G.Walk a b), IsShortestAugPath M p := by
  classical
  have hex : ∃ k, ∃ (a b : V) (p : G.Walk a b), IsAugPath M p ∧ p.length = k := by
    obtain ⟨a, b, p, hp⟩ := hH
    exact ⟨_, a, b, p, hp, rfl⟩
  obtain ⟨a, b, p, hp, hk⟩ := Nat.find_spec hex
  refine ⟨a, b, p, hp, le_antisymm ?_ ?_⟩
  · apply le_iInf; intro u; apply le_iInf; intro v; apply le_iInf; intro q; apply le_iInf; intro hq
    rw [hk]; exact_mod_cast Nat.find_min' hex ⟨u, v, q, hq, rfl⟩
  · exact iInf_le_of_le a (iInf_le_of_le b (iInf_le_of_le p (iInf_le_of_le hp le_rfl)))
theorem vlevel_free {V : Type} [Finite V] (G : SimpleGraph V) (M : G.Subgraph) (hM : M.IsMatching)
    (hF : M_freeDist) (u : V) (hu : IsNeutral M u) :
    vlevelV G M (.orig u) = dist G M .odd (.orig u) + 2 := by
  rw [vlevelV, distA, distB, min_add_max, (hF G M hM u hu).1]
theorem ell_char {V : Type} [Finite V] (G : SimpleGraph V) (M : G.Subgraph) (hM : M.IsMatching)
    (par : ExtV V → ExtV V) (hT : IsABT G M par) (hF : M_freeDist) (hH : HasAugPath M) :
    (∀ u, IsNeutral M u → ((2 * ell M + 5 : ℕ) : ℕ∞) ≤ dist G M .odd (.orig u) + 2) ∧
    ∃ u, IsNeutral M u ∧ dist G M .odd (.orig u) + 2 = ((2 * ell M + 5 : ℕ) : ℕ∞) := by
  have h38 := (lemma_3_8 G M hM par hT).2 hH
  refine ⟨fun u hu => ?_, ?_⟩
  · rw [← vlevel_free G M hM hF u hu]; exact (h38 u hu).1
  · obtain ⟨a, b, p, hp⟩ := exists_shortest M hH
    have ha : IsNeutral M a := hp.1.2.2.1
    refine ⟨a, ha, ?_⟩
    rw [← vlevel_free G M hM hF a ha]
    exact (h38 a ha).2.mpr ⟨a, b, p, hp, Or.inl rfl⟩
end ForgetAlt.FA.ABD
end
section
set_option autoImplicit false
namespace ForgetAlt.FA.ABD
open ForgetAlt BergeMatching.Core
variable {c : Ctx} {n : ℕ} {x : AugInstance n} {μ : ℕ → ℤ}
theorem st_m (h : St2 c x μ) : μ 3 = x.edges.length := h.1.2.1
theorem st_base (h : St2 c x μ) : μ 4 = BASE c.m := h.1.2.2.1
theorem st_n0 (h : St2 c x μ) : μ 5 = n0 x := h.1.2.2.2.1
theorem st_mate (h : St2 c x μ) (v : ℕ) (hv : v < n0 x) :
    (ar c.m μ rMATE v = 0 ↔ isFree x v) := (h.1.2.2.2.2.2.2.2.1 v hv).1
theorem st_ext (h : St2 c x μ) (e : ℕ) (he : e < mE x) :
    ar c.m μ rXU e = xu x e ∧ ar c.m μ rXV e = xv x e ∧
    ar c.m μ rXM e = (if xm x e then 1 else 0) := by
  obtain ⟨h1, h2, h3, -⟩ := h.1.2.2.2.2.2.2.2.2.1 e he
  exact ⟨h1, h2, h3⟩
theorem st_DE (h : St2 c x μ) (i : ℕ) (hi : i < 2 * n0 x + 1) :
    ar c.m μ rDE i = enatCode (dist (G0 x) (M0 x) .even (eV (n0 x) i)) := (h.2.1 i hi).1
theorem st_DO (h : St2 c x μ) (i : ℕ) (hi : i < 2 * n0 x + 1) :
    ar c.m μ rDO i = enatCode (dist (G0 x) (M0 x) .odd (eV (n0 x) i)) := (h.2.1 i hi).2
theorem st_abt (h : St2 c x μ) : IsABT (G0 x) (M0 x) (parOf (n0 x) (ar c.m μ rPAR)) := h.2.2.2
theorem mE_ge (x : AugInstance n) : x.edges.length ≤ mE x := by unfold mE; omega
theorem isFree_iff (v : ℕ) (hv : v < n0 x) : isFree x v ↔ IsNeutral (M0 x) ⟨v, hv⟩ := by
  constructor
  · rintro ⟨h, h'⟩; exact h'
  · intro h; exact ⟨hv, h⟩
theorem DO_orig (h : St2 c x μ) (v : ℕ) (hv : v < n0 x) :
    ar c.m μ rDO v = enatCode (dist (G0 x) (M0 x) .odd (.orig ⟨v, hv⟩)) := by
  rw [st_DO h v (by omega), eV_orig v hv]
theorem DE_orig (h : St2 c x μ) (v : ℕ) (hv : v < n0 x) :
    ar c.m μ rDE v = enatCode (dist (G0 x) (M0 x) .even (.orig ⟨v, hv⟩)) := by
  rw [st_DE h v (by omega), eV_orig v hv]
def ej (x : AugInstance n) (j : ℕ) (hj : j < x.edges.length) : Fin (n0 x) × Fin (n0 x) × Bool :=
  (x0 x).edges[j]'(by rw [x0_len]; exact hj)
theorem st_edge (h : St2 c x μ) (j : ℕ) (hj : j < x.edges.length) :
    ar c.m μ rXU j = ((ej x j hj).1 : ℕ) ∧ ar c.m μ rXV j = ((ej x j hj).2.1 : ℕ) ∧
    ar c.m μ rXM j = (if (ej x j hj).2.2 then 1 else 0) := by
  have hj' : j < (x0 x).edges.length := by rw [x0_len]; exact hj
  obtain ⟨h1, h2, h3⟩ := st_ext h j (by have := mE_ge x; omega)
  refine ⟨?_, ?_, ?_⟩
  · rw [h1, xu_eq x j hj']; rfl
  · rw [h2, xv_eq x j hj']; rfl
  · rw [h3, xm_eq x j hj']; rfl
theorem ej_adj (hx : x.Valid) (hext : M_extRep) (j : ℕ) (hj : j < x.edges.length) :
    (extGraph (G0 x) (M0 x)).Adj (.orig (ej x j hj).1) (.orig (ej x j hj).2.1) := by
  have hj' : j < (x0 x).edges.length := by rw [x0_len]; exact hj
  have := ((hext x hx).1 (xu x j) (xv x j) (by rw [xu_eq x j hj']; omega)
    (by rw [xv_eq x j hj']; omega)).mpr ⟨j, by have := mE_ge x; omega, xp_of x j hj, Or.inl ⟨rfl, rfl⟩⟩
  rw [xu_eq x j hj', xv_eq x j hj', eV_orig _ ((x0 x).edges[j]).1.2,
    eV_orig _ ((x0 x).edges[j]).2.1.2] at this
  exact this
theorem ej_rho (hx : x.Valid) (hext : M_extRep) (j : ℕ) (hj : j < x.edges.length) :
    rho (G0 x) (M0 x) s(.orig (ej x j hj).1, .orig (ej x j hj).2.1) =
      if (ej x j hj).2.2 then .odd else .even := by
  have hj' : j < (x0 x).edges.length := by rw [x0_len]; exact hj
  have := ((hext x hx).2.1 j (by have := mE_ge x; omega) (xp_of x j hj)).2.2.2
  rw [xu_eq x j hj', xv_eq x j hj', eV_orig _ ((x0 x).edges[j]).1.2,
    eV_orig _ ((x0 x).edges[j]).2.1.2, xm_eq x j hj'] at this
  change _ ↔ s(ExtV.orig (ej x j hj).1, ExtV.orig (ej x j hj).2.1) ∈ _ at this
  change (ej x j hj).2.2 = true ↔ _ at this
  unfold rho
  change _ = if (ej x j hj).2.2 = true then _ else _ at *
  by_cases hm : (ej x j hj).2.2 = true
  · have := this.mp hm; simp [hm, this]
  · have h2 : ¬ s(ExtV.orig (ej x j hj).1, ExtV.orig (ej x j hj).2.1) ∈ extMatching (G0 x) (M0 x) :=
      fun h' => hm (this.mpr h')
    simp [hm, h2]
end ForgetAlt.FA.ABD
namespace ForgetAlt.FA.ABD
open ForgetAlt BergeMatching.Core
variable {c : Ctx} {n : ℕ} {x : AugInstance n} {μ : ℕ → ℤ}
noncomputable def arcC (x : AugInstance n) (e : Fin (n0 x) × Fin (n0 x) × Bool) : ℤ :=
  open Classical in
  if abdArc (G0 x) (M0 x) (.orig e.1) (.orig e.2.1) then 1
  else if abdArc (G0 x) (M0 x) (.orig e.2.1) (.orig e.1) then 2 else 0
theorem arcOf_eq (x : AugInstance n) (e : Fin (n0 x) × Fin (n0 x) × Bool) :
    arcOf x e = if arcC x e = 1 then some (e.1, e.2.1)
      else if arcC x e = 2 then some (e.2.1, e.1) else none := by
  unfold arcOf arcC
  split_ifs <;> simp_all
noncomputable def brC (x : AugInstance n) (e : Fin (n0 x) × Fin (n0 x) × Bool) : ℤ :=
  open Classical in if HasAugPath (M0 x) ∧ InEc (G0 x) (M0 x) e.1 e.2.1 then 1 else 0
theorem bridgeOf_eq (x : AugInstance n) (e : Fin (n0 x) × Fin (n0 x) × Bool) :
    bridgeOf x e = if brC x e = 1 then some (e.1, e.2.1) else none := by
  unfold bridgeOf brC
  split_ifs <;> simp_all
theorem arc_code (hx : x.Valid) (hext : M_extRep) (h : St2 c x μ) (j : ℕ)
    (hj : j < x.edges.length) :
    (abdArc (G0 x) (M0 x) (.orig (ej x j hj).1) (.orig (ej x j hj).2.1) ↔
      codeArc (ar c.m μ rDE (ej x j hj).1) (ar c.m μ rDO (ej x j hj).1)
        (ar c.m μ rDE (ej x j hj).2.1) (ar c.m μ rDO (ej x j hj).2.1) (ar c.m μ rXM j) = true) ∧
    (abdArc (G0 x) (M0 x) (.orig (ej x j hj).2.1) (.orig (ej x j hj).1) ↔
      codeArc (ar c.m μ rDE (ej x j hj).2.1) (ar c.m μ rDO (ej x j hj).2.1)
        (ar c.m μ rDE (ej x j hj).1) (ar c.m μ rDO (ej x j hj).1) (ar c.m μ rXM j) = true) := by
  have hM := M0_isMatching x hx
  have hadj := ej_adj hx hext j hj
  have hr := ej_rho hx hext j hj
  rw [(st_edge h j hj).2.2]
  simp only [DE_orig h _ (ej x j hj).1.2, DO_orig h _ (ej x j hj).1.2,
    DE_orig h _ (ej x j hj).2.1.2, DO_orig h _ (ej x j hj).2.1.2, Fin.eta]
  have hmf : ((if (ej x j hj).2.2 then 1 else 0 : ℤ) = 0 ∨ (if (ej x j hj).2.2 then 1 else 0 : ℤ) = 1) := by
    split_ifs <;> simp
  have hr' : rho (G0 x) (M0 x) s(.orig (ej x j hj).1, .orig (ej x j hj).2.1) =
      if (if (ej x j hj).2.2 then 1 else 0 : ℤ) = 1 then .odd else .even := by
    rw [hr]; split_ifs <;> simp_all
  refine ⟨abdArc_code _ _ hM _ _ hadj.symm _ (by rw [Sym2.eq_swap]; exact hr') hmf,
    abdArc_code _ _ hM _ _ hadj _ hr' hmf⟩
theorem arcC_eq (hx : x.Valid) (hext : M_extRep) (h : St2 c x μ) (j : ℕ)
    (hj : j < x.edges.length) :
    arcC x (ej x j hj) =
      if codeArc (ar c.m μ rDE (ar c.m μ rXU j).toNat) (ar c.m μ rDO (ar c.m μ rXU j).toNat)
        (ar c.m μ rDE (ar c.m μ rXV j).toNat) (ar c.m μ rDO (ar c.m μ rXV j).toNat)
        (ar c.m μ rXM j) = true then 1
      else if codeArc (ar c.m μ rDE (ar c.m μ rXV j).toNat) (ar c.m μ rDO (ar c.m μ rXV j).toNat)
        (ar c.m μ rDE (ar c.m μ rXU j).toNat) (ar c.m μ rDO (ar c.m μ rXU j).toNat)
        (ar c.m μ rXM j) = true then 2 else 0 := by
  obtain ⟨h1, h2⟩ := arc_code hx hext h j hj
  rw [(st_edge h j hj).1, (st_edge h j hj).2.1, Int.toNat_natCast, Int.toNat_natCast]
  unfold arcC
  by_cases ha : abdArc (G0 x) (M0 x) (.orig (ej x j hj).1) (.orig (ej x j hj).2.1)
  · rw [if_pos ha, if_pos (h1.mp ha)]
  · rw [if_neg ha, if_neg (fun h' => ha (h1.mpr h'))]
    by_cases hb : abdArc (G0 x) (M0 x) (.orig (ej x j hj).2.1) (.orig (ej x j hj).1)
    · rw [if_pos hb, if_pos (h2.mp hb)]
    · rw [if_neg hb, if_neg (fun h' => hb (h2.mpr h'))]
def MnOK (x : AugInstance n) (mn : ℤ) : Prop :=
  (mn = 0 ↔ ¬ HasAugPath (M0 x)) ∧
    (HasAugPath (M0 x) → mn + 1 = ((2 * ell (M0 x) + 5 : ℕ) : ℤ))
def MinRes (c : Ctx) (x : AugInstance n) (μ : ℕ → ℤ) (mn : ℤ) : Prop :=
  (mn = 0 ∧ ∀ u < n0 x, ar c.m μ rMATE u = 0 → ar c.m μ rDO u = 0) ∨
  (mn ≠ 0 ∧ (∃ u < n0 x, ar c.m μ rMATE u = 0 ∧ ar c.m μ rDO u = mn) ∧
    ∀ u < n0 x, ar c.m μ rMATE u = 0 → ar c.m μ rDO u ≠ 0 → mn ≤ ar c.m μ rDO u)
theorem mnOK_of (hx : x.Valid) (hA : M_hasAug) (hF : M_freeDist) (h : St2 c x μ) (mn : ℤ)
    (hr : MinRes c x μ mn) : MnOK x mn := by
  have hM := M0_isMatching x hx
  have hiff := hA (G0 x) (M0 x) hM
  rcases hr with ⟨rfl, hall⟩ | ⟨hne, ⟨u0, hu0, hm0, hd0⟩, hmin⟩
  · have hno : ¬ HasAugPath (M0 x) := by
      rw [hiff]
      rintro ⟨u, hu, hd⟩
      have h1 := hall u u.2 ((st_mate h u u.2).mpr ((isFree_iff u u.2).mpr hu))
      rw [DO_orig h u u.2] at h1
      rw [c_top] at hd
      exact hd h1
    exact ⟨⟨fun _ => hno, fun _ => rfl⟩, fun hh => absurd hh hno⟩
  · have hfree0 : IsNeutral (M0 x) ⟨u0, hu0⟩ := (isFree_iff u0 hu0).mp ((st_mate h u0 hu0).mp hm0)
    have hd0' := hd0
    rw [DO_orig h u0 hu0] at hd0'
    have hyes : HasAugPath (M0 x) := by
      rw [hiff]
      refine ⟨⟨u0, hu0⟩, hfree0, ?_⟩
      rw [c_top, hd0']; exact hne
    refine ⟨⟨fun h0 => absurd h0 hne, fun hh => absurd hyes hh⟩, fun _ => ?_⟩
    obtain ⟨hle, u1, hu1, heq⟩ := ell_char (G0 x) (M0 x) hM _ (st_abt h) hF hyes
    have h0le := hle ⟨u0, hu0⟩ hfree0
    have hm1 : ar c.m μ rMATE u1 = 0 := (st_mate h u1 u1.2).mpr ((isFree_iff u1 u1.2).mpr hu1)
    have hmin1 := hmin u1 u1.2 hm1
    rw [DO_orig h u1 u1.2] at hmin1
    clear hmin hiff
    generalize dist (G0 x) (M0 x) .odd (.orig ⟨u0, hu0⟩) = d0 at h0le hd0'
    generalize dist (G0 x) (M0 x) .odd (.orig u1) = d1 at heq hmin1
    generalize 2 * ell (M0 x) + 5 = L at h0le heq ⊢
    induction d0 using ENat.recTopCoe with
    | top => simp at hd0'; exact absurd hd0'.symm hne
    | coe a =>
      induction d1 using ENat.recTopCoe with
      | top => simp at heq
      | coe b =>
        simp only [enatCode_coe] at hd0' hmin1
        have e1 : L ≤ a + 2 := by exact_mod_cast h0le
        have e2 : b + 2 = L := by exact_mod_cast heq
        have := hmin1 (by omega)
        omega
end ForgetAlt.FA.ABD
namespace ForgetAlt.FA.ABD
open ForgetAlt BergeMatching.Core
variable {c : Ctx} {n : ℕ} {x : AugInstance n} {μ : ℕ → ℤ}
def rcode (c : Ctx) (μ : ℕ → ℤ) (mf : ℤ) (v : ℕ) : ℤ :=
  if mf = 1 then ar c.m μ rDO v else ar c.m μ rDE v
theorem arcC_zero (e : Fin (n0 x) × Fin (n0 x) × Bool) :
    arcC x e = 0 ↔ ¬ InABD (G0 x) (M0 x) s(.orig e.1, .orig e.2.1) := by
  rw [InABD_mk]; unfold arcC; split_ifs <;> simp_all
theorem rcode_eq (h : St2 c x μ) (b : Bool) (v : Fin (n0 x)) :
    rcode c μ (if b then 1 else 0) v =
      enatCode (dist (G0 x) (M0 x) (if b then .odd else .even) (.orig v)) := by
  cases b <;> simp [rcode, DO_orig h _ v.2, DE_orig h _ v.2]
theorem br_code (hx : x.Valid) (hext : M_extRep) (h : St2 c x μ) (mn : ℤ) (hmn : MnOK x mn)
    (j : ℕ) (hj : j < x.edges.length) :
    brC x (ej x j hj) =
      if mn ≠ 0 ∧ arcC x (ej x j hj) = 0 ∧
        rcode c μ (ar c.m μ rXM j) (ar c.m μ rXU j).toNat ≠ 0 ∧
        rcode c μ (ar c.m μ rXM j) (ar c.m μ rXV j).toNat ≠ 0 ∧
        rcode c μ (ar c.m μ rXM j) (ar c.m μ rXU j).toNat +
          rcode c μ (ar c.m μ rXM j) (ar c.m μ rXV j).toNat = mn + 2 then 1 else 0 := by
  have hiff : (HasAugPath (M0 x) ∧ InEc (G0 x) (M0 x) (ej x j hj).1 (ej x j hj).2.1) ↔
      (mn ≠ 0 ∧ arcC x (ej x j hj) = 0 ∧
        rcode c μ (ar c.m μ rXM j) (ar c.m μ rXU j).toNat ≠ 0 ∧
        rcode c μ (ar c.m μ rXM j) (ar c.m μ rXV j).toNat ≠ 0 ∧
        rcode c μ (ar c.m μ rXM j) (ar c.m μ rXU j).toNat +
          rcode c μ (ar c.m μ rXM j) (ar c.m μ rXV j).toNat = mn + 2) := by
    obtain ⟨hu, hv, hm⟩ := st_edge h j hj
    rw [hu, hv, hm, Int.toNat_natCast, Int.toNat_natCast]
    have hadj := ej_adj hx hext j hj
    have hr := ej_rho hx hext j hj
    have hmn0 : mn ≠ 0 ↔ HasAugPath (M0 x) := by rw [Ne, hmn.1, not_not]
    rw [← hmn0]
    rw [rcode_eq h, rcode_eq h]
    constructor
    · rintro ⟨h0, ⟨_, hcrit⟩, hvol⟩
      refine ⟨h0, (arcC_zero _).mpr hcrit, ?_⟩
      have hL := hmn.2 (hmn0.mp h0)
      rw [vlevelE_mk, hr, ← code_vlevel] at hvol
      obtain ⟨a1, a2, a3⟩ := hvol
      exact ⟨a1, a2, by rw [a3]; push_cast; omega⟩
    · rintro ⟨h0, harc, hc1, hc2, hc3⟩
      refine ⟨h0, ⟨(SimpleGraph.mem_edgeSet _).mpr hadj, (arcC_zero _).mp harc⟩, ?_⟩
      have hL := hmn.2 (hmn0.mp h0)
      rw [vlevelE_mk, hr, ← code_vlevel]
      exact ⟨hc1, hc2, by rw [hc3]; push_cast at hL ⊢; omega⟩
  unfold brC
  by_cases hc : HasAugPath (M0 x) ∧ InEc (G0 x) (M0 x) (ej x j hj).1 (ej x j hj).2.1
  · rw [if_pos hc, if_pos (hiff.mp hc)]
  · rw [if_neg hc, if_neg (fun h' => hc (hiff.mpr h'))]
end ForgetAlt.FA.ABD
end
section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace ForgetAlt.FA.ABD
open Light ECL ForgetAlt BergeMatching.Core
def taO : Stmt := .ite (.eq (V 5) (C 0)) (.ite (.eq (V 3) (C 0)) .skip
  (.ite (.eq (addE (V 3) (C 1)) (V 2)) (.set 0 (C 1)) .skip)) .skip
def taE : Stmt := .ite (.eq (V 5) (C 1)) (.ite (.eq (V 4) (C 0)) .skip
  (.ite (.eq (addE (V 4) (C 1)) (V 1)) (.set 0 (C 1)) .skip)) .skip
def testArcB : Stmt := .ite (.eq (V 2) (C 0)) taE
  (.ite (.eq (V 1) (C 0)) taO (.ite (.lt (V 2) (V 1)) taO taE))
def arcRest : Stmt :=
  .seq (.call 48 [C 0, rdE rDE (V 2), rdE rDO (V 2), rdE rDE (V 3), rdE rDO (V 3), V 4] 5) <|
  .ite (.eq (V 5) (C 1)) (.set 0 (C 1))
    (.seq (.call 48 [C 0, rdE rDE (V 3), rdE rDO (V 3), rdE rDE (V 2), rdE rDO (V 2), V 4] 6)
      (.ite (.eq (V 6) (C 1)) (.set 0 (C 2)) .skip))
def arcProcB : Stmt :=
  .seq (.set 2 (rdE rXU (V 1))) <| .seq (.set 3 (rdE rXV (V 1))) <| .seq (.set 4 (rdE rXM (V 1)))
    arcRest
section
variable {c : Ctx} {P : Program} {d : ℕ}
def BR (c : Ctx) (σ : State) (b : Bool) (σ' : State) : Prop :=
  σ'.mem = σ.mem ∧ PB c.B σ' ∧ σ'.loc 0 = if b then 1 else 0
theorem br_skip {σ : State} (hPB : PB c.B σ) (h0 : σ.loc 0 = 0) {b : Bool} (hb : b = false) :
    BR c σ b σ := ⟨rfl, hPB, by simp [hb, h0]⟩
theorem br_set1 {σ : State} (hPB : PB c.B σ) {b : Bool} (hb : b = true) :
    Ends c.lim P d (.set 0 (C 1)) σ 2 (BR c σ b) :=
  e_set (v := 1) hPB rfl (by decide) (by simp) (by decide)
    ⟨rfl, PB_set hPB 0 (by norm_num) (by have := c.B_ge; omega), by simp [hb]⟩
theorem taO_ok {σ : State} (hPB : PB c.B σ) (h0 : σ.loc 0 = 0) {oa eb mf : ℤ}
    (h2 : σ.loc 2 = oa) (h3 : σ.loc 3 = eb) (h5 : σ.loc 5 = mf) :
    Ends c.lim P d taO σ 20 (BR c σ (decide (mf = 0 ∧ eb ≠ 0 ∧ eb + 1 = oa))) := by
  unfold taO
  refine Ends.ite' 16 (sfq hPB _ _ rfl (by decide) rfl (by decide)) (fun g5 => ?_) (fun g5 => ?_)
    (by decide)
  · simp only [Cond.Holds, val_V, val_C, Nat.cast_zero, h5] at g5
    refine Ends.ite' 12 (sfq hPB _ _ rfl (by decide) rfl (by decide)) (fun g3 => ?_) (fun g3 => ?_)
      (by decide)
    · simp only [Cond.Holds, val_V, val_C, Nat.cast_zero, h3] at g3
      exact Ends.skip' (br_skip hPB h0 (by simp [g3]))
    · simp only [Cond.Holds, val_V, val_C, Nat.cast_zero, h3] at g3
      refine Ends.ite' 6 (sfq hPB _ _ rfl (by decide) rfl (by decide)) (fun g2 => ?_)
        (fun g2 => ?_) (by decide)
      · simp only [Cond.Holds, val_add, val_V, val_C, Nat.cast_one, h3, h2] at g2
        exact Ends.mono' (br_set1 hPB (by simp [g5, g3, g2])) (by norm_num) (fun _ h => h)
      · simp only [Cond.Holds, val_add, val_V, val_C, Nat.cast_one, h3, h2] at g2
        exact Ends.skip' (br_skip hPB h0 (by simp [g2]))
  · simp only [Cond.Holds, val_V, val_C, Nat.cast_zero, h5] at g5
    exact Ends.skip' (br_skip hPB h0 (by simp [g5]))
theorem taE_ok {σ : State} (hPB : PB c.B σ) (h0 : σ.loc 0 = 0) {ea ob mf : ℤ}
    (h1 : σ.loc 1 = ea) (h4 : σ.loc 4 = ob) (h5 : σ.loc 5 = mf) :
    Ends c.lim P d taE σ 20 (BR c σ (decide (mf = 1 ∧ ob ≠ 0 ∧ ob + 1 = ea))) := by
  unfold taE
  refine Ends.ite' 16 (sfq hPB _ _ rfl (by decide) rfl (by decide)) (fun g5 => ?_) (fun g5 => ?_)
    (by decide)
  · simp only [Cond.Holds, val_V, val_C, Nat.cast_one, h5] at g5
    refine Ends.ite' 12 (sfq hPB _ _ rfl (by decide) rfl (by decide)) (fun g3 => ?_) (fun g3 => ?_)
      (by decide)
    · simp only [Cond.Holds, val_V, val_C, Nat.cast_zero, h4] at g3
      exact Ends.skip' (br_skip hPB h0 (by simp [g3]))
    · simp only [Cond.Holds, val_V, val_C, Nat.cast_zero, h4] at g3
      refine Ends.ite' 6 (sfq hPB _ _ rfl (by decide) rfl (by decide)) (fun g2 => ?_)
        (fun g2 => ?_) (by decide)
      · simp only [Cond.Holds, val_add, val_V, val_C, Nat.cast_one, h4, h1] at g2
        exact Ends.mono' (br_set1 hPB (by simp [g5, g3, g2])) (by norm_num) (fun _ h => h)
      · simp only [Cond.Holds, val_add, val_V, val_C, Nat.cast_one, h4, h1] at g2
        exact Ends.skip' (br_skip hPB h0 (by simp [g2]))
  · simp only [Cond.Holds, val_V, val_C, Nat.cast_one, h5] at g5
    exact Ends.skip' (br_skip hPB h0 (by simp [g5]))
theorem codeArc_O {ea oa eb ob mf : ℤ} (h : oa ≠ 0 ∧ (ea = 0 ∨ oa < ea)) :
    codeArc ea oa eb ob mf = decide (mf = 0 ∧ eb ≠ 0 ∧ eb + 1 = oa) := by
  rw [codeArc, if_pos h]
theorem codeArc_E {ea oa eb ob mf : ℤ} (h : ¬ (oa ≠ 0 ∧ (ea = 0 ∨ oa < ea))) :
    codeArc ea oa eb ob mf = decide (mf = 1 ∧ ob ≠ 0 ∧ ob + 1 = ea) := by
  rw [codeArc, if_neg h]
theorem testArc_spec (c : Ctx) (P : Program) (ea oa eb ob mf : ℤ) :
    SpecP c P 0 testArcB [ea, oa, eb, ob, mf] (fun _ => True) (fun _ => 40)
      (fun μ μ' r => μ' = μ ∧ r = if codeArc ea oa eb ob mf then 1 else 0) := by
  intro hargs d μ _ hstd _
  have hPB := PB_frame _ hargs hstd
  have fin : ∀ b, b = codeArc ea oa eb ob mf → ∀ σ' : State,
      BR c ⟨frame (0 :: [ea, oa, eb, ob, mf]), μ⟩ b σ' →
      Std c σ'.mem ∧ 0 ≤ σ'.loc 0 ∧ σ'.loc 0 ≤ c.B ∧
        (σ'.mem = μ ∧ σ'.loc 0 = if codeArc ea oa eb ob mf then 1 else 0) := by
    rintro b rfl σ' ⟨hm, hp, hr⟩
    exact ⟨hm ▸ hstd, (hp.1 0).1, (hp.1 0).2, hm, hr⟩
  unfold testArcB
  refine Ends.ite' 30 (sfq hPB _ _ rfl (by decide) rfl (by decide)) (fun g => ?_) (fun g => ?_)
    (by beta_reduce; decide)
  · change oa = ((0 : ℕ) : ℤ) at g
    exact Ends.mono' (taE_ok hPB rfl rfl rfl rfl) (by norm_num)
      (fin _ (codeArc_E (by simp [g])).symm)
  · change ¬ oa = ((0 : ℕ) : ℤ) at g
    refine Ends.ite' 25 (sfq hPB _ _ rfl (by decide) rfl (by decide)) (fun g' => ?_)
      (fun g' => ?_) (by decide)
    · change ea = ((0 : ℕ) : ℤ) at g'
      exact Ends.mono' (taO_ok hPB rfl rfl rfl rfl) (by norm_num)
        (fin _ (codeArc_O (by simp at g g' ⊢; omega)).symm)
    · change ¬ ea = ((0 : ℕ) : ℤ) at g'
      refine Ends.ite' 20 (sfl hPB _ _ rfl (by decide) rfl (by decide)) (fun g'' => ?_)
        (fun g'' => ?_) (by decide)
      · change oa < ea at g''
        exact Ends.mono' (taO_ok hPB rfl rfl rfl rfl) (by norm_num)
          (fin _ (codeArc_O (by simp at g g' ⊢; omega)).symm)
      · change ¬ oa < ea at g''
        exact Ends.mono' (taE_ok hPB rfl rfl rfl rfl) (by norm_num)
          (fin _ (codeArc_E (by simp at g g' ⊢; omega)).symm)
theorem sf_all {σ : State} (h : PB c.B σ) (l : List Expr)
    (hl : l.all (fun e => e.faOK && decide (e.cmax ≤ 2048)) = true) : ∀ e ∈ l, e.Safe c.lim σ := by
  intro e he
  have := List.all_eq_true.mp hl e he
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact sfe h e this.1 this.2
theorem mem_bnd {μ : ℕ → ℤ} (h : Std c μ) (a : ℕ) : 0 ≤ μ a ∧ μ a ≤ c.B := h.1 a
theorem ar_bnd {μ : ℕ → ℤ} (h : Std c μ) (r i : ℕ) : 0 ≤ ar c.m μ r i ∧ ar c.m μ r i ≤ c.B := h.1 _
theorem args_bnd {B : ℤ} (l : List ℤ) (h : ∀ a ∈ l, 0 ≤ a ∧ a ≤ B) : ∀ a ∈ l, 0 ≤ a ∧ a ≤ B := h
end
theorem arc_tail (c : Ctx) (P : Program) (hP : P[48]? = some testArcB) {d : ℕ} {σ : State}
    {μ : ℕ → ℤ} {a b : ℕ} {mf R : ℤ} (hPB : PB c.B σ) (hm : σ.mem = μ) (hstd : Std c μ)
    (h0 : σ.loc 0 = 0) (h2 : σ.loc 2 = a) (h3 : σ.loc 3 = b) (h4' : σ.loc 4 = mf)
    (haB : (a : ℤ) ≤ c.B) (hbB : (b : ℤ) ≤ c.B) (hd : d + 2 ≤ c.lim.depth)
    (hA : R = if codeArc (ar c.m μ rDE a) (ar c.m μ rDO a) (ar c.m μ rDE b) (ar c.m μ rDO b) mf = true
      then 1 else if codeArc (ar c.m μ rDE b) (ar c.m μ rDO b) (ar c.m μ rDE a) (ar c.m μ rDO a) mf
        = true then 2 else 0) :
    Ends c.lim P d arcRest σ 270
      (fun σ' => Std c σ'.mem ∧ 0 ≤ σ'.loc 0 ∧ σ'.loc 0 ≤ c.B ∧ σ'.mem = μ ∧ σ'.loc 0 = R) := by
  subst hm
  have hB := c.B_ge
  have h4 := hstd.2
  have v1 : (rdE rDE (V 2)).val σ = ar c.m σ.mem rDE a := val_rdE h4 _ _ a (by rw [val_V, h2])
  have v2 : (rdE rDO (V 2)).val σ = ar c.m σ.mem rDO a := val_rdE h4 _ _ a (by rw [val_V, h2])
  have v3 : (rdE rDE (V 3)).val σ = ar c.m σ.mem rDE b := val_rdE h4 _ _ b (by rw [val_V, h3])
  have v4 : (rdE rDO (V 3)).val σ = ar c.m σ.mem rDO b := val_rdE h4 _ _ b (by rw [val_V, h3])
  have hmf : 0 ≤ mf ∧ mf ≤ c.B := h4' ▸ hPB.1 4
  unfold arcRest
  refine Ends.seq' 100 170 (SpecP.call (testArc_spec c P (ar c.m σ.mem rDE a) (ar c.m σ.mem rDO a)
    (ar c.m σ.mem rDE b) (ar c.m σ.mem rDO b) mf) hP (by omega) (by omega)
    (sf_all hPB _ rfl) (by simp only [List.map_cons, List.map_nil, v1, v2, v3, v4, val_V, h4'])
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro z (rfl | rfl | rfl | rfl | rfl) <;> first | exact ar_bnd hstd _ _ | exact hmf)
    hstd trivial ?_ (by beta_reduce; decide)) (by norm_num)
  rintro μ' r hstd' hr0 hrB ⟨rfl, hr⟩
  have hPB5 := PB_set hPB 5 hr0 hrB
  refine Ends.ite' 165 (sfq hPB5 _ _ rfl (by decide) rfl (by decide)) (fun g => ?_) (fun g => ?_)
    (by decide)
  · simp only [Cond.Holds, val_V, val_C, Function.update_self, Nat.cast_one] at g
    have hc : codeArc (ar c.m σ.mem rDE a) (ar c.m σ.mem rDO a) (ar c.m σ.mem rDE b)
        (ar c.m σ.mem rDO b) mf = true := by
      by_contra hc; rw [if_neg hc] at hr; omega
    refine e_set (v := 1) hPB5 rfl (by decide) (by simp) (by decide) ?_
    refine ⟨hstd, by simp, by simp; omega, rfl, by simp [hA, hc]⟩
  · simp only [Cond.Holds, val_V, val_C, Function.update_self, Nat.cast_one] at g
    have hc : ¬ codeArc (ar c.m σ.mem rDE a) (ar c.m σ.mem rDO a) (ar c.m σ.mem rDE b)
        (ar c.m σ.mem rDO b) mf = true := by
      intro hc; rw [if_pos hc] at hr; exact g hr
    have w1 : (rdE rDE (V 2)).val ⟨Function.update σ.loc 5 r, σ.mem⟩ = ar c.m σ.mem rDE a :=
      val_rdE (σ := ⟨Function.update σ.loc 5 r, σ.mem⟩) h4 _ _ a (by simp [h2])
    have w2 : (rdE rDO (V 2)).val ⟨Function.update σ.loc 5 r, σ.mem⟩ = ar c.m σ.mem rDO a :=
      val_rdE (σ := ⟨Function.update σ.loc 5 r, σ.mem⟩) h4 _ _ a (by simp [h2])
    have w3 : (rdE rDE (V 3)).val ⟨Function.update σ.loc 5 r, σ.mem⟩ = ar c.m σ.mem rDE b :=
      val_rdE (σ := ⟨Function.update σ.loc 5 r, σ.mem⟩) h4 _ _ b (by simp [h3])
    have w4 : (rdE rDO (V 3)).val ⟨Function.update σ.loc 5 r, σ.mem⟩ = ar c.m σ.mem rDO b :=
      val_rdE (σ := ⟨Function.update σ.loc 5 r, σ.mem⟩) h4 _ _ b (by simp [h3])
    refine Ends.seq' 100 60 (SpecP.call (testArc_spec c P (ar c.m σ.mem rDE b) (ar c.m σ.mem rDO b)
      (ar c.m σ.mem rDE a) (ar c.m σ.mem rDO a) mf) hP (by omega) (by omega)
      (sf_all hPB5 _ rfl) (by simp only [List.map_cons, List.map_nil, w1, w2, w3, w4, val_V,
        Function.update_apply, h4']; simp)
      (by simp only [List.mem_cons, List.not_mem_nil, or_false]
          rintro z (rfl | rfl | rfl | rfl | rfl) <;> first | exact ar_bnd hstd _ _ | exact hmf)
      hstd trivial ?_ (by beta_reduce; decide)) (by norm_num)
    rintro μ' r2 _ hr0' hrB' ⟨rfl, hr2⟩
    have hPB6 := PB_set hPB5 6 hr0' hrB'
    refine Ends.ite' 50 (sfq hPB6 _ _ rfl (by decide) rfl (by decide)) (fun g2 => ?_)
      (fun g2 => ?_) (by decide)
    · simp only [Cond.Holds, val_V, val_C, Function.update_self, Nat.cast_one] at g2
      have hc2 : codeArc (ar c.m σ.mem rDE b) (ar c.m σ.mem rDO b) (ar c.m σ.mem rDE a)
          (ar c.m σ.mem rDO a) mf = true := by
        by_contra hc2; rw [if_neg hc2] at hr2; omega
      refine e_set (v := 2) hPB6 rfl (by decide) (by simp) (by decide) ?_
      refine ⟨hstd, by simp, by simp; omega, rfl, by simp [hA, hc, hc2]⟩
    · simp only [Cond.Holds, val_V, val_C, Function.update_self, Nat.cast_one] at g2
      have hc2 : ¬ codeArc (ar c.m σ.mem rDE b) (ar c.m σ.mem rDO b) (ar c.m σ.mem rDE a)
          (ar c.m σ.mem rDO a) mf = true := by
        intro hc2; rw [if_pos hc2] at hr2; exact g2 hr2
      refine Ends.skip' ⟨hstd, by simp [h0], by simp [h0]; omega, rfl, ?_⟩
      simp [hA, hc, hc2, h0]
theorem arcProc_spec (c : Ctx) (P : Program) (hP : P[48]? = some testArcB) {n : ℕ}
    (x : AugInstance n) (hx : x.Valid) (hext : M_extRep) (hm : c.m = x.edges.length) (j : ℕ)
    (hj : j < x.edges.length) :
    SpecP c P 2 arcProcB [(j : ℤ)] (St2 c x) (fun _ => 300)
      (fun μ μ' r => μ' = μ ∧ r = arcC x (ej x j hj)) := by
  intro hargs d μ hd hstd hst
  have hB := c.B_ge
  have hcB := c.hB
  have hn0 := n0_le x
  have h4 := hstd.2
  have hPB0 := PB_frame [(j : ℤ)] hargs hstd
  obtain ⟨hu, hv, -⟩ := st_edge hst j hj
  have ha : ((ej x j hj).1 : ℕ) < n0 x := (ej x j hj).1.2
  have hb : ((ej x j hj).2.1 : ℕ) < n0 x := (ej x j hj).2.1.2
  have hjB : (j : ℤ) ≤ c.B := by omega
  have haB : (((ej x j hj).1 : ℕ) : ℤ) ≤ c.B := by omega
  have hbB : (((ej x j hj).2.1 : ℕ) : ℤ) ≤ c.B := by omega
  have hA := arcC_eq hx hext hst j hj
  rw [hu, hv, Int.toNat_natCast, Int.toNat_natCast] at hA
  generalize ((ej x j hj).1 : ℕ) = a at ha haB hu hA
  generalize ((ej x j hj).2.1 : ℕ) = b at hb hbB hv hA
  generalize arcC x (ej x j hj) = R at hA ⊢
  have hmf := ar_bnd hstd rXM j
  generalize hmfd : ar c.m μ rXM j = mf at hmf hA
  unfold arcProcB
  refine Ends.seq' 10 290 (e_set (v := (a : ℤ)) hPB0 rfl (by decide)
    (by rw [val_rdE h4 rXU (V 1) j rfl]; exact hu) (by decide) ?_) (by norm_num)
  have hPB1 := PB_set hPB0 2 (by positivity) haB
  refine Ends.seq' 10 280 (e_set (v := (b : ℤ)) hPB1 rfl (by decide)
    (by rw [val_rdE h4 rXV (V 1) j rfl]; exact hv) (by decide) ?_) (by norm_num)
  have hPB2 := PB_set hPB1 3 (by positivity) hbB
  refine Ends.seq' 10 270 (e_set (v := mf) hPB2 rfl (by decide)
    (by rw [val_rdE h4 rXM (V 1) j rfl]; exact hmfd) (by decide) ?_) (by norm_num)
  have hPB3 := PB_set hPB2 4 hmf.1 hmf.2
  refine Ends.mono' (arc_tail c P hP hPB3 rfl hstd (by simp) (by simp) (by simp) (by simp)
    haB hbB hd hA) le_rfl ?_
  rintro σ' ⟨h1, h2, h3, h5, h6⟩
  exact ⟨h1, h2, h3, h5, h6⟩
end ForgetAlt.FA.ABD
end
section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
namespace ForgetAlt.FA.ABD
open Light ECL ForgetAlt BergeMatching.Core
def brFin : Stmt :=
  .ite (.eq (V 6) (C 0)) .skip (.ite (.eq (V 7) (C 0)) .skip
    (.ite (.eq (addE (V 6) (V 7)) (addE (V 2) (C 2))) (.set 0 (C 1)) .skip))
def brLd : Stmt :=
  .ite (.eq (rdE rXM (V 1)) (C 1)) (.seq (.set 6 (rdE rDO (V 4))) (.set 7 (rdE rDO (V 5))))
    (.seq (.set 6 (rdE rDE (V 4))) (.set 7 (rdE rDE (V 5))))
def brChk : Stmt := .seq (.set 4 (rdE rXU (V 1))) <| .seq (.set 5 (rdE rXV (V 1))) <| .seq brLd brFin
def brProcB : Stmt :=
  .ite (.eq (V 2) (C 0)) .skip
    (.seq (.call 41 [C 0, V 1] 3) (.ite (.eq (V 3) (C 0)) brChk .skip))
section
variable {c : Ctx} {P : Program} {d : ℕ}
theorem brFin_ok {σ : State} (hPB : PB c.B σ) (h0 : σ.loc 0 = 0) {ca cb mn : ℤ}
    (h6 : σ.loc 6 = ca) (h7 : σ.loc 7 = cb) (h2 : σ.loc 2 = mn) :
    Ends c.lim P d brFin σ 30 (BR c σ (decide (ca ≠ 0 ∧ cb ≠ 0 ∧ ca + cb = mn + 2))) := by
  unfold brFin
  refine Ends.ite' 25 (sfq hPB _ _ rfl (by decide) rfl (by decide)) (fun g => ?_) (fun g => ?_)
    (by decide)
  · simp only [Cond.Holds, val_V, val_C, Nat.cast_zero, h6] at g
    exact Ends.skip' (br_skip hPB h0 (by simp [g]))
  · simp only [Cond.Holds, val_V, val_C, Nat.cast_zero, h6] at g
    refine Ends.ite' 20 (sfq hPB _ _ rfl (by decide) rfl (by decide)) (fun g' => ?_)
      (fun g' => ?_) (by decide)
    · simp only [Cond.Holds, val_V, val_C, Nat.cast_zero, h7] at g'
      exact Ends.skip' (br_skip hPB h0 (by simp [g']))
    · simp only [Cond.Holds, val_V, val_C, Nat.cast_zero, h7] at g'
      refine Ends.ite' 10 (sfq hPB _ _ rfl (by decide) rfl (by decide)) (fun g'' => ?_)
        (fun g'' => ?_) (by decide)
      · simp only [Cond.Holds, val_add, val_V, val_C, Nat.cast_ofNat, h6, h7, h2] at g''
        exact Ends.mono' (br_set1 hPB (by simp [g, g', g''])) (by norm_num) (fun _ h => h)
      · simp only [Cond.Holds, val_add, val_V, val_C, Nat.cast_ofNat, h6, h7, h2] at g''
        exact Ends.skip' (br_skip hPB h0 (by simp [g'']))
theorem brLd_ok {σ : State} (hPB : PB c.B σ) (hstd : Std c σ.mem) {j a b : ℕ}
    (h1 : σ.loc 1 = j) (h4 : σ.loc 4 = a) (h5 : σ.loc 5 = b) (hjB : (j : ℤ) ≤ c.B) :
    Ends c.lim P d brLd σ 50 (fun σ' => σ' = ⟨Function.update (Function.update σ.loc 6
      (rcode c σ.mem (ar c.m σ.mem rXM j) a)) 7 (rcode c σ.mem (ar c.m σ.mem rXM j) b), σ.mem⟩) := by
  have hb4 := hstd.2
  unfold brLd
  refine Ends.ite' 25 (sfq hPB _ _ rfl (by decide) rfl (by decide)) (fun g => ?_) (fun g => ?_)
    (by decide)
  · simp only [Cond.Holds, val_rdE hb4 rXM (V 1) j (by rw [val_V, h1]), val_C, Nat.cast_one] at g
    have ra : rcode c σ.mem (ar c.m σ.mem rXM j) a = ar c.m σ.mem rDO a := by simp [rcode, g]
    have rb : rcode c σ.mem (ar c.m σ.mem rXM j) b = ar c.m σ.mem rDO b := by simp [rcode, g]
    rw [ra, rb]
    refine Ends.seq' 12 12 (e_set hPB rfl (by decide) (val_rdE hb4 _ _ a (by rw [val_V, h4]))
      (by decide) ?_) (by norm_num)
    have hPB' := PB_set hPB 6 (ar_bnd hstd rDO a).1 (ar_bnd hstd rDO a).2
    exact e_set hPB' rfl (by decide)
      (val_rdE (σ := ⟨Function.update σ.loc 6 (ar c.m σ.mem rDO a), σ.mem⟩) hb4 _ _ b
        (by simp [h5])) (by decide) rfl
  · simp only [Cond.Holds, val_rdE hb4 rXM (V 1) j (by rw [val_V, h1]), val_C, Nat.cast_one] at g
    have ra : rcode c σ.mem (ar c.m σ.mem rXM j) a = ar c.m σ.mem rDE a := by simp [rcode, g]
    have rb : rcode c σ.mem (ar c.m σ.mem rXM j) b = ar c.m σ.mem rDE b := by simp [rcode, g]
    rw [ra, rb]
    refine Ends.seq' 12 12 (e_set hPB rfl (by decide) (val_rdE hb4 _ _ a (by rw [val_V, h4]))
      (by decide) ?_) (by norm_num)
    have hPB' := PB_set hPB 6 (ar_bnd hstd rDE a).1 (ar_bnd hstd rDE a).2
    exact e_set hPB' rfl (by decide)
      (val_rdE (σ := ⟨Function.update σ.loc 6 (ar c.m σ.mem rDE a), σ.mem⟩) hb4 _ _ b
        (by simp [h5])) (by decide) rfl
end
theorem rcode_bnd {c : Ctx} {μ : ℕ → ℤ} (h : Std c μ) (mf : ℤ) (v : ℕ) :
    0 ≤ rcode c μ mf v ∧ rcode c μ mf v ≤ c.B := by
  unfold rcode; split_ifs
  · exact ar_bnd h _ _
  · exact ar_bnd h _ _
theorem brProc_spec (c : Ctx) (P : Program) (hP48 : P[48]? = some testArcB)
    (hP41 : P[41]? = some arcProcB) {n : ℕ} (x : AugInstance n) (hx : x.Valid)
    (hext : M_extRep) (hm : c.m = x.edges.length) (j : ℕ) (hj : j < x.edges.length) (mn : ℤ)
    (hmn : MnOK x mn) :
    SpecP c P 4 brProcB [(j : ℤ), mn] (St2 c x) (fun _ => 600)
      (fun μ μ' r => μ' = μ ∧ r = brC x (ej x j hj)) := by
  intro hargs d μ hd hstd hst
  have hB := c.B_ge
  have hcB := c.hB
  have hn0 := n0_le x
  have h4 := hstd.2
  have hPB0 := PB_frame [(j : ℤ), mn] hargs hstd
  have hmnB : 0 ≤ mn ∧ mn ≤ c.B := hargs mn (by simp)
  obtain ⟨hu, hv, -⟩ := st_edge hst j hj
  have ha : ((ej x j hj).1 : ℕ) < n0 x := (ej x j hj).1.2
  have hb : ((ej x j hj).2.1 : ℕ) < n0 x := (ej x j hj).2.1.2
  have hjB : (j : ℤ) ≤ c.B := by omega
  have haB : (((ej x j hj).1 : ℕ) : ℤ) ≤ c.B := by omega
  have hbB : (((ej x j hj).2.1 : ℕ) : ℤ) ≤ c.B := by omega
  have hBr := br_code hx hext hst mn hmn j hj
  rw [hu, hv, Int.toNat_natCast, Int.toNat_natCast] at hBr
  have fin : ∀ σ' : State, σ'.mem = μ → PB c.B σ' → σ'.loc 0 = brC x (ej x j hj) →
      Std c σ'.mem ∧ 0 ≤ σ'.loc 0 ∧ σ'.loc 0 ≤ c.B ∧ σ'.mem = μ ∧ σ'.loc 0 = brC x (ej x j hj) :=
    fun σ' hm hp hr => ⟨hm ▸ hstd, (hp.1 0).1, (hp.1 0).2, hm, hr⟩
  unfold brProcB
  refine Ends.ite' 590 (sfq hPB0 _ _ rfl (by decide) rfl (by decide)) (fun g => ?_) (fun g => ?_)
    (by beta_reduce; decide)
  · change mn = ((0 : ℕ) : ℤ) at g
    refine Ends.skip' (fin _ rfl hPB0 ?_)
    rw [hBr]; simp [g]
  · change ¬ mn = ((0 : ℕ) : ℤ) at g
    refine Ends.seq' 320 260 (SpecP.call (arcProc_spec c P hP48 x hx hext hm j hj) hP41
      (by omega) (by omega) (sf_all hPB0 _ rfl) (by simp) (by simpa using hjB.trans' (by omega))
      hstd hst ?_ (by decide)) (by norm_num)
    rintro μ' r _ hr0 hrB ⟨hμ, hr⟩
    subst μ'
    have hPB3 := PB_set hPB0 3 hr0 hrB
    refine Ends.ite' 250 (sfq hPB3 _ _ rfl (by decide) rfl (by decide)) (fun g' => ?_)
      (fun g' => ?_) (by decide)
    · simp only [Cond.Holds, val_V, val_C, Function.update_self, Nat.cast_zero] at g'
      unfold brChk
      refine Ends.seq' 10 200 (e_set (v := (((ej x j hj).1 : ℕ) : ℤ)) hPB3 rfl (by decide)
        (by rw [val_rdE h4 rXU (V 1) j (by simp)]; exact hu) (by decide) ?_) (by norm_num)
      have hPB4 := PB_set hPB3 4 (by positivity) haB
      refine Ends.seq' 10 190 (e_set (v := (((ej x j hj).2.1 : ℕ) : ℤ)) hPB4 rfl (by decide)
        (by rw [val_rdE h4 rXV (V 1) j (by simp)]; exact hv) (by decide) ?_) (by norm_num)
      have hPB5 := PB_set hPB4 5 (by positivity) hbB
      refine Ends.seq' 50 30 (Ends.mono' (brLd_ok (j := j) (a := ((ej x j hj).1 : ℕ))
        (b := ((ej x j hj).2.1 : ℕ)) hPB5 hstd (by simp) (by simp) (by simp) hjB) le_rfl ?_)
        (by norm_num)
      rintro σ' rfl
      have r1 := rcode_bnd hstd (ar c.m μ rXM j) ((ej x j hj).1 : ℕ)
      have r2 := rcode_bnd hstd (ar c.m μ rXM j) ((ej x j hj).2.1 : ℕ)
      have hPB7 := PB_set (PB_set hPB5 6 r1.1 r1.2) 7 r2.1 r2.2
      refine Ends.mono' (brFin_ok (ca := rcode c μ (ar c.m μ rXM j) ((ej x j hj).1 : ℕ))
        (cb := rcode c μ (ar c.m μ rXM j) ((ej x j hj).2.1 : ℕ)) (mn := mn)
        hPB7 (by simp) (by simp) (by simp) (by simp)) le_rfl ?_
      rintro σ'' ⟨hm'', hp'', hr''⟩
      refine fin σ'' hm'' hp'' ?_
      rw [hr'']
      have harc : arcC x (ej x j hj) = 0 := hr ▸ g'
      split_ifs at hBr with hK
      · rw [hBr]; simp [hK.2.2]
      · rw [hBr]
        have hn : ¬ (rcode c μ (ar c.m μ rXM j) ↑(ej x j hj).1 ≠ 0 ∧
            rcode c μ (ar c.m μ rXM j) ↑(ej x j hj).2.1 ≠ 0 ∧
            rcode c μ (ar c.m μ rXM j) ↑(ej x j hj).1 + rcode c μ (ar c.m μ rXM j) ↑(ej x j hj).2.1
              = mn + 2) := fun h' => hK ⟨by simpa using g, harc, h'⟩
        rw [decide_eq_false hn]; rfl
    · simp only [Cond.Holds, val_V, val_C, Function.update_self, Nat.cast_zero] at g'
      refine Ends.skip' (fin _ rfl hPB3 ?_)
      simp only [Function.update_apply]
      split_ifs at hBr with hK
      · exact absurd (hr.trans hK.2.1) g'
      · rw [hBr]; simp
end ForgetAlt.FA.ABD
end
section
set_option autoImplicit false
namespace ForgetAlt.FA.ABD
open Light ECL ForgetAlt BergeMatching.Core
variable {c : Ctx} {n : ℕ} {x : AugInstance n}
theorem St2_transfer {μ μ' : ℕ → ℤ} (hh : ∀ k, 2 ≤ k → k ≤ 7 → μ' k = μ k)
    (ha : ∀ r, r ≤ 18 → ∀ i, ar c.m μ' r i = ar c.m μ r i) (h : St2 c x μ) : St2 c x μ' := by
  have e : ∀ r, r ≤ 18 → ar c.m μ' r = ar c.m μ r := fun r hr => funext (ha r hr)
  unfold St2 St1 at *
  rw [hh 2 (by norm_num) (by norm_num), hh 3 (by norm_num) (by norm_num),
    hh 4 (by norm_num) (by norm_num), hh 5 (by norm_num) (by norm_num),
    hh 6 (by norm_num) (by norm_num), hh 7 (by norm_num) (by norm_num),
    e rINV (by decide), e rMATE (by decide), e rXU (by decide), e rXV (by decide),
    e rXM (by decide), e rXP (by decide), e rDEG (by decide), e rSTART (by decide),
    e rADJ (by decide), e rDE (by decide), e rDO (by decide), e rPAR (by decide)]
  exact h
theorem same_hdr {hs rs : List ℕ} {extra : ℕ → Prop} {μ μ' : ℕ → ℤ}
    (hs' : Same c hs rs extra μ μ') {k : ℕ} (hk : k ∉ hs) (hk2 : k < 200)
    (hex : ¬ extra k) : μ' k = μ k :=
  hs' k hk (fun r _ i h => by have := @cell_ge c.m r i; omega) hex
theorem same_ar {hs rs : List ℕ} {extra : ℕ → Prop} {μ μ' : ℕ → ℤ}
    (hs' : Same c hs rs extra μ μ') (hhs : ∀ k ∈ hs, k < 200) (hrs : ∀ r ∈ rs, r < 64)
    {r : ℕ} (hr : r < 64) (hr' : r ∉ rs) (i : ℕ) (hex : ¬ extra (cell c.m r i)) :
    ar c.m μ' r i = ar c.m μ r i := by
  refine hs' _ (fun h => ?_) (fun r' hr'' i' h => ?_) hex
  · have := hhs _ h; have := @cell_ge c.m r i; omega
  · have := (cell_inj hr (hrs r' hr'') h).1; subst this; exact hr' hr''
def SmallFrame (hs rs : List ℕ) (extra : ℕ → Prop) (c : Ctx) : Prop :=
  (∀ k ∈ hs, 8 ≤ k ∧ k < 64) ∧ (∀ r ∈ rs, 19 ≤ r ∧ r < 64) ∧
    ∀ a, extra a → ∃ i, a = cell c.m rSTG i
theorem St2_of_same {hs rs : List ℕ} {extra : ℕ → Prop} {μ μ' : ℕ → ℤ}
    (hf : SmallFrame hs rs extra c) (hs' : Same c hs rs extra μ μ') (h : St2 c x μ) :
    St2 c x μ' := by
  obtain ⟨h1, h2, h3⟩ := hf
  refine St2_transfer (fun k hk hk' => same_hdr hs' (fun hm => by have := h1 k hm; omega) (by omega)
    (fun he => ?_)) (fun r hr i => same_ar hs' (fun k hk => by have := h1 k hk; omega)
      (fun r hr => (h2 r hr).2) (by omega) (fun hm => by have := h2 r hm; omega) i (fun he => ?_)) h
  · obtain ⟨i, rfl⟩ := h3 k he; have := @cell_ge c.m rSTG i; omega
  · obtain ⟨i', hi'⟩ := h3 _ he
    have := (cell_inj (by omega) (by decide) hi').1
    simp [rSTG] at this; omega
end ForgetAlt.FA.ABD
end
section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
namespace ForgetAlt.FA.ABD
open Light ECL ForgetAlt BergeMatching.Core
def minBody : Stmt := .ite (.eq (rdE rMATE (V 1)) (C 0))
  (.ite (.eq (rdE rDO (V 1)) (C 0)) .skip
    (.ite (.eq (V 2) (C 0)) (.set 2 (rdE rDO (V 1)))
      (.ite (.lt (rdE rDO (V 1)) (V 2)) (.set 2 (rdE rDO (V 1))) .skip)))
  .skip
def minB : Stmt := .seq (forL 1 (C 0) (hdE 5) minBody) (.set 0 (V 2))
def MinInv (c : Ctx) (μ : ℕ → ℤ) (k : ℕ) (mn : ℤ) : Prop :=
  (mn = 0 ∧ ∀ u < k, ar c.m μ rMATE u = 0 → ar c.m μ rDO u = 0) ∨
  (mn ≠ 0 ∧ (∃ u < k, ar c.m μ rMATE u = 0 ∧ ar c.m μ rDO u = mn) ∧
    ∀ u < k, ar c.m μ rMATE u = 0 → ar c.m μ rDO u ≠ 0 → mn ≤ ar c.m μ rDO u)
def newMn (mate dO mn : ℤ) : ℤ :=
  if mate = 0 then (if dO = 0 then mn else if mn = 0 then dO else if dO < mn then dO else mn)
  else mn
theorem newMn_bnd {B mate dO mn : ℤ} (h1 : 0 ≤ dO ∧ dO ≤ B) (h2 : 0 ≤ mn ∧ mn ≤ B) :
    0 ≤ newMn mate dO mn ∧ newMn mate dO mn ≤ B := by
  unfold newMn; split_ifs <;> assumption
theorem minInv_zero (c : Ctx) (μ : ℕ → ℤ) : MinInv c μ 0 0 :=
  Or.inl ⟨rfl, fun u hu => absurd hu (Nat.not_lt_zero _)⟩
theorem minInv_step {c : Ctx} {μ : ℕ → ℤ} {j : ℕ} {mn : ℤ} (hI : MinInv c μ j mn) :
    MinInv c μ (j + 1) (newMn (ar c.m μ rMATE j) (ar c.m μ rDO j) mn) := by
  unfold newMn
  by_cases hm : ar c.m μ rMATE j = 0
  · rw [if_pos hm]
    by_cases hz : ar c.m μ rDO j = 0
    · rw [if_pos hz]
      rcases hI with ⟨h0, hall⟩ | ⟨hne, ⟨w, hw, hw1, hw2⟩, hmin⟩
      · refine Or.inl ⟨h0, fun u hu hmu => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hu | rfl
        · exact hall u hu hmu
        · exact hz
      · refine Or.inr ⟨hne, ⟨w, by omega, hw1, hw2⟩, fun u hu hmu hdu => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hu | rfl
        · exact hmin u hu hmu hdu
        · exact absurd hz hdu
    · rw [if_neg hz]
      by_cases h0 : mn = 0
      · rw [if_pos h0]
        refine Or.inr ⟨hz, ⟨j, by omega, hm, rfl⟩, fun u hu hmu hdu => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hu | rfl
        · rcases hI with ⟨_, hall⟩ | ⟨hne, _, _⟩
          · exact absurd (hall u hu hmu) hdu
          · exact absurd h0 hne
        · exact le_rfl
      · rw [if_neg h0]
        rcases hI with ⟨h0', _⟩ | ⟨hne, ⟨w, hw, hw1, hw2⟩, hmin⟩
        · exact absurd h0' h0
        by_cases hlt : ar c.m μ rDO j < mn
        · rw [if_pos hlt]
          refine Or.inr ⟨hz, ⟨j, by omega, hm, rfl⟩, fun u hu hmu hdu => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hu | rfl
          · have := hmin u hu hmu hdu; omega
          · exact le_rfl
        · rw [if_neg hlt]
          refine Or.inr ⟨hne, ⟨w, by omega, hw1, hw2⟩, fun u hu hmu hdu => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hu | rfl
          · exact hmin u hu hmu hdu
          · omega
  · rw [if_neg hm]
    rcases hI with ⟨h0, hall⟩ | ⟨hne, ⟨w, hw, hw1, hw2⟩, hmin⟩
    · refine Or.inl ⟨h0, fun u hu hmu => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hu | rfl
      · exact hall u hu hmu
      · exact absurd hmu hm
    · refine Or.inr ⟨hne, ⟨w, by omega, hw1, hw2⟩, fun u hu hmu hdu => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hu | rfl
      · exact hmin u hu hmu hdu
      · exact absurd hmu hm
section
variable {c : Ctx} {P : Program} {d : ℕ}
theorem minBody_ok {σ : State} {j : ℕ} (hPB : PB c.B σ) (hstd : Std c σ.mem) (h1 : σ.loc 1 = j)
    (hjB : (j : ℤ) ≤ c.B) :
    Ends c.lim P d minBody σ 100 (fun σ' => σ'.mem = σ.mem ∧
      σ'.loc = Function.update σ.loc 2
        (newMn (ar c.m σ.mem rMATE j) (ar c.m σ.mem rDO j) (σ.loc 2))) := by
  have h4 := hstd.2
  have vM : (rdE rMATE (V 1)).val σ = ar c.m σ.mem rMATE j := val_rdE h4 _ _ j (by rw [val_V, h1])
  have vD : (rdE rDO (V 1)).val σ = ar c.m σ.mem rDO j := val_rdE h4 _ _ j (by rw [val_V, h1])
  unfold minBody
  refine Ends.ite' 85 (sfq hPB _ _ rfl (by decide) rfl (by decide)) (fun g => ?_) (fun g => ?_)
    (by decide)
  · simp only [Cond.Holds, vM, val_C, Nat.cast_zero] at g
    refine Ends.ite' 70 (sfq hPB _ _ rfl (by decide) rfl (by decide)) (fun g1 => ?_)
      (fun g1 => ?_) (by decide)
    · simp only [Cond.Holds, vD, val_C, Nat.cast_zero] at g1
      exact Ends.skip' ⟨rfl, by simp [newMn, g, g1]⟩
    · simp only [Cond.Holds, vD, val_C, Nat.cast_zero] at g1
      refine Ends.ite' 55 (sfq hPB _ _ rfl (by decide) rfl (by decide)) (fun g2 => ?_)
        (fun g2 => ?_) (by decide)
      · simp only [Cond.Holds, val_V, val_C, Nat.cast_zero] at g2
        exact e_set hPB rfl (by decide) vD (by decide) ⟨rfl, by simp [newMn, g, g1, g2]⟩
      · simp only [Cond.Holds, val_V, val_C, Nat.cast_zero] at g2
        refine Ends.ite' 30 (sfl hPB _ _ rfl (by decide) rfl (by decide)) (fun g3 => ?_)
          (fun g3 => ?_) (by decide)
        · simp only [Cond.Holds, vD, val_V] at g3
          exact e_set hPB rfl (by decide) vD (by decide) ⟨rfl, by simp [newMn, g, g1, g2, g3]⟩
        · simp only [Cond.Holds, vD, val_V] at g3
          exact Ends.skip' ⟨rfl, by simp [newMn, g, g1, g2, g3]⟩
  · simp only [Cond.Holds, vM, val_C, Nat.cast_zero] at g
    exact Ends.skip' ⟨rfl, by simp [newMn, g]⟩
end
theorem minProc_spec (c : Ctx) (P : Program) {n : ℕ} (x : AugInstance n)
    (hm : c.m = x.edges.length) :
    SpecP c P 0 minB [] (St2 c x) (fun _ => 300 * (c.m + 1))
      (fun μ μ' r => μ' = μ ∧ MinRes c x μ r) := by
  intro hargs d μ hd hstd hst
  have hB := c.B_ge
  have hcB := c.hB
  have hn0 := n0_le x
  have h5 := st_n0 hst
  have hPB0 := PB_frame [] hargs hstd
  let I : ℕ → State → Prop := fun j σ' =>
    σ'.mem = μ ∧ σ'.loc 1 = j ∧ σ'.loc 0 = 0 ∧ PB c.B σ' ∧ MinInv c μ j (σ'.loc 2)
  unfold minB
  refine Ends.seq' (250 * (c.m + 1)) 10 (Ends.forL' 0 (n0 x) (Nat.zero_le _) I (fun _ => 100)
    (sfe hPB0 _ rfl (by decide)) (by simp) ?_ ?_ ?_ ?_ ?_ ?_)
    (by show 250 * (c.m + 1) + 10 ≤ 300 * (c.m + 1); omega)
  · refine ⟨rfl, by simp, by simp, PB_set hPB0 1 (by simp) (by simp; omega), ?_⟩
    have : (Function.update (frame [0]) 1 ((0 : ℕ) : ℤ)) 2 = 0 := by simp [frame]
    simp only [this]; exact minInv_zero c μ
  · intro j σ' _ hj ⟨hm', h1, h0, hp, hI⟩
    refine ⟨h1, sfe hp _ rfl (by decide), ?_⟩
    simp only [val_hdE, hm', h5]
  · intro j σ' _ hj _
    exact c.small_word (by push_cast; omega)
  · intro j σ' _ hj ⟨hm', h1, h0, hp, hI⟩
    have hstd' : Std c σ'.mem := hm' ▸ hstd
    refine Ends.mono' (minBody_ok hp hstd' h1 (by push_cast; omega)) le_rfl ?_
    rintro σ'' ⟨hm'', hl⟩
    rw [hm'] at hl
    have hnb := newMn_bnd (mate := ar c.m μ rMATE j) (ar_bnd hstd rDO j) (hp.1 2)
    have hPB'' : PB c.B σ'' := ⟨by rw [hl]; exact locs_update hp.1 2 hnb.1 hnb.2,
      hm''.trans hm' ▸ hstd.1⟩
    refine ⟨by rw [hl]; simp [h1], hm''.trans hm', by simp, by simp [hl, h0],
      PB_set hPB'' 1 (by positivity) (by push_cast; omega), ?_⟩
    have : (2 : ℕ) ≠ 1 := by decide
    show MinInv c μ (j + 1) (Function.update σ''.loc 1 ((j : ℤ) + 1) 2)
    rw [Function.update_of_ne this, hl, Function.update_self]
    exact minInv_step hI
  · intro σ' ⟨hm', h1, h0, hp, hI⟩
    refine e_set hp rfl (by decide) rfl (by decide) ?_
    refine ⟨hm' ▸ hstd, by simpa using (hp.1 2).1, by simpa using (hp.1 2).2, hm', ?_⟩
    simp only [Function.update_self]
    exact hI
  · simp only [Finset.sum_const, Nat.card_Ico, smul_eq_mul, C, hdE, Expr.cost, Nat.sub_zero]
    rw [hm]; nlinarith
end ForgetAlt.FA.ABD
end
section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
namespace ForgetAlt.FA.ABD
open Light ECL ForgetAlt BergeMatching.Core
def jBody : Stmt := .ite (.lt (V 1) (addE (hdE 5) (C 1)))
  (.seq (.set 1 (mulE (C 2) (V 1))) (.set 2 (addE (V 2) (C 1)))) .skip
def jB : Stmt := .seq (.set 1 (C 1)) (.seq (forL 3 (C 0) (addE (hdE 5) (C 1)) jBody) (.set 0 (V 2)))
theorem jProc_spec (c : Ctx) (P : Program) {n : ℕ} (x : AugInstance n)
    (hm : c.m = x.edges.length) :
    SpecP c P 0 jB [] (St2 c x) (fun _ => 300 * (c.m + 1))
      (fun μ μ' r => μ' = μ ∧ ∃ J : ℕ, r = J ∧ n0 x + 1 ≤ 2 ^ J ∧ 2 ^ J ≤ 2 * n0 x + 2) := by
  intro hargs d μ hd hstd hst
  have hB := c.B_ge
  have hcB := c.hB
  have hn0 := n0_le x
  have h5 := st_n0 hst
  have hPB0 := PB_frame [] hargs hstd
  let I : ℕ → State → Prop := fun i σ' =>
    σ'.mem = μ ∧ σ'.loc 3 = i ∧ σ'.loc 0 = 0 ∧ PB c.B σ' ∧ ∃ J : ℕ, σ'.loc 2 = J ∧
      σ'.loc 1 = 2 ^ J ∧ 2 ^ J ≤ 2 * n0 x + 2 ∧ (n0 x + 1 ≤ 2 ^ J ∨ J = i)
  unfold jB
  refine Ends.seq' 2 (290 * (c.m + 1)) (e_set (v := 1) hPB0 rfl (by decide) (by simp) (by decide) ?_)
    (by show 2 + 290 * (c.m + 1) ≤ 300 * (c.m + 1); omega)
  have hPB1 := PB_set hPB0 1 (v := 1) (by norm_num) (by omega)
  refine Ends.seq' (200 * (c.m + 1)) 10 (Ends.forL' 0 (n0 x + 1) (Nat.zero_le _) I (fun _ => 40)
    (sfe hPB1 _ rfl (by decide)) (by simp) ?_ ?_ ?_ ?_ ?_ ?_) (by omega)
  · refine ⟨rfl, by simp, by simp [frame], PB_set hPB1 3 (by simp) (by simp; omega), 0,
      by simp [frame], by simp, by simp, Or.inr rfl⟩
  · intro i σ' _ hi ⟨hm', h3, h0, hp, _⟩
    refine ⟨h3, sfe hp _ rfl (by decide), ?_⟩
    simp only [val_add, val_hdE, val_C, hm', h5]; push_cast; ring
  · intro i σ' _ hi _
    exact c.small_word (by push_cast; omega)
  · intro i σ' _ hi ⟨hm', h3, h0, hp, J, h2, h1, hJ, hor⟩
    have hJB : (2 : ℤ) ^ J ≤ 2 * n0 x + 2 := by exact_mod_cast hJ
    have hJle : J ≤ 2 ^ J := (Nat.lt_two_pow_self).le
    unfold jBody
    refine Ends.ite' 30 (sfl hp _ _ rfl (by decide) rfl (by decide)) (fun g => ?_) (fun g => ?_)
      (by decide)
    · simp only [Cond.Holds, val_V, val_add, val_hdE, val_C, hm', h5, h1] at g
      have g' : 2 ^ J < n0 x + 1 := by exact_mod_cast g
      refine Ends.seq' 6 6 (e_set (v := 2 ^ (J + 1)) hp rfl (by decide)
        (by simp [h1, pow_succ]; ring) (by decide) ?_) (by norm_num)
      have hp1 := PB_set hp 1 (v := 2 ^ (J + 1)) (by positivity) (by
        have : (2 : ℤ) ^ (J + 1) ≤ 2 * n0 x + 2 := by
          have : 2 ^ (J + 1) ≤ 2 * n0 x + 2 := by rw [pow_succ]; omega
          exact_mod_cast this
        omega)
      refine e_set (v := (J : ℤ) + 1) hp1 rfl (by decide) (by simp [h2]) (by decide) ?_
      refine ⟨by simp [h3], ?_⟩
      refine ⟨hm', by simp, by simp [h0], PB_set (PB_set hp1 2 (by positivity) (by
        have : J + 1 ≤ 2 * n0 x + 2 := by
          have : 2 ^ (J + 1) ≤ 2 * n0 x + 2 := by rw [pow_succ]; omega
          have := (Nat.lt_two_pow_self (n := J + 1)).le; omega
        push_cast; omega)) 3 (by positivity) (by push_cast; omega), J + 1, by simp, by simp,
        by rw [pow_succ]; omega, Or.inr (by omega)⟩
    · simp only [Cond.Holds, val_V, val_add, val_hdE, val_C, hm', h5, h1] at g
      have g' : ¬ 2 ^ J < n0 x + 1 := by exact_mod_cast g
      refine Ends.skip' ⟨by rw [h3], hm', by simp, by simp [h0], PB_set hp 3 (by positivity)
        (by push_cast; omega), J, by simp [h2], by simp [h1], hJ, Or.inl (by omega)⟩
  · intro σ' ⟨hm', h3, h0, hp, J, h2, h1, hJ, hor⟩
    refine e_set hp rfl (by decide) rfl (by decide) ?_
    refine ⟨hm' ▸ hstd, by simpa using (hp.1 2).1, by simpa using (hp.1 2).2, hm', J,
      by simpa using h2, ?_, hJ⟩
    rcases hor with h | h
    · exact h
    · subst h; have := Nat.lt_two_pow_self (n := n0 x + 1); omega
  · simp only [Finset.sum_const, Nat.card_Ico, smul_eq_mul, C, hdE, addE, Expr.cost, Nat.sub_zero]
    rw [hm]; nlinarith
def stgR (c : Ctx) (lo hi : ℕ) (a : ℕ) : Prop := ∃ i, lo ≤ i ∧ i < hi ∧ a = cell c.m rSTG i
def flagBody : Stmt := .ite (.eq (rdE rMATE (V 2)) (C 0))
  (wr rSTG (addE (V 1) (V 2)) (C 1)) (wr rSTG (addE (V 1) (V 2)) (C 0))
def flagB : Stmt := forL 2 (C 0) (hdE 5) flagBody
theorem stgR_cell {c : Ctx} {lo hi i : ℕ} (h : stgR c lo hi (cell c.m rSTG i)) : lo ≤ i ∧ i < hi := by
  obtain ⟨i', h1, h2, h3⟩ := h
  have := (cell_inj (by decide) (by decide) h3).2
  subst this; exact ⟨h1, h2⟩
theorem not_stgR_cell {c : Ctx} {lo hi r i : ℕ} (hr : r < 64) (hr' : r ≠ rSTG) :
    ¬ stgR c lo hi (cell c.m r i) := by
  rintro ⟨i', -, -, h3⟩
  exact hr' (cell_inj hr (by decide) h3).1
theorem flagLoop_spec (c : Ctx) (P : Program) {n : ℕ} (x : AugInstance n)
    (hm : c.m = x.edges.length) (base : ℕ) (hbase : base ≤ 4 * c.m + 4) :
    SpecP c P 0 flagB [(base : ℤ)] (St2 c x) (fun _ => 200 * (c.m + 1))
      (fun μ μ' _ => Same c [] [] (stgR c base (base + n0 x)) μ μ' ∧
        ∀ u < n0 x, ar c.m μ' rSTG (base + u) = if ar c.m μ rMATE u = 0 then 1 else 0) := by
  intro hargs d μ hd hstd hst
  have hB := c.B_ge
  have hcB := c.hB
  have hn0 := n0_le x
  have h5 := st_n0 hst
  have hPB0 := PB_frame [(base : ℤ)] hargs hstd
  let I : ℕ → State → Prop := fun u σ' =>
    σ'.loc 1 = base ∧ σ'.loc 2 = u ∧ σ'.loc 0 = 0 ∧ PB c.B σ' ∧ Std c σ'.mem ∧
      Same c [] [] (stgR c base (base + u)) μ σ'.mem ∧
      ∀ v < u, ar c.m σ'.mem rSTG (base + v) = if ar c.m μ rMATE v = 0 then 1 else 0
  unfold flagB
  refine Ends.forL' 0 (n0 x) (Nat.zero_le _) I (fun _ => 60)
    (sfe hPB0 _ rfl (by decide)) (by simp) ?_ ?_ ?_ ?_ ?_ ?_
  · exact ⟨by simp, by simp, by simp [frame], PB_set hPB0 2 (by simp) (by simp; omega), hstd,
      Same.refl _ _ _ _ _, fun v hv => absurd hv (Nat.not_lt_zero _)⟩
  · intro u σ' _ hu ⟨h1, h2, h0, hp, hs, hsame, hdone⟩
    refine ⟨h2, sfe hp _ rfl (by decide), ?_⟩
    have : σ'.mem 5 = μ 5 := same_hdr hsame (by simp) (by norm_num)
      (fun ⟨i, _, _, h⟩ => by have := @cell_ge c.m rSTG i; omega)
    simp only [val_hdE, this, h5]
  · intro u σ' _ hu _
    exact c.small_word (by push_cast; omega)
  · intro u σ' _ hu ⟨h1, h2, h0, hp, hs, hsame, hdone⟩
    have h4 := hs.2
    have hM : ar c.m σ'.mem rMATE u = ar c.m μ rMATE u :=
      same_ar hsame (by simp) (by simp) (by decide) (by simp) u (not_stgR_cell (by decide) (by decide))
    have vM : (rdE rMATE (V 2)).val σ' = ar c.m μ rMATE u := by
      rw [val_rdE h4 _ _ u (by rw [val_V, h2]), hM]
    have hidx : (addE (V 1) (V 2)).val σ' = ((base + u : ℕ) : ℤ) := by simp [h1, h2]
    have hiB : ((base + u : ℕ) : ℤ) ≤ c.B := by push_cast; omega
    have post : ∀ w : ℤ, 0 ≤ w → w ≤ 1 → w = (if ar c.m μ rMATE u = 0 then 1 else 0) →
        (fun σ'' : State => σ''.loc 2 = u ∧ I (u + 1)
          { σ'' with loc := Function.update σ''.loc 2 ((u : ℤ) + 1) })
        ⟨σ'.loc, Function.update σ'.mem (cell c.m rSTG (base + u)) w⟩ := by
      intro w hw0 hw1 hw
      refine ⟨h2, by simp [h1], by simp, by simp [h0], PB_set (PB_store hp _ hw0 (by omega)) 2
        (by positivity) (by push_cast; omega), Std.store_arr hs hw0 (by omega), ?_, ?_⟩
      · exact (hsame.mono (by simp) (by simp) (fun a ⟨i, hi1, hi2, hi3⟩ =>
          ⟨i, hi1, by omega, hi3⟩)).trans (Same.store_extra ⟨base + u, by omega, by omega, rfl⟩ _ _)
      · intro v hv
        rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hv | rfl
        · rw [ar_update_ne (by decide) (by decide) _ _ (Or.inr (by omega))]; exact hdone v hv
        · rw [ar_update_same]; exact hw
    unfold flagBody
    refine Ends.ite' 40 (sfq hp _ _ rfl (by decide) rfl (by decide)) (fun g => ?_) (fun g => ?_)
      (by decide)
    · simp only [Cond.Holds, vM, val_C, Nat.cast_zero] at g
      exact e_wr (by decide) hp h4 rfl (by decide) rfl (by decide) hidx hiB (w := 1) (by simp)
        (by decide) (post 1 (by norm_num) le_rfl (by simp [g]))
    · simp only [Cond.Holds, vM, val_C, Nat.cast_zero] at g
      exact e_wr (by decide) hp h4 rfl (by decide) rfl (by decide) hidx hiB (w := 0) (by simp)
        (by decide) (post 0 le_rfl (by norm_num) (by simp [g]))
  · intro σ' ⟨h1, h2, h0, hp, hs, hsame, hdone⟩
    exact ⟨hs, by rw [h0], by rw [h0]; omega, hsame, hdone⟩
  · simp only [Finset.sum_const, Nat.card_Ico, smul_eq_mul, C, hdE, Expr.cost, Nat.sub_zero]
    beta_reduce; rw [hm]; nlinarith
end ForgetAlt.FA.ABD
end
section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
namespace ForgetAlt.FA.ABD
open Light ECL ForgetAlt BergeMatching.Core
def wrP (off : Expr) (cnt : ℕ) (e1 e2 : Expr) : Stmt :=
  .seq (wr rSTG (addE off (mulE (C 2) (V cnt))) e1)
    (.seq (wr rSTG (addE (addE off (mulE (C 2) (V cnt))) (C 1)) e2)
      (.set cnt (addE (V cnt) (C 1))))
section
variable {c : Ctx} {P : Program} {d : ℕ}
theorem wrP_ok {σ : State} {off e1 e2 : Expr} {cnt o k : ℕ} {v1 v2 : ℤ} {T : ℕ}
    (hPB : PB c.B σ) (hstd : Std c σ.mem) (hoff : ∀ μ', off.val ⟨σ.loc, μ'⟩ = o)
    (hk : σ.loc cnt = k)
    (ha1 : (A rSTG (addE off (mulE (C 2) (V cnt)))).faOK = true)
    (ha1' : (A rSTG (addE off (mulE (C 2) (V cnt)))).cmax ≤ 2048)
    (ha2 : (A rSTG (addE (addE off (mulE (C 2) (V cnt))) (C 1))).faOK = true)
    (ha2' : (A rSTG (addE (addE off (mulE (C 2) (V cnt))) (C 1))).cmax ≤ 2048)
    (he1 : e1.faOK = true) (he1' : e1.cmax ≤ 2048) (he2 : e2.faOK = true) (he2' : e2.cmax ≤ 2048)
    (hv1 : e1.val σ = v1) (hv2 : e2.val ⟨σ.loc, Function.update σ.mem (cell c.m rSTG (o + 2 * k)) v1⟩ = v2)
    (hb1 : 0 ≤ v1 ∧ v1 ≤ c.B) (hb2 : 0 ≤ v2 ∧ v2 ≤ c.B) (hiB : ((o + 2 * k + 1 : ℕ) : ℤ) ≤ c.B)
    (hT : (A rSTG (addE off (mulE (C 2) (V cnt)))).cost + e1.cost + 1 +
      ((A rSTG (addE (addE off (mulE (C 2) (V cnt))) (C 1))).cost + e2.cost + 1 +
        ((addE (V cnt) (C 1)).cost + 1)) ≤ T) :
    Ends c.lim P d (wrP off cnt e1 e2) σ T (fun σ' => σ' =
      ⟨Function.update σ.loc cnt ((k : ℤ) + 1),
        Function.update (Function.update σ.mem (cell c.m rSTG (o + 2 * k)) v1)
          (cell c.m rSTG (o + 2 * k + 1)) v2⟩) := by
  have h4 := hstd.2
  unfold wrP
  refine Ends.seq' _ _ (e_wr (by decide) hPB h4 ha1 ha1' he1 he1' (i := o + 2 * k)
    (by simp [hoff, hk]) (by push_cast at hiB ⊢; omega) hv1 le_rfl ?_) hT
  have hPB1 := PB_store hPB (cell c.m rSTG (o + 2 * k)) hb1.1 hb1.2
  have hstd1 := Std.store_arr (r := rSTG) (i := o + 2 * k) hstd hb1.1 hb1.2
  refine Ends.seq' _ _ (e_wr (by decide) hPB1 hstd1.2 ha2 ha2' he2 he2' (i := o + 2 * k + 1)
    (by simp [hoff, hk]) hiB hv2 le_rfl ?_) le_rfl
  have hPB2 := PB_store hPB1 (cell c.m rSTG (o + 2 * k + 1)) hb2.1 hb2.2
  exact e_set hPB2 rfl (by simp [Expr.cmax, addE, V, C]) (by simp [hk]) le_rfl rfl
end
theorem val_rdE_upd {c : Ctx} {l : ℕ → ℤ} {μ : ℕ → ℤ} (h4 : μ 4 = (BASE c.m : ℤ)) {r k : ℕ}
    {w : ℤ} {r' : ℕ} {e : Expr} {i : ℕ}
    (hi : e.val ⟨l, Function.update μ (cell c.m r k) w⟩ = i) (hr : r < 64) (hr' : r' < 64)
    (hne : r' ≠ r) : (rdE r' e).val ⟨l, Function.update μ (cell c.m r k) w⟩ = ar c.m μ r' i := by
  have h4' : (Function.update μ (cell c.m r k) w) 4 = (BASE c.m : ℤ) := by
    rw [Function.update_of_ne (by have := @cell_ge c.m r k; omega)]; exact h4
  rw [val_rdE (σ := ⟨l, Function.update μ (cell c.m r k) w⟩) h4' r' e i hi,
    ar_update_ne hr hr' _ _ (Or.inl hne)]
def PairsAt (c : Ctx) (μ : ℕ → ℤ) (o : ℕ) {N : ℕ} (L : List (Fin N × Fin N)) : Prop :=
  ∀ i (h : i < L.length), ar c.m μ rSTG (o + 2 * i) = ((L[i].1 : ℕ) : ℤ) ∧
    ar c.m μ rSTG (o + 2 * i + 1) = ((L[i].2 : ℕ) : ℤ)
theorem pairsAt_nil (c : Ctx) (μ : ℕ → ℤ) (o N : ℕ) : PairsAt c μ o ([] : List (Fin N × Fin N)) :=
  fun i h => absurd h (Nat.not_lt_zero _)
theorem pairsAt_snoc {c : Ctx} {μ : ℕ → ℤ} {o N : ℕ} {L : List (Fin N × Fin N)}
    (h : PairsAt c μ o L) (p : Fin N × Fin N) :
    PairsAt c (Function.update (Function.update μ (cell c.m rSTG (o + 2 * L.length)) ((p.1 : ℕ) : ℤ))
      (cell c.m rSTG (o + 2 * L.length + 1)) ((p.2 : ℕ) : ℤ)) o (L ++ [p]) := by
  intro i hi
  simp only [List.length_append, List.length_singleton] at hi
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
  · rw [ar_update_ne (by decide) (by decide) _ _ (Or.inr (by omega)),
      ar_update_ne (by decide) (by decide) _ _ (Or.inr (by omega)),
      ar_update_ne (by decide) (by decide) _ _ (Or.inr (by omega)),
      ar_update_ne (by decide) (by decide) _ _ (Or.inr (by omega)), List.getElem_append_left hi]
    exact h i hi
  · rw [ar_update_ne (by decide) (by decide) _ _ (Or.inr (by omega)), ar_update_same,
      ar_update_same]
    simp
theorem pairsAt_mono {c : Ctx} {μ μ' : ℕ → ℤ} {o N : ℕ} {L : List (Fin N × Fin N)}
    (h : PairsAt c μ o L) (hs : ∀ i, o ≤ i → i < o + 2 * L.length → ar c.m μ' rSTG i = ar c.m μ rSTG i) :
    PairsAt c μ' o L := by
  intro i hi
  rw [hs _ (by omega) (by omega), hs _ (by omega) (by omega)]
  exact h i hi
theorem filterMap_take_succ {α β : Type} (l : List α) (f : α → Option β) (j : ℕ)
    (hj : j < l.length) :
    (l.take (j + 1)).filterMap f = (l.take j).filterMap f ++ (f l[j]).toList := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj, List.filterMap_append]
  congr 1
theorem length_filterMap_take_le {α β : Type} (l : List α) (f : α → Option β) (j : ℕ) :
    ((l.take j).filterMap f).length ≤ j :=
  (List.length_filterMap_le _ _).trans (List.length_take_le _ _)
end ForgetAlt.FA.ABD
end
section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
namespace ForgetAlt.FA.ABD
open Light ECL ForgetAlt BergeMatching.Core
def arcBody : Stmt := .seq (.call 41 [C 0, V 1] 3)
  (.ite (.eq (V 3) (C 1)) (wrP (C 2) 2 (rdE rXU (V 1)) (rdE rXV (V 1)))
    (.ite (.eq (V 3) (C 2)) (wrP (C 2) 2 (rdE rXV (V 1)) (rdE rXU (V 1))) .skip))
def arcLoopB : Stmt := .seq (forL 1 (C 0) (hdE 3) arcBody) (.set 0 (V 2))
noncomputable def arcsUpTo {n : ℕ} (x : AugInstance n) (j : ℕ) : List (Fin (n0 x) × Fin (n0 x)) :=
  ((x0 x).edges.take j).filterMap (arcOf x)
theorem arcsUpTo_succ {n : ℕ} (x : AugInstance n) (j : ℕ) (hj : j < x.edges.length) :
    arcsUpTo x (j + 1) = arcsUpTo x j ++ (arcOf x (ej x j hj)).toList :=
  filterMap_take_succ _ _ j _
theorem arcsUpTo_all {n : ℕ} (x : AugInstance n) :
    arcsUpTo x x.edges.length = (dpInst x).arcs := by
  unfold arcsUpTo; rw [← x0_len, List.take_length]; rfl
theorem arcsUpTo_len {n : ℕ} (x : AugInstance n) (j : ℕ) : (arcsUpTo x j).length ≤ j :=
  length_filterMap_take_le _ _ _
set_option maxHeartbeats 400000 in
theorem arcLoop_spec (c : Ctx) (P : Program) (hP48 : P[48]? = some testArcB)
    (hP41 : P[41]? = some arcProcB) {n : ℕ} (x : AugInstance n) (hx : x.Valid)
    (hext : M_extRep) (hm : c.m = x.edges.length) :
    SpecP c P 4 arcLoopB [] (St2 c x) (fun _ => 600 * (c.m + 1))
      (fun μ μ' r => Same c [] [] (stgR c 2 (2 + 2 * c.m)) μ μ' ∧ r = (dpInst x).arcs.length ∧
        PairsAt c μ' 2 (dpInst x).arcs) := by
  intro hargs d μ hd hstd hst
  have hB := c.B_ge
  have hcB := c.hB
  have hn0 := n0_le x
  have h3 := st_m hst
  have hPB0 := PB_frame [] hargs hstd
  let I : ℕ → State → Prop := fun j σ' =>
    σ'.loc 1 = j ∧ σ'.loc 0 = 0 ∧ PB c.B σ' ∧ Std c σ'.mem ∧
      Same c [] [] (stgR c 2 (2 + 2 * j)) μ σ'.mem ∧ σ'.loc 2 = (arcsUpTo x j).length ∧
      PairsAt c σ'.mem 2 (arcsUpTo x j)
  have hfr : ∀ j, SmallFrame [] [] (stgR c 2 (2 + 2 * j)) c :=
    fun j => ⟨by simp, by simp, fun a ⟨i, _, _, h⟩ => ⟨i, h⟩⟩
  unfold arcLoopB
  refine Ends.seq' (590 * (c.m + 1)) 10 (Ends.forL' 0 c.m (Nat.zero_le _) I (fun _ => 500)
    (sfe hPB0 _ rfl (by decide)) (by simp) ?_ ?_ ?_ ?_ ?_ ?_)
    (by show 590 * (c.m + 1) + 10 ≤ 600 * (c.m + 1); omega)
  · refine ⟨by simp, by simp [frame], PB_set hPB0 1 (by simp) (by simp; omega), hstd,
      Same.refl _ _ _ _ _, by simp [arcsUpTo, frame], ?_⟩
    simp only [arcsUpTo, List.take_zero, List.filterMap_nil]
    exact pairsAt_nil c _ 2 _
  · intro j σ' _ hj ⟨h1, h0, hp, hs, hsame, h2, hpairs⟩
    refine ⟨h1, sfe hp _ rfl (by decide), ?_⟩
    have : σ'.mem 3 = μ 3 := same_hdr hsame (by simp) (by norm_num)
      (fun ⟨i, _, _, h⟩ => by have := @cell_ge c.m rSTG i; omega)
    simp only [val_hdE, this, h3, hm]
  · intro j σ' _ hj _
    exact c.small_word (by push_cast; omega)
  · intro j σ' _ hj ⟨h1, h0, hp, hs, hsame, h2, hpairs⟩
    have hj' : j < x.edges.length := hm ▸ hj
    have hst' : St2 c x σ'.mem := St2_of_same (hfr j) hsame hst
    have hjB : (j : ℤ) ≤ c.B := by push_cast; omega
    have hk := arcsUpTo_len x j
    obtain ⟨hu, hv, -⟩ := st_edge hst' j hj'
    have h4 := hs.2
    have hsu := arcsUpTo_succ x j hj'
    rw [arcOf_eq] at hsu
    unfold arcBody
    refine Ends.seq' 320 170 (SpecP.call (arcProc_spec c P hP48 x hx hext hm j hj') hP41
      (by omega) (by omega) (sf_all hp _ rfl) (by simp [h1])
      (by intro a ha; simp only [List.mem_singleton] at ha; subst ha; exact ⟨by positivity, hjB⟩)
      hs hst' ?_ (by decide)) (by norm_num)
    rintro μ' r _ hr0 hrB ⟨hμ, hr⟩
    subst hμ
    have hPB3 := PB_set hp 3 hr0 hrB
    have hea : (((ej x j hj').1 : ℕ) : ℤ) ≤ c.B := by have := (ej x j hj').1.2; push_cast; omega
    have heb : (((ej x j hj').2.1 : ℕ) : ℤ) ≤ c.B := by have := (ej x j hj').2.1.2; push_cast; omega
    have post : ∀ p : Fin (n0 x) × Fin (n0 x), arcsUpTo x (j + 1) = arcsUpTo x j ++ [p] →
        I (j + 1) ⟨Function.update (Function.update (Function.update σ'.loc 3 r) 2
            (((arcsUpTo x j).length : ℤ) + 1)) 1 ((j : ℤ) + 1),
          Function.update (Function.update σ'.mem (cell c.m rSTG (2 + 2 * (arcsUpTo x j).length))
            ((p.1 : ℕ) : ℤ)) (cell c.m rSTG (2 + 2 * (arcsUpTo x j).length + 1)) ((p.2 : ℕ) : ℤ)⟩ := by
      intro p hp'
      have b1 : (((p.1 : ℕ)) : ℤ) ≤ c.B := by have := p.1.2; push_cast; omega
      have b2 : (((p.2 : ℕ)) : ℤ) ≤ c.B := by have := p.2.2; push_cast; omega
      refine ⟨by simp, by simp [h0], ?_, ?_, ?_, ?_, ?_⟩
      · refine PB_set (PB_set (PB_store (PB_store hPB3 _ (by positivity) b1) _ (by positivity) b2)
          2 (by positivity) (by push_cast; omega)) 1 (by positivity) (by push_cast; omega)
      · exact Std.store_arr (Std.store_arr hs (by positivity) b1) (by positivity) b2
      · refine (hsame.mono (by simp) (by simp) (fun a ⟨i, hi1, hi2, hi3⟩ =>
          ⟨i, hi1, by omega, hi3⟩)).trans ((Same.store_extra ⟨_, by omega, by omega, rfl⟩ _ _).trans
            (Same.store_extra ⟨_, by omega, by omega, rfl⟩ _ _))
      · simp [hp']
      · rw [hp']; exact pairsAt_snoc hpairs p
    refine Ends.ite' 160 (sfq hPB3 _ _ rfl (by decide) rfl (by decide)) (fun g => ?_) (fun g => ?_)
      (by decide)
    · simp only [Cond.Holds, val_V, val_C, Function.update_self, Nat.cast_one] at g
      rw [← hr, if_pos g] at hsu
      refine Ends.mono' (wrP_ok (T := 80) (o := 2) (k := (arcsUpTo x j).length)
        (v1 := (((ej x j hj').1 : ℕ) : ℤ)) (v2 := (((ej x j hj').2.1 : ℕ) : ℤ)) hPB3 hs
        (fun _ => rfl) (by simp [h2]) rfl (by decide) rfl (by decide) rfl (by decide) rfl
        (by decide) (val_rdE (σ := ⟨Function.update σ'.loc 3 r, σ'.mem⟩) h4 _ _ j (by simp [h1])
          |>.trans hu)
        ((val_rdE_upd h4 (by simp [h1]) (by decide) (by decide) (by decide)).trans hv)
        ⟨by positivity, hea⟩ ⟨by positivity, heb⟩ (by push_cast; omega) (by decide))
        (by norm_num) ?_
      rintro σ'' rfl
      exact ⟨by simp [h1], post ((ej x j hj').1, (ej x j hj').2.1) (by rw [hsu]; rfl)⟩
    · simp only [Cond.Holds, val_V, val_C, Function.update_self, Nat.cast_one] at g
      refine Ends.ite' 150 (sfq hPB3 _ _ rfl (by decide) rfl (by decide)) (fun g' => ?_)
        (fun g' => ?_) (by decide)
      · simp only [Cond.Holds, val_V, val_C, Function.update_self, Nat.cast_ofNat] at g'
        rw [← hr, if_neg g, if_pos g'] at hsu
        refine Ends.mono' (wrP_ok (T := 80) (o := 2) (k := (arcsUpTo x j).length)
          (v1 := (((ej x j hj').2.1 : ℕ) : ℤ)) (v2 := (((ej x j hj').1 : ℕ) : ℤ)) hPB3 hs
          (fun _ => rfl) (by simp [h2]) rfl (by decide) rfl (by decide) rfl (by decide) rfl
          (by decide) (val_rdE (σ := ⟨Function.update σ'.loc 3 r, σ'.mem⟩) h4 _ _ j (by simp [h1])
            |>.trans hv)
          ((val_rdE_upd h4 (by simp [h1]) (by decide) (by decide) (by decide)).trans hu)
          ⟨by positivity, heb⟩ ⟨by positivity, hea⟩ (by push_cast; omega) (by decide))
          (by norm_num) ?_
        rintro σ'' rfl
        exact ⟨by simp [h1], post ((ej x j hj').2.1, (ej x j hj').1) (by rw [hsu]; rfl)⟩
      · simp only [Cond.Holds, val_V, val_C, Function.update_self, Nat.cast_ofNat] at g'
        rw [← hr, if_neg g, if_neg g'] at hsu
        refine Ends.skip' ⟨by simp [h1], by simp, by simp [h0], PB_set hPB3 1 (by positivity)
          (by push_cast; omega), hs, hsame.mono (by simp) (by simp) (fun a ⟨i, hi1, hi2, hi3⟩ =>
            ⟨i, hi1, by omega, hi3⟩), by simp [h2, hsu], by simpa [hsu] using hpairs⟩
  · intro σ' ⟨h1, h0, hp, hs, hsame, h2, hpairs⟩
    refine e_set hp rfl (by decide) rfl (by decide) ?_
    have hall : arcsUpTo x c.m = (dpInst x).arcs := hm ▸ arcsUpTo_all x
    have hlen := arcsUpTo_len x c.m
    rw [hall] at h2 hpairs hlen
    exact ⟨hs, by simp [h2], by simp [h2]; omega, hsame, by simp [h2], hpairs⟩
  · simp only [Finset.sum_const, Nat.card_Ico, smul_eq_mul, C, hdE, Expr.cost, Nat.sub_zero]
    nlinarith
end ForgetAlt.FA.ABD
end



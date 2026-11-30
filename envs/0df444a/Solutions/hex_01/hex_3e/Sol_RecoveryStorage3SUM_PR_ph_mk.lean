-- Prove2me | solution 1 for RecoveryStorage3SUM.PR.ph_mk
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T10:48:14.488355+00:00
-- url     : https://prove2.me/submissions/312d82b5-7f6b-414d-b73c-9ef8786d2f74

import Mathlib
import Definitions.hex_06.hex_02.Def_RecoveryStorage3SUM_PR

set_option autoImplicit false

namespace RS3_PR4

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.Param RecoveryStorage3SUM.FN
  RecoveryStorage3SUM.Sampler RS3_RR RecoveryStorage3SUM.PR
open RecoveryStorage3SUM.Variant (lg theta fySteps sampleR labelOf vecS primesIn primeS
  attemptS retry seqOpt blocksS fnOrder gMap fnPr prepSampler Stored WFStored)

variable {w : ℕ} {E : Env}








/-! ## Natural-number words -/

abbrev nv (w : ℕ) (a : ℕ) : BitVec w := iv w (a : ℤ)

theorem nv_add (a b : ℕ) : nv w a + nv w b = nv w (a + b) := by
  rw [← iv_add]; rfl

theorem nv_mul (a b : ℕ) : nv w a * nv w b = nv w (a * b) := by
  rw [← iv_mul]; rfl

theorem nv_sub (a b : ℕ) (h : b ≤ a) : nv w a - nv w b = nv w (a - b) := by
  rw [← iv_sub]; congr 1; push_cast [Nat.cast_sub h]; ring

theorem nv_toInt {a : ℕ} (h : (a : ℤ) < 2 ^ (w - 1)) : (nv w a).toInt = a :=
  toInt_iv_nat (by positivity) h

theorem nv_toNat {a : ℕ} (h : (a : ℤ) < 2 ^ (w - 1)) : (nv w a).toNat = a := by
  have hw : (2 : ℤ) ^ (w - 1) ≤ 2 ^ w := pow_le_pow_right₀ (by norm_num) (Nat.sub_le w 1)
  rw [toNat_iv (by positivity) (by linarith)]; simp

theorem nv_udiv {a b : ℕ} (ha : (a : ℤ) < 2 ^ (w - 1)) (hb : (b : ℤ) < 2 ^ (w - 1)) :
    nv w a / nv w b = nv w (a / b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_udiv, nv_toNat ha, nv_toNat hb, nv_toNat]
  have : ((a / b : ℕ) : ℤ) ≤ a := by exact_mod_cast Nat.div_le_self a b
  linarith

theorem nv_umod {a b : ℕ} (ha : (a : ℤ) < 2 ^ (w - 1)) (hb : (b : ℤ) < 2 ^ (w - 1)) :
    nv w a % nv w b = nv w (a % b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_umod, nv_toNat ha, nv_toNat hb, nv_toNat]
  have : ((a % b : ℕ) : ℤ) ≤ a := by exact_mod_cast Nat.mod_le a b
  linarith

theorem nv_lt_iff {a b : ℕ} (ha : (a : ℤ) < 2 ^ (w - 1)) (hb : (b : ℤ) < 2 ^ (w - 1)) :
    (nv w a - nv w b).toInt < 0 ↔ a < b := by
  rw [sub_toInt_lt (by rw [nv_toInt ha]; positivity) (by rw [nv_toInt hb]; positivity),
    nv_toInt ha, nv_toInt hb]
  exact_mod_cast Iff.rfl

theorem nv_nonneg {a : ℕ} (ha : (a : ℤ) < 2 ^ (w - 1)) : 0 ≤ (nv w a).toInt := by
  rw [nv_toInt ha]; positivity

theorem nv_not_neg {a : ℕ} (ha : (a : ℤ) < 2 ^ (w - 1)) : ¬ (nv w a).toInt < 0 := by
  rw [nv_toInt ha]; omega

theorem nv_ofNat (a : ℕ) : BitVec.ofNat w a = nv w a := by
  simp [nv, iv, BitVec.ofInt_natCast]

theorem natv {A : St w} {x : Fin NV} {a : ℕ} (h : A.v x = nv w a) (ha : (a : ℤ) < 2 ^ (w - 1)) :
    A.nat x = a := by
  unfold St.nat; rw [h, nv_toInt ha]; simp

/-! ## Bind for exact-post runs -/

theorem Runs.bind {s1 s2 : HS} {A A1 : St w} {c c1 k1 k2 : ℕ} {P : St w → ℕ → Prop}
    (h1 : Runs E s1 A c k1 (fun B d => B = A1 ∧ d = c1)) (h2 : Runs E s2 A1 c1 k2 P) :
    Runs E (.seq s1 s2) A c (k1 + k2) P :=
  Runs.seq h1 (fun _ _ h => h.1 ▸ h.2 ▸ h2)

theorem Runs.bind' {s1 s2 : HS} {A A1 : St w} {c c1 k1 k2 k : ℕ} {P : St w → ℕ → Prop}
    (h1 : Runs E s1 A c k1 (fun B d => B = A1 ∧ d = c1)) (h2 : Runs E s2 A1 c1 k2 P)
    (hk : k1 + k2 ≤ k) : Runs E (.seq s1 s2) A c k P :=
  (Runs.bind h1 h2).mono hk (fun _ _ h => h)

theorem Runs.last {s : HS} {A A1 : St w} {c c1 k : ℕ} {P : St w → ℕ → Prop}
    (h1 : Runs E s A c k (fun B d => B = A1 ∧ d = c1)) (hP : P A1 c1) : Runs E s A c k P :=
  h1.mono le_rfl (fun _ _ h => h.1 ▸ h.2 ▸ hP)

/-! ## Primitive runs with exact posts -/

theorem r_setc (x : Fin NV) (k : ℤ) (A : St w) (c : ℕ) :
    Runs E (.setc x k) A c (cC k) (fun B d => B = A.setv x (BitVec.ofInt w k) ∧ d = c) :=
  Runs.prim (HExec.setc x k A c)

theorem r_setn (x : Fin NV) (k : ℕ) (A : St w) (c : ℕ) :
    Runs E (.setc x k) A c (2 * Nat.log 2 k + 7) (fun B d => B = A.setv x (nv w k) ∧ d = c) :=
  (Runs.prim (HExec.setc x k A c)).mono (by have := cC_le (k : ℤ); simpa using this)
    (fun _ _ h => h)

theorem r_mov (x y : Fin NV) (A : St w) (c : ℕ) :
    Runs E (.mov x y) A c 2 (fun B d => B = A.setv x (A.v y) ∧ d = c) :=
  Runs.prim (HExec.mov x y A c)

theorem r_add (x y z : Fin NV) (A : St w) (c : ℕ) :
    Runs E (.add x y z) A c 1 (fun B d => B = A.setv x (A.v y + A.v z) ∧ d = c) :=
  Runs.prim (HExec.add x y z A c)

theorem r_sub (x y z : Fin NV) (A : St w) (c : ℕ) :
    Runs E (.sub x y z) A c 1 (fun B d => B = A.setv x (A.v y - A.v z) ∧ d = c) :=
  Runs.prim (HExec.sub x y z A c)

theorem r_mul (x y z : Fin NV) (A : St w) (c : ℕ) :
    Runs E (.mul x y z) A c 1 (fun B d => B = A.setv x (A.v y * A.v z) ∧ d = c) :=
  Runs.prim (HExec.mul x y z A c)

theorem r_udiv (x y z : Fin NV) (A : St w) (c : ℕ) :
    Runs E (.udiv x y z) A c 1 (fun B d => B = A.setv x (A.v y / A.v z) ∧ d = c) :=
  Runs.prim (HExec.udiv x y z A c)

theorem r_umod (x y z : Fin NV) (A : St w) (c : ℕ) :
    Runs E (.umod x y z) A c 1 (fun B d => B = A.setv x (A.v y % A.v z) ∧ d = c) :=
  Runs.prim (HExec.umod x y z A c)

theorem r_orc (x y : Fin NV) (A : St w) (c : ℕ) :
    Runs E (.orc x y) A c 1 (fun B d => B = A.setv x (oval E (A.v y)) ∧ d = c) :=
  Runs.prim (HExec.orc x y A c)

theorem r_coin (x y : Fin NV) (A : St w) (c : ℕ) :
    Runs E (.coin x y) A c 1 (fun B d => B = A.setv x (cval E c (A.v y)) ∧ d = c + 1) :=
  Runs.prim (HExec.coin x y A c)

theorem r_aget (x : Fin NV) (t : Fin NA) (i : Fin NV) (A : St w) (c : ℕ) {k : ℕ}
    (hi : A.v i = nv w k) (hk : (k : ℤ) < 2 ^ (w - 1)) (hW : Win w k) :
    Runs E (.aget x t i) A c 30 (fun B d => B = A.setv x (A.a t k) ∧ d = c) := by
  have h0 : 0 ≤ (A.v i).toInt := by rw [hi]; exact nv_nonneg hk
  have hn : A.nat i = k := natv hi hk
  have := HExec.aget (E := E) x t i A c h0 (by rw [hn]; exact hW)
  rw [hn] at this
  exact (Runs.prim this).mono (cA_le t) (fun _ _ h => h)

theorem r_aset (t : Fin NA) (i y : Fin NV) (A : St w) (c : ℕ) {k : ℕ}
    (hi : A.v i = nv w k) (hk : (k : ℤ) < 2 ^ (w - 1)) (hW : Win w k) :
    Runs E (.aset t i y) A c 30 (fun B d => B = A.seta t k (A.v y) ∧ d = c) := by
  have h0 : 0 ≤ (A.v i).toInt := by rw [hi]; exact nv_nonneg hk
  have hn : A.nat i = k := natv hi hk
  have := HExec.aset (E := E) t i y A c h0 (by rw [hn]; exact hW)
  rw [hn] at this
  exact (Runs.prim this).mono (cA_le t) (fun _ _ h => h)

theorem r_eget (x p : Fin NV) (A : St w) (c : ℕ) {k : ℕ}
    (hi : A.v p = nv w k) (hk : (k : ℤ) < 2 ^ (w - 1)) :
    Runs E (.eget x p) A c 1 (fun B d => B = A.setv x (A.e k) ∧ d = c) := by
  have h0 : 0 ≤ (A.v p).toInt := by rw [hi]; exact nv_nonneg hk
  have hn : A.nat p = k := natv hi hk
  have := HExec.eget (E := E) x p A c h0
  rw [hn] at this
  exact Runs.prim this

theorem r_eset (p y : Fin NV) (A : St w) (c : ℕ) {k : ℕ}
    (hi : A.v p = nv w k) (hk : (k : ℤ) < 2 ^ (w - 1)) :
    Runs E (.eset p y) A c 1 (fun B d => B = A.sete k (A.v y) ∧ d = c) := by
  have h0 : 0 ≤ (A.v p).toInt := by rw [hi]; exact nv_nonneg hk
  have hn : A.nat p = k := natv hi hk
  have := HExec.eset (E := E) p y A c h0
  rw [hn] at this
  exact Runs.prim this

/-! ## Frames -/

/-- Variables outside `S` agree. -/
def VFr (A B : St w) (S : List (Fin NV)) : Prop := ∀ x, x ∉ S → B.v x = A.v x

/-- Arrays outside `S` agree. -/
def AFr (A B : St w) (S : List (Fin NA)) : Prop := ∀ t, t ∉ S → B.a t = A.a t

theorem VFr.refl (A : St w) (S : List (Fin NV)) : VFr A A S := fun _ _ => rfl
theorem AFr.refl (A : St w) (S : List (Fin NA)) : AFr A A S := fun _ _ => rfl

theorem VFr.setv {A B : St w} {S : List (Fin NV)} (h : VFr A B S) (x : Fin NV) (hx : x ∈ S)
    (u : BitVec w) : VFr A (B.setv x u) S := by
  intro y hy
  simp only [St.setv_v]
  rw [if_neg (by rintro rfl; exact hy hx)]
  exact h y hy

theorem VFr.seta {A B : St w} {S : List (Fin NV)} (h : VFr A B S) (t : Fin NA) (k : ℕ)
    (u : BitVec w) : VFr A (B.seta t k u) S := h

theorem VFr.sete {A B : St w} {S : List (Fin NV)} (h : VFr A B S) (k : ℕ)
    (u : BitVec w) : VFr A (B.sete k u) S := h

theorem AFr.setv {A B : St w} {S : List (Fin NA)} (h : AFr A B S) (x : Fin NV)
    (u : BitVec w) : AFr A (B.setv x u) S := h

theorem AFr.sete {A B : St w} {S : List (Fin NA)} (h : AFr A B S) (k : ℕ)
    (u : BitVec w) : AFr A (B.sete k u) S := h

theorem AFr.seta {A B : St w} {S : List (Fin NA)} (h : AFr A B S) (t : Fin NA) (ht : t ∈ S)
    (k : ℕ) (u : BitVec w) : AFr A (B.seta t k u) S := by
  intro s hs
  funext l
  simp only [St.seta_a]
  rw [if_neg (by rintro ⟨rfl, -⟩; exact hs ht)]
  exact congrFun (h s hs) l

theorem VFr.trans {A B C : St w} {S : List (Fin NV)} (h1 : VFr A B S) (h2 : VFr B C S) :
    VFr A C S := fun x hx => (h2 x hx).trans (h1 x hx)

theorem AFr.trans {A B C : St w} {S : List (Fin NA)} (h1 : AFr A B S) (h2 : AFr B C S) :
    AFr A C S := fun x hx => (h2 x hx).trans (h1 x hx)

theorem VFr.mono {A B : St w} {S S' : List (Fin NV)} (h : VFr A B S) (hS : S ⊆ S') :
    VFr A B S' := fun x hx => h x (fun h' => hx (hS h'))

theorem AFr.mono {A B : St w} {S S' : List (Fin NA)} (h : AFr A B S) (hS : S ⊆ S') :
    AFr A B S' := fun x hx => h x (fun h' => hx (hS h'))





/-! ## Counting-sort lists -/

/-- Number of entries with key below `v`. -/
def st (l : List ℕ) (key : ℕ → ℕ) (v : ℕ) : ℕ := (l.filter fun x => key x < v).length

/-- Entries with key `v`, in order. -/
def blk (l : List ℕ) (key : ℕ → ℕ) (v : ℕ) : List ℕ := l.filter fun x => key x = v

/-- The stable counting sort of `l` by `key`, keys below `V`. -/
def FM (l : List ℕ) (key : ℕ → ℕ) (V : ℕ) : List ℕ := (List.range V).flatMap (blk l key)

theorem st_succ (l : List ℕ) (key : ℕ → ℕ) (v : ℕ) :
    st l key (v + 1) = st l key v + (blk l key v).length := by
  unfold st blk
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.filter_cons]
    by_cases h1 : key a < v
    · have h2 : key a < v + 1 := by omega
      have h3 : ¬ key a = v := by omega
      rw [if_pos (by simpa using h2), if_pos (by simpa using h1), if_neg (by simpa using h3)]
      simp only [List.length_cons]; omega
    · by_cases h2 : key a = v
      · have h4 : key a < v + 1 := by omega
        rw [if_pos (by simpa using h4), if_neg (by simpa using h1), if_pos (by simpa using h2)]
        simp only [List.length_cons]; omega
      · have h4 : ¬ key a < v + 1 := by omega
        rw [if_neg (by simpa using h4), if_neg (by simpa using h1), if_neg (by simpa using h2)]
        exact ih

theorem st_zero (l : List ℕ) (key : ℕ → ℕ) : st l key 0 = 0 := by simp [st]

theorem st_mono (l : List ℕ) (key : ℕ → ℕ) {a b : ℕ} (h : a ≤ b) : st l key a ≤ st l key b := by
  induction b with
  | zero => have : a = 0 := by omega
            subst this; exact le_rfl
  | succ b ih =>
    rcases Nat.lt_or_ge a (b + 1) with h' | h'
    · rw [st_succ]; have := ih (by omega); omega
    · have : a = b + 1 := by omega
      subst this; exact le_rfl

theorem st_full (l : List ℕ) (key : ℕ → ℕ) (V : ℕ) (h : ∀ x ∈ l, key x < V) :
    st l key V = l.length := by
  unfold st; rw [List.filter_eq_self.mpr (fun x hx => by simpa using h x hx)]

theorem FM_succ (l : List ℕ) (key : ℕ → ℕ) (V : ℕ) :
    FM l key (V + 1) = FM l key V ++ blk l key V := by
  simp [FM, List.range_succ, List.flatMap_append]

theorem FM_length (l : List ℕ) (key : ℕ → ℕ) (V : ℕ) : (FM l key V).length = st l key V := by
  induction V with
  | zero => simp [FM, st]
  | succ V ih => rw [FM_succ, List.length_append, ih, st_succ]

theorem blk_take_succ (l : List ℕ) (key : ℕ → ℕ) (v p : ℕ) (hp : p < l.length) :
    blk (l.take (p + 1)) key v =
      blk (l.take p) key v ++ (if key l[p] = v then [l[p]] else []) := by
  unfold blk
  rw [List.take_add_one, List.getElem?_eq_getElem hp, List.filter_append]
  congr 1
  simp only [Option.toList_some, List.filter_cons, List.filter_nil]
  split_ifs <;> simp_all

theorem blk_take_length_le (l : List ℕ) (key : ℕ → ℕ) (v p : ℕ) :
    (blk (l.take p) key v).length ≤ (blk l key v).length := by
  unfold blk
  exact (List.take_sublist p l).filter _ |>.length_le

theorem blk_take_length_lt (l : List ℕ) (key : ℕ → ℕ) (p : ℕ) (hp : p < l.length) :
    (blk (l.take p) key (key l[p])).length < (blk l key (key l[p])).length := by
  have h1 := blk_take_length_le l key (key l[p]) (p + 1)
  rw [blk_take_succ l key _ p hp, if_pos rfl, List.length_append] at h1
  simp at h1; omega

theorem blk_take_full (l : List ℕ) (key : ℕ → ℕ) (v : ℕ) :
    blk (l.take l.length) key v = blk l key v := by
  rw [List.take_length]

theorem count_FM (l : List ℕ) (key : ℕ → ℕ) (V : ℕ) (a : ℕ) :
    (FM l key V).count a = if key a < V then l.count a else 0 := by
  induction V with
  | zero => simp [FM]
  | succ V ih =>
    rw [FM_succ, List.count_append, ih]
    have hf : List.count a (blk l key V) = if key a = V then l.count a else 0 := by
      unfold blk
      split_ifs with hh
      · exact List.count_filter (by simpa using hh)
      · rw [List.count_eq_zero]; intro hm; simp at hm; exact hh hm.2
    rw [hf]
    by_cases h : key a < V
    · have : key a ≠ V := by omega
      simp [h, this, show key a < V + 1 by omega]
    · by_cases h' : key a = V
      · simp [h, h']
      · simp [h, h', show ¬ key a < V + 1 by omega]

theorem FM_perm (l : List ℕ) (key : ℕ → ℕ) (V : ℕ) (h : ∀ x ∈ l, key x < V) :
    (FM l key V).Perm l := by
  rw [List.perm_iff_count]
  intro a
  rw [count_FM]
  split_ifs with ha
  · rfl
  · symm; rw [List.count_eq_zero]; intro hm; exact ha (h a hm)

theorem getD_append_left' (l1 l2 : List ℕ) (q : ℕ) (h : q < l1.length) :
    (l1 ++ l2).getD q 0 = l1.getD q 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_append_right' (l1 l2 : List ℕ) (q : ℕ) (h : l1.length ≤ q) :
    (l1 ++ l2).getD q 0 = l2.getD (q - l1.length) 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

/-- Recovering the sorted list from block contents. -/
theorem FM_getD_of_blocks {α : Type} (l : List ℕ) (key : ℕ → ℕ) (V : ℕ) (enc : ℕ → α)
    (out : ℕ → α)
    (hb : ∀ v < V, ∀ r < (blk l key v).length, out (st l key v + r) = enc ((blk l key v).getD r 0)) :
    ∀ q < st l key V, out q = enc ((FM l key V).getD q 0) := by
  induction V with
  | zero => intro q hq; simp [st] at hq
  | succ V ih =>
    intro q hq
    rw [FM_succ]
    by_cases hq' : q < st l key V
    · rw [getD_append_left' _ _ _ (by rw [FM_length]; exact hq')]
      exact ih (fun v hv r hr => hb v (by omega) r hr) q hq'
    · rw [getD_append_right' _ _ _ (by rw [FM_length]; omega), FM_length]
      rw [st_succ] at hq
      have := hb V (by omega) (q - st l key V) (by omega)
      rw [Nat.add_sub_cancel' (by omega)] at this
      exact this







theorem v_of_toInt {B : St w} {x : Fin NV} {k : ℕ} (h : (B.v x).toInt = k) : B.v x = nv w k := by
  rw [← iv_toInt (B.v x), h]

theorem win_lt {k : ℕ} (h : Win w k) : (k : ℤ) < 2 ^ (w - 1) := by
  unfold Win at h
  have : ((100 + 32 * k + 32 : ℕ) : ℤ) ≤ ((2 ^ (w - 1) : ℕ) : ℤ) := by exact_mod_cast h
  push_cast at this; omega

theorem win_lt' {k : ℕ} (h : Win w k) : (k : ℤ) + 1 < 2 ^ (w - 1) := by
  unfold Win at h
  have : ((100 + 32 * k + 32 : ℕ) : ℤ) ≤ ((2 ^ (w - 1) : ℕ) : ℤ) := by exact_mod_cast h
  push_cast at this; omega

theorem nv_zero_eq : BitVec.ofInt w 0 = nv w 0 := by simp [nv, iv]

theorem nv_one_eq : (1 : BitVec w) = nv w 1 := by rw [nv, Nat.cast_one, iv_one]

/-- Scratch variables of the counting sort. -/
def csS : List (Fin NV) := [20, 22, 23, 32, 33, 34, 35, 36]

def csClear (CNT : Fin NA) (VV : Fin NV) : HS :=
  forLoop 20 VV 22 23 (.seq (.setc 32 0) (.aset CNT 20 32))

def csCount (KEY IN CNT : Fin NA) (nV : Fin NV) : HS :=
  forLoop 20 nV 22 23 (.seq (.aget 33 IN 20) (.seq (.aget 34 KEY 33) (.seq (.aget 35 CNT 34)
    (.seq (.add 35 35 23) (.aset CNT 34 35)))))

def csPrefix (CNT : Fin NA) (VV : Fin NV) : HS :=
  .seq (.setc 36 0) (forLoop 20 VV 22 23 (.seq (.aget 35 CNT 20) (.seq (.aset CNT 20 36)
    (.add 36 36 35))))

def csPlace (KEY IN OUT CNT : Fin NA) (nV : Fin NV) : HS :=
  forLoop 20 nV 22 23 (.seq (.aget 33 IN 20) (.seq (.aget 34 KEY 33) (.seq (.aget 35 CNT 34)
    (.seq (.aset OUT 35 33) (.seq (.add 35 35 23) (.aset CNT 34 35))))))

/-- Stable counting sort of the item list in `IN[0..n)` by `KEY[item]` (keys below `V`) into
`OUT[0..n)`, using the count array `CNT`. -/
def csort (KEY IN OUT CNT : Fin NA) (nV VV : Fin NV) : HS :=
  .seq (csClear CNT VV) (.seq (csCount KEY IN CNT nV) (.seq (csPrefix CNT VV)
    (csPlace KEY IN OUT CNT nV)))

theorem notin_cs {x : Fin NV} (h : x ∉ csS) :
    (20 : Fin NV) ≠ x ∧ (22 : Fin NV) ≠ x ∧ (23 : Fin NV) ≠ x ∧ (32 : Fin NV) ≠ x ∧
      (33 : Fin NV) ≠ x ∧ (34 : Fin NV) ≠ x ∧ (35 : Fin NV) ≠ x ∧ (36 : Fin NV) ≠ x := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (rintro rfl; exact h (by decide))

theorem frame_cs {x : Fin NV} (hx : x = 20 ∨ x = 22 ∨ x = 23) : x ∈ csS := by
  rcases hx with rfl | rfl | rfl <;> decide

section clear

theorem csClear_runs (CNT : Fin NA) (VV : Fin NV) (hVV : VV ∉ csS) (A : St w) (c V : ℕ)
    (hV : A.v VV = nv w V) (hW : Win w V) :
    Runs E (csClear CNT VV) A c (V * 39 + 12) (fun B d => d = c ∧ B.e = A.e ∧ VFr A B csS ∧
      AFr A B [CNT] ∧ ∀ v < V, B.a CNT v = nv w 0) := by
  have hVlt := win_lt hW
  obtain ⟨h20, h22, h23, h32, -, -, -, -⟩ := notin_cs hVV
  let Inv : ℕ → St w → ℕ → Prop := fun k B d => d = c ∧ B.e = A.e ∧ VFr A B csS ∧
    AFr A B [CNT] ∧ ∀ v < k, B.a CNT v = nv w 0
  have H := forLoop_runs (E := E) 20 VV 22 23 h20 (by decide) (by decide) h22.symm h23.symm
    (by decide) (.seq (.setc 32 0) (.aset CNT 20 32)) V 32 hVlt Inv ?_ ?_ A c
    ⟨rfl, rfl, VFr.refl _ _, AFr.refl _ _, fun v hv => absurd hv (Nat.not_lt_zero _)⟩
    (by rw [hV, nv_toInt hVlt])
  · exact H.mono (by omega) (fun B d h => h.1)
  · rintro k B d x u hx ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, h2, h3.setv x (frame_cs hx) u, h4, h5⟩
  · intro k hk B d ⟨h1, h2, h3, h4, h5⟩ hi hone hn
    have hBi : B.v 20 = nv w k := v_of_toInt hi
    have hkW : Win w k := hW.mono hk.le
    refine Runs.bind' (r_setc 32 0 B d) (Runs.last (r_aset CNT 20 32 _ d (k := k)
      (by simp [hBi]) (win_lt hkW) hkW) ?_) (by rw [cC_0])
    refine ⟨⟨h1, h2, (h3.setv 32 (by decide) _).seta _ _ _,
      (h4.setv _ _).seta CNT (by simp) _ _, fun v hv => ?_⟩, by simp, by simp [h32.symm], by simp⟩
    simp only [St.seta_a, St.setv_a, St.setv_v, if_true, true_and]
    by_cases hvk : v = k
    · rw [if_pos hvk, nv_zero_eq]
    · rw [if_neg hvk]; exact h5 v (by omega)

end clear

/-! ## Pure step lemmas -/

theorem map_range_getElem (inp : ℕ → ℕ) (n k : ℕ) (hk : k < n) :
    ((List.range n).map inp)[k]'(by simpa using hk) = inp k := by simp

theorem all_keys (inp key : ℕ → ℕ) (n V : ℕ) (hkV : ∀ p < n, key (inp p) < V) :
    ∀ x ∈ (List.range n).map inp, key x < V := by
  intro x hx
  simp only [List.mem_map, List.mem_range] at hx
  obtain ⟨p, hp, rfl⟩ := hx
  exact hkV p hp

theorem st_le_len (l : List ℕ) (key : ℕ → ℕ) (V v : ℕ) (hall : ∀ x ∈ l, key x < V) :
    st l key v ≤ l.length := by
  unfold st; exact List.length_filter_le _ _

theorem place_out_step {α : Type} (l : List ℕ) (key : ℕ → ℕ) (V k : ℕ) (hk : k < l.length)
    (hall : ∀ x ∈ l, key x < V) (enc : ℕ → α) (out : ℕ → α)
    (hout : ∀ v < V, ∀ r < (blk (l.take k) key v).length,
      out (st l key v + r) = enc ((blk (l.take k) key v).getD r 0)) :
    ∀ v < V, ∀ r < (blk (l.take (k + 1)) key v).length,
      (fun q => if q = st l key (key l[k]) + (blk (l.take k) key (key l[k])).length then enc l[k]
        else out q) (st l key v + r) = enc ((blk (l.take (k + 1)) key v).getD r 0) := by
  intro v hv r hr
  set v0 := key l[k] with hv0
  have hlt0 := blk_take_length_lt l key k hk
  rw [← hv0] at hlt0
  have hst0 := st_succ l key v0
  rw [blk_take_succ l key v k hk] at hr ⊢
  by_cases hvv : v0 = v
  · subst hvv
    rw [if_pos rfl] at hr ⊢
    simp only [List.length_append, List.length_singleton] at hr
    by_cases hrr : r = (blk (l.take k) key v0).length
    · subst hrr
      simp only [if_true]
      rw [getD_append_right' _ _ _ le_rfl]; simp
    · have hrl : r < (blk (l.take k) key v0).length := by omega
      simp only [show ¬ (st l key v0 + r = st l key v0 + (blk (l.take k) key v0).length) by omega,
        if_false]
      rw [getD_append_left' _ _ _ hrl]
      exact hout v0 hv r hrl
  · rw [if_neg (show ¬ (key l[k] = v) from hvv)] at hr ⊢
    rw [List.append_nil] at hr ⊢
    have hne : st l key v + r ≠ st l key v0 + (blk (l.take k) key v0).length := by
      have hlen := blk_take_length_le l key v k
      rcases Nat.lt_or_gt_of_ne hvv with h | h
      · -- v0 < v
        have := st_mono l key (show v0 + 1 ≤ v by omega)
        omega
      · -- v < v0
        have := st_mono l key (show v + 1 ≤ v0 by omega)
        have := st_succ l key v
        omega
    simp only [hne, if_false]
    exact hout v hv r hr

/-! ## Count loop -/

theorem csCount_runs (KEY IN CNT : Fin NA) (nV : Fin NV) (hnV : nV ∉ csS) (hIC : IN ≠ CNT)
    (hKC : KEY ≠ CNT) (A : St w) (c n V Bd : ℕ) (inp key : ℕ → ℕ)
    (hn : A.v nV = nv w n) (hin : ∀ p < n, A.a IN p = nv w (inp p))
    (hkey : ∀ p < n, A.a KEY (inp p) = nv w (key (inp p))) (hkV : ∀ p < n, key (inp p) < V)
    (hnB : n ≤ Bd) (hVB : V ≤ Bd) (hiB : ∀ p < n, inp p ≤ Bd) (hW : Win w Bd)
    (hz : ∀ v < V, A.a CNT v = nv w 0) :
    Runs E (csCount KEY IN CNT nV) A c (n * 128 + 12) (fun B d => d = c ∧ B.e = A.e ∧
      VFr A B csS ∧ AFr A B [CNT] ∧
      ∀ v < V, B.a CNT v = nv w (blk ((List.range n).map inp) key v).length) := by
  set l := (List.range n).map inp with hl
  have hlen : l.length = n := by simp [l]
  have hnlt := win_lt (hW.mono hnB)
  obtain ⟨h20, h22, h23, -, h33, h34, h35, -⟩ := notin_cs hnV
  let Inv : ℕ → St w → ℕ → Prop := fun k B d => d = c ∧ B.e = A.e ∧ VFr A B csS ∧
    AFr A B [CNT] ∧ ∀ v < V, B.a CNT v = nv w (blk (l.take k) key v).length
  have H := forLoop_runs (E := E) 20 nV 22 23 h20 (by decide) (by decide) h22.symm h23.symm
    (by decide) (.seq (.aget 33 IN 20) (.seq (.aget 34 KEY 33) (.seq (.aget 35 CNT 34)
    (.seq (.add 35 35 23) (.aset CNT 34 35))))) n 121 hnlt Inv ?_ ?_ A c
    ⟨rfl, rfl, VFr.refl _ _, AFr.refl _ _, fun v hv => by simpa [blk] using hz v hv⟩
    (by rw [hn, nv_toInt hnlt])
  · refine H.mono (by omega) (fun B d h => ?_)
    obtain ⟨⟨h1, h2, h3, h4, h5⟩, -⟩ := h
    refine ⟨h1, h2, h3, h4, fun v hv => ?_⟩
    rw [h5 v hv, ← hlen, List.take_length]
  · rintro k B d x u hx ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, h2, h3.setv x (frame_cs hx) u, h4, h5⟩
  · intro k hk B d ⟨h1, h2, h3, h4, h5⟩ hi hone hnB'
    have hBi : B.v 20 = nv w k := v_of_toInt hi
    have hkW : Win w k := hW.mono (by omega)
    have e1 : B.a IN k = nv w (inp k) := by
      rw [h4 IN (by simp [hIC])]; exact hin k hk
    have e2 : B.a KEY (inp k) = nv w (key (inp k)) := by
      rw [h4 KEY (by simp [hKC])]; exact hkey k hk
    have hxW : Win w (inp k) := hW.mono (hiB k hk)
    have hvW : Win w (key (inp k)) := hW.mono (by have := hkV k hk; omega)
    have hlk : l[k]'(by omega) = inp k := by simp [l]
    have hkl : k < l.length := by omega
    set len := (blk (l.take k) key (key (inp k))).length with hlen'
    have e3 : B.a CNT (key (inp k)) = nv w len := h5 _ (hkV k hk)
    have hlenB : len + 1 ≤ Bd := by
      have := blk_take_length_lt l key k hkl
      rw [hlk] at this
      have h' : (blk l key (key (inp k))).length ≤ l.length := List.length_filter_le _ _
      omega
    have hlenlt := win_lt (hW.mono hlenB)
    refine Runs.bind' (r_aget 33 IN 20 B d (k := k) (by simp [hBi]) (win_lt hkW) hkW)
      (Runs.bind' (r_aget 34 KEY 33 _ d (k := inp k) (by simp [e1]) (win_lt hxW) hxW)
      (Runs.bind' (r_aget 35 CNT 34 _ d (k := key (inp k)) (by simp [e2]) (win_lt hvW) hvW)
      (Runs.bind' (r_add 35 35 23 _ d)
      (Runs.last (r_aset CNT 34 35 _ d (k := key (inp k)) (by simp [e2]) (win_lt hvW) hvW) ?_)
      le_rfl) le_rfl) le_rfl) le_rfl
    refine ⟨⟨h1, h2, ?_, ?_, fun v hv => ?_⟩, ?_, ?_, ?_⟩
    · exact ((((h3.setv 33 (by decide) _).setv 34 (by decide) _).setv 35 (by decide) _).setv 35
        (by decide) _).seta _ _ _
    · exact (((((h4.setv _ _).setv _ _).setv _ _).setv _ _).seta CNT (by simp) _ _)
    · simp only [St.seta_a, St.setv_a, St.setv_v, if_true, true_and, Fin.isValue, Fin.reduceEq,
        if_false]
      rw [blk_take_succ l key v k hkl, hlk]
      by_cases hvk : v = key (inp k)
      · subst hvk
        rw [if_pos rfl, e3, hone, nv_one_eq, nv_add]
        simp [hlen']
      · rw [if_neg hvk, h5 v hv, if_neg (Ne.symm hvk), List.append_nil]
    · simp [h33.symm, h34.symm, h35.symm]
    · simp [h33.symm, h34.symm, h35.symm]
    · simp

/-! ## Prefix loop -/

theorem csPrefix_runs (CNT : Fin NA) (VV : Fin NV) (hVV : VV ∉ csS) (A : St w) (c V Bd : ℕ)
    (l : List ℕ) (key : ℕ → ℕ) (hV : A.v VV = nv w V) (hVB : V ≤ Bd) (hW : Win w Bd)
    (hcnt : ∀ v < V, A.a CNT v = nv w (blk l key v).length) :
    Runs E (csPrefix CNT VV) A c (V * 68 + 14) (fun B d => d = c ∧ B.e = A.e ∧
      VFr A B csS ∧ AFr A B [CNT] ∧ ∀ v < V, B.a CNT v = nv w (st l key v)) := by
  have hVlt := win_lt (hW.mono hVB)
  obtain ⟨h20, h22, h23, -, -, -, h35, h36⟩ := notin_cs hVV
  let Inv : ℕ → St w → ℕ → Prop := fun k B d => d = c ∧ B.e = A.e ∧ VFr A B csS ∧
    AFr A B [CNT] ∧ B.v 36 = nv w (st l key k) ∧
    ∀ v < V, B.a CNT v = nv w (if v < k then st l key v else (blk l key v).length)
  have H := forLoop_runs (E := E) 20 VV 22 23 h20 (by decide) (by decide) h22.symm h23.symm
    (by decide) (.seq (.aget 35 CNT 20) (.seq (.aset CNT 20 36) (.add 36 36 35))) V 61 hVlt
    Inv ?_ ?_ (A.setv 36 (BitVec.ofInt w 0)) c
    ⟨rfl, rfl, VFr.refl _ _ |>.setv 36 (by decide) _, AFr.refl _ _,
      by simp [st_zero, nv_zero_eq], fun v hv => by simpa using hcnt v hv⟩
    (by rw [St.setv_v, if_neg (Ne.symm h36), hV, nv_toInt hVlt])
  · refine Runs.bind' (r_setc 36 0 A c) (H.mono le_rfl (fun B d h => ?_)) (by rw [cC_0]; omega)
    obtain ⟨⟨h1, h2, h3, h4, -, h6⟩, -⟩ := h
    refine ⟨h1, h2, h3, h4, fun v hv => ?_⟩
    rw [h6 v hv, if_pos hv]
  · rintro k B d x u hx ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨h1, h2, h3.setv x (frame_cs hx) u, h4, ?_, h6⟩
    rcases hx with rfl | rfl | rfl <;> simpa using h5
  · intro k hk B d ⟨h1, h2, h3, h4, h5, h6⟩ hi hone hn
    have hBi : B.v 20 = nv w k := v_of_toInt hi
    have hkW : Win w k := hW.mono (by omega)
    have e1 : B.a CNT k = nv w (blk l key k).length := by rw [h6 k hk, if_neg (lt_irrefl k)]
    refine Runs.bind' (r_aget 35 CNT 20 B d (k := k) hBi (win_lt hkW) hkW)
      (Runs.bind' (r_aset CNT 20 36 _ d (k := k) (by simp [hBi]) (win_lt hkW) hkW)
      (Runs.last (r_add 36 36 35 _ d) ?_) le_rfl) le_rfl
    refine ⟨⟨h1, h2, ?_, ?_, ?_, fun v hv => ?_⟩, ?_, ?_, ?_⟩
    · exact (((h3.setv 35 (by decide) _).seta _ _ _).setv 36 (by decide) _)
    · exact ((((h4.setv _ _).seta CNT (by simp) _ _)).setv _ _)
    · simp only [St.setv_v, St.seta_v, if_true, Fin.isValue, Fin.reduceEq, if_false]
      rw [h5, e1, nv_add, st_succ]
    · simp only [St.setv_a, St.seta_a, St.setv_v, if_true, true_and, Fin.isValue, Fin.reduceEq,
        if_false]
      by_cases hvk : v = k
      · subst hvk; rw [if_pos rfl, h5, if_pos (by omega)]
      · rw [if_neg hvk, h6 v hv]
        by_cases hvk' : v < k
        · rw [if_pos hvk', if_pos (by omega)]
        · rw [if_neg hvk', if_neg (by omega)]
    · simp
    · simp [h35.symm, h36.symm]
    · simp

/-! ## Placement loop -/

theorem csPlace_runs (KEY IN OUT CNT : Fin NA) (nV : Fin NV) (hnV : nV ∉ csS) (hIC : IN ≠ CNT)
    (hKC : KEY ≠ CNT) (hIO : IN ≠ OUT) (hKO : KEY ≠ OUT) (hOC : OUT ≠ CNT)
    (A : St w) (c n V Bd : ℕ) (inp key : ℕ → ℕ)
    (hn : A.v nV = nv w n) (hin : ∀ p < n, A.a IN p = nv w (inp p))
    (hkey : ∀ p < n, A.a KEY (inp p) = nv w (key (inp p))) (hkV : ∀ p < n, key (inp p) < V)
    (hnB : n ≤ Bd) (hVB : V ≤ Bd) (hiB : ∀ p < n, inp p ≤ Bd) (hW : Win w Bd)
    (hcnt : ∀ v < V, A.a CNT v = nv w (st ((List.range n).map inp) key v)) :
    Runs E (csPlace KEY IN OUT CNT nV) A c (n * 158 + 12) (fun B d => d = c ∧ B.e = A.e ∧
      VFr A B csS ∧ AFr A B [OUT, CNT] ∧
      ∀ q < n, B.a OUT q = nv w ((FM ((List.range n).map inp) key V).getD q 0)) := by
  set l := (List.range n).map inp with hl
  have hlen : l.length = n := by simp [l]
  have hall : ∀ x ∈ l, key x < V := all_keys inp key n V hkV
  have hnlt := win_lt (hW.mono hnB)
  obtain ⟨h20, h22, h23, -, h33, h34, h35, -⟩ := notin_cs hnV
  let Inv : ℕ → St w → ℕ → Prop := fun k B d => d = c ∧ B.e = A.e ∧ VFr A B csS ∧
    AFr A B [OUT, CNT] ∧
    (∀ v < V, B.a CNT v = nv w (st l key v + (blk (l.take k) key v).length)) ∧
    (∀ v < V, ∀ r < (blk (l.take k) key v).length,
      B.a OUT (st l key v + r) = nv w ((blk (l.take k) key v).getD r 0))
  have H := forLoop_runs (E := E) 20 nV 22 23 h20 (by decide) (by decide) h22.symm h23.symm
    (by decide) (.seq (.aget 33 IN 20) (.seq (.aget 34 KEY 33) (.seq (.aget 35 CNT 34)
    (.seq (.aset OUT 35 33) (.seq (.add 35 35 23) (.aset CNT 34 35)))))) n 151 hnlt Inv ?_ ?_ A c
    ⟨rfl, rfl, VFr.refl _ _, AFr.refl _ _, fun v hv => by simpa [blk] using hcnt v hv,
      fun v _ r hr => by simp [blk] at hr⟩
    (by rw [hn, nv_toInt hnlt])
  · refine H.mono (by omega) (fun B d h => ?_)
    obtain ⟨⟨h1, h2, h3, h4, -, h6⟩, -⟩ := h
    refine ⟨h1, h2, h3, h4, fun q hq => ?_⟩
    have hb : ∀ v < V, ∀ r < (blk l key v).length,
        B.a OUT (st l key v + r) = nv w ((blk l key v).getD r 0) := by
      intro v hv r hr
      have := h6 v hv r (by rwa [← hlen, List.take_length])
      rwa [← hlen, List.take_length] at this
    exact FM_getD_of_blocks l key V (nv w) (B.a OUT) hb q
      (by rw [st_full l key V hall, hlen]; exact hq)
  · rintro k B d x u hx ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨h1, h2, h3.setv x (frame_cs hx) u, h4, h5, h6⟩
  · intro k hk B d ⟨h1, h2, h3, h4, h5, h6⟩ hi hone hnB'
    have hBi : B.v 20 = nv w k := v_of_toInt hi
    have hkW : Win w k := hW.mono (by omega)
    have e1 : B.a IN k = nv w (inp k) := by
      rw [h4 IN (by simp [hIC, hIO])]; exact hin k hk
    have e2 : B.a KEY (inp k) = nv w (key (inp k)) := by
      rw [h4 KEY (by simp [hKC, hKO])]; exact hkey k hk
    have hxW : Win w (inp k) := hW.mono (hiB k hk)
    have hkl : k < l.length := by omega
    have hlk : l[k]'hkl = inp k := by simp [l]
    have hv0 : key (inp k) < V := hkV k hk
    set pos := st l key (key (inp k)) + (blk (l.take k) key (key (inp k))).length with hpos
    have e3 : B.a CNT (key (inp k)) = nv w pos := h5 _ hv0
    have hposB : pos + 1 ≤ Bd := by
      have h1' := blk_take_length_lt l key k hkl
      rw [hlk] at h1'
      have h2' := st_succ l key (key (inp k))
      have h3' := st_mono l key (show key (inp k) + 1 ≤ V by omega)
      have h4' := st_full l key V hall
      calc pos + 1 ≤ st l key (key (inp k) + 1) := by rw [h2', hpos]; omega
        _ ≤ st l key V := h3'
        _ = n := by rw [h4', hlen]
        _ ≤ Bd := hnB
    have hvW : Win w (key (inp k)) := hW.mono (by omega)
    have hpW : Win w pos := hW.mono (by omega)
    refine Runs.bind' (r_aget 33 IN 20 B d (k := k) hBi (win_lt hkW) hkW)
      (Runs.bind' (r_aget 34 KEY 33 _ d (k := inp k) (by simp [e1]) (win_lt hxW) hxW)
      (Runs.bind' (r_aget 35 CNT 34 _ d (k := key (inp k)) (by simp [e2]) (win_lt hvW) hvW)
      (Runs.bind' (r_aset OUT 35 33 _ d (k := pos) (by simp [e3]) (win_lt hpW) hpW)
      (Runs.bind' (r_add 35 35 23 _ d)
      (Runs.last (r_aset CNT 34 35 _ d (k := key (inp k)) (by simp [e2]) (win_lt hvW) hvW) ?_)
      le_rfl) le_rfl) le_rfl) le_rfl) le_rfl
    refine ⟨⟨h1, h2, ?_, ?_, fun v hv => ?_, fun v hv r hr => ?_⟩, ?_, ?_, ?_⟩
    · exact (((((h3.setv 33 (by decide) _).setv 34 (by decide) _).setv 35 (by decide) _).seta
        _ _ _).setv 35 (by decide) _).seta _ _ _
    · exact (((((h4.setv _ _).setv _ _).setv _ _).seta OUT (by simp) _ _).setv _ _).seta CNT
        (by simp) _ _
    · simp only [St.seta_a, St.setv_a, St.setv_v, St.seta_v, if_true, true_and, Fin.isValue,
        Fin.reduceEq, if_false, hOC.symm, false_and]
      rw [blk_take_succ l key v k hkl, hlk]
      by_cases hvk : v = key (inp k)
      · subst hvk
        rw [if_pos rfl, e3, hone, nv_one_eq, nv_add]
        simp [hpos, Nat.add_assoc]
      · rw [if_neg hvk, h5 v hv, if_neg (Ne.symm hvk), List.append_nil]
    · have := place_out_step l key V k hkl hall (nv w) (B.a OUT) h6 v hv r hr
      simp only [hlk] at this
      simp only [St.seta_a, St.setv_a, St.setv_v, St.seta_v, if_true, true_and, Fin.isValue,
        Fin.reduceEq, if_false, hOC, false_and, e1]
      rw [← this]
    · simp [h33.symm, h34.symm, h35.symm]
    · simp [h33.symm, h34.symm, h35.symm]
    · simp

/-! ## The counting sort -/

theorem csort_runs (KEY IN OUT CNT : Fin NA) (nV VV : Fin NV) (hnV : nV ∉ csS) (hVV : VV ∉ csS)
    (hIC : IN ≠ CNT) (hKC : KEY ≠ CNT) (hIO : IN ≠ OUT) (hKO : KEY ≠ OUT) (hOC : OUT ≠ CNT)
    (A : St w) (c n V Bd : ℕ) (inp key : ℕ → ℕ)
    (hn : A.v nV = nv w n) (hV : A.v VV = nv w V) (hin : ∀ p < n, A.a IN p = nv w (inp p))
    (hkey : ∀ p < n, A.a KEY (inp p) = nv w (key (inp p))) (hkV : ∀ p < n, key (inp p) < V)
    (hnB : n ≤ Bd) (hVB : V ≤ Bd) (hiB : ∀ p < n, inp p ≤ Bd) (hW : Win w Bd) :
    Runs E (csort KEY IN OUT CNT nV VV) A c (300 * (n + V) + 60) (fun B d => d = c ∧ B.e = A.e ∧
      VFr A B csS ∧ AFr A B [OUT, CNT] ∧
      ∀ q < n, B.a OUT q = nv w ((FM ((List.range n).map inp) key V).getD q 0)) := by
  have hC := csClear_runs (E := E) CNT VV hVV A c V hV (hW.mono hVB)
  refine Runs.seq' hC (fun B1 d1 ⟨a1, a2, a3, a4, a5⟩ => ?_) (k2 := n * 128 + 12 + (V * 68 + 14) +
    (n * 158 + 12) + 3) (by omega)
  have hn1 : B1.v nV = nv w n := by rw [a3 nV hnV, hn]
  have hV1 : B1.v VV = nv w V := by rw [a3 VV hVV, hV]
  have hin1 : ∀ p < n, B1.a IN p = nv w (inp p) := by
    intro p hp; rw [a4 IN (by simp [hIC])]; exact hin p hp
  have hkey1 : ∀ p < n, B1.a KEY (inp p) = nv w (key (inp p)) := by
    intro p hp; rw [a4 KEY (by simp [hKC])]; exact hkey p hp
  refine Runs.seq' (csCount_runs (E := E) KEY IN CNT nV hnV hIC hKC B1 d1 n V Bd inp key hn1 hin1
    hkey1 hkV hnB hVB hiB hW a5) (fun B2 d2 ⟨b1, b2, b3, b4, b5⟩ => ?_)
    (k2 := V * 68 + 14 + (n * 158 + 12) + 3) (by omega)
  have hV2 : B2.v VV = nv w V := by rw [b3 VV hVV, hV1]
  refine Runs.seq' (csPrefix_runs (E := E) CNT VV hVV B2 d2 V Bd _ key hV2 hVB hW b5)
    (fun B3 d3 ⟨c1, c2, c3, c4, c5⟩ => ?_) (k2 := n * 158 + 12 + 3) (by omega)
  have hn3 : B3.v nV = nv w n := by rw [c3 nV hnV, b3 nV hnV, hn1]
  have hin3 : ∀ p < n, B3.a IN p = nv w (inp p) := by
    intro p hp; rw [c4 IN (by simp [hIC]), b4 IN (by simp [hIC])]; exact hin1 p hp
  have hkey3 : ∀ p < n, B3.a KEY (inp p) = nv w (key (inp p)) := by
    intro p hp; rw [c4 KEY (by simp [hKC]), b4 KEY (by simp [hKC])]; exact hkey1 p hp
  refine (csPlace_runs (E := E) KEY IN OUT CNT nV hnV hIC hKC hIO hKO hOC B3 d3 n V Bd inp key hn3
    hin3 hkey3 hkV hnB hVB hiB hW c5).mono (by omega) ?_
  rintro B4 d4 ⟨e1, e2, e3, e4, e5⟩
  refine ⟨by rw [e1, c1, b1, a1], by rw [e2, c2, b2, a2], ?_, ?_, e5⟩
  · exact a3.trans (b3.trans (c3.trans e3))
  · exact (a4.mono (by simp)).trans ((b4.mono (by simp)).trans ((c4.mono (by simp)).trans e4))





/-! ## Ranks -/

def cntLt (l : List ℤ) (x : ℤ) : ℕ := (l.filter fun y => decide (y < x)).length

theorem cntLt_take_succ (l : List ℤ) (x : ℤ) (j : ℕ) (hj : j < l.length) :
    cntLt (l.take (j + 1)) x = cntLt (l.take j) x + (if l[j] < x then 1 else 0) := by
  unfold cntLt
  rw [List.take_add_one, List.getElem?_eq_getElem hj, List.filter_append]
  simp only [Option.toList_some, List.filter_cons, List.filter_nil, List.length_append]
  split_ifs <;> simp_all

theorem cntLt_card (l : List ℤ) (hl : l.Nodup) (x : ℤ) :
    cntLt l x = (l.toFinset.filter fun y => y < x).card := by
  unfold cntLt
  rw [← List.toFinset_card_of_nodup (hl.filter _)]
  congr 1
  ext y; simp

theorem cntLt_sorted (S : List ℤ) (hS : S.Pairwise (· < ·)) :
    ∀ k (hk : k < S.length), cntLt S S[k] = k := by
  induction S with
  | nil => intro k hk; simp at hk
  | cons a t ih =>
    intro k hk
    rw [List.pairwise_cons] at hS
    unfold cntLt at ih ⊢
    rcases k with _ | k
    · simp only [List.getElem_cons_zero, List.filter_cons, lt_self_iff_false, decide_false]
      simp only [Bool.false_eq_true, ↓reduceIte, List.length_eq_zero_iff]
      rw [List.filter_eq_nil_iff]
      intro y hy; have := hS.1 y hy; simp; omega
    · simp only [List.getElem_cons_succ, List.filter_cons]
      have hk' : k < t.length := by simpa using hk
      have hlt : a < t[k] := hS.1 _ (List.getElem_mem hk')
      rw [if_pos (by simpa using hlt), List.length_cons, ih hS.2 k hk']

/-- The sorted list of the (distinct) entries of `l`. -/
noncomputable def srt (l : List ℤ) : List ℤ := l.toFinset.sort (· ≤ ·)

theorem srt_lt (l : List ℤ) : (srt l).Pairwise (· < ·) := by
  have := Finset.sortedLT_sort l.toFinset
  exact this.pairwise

theorem srt_nodup (l : List ℤ) : (srt l).Nodup := Finset.sort_nodup _ _

theorem srt_length (l : List ℤ) (hl : l.Nodup) : (srt l).length = l.length := by
  unfold srt; rw [Finset.length_sort, List.toFinset_card_of_nodup hl]

theorem mem_srt (l : List ℤ) (x : ℤ) : x ∈ srt l ↔ x ∈ l := by
  unfold srt; simp

theorem srt_toFinset (l : List ℤ) : (srt l).toFinset = l.toFinset := by
  unfold srt; simp

theorem cntLt_srt (l : List ℤ) (hl : l.Nodup) (x : ℤ) : cntLt l x = cntLt (srt l) x := by
  rw [cntLt_card l hl, cntLt_card _ (srt_nodup l), srt_toFinset]

theorem rank_spec (l : List ℤ) (hl : l.Nodup) (x : ℤ) (hx : x ∈ l) :
    cntLt l x < l.length ∧ (srt l)[cntLt l x]? = some x := by
  rw [← mem_srt] at hx
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
  have := cntLt_sorted _ (srt_lt l) k hk
  rw [cntLt_srt l hl, this]
  refine ⟨by rw [← srt_length l hl]; exact hk, by simp [hk]⟩

theorem rank_inj (l : List ℤ) (hl : l.Nodup) (x y : ℤ) (hx : x ∈ l) (hy : y ∈ l)
    (h : cntLt l x = cntLt l y) : x = y := by
  have h1 := (rank_spec l hl x hx).2
  have h2 := (rank_spec l hl y hy).2
  rw [h] at h1; rw [h1] at h2; exact Option.some.inj h2

theorem rank_of_srt (l : List ℤ) (hl : l.Nodup) (k : ℕ) (hk : k < l.length) :
    (srt l).getD k 0 ∈ l ∧ cntLt l ((srt l).getD k 0) = k := by
  have hk' : k < (srt l).length := by rw [srt_length l hl]; exact hk
  rw [List.getD_eq_getElem _ _ hk']
  refine ⟨(mem_srt l _).1 (List.getElem_mem _), ?_⟩
  rw [cntLt_srt l hl]; exact cntLt_sorted _ (srt_lt l) k hk'

/-! ## Radix sort lists -/

def rl (u : ℕ → ℕ) (Bs m : ℕ) : ℕ → List ℕ
  | 0 => List.range m
  | p + 1 => FM (rl u Bs m p) (fun x => u x / Bs ^ p % Bs) Bs

theorem rl_perm (u : ℕ → ℕ) (Bs m : ℕ) (hBs : 0 < Bs) :
    ∀ p, (rl u Bs m p).Perm (List.range m) := by
  intro p
  induction p with
  | zero => exact List.Perm.refl _
  | succ p ih =>
    exact (FM_perm _ _ _ (fun x _ => Nat.mod_lt _ hBs)).trans ih

theorem rl_length (u : ℕ → ℕ) (Bs m : ℕ) (hBs : 0 < Bs) (p : ℕ) : (rl u Bs m p).length = m := by
  rw [(rl_perm u Bs m hBs p).length_eq]; simp

theorem rl_mem (u : ℕ → ℕ) (Bs m : ℕ) (hBs : 0 < Bs) (p x : ℕ) (hx : x ∈ rl u Bs m p) : x < m := by
  have := (rl_perm u Bs m hBs p).mem_iff.1 hx; simpa using this

theorem rl_sorted (u : ℕ → ℕ) (Bs m : ℕ) (hBs : 0 < Bs) :
    ∀ p, (rl u Bs m p).Pairwise (fun x y => u x % Bs ^ p ≤ u y % Bs ^ p) := by
  intro p
  induction p with
  | zero => simp only [pow_zero, Nat.mod_one, le_refl]; exact List.pairwise_of_forall (fun _ _ => trivial)
  | succ p ih =>
    simp only [rl, FM]
    rw [List.pairwise_flatMap]
    refine ⟨fun v _ => ?_, ?_⟩
    · refine (ih.filter _).imp_of_mem ?_
      intro x y hx hy hxy
      simp only [blk, List.mem_filter, decide_eq_true_eq] at hx hy
      rw [Nat.mod_pow_succ, Nat.mod_pow_succ, hx.2, hy.2]; omega
    · refine (List.pairwise_lt_range).imp_of_mem ?_
      intro v1 v2 _ _ hv x hx y hy
      simp only [blk, List.mem_filter, decide_eq_true_eq] at hx hy
      have h1 : u x % Bs ^ p < Bs ^ p := Nat.mod_lt _ (by positivity)
      have h2 : Bs ^ p * (u x / Bs ^ p % Bs) + Bs ^ p ≤ Bs ^ p * (u y / Bs ^ p % Bs) := by
        rw [hx.2, hy.2, ← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hv
      rw [Nat.mod_pow_succ, Nat.mod_pow_succ]
      have h3 := Nat.zero_le (u y % Bs ^ p)
      generalize u x % Bs ^ p = ex at *
      generalize u y % Bs ^ p = ey at *
      generalize Bs ^ p * (u x / Bs ^ p % Bs) = gx at *
      generalize Bs ^ p * (u y / Bs ^ p % Bs) = gy at *
      omega

theorem rl_sorted_full (u : ℕ → ℕ) (Bs m P : ℕ) (hBs : 0 < Bs) (hu : ∀ x < m, u x < Bs ^ P) :
    (rl u Bs m P).Pairwise (fun x y => u x ≤ u y) := by
  refine (rl_sorted u Bs m hBs P).imp_of_mem ?_
  intro x y hx hy h
  rwa [Nat.mod_eq_of_lt (hu x (rl_mem u Bs m hBs P x hx)),
    Nat.mod_eq_of_lt (hu y (rl_mem u Bs m hBs P y hy))] at h

theorem map_getD_eq (l : List ℕ) (m : ℕ) (hl : l.length = m) :
    (List.range m).map (fun p => l.getD p 0) = l := by
  apply List.ext_getElem
  · simp [hl]
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem _ _ h2]

/-! ## Fisher–Yates facts -/

theorem getD_bound (l : List ℤ) (M : ℤ) (hM : 0 ≤ M) (hl : ∀ x ∈ l, |x| ≤ M) (i : ℕ) :
    |l.getD i 0| ≤ M := by
  rw [List.getD_eq_getElem?_getD]
  cases h : l[i]? with
  | none => simpa using hM
  | some a => exact hl a (List.mem_of_getElem? h)

theorem swapL_bound (l : List ℤ) (M : ℤ) (hM : 0 ≤ M) (hl : ∀ x ∈ l, |x| ≤ M) (i j : ℕ) :
    (RecoveryStorage3SUM.Variant.swapL l i j).length = l.length ∧
      ∀ x ∈ RecoveryStorage3SUM.Variant.swapL l i j, |x| ≤ M := by
  unfold RecoveryStorage3SUM.Variant.swapL
  refine ⟨by simp, fun x hx => ?_⟩
  rcases List.mem_or_eq_of_mem_set hx with h | h
  · rcases List.mem_or_eq_of_mem_set h with h' | h'
    · exact hl x h'
    · rw [h']; exact getD_bound l M hM hl j
  · rw [h]; exact getD_bound l M hM hl i

theorem fy_bound (M : ℤ) (hM : 0 ≤ M) (ω : Coins) :
    ∀ k (l : List ℤ) t c, (∀ x ∈ l, |x| ≤ M) →
      ((fySteps k l t).run ω c).1.length = l.length ∧
        ∀ x ∈ ((fySteps k l t).run ω c).1, |x| ≤ M := by
  intro k
  induction k with
  | zero => intro l t c hl; exact ⟨rfl, hl⟩
  | succ k ih =>
    intro l t c hl
    have hs := swapL_bound l M hM hl t (t + draw (ω c) (l.length - t))
    have := ih (RecoveryStorage3SUM.Variant.swapL l t (t + draw (ω c) (l.length - t))) (t + 1)
      (c + 1) hs.2
    exact ⟨this.1.trans hs.1, this.2⟩

theorem Rl_bound (X : PCtx) (M : ℤ) (hM : 0 ≤ M) (hl : ∀ x ∈ X.as, |x| ≤ M) :
    X.Rl.length = min (X.cfg.s X.n) X.n ∧ ∀ x ∈ X.Rl, |x| ≤ M := by
  have h := fy_bound M hM X.ω (X.cfg.s X.n) X.as 0 0 hl
  have e : X.Rl = ((fySteps (X.cfg.s X.n) X.as 0).run X.ω 0).1.take (X.cfg.s X.n) := by
    unfold PCtx.Rl sampleR Sampler.map
    rw [Sampler.run_bind]; rfl
  rw [e]
  refine ⟨by rw [List.length_take, h.1], fun x hx => h.2 x (List.mem_of_mem_take hx)⟩




theorem sv (C : St w) (x : Fin NV) (u : BitVec w) (y : Fin NV) :
    (C.setv x u).v y = if y = x then u else C.v y := by simp

theorem iv_toInt_of {a K : ℤ} (ha : |a| ≤ K) (hK : 2 * K < 2 ^ w) : (iv w a).toInt = a := by
  apply toInt_iv <;> [skip; skip] <;> (have := abs_le.1 ha; omega)

theorem iv_sub_neg {a b K : ℤ} (ha : |a| ≤ K) (hb : |b| ≤ K) (hK : 4 * K < 2 ^ w) :
    (iv w a - iv w b).toInt < 0 ↔ a < b := by
  rw [← iv_sub, iv_toInt_of (K := 2 * K) _ (by omega)]
  · omega
  · have := abs_le.1 ha; have := abs_le.1 hb; rw [abs_le]; constructor <;> omega

theorem getD_ne (l : List ℤ) (hl : l.Nodup) {i j : ℕ} (hij : i ≠ j) (hi : i < l.length)
    (hj : j < l.length) : l.getD i 0 ≠ l.getD j 0 := by
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
  intro h; exact hij ((hl.getElem_inj_iff).1 h)

/-! ## Rank sort -/

def rkInner (IN : Fin NA) : HS :=
  forLoop 45 0 46 47 (.seq (.aget 48 IN 45) (.seq (.sub 49 48 43) (.ite 49 (.add 44 44 47) .skip)))

def rkBody (IN OUT : Fin NA) (md : Bool) : HS :=
  .seq (.aget 43 IN 40) (.seq (.setc 44 0) (.seq (rkInner IN) (.aset OUT 44 (if md then 43 else 40))))

def rankSort (IN OUT : Fin NA) (md : Bool) : HS := forLoop 40 0 41 42 (rkBody IN OUT md)

def gv (md : Bool) (l : List ℤ) (i : ℕ) : ℤ := if md then l.getD i 0 else (i : ℤ)

def rkS : List (Fin NV) := [40, 41, 42, 43, 44, 45, 46, 47, 48, 49]

theorem rkInner_runs (IN : Fin NA) (B : St w) (c n : ℕ) (l : List ℤ) (x K : ℤ)
    (hK : 4 * K < 2 ^ w) (hx : |x| ≤ K) (hl : ∀ y ∈ l, |y| ≤ K) (hlen : l.length = n)
    (hn : B.v 0 = nv w n) (hW : Win w n)
    (h43 : B.v 43 = iv w x) (h44 : B.v 44 = nv w 0)
    (hin : ∀ j < n, B.a IN j = iv w (l.getD j 0)) :
    Runs E (rkInner IN) B c (n * 44 + 12) (fun B' d => d = c ∧ B'.e = B.e ∧ B'.a = B.a ∧
      VFr B B' [44, 45, 46, 47, 48, 49] ∧ B'.v 44 = nv w (cntLt l x)) := by
  have hnlt := win_lt hW
  let Inv : ℕ → St w → ℕ → Prop := fun k B' d => d = c ∧ B'.e = B.e ∧ B'.a = B.a ∧
    VFr B B' [44, 45, 46, 47, 48, 49] ∧ B'.v 44 = nv w (cntLt (l.take k) x)
  have H := forLoop_runs (E := E) 45 0 46 47 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (.seq (.aget 48 IN 45) (.seq (.sub 49 48 43)
      (.ite 49 (.add 44 44 47) .skip))) n 37 hnlt Inv ?_ ?_ B c
    ⟨rfl, rfl, rfl, VFr.refl _ _, by simp [cntLt, h44]⟩ (by rw [hn, nv_toInt hnlt])
  · refine H.mono (by omega) (fun B' d h => ?_)
    obtain ⟨⟨h1, h2, h3, h4, h5⟩, -⟩ := h
    refine ⟨h1, h2, h3, h4, ?_⟩
    rw [h5, ← hlen, List.take_length]
  · rintro k B' d y u hy ⟨h1, h2, h3, h4, h5⟩
    have hy' : y ≠ 44 := by rcases hy with rfl | rfl | rfl <;> decide
    refine ⟨h1, h2, h3, h4.setv y (by rcases hy with rfl | rfl | rfl <;> decide) u, ?_⟩
    rw [sv, if_neg (Ne.symm hy')]; exact h5
  · intro k hk B' d ⟨h1, h2, h3, h4, h5⟩ hi hone hn'
    have hBi : B'.v 45 = nv w k := v_of_toInt hi
    have hkW : Win w k := hW.mono hk.le
    have hkl : k < l.length := by omega
    have e48 : B'.a IN k = iv w (l.getD k 0) := by rw [h3]; exact hin k hk
    have h43' : B'.v 43 = iv w x := by rw [h4 43 (by decide), h43]
    have hlk : |l.getD k 0| ≤ K := by rw [List.getD_eq_getElem _ _ hkl]; exact hl _ (List.getElem_mem _)
    refine Runs.bind' (r_aget 48 IN 45 B' d (k := k) hBi (win_lt hkW) hkW)
      (Runs.bind' (r_sub 49 48 43 _ d) (Runs.ite (ka := 1) (kb := 0) ?_ ?_) le_rfl) (by omega)
    · intro hneg
      simp only [sv, Fin.isValue, Fin.reduceEq, if_true, if_false, e48, h43'] at hneg
      rw [iv_sub_neg hlk hx hK] at hneg
      refine Runs.last (r_add 44 44 47 _ d) ⟨⟨h1, h2, by simp [h3], ?_, ?_⟩, ?_, ?_, ?_⟩
      · exact ((h4.setv 48 (by decide) _).setv 49 (by decide) _).setv 44 (by decide) _
      · simp only [sv, Fin.isValue, Fin.reduceEq, if_true, if_false, h5, hone]
        rw [cntLt_take_succ l x k hkl, if_pos (by rw [← List.getD_eq_getElem _ 0]; exact hneg),
          nv_one_eq, nv_add]
      · simp [sv]
      · simp [sv]
      · simp [sv]
    · intro hneg
      simp only [sv, Fin.isValue, Fin.reduceEq, if_true, if_false, e48, h43'] at hneg
      rw [iv_sub_neg hlk hx hK] at hneg
      refine (Runs.skip _ d).mono le_rfl (fun B2 d2 h => ?_)
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨⟨h1, h2, by simp [h3], ?_, ?_⟩, ?_, ?_, ?_⟩
      · exact ((h4.setv 48 (by decide) _).setv 49 (by decide) _)
      · simp only [sv, Fin.isValue, Fin.reduceEq, if_true, if_false, h5]
        rw [cntLt_take_succ l x k hkl, if_neg (by rw [← List.getD_eq_getElem _ 0]; exact hneg)]
        rfl
      · simp [sv]
      · simp [sv]
      · simp [sv]

theorem rankSort_runs (IN OUT : Fin NA) (md : Bool) (hIO : IN ≠ OUT) (A : St w) (c n : ℕ)
    (l : List ℤ) (K : ℤ) (hK : 4 * K < 2 ^ w) (hl : ∀ y ∈ l, |y| ≤ K) (hnd : l.Nodup)
    (hlen : l.length = n) (hn : A.v 0 = nv w n) (hW : Win w n)
    (hin : ∀ j < n, A.a IN j = iv w (l.getD j 0)) :
    Runs E (rankSort IN OUT md) A c (n * (n * 44 + 81) + 12) (fun B d => d = c ∧ B.e = A.e ∧
      VFr A B rkS ∧ AFr A B [OUT] ∧
      ∀ k < n, B.a OUT k = iv w (gv md l (l.idxOf ((srt l).getD k 0)))) := by
  have hnlt := win_lt hW
  let Inv : ℕ → St w → ℕ → Prop := fun i B d => d = c ∧ B.e = A.e ∧ VFr A B rkS ∧
    AFr A B [OUT] ∧ ∀ i' < i, B.a OUT (cntLt l (l.getD i' 0)) = iv w (gv md l i')
  have H := forLoop_runs (E := E) 40 0 41 42 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (rkBody IN OUT md) n (n * 44 + 74) hnlt Inv ?_ ?_ A c
    ⟨rfl, rfl, VFr.refl _ _, AFr.refl _ _, fun i' hi' => absurd hi' (Nat.not_lt_zero _)⟩
    (by rw [hn, nv_toInt hnlt])
  · refine H.mono (by nlinarith) (fun B d h => ?_)
    obtain ⟨⟨h1, h2, h3, h4, h5⟩, -⟩ := h
    refine ⟨h1, h2, h3, h4, fun k hk => ?_⟩
    obtain ⟨hmem, hrk⟩ := rank_of_srt l hnd k (by omega)
    have hi : l.idxOf ((srt l).getD k 0) < n := by
      rw [← hlen]; exact List.idxOf_lt_length_iff.2 hmem
    have hg : l.getD (l.idxOf ((srt l).getD k 0)) 0 = (srt l).getD k 0 := by
      rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_idxOf _
    have := h5 _ hi
    rwa [hg, hrk] at this
  · rintro k B d y u hy ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, h2, h3.setv y (by rcases hy with rfl | rfl | rfl <;> decide) u, h4, h5⟩
  · intro k hk B d ⟨h1, h2, h3, h4, h5⟩ hi hone hn'
    have hBi : B.v 40 = nv w k := v_of_toInt hi
    have hkW : Win w k := hW.mono hk.le
    have hkl : k < l.length := by omega
    have hB0 : B.v 0 = nv w n := by rw [h3 0 (by decide), hn]
    have hinB : ∀ j < n, B.a IN j = iv w (l.getD j 0) := by
      intro j hj; rw [h4 IN (by simp [hIO])]; exact hin j hj
    set x := l.getD k 0 with hx
    have hxK : |x| ≤ K := by rw [hx, List.getD_eq_getElem _ _ hkl]; exact hl _ (List.getElem_mem _)
    have hxl : x ∈ l := by rw [hx, List.getD_eq_getElem _ _ hkl]; exact List.getElem_mem _
    obtain ⟨hrlt, -⟩ := rank_spec l hnd x hxl
    have hrW : Win w (cntLt l x) := hW.mono (by omega)
    refine Runs.bind' (r_aget 43 IN 40 B d (k := k) hBi (win_lt hkW) hkW)
      (Runs.bind' (r_setc 44 0 _ d) (Runs.seq' (rkInner_runs (E := E) IN _ d n l x K hK hxK hl
        hlen ?_ hW ?_ ?_ ?_) (fun B1 d1 hB1 => ?_) (k2 := 30) le_rfl) (k2 := n * 44 + 12 + 30)
        (by rw [cC_0])) (by omega)
    · simp only [sv, Fin.isValue, Fin.reduceEq, if_false, hB0]
    · simp only [sv, Fin.isValue, Fin.reduceEq, if_false, if_true]; rw [hinB k hk]
    · simp only [sv, Fin.isValue, Fin.reduceEq, if_true]; exact nv_zero_eq
    · intro j hj; simp only [St.setv_a]; exact hinB j hj
    obtain ⟨b1, b2, b3, b4, b5⟩ := hB1
    have hy : B1.v (if md then 43 else 40) = iv w (gv md l k) := by
      cases md
      · simp only [gv, Bool.false_eq_true, if_false]
        rw [b4 40 (by decide)]; simp only [sv, Fin.isValue, Fin.reduceEq, if_false, hBi]
      · simp only [gv, if_true]
        rw [b4 43 (by decide)]; simp only [sv, Fin.isValue, Fin.reduceEq, if_false, if_true]
        rw [hinB k hk]
    refine Runs.last (r_aset OUT 44 _ B1 d1 (k := cntLt l x) b5 (win_lt hrW) hrW) ?_
    have hA1 : AFr A B1 [OUT] := fun t ht => by rw [b3]; simp only [St.setv_a]; exact h4 t ht
    refine ⟨⟨by rw [b1, h1], by simp [b2, h2], ?_, hA1.seta OUT (by simp) _ _, fun i' hi' => ?_⟩,
      ?_, ?_, ?_⟩
    · exact (((h3.setv 43 (by decide) _).setv 44 (by decide) _).trans (b4.mono (by decide))).seta
        _ _ _
    · simp only [St.seta_a, true_and]
      by_cases hik : i' = k
      · subst hik; rw [if_pos rfl]; exact hy
      · have hi'l : i' < l.length := by omega
        have hne : cntLt l (l.getD i' 0) ≠ cntLt l x := by
          intro h
          have hmem : l.getD i' 0 ∈ l := by
            rw [List.getD_eq_getElem _ _ hi'l]; exact List.getElem_mem _
          exact getD_ne l hnd hik hi'l hkl (rank_inj l hnd _ _ hmem hxl h)
        rw [if_neg hne, b3]; simp only [St.setv_a]; exact h5 i' (by omega)
    · simp only [St.seta_v]; rw [b4 40 (by decide)]; simp [sv]
    · simp only [St.seta_v]; rw [b4 0 (by decide)]; simp [sv]
    · simp only [St.seta_v]; rw [b4 42 (by decide)]; simp [sv]

/-! ## The candidate sums `C⋆` -/

def cvA : HS := .seq (.udiv 52 40 0) (.seq (.umod 53 40 0) (.seq (.aget 54 4 52)
  (.seq (.aget 55 1 53) (.seq (.add 54 54 55) (.aset 12 40 54)))))

def cvBody : HS := .seq cvA (.seq (.sub 56 54 57) (.ite 56 (.mov 57 54) .skip))

theorem cvA_runs (B : St w) (d n k : ℕ) (r b : ℤ) (h40 : B.v 40 = nv w k) (h0 : B.v 0 = nv w n)
    (hkW : Win w k) (hnW : Win w n) (hR : B.a 4 (k / n) = iv w r) (hB : B.a 1 (k % n) = iv w b) :
    Runs E cvA B d 93 (fun B' d' => d' = d ∧ B'.e = B.e ∧ VFr B B' [52, 53, 54, 55] ∧
      AFr B B' [12] ∧ B'.v 54 = iv w (r + b) ∧ (∀ q, q ≠ k → B'.a 12 q = B.a 12 q) ∧
      B'.a 12 k = iv w (r + b)) := by
  have hklt := win_lt hkW
  have hnlt := win_lt hnW
  have hdW : Win w (k / n) := hkW.mono (Nat.div_le_self k n)
  have hmW : Win w (k % n) := hkW.mono (Nat.mod_le k n)
  have ediv : B.v 40 / B.v 0 = nv w (k / n) := by rw [h40, h0, nv_udiv hklt hnlt]
  have emod : B.v 40 % B.v 0 = nv w (k % n) := by rw [h40, h0, nv_umod hklt hnlt]
  refine Runs.bind' (r_udiv 52 40 0 B d) (Runs.bind' (r_umod 53 40 0 _ d) (Runs.bind'
    (r_aget 54 4 52 _ d (k := k / n) ?g1 (win_lt hdW) hdW)
    (Runs.bind' (r_aget 55 1 53 _ d (k := k % n) ?g2 (win_lt hmW) hmW)
    (Runs.bind' (r_add 54 54 55 _ d) (Runs.last (r_aset 12 40 54 _ d (k := k) ?g3 hklt hkW) ?g4)
    (k1 := 1) (k2 := 30) le_rfl) (k1 := 30) (k2 := 31) le_rfl) (k1 := 30) (k2 := 61) le_rfl)
    (k1 := 1) (k2 := 91) le_rfl) (k1 := 1) (k2 := 92) le_rfl
  case g1 => simp only [sv, Fin.isValue, Fin.reduceEq, if_true, if_false, ediv]
  case g2 => simp only [sv, Fin.isValue, Fin.reduceEq, if_true, if_false, emod]
  case g3 => simp only [sv, Fin.isValue, Fin.reduceEq, if_false, h40]
  case g4 =>
    refine ⟨rfl, by simp, ?_, ?_, ?_, ?_, ?_⟩
    · exact (((((VFr.refl B _).setv 52 (by decide) _).setv 53 (by decide) _).setv 54 (by decide)
        _).setv 55 (by decide) _).setv 54 (by decide) _ |>.seta _ _ _
    · exact (((((AFr.refl B _).setv _ _).setv _ _).setv _ _).setv _ _).setv _ _ |>.seta 12
        (by simp) _ _
    · simp only [St.seta_v, sv, Fin.isValue, Fin.reduceEq, if_true, if_false, St.setv_a, hR, hB,
        ← iv_add]
    · intro q hq; simp only [St.seta_a, true_and, if_neg hq, St.setv_a]
    · simp only [St.seta_a, true_and, if_true, sv, Fin.isValue, Fin.reduceEq, if_false,
        St.setv_a, hR, hB, ← iv_add]

def cvBuild : HS := .seq (.setc 57 0) (forLoop 40 50 41 42 cvBody)

def cvf (R bs : List ℤ) (n q : ℕ) : ℤ := R.getD (q / n) 0 + bs.getD (q % n) 0

def cvS : List (Fin NV) := [40, 41, 42, 52, 53, 54, 55, 56, 57]

theorem cvf_bound (R bs : List ℤ) (n q : ℕ) (K : ℤ) (hK : 0 ≤ K) (hR : ∀ y ∈ R, |y| ≤ K)
    (hb : ∀ y ∈ bs, |y| ≤ K) : |cvf R bs n q| ≤ 2 * K := by
  unfold cvf
  have h1 := getD_bound R K hK hR (q / n)
  have h2 := getD_bound bs K hK hb (q % n)
  calc |R.getD (q / n) 0 + bs.getD (q % n) 0| ≤ |R.getD (q / n) 0| + |bs.getD (q % n) 0| :=
        abs_add_le _ _
    _ ≤ 2 * K := by linarith

theorem cvBuild_runs (A : St w) (c n m : ℕ) (R bs : List ℤ) (K : ℤ) (hK0 : 0 ≤ K)
    (hK : 16 * K < 2 ^ w) (hR : ∀ y ∈ R, |y| ≤ K) (hb : ∀ y ∈ bs, |y| ≤ K) (hn1 : 1 ≤ n)
    (hm : m = R.length * n) (hbl : bs.length = n)
    (h0 : A.v 0 = nv w n) (h50 : A.v 50 = nv w m) (hW : Win w m) (hWn : Win w n)
    (hRa : ∀ i < R.length, A.a 4 i = iv w (R.getD i 0))
    (hba : ∀ j < n, A.a 1 j = iv w (bs.getD j 0)) :
    Runs E cvBuild A c (m * 108 + 14) (fun B d => d = c ∧ B.e = A.e ∧ VFr A B cvS ∧
      AFr A B [12] ∧ (∀ q < m, B.a 12 q = iv w (cvf R bs n q)) ∧
      ∃ mn : ℤ, B.v 57 = iv w mn ∧ mn ≤ 0 ∧ -(2 * K) ≤ mn ∧ ∀ q < m, mn ≤ cvf R bs n q) := by
  have hmlt := win_lt hW
  have hnlt := win_lt hWn
  let A1 := A.setv 57 (BitVec.ofInt w 0)
  let Inv : ℕ → St w → ℕ → Prop := fun k B d => d = c ∧ B.e = A.e ∧ VFr A B cvS ∧
    AFr A B [12] ∧ (∀ q < k, B.a 12 q = iv w (cvf R bs n q)) ∧
    ∃ mn : ℤ, B.v 57 = iv w mn ∧ mn ≤ 0 ∧ -(2 * K) ≤ mn ∧ ∀ q < k, mn ≤ cvf R bs n q
  have h50' : A1.v 50 = nv w m := by simp only [A1, sv, Fin.isValue, Fin.reduceEq, if_false, h50]
  have H := forLoop_runs (E := E) 40 50 41 42 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) cvBody m 101 hmlt Inv ?_ ?_ A1 c
    ⟨rfl, rfl, (VFr.refl _ _).setv 57 (by decide) _, AFr.refl _ _,
      fun q hq => absurd hq (Nat.not_lt_zero _), 0, by simp [A1, sv], le_rfl, by linarith,
      fun q hq => absurd hq (Nat.not_lt_zero _)⟩ (by rw [h50', nv_toInt hmlt])
  · refine Runs.bind' (r_setc 57 0 A c) (H.mono le_rfl (fun B d h => h.1)) ?_
    rw [cC_0]; omega
  · rintro k B d y u hy ⟨e1, e2, e3, e4, e5, mn, e6, e7⟩
    have hy' : y ≠ 57 := by rcases hy with rfl | rfl | rfl <;> decide
    refine ⟨e1, e2, e3.setv y (by rcases hy with rfl | rfl | rfl <;> decide) u, e4, e5, mn, ?_, e7⟩
    rw [sv, if_neg (Ne.symm hy')]; exact e6
  · intro k hk B d ⟨e1, e2, e3, e4, e5, mn, e6, e7, e8, e9⟩ hi hone hn'
    have hBi : B.v 40 = nv w k := v_of_toInt hi
    have hkW : Win w k := hW.mono hk.le
    have hB0 : B.v 0 = nv w n := by rw [e3 0 (by decide), h0]
    have hklt := win_lt hkW
    have hqs : k / n < R.length := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]; rw [hm] at hk; exact hk
    have hqn : k % n < n := Nat.mod_lt _ (by omega)
    have eR : B.a 4 (k / n) = iv w (R.getD (k / n) 0) := by
      rw [e4 4 (by decide)]; exact hRa _ hqs
    have eB : B.a 1 (k % n) = iv w (bs.getD (k % n) 0) := by
      rw [e4 1 (by decide)]; exact hba _ hqn
    have hcvK := cvf_bound R bs n k K hK0 hR hb
    have hmnK : |mn| ≤ 2 * K := by rw [abs_le]; constructor <;> linarith
    refine Runs.seq' (cvA_runs (E := E) B d n k _ _ hBi hB0 hkW hWn eR eB) (fun B1 d1 hB1 => ?_)
      (k2 := 8) (by omega)
    obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hB1
    have h57 : B1.v 57 = iv w mn := by rw [b3 57 (by decide), e6]
    have hcv : R.getD (k / n) 0 + bs.getD (k % n) 0 = cvf R bs n k := rfl
    rw [hcv] at b5 b7
    have hA12 : ∀ q < k + 1, B1.a 12 q = iv w (cvf R bs n q) := by
      intro q hq
      by_cases hqk : q = k
      · rw [hqk, b7]
      · rw [b6 q hqk]; exact e5 q (by omega)
    have hfr : VFr A B1 cvS := e3.trans (b3.mono (by decide))
    have hafr : AFr A B1 [12] := e4.trans b4
    have h40 : B1.v 40 = B.v 40 := b3 40 (by decide)
    have h50 : B1.v 50 = B.v 50 := b3 50 (by decide)
    have h42 : B1.v 42 = B.v 42 := b3 42 (by decide)
    refine Runs.bind' (r_sub 56 54 57 B1 d1) (Runs.ite (ka := 2) (kb := 0) ?_ ?_) (by omega)
    · intro hneg
      simp only [sv, Fin.isValue, Fin.reduceEq, if_true, if_false, b5, h57] at hneg
      rw [iv_sub_neg (K := 2 * K) hcvK hmnK (by omega)] at hneg
      refine Runs.last (r_mov 57 54 _ d1) ⟨⟨by rw [b1, e1], by simp [b2, e2],
        (hfr.setv 56 (by decide) _).setv 57 (by decide) _, (hafr.setv _ _).setv _ _,
        fun q hq => by simp only [St.setv_a]; exact hA12 q hq, cvf R bs n k, ?_, by linarith, ?_,
        ?_⟩, ?_, ?_, ?_⟩
      · simp only [sv, Fin.isValue, Fin.reduceEq, if_true, if_false, b5]
      · rw [abs_le] at hcvK; linarith
      · intro q hq
        by_cases hqk : q = k
        · rw [hqk]
        · have := e9 q (by omega); linarith
      · simp only [sv, Fin.isValue, Fin.reduceEq, if_false, h40]
      · simp only [sv, Fin.isValue, Fin.reduceEq, if_false, h50]
      · simp only [sv, Fin.isValue, Fin.reduceEq, if_false, h42]
    · intro hneg
      simp only [sv, Fin.isValue, Fin.reduceEq, if_true, if_false, b5, h57] at hneg
      rw [iv_sub_neg (K := 2 * K) hcvK hmnK (by omega)] at hneg
      refine (Runs.skip _ d1).mono le_rfl (fun B2 d2 h => ?_)
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨⟨by rw [b1, e1], by simp [b2, e2], hfr.setv 56 (by decide) _, hafr.setv _ _,
        fun q hq => by simp only [St.setv_a]; exact hA12 q hq, mn, ?_, e7, e8, ?_⟩, ?_, ?_, ?_⟩
      · simp only [sv, Fin.isValue, Fin.reduceEq, if_false, h57]
      · intro q hq
        by_cases hqk : q = k
        · rw [hqk]; push_neg at hneg; exact hneg
        · exact e9 q (by omega)
      · simp only [sv, Fin.isValue, Fin.reduceEq, if_false, h40]
      · simp only [sv, Fin.isValue, Fin.reduceEq, if_false, h50]
      · simp only [sv, Fin.isValue, Fin.reduceEq, if_false, h42]

def qInit : HS := forLoop 40 50 41 42 (.seq (.aget 52 12 40) (.seq (.sub 52 52 57)
  (.seq (.aset 13 40 52) (.aset 15 40 40))))

theorem qInit_runs (A : St w) (c m : ℕ) (cv : ℕ → ℤ) (mn : ℤ)
    (h50 : A.v 50 = nv w m) (hW : Win w m) (h57 : A.v 57 = iv w mn)
    (hcv : ∀ q < m, A.a 12 q = iv w (cv q)) (hge : ∀ q < m, mn ≤ cv q) :
    Runs E qInit A c (m * 98 + 12) (fun B d => d = c ∧ B.e = A.e ∧ VFr A B [40, 41, 42, 52] ∧
      AFr A B [13, 15] ∧ (∀ q < m, B.a 13 q = nv w (cv q - mn).toNat) ∧
      ∀ q < m, B.a 15 q = nv w q) := by
  have hmlt := win_lt hW
  let Inv : ℕ → St w → ℕ → Prop := fun k B d => d = c ∧ B.e = A.e ∧ VFr A B [40, 41, 42, 52] ∧
    AFr A B [13, 15] ∧ (∀ q < k, B.a 13 q = nv w (cv q - mn).toNat) ∧ ∀ q < k, B.a 15 q = nv w q
  have H := forLoop_runs (E := E) 40 50 41 42 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (.seq (.aget 52 12 40) (.seq (.sub 52 52 57)
      (.seq (.aset 13 40 52) (.aset 15 40 40)))) m 91 hmlt Inv ?_ ?_ A c
    ⟨rfl, rfl, VFr.refl _ _, AFr.refl _ _, fun q hq => absurd hq (Nat.not_lt_zero _),
      fun q hq => absurd hq (Nat.not_lt_zero _)⟩ (by rw [h50, nv_toInt hmlt])
  · exact H.mono (by omega) (fun B d h => h.1)
  · rintro k B d y u hy ⟨e1, e2, e3, e4, e5, e6⟩
    exact ⟨e1, e2, e3.setv y (by rcases hy with rfl | rfl | rfl <;> decide) u, e4, e5, e6⟩
  · intro k hk B d ⟨e1, e2, e3, e4, e5, e6⟩ hi hone hn'
    have hBi : B.v 40 = nv w k := v_of_toInt hi
    have hkW : Win w k := hW.mono hk.le
    have hklt := win_lt hkW
    have e12 : B.a 12 k = iv w (cv k) := by rw [e4 12 (by decide)]; exact hcv k hk
    have e57 : B.v 57 = iv w mn := by rw [e3 57 (by decide), h57]
    have hval : iv w (cv k) - iv w mn = nv w (cv k - mn).toNat := by
      rw [← iv_sub, nv, Int.toNat_of_nonneg (by have := hge k hk; omega)]
    refine Runs.bind' (r_aget 52 12 40 B d (k := k) hBi hklt hkW) (Runs.bind' (r_sub 52 52 57 _ d)
      (Runs.bind' (r_aset 13 40 52 _ d (k := k) (by simp [sv, hBi]) hklt hkW)
      (Runs.last (r_aset 15 40 40 _ d (k := k) (by simp [sv, hBi]) hklt hkW) ?_) le_rfl) le_rfl)
      (by omega)
    refine ⟨⟨e1, e2, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · exact ((((e3.setv 52 (by decide) _).setv 52 (by decide) _).seta _ _ _).seta _ _ _)
    · exact ((((e4.setv _ _).setv _ _).seta 13 (by simp) _ _).seta 15 (by simp) _ _)
    · intro q hq
      simp only [St.seta_a, St.setv_a, Fin.isValue, Fin.reduceEq, false_and, if_false, true_and]
      by_cases hqk : q = k
      · rw [if_pos hqk]; simp only [sv, Fin.isValue, Fin.reduceEq, if_true, St.setv_a, e12, e57,
          ↓reduceIte]; rw [hval, hqk]
      · rw [if_neg hqk]; exact e5 q (by omega)
    · intro q hq
      simp only [St.seta_a, St.setv_a, Fin.isValue, Fin.reduceEq, false_and, if_false, true_and]
      by_cases hqk : q = k
      · rw [if_pos hqk]; simp only [sv, St.seta_v, Fin.isValue, Fin.reduceEq, if_false, hBi, hqk]
      · rw [if_neg hqk]; exact e6 q (by omega)
    · simp [sv]
    · simp [sv]
    · simp [sv]




/-! ## Radix sort -/

def keyLoop : HS := forLoop 40 50 41 42 (.seq (.aget 43 13 40) (.seq (.umod 43 43 51)
  (.aset 14 40 43)))

def cpLoop : HS := forLoop 40 50 41 42 (.seq (.aget 43 16 40) (.seq (.aset 15 40 43)
  (.seq (.aget 43 13 40) (.seq (.udiv 43 43 51) (.aset 13 40 43)))))

def pass : HS := .seq keyLoop (.seq (csort 14 15 16 17 50 51) cpLoop)

def radix (b : ℕ) : HS := .seq (.setc 60 b) (forLoop 56 60 58 59 pass)

theorem keyLoop_runs (A : St w) (c m Bs : ℕ) (g : ℕ → ℕ) (h50 : A.v 50 = nv w m)
    (h51 : A.v 51 = nv w Bs) (hW : Win w m) (hBs : (Bs : ℤ) < 2 ^ (w - 1))
    (hg : ∀ q < m, (g q : ℤ) < 2 ^ (w - 1)) (hQ : ∀ q < m, A.a 13 q = nv w (g q)) :
    Runs E keyLoop A c (m * 68 + 12) (fun B d => d = c ∧ B.e = A.e ∧ VFr A B [40, 41, 42, 43] ∧
      AFr A B [14] ∧ ∀ q < m, B.a 14 q = nv w (g q % Bs)) := by
  have hmlt := win_lt hW
  let Inv : ℕ → St w → ℕ → Prop := fun k B d => d = c ∧ B.e = A.e ∧ VFr A B [40, 41, 42, 43] ∧
    AFr A B [14] ∧ ∀ q < k, B.a 14 q = nv w (g q % Bs)
  have H := forLoop_runs (E := E) 40 50 41 42 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (.seq (.aget 43 13 40) (.seq (.umod 43 43 51) (.aset 14 40 43))) m 61
    hmlt Inv ?_ ?_ A c ⟨rfl, rfl, VFr.refl _ _, AFr.refl _ _, fun q hq => absurd hq (by omega)⟩
    (by rw [h50, nv_toInt hmlt])
  · exact H.mono (by omega) (fun B d h => h.1)
  · rintro k B d y u hy ⟨e1, e2, e3, e4, e5⟩
    exact ⟨e1, e2, e3.setv y (by rcases hy with rfl | rfl | rfl <;> decide) u, e4, e5⟩
  · intro k hk B d ⟨e1, e2, e3, e4, e5⟩ hi hone hn'
    have hBi : B.v 40 = nv w k := v_of_toInt hi
    have hkW : Win w k := hW.mono hk.le
    have hklt := win_lt hkW
    have eQ : B.a 13 k = nv w (g k) := by rw [e4 13 (by decide)]; exact hQ k hk
    have e51 : B.v 51 = nv w Bs := by rw [e3 51 (by decide), h51]
    refine Runs.bind' (r_aget 43 13 40 B d (k := k) hBi hklt hkW) (Runs.bind' (r_umod 43 43 51 _ d)
      (Runs.last (r_aset 14 40 43 _ d (k := k) (by simp [sv, hBi]) hklt hkW) ?_)
      (k1 := 1) (k2 := 30) le_rfl) (k1 := 30) (k2 := 31) (by omega)
    refine ⟨⟨e1, e2, ((e3.setv 43 (by decide) _).setv 43 (by decide) _).seta _ _ _,
      ((e4.setv _ _).setv _ _).seta 14 (by simp) _ _, fun q hq => ?_⟩, ?_, ?_, ?_⟩
    · simp only [St.seta_a, St.setv_a, true_and]
      by_cases hqk : q = k
      · rw [if_pos hqk]; simp only [sv, Fin.isValue, Fin.reduceEq, if_true, if_false, St.setv_a,
          eQ, e51]
        rw [nv_umod (hg k hk) hBs, hqk]
      · rw [if_neg hqk]; exact e5 q (by omega)
    · simp [sv]
    · simp [sv]
    · simp [sv]

theorem cpLoop_runs (A : St w) (c m Bs : ℕ) (g o : ℕ → ℕ) (h50 : A.v 50 = nv w m)
    (h51 : A.v 51 = nv w Bs) (hW : Win w m) (hBs : (Bs : ℤ) < 2 ^ (w - 1))
    (hg : ∀ q < m, (g q : ℤ) < 2 ^ (w - 1)) (hQ : ∀ q < m, A.a 13 q = nv w (g q))
    (hO : ∀ q < m, A.a 16 q = nv w (o q)) :
    Runs E cpLoop A c (m * 128 + 12) (fun B d => d = c ∧ B.e = A.e ∧ VFr A B [40, 41, 42, 43] ∧
      AFr A B [13, 15] ∧ (∀ q < m, B.a 15 q = nv w (o q)) ∧
      ∀ q < m, B.a 13 q = nv w (g q / Bs)) := by
  have hmlt := win_lt hW
  let Inv : ℕ → St w → ℕ → Prop := fun k B d => d = c ∧ B.e = A.e ∧ VFr A B [40, 41, 42, 43] ∧
    AFr A B [13, 15] ∧ (∀ q < k, B.a 15 q = nv w (o q)) ∧ (∀ q < k, B.a 13 q = nv w (g q / Bs)) ∧
    ∀ q, k ≤ q → q < m → B.a 13 q = nv w (g q)
  have H := forLoop_runs (E := E) 40 50 41 42 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (.seq (.aget 43 16 40) (.seq (.aset 15 40 43)
      (.seq (.aget 43 13 40) (.seq (.udiv 43 43 51) (.aset 13 40 43))))) m 121
    hmlt Inv ?_ ?_ A c ⟨rfl, rfl, VFr.refl _ _, AFr.refl _ _, fun q hq => absurd hq (by omega),
      fun q hq => absurd hq (by omega), fun q _ hq => hQ q hq⟩
    (by rw [h50, nv_toInt hmlt])
  · exact H.mono (by omega) (fun B d h => ⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2.1,
      h.1.2.2.2.2.1, h.1.2.2.2.2.2.1⟩)
  · rintro k B d y u hy ⟨e1, e2, e3, e4, e5, e6, e7⟩
    exact ⟨e1, e2, e3.setv y (by rcases hy with rfl | rfl | rfl <;> decide) u, e4, e5, e6, e7⟩
  · intro k hk B d ⟨e1, e2, e3, e4, e5, e6, e7⟩ hi hone hn'
    have hBi : B.v 40 = nv w k := v_of_toInt hi
    have hkW : Win w k := hW.mono hk.le
    have hklt := win_lt hkW
    have eO : B.a 16 k = nv w (o k) := by rw [e4 16 (by decide)]; exact hO k hk
    have eQ : B.a 13 k = nv w (g k) := e7 k le_rfl hk
    have e51 : B.v 51 = nv w Bs := by rw [e3 51 (by decide), h51]
    refine Runs.bind' (r_aget 43 16 40 B d (k := k) hBi hklt hkW)
      (Runs.bind' (r_aset 15 40 43 _ d (k := k) (by simp [sv, hBi]) hklt hkW)
      (Runs.bind' (r_aget 43 13 40 _ d (k := k) (by simp [sv, hBi]) hklt hkW)
      (Runs.bind' (r_udiv 43 43 51 _ d)
      (Runs.last (r_aset 13 40 43 _ d (k := k) (by simp [sv, hBi]) hklt hkW) ?_)
      (k1 := 1) (k2 := 30) le_rfl) (k1 := 30) (k2 := 31) le_rfl) (k1 := 30) (k2 := 61) le_rfl)
      (k1 := 30) (k2 := 91) (by omega)
    refine ⟨⟨e1, e2, ((((e3.setv 43 (by decide) _).seta _ _ _).setv 43 (by decide) _).setv 43
      (by decide) _).seta _ _ _,
      ((((e4.setv _ _).seta 15 (by simp) _ _).setv _ _).setv _ _).seta 13 (by simp) _ _,
      fun q hq => ?_, fun q hq => ?_, fun q hq1 hq2 => ?_⟩, ?_, ?_, ?_⟩
    · simp only [St.seta_a, St.setv_a, Fin.isValue, Fin.reduceEq, false_and, if_false, true_and]
      by_cases hqk : q = k
      · rw [if_pos hqk]; simp only [sv, Fin.isValue, Fin.reduceEq, if_true, if_false, St.setv_a,
          eO, hqk]
      · rw [if_neg hqk]; exact e5 q (by omega)
    · simp only [St.seta_a, St.setv_a, Fin.isValue, Fin.reduceEq, false_and, if_false, true_and]
      by_cases hqk : q = k
      · rw [if_pos hqk]; simp only [sv, St.seta_v, Fin.isValue, Fin.reduceEq, if_true, if_false,
          St.setv_a, St.seta_a, false_and, eQ, e51]
        rw [nv_udiv (hg k hk) hBs, hqk]
      · rw [if_neg hqk]; exact e6 q (by omega)
    · simp only [St.seta_a, St.setv_a, Fin.isValue, Fin.reduceEq, false_and, if_false, true_and]
      rw [if_neg (by omega)]; exact e7 q (by omega) hq2
    · simp [sv]
    · simp [sv]
    · simp [sv]

def radS : List (Fin NV) := [40, 41, 42, 43, 56, 58, 59, 60, 20, 22, 23, 32, 33, 34, 35, 36]

def pS : List (Fin NV) := [40, 41, 42, 43, 20, 22, 23, 32, 33, 34, 35, 36]

theorem pass_runs (A : St w) (c m Bs Bd p : ℕ) (u : ℕ → ℕ) (hBs : 0 < Bs)
    (h50 : A.v 50 = nv w m) (h51 : A.v 51 = nv w Bs) (hmB : m ≤ Bd) (hBB : Bs ≤ Bd) (hW : Win w Bd)
    (hu : ∀ q < m, (u q : ℤ) < 2 ^ (w - 1))
    (hIN : ∀ k < m, A.a 15 k = nv w ((rl u Bs m p).getD k 0))
    (hQ : ∀ q < m, A.a 13 q = nv w (u q / Bs ^ p)) :
    Runs E pass A c (496 * m + 300 * Bs + 84) (fun B d => d = c ∧ B.e = A.e ∧ VFr A B pS ∧
      AFr A B [13, 14, 15, 16, 17] ∧
      (∀ k < m, B.a 15 k = nv w ((rl u Bs m (p + 1)).getD k 0)) ∧
      ∀ q < m, B.a 13 q = nv w (u q / Bs ^ (p + 1))) := by
  have hWm : Win w m := hW.mono hmB
  have hBslt : (Bs : ℤ) < 2 ^ (w - 1) := win_lt (hW.mono hBB)
  have hg : ∀ q < m, ((u q / Bs ^ p : ℕ) : ℤ) < 2 ^ (w - 1) := by
    intro q hq
    have : u q / Bs ^ p ≤ u q := Nat.div_le_self _ _
    have := hu q hq; omega
  refine Runs.seq' (keyLoop_runs (E := E) A c m Bs (fun q => u q / Bs ^ p) h50 h51 hWm hBslt hg hQ)
    (fun B1 d1 hB1 => ?_) (k2 := 300 * (m + Bs) + 60 + (m * 128 + 12)) (by omega)
  obtain ⟨a1, a2, a3, a4, a5⟩ := hB1
  have hlen := rl_length u Bs m hBs p
  have hinp : ∀ k < m, (rl u Bs m p).getD k 0 < m := by
    intro k hk
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact rl_mem u Bs m hBs p _ (List.getElem_mem _)
  have hn1 : B1.v 50 = nv w m := by rw [a3 50 (by decide), h50]
  have hV1 : B1.v 51 = nv w Bs := by rw [a3 51 (by decide), h51]
  have hin1 : ∀ k < m, B1.a 15 k = nv w ((rl u Bs m p).getD k 0) := by
    intro k hk; rw [a4 15 (by decide)]; exact hIN k hk
  have hkey1 : ∀ k < m, B1.a 14 ((rl u Bs m p).getD k 0) =
      nv w (u ((rl u Bs m p).getD k 0) / Bs ^ p % Bs) := fun k hk => a5 _ (hinp k hk)
  refine Runs.seq' (csort_runs (E := E) 14 15 16 17 50 51 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) B1 d1 m Bs Bd (fun k => (rl u Bs m p).getD k 0)
    (fun x => u x / Bs ^ p % Bs) hn1 hV1 hin1 hkey1 (fun k _ => Nat.mod_lt _ hBs) hmB hBB
    (fun k hk => by have := hinp k hk; omega) hW) (fun B2 d2 hB2 => ?_)
    (k2 := m * 128 + 12) (by omega)
  obtain ⟨b1, b2, b3, b4, b5⟩ := hB2
  rw [map_getD_eq _ m hlen] at b5
  have hn2 : B2.v 50 = nv w m := by rw [b3 50 (by decide), hn1]
  have hV2 : B2.v 51 = nv w Bs := by rw [b3 51 (by decide), hV1]
  have hQ2 : ∀ q < m, B2.a 13 q = nv w (u q / Bs ^ p) := by
    intro q hq; rw [b4 13 (by decide), a4 13 (by decide)]; exact hQ q hq
  refine (cpLoop_runs (E := E) B2 d2 m Bs (fun q => u q / Bs ^ p)
    (fun k => (rl u Bs m (p + 1)).getD k 0) hn2 hV2 hWm hBslt hg hQ2 b5).mono le_rfl ?_
  rintro B3 d3 ⟨c1, c2, c3, c4, c5, c6⟩
  refine ⟨by rw [c1, b1, a1], by rw [c2, b2, a2], ?_, ?_, c5, fun q hq => ?_⟩
  · exact ((a3.mono (by decide)).trans (b3.mono (by decide))).trans (c3.mono (by decide))
  · exact ((a4.mono (by decide)).trans (b4.mono (by decide))).trans (c4.mono (by decide))
  · rw [c6 q hq, Nat.div_div_eq_div_mul, pow_succ]

theorem radix_runs (A : St w) (c m Bs Bd b : ℕ) (u : ℕ → ℕ) (hBs : 0 < Bs)
    (h50 : A.v 50 = nv w m) (h51 : A.v 51 = nv w Bs) (hmB : m ≤ Bd) (hBB : Bs ≤ Bd)
    (hblt : (b : ℤ) < 2 ^ (w - 1)) (hW : Win w Bd) (hu : ∀ q < m, (u q : ℤ) < 2 ^ (w - 1))
    (hIN : ∀ k < m, A.a 15 k = nv w k) (hQ : ∀ q < m, A.a 13 q = nv w (u q)) :
    Runs E (radix b) A c (cC b + (b * (496 * m + 300 * Bs + 91) + 12)) (fun B d => d = c ∧
      B.e = A.e ∧ VFr A B radS ∧ AFr A B [13, 14, 15, 16, 17] ∧
      ∀ k < m, B.a 15 k = nv w ((rl u Bs m b).getD k 0)) := by
  let Inv : ℕ → St w → ℕ → Prop := fun p B d => d = c ∧ B.e = A.e ∧ VFr A B radS ∧
    AFr A B [13, 14, 15, 16, 17] ∧ (∀ k < m, B.a 15 k = nv w ((rl u Bs m p).getD k 0)) ∧
    ∀ q < m, B.a 13 q = nv w (u q / Bs ^ p)
  let A1 := A.setv 60 (BitVec.ofInt w b)
  have h60 : (A1.v 60).toInt = b := by
    simp only [A1, sv, if_true]; exact setc_toInt (by positivity) hblt
  have H := forLoop_runs (E := E) 56 60 58 59 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) pass b (496 * m + 300 * Bs + 84) hblt Inv ?_ ?_ A1 c
    ⟨rfl, rfl, (VFr.refl _ _).setv 60 (by decide) _, AFr.refl _ _, fun k hk => by
      simp only [A1, St.setv_a]; rw [hIN k hk]; simp only [rl]
      rw [List.getD_eq_getElem _ _ (by simpa using hk)]; simp,
      fun q hq => by simp only [A1, St.setv_a]; rw [hQ q hq]; simp⟩ h60
  · exact Runs.bind' (r_setc 60 b A c) (H.mono le_rfl (fun B d h => ⟨h.1.1, h.1.2.1, h.1.2.2.1,
      h.1.2.2.2.1, h.1.2.2.2.2.1⟩)) le_rfl
  · rintro k B d y v hy ⟨e1, e2, e3, e4, e5, e6⟩
    exact ⟨e1, e2, e3.setv y (by rcases hy with rfl | rfl | rfl <;> decide) v, e4, e5, e6⟩
  · intro p hp B d ⟨e1, e2, e3, e4, e5, e6⟩ hi hone hn'
    have h50' : B.v 50 = nv w m := by rw [e3 50 (by decide), h50]
    have h51' : B.v 51 = nv w Bs := by rw [e3 51 (by decide), h51]
    refine (pass_runs (E := E) B d m Bs Bd p u hBs h50' h51' hmB hBB hW hu e5 e6).mono le_rfl ?_
    rintro B2 d2 ⟨b1, b2, b3, b4, b5, b6⟩
    refine ⟨⟨by rw [b1, e1], by rw [b2, e2], e3.trans (b3.mono (by decide)), e4.trans b4, b5, b6⟩,
      b3 56 (by decide), b3 60 (by decide), b3 59 (by decide)⟩

/-! ## The sorted table -/

def scCopy : HS := forLoop 40 50 41 42 (.seq (.aget 43 15 40) (.seq (.aget 44 12 43)
  (.aset 18 40 44)))

theorem scCopy_runs (A : St w) (c m : ℕ) (L : ℕ → ℕ) (cv : ℕ → ℤ) (h50 : A.v 50 = nv w m)
    (hW : Win w m) (hL : ∀ k < m, L k < m) (hIN : ∀ k < m, A.a 15 k = nv w (L k))
    (hCV : ∀ q < m, A.a 12 q = iv w (cv q)) :
    Runs E scCopy A c (m * 97 + 12) (fun B d => d = c ∧ B.e = A.e ∧
      VFr A B [40, 41, 42, 43, 44] ∧ AFr A B [18] ∧ ∀ k < m, B.a 18 k = iv w (cv (L k))) := by
  have hmlt := win_lt hW
  let Inv : ℕ → St w → ℕ → Prop := fun k B d => d = c ∧ B.e = A.e ∧
    VFr A B [40, 41, 42, 43, 44] ∧ AFr A B [18] ∧ ∀ q < k, B.a 18 q = iv w (cv (L q))
  have H := forLoop_runs (E := E) 40 50 41 42 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (.seq (.aget 43 15 40) (.seq (.aget 44 12 43) (.aset 18 40 44))) m 90
    hmlt Inv ?_ ?_ A c ⟨rfl, rfl, VFr.refl _ _, AFr.refl _ _, fun q hq => absurd hq (by omega)⟩
    (by rw [h50, nv_toInt hmlt])
  · exact H.mono (by omega) (fun B d h => h.1)
  · rintro k B d y u hy ⟨e1, e2, e3, e4, e5⟩
    exact ⟨e1, e2, e3.setv y (by rcases hy with rfl | rfl | rfl <;> decide) u, e4, e5⟩
  · intro k hk B d ⟨e1, e2, e3, e4, e5⟩ hi hone hn'
    have hBi : B.v 40 = nv w k := v_of_toInt hi
    have hkW : Win w k := hW.mono hk.le
    have hklt := win_lt hkW
    have hLW : Win w (L k) := hW.mono (hL k hk).le
    have eI : B.a 15 k = nv w (L k) := by rw [e4 15 (by decide)]; exact hIN k hk
    have eC : B.a 12 (L k) = iv w (cv (L k)) := by rw [e4 12 (by decide)]; exact hCV _ (hL k hk)
    refine Runs.bind' (r_aget 43 15 40 B d (k := k) hBi hklt hkW)
      (Runs.bind' (r_aget 44 12 43 _ d (k := L k) (by simp [sv, eI]) (win_lt hLW) hLW)
      (Runs.last (r_aset 18 40 44 _ d (k := k) (by simp [sv, hBi]) hklt hkW) ?_)
      (k1 := 30) (k2 := 30) le_rfl) (k1 := 30) (k2 := 60) (by omega)
    refine ⟨⟨e1, e2, ((e3.setv 43 (by decide) _).setv 44 (by decide) _).seta _ _ _,
      ((e4.setv _ _).setv _ _).seta 18 (by simp) _ _, fun q hq => ?_⟩, ?_, ?_, ?_⟩
    · simp only [St.seta_a, St.setv_a, true_and]
      by_cases hqk : q = k
      · rw [if_pos hqk]; simp only [sv, Fin.isValue, Fin.reduceEq, if_true, if_false, St.setv_a,
          eC, hqk]
      · rw [if_neg hqk]; exact e5 q (by omega)
    · simp [sv]
    · simp [sv]
    · simp [sv]




/-! ## Binary search -/

def bsBody : HS := .seq (.add 58 54 55) (.seq (.udiv 58 58 63) (.seq (.aget 61 18 58)
  (.seq (.sub 61 61 52) (.seq (.ite 61 (.add 54 58 42) (.mov 55 58)) (.sub 56 54 55)))))

def fchk : HS := .seq (.setc 57 0) (.seq (.sub 56 54 50) (.ite 56 (.seq (.aget 58 18 54)
  (.seq (.sub 58 58 52) (.seq (.sub 58 58 42) (.ite 58 (.setc 57 1) .skip)))) .skip))

def find : HS := .seq (.setc 54 0) (.seq (.mov 55 50) (.seq (.sub 56 54 55)
  (.seq (.loop 56 bsBody) fchk)))

theorem log_half (d d' : ℕ) (hd : 1 ≤ d) (h : d' ≤ d / 2) : Nat.log 2 (2 * d') < Nat.log 2 (2 * d) := by
  have h2 : Nat.log 2 (2 * d) = Nat.log 2 d + 1 := by
    rw [mul_comm]; exact Nat.log_mul_base (by norm_num) (by omega)
  rcases Nat.eq_zero_or_pos d' with h0 | h0
  · subst h0; simp; omega
  · have : Nat.log 2 (2 * d') ≤ Nat.log 2 d := Nat.log_mono_right (by omega)
    omega

def fS : List (Fin NV) := [54, 55, 56, 57, 58, 61]

theorem bsBody_runs (B : St w) (d m lo hi : ℕ) (sc : ℕ → ℤ) (x K : ℤ) (hK : 8 * K + 4 < 2 ^ w)
    (hx : |x| ≤ K) (hsc : ∀ k < m, |sc k| ≤ K) (hsort : ∀ i j, i ≤ j → j < m → sc i ≤ sc j)
    (hW : Win w (2 * m + 2)) (hcond : lo < hi) (hhm : hi ≤ m)
    (h54 : B.v 54 = nv w lo) (h55 : B.v 55 = nv w hi) (hlo : ∀ k < lo, sc k < x)
    (hhi : ∀ k, hi ≤ k → k < m → x ≤ sc k)
    (h63 : B.v 63 = nv w 2) (h42 : B.v 42 = 1) (h52 : B.v 52 = iv w x)
    (hSC : ∀ k < m, B.a 18 k = iv w (sc k)) :
    Runs E bsBody B d 41 (fun B1 d1 => d1 = d ∧ B1.e = B.e ∧ B1.a = B.a ∧
      VFr B B1 [54, 55, 56, 58, 61] ∧ ∃ lo' hi', lo' ≤ hi' ∧ hi' ≤ m ∧ B1.v 54 = nv w lo' ∧
        B1.v 55 = nv w hi' ∧ B1.v 56 = nv w lo' - nv w hi' ∧ (∀ k < lo', sc k < x) ∧
        (∀ k, hi' ≤ k → k < m → x ≤ sc k) ∧ hi' - lo' ≤ (hi - lo) / 2) := by
  have hlt : ∀ k ≤ 2 * m + 2, (k : ℤ) < 2 ^ (w - 1) := fun k hk => win_lt (hW.mono hk)
  set mid := (lo + hi) / 2 with hmid
  have hm1 : lo ≤ mid := by omega
  have hm2 : mid < hi := by omega
  have hmW : Win w mid := hW.mono (by omega)
  have hK0 : 0 ≤ K := le_trans (abs_nonneg x) hx
  have hdiv : nv w (lo + hi) / nv w 2 = nv w mid := nv_udiv (hlt _ (by omega)) (hlt 2 (by omega))
  have eS : B.a 18 mid = iv w (sc mid) := hSC mid (by omega)
  let Q : St w → ℕ → Prop := fun B1 d1 => d1 = d ∧ B1.e = B.e ∧ B1.a = B.a ∧
    VFr B B1 [54, 55, 56, 58, 61] ∧ ∃ lo' hi', lo' ≤ hi' ∧ hi' ≤ m ∧ B1.v 54 = nv w lo' ∧
      B1.v 55 = nv w hi' ∧ (∀ k < lo', sc k < x) ∧ (∀ k, hi' ≤ k → k < m → x ≤ sc k) ∧
      hi' - lo' ≤ (hi - lo) / 2
  have hQ : ∀ B1 d1, Q B1 d1 → Runs E (.sub 56 54 55) B1 d1 1 (fun B1 d1 => d1 = d ∧
      B1.e = B.e ∧ B1.a = B.a ∧ VFr B B1 [54, 55, 56, 58, 61] ∧ ∃ lo' hi', lo' ≤ hi' ∧ hi' ≤ m ∧
        B1.v 54 = nv w lo' ∧ B1.v 55 = nv w hi' ∧ B1.v 56 = nv w lo' - nv w hi' ∧
        (∀ k < lo', sc k < x) ∧ (∀ k, hi' ≤ k → k < m → x ≤ sc k) ∧ hi' - lo' ≤ (hi - lo) / 2) := by
    rintro B1 d1 ⟨q1, q2, q3, q4, lo', hi', q5, q6, q7, q8, q9, q10, q11⟩
    exact Runs.last (r_sub 56 54 55 B1 d1) ⟨q1, q2, q3, q4.setv 56 (by decide) _,
      lo', hi', q5, q6, by simp [q7], by simp [q8], by simp [q7, q8], q9, q10, q11⟩
  refine Runs.bind' (r_add 58 54 55 B d) (Runs.bind' (r_udiv 58 58 63 _ d)
    (Runs.bind' (r_aget 61 18 58 _ d (k := mid) ?gm (win_lt hmW) hmW)
    (Runs.bind' (r_sub 61 61 52 _ d) (Runs.seq' (Runs.ite (P := Q) (ka := 1) (kb := 2) ?_ ?_) hQ
      (k1 := 7) (k2 := 1) le_rfl)
    (k1 := 1) (k2 := 8) le_rfl) (k1 := 30) (k2 := 9) le_rfl) (k1 := 1) (k2 := 39) le_rfl)
    (k1 := 1) (k2 := 40) le_rfl
  case gm => simp only [sv, Fin.isValue, Fin.reduceEq, if_true, if_false, h54, h55, h63, nv_add, hdiv]
  · intro hneg
    simp only [sv, Fin.isValue, Fin.reduceEq, if_true, if_false, St.setv_a, eS, h52] at hneg
    rw [iv_sub_neg (hsc mid (by omega)) hx (by omega)] at hneg
    refine Runs.last (r_add 54 58 42 _ d) ⟨rfl, by simp, by simp,
      (((((VFr.refl B _).setv 58 (by decide) _).setv 58 (by decide) _).setv 61 (by decide) _).setv
        61 (by decide) _).setv 54 (by decide) _, mid + 1, hi, by omega, hhm, ?_, ?_,
      fun k hk => ?_, hhi, by omega⟩
    · simp only [sv, Fin.isValue, Fin.reduceEq, if_true, if_false, h54, h55, h63, nv_add, hdiv, h42,
        nv_one_eq]
    · simp only [sv, Fin.isValue, Fin.reduceEq, if_false, h55]
    · rcases Nat.lt_or_ge k lo with h | h
      · exact hlo k h
      · exact lt_of_le_of_lt (hsort k mid (by omega) (by omega)) hneg
  · intro hneg
    simp only [sv, Fin.isValue, Fin.reduceEq, if_true, if_false, St.setv_a, eS, h52] at hneg
    rw [iv_sub_neg (hsc mid (by omega)) hx (by omega)] at hneg
    refine Runs.last (r_mov 55 58 _ d) ⟨rfl, by simp, by simp,
      (((((VFr.refl B _).setv 58 (by decide) _).setv 58 (by decide) _).setv 61 (by decide) _).setv
        61 (by decide) _).setv 55 (by decide) _, lo, mid, by omega, by omega, ?_, ?_, hlo,
      fun k hk1 hk2 => ?_, by omega⟩
    · simp only [sv, Fin.isValue, Fin.reduceEq, if_false, h54]
    · simp only [sv, Fin.isValue, Fin.reduceEq, if_true, if_false, h54, h55, h63, nv_add, hdiv]
    · push_neg at hneg; exact le_trans hneg (hsort mid k hk1 hk2)

theorem find_runs (A : St w) (c m : ℕ) (sc : ℕ → ℤ) (x K : ℤ) (hK : 8 * K + 4 < 2 ^ w)
    (hx : |x| ≤ K) (hsc : ∀ k < m, |sc k| ≤ K) (hsort : ∀ i j, i ≤ j → j < m → sc i ≤ sc j)
    (h50 : A.v 50 = nv w m) (h63 : A.v 63 = nv w 2) (h42 : A.v 42 = 1) (h52 : A.v 52 = iv w x)
    (hW : Win w (2 * m + 2)) (hSC : ∀ k < m, A.a 18 k = iv w (sc k)) :
    Runs E find A c (Nat.log 2 (2 * m) * 46 + 100) (fun B d => d = c ∧ B.e = A.e ∧ B.a = A.a ∧
      VFr A B fS ∧ ((B.v 57 = nv w 1 ∧ ∃ k < m, sc k = x) ∨
        (B.v 57 = nv w 0 ∧ ¬ ∃ k < m, sc k = x))) := by
  have hlt : ∀ k ≤ 2 * m + 2, (k : ℤ) < 2 ^ (w - 1) := fun k hk => win_lt (hW.mono hk)
  let Inv : St w → ℕ → Prop := fun B d => d = c ∧ B.e = A.e ∧ B.a = A.a ∧
    VFr A B [54, 55, 56, 58, 61] ∧ ∃ lo hi, lo ≤ hi ∧ hi ≤ m ∧ B.v 54 = nv w lo ∧
      B.v 55 = nv w hi ∧ B.v 56 = nv w lo - nv w hi ∧ (∀ k < lo, sc k < x) ∧
      ∀ k, hi ≤ k → k < m → x ≤ sc k
  let μ : St w → ℕ := fun B => Nat.log 2 (2 * ((B.v 55).toNat - (B.v 54).toNat))
  have HL := hloop_while (E := E) 56 bsBody Inv μ 41 ?step
  case step =>
    rintro B d ⟨e1, e2, e3, e4, lo, hi, hlh, hhm, h54, h55, h56, hlo, hhi⟩ hcond
    rw [h56, nv_lt_iff (hlt lo (by omega)) (hlt hi (by omega))] at hcond
    have hB42 : B.v 42 = 1 := by rw [e4 42 (by decide), h42]
    have hB63 : B.v 63 = nv w 2 := by rw [e4 63 (by decide), h63]
    have hB52 : B.v 52 = iv w x := by rw [e4 52 (by decide), h52]
    refine (bsBody_runs (E := E) B d m lo hi sc x K hK hx hsc hsort hW hcond hhm h54 h55 hlo hhi
      hB63 hB42 hB52 (fun k hk => by rw [e3]; exact hSC k hk)).mono le_rfl ?_
    rintro B1 d1 ⟨q1, q2, q3, q4, lo', hi', q5, q6, q7, q8, q9, q10, q11, q12⟩
    refine ⟨⟨by rw [q1, e1], by rw [q2, e2], by rw [q3, e3], e4.trans q4, lo', hi', q5, q6, q7, q8,
      q9, q10, q11⟩, ?_⟩
    simp only [μ, q7, q8, h54, h55]
    rw [nv_toNat (hlt _ (by omega)), nv_toNat (hlt _ (by omega)), nv_toNat (hlt _ (by omega)),
      nv_toNat (hlt _ (by omega))]
    exact log_half _ _ (by omega) q12
  have hm2 : Win w m := hW.mono (by omega)
  have hK0 : 0 ≤ K := le_trans (abs_nonneg x) hx
  have hfc : ∀ B d, Inv B d ∧ ¬ (B.v 56).toInt < 0 → Runs E fchk B d 49 (fun B' d' => d' = c ∧
      B'.e = A.e ∧ B'.a = A.a ∧ VFr A B' fS ∧ ((B'.v 57 = nv w 1 ∧ ∃ k < m, sc k = x) ∨
        (B'.v 57 = nv w 0 ∧ ¬ ∃ k < m, sc k = x))) := by
    rintro B d ⟨⟨e1, e2, e3, e4, lo, hi, hlh, hhm, h54, h55, h56, hlo, hhi⟩, hex⟩
    rw [h56, nv_lt_iff (hlt lo (by omega)) (hlt hi (by omega))] at hex
    have hB42 : B.v 42 = 1 := by rw [e4 42 (by decide), h42]
    have hB52 : B.v 52 = iv w x := by rw [e4 52 (by decide), h52]
    have hB50 : B.v 50 = nv w m := by rw [e4 50 (by decide), h50]
    have hfr0 : VFr A B fS := e4.mono (by decide)
    refine Runs.bind' (r_setc 57 0 B d) (Runs.bind' (r_sub 56 54 50 _ d)
      (Runs.ite (ka := 41) (kb := 0) ?_ ?_) (k1 := 1) (k2 := 46) le_rfl) (k1 := cC 0) (k2 := 47)
      (by rw [cC_0])
    · intro hneg
      simp only [sv, Fin.isValue, Fin.reduceEq, if_true, if_false, h54, hB50] at hneg
      rw [nv_lt_iff (hlt lo (by omega)) (hlt m (by omega))] at hneg
      have hloW : Win w lo := hW.mono (by omega)
      have hxs : x ≤ sc lo := hhi lo (by omega) hneg
      have eS : B.a 18 lo = iv w (sc lo) := by rw [e3]; exact hSC lo hneg
      have hval : iv w (sc lo) - iv w x - 1 = iv w (sc lo - x - 1) := by
        rw [iv_sub, iv_sub, iv_one]
      have hb : |sc lo - x - 1| ≤ 2 * K + 1 := by
        have := abs_le.1 (hsc lo hneg); have := abs_le.1 hx; rw [abs_le]; constructor <;> linarith
      refine Runs.bind' (r_aget 58 18 54 _ d (k := lo) (by simp [h54]) (win_lt hloW) hloW)
        (Runs.bind' (r_sub 58 58 52 _ d) (Runs.bind' (r_sub 58 58 42 _ d)
        (Runs.ite (ka := 4) (kb := 0) ?_ ?_) (k1 := 1) (k2 := 9) le_rfl) (k1 := 1) (k2 := 10)
        le_rfl) (k1 := 30) (k2 := 11) le_rfl
      · intro h2
        simp only [sv, Fin.isValue, Fin.reduceEq, if_true, if_false, St.setv_a, eS, hB52, hB42,
          hval] at h2
        rw [iv_toInt_of hb (by omega)] at h2
        refine (r_setc 57 1 _ d).mono (by rw [cC_1]) ?_
        rintro B' d' ⟨rfl, rfl⟩
        refine ⟨e1, by simp [e2], by simp [e3], ?_, Or.inl ⟨by simp, lo, hneg, by omega⟩⟩
        exact (((((hfr0.setv 57 (by decide) _).setv 56 (by decide) _).setv 58 (by decide) _).setv
          58 (by decide) _).setv 58 (by decide) _).setv 57 (by decide) _
      · intro h2
        simp only [sv, Fin.isValue, Fin.reduceEq, if_true, if_false, St.setv_a, eS, hB52, hB42,
          hval] at h2
        rw [iv_toInt_of hb (by omega)] at h2
        refine (Runs.skip _ d).mono le_rfl ?_
        rintro B' d' ⟨rfl, rfl⟩
        refine ⟨e1, by simp [e2], by simp [e3], ?_, Or.inr ⟨by simp [nv_zero_eq], ?_⟩⟩
        · exact ((((hfr0.setv 57 (by decide) _).setv 56 (by decide) _).setv 58 (by decide) _).setv
            58 (by decide) _).setv 58 (by decide) _
        · rintro ⟨k, hk, hkx⟩
          rcases Nat.lt_or_ge k lo with h | h
          · have := hlo k h; omega
          · have := hsort lo k h hk; omega
    · intro hneg
      simp only [sv, Fin.isValue, Fin.reduceEq, if_true, if_false, h54, hB50] at hneg
      rw [nv_lt_iff (hlt lo (by omega)) (hlt m (by omega))] at hneg
      refine (Runs.skip _ d).mono le_rfl ?_
      rintro B' d' ⟨rfl, rfl⟩
      refine ⟨e1, by simp [e2], by simp [e3], ?_, Or.inr ⟨by simp [nv_zero_eq], ?_⟩⟩
      · exact (hfr0.setv 57 (by decide) _).setv 56 (by decide) _
      · rintro ⟨k, hk, hkx⟩
        have := hlo k (by omega); omega
  refine Runs.bind' (r_setc 54 0 A c) (Runs.bind' (r_mov 55 50 _ c) (Runs.bind' (r_sub 56 54 55 _ c)
    (Runs.seq' ((HL _ c ?i0).mono (k' := Nat.log 2 (2 * m) * 46 + 5) ?hle (fun _ _ h => h))
      hfc (k2 := 49) le_rfl)
    (k1 := 1) (k2 := Nat.log 2 (2 * m) * 46 + 5 + 49) le_rfl)
    (k1 := 2) (k2 := 1 + (Nat.log 2 (2 * m) * 46 + 5 + 49)) le_rfl)
    (k1 := cC 0) (k2 := 2 + (1 + (Nat.log 2 (2 * m) * 46 + 5 + 49))) ?cst
  case cst => rw [cC_0]; omega
  case hle =>
    simp only [μ, sv, Fin.isValue, Fin.reduceEq, if_true, if_false, h50]
    rw [nv_toNat (hlt m (by omega))]
    simp
  case i0 =>
    refine ⟨rfl, by simp, by simp, ((((VFr.refl A _).setv 54 (by decide) _).setv 55 (by decide)
      _).setv 56 (by decide) _), 0, m, by omega, le_rfl, ?_, ?_, ?_,
      fun k hk => absurd hk (by omega), fun k hk1 hk2 => absurd hk2 (by omega)⟩
    · simp [nv_zero_eq]
    · simp [h50]
    · simp [h50, nv_zero_eq]

/-! ## The marked table -/

def mkA : HS := .seq (.udiv 52 40 0) (.seq (.umod 53 40 0) (.seq (.aget 52 0 52)
  (.seq (.aget 53 2 53) (.add 52 52 53))))

def mkBody : HS := .seq mkA (.seq find (.aset 5 40 57))

def mkLoop : HS := .seq (.setc 63 2) (.seq (.mul 49 0 0) (forLoop 40 49 41 42 mkBody))

theorem mkA_runs (B : St w) (d n k : ℕ) (a b : ℤ) (h40 : B.v 40 = nv w k) (h0 : B.v 0 = nv w n)
    (hkW : Win w k) (hnW : Win w n) (hA : B.a 0 (k / n) = iv w a) (hB : B.a 2 (k % n) = iv w b) :
    Runs E mkA B d 63 (fun B' d' => d' = d ∧ B'.e = B.e ∧ B'.a = B.a ∧ VFr B B' [52, 53] ∧
      B'.v 52 = iv w (a + b)) := by
  have hklt := win_lt hkW
  have hnlt := win_lt hnW
  have hdW : Win w (k / n) := hkW.mono (Nat.div_le_self k n)
  have hmW : Win w (k % n) := hkW.mono (Nat.mod_le k n)
  have ediv : B.v 40 / B.v 0 = nv w (k / n) := by rw [h40, h0, nv_udiv hklt hnlt]
  have emod : B.v 40 % B.v 0 = nv w (k % n) := by rw [h40, h0, nv_umod hklt hnlt]
  refine Runs.bind' (r_udiv 52 40 0 B d) (Runs.bind' (r_umod 53 40 0 _ d) (Runs.bind'
    (r_aget 52 0 52 _ d (k := k / n) ?g1 (win_lt hdW) hdW)
    (Runs.bind' (r_aget 53 2 53 _ d (k := k % n) ?g2 (win_lt hmW) hmW)
    (Runs.last (r_add 52 52 53 _ d) ?g4)
    (k1 := 30) (k2 := 1) le_rfl) (k1 := 30) (k2 := 31) le_rfl) (k1 := 1) (k2 := 61) le_rfl)
    (k1 := 1) (k2 := 62) le_rfl
  case g1 => simp only [sv, Fin.isValue, Fin.reduceEq, if_true, if_false, ediv]
  case g2 => simp only [sv, Fin.isValue, Fin.reduceEq, if_true, if_false, emod]
  case g4 =>
    refine ⟨rfl, by simp, by simp, ?_, ?_⟩
    · exact ((((VFr.refl B _).setv 52 (by decide) _).setv 53 (by decide) _).setv 52 (by decide)
        _).setv 53 (by decide) _ |>.setv 52 (by decide) _
    · simp only [sv, Fin.isValue, Fin.reduceEq, if_true, if_false, St.setv_a, hA, hB, ← iv_add]

def mkS : List (Fin NV) := [40, 41, 42, 49, 52, 53, 54, 55, 56, 57, 58, 61, 63]

def mkP (as bso : List ℤ) (n m : ℕ) (sc : ℕ → ℤ) (q : ℕ) : Prop :=
  ∃ k < m, sc k = as.getD (q / n) 0 + bso.getD (q % n) 0

theorem mkLoop_runs (A : St w) (c n m Bd : ℕ) (as bso : List ℤ) (sc : ℕ → ℤ) (K : ℤ)
    (hK0 : 0 ≤ K) (hK : 16 * K + 4 < 2 ^ w) (has : ∀ y ∈ as, |y| ≤ K) (hbs : ∀ y ∈ bso, |y| ≤ K)
    (hsc : ∀ k < m, |sc k| ≤ 2 * K) (hsort : ∀ i j, i ≤ j → j < m → sc i ≤ sc j) (hn1 : 1 ≤ n)
    (h0 : A.v 0 = nv w n) (h50 : A.v 50 = nv w m) (hW : Win w Bd) (hB1 : n * n ≤ Bd)
    (hB2 : 2 * m + 2 ≤ Bd)
    (hAS : ∀ i < n, A.a 0 i = iv w (as.getD i 0)) (hBSO : ∀ j < n, A.a 2 j = iv w (bso.getD j 0))
    (hSC : ∀ k < m, A.a 18 k = iv w (sc k)) :
    Runs E mkLoop A c (cC 2 + (1 + (n * n * (Nat.log 2 (2 * m) * 46 + 100 + 93 + 7) + 12)))
      (fun B d => d = c ∧ B.e = A.e ∧ VFr A B mkS ∧ AFr A B [5] ∧
        ∀ q < n * n, (B.a 5 q = nv w 1 ∧ mkP as bso n m sc q) ∨
          (B.a 5 q = nv w 0 ∧ ¬ mkP as bso n m sc q)) := by
  have hnn : Win w (n * n) := hW.mono hB1
  have hnnlt := win_lt hnn
  have hnW : Win w n := hW.mono (by nlinarith)
  have hnlt := win_lt hnW
  let A1 := (A.setv 63 (BitVec.ofInt w 2)).setv 49 ((A.setv 63 (BitVec.ofInt w 2)).v 0 *
    (A.setv 63 (BitVec.ofInt w 2)).v 0)
  have h49 : A1.v 49 = nv w (n * n) := by
    simp only [A1, sv, Fin.isValue, Fin.reduceEq, if_true, if_false, h0, nv_mul]
  let Inv : ℕ → St w → ℕ → Prop := fun k B d => d = c ∧ B.e = A.e ∧ VFr A B mkS ∧ AFr A B [5] ∧
    (B.v 63 = nv w 2) ∧ ∀ q < k, (B.a 5 q = nv w 1 ∧ mkP as bso n m sc q) ∨
      (B.a 5 q = nv w 0 ∧ ¬ mkP as bso n m sc q)
  have H := forLoop_runs (E := E) 40 49 41 42 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) mkBody (n * n) (Nat.log 2 (2 * m) * 46 + 100 + 93) hnnlt Inv ?_ ?_ A1 c
    ⟨rfl, rfl, ((VFr.refl A _).setv 63 (by decide) _).setv 49 (by decide) _, AFr.refl _ _,
      by simp [A1, sv], fun q hq => absurd hq (by omega)⟩ (by rw [h49, nv_toInt hnnlt])
  · refine Runs.bind' (r_setc 63 2 A c) (Runs.bind' (r_mul 49 0 0 _ c)
      (H.mono le_rfl (fun B d h => ⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2.1, h.1.2.2.2.2.2⟩))
      (k1 := 1) (k2 := n * n * (Nat.log 2 (2 * m) * 46 + 100 + 93 + 7) + 12) le_rfl) le_rfl
  · rintro k B d y u hy ⟨e1, e2, e3, e4, e5, e6⟩
    have hy' : y ≠ 63 := by rcases hy with rfl | rfl | rfl <;> decide
    refine ⟨e1, e2, e3.setv y (by rcases hy with rfl | rfl | rfl <;> decide) u, e4, ?_, e6⟩
    rw [sv, if_neg (Ne.symm hy')]; exact e5
  · intro k hk B d ⟨e1, e2, e3, e4, e5, e6⟩ hi hone hn'
    have hBi : B.v 40 = nv w k := v_of_toInt hi
    have hkW : Win w k := hnn.mono hk.le
    have hklt := win_lt hkW
    have hB0 : B.v 0 = nv w n := by rw [e3 0 (by decide), h0]
    have hqs : k / n < n := by rw [Nat.div_lt_iff_lt_mul (by omega)]; exact hk
    have hqn : k % n < n := Nat.mod_lt _ (by omega)
    have eA : B.a 0 (k / n) = iv w (as.getD (k / n) 0) := by
      rw [e4 0 (by decide)]; exact hAS _ hqs
    have eB : B.a 2 (k % n) = iv w (bso.getD (k % n) 0) := by
      rw [e4 2 (by decide)]; exact hBSO _ hqn
    have hxK : |as.getD (k / n) 0 + bso.getD (k % n) 0| ≤ 2 * K := by
      have h1 := getD_bound as K hK0 has (k / n)
      have h2 := getD_bound bso K hK0 hbs (k % n)
      calc _ ≤ |as.getD (k / n) 0| + |bso.getD (k % n) 0| := abs_add_le _ _
        _ ≤ 2 * K := by linarith
    refine Runs.seq' (mkA_runs (E := E) B d n k _ _ hBi hB0 hkW hnW eA eB) (fun B1 d1 hB1 => ?_)
      (k2 := Nat.log 2 (2 * m) * 46 + 100 + 30) (by omega)
    obtain ⟨b1, b2, b3, b4, b5⟩ := hB1
    have h50' : B1.v 50 = nv w m := by rw [b4 50 (by decide), e3 50 (by decide), h50]
    have h63' : B1.v 63 = nv w 2 := by rw [b4 63 (by decide), e5]
    have h42' : B1.v 42 = 1 := by rw [b4 42 (by decide), hone]
    have hSC' : ∀ k < m, B1.a 18 k = iv w (sc k) := by
      intro k' hk'; rw [b3, e4 18 (by decide)]; exact hSC k' hk'
    refine Runs.seq' (find_runs (E := E) B1 d1 m sc _ (2 * K) (by omega) hxK hsc hsort h50' h63'
      h42' b5 (hW.mono hB2) hSC') (fun B2 d2 hB2 => ?_) (k2 := 30) le_rfl
    obtain ⟨c1, c2, c3, c4, c5⟩ := hB2
    have h40' : B2.v 40 = nv w k := by rw [c4 40 (by decide), b4 40 (by decide), hBi]
    refine Runs.last (r_aset 5 40 57 B2 d2 (k := k) h40' hklt hkW) ?_
    have hfr : VFr A B2 mkS := (e3.trans (b4.mono (by decide))).trans (c4.mono (by decide))
    have hafr : AFr A B2 [5] := fun t ht => by rw [c3, b3]; exact e4 t ht
    refine ⟨⟨by rw [c1, b1, e1], by simp [c2, b2, e2], hfr.seta _ _ _, hafr.seta 5 (by simp) _ _,
      by simp only [St.seta_v]; rw [c4 63 (by decide), h63'], fun q hq => ?_⟩, ?_, ?_, ?_⟩
    · simp only [St.seta_a, true_and]
      by_cases hqk : q = k
      · rw [if_pos hqk, hqk]
        rcases c5 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr ⟨h1, h2⟩
      · rw [if_neg hqk, c3, b3]; exact e6 q (by omega)
    · simp only [St.seta_v]; rw [c4 40 (by decide), b4 40 (by decide)]
    · simp only [St.seta_v]; rw [c4 49 (by decide), b4 49 (by decide)]
    · simp only [St.seta_v]; rw [c4 42 (by decide), b4 42 (by decide)]




/-! ## Numeric facts -/

theorem lg_two' (n : ℕ) : 2 ≤ lg n := by
  unfold lg
  have : 1 ≤ Nat.log 2 (n + 2) := Nat.le_log_of_pow_le (by norm_num) (by omega)
  omega

theorem two_pow_lg (n : ℕ) : 2 ^ lg n ≤ 2 * n + 4 := by
  unfold lg
  rw [pow_succ]
  have := Nat.pow_log_le_self 2 (show n + 2 ≠ 0 by omega)
  omega

theorem n_lt_pow_lg (n : ℕ) : n + 2 < 2 ^ lg n := by
  unfold lg; exact Nat.lt_pow_succ_log_self (by norm_num) _

theorem log_m_le (n m : ℕ) (hm : m ≤ n * n) : Nat.log 2 (2 * m) ≤ 2 * lg n + 1 := by
  rcases Nat.eq_zero_or_pos m with h | h
  · subst h; simp
  · have h1 := n_lt_pow_lg n
    have h2 : n * n < 2 ^ lg n * 2 ^ lg n := Nat.mul_lt_mul'' (by omega) (by omega)
    have h4 : 2 ^ (2 * lg n) = 2 ^ lg n * 2 ^ lg n := by rw [two_mul, pow_add]
    have h3 : 2 * m < 2 ^ (2 * lg n + 1) := by
      rw [pow_succ, h4]; omega
    have := Nat.log_lt_of_lt_pow (by omega) h3
    omega

def cMK (n m Bs b : ℕ) : ℕ :=
  (n * (n * 44 + 81) + 12) + ((n * (n * 44 + 81) + 12) + (1 + (1 + (cC 4 + (1 +
  ((m * 108 + 14) + ((m * 98 + 12) + ((cC b + (b * (496 * m + 300 * Bs + 91) + 12)) +
  ((m * 97 + 12) + (cC 2 + (1 + (n * n * (Nat.log 2 (2 * m) * 46 + 100 + 93 + 7) + 12))))))))))))

theorem cMK_le (n m b : ℕ) (hn : 1 ≤ n) (hm : m ≤ n * n) :
    cMK n m (n + n + 4) b ≤ (5000 * (b + 1) + cC b) * ((n + 1) ^ 2 * lg n) := by
  have hlgm := log_m_le n m hm
  have hL := lg_two' n
  have hc4 : cC 4 ≤ 20 := by decide
  have hc2 : cC 2 ≤ 20 := by decide
  unfold cMK
  generalize Nat.log 2 (2 * m) = lgm at *
  generalize lg n = L at *
  generalize cC b = cb at *
  obtain ⟨P, hP⟩ : ∃ P, P = (n + 1) ^ 2 * L := ⟨_, rfl⟩
  rw [← hP]
  have hn2 : n * n ≤ P := by
    rw [hP]; calc n * n ≤ (n + 1) ^ 2 * 1 := by nlinarith
      _ ≤ (n + 1) ^ 2 * L := Nat.mul_le_mul_left _ (by omega)
  have hnP : n ≤ P := le_trans (by nlinarith) hn2
  have hmP : m ≤ P := le_trans hm hn2
  have hlg : n * n * lgm ≤ 3 * P := by
    rw [hP]
    calc n * n * lgm ≤ n * n * (2 * L + 1) := Nat.mul_le_mul_left _ hlgm
      _ ≤ (n + 1) ^ 2 * (3 * L) := Nat.mul_le_mul (by nlinarith) (by omega)
      _ = 3 * ((n + 1) ^ 2 * L) := by ring
  have hbm : b * m ≤ b * P := Nat.mul_le_mul_left b hmP
  have hbn : b * n ≤ b * P := Nat.mul_le_mul_left b hnP
  have hb : b ≤ b * P := Nat.le_mul_of_pos_right _ (by omega)
  have hcb : cb ≤ cb * P := Nat.le_mul_of_pos_right _ (by omega)
  have e : (5000 * (b + 1) + cb) * P = 5000 * (b * P) + 5000 * P + cb * P := by ring
  have e2 : n * (n * 44 + 81) = 44 * (n * n) + 81 * n := by ring
  have e3 : b * (496 * m + 300 * (n + n + 4) + 91) = 496 * (b * m) + 600 * (b * n) + 1291 * b := by
    ring
  have e4 : n * n * (lgm * 46 + 100 + 93 + 7) = 46 * (n * n * lgm) + 200 * (n * n) := by ring
  rw [e, e2, e3, e4]
  omega

/-! ## Marked set -/

theorem marked_iff' (R bs : List ℤ) (n m : ℕ) (L : List ℕ) (hm : m = R.length * n)
    (hbl : bs.length = n) (hn : 0 < n) (hL : L.Perm (List.range m)) (x : ℤ) :
    x ∈ markedSet R.toFinset bs.toFinset ↔ ∃ k < m, cvf R bs n (L.getD k 0) = x := by
  have hLl : L.length = m := by rw [hL.length_eq]; simp
  unfold markedSet
  simp only [Finset.mem_image, Finset.mem_product, List.mem_toFinset, Prod.exists]
  constructor
  · rintro ⟨r, b', ⟨hr, hb'⟩, rfl⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb'
    have hq : i * n + j < m := by rw [hm]; rw [hbl] at hj; nlinarith
    have hqL : i * n + j ∈ L := hL.mem_iff.2 (List.mem_range.2 hq)
    obtain ⟨k, hk, hkq⟩ := List.getElem_of_mem hqL
    refine ⟨k, by omega, ?_⟩
    rw [List.getD_eq_getElem _ _ hk, hkq]
    unfold cvf
    have hjn : j < n := by omega
    have e1 : (i * n + j) / n = i := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hjn, zero_add]
    have e2 : (i * n + j) % n = j := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hjn]
    rw [e1, e2, List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
  · rintro ⟨k, hk, hkx⟩
    have hkL : k < L.length := by omega
    have hq : L.getD k 0 < m := by
      rw [List.getD_eq_getElem _ _ hkL]
      have := hL.mem_iff.1 (List.getElem_mem hkL); simpa using this
    have hi : L.getD k 0 / n < R.length := by
      rw [Nat.div_lt_iff_lt_mul hn]; rw [hm] at hq; exact hq
    have hj : L.getD k 0 % n < bs.length := by rw [hbl]; exact Nat.mod_lt _ hn
    refine ⟨R.getD (L.getD k 0 / n) 0, bs.getD (L.getD k 0 % n) 0, ⟨?_, ?_⟩, hkx⟩
    · rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem _
    · rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem _

/-! ## Stage transport -/

theorem S_R_congr (X : PCtx) (A B : St X.w)
    (hv : ∀ x : Fin NV, x.val < 16 → B.v x = A.v x)
    (ha0 : B.a 0 = A.a 0) (ha1 : B.a 1 = A.a 1) (ha4 : B.a 4 = A.a 4) (h : X.S_R A) : X.S_R B := by
  simp only [PCtx.S_R, PCtx.S_par, PCtx.S_in, VI, ALo] at h ⊢
  rw [hv vN (by decide), hv vWH (by decide), hv vLG (by decide),
    hv vTAU (by decide), hv vL (by decide), hv vS (by decide),
    hv vRP (by decide), hv vK (by decide), hv vJ (by decide),
    hv vNA (by decide), hv vT (by decide), hv vTH (by decide),
    hv vBR (by decide), show aAS = 0 from rfl, show aBS = 1 from rfl, show aRV = 4 from rfl, ha0,
    ha1, ha4]
  exact h

/-! ## The phase -/

def mkProg (b : ℕ) : HS :=
  .seq (rankSort 0 3 false) (.seq (rankSort 1 2 true) (.seq (.mul 50 5 0) (.seq (.add 51 0 0)
  (.seq (.setc 43 4) (.seq (.add 51 51 43) (.seq cvBuild (.seq qInit (.seq (radix b)
  (.seq scCopy mkLoop)))))))))

theorem mkProg_evalFree (b : ℕ) : (mkProg b).EvalFree := by
  simp [mkProg, rankSort, rkBody, rkInner, cvBuild, cvBody, cvA, qInit, radix, pass,
    keyLoop, cpLoop, csort, csClear, csCount, csPrefix, csPlace, scCopy, mkLoop, mkBody, mkA, find,
    bsBody, fchk, forLoop, HS.EvalFree]

theorem allV_ge : ∀ x ∈ ([20, 22, 23, 32, 33, 34, 35, 36, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49,
    50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 63] : List (Fin NV)), 20 ≤ x.val := by decide

theorem mk_main (X : PCtx) (hG : X.Good) (hn0 : X.cfg.n0 < X.n) (A : St X.w) (c : ℕ)
    (hR : X.S_R A) (hext : X.ExtInit A) :
    Runs X.E (mkProg X.b) A c (cMK X.n (X.cfg.s X.n * X.n) (X.n + X.n + 4) X.b)
      (fun A' c' => X.S_mk A' ∧ X.ExtInit A' ∧ c' = c) := by
  obtain ⟨hLeg, hWO, hc, ha, hD⟩ := hG
  obtain ⟨h16, hWK, hWin, -, -, -, -⟩ := hWO
  set n := X.n with hn
  have h16w : 16 ≤ X.w := h16
  have hWKw : 8 * X.H * (n + 2) ^ X.kp < 2 ^ (X.w - 2) := hWK
  have hn1 : 1 ≤ n := by omega
  set s := X.cfg.s n with hs
  set m := s * n with hm
  set Bd := bigI X.cfg n + X.Gd.P.length with hBd
  have hWinw : Win X.w Bd := hWin
  set K : ℤ := (X.H : ℤ) * ((n : ℤ) + 2) ^ X.kp with hK
  have hK0 : 0 ≤ K := by positivity
  have hsn : s ≤ n := min_le_right _ _
  have hmn : m ≤ n * n := Nat.mul_le_mul_right _ hsn
  -- width facts
  have hpw : (2 : ℤ) ^ X.w = 4 * 2 ^ (X.w - 2) := by
    rw [show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
  have hpw1 : (2 : ℤ) ^ (X.w - 1) = 2 * 2 ^ (X.w - 2) := by
    rw [← pow_succ']; congr 1; omega
  have hWK' : 8 * K < 2 ^ (X.w - 2) := by
    have : ((8 * X.H * (n + 2) ^ X.kp : ℕ) : ℤ) < ((2 ^ (X.w - 2) : ℕ) : ℤ) := by exact_mod_cast hWKw
    push_cast at this; rw [hK]; linarith
  have h16' : (65536 : ℤ) ≤ 2 ^ X.w := by
    have : (2 : ℤ) ^ 16 ≤ 2 ^ X.w := pow_le_pow_right₀ (by norm_num) h16w
    norm_num at this; exact this
  have hK32 : 32 * K + 4 ≤ 2 ^ X.w := by omega
  have hbig : 4 * (n + 2) ^ 2 ≤ Bd := by
    have h1 : 12 ^ 4 ≤ (X.cfg.cJ + X.cfg.cK + X.cfg.cA + 12) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    have h2 : (n + 2) ^ 2 ≤ (n + 2) ^ 10 := Nat.pow_le_pow_right (by omega) (by omega)
    have : 4 * (n + 2) ^ 2 ≤ bigI X.cfg n := by
      unfold bigI
      calc 4 * (n + 2) ^ 2 ≤ 12 ^ 4 * (n + 2) ^ 10 := by omega
        _ ≤ _ := Nat.mul_le_mul h1 le_rfl
    omega
  have hsq : (n + 2) ^ 2 = n * n + 4 * n + 4 := by ring
  have hnB : n * n ≤ Bd := by omega
  have hWn : Win X.w n := hWinw.mono (by omega)
  have hWm : Win X.w m := hWinw.mono (by omega)
  have hnlt := win_lt hWn
  have hblt : (X.b : ℤ) < 2 ^ (X.w - 1) := by
    have hL := lg_two' n
    have hwb : X.w = X.b * lg n := rfl
    have h1 : X.b ≤ X.w - 1 := by
      rcases Nat.eq_zero_or_pos X.b with h | h
      · omega
      · have : X.b * 2 ≤ X.b * lg n := Nat.mul_le_mul_left _ hL
        rw [hwb]; omega
    have h2 : X.w - 1 < 2 ^ (X.w - 1) := Nat.lt_two_pow_self
    exact_mod_cast (show X.b < 2 ^ (X.w - 1) by omega)
  -- input facts
  have has : ∀ y ∈ X.as, |y| ≤ K := fun y hy => hLeg.as_bounded y hy
  have hbs : ∀ y ∈ X.bs, |y| ≤ K := fun y hy => hLeg.bs_bounded y hy
  have hbso : ∀ y ∈ srt X.bs, |y| ≤ K := fun y hy => hbs y ((mem_srt _ _).1 hy)
  have hbl : X.bs.length = n := hLeg.bs_length
  obtain ⟨hRl, hRb⟩ := Rl_bound X K hK0 has
  have hRl' : X.Rl.length = s := by rw [hRl]; exact min_eq_left hsn
  have h0 : A.v 0 = nv X.w n := v_of_toInt hR.1.1.1
  have h5 : A.v 5 = nv X.w s := v_of_toInt hR.1.2.2.2.2.1
  have hAS : ∀ j < n, A.a 0 j = iv X.w (X.as.getD j 0) := by
    intro j hj; rw [← iv_toInt (A.a 0 j)]; have := hR.1.1.2.2.1 j hj; rw [zero_add] at this
    exact congrArg (iv X.w) this
  have hBS : ∀ j < n, A.a 1 j = iv X.w (X.bs.getD j 0) := by
    intro j hj; rw [← iv_toInt (A.a 1 j)]
    have := hR.1.1.2.2.2.1 j (by rw [hbl]; exact hj); rw [zero_add] at this
    exact congrArg (iv X.w) this
  have hRV : ∀ i < X.Rl.length, A.a 4 i = iv X.w (X.Rl.getD i 0) := by
    intro i hi; rw [← iv_toInt (A.a 4 i)]; have := hR.2 i hi; rw [zero_add] at this
    exact congrArg (iv X.w) this
  -- phase 1, 2: rank sorts
  refine Runs.seq (rankSort_runs (E := X.E) 0 3 false (by decide) A c n X.as K (by omega) has
    hLeg.as_nodup rfl h0 hWn hAS) (fun B1 d1 hB1 => ?_)
  obtain ⟨a1, a2, a3, a4, a5⟩ := hB1
  have h0' : B1.v 0 = nv X.w n := by rw [a3 0 (by decide), h0]
  refine Runs.seq (rankSort_runs (E := X.E) 1 2 true (by decide) B1 d1 n X.bs K (by omega) hbs
    hLeg.bs_nodup hbl h0' hWn (fun j hj => by rw [a4 1 (by decide)]; exact hBS j hj))
    (fun B2 d2 hB2 => ?_)
  obtain ⟨b1, b2, b3, b4, b5⟩ := hB2
  -- phase 3: m and Bs
  refine Runs.seq (r_mul 50 5 0 B2 d2) (fun B3 d3 hB3 => ?_)
  obtain ⟨rfl, hd3⟩ := hB3
  refine Runs.seq (r_add 51 0 0 _ d3) (fun B4 d4 hB4 => ?_)
  obtain ⟨rfl, hd4⟩ := hB4
  refine Runs.seq (r_setc 43 4 _ d4) (fun B5 d5 hB5 => ?_)
  obtain ⟨rfl, hd5⟩ := hB5
  refine Runs.seq (r_add 51 51 43 _ d5) (fun B6' d6 hB6' => ?_)
  obtain ⟨rfl, hd6⟩ := hB6'
  have hBsP : (n + n + 4 : ℕ) ≤ Bd := by omega
  have hWBs : Win X.w (n + n + 4) := hWinw.mono hBsP
  set B6 := (((B2.setv 50 (B2.v 5 * B2.v 0)).setv 51 ((B2.setv 50 (B2.v 5 * B2.v 0)).v 0 +
    (B2.setv 50 (B2.v 5 * B2.v 0)).v 0)).setv 43 (BitVec.ofInt X.w 4)).setv 51
    ((((B2.setv 50 (B2.v 5 * B2.v 0)).setv 51 ((B2.setv 50 (B2.v 5 * B2.v 0)).v 0 +
    (B2.setv 50 (B2.v 5 * B2.v 0)).v 0)).setv 43 (BitVec.ofInt X.w 4)).v 51 +
    (((B2.setv 50 (B2.v 5 * B2.v 0)).setv 51 ((B2.setv 50 (B2.v 5 * B2.v 0)).v 0 +
    (B2.setv 50 (B2.v 5 * B2.v 0)).v 0)).setv 43 (BitVec.ofInt X.w 4)).v 43) with hB6
  have hB2_0 : B2.v 0 = nv X.w n := by rw [b3 0 (by decide), h0']
  have hB2_5 : B2.v 5 = nv X.w s := by rw [b3 5 (by decide), a3 5 (by decide), h5]
  have f0 : B6.v 0 = nv X.w n := by simp only [hB6, sv, Fin.isValue, Fin.reduceEq, if_false, hB2_0]
  have f50 : B6.v 50 = nv X.w m := by
    simp only [hB6, sv, Fin.isValue, Fin.reduceEq, if_true, if_false, hB2_0, hB2_5, nv_mul]
    rfl
  have f51 : B6.v 51 = nv X.w (n + n + 4) := by
    simp only [hB6, sv, Fin.isValue, Fin.reduceEq, if_true, if_false, hB2_0, nv_add]
    rw [show (BitVec.ofInt X.w 4) = nv X.w 4 by simp [nv, iv], nv_add]
  have fa : B6.a = B2.a := by simp [hB6]
  have fe : B6.e = B2.e := by simp [hB6]
  have fV : VFr B2 B6 [50, 51, 43] := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
    simp only [hB6, sv, if_neg hx.1, if_neg hx.2.1, if_neg hx.2.2]
  -- phase 4: candidate sums
  have hRa6 : ∀ i < X.Rl.length, B6.a 4 i = iv X.w (X.Rl.getD i 0) := by
    intro i hi; rw [fa, b4 4 (by decide), a4 4 (by decide)]; exact hRV i hi
  have hba6 : ∀ j < n, B6.a 1 j = iv X.w (X.bs.getD j 0) := by
    intro j hj; rw [fa, b4 1 (by decide), a4 1 (by decide)]; exact hBS j hj
  refine Runs.seq (cvBuild_runs (E := X.E) B6 d6 n m X.Rl X.bs K hK0 (by omega) hRb hbs hn1
    (by rw [hRl']) hbl f0 f50 hWm hWn hRa6 hba6) (fun B7 d7 hB7 => ?_)
  obtain ⟨c1, c2, c3, c4, c5, mn, c6, c7, c8, c9⟩ := hB7
  -- phase 5: keys
  have g50a : B7.v 50 = nv X.w m := by rw [c3 50 (by decide), f50]
  refine Runs.seq (qInit_runs (E := X.E) B7 d7 m (cvf X.Rl X.bs n) mn g50a hWm c6 c5 c9)
    (fun B8 d8 hB8 => ?_)
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := hB8
  -- phase 6: radix sort
  set u : ℕ → ℕ := fun q => (cvf X.Rl X.bs n q - mn).toNat with hu
  have hcvK : ∀ q, |cvf X.Rl X.bs n q| ≤ 2 * K := fun q => cvf_bound _ _ _ _ K hK0 hRb hbs
  have huK : ∀ q < m, (u q : ℤ) ≤ 4 * K := by
    intro q hq; simp only [hu]; have := abs_le.1 (hcvK q); have := c9 q hq
    rw [Int.toNat_of_nonneg (by linarith)]
    linarith
  have hulr : ∀ q < m, (u q : ℤ) < 2 ^ (X.w - 1) := fun q hq => by have := huK q hq; omega
  have g50b : B8.v 50 = nv X.w m := by rw [q3 50 (by decide), g50a]
  have g51b : B8.v 51 = nv X.w (n + n + 4) := by rw [q3 51 (by decide), c3 51 (by decide), f51]
  refine Runs.seq (radix_runs (E := X.E) B8 d8 m (n + n + 4) Bd X.b u (by omega) g50b g51b
    (by omega) hBsP hblt hWinw hulr q6 q5) (fun B9 d9 hB9 => ?_)
  obtain ⟨r1, r2, r3, r4, r5⟩ := hB9
  -- phase 7: sorted table
  set L := rl u (n + n + 4) m X.b with hL
  have hLperm : L.Perm (List.range m) := rl_perm _ _ _ (by omega) _
  have hLlen : L.length = m := rl_length _ _ _ (by omega) _
  have hLm : ∀ k < m, L.getD k 0 < m := by
    intro k hk; rw [List.getD_eq_getElem _ _ (by omega)]
    exact rl_mem _ _ _ (by omega) _ _ (List.getElem_mem _)
  have g50c : B9.v 50 = nv X.w m := by rw [r3 50 (by decide), g50b]
  have hCV9 : ∀ q < m, B9.a 12 q = iv X.w (cvf X.Rl X.bs n q) := by
    intro q hq; rw [r4 12 (by decide), q4 12 (by decide)]; exact c5 q hq
  refine Runs.seq (scCopy_runs (E := X.E) B9 d9 m (fun k => L.getD k 0) (cvf X.Rl X.bs n) g50c
    hWm hLm r5 hCV9) (fun B10 d10 hB10 => ?_)
  obtain ⟨s1, s2, s3, s4, s5⟩ := hB10
  -- phase 8: marked table
  have hsorted : ∀ i j, i ≤ j → j < m →
      cvf X.Rl X.bs n (L.getD i 0) ≤ cvf X.Rl X.bs n (L.getD j 0) := by
    have hpw2 : ∀ x < m, u x < (n + n + 4) ^ X.b := by
      intro x hx
      have h1 : (u x : ℤ) < 2 ^ X.w := by have := huK x hx; omega
      have h2 : 2 ^ X.w ≤ (n + n + 4) ^ X.b := by
        rw [show X.w = lg n * X.b by simp only [wordWidth, lg, mul_comm]; rfl, pow_mul]
        exact Nat.pow_le_pow_left (by have := two_pow_lg n; omega) _
      have : u x < 2 ^ X.w := by exact_mod_cast h1
      omega
    have hP := rl_sorted_full u (n + n + 4) m X.b (by omega) hpw2
    rw [← hL] at hP
    intro i j hij hj
    rcases Nat.eq_or_lt_of_le hij with h | h
    · rw [h]
    · rw [List.pairwise_iff_getElem] at hP
      have := hP i j (by omega) (by omega) h
      rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
      have e1 := c9 _ (hLm i (by omega)); have e2 := c9 _ (hLm j hj)
      rw [List.getD_eq_getElem _ _ (by omega)] at e1
      rw [List.getD_eq_getElem _ _ (by omega)] at e2
      simp only [hu] at this
      omega
  have g0d : B10.v 0 = nv X.w n := by
    rw [s3 0 (by decide), r3 0 (by decide), q3 0 (by decide), c3 0 (by decide), f0]
  have g50d : B10.v 50 = nv X.w m := by rw [s3 50 (by decide), g50c]
  have hAS10 : ∀ i < n, B10.a 0 i = iv X.w (X.as.getD i 0) := by
    intro i hi
    rw [s4 0 (by decide), r4 0 (by decide), q4 0 (by decide), c4 0 (by decide), fa,
      b4 0 (by decide), a4 0 (by decide)]
    exact hAS i hi
  have hgv : ∀ j < n, gv true X.bs (X.bs.idxOf ((srt X.bs).getD j 0)) = (srt X.bs).getD j 0 := by
    intro j hj
    simp only [gv, if_true]
    have hmem := (rank_of_srt X.bs hLeg.bs_nodup j (by omega)).1
    rw [List.getD_eq_getElem _ _ (List.idxOf_lt_length_iff.2 hmem)]
    exact List.getElem_idxOf _
  have hBSO10 : ∀ j < n, B10.a 2 j = iv X.w ((srt X.bs).getD j 0) := by
    intro j hj
    rw [s4 2 (by decide), r4 2 (by decide), q4 2 (by decide), c4 2 (by decide), fa, b5 j hj,
      hgv j hj]
  have hSC10 : ∀ k < m, B10.a 18 k = iv X.w (cvf X.Rl X.bs n (L.getD k 0)) := s5
  refine (mkLoop_runs (E := X.E) B10 d10 n m Bd X.as (srt X.bs)
    (fun k => cvf X.Rl X.bs n (L.getD k 0)) K hK0 (by omega) has hbso (fun k _ => hcvK _) hsorted
    hn1 g0d g50d hWinw hnB (by omega) hAS10 hBSO10 hSC10).mono le_rfl ?_
  rintro B11 d11 ⟨m1, m2, m3, m4, m5⟩
  have hfv : VFr A B11 [20, 22, 23, 32, 33, 34, 35, 36, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49,
      50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 63] :=
    (((((((a3.mono (by decide)).trans (b3.mono (by decide))).trans (fV.mono (by decide))).trans
      (c3.mono (by decide))).trans (q3.mono (by decide))).trans (r3.mono (by decide))).trans
      (s3.mono (by decide))).trans (m3.mono (by decide))
  have hfa : ∀ t : Fin NA, t ∉ ([2, 3, 5, 12, 13, 14, 15, 16, 17, 18] : List (Fin NA)) →
      B11.a t = A.a t := by
    intro t ht
    have h1 : ∀ l : List (Fin NA), l ⊆ [2, 3, 5, 12, 13, 14, 15, 16, 17, 18] → t ∉ l :=
      fun l hl h => ht (hl h)
    rw [m4 t (h1 _ (by decide)), s4 t (h1 _ (by decide)), r4 t (h1 _ (by decide)),
      q4 t (h1 _ (by decide)), c4 t (h1 _ (by decide)), fa, b4 t (h1 _ (by decide)),
      a4 t (h1 _ (by decide))]
  have hB11_2 : ∀ j < n, B11.a 2 j = iv X.w ((srt X.bs).getD j 0) := by
    intro j hj; rw [m4 2 (by decide)]; exact hBSO10 j hj
  have hB11_3 : B11.a 3 = B1.a 3 := by
    rw [m4 3 (by decide), s4 3 (by decide), r4 3 (by decide), q4 3 (by decide), c4 3 (by decide),
      fa, b4 3 (by decide)]
  have hK2 : 2 * K < 2 ^ X.w := by omega
  refine ⟨⟨S_R_congr X A B11 (fun x hx => hfv x (fun h => by have := allV_ge x h; omega))
    (hfa 0 (by decide)) (hfa 1 (by decide)) (hfa 4 (by decide)) hR, ?_, ?_, ?_⟩,
    fun q => by rw [m2, s2, r2, q2, c2, fe, b2, a2]; exact hext q, ?_⟩
  · -- sorted B
    intro i hi
    have hi' : i < n := by
      have : X.bso.length = n := by
        show (srt X.bs).length = n; rw [srt_length _ hLeg.bs_nodup, hbl]
      omega
    show (B11.a 2 (0 + i)).toInt = (srt X.bs).getD i 0
    rw [zero_add, hB11_2 i hi', iv_toInt_of (getD_bound _ K hK0 hbso i) hK2]
  · -- sorted index list of A
    intro i hi
    have hlen : (asoL X.as).length = n := by
      simp only [asoL, List.length_map]; exact srt_length _ hLeg.as_nodup
    have hi' : i < n := by omega
    have hsl : i < (srt X.as).length := by rw [srt_length _ hLeg.as_nodup]; exact hi'
    show (B11.a 3 (0 + i)).toInt = (asoL X.as).getD i 0
    rw [zero_add, hB11_3, a5 i hi']
    have e1 : (asoL X.as).getD i 0 = (X.as.idxOf ((srt X.as).getD i 0) : ℤ) := by
      rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hsl]
      simp [asoL, srt]
    rw [e1]
    simp only [gv, Bool.false_eq_true, if_false]
    have hmem := (rank_of_srt X.as hLeg.as_nodup i hi').1
    have hidx : X.as.idxOf ((srt X.as).getD i 0) < n := List.idxOf_lt_length_iff.2 hmem
    exact toInt_iv_nat (by positivity) (by have := win_lt (hWn.mono hidx.le); omega)
  · -- marked table
    intro ia ib hia hib
    have hq : ia * n + ib < n * n := by
      have h1 : (ia + 1) * n ≤ n * n := Nat.mul_le_mul_right _ hia
      have h2 : (ia + 1) * n = ia * n + n := by ring
      omega
    have e1 : (ia * n + ib) / n = ia := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hib, zero_add]
    have e2 : (ia * n + ib) % n = ib := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hib]
    have hiff : mkP X.as (srt X.bs) n m (fun k => cvf X.Rl X.bs n (L.getD k 0)) (ia * n + ib) ↔
        X.as.getD ia 0 + X.bso.getD ib 0 ∈ markedSet X.Rl.toFinset X.bs.toFinset := by
      rw [marked_iff' X.Rl X.bs n m L (by rw [hRl']) hbl (by omega) hLperm]
      simp only [mkP, e1, e2]
      rfl
    show (B11.a 5 (ia * n + ib)).toInt = _
    rcases m5 _ hq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, if_pos (hiff.1 h2), nv_toInt (by omega)]; rfl
    · rw [h1, if_neg (fun h => h2 (hiff.2 h)), nv_toInt (by omega)]; rfl
  · rw [m1, s1, r1, q1, c1, hd6, hd5, hd4, hd3, b1, a1]


end RS3_PR4

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.Param RecoveryStorage3SUM.FN
  RecoveryStorage3SUM.Sampler RS3_RR RecoveryStorage3SUM.PR RS3_PR4
open RecoveryStorage3SUM.Variant (lg theta fySteps sampleR labelOf vecS primesIn primeS
  attemptS retry seqOpt blocksS fnOrder gMap fnPr prepSampler Stored WFStored)

theorem solution (S : PSt) : ∃ ph : HS, ph.EvalFree ∧ ∃ κ : ℕ, ∀ X : PCtx, X.S = S → X.Good →
    X.cfg.n0 < X.n → ∀ (A : St X.w) c, X.S_R A → X.ExtInit A →
    Runs X.E ph A c (κ * X.shMK) (fun A' c' => X.S_mk A' ∧ X.ExtInit A' ∧ c' = c) := by
  refine ⟨mkProg S.b, mkProg_evalFree _, 5000 * (S.b + 1) + cC S.b,
    fun X hS hG hn0 A c hR hext => ?_⟩
  subst hS
  refine (mk_main X hG hn0 A c hR hext).mono ?_ (fun _ _ h => h)
  have hsn : X.cfg.s X.n ≤ X.n := min_le_right _ _
  exact cMK_le X.n _ X.b (by omega) (Nat.mul_le_mul_right _ hsn)

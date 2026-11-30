-- Prove2me | Definitions.hex_11.hex_7a.Def_KCF_BSB_2
-- name    : KCF_BSB_2
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T07:12:38.736104+00:00
-- url     : https://prove2.me/theorems/117a4ef6-c754-4307-a6e8-1d2989ef7d75
-- title:
--   List bootstrap (Theorem 5.1), part 2: constellation construction and low-degree exit
-- statement:
--   Part 2 of 8 of the machine-checked proof of the list-to-list bootstrap (Theorem 5.1, Algorithm 2). This part contains the RAM routines that build a constellation of vertex-disjoint stars from a seed list colouring, detect the low-degree exit, and copy the relevant data between register regions, with Hoare triples and explicit costs.
--
--   Together the eight parts prove that, given a bounded-degree list-colouring solver running in $O^*(C^n)$ time with $C<2$, a two-block solver running in $O^*(2^{n-|A_Q|}+2^{n-|B_R|})$ time, and a seed solver running in $O^*(C_S^n)$ time with $C_S<2$, there is $\varepsilon>0$ such that $k$-list colouring is decided by a randomized RAM program in $O^*((2-\varepsilon)^n)$ time with one-sided error $e^{-n}$.
--
--   **Formalization Note** Programs are programs of the integer RAM `CongruencyTU`; this file bundles definitions with the supporting lemmas they need and is sorry-free.
-- source:
--   Zamir et al., k-Coloring is Faster than Computing the Chromatic Number, arXiv:2607.25973, Section 5.2, proof of Theorem 5.1 (General bootstrap), pp. 22-24, and Algorithm 2

import Mathlib
import Definitions.hex_bc.hex_99.Def_KCF_BSB_1

section
open Classical
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace KColoringFaster.ListBootstrap.BS
open CongruencyTU KColoringFaster.RAM KColoringFaster.ListBootstrap KColoringFaster.ListBootstrap.Enc

def mG {n : ℕ} (G : SimpleGraph (Fin n)) (ef : ℕ → Prop) : SimpleGraph (Fin n) where
  Adj u v := G.Adj u v ∧ (ef u.val ↔ ef v.val)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun u h => G.loopless.irrefl u h.1⟩

def KE (J : ListInstance) (kp : ℕ → Prop) (v c : ℕ) : Prop :=
  ∃ t, t < szN J v ∧ colN J v t = c ∧ kp (eN J v + t)

noncomputable def gI (J : ListInstance) (ef kp : ℕ → Prop) : ListInstance :=
  ⟨J.n, mG J.G ef, fun v => (J.L v).filter (fun c => KE J kp v.val c)⟩

section
variable (J : ListInstance) (ef kp : ℕ → Prop)

theorem gI_n : (gI J ef kp).n = J.n := rfl

theorem LN_gI (v : ℕ) : LN (gI J ef kp) v = (LN J v).filter (KE J kp v) := by
  unfold LN gI
  by_cases h : v < J.n
  · simp [h]
  · simp [h]

theorem sort_filter' (s : Finset ℕ) (p : ℕ → Prop) :
    (s.filter p).sort (· ≤ ·) = (s.sort (· ≤ ·)).filter p := by
  apply List.Perm.eq_of_pairwise' (r := (· ≤ ·)) (Finset.pairwise_sort _ _)
    ((Finset.pairwise_sort _ _).filter _)
  apply (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) ((Finset.sort_nodup _ _).filter _)).mpr
  intro a
  simp [Finset.mem_sort]

noncomputable def lst (v : ℕ) : List ℕ := (LN J v).sort (· ≤ ·)

theorem length_lst (v : ℕ) : (lst J v).length = szN J v := by
  simp [lst, szN]

theorem lst_getD (v i : ℕ) : (lst J v).getD i 0 = colN J v i := rfl

noncomputable def kl (v i : ℕ) : List ℕ := ((lst J v).take i).filter (KE J kp v)

theorem kl_succ (v i : ℕ) (hi : i < szN J v) :
    kl J kp v (i + 1) = if KE J kp v (colN J v i) then kl J kp v i ++ [colN J v i] else kl J kp v i := by
  unfold kl
  rw [← lst_getD, List.getD_eq_getElem _ _ (by rw [length_lst]; exact hi),
    List.take_add_one, List.getElem?_eq_getElem (by rw [length_lst]; exact hi)]
  simp only [Option.toList_some, List.filter_append, List.filter_cons, List.filter_nil]
  split_ifs with h1 h2 h2 <;> simp_all

theorem kl_full (v : ℕ) : kl J kp v (szN J v) = lst (gI J ef kp) v := by
  unfold kl lst
  rw [LN_gI, sort_filter', ← length_lst]
  simp only [lst]
  rw [List.take_of_length_le le_rfl]

theorem kl_prefix (v i i' : ℕ) (h : i ≤ i') : kl J kp v i <+: kl J kp v i' := by
  unfold kl
  exact (List.take_prefix_take_left h).filter _

theorem kl_zero (v : ℕ) : kl J kp v 0 = [] := by simp [kl]

theorem szN_gI (v : ℕ) : szN (gI J ef kp) v = (kl J kp v (szN J v)).length := by
  rw [kl_full J ef, length_lst]

theorem szN_gI_le (v : ℕ) : szN (gI J ef kp) v ≤ szN J v := by
  unfold szN; rw [LN_gI]; exact Finset.card_filter_le _ _

theorem offN_gI_le (v : ℕ) : offN (gI J ef kp) v ≤ offN J v := by
  unfold offN
  rw [gI_n]
  have := Finset.sum_le_sum (s := Finset.range v)
    (fun u _ => Nat.add_le_add_left (szN_gI_le J ef kp u) 1)
  omega

theorem length_gI_le : (encList (gI J ef kp)).length ≤ (encList J).length := by
  rw [encList_length, encList_length, gI_n]; exact offN_gI_le J ef kp J.n

theorem enc_gI_adj (i j : ℕ) (hi : i < J.n) (hj : j < J.n) :
    (encList (gI J ef kp)).getD (1 + i * J.n + j) 0 =
      if J.G.Adj ⟨i, hi⟩ ⟨j, hj⟩ ∧ (ef i ↔ ef j) then 1 else 0 := by
  convert encList_adj (gI J ef kp) i j hi hj using 2
  · rfl
  · exact Iff.rfl

theorem enc_gI_zero : (encList (gI J ef kp)).getD 0 0 = J.n := by
  rw [encList_getD_zero]; rfl

theorem enc_gI_count (v : ℕ) (hv : v < J.n) :
    (encList (gI J ef kp)).getD (offN (gI J ef kp) v) 0 = ((kl J kp v (szN J v)).length : ℤ) := by
  rw [encList_size (gI J ef kp) v hv, szN_gI]

theorem enc_gI_col (v p : ℕ) (hv : v < J.n) (hp : p < szN (gI J ef kp) v) :
    (encList (gI J ef kp)).getD (offN (gI J ef kp) v + 1 + p) 0 =
      ((kl J kp v (szN J v)).getD p 0 : ℤ) := by
  rw [encList_col (gI J ef kp) v p hv hp, ← lst_getD, kl_full J ef]

theorem colN_inj' (v i i' : ℕ) (hi : i < szN J v) (hi' : i' < szN J v)
    (h : colN J v i = colN J v i') : i = i' := by
  rw [← lst_getD, ← lst_getD, List.getD_eq_getElem _ _ (by rw [length_lst]; exact hi),
    List.getD_eq_getElem _ _ (by rw [length_lst]; exact hi')] at h
  exact (List.Nodup.getElem_inj_iff (Finset.sort_nodup _ _)).mp h

theorem KE_iff (v i : ℕ) (hi : i < szN J v) : KE J kp v (colN J v i) ↔ kp (eN J v + i) := by
  constructor
  · rintro ⟨i', hi', e, hf⟩
    rwa [colN_inj' J v i' i hi' hi e] at hf
  · intro h; exact ⟨i, hi, rfl, h⟩

theorem kl_len_le (v i : ℕ) (hi : i ≤ szN J v) : (kl J kp v i).length ≤ szN (gI J ef kp) v := by
  have := (kl_prefix J kp v i (szN J v) hi).length_le
  rw [szN_gI]; exact this

end

theorem prefix_getD' {l₁ l₂ : List ℕ} (h : l₁ <+: l₂) (p : ℕ) (hp : p < l₁.length) :
    l₂.getD p 0 = l₁.getD p 0 := by
  obtain ⟨t, rfl⟩ := h
  rw [List.getD_append _ _ _ _ hp]

theorem getD_snoc' (l : List ℕ) (c : ℕ) : (l ++ [c]).getD l.length 0 = c := by simp

theorem eN_renI (I : ListInstance) (v : ℕ) : eN (renI I) v = eN I v := by
  unfold eN; congr 1; funext u; exact szN_renI I u

theorem offN_le_len (J : ListInstance) (u : ℕ) (hu : u ≤ J.n) : offN J u ≤ (encList J).length := by
  rw [encList_length]
  unfold offN
  have : ∑ w ∈ Finset.range u, (1 + szN J w) ≤ ∑ w ∈ Finset.range J.n, (1 + szN J w) :=
    Finset.sum_le_sum_of_subset (Finset.range_mono hu)
  omega

theorem offN_succ_le_len (J : ListInstance) (u : ℕ) (hu : u < J.n) :
    offN J u + 1 + szN J u ≤ (encList J).length := by
  rw [← offN_succ]; exact offN_le_len J (u + 1) hu

theorem tn2 (a b : ℕ) : ((a : ℤ) + (b : ℤ)).toNat = a + b := by omega
theorem tn3 (a b c : ℕ) : ((a : ℤ) + (b : ℤ) + (c : ℤ)).toNat = a + b + c := by omega
theorem tn21 (a b : ℕ) : ((a : ℤ) + 1 + (b : ℤ)).toNat = a + 1 + b := by omega

def EFr (a : Ex) : Ex := .rd (.add (.v 70) a)
def DFX : Ex := .sub (EFr (.div (.v 132) (.v 40))) (EFr (.mod (.v 132) (.v 40)))
def BIT : Ex := .mul (.rd (.add (.add (.v 60) (.c 1)) (.v 132))) (.sub (.c 1) (.mul DFX DFX))
def GA : St := MAPL 132 139 (.mul (.v 40) (.v 40)) (.add (.v 43) (.c 2)) (.asg 139 BIT)
def FLG : Ex := .rd (.add (.add (.v 71) (.v 136)) (.v 135))
def RKV : Ex := .rd (.add (.add (.v 65) (.v 136)) (.v 135))
def GCB : St := St.ifEq FLG (.c 1) (.asg 138 (.add (.v 138) (.c 1))) .skip
def GCNT : St := .seq (.asg 138 (.c 0)) (St.forL 135 (.v 137) GCB)
def GEB : St := St.ifEq FLG (.c 1)
  (.seq (.wr (.add (.add (.v 43) (.c 1)) (.v 131)) RKV) (.asg 131 (.add (.v 131) (.c 1)))) .skip
def GENT : St := St.forL 135 (.v 137) GEB
def GVB : St := .seq (.asg 137 (.rd (.add (.v 63) (.v 134))))
  (.seq GCNT (.seq (.wr (.add (.add (.v 43) (.c 1)) (.v 131)) (.v 138))
    (.seq (.asg 131 (.add (.v 131) (.c 1))) (.seq GENT (.asg 136 (.add (.v 136) (.v 137)))))))
def GENC : St := .seq (.wr (.add (.v 43) (.c 1)) (.v 40))
  (.seq GA (.seq (.seq (.asg 131 (.add (.mul (.v 40) (.v 40)) (.c 1))) (.asg 136 (.c 0)))
    (.seq (St.forL 134 (.v 40) GVB) (.wr (.v 43) (.v 131)))))

section
variable (I : ListInstance) (ef kp : ℕ → Prop) (dst W : ℕ) (σ0 : ℕ → ℤ)

noncomputable def gY : ListInstance := gI (renI I) ef kp
noncomputable def yG : List ℤ := encList (gY I ef kp)

structure GPre : Prop where
  hB : Base I σ0
  h43 : σ0 43 = dst
  hd : zN0 I ≤ dst
  hfresh : ∀ a, dst ≤ a → σ0 a = 0
  hW : dst + 2 * zL I + 100 < 2 ^ W
  hEF : ∀ v, v < I.n → σ0 (zArr I 10 + v) = if ef v then 1 else 0
  hKE : ∀ e, e < NE I → σ0 (zArr I 11 + e) = if kp e then 1 else 0

def GF (σ : ℕ → ℤ) : Prop := ∀ a, a < dst → (a < 130 ∨ 139 < a) → σ a = σ0 a

structure GC (σ : ℕ → ℤ) : Prop where
  c40 : σ 40 = I.n
  c43 : σ 43 = dst
  c60 : σ 60 = zArr I 0
  c63 : σ 63 = zArr I 3
  c65 : σ 65 = zArr I 5
  c70 : σ 70 = zArr I 10
  c71 : σ 71 = zArr I 11
  cx : ∀ j, j < zL I → σ (zArr I 0 + j) = (encList I).getD j 0
  csz : ∀ v, v < I.n → σ (zArr I 3 + v) = szN I v
  crk : ∀ e, e < NE I → σ (zArr I 5 + e) = rk I (val I e)
  cef : ∀ v, v < I.n → σ (zArr I 10 + v) = if ef v then 1 else 0
  cke : ∀ e, e < NE I → σ (zArr I 11 + e) = if kp e then 1 else 0

def GG (m : ℕ) (σ : ℕ → ℤ) : Prop :=
  σ dst = 0 ∧ ∀ j, σ (dst + 1 + j) = if j < m then (yG I ef kp).getD j 0 else 0

end

section
variable {I : ListInstance} {ef kp : ℕ → Prop} {dst W : ℕ} {σ0 : ℕ → ℤ}

theorem GF_upd_hi {σ : ℕ → ℤ} (h : GF dst σ0 σ) (a : ℕ) (z : ℤ) (ha : dst ≤ a) :
    GF dst σ0 (Function.update σ a z) := fun b hb hb' => by
  rw [Function.update_of_ne (by omega)]; exact h b hb hb'

theorem GF_upd_scr {σ : ℕ → ℤ} (h : GF dst σ0 σ) (a : ℕ) (z : ℤ) (h1 : 130 ≤ a) (h2 : a ≤ 139) :
    GF dst σ0 (Function.update σ a z) := fun b hb hb' => by
  rw [Function.update_of_ne (by omega)]; exact h b hb hb'

theorem GG_upd_low {σ : ℕ → ℤ} {m : ℕ} (h : GG I ef kp dst m σ) (a : ℕ) (z : ℤ) (ha : a < dst) :
    GG I ef kp dst m (Function.update σ a z) := by
  obtain ⟨h0, h1⟩ := h
  exact ⟨by rw [Function.update_of_ne (by omega)]; exact h0,
    fun j => by rw [Function.update_of_ne (by omega)]; exact h1 j⟩

theorem GG_write {σ : ℕ → ℤ} {m : ℕ} (h : GG I ef kp dst m σ) :
    GG I ef kp dst (m + 1) (Function.update σ (dst + 1 + m) ((yG I ef kp).getD m 0)) := by
  obtain ⟨h0, h1⟩ := h
  refine ⟨by rw [Function.update_of_ne (by omega)]; exact h0, fun j => ?_⟩
  by_cases hj : j = m
  · subst hj; simp
  · rw [Function.update_of_ne (by omega), h1 j]
    by_cases h2 : j < m
    · simp [h2, show j < m + 1 by omega]
    · simp [h2, show ¬ j < m + 1 by omega]

theorem len_yG : (yG I ef kp).length ≤ zL I := by
  unfold yG gY zL
  have := length_gI_le (renI I) ef kp
  rw [encList_renI_length] at this; exact this

theorem GF_const (hP : GPre I ef kp dst W σ0) {σ : ℕ → ℤ} (h : GF dst σ0 σ) : GC I ef kp dst σ := by
  have hd := hP.hd
  have hB := hP.hB
  have hG := hB.hR.hG
  have hNE := NE_le_zL I
  have hn := n_lt_zL I
  have hzs : zS I = zL I + 2 := rfl
  have l0 := zArr_lt I 0 (by norm_num)
  have l3 := zArr_lt I 3 (by norm_num)
  have l5 := zArr_lt I 5 (by norm_num)
  have l10 := zArr_lt I 10 (by norm_num)
  have l11 := zArr_lt I 11 (by norm_num)
  have g0 := zArr_ge I 0
  have g3 := zArr_ge I 3
  have g5 := zArr_ge I 5
  have g10 := zArr_ge I 10
  have g11 := zArr_ge I 11
  have hz : 400 ≤ zN0 I := by have := zArr_ge I 15; have := zArr_lt I 15 (by norm_num); omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun j hj => ?_, fun v hv => ?_, fun e he => ?_, fun v hv => ?_,
    fun e he => ?_⟩
  · rw [h 40 (by omega) (by omega)]; exact hB.hR.h40
  · rw [h 43 (by omega) (by omega)]; exact hP.h43
  · rw [h 60 (by omega) (by omega), show (60 : ℕ) = 60 + 0 by rfl, hG.harr 0 (by norm_num)]
  · rw [h 63 (by omega) (by omega), show (63 : ℕ) = 60 + 3 by rfl, hG.harr 3 (by norm_num)]
  · rw [h 65 (by omega) (by omega), show (65 : ℕ) = 60 + 5 by rfl, hG.harr 5 (by norm_num)]
  · rw [h 70 (by omega) (by omega), show (70 : ℕ) = 60 + 10 by rfl, hG.harr 10 (by norm_num)]
  · rw [h 71 (by omega) (by omega), show (71 : ℕ) = 60 + 11 by rfl, hG.harr 11 (by norm_num)]
  · rw [h _ (by omega) (by omega)]; exact hG.hx j hj
  · rw [h _ (by omega) (by omega), hB.hR.hSZ v hv]; rfl
  · rw [h _ (by omega) (by omega), hB.hRK e he]; rfl
  · rw [h _ (by omega) (by omega)]; exact hP.hEF v hv
  · rw [h _ (by omega) (by omega)]; exact hP.hKE e he

theorem bit_eval (hP : GPre I ef kp dst W σ0) {σ : ℕ → ℤ} (hC : GC I ef kp dst σ) (j : ℕ)
    (hj : j < I.n * I.n) (h132 : σ 132 = j) :
    BIT.ok W σ ∧ BIT.eval σ = (yG I ef kp).getD (1 + j) 0 := by
  have hW := hP.hW
  have hd := hP.hd
  have hnn := nn_le_zL I
  have hzs : zS I = zL I + 2 := rfl
  have l0 := zArr_lt I 0 (by norm_num)
  have l10 := zArr_lt I 10 (by norm_num)
  have g0 := zArr_ge I 0
  have g10 := zArr_ge I 10
  have hn0 : 0 < I.n := by
    rcases Nat.eq_zero_or_pos I.n with h | h
    · rw [h] at hj; simp at hj
    · exact h
  have ha : j / I.n < I.n := (Nat.div_lt_iff_lt_mul hn0).mpr hj
  have hb : j % I.n < I.n := Nat.mod_lt _ hn0
  have hdm : I.n * (j / I.n) + j % I.n = j := Nat.div_add_mod j I.n
  have hjj : 1 + j = 1 + j / I.n * I.n + j % I.n := by
    have := Nat.mul_comm (j / I.n) I.n; omega
  have hx : σ (zArr I 0 + 1 + j) = if I.G.Adj ⟨j / I.n, ha⟩ ⟨j % I.n, hb⟩ then 1 else 0 := by
    rw [Nat.add_assoc, hC.cx _ (by omega), hjj, encList_adj I _ _ ha hb]
  have hy : (yG I ef kp).getD (1 + j) 0 =
      if I.G.Adj ⟨j / I.n, ha⟩ ⟨j % I.n, hb⟩ ∧ (ef (j / I.n) ↔ ef (j % I.n)) then 1 else 0 := by
    rw [hjj]; exact enc_gI_adj (renI I) ef kp _ _ ha hb
  have hea := hC.cef _ ha
  have heb := hC.cef _ hb
  have hW0 : 2 ^ 8 ≤ 2 ^ W := by
    have : 8 ≤ W := by
      by_contra hc
      have : 2 ^ W ≤ 2 ^ 7 := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    exact Nat.pow_le_pow_right (by norm_num) this
  simp only [BIT, DFX, EFr, Ex.ok, Ex.eval, hC.c60, hC.c70, hC.c40, h132]
  rw [← Int.natCast_div, ← Int.natCast_mod, tn2, tn2,
    show ((zArr I 0 : ℤ) + 1 + (j : ℤ)).toNat = zArr I 0 + 1 + j by omega, hx, hea, heb, hy]
  have e1 : ((zArr I 10 : ℤ) + ((j / I.n : ℕ) : ℤ)).natAbs = zArr I 10 + j / I.n := by
    rw [← Nat.cast_add, Int.natAbs_natCast]
  have e2 : ((zArr I 10 : ℤ) + ((j % I.n : ℕ) : ℤ)).natAbs = zArr I 10 + j % I.n := by
    rw [← Nat.cast_add, Int.natAbs_natCast]
  have e3 : ((zArr I 0 : ℤ) + 1 + (j : ℤ)).natAbs = zArr I 0 + 1 + j := by omega
  have e4 : ((zArr I 0 : ℤ) + 1).natAbs = zArr I 0 + 1 := by omega
  have q1 : ((j / I.n : ℕ) : ℤ).natAbs = j / I.n := Int.natAbs_natCast _
  have q2 : ((j % I.n : ℕ) : ℤ).natAbs = j % I.n := Int.natAbs_natCast _
  have p1 : (16 : ℤ) ≤ (zArr I 10 : ℤ) + ((j / I.n : ℕ) : ℤ) := by push_cast; omega
  have p2 : (16 : ℤ) ≤ (zArr I 10 : ℤ) + ((j % I.n : ℕ) : ℤ) := by push_cast; omega
  have hnl := n_lt_zL I
  have f1 : zArr I 10 + j / I.n < 2 ^ W := by omega
  have f2 : zArr I 10 + j % I.n < 2 ^ W := by omega
  have f3 : j / I.n < 2 ^ W := by omega
  have f4 : j % I.n < 2 ^ W := by omega
  have f5 : zArr I 0 + 1 + j < 2 ^ W := by omega
  have f6 : zArr I 0 + 1 < 2 ^ W := by omega
  have f7 : (16 : ℤ) ≤ (zArr I 0 : ℤ) + 1 + (j : ℤ) := by omega
  have f8 : 1 < 2 ^ W := by omega
  have hWne : W ≠ 0 := by rintro rfl; norm_num at f8
  simp only [e1, e2, e3, e4, q1, q2, Int.natAbs_one]
  by_cases hA : I.G.Adj ⟨j / I.n, ha⟩ ⟨j % I.n, hb⟩ <;> by_cases hEa : ef (j / I.n) <;>
    by_cases hEb : ef (j % I.n) <;>
    simp only [hA, hEa, hEb, if_true, if_false, true_and, false_and, and_true, and_false, iff_true,
      true_iff, iff_false, false_iff, not_true_eq_false, not_false_eq_true, if_true, if_false] <;>
    norm_num <;> and_intros <;> first | assumption | omega | exact hWne

def CGA (n : ℕ) : ℕ := forCost (n * n) 3 (BIT.size + 1 + (3 + 4))

theorem ga_ht (hP : GPre I ef kp dst W σ0) (σ1 : ℕ → ℤ) (hF : GF dst σ0 σ1)
    (hG : GG I ef kp dst 1 σ1) :
    SHT W GA (· = σ1) (fun σ => GF dst σ0 σ ∧ GG I ef kp dst (1 + I.n * I.n) σ) (CGA I.n) := by
  have hW := hP.hW
  have hd := hP.hd
  have hnn := nn_le_zL I
  have hz : 400 ≤ zN0 I := by have := zArr_ge I 15; have := zArr_lt I 15 (by norm_num); omega
  have hC1 := GF_const hP hF
  let X : ℕ → Prop := fun a => 130 ≤ a ∧ a ≤ 139
  have hm := map_ht (W := W) 132 139 (.mul (.v 40) (.v 40)) (.add (.v 43) (.c 2)) (.asg 139 BIT) X σ1
    (I.n * I.n) (dst + 2) (fun j => (yG I ef kp).getD (1 + j) 0) (BIT.size + 1)
    (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    (fun a ha => Or.inl (by simp only [X] at ha; omega)) (by simp [Ex.depth]) (by simp [Ex.depth])
    (fun σ hfr => by
      have h40 : σ 40 = I.n := by
        rw [hfr 40 (by simp only [X]; omega)]; exact hC1.c40
      have h43 : σ 43 = dst := by
        rw [hfr 43 (by simp only [X]; omega)]; exact hC1.c43
      simp only [Ex.ok, Ex.eval, h40, h43]
      refine ⟨⟨by norm_num, by norm_num, by push_cast; norm_cast; omega⟩, by push_cast; ring, ⟨by norm_num,
        by norm_num; omega, by omega⟩, by push_cast; ring⟩)
    (by omega) (by omega) (by omega)
    (fun j hj σ hfr h132 => by
      have hGF : GF dst σ0 σ := fun a ha ha' => by
        rw [hfr a (by simp only [X]; omega)]; exact hF a ha ha'
      have hC := GF_const hP hGF
      obtain ⟨hok, hev⟩ := bit_eval hP hC j hj h132
      apply SHT.asg (by simp [BIT, DFX, EFr, Ex.depth])
      intro σ' e
      rw [e]
      refine ⟨by norm_num, hok, fun a ha => ?_, by rw [Function.update_self, hev]⟩
      rw [Function.update_of_ne (fun h => ha ⟨by simp only [X]; omega, by omega⟩)])
  refine hm.mono (fun _ h => h) ?_ le_rfl
  rintro σ ⟨hfr, hv⟩
  refine ⟨fun a ha ha' => ?_, ?_, fun j => ?_⟩
  · rw [hfr a (by simp only [X]; omega)]; exact hF a ha ha'
  · rw [hfr dst (by simp only [X]; omega)]; exact hG.1
  · by_cases h0 : j = 0
    · subst h0
      rw [hfr _ (by simp only [X]; omega), hG.2 0]
      simp
    · by_cases h1 : j < 1 + I.n * I.n
      · rw [if_pos h1, show dst + 1 + j = dst + 2 + (j - 1) by omega, hv (j - 1) (by omega),
          show 1 + (j - 1) = j by omega]
      · rw [if_neg h1, hfr _ (by simp only [X]; omega), hG.2 j, if_neg (by omega)]

theorem eN_mono' (J : ListInstance) {v w : ℕ} (h : v ≤ w) : eN J v ≤ eN J w :=
  Finset.sum_le_sum_of_subset (Finset.range_mono h)

theorem ent_lt (v i : ℕ) (hv : v < I.n) (hi : i < szN I v) : eN I v + i < NE I := by
  have h1 := eN_mono' I (show v + 1 ≤ I.n by omega)
  rw [eN_succ] at h1
  rw [NE_eq]; omega

theorem flag_eval (hP : GPre I ef kp dst W σ0) {σ : ℕ → ℤ} (hF : GF dst σ0 σ) (v i : ℕ)
    (hv : v < I.n) (hi : i < szN I v) (h136 : σ 136 = eN I v) (h135 : σ 135 = i) :
    FLG.ok W σ ∧ (FLG.eval σ = (Ex.c 1).eval σ ↔ KE (renI I) kp v (colN (renI I) v i)) := by
  have hW := hP.hW; have hd := hP.hd
  have hC := GF_const hP hF
  have he := ent_lt v i hv hi
  have hNE := NE_le_zL I
  have hzs : zS I = zL I + 2 := rfl
  have l11 := zArr_lt I 11 (by norm_num)
  have g11 := zArr_ge I 11
  have hk := hC.cke _ he
  rw [← Nat.add_assoc] at hk
  simp only [FLG, Ex.ok, Ex.eval, hC.c71, h136, h135, tn3]
  rw [KE_iff (renI I) kp v i (by rw [szN_renI]; exact hi), eN_renI, hk]
  refine ⟨⟨⟨⟨by norm_num, by norm_num, by push_cast; omega⟩, by norm_num, by push_cast; omega⟩, by push_cast; omega⟩,
    ?_⟩
  split_ifs with h <;> simp [h]

theorem rkv_eval (hP : GPre I ef kp dst W σ0) {σ : ℕ → ℤ} (hF : GF dst σ0 σ) (v i : ℕ)
    (hv : v < I.n) (hi : i < szN I v) (h136 : σ 136 = eN I v) (h135 : σ 135 = i) :
    RKV.ok W σ ∧ RKV.eval σ = ((colN (renI I) v i : ℕ) : ℤ) := by
  have hW := hP.hW; have hd := hP.hd
  have hC := GF_const hP hF
  have he := ent_lt v i hv hi
  have hNE := NE_le_zL I
  have hzs : zS I = zL I + 2 := rfl
  have l5 := zArr_lt I 5 (by norm_num)
  have g5 := zArr_ge I 5
  have hk := hC.crk _ he
  rw [← Nat.add_assoc] at hk
  simp only [RKV, Ex.ok, Ex.eval, hC.c65, h136, h135, tn3]
  rw [hk, (ents_at I v i hv hi).1, colN_renI I v i hi]
  refine ⟨⟨⟨⟨by norm_num, by norm_num, by push_cast; omega⟩, by norm_num, by push_cast; omega⟩, by push_cast; omega⟩,
    rfl⟩

def FI2 (v : ℕ) (σ : ℕ → ℤ) : Prop :=
  GF dst σ0 σ ∧ σ 136 = eN I v ∧ σ 131 = offN (gY I ef kp) v ∧ GG I ef kp dst (offN (gY I ef kp) v) σ

def FIC (v i : ℕ) (σ : ℕ → ℤ) : Prop :=
  FI2 (I := I) (ef := ef) (kp := kp) (dst := dst) (σ0 := σ0) v σ ∧ σ 134 = v ∧ σ 137 = szN I v ∧
    σ 138 = (kl (renI I) kp v i).length

def FIE (v i : ℕ) (σ : ℕ → ℤ) : Prop :=
  GF dst σ0 σ ∧ σ 136 = eN I v ∧ σ 134 = v ∧ σ 137 = szN I v ∧
    σ 131 = offN (gY I ef kp) v + 1 + (kl (renI I) kp v i).length ∧
    GG I ef kp dst (offN (gY I ef kp) v + 1 + (kl (renI I) kp v i).length) σ

theorem len_Y_le : (encList (gY I ef kp)).length ≤ zL I := len_yG

theorem offY_succ_le (v : ℕ) (hv : v < I.n) :
    offN (gY I ef kp) v + 1 + szN (gY I ef kp) v ≤ zL I := by
  have := offN_succ_le_len (gY I ef kp) v hv
  have := len_Y_le (I := I) (ef := ef) (kp := kp)
  omega

theorem klY_le (v i : ℕ) (hi : i ≤ szN I v) :
    (kl (renI I) kp v i).length ≤ szN (gY I ef kp) v :=
  kl_len_le (renI I) ef kp v i (by rw [szN_renI]; exact hi)

theorem gcb_ht (hP : GPre I ef kp dst W σ0) (v i : ℕ) (hv : v < I.n) (hi : i < szN I v) :
    SHT W GCB (fun σ => FIC (I := I) (ef := ef) (kp := kp) (dst := dst) (σ0 := σ0) v i σ ∧ σ 135 = i)
      (fun σ => FIC (I := I) (ef := ef) (kp := kp) (dst := dst) (σ0 := σ0) v (i + 1) σ ∧ σ 135 = i)
      GCB.cost := by
  have hW := hP.hW; have hd := hP.hd
  have hz : 400 ≤ zN0 I := by have := zArr_ge I 15; have := zArr_lt I 15 (by norm_num); omega
  have hk := klY_le (I := I) (ef := ef) (kp := kp) v (i + 1) (by omega)
  have hl := offY_succ_le (I := I) (ef := ef) (kp := kp) v hv
  have hi' : i < szN (renI I) v := by rw [szN_renI]; exact hi
  apply SHT.ifEq (by simp [FLG, Ex.depth]) (by simp [Ex.depth])
    (fun σ ⟨⟨⟨hF, h136, _⟩, _⟩, h135⟩ => ⟨(flag_eval hP hF v i hv hi h136 h135).1,
      by simp only [Ex.ok, Int.natAbs_one]; omega⟩)
  · apply SHT.asg (by simp [Ex.depth])
    rintro σ ⟨⟨⟨⟨hF, h136, h131, hG⟩, h134, h137, h138⟩, h135⟩, e⟩
    have hK := (flag_eval hP hF v i hv hi h136 h135).2.mp e
    rw [kl_succ _ _ _ _ hi', if_pos hK, List.length_append, List.length_singleton] at hk
    simp only [Ex.ok, Ex.eval, h138]
    refine ⟨by norm_num, ⟨by norm_num, by simp only [Int.natAbs_one]; omega, by omega⟩,
      ⟨⟨GF_upd_scr hF _ _ (by norm_num) (by norm_num), ?_, ?_, GG_upd_low hG _ _ (by omega)⟩, ?_, ?_, ?_⟩, ?_⟩
    · rw [Function.update_of_ne (by omega)]; exact h136
    · rw [Function.update_of_ne (by omega)]; exact h131
    · rw [Function.update_of_ne (by omega)]; exact h134
    · rw [Function.update_of_ne (by omega)]; exact h137
    · rw [Function.update_self, kl_succ _ _ _ _ hi', if_pos hK, List.length_append,
        List.length_singleton]; push_cast; ring
    · rw [Function.update_of_ne (by omega)]; exact h135
  · rintro σ ⟨⟨⟨hI2, h134, h137, h138⟩, h135⟩, e⟩
    have hK : ¬ KE (renI I) kp v (colN (renI I) v i) := fun hK =>
      e ((flag_eval hP hI2.1 v i hv hi hI2.2.1 h135).2.mpr hK)
    exact (HT.skip _).post (fun r hr => ⟨σ, ⟨⟨hI2, h134, h137, by rw [kl_succ _ _ _ _ hi', if_neg hK]; exact h138⟩,
      h135⟩, hr⟩)

theorem geb_ht (hP : GPre I ef kp dst W σ0) (v i : ℕ) (hv : v < I.n) (hi : i < szN I v) :
    SHT W GEB (fun σ => FIE (I := I) (ef := ef) (kp := kp) (dst := dst) (σ0 := σ0) v i σ ∧ σ 135 = i)
      (fun σ => FIE (I := I) (ef := ef) (kp := kp) (dst := dst) (σ0 := σ0) v (i + 1) σ ∧ σ 135 = i)
      GEB.cost := by
  have hW := hP.hW; have hd := hP.hd
  have hz : 400 ≤ zN0 I := by have := zArr_ge I 15; have := zArr_lt I 15 (by norm_num); omega
  have hW0 : W ≠ 0 := by rintro rfl; norm_num at hW
  have hk := klY_le (I := I) (ef := ef) (kp := kp) v (i + 1) (by omega)
  have hl := offY_succ_le (I := I) (ef := ef) (kp := kp) v hv
  have hi' : i < szN (renI I) v := by rw [szN_renI]; exact hi
  apply SHT.ifEq (by simp [FLG, Ex.depth]) (by simp [Ex.depth])
    (fun σ ⟨⟨hF, h136, _⟩, h135⟩ => ⟨(flag_eval hP hF v i hv hi h136 h135).1,
      by simp only [Ex.ok, Int.natAbs_one]; omega⟩)
  · apply SHT.of_wp (by simp [St.dok, Ex.depth, RKV]) _ le_rfl
    rintro σ ⟨⟨⟨hF, h136, h134, h137, h131, hG⟩, h135⟩, e⟩
    have hK := (flag_eval hP hF v i hv hi h136 h135).2.mp e
    have ek : kl (renI I) kp v (i + 1) = kl (renI I) kp v i ++ [colN (renI I) v i] := by
      rw [kl_succ _ _ _ _ hi', if_pos hK]
    rw [ek, List.length_append, List.length_singleton] at hk
    have hC := GF_const hP hF
    obtain ⟨rok, rev⟩ := rkv_eval hP hF v i hv hi h136 h135
    set p := (kl (renI I) kp v i).length with hp
    have ev : ((colN (renI I) v i : ℕ) : ℤ) = (yG I ef kp).getD (offN (gY I ef kp) v + 1 + p) 0 := by
      rw [yG, gY, enc_gI_col (renI I) ef kp v p hv (by rw [← gY]; omega),
        prefix_getD' (kl_prefix (renI I) kp v (i + 1) (szN (renI I) v) (by omega)) p (by rw [ek]; simp [hp]),
        ek, getD_snoc']
    simp only [wp, Ex.ok, Ex.eval, hC.c43, h131, rev]
    rw [show ((dst : ℤ) + 1 + ((offN (gY I ef kp) v : ℤ) + 1 + (p : ℤ))).toNat =
      dst + 1 + (offN (gY I ef kp) v + 1 + p) by omega, ev,
      Function.update_of_ne (show 131 ≠ dst + 1 + (offN (gY I ef kp) v + 1 + p) by omega), h131]
    have hkk : (kl (renI I) kp v (i + 1)).length = p + 1 := by
      rw [ek, List.length_append, List.length_singleton]
    refine ⟨⟨⟨by norm_num, by simp only [Int.natAbs_one]; omega, by push_cast; omega⟩, by norm_num, by push_cast; omega⟩, rok, by push_cast; omega,
      by norm_num, ⟨by norm_num, by simp only [Int.natAbs_one]; omega, by push_cast; omega⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · exact GF_upd_scr (GF_upd_hi hF _ _ (by omega)) _ _ (by norm_num) (by norm_num)
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact h136
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact h134
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact h137
    · rw [Function.update_self, hkk]; push_cast; ring
    · rw [hkk, show offN (gY I ef kp) v + 1 + (p + 1) = offN (gY I ef kp) v + 1 + p + 1 by ring]
      exact GG_upd_low (GG_write hG) _ _ (by omega)
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact h135
  · rintro σ ⟨⟨⟨hF, h136, h134, h137, h131, hG⟩, h135⟩, e⟩
    have hK : ¬ KE (renI I) kp v (colN (renI I) v i) := fun hK =>
      e ((flag_eval hP hF v i hv hi h136 h135).2.mpr hK)
    have ek : kl (renI I) kp v (i + 1) = kl (renI I) kp v i := by
      rw [kl_succ _ _ _ _ hi', if_neg hK]
    exact (HT.skip _).post (fun r hr => ⟨σ, ⟨⟨hF, h136, h134, h137, by rw [ek]; exact h131,
      by rw [ek]; exact hG⟩, h135⟩, hr⟩)

def CGVB (L : ℕ) : ℕ := 5 + (2 + forCost L 1 GCB.cost) + 7 + 4 + forCost L 1 GEB.cost + 4

theorem gvb_ht (hP : GPre I ef kp dst W σ0) (v : ℕ) (hv : v < I.n) :
    SHT W GVB (fun σ => FI2 (I := I) (ef := ef) (kp := kp) (dst := dst) (σ0 := σ0) v σ ∧ σ 134 = v)
      (fun σ => FI2 (I := I) (ef := ef) (kp := kp) (dst := dst) (σ0 := σ0) (v + 1) σ ∧ σ 134 = v)
      (CGVB (zL I)) := by
  have hW := hP.hW; have hd := hP.hd
  have hz : 400 ≤ zN0 I := by have := zArr_ge I 15; have := zArr_lt I 15 (by norm_num); omega
  have hW0 : W ≠ 0 := by rintro rfl; norm_num at hW
  have hl := offY_succ_le (I := I) (ef := ef) (kp := kp) v hv
  have hszl := szN_le_zL I v hv
  have hsJ : szN (renI I) v = szN I v := szN_renI I v
  have hszY : szN (gY I ef kp) v = (kl (renI I) kp v (szN I v)).length := by
    rw [gY, szN_gI, hsJ]
  have hzs : zS I = zL I + 2 := rfl
  have l3 := zArr_lt I 3 (by norm_num)
  have g3 := zArr_ge I 3
  have hnl := n_lt_zL I
  have a1 : SHT W (.asg 137 (.rd (.add (.v 63) (.v 134))))
      (fun σ => FI2 (I := I) (ef := ef) (kp := kp) (dst := dst) (σ0 := σ0) v σ ∧ σ 134 = v)
      (fun σ => FI2 (I := I) (ef := ef) (kp := kp) (dst := dst) (σ0 := σ0) v σ ∧ σ 134 = v ∧
        σ 137 = szN I v) 5 := by
    apply SHT.asg (by simp [Ex.depth])
    rintro σ ⟨⟨hF, h136, h131, hG⟩, h134⟩
    have hC := GF_const hP hF
    simp only [Ex.ok, Ex.eval, hC.c63, h134, tn2]
    refine ⟨by norm_num, ⟨⟨by norm_num, by norm_num, by push_cast; omega⟩, by push_cast; omega⟩,
      ⟨GF_upd_scr hF _ _ (by norm_num) (by norm_num), ?_, ?_, GG_upd_low hG _ _ (by omega)⟩, ?_, ?_⟩
    · rw [Function.update_of_ne (by omega)]; exact h136
    · rw [Function.update_of_ne (by omega)]; exact h131
    · rw [Function.update_of_ne (by omega)]; exact h134
    · rw [Function.update_self, hC.csz v hv]
  have a2 : SHT W (.asg 138 (.c 0))
      (fun σ => FI2 (I := I) (ef := ef) (kp := kp) (dst := dst) (σ0 := σ0) v σ ∧ σ 134 = v ∧
        σ 137 = szN I v)
      (FIC (I := I) (ef := ef) (kp := kp) (dst := dst) (σ0 := σ0) v 0) 2 := by
    apply SHT.asg (by simp [Ex.depth])
    rintro σ ⟨⟨hF, h136, h131, hG⟩, h134, h137⟩
    simp only [Ex.ok, Ex.eval]
    refine ⟨by norm_num, by norm_num,
      ⟨GF_upd_scr hF _ _ (by norm_num) (by norm_num), ?_, ?_, GG_upd_low hG _ _ (by omega)⟩, ?_, ?_, ?_⟩
    · rw [Function.update_of_ne (by omega)]; exact h136
    · rw [Function.update_of_ne (by omega)]; exact h131
    · rw [Function.update_of_ne (by omega)]; exact h134
    · rw [Function.update_of_ne (by omega)]; exact h137
    · rw [Function.update_self, kl_zero]; rfl
  have FIC_upd : ∀ i σ (z : ℤ), FIC (I := I) (ef := ef) (kp := kp) (dst := dst) (σ0 := σ0) v i σ →
      FIC (I := I) (ef := ef) (kp := kp) (dst := dst) (σ0 := σ0) v i (Function.update σ 135 z) := by
    rintro i σ z ⟨⟨hF, h136, h131, hG⟩, h134, h137, h138⟩
    refine ⟨⟨GF_upd_scr hF _ _ (by norm_num) (by norm_num), ?_, ?_, GG_upd_low hG _ _ (by omega)⟩, ?_, ?_, ?_⟩
    all_goals (rw [Function.update_of_ne (by omega)]; assumption)
  have a3 := SHT.forL (W := W) (i := 135) (hi := .v 137) (body := GCB)
    (P := FIC (I := I) (ef := ef) (kp := kp) (dst := dst) (σ0 := σ0) v 0) (szN I v)
    (fun i σ => FIC (I := I) (ef := ef) (kp := kp) (dst := dst) (σ0 := σ0) v i σ)
    (by norm_num) (by simp [Ex.depth]) (by omega)
    (fun σ h => FIC_upd 0 σ 0 h)
    (fun j σ _ h => ⟨by simp [Ex.ok], by simp [Ex.eval, h.2.2.1]⟩)
    (fun j σ z h => FIC_upd j σ z h)
    (fun j hj => gcb_ht hP v j hv hj)
  have a4 : SHT W (.wr (.add (.add (.v 43) (.c 1)) (.v 131)) (.v 138))
      (fun σ => FIC (I := I) (ef := ef) (kp := kp) (dst := dst) (σ0 := σ0) v (szN I v) σ ∧
        σ 135 = (szN I v : ℕ))
      (fun σ => GF dst σ0 σ ∧ σ 136 = eN I v ∧ σ 134 = v ∧ σ 137 = szN I v ∧
        σ 131 = offN (gY I ef kp) v ∧ GG I ef kp dst (offN (gY I ef kp) v + 1) σ) 7 := by
    apply SHT.wr (by simp [Ex.depth]) (by simp [Ex.depth])
    rintro σ ⟨⟨⟨hF, h136, h131, hG⟩, h134, h137, h138⟩, _⟩
    have hC := GF_const hP hF
    have ev : ((kl (renI I) kp v (szN I v)).length : ℤ) =
        (yG I ef kp).getD (offN (gY I ef kp) v) 0 := by
      rw [yG, gY, enc_gI_count (renI I) ef kp v hv, hsJ]
    simp only [Ex.ok, Ex.eval, hC.c43, h131, h138, tn21]
    rw [ev]
    refine ⟨⟨⟨by norm_num, by simp only [Int.natAbs_one]; omega, by omega⟩, by norm_num, by omega⟩,
      by norm_num, by omega, GF_upd_hi hF _ _ (by omega), ?_, ?_, ?_, ?_, GG_write hG⟩
    all_goals (rw [Function.update_of_ne (by omega)]; assumption)
  have a5 : SHT W (.asg 131 (.add (.v 131) (.c 1)))
      (fun σ => GF dst σ0 σ ∧ σ 136 = eN I v ∧ σ 134 = v ∧ σ 137 = szN I v ∧
        σ 131 = offN (gY I ef kp) v ∧ GG I ef kp dst (offN (gY I ef kp) v + 1) σ)
      (FIE (I := I) (ef := ef) (kp := kp) (dst := dst) (σ0 := σ0) v 0) 4 := by
    apply SHT.asg (by simp [Ex.depth])
    rintro σ ⟨hF, h136, h134, h137, h131, hG⟩
    simp only [Ex.ok, Ex.eval, h131]
    refine ⟨by norm_num, ⟨by norm_num, by simp only [Int.natAbs_one]; omega, by omega⟩,
      GF_upd_scr hF _ _ (by norm_num) (by norm_num), ?_, ?_, ?_, ?_, ?_⟩
    · rw [Function.update_of_ne (by omega)]; exact h136
    · rw [Function.update_of_ne (by omega)]; exact h134
    · rw [Function.update_of_ne (by omega)]; exact h137
    · rw [Function.update_self, kl_zero, List.length_nil]; push_cast; ring
    · rw [kl_zero, List.length_nil, Nat.add_zero]; exact GG_upd_low hG _ _ (by omega)
  have FIE_upd : ∀ i σ (z : ℤ), FIE (I := I) (ef := ef) (kp := kp) (dst := dst) (σ0 := σ0) v i σ →
      FIE (I := I) (ef := ef) (kp := kp) (dst := dst) (σ0 := σ0) v i (Function.update σ 135 z) := by
    rintro i σ z ⟨hF, h136, h134, h137, h131, hG⟩
    refine ⟨GF_upd_scr hF _ _ (by norm_num) (by norm_num), ?_, ?_, ?_, ?_, GG_upd_low hG _ _ (by omega)⟩
    all_goals (rw [Function.update_of_ne (by omega)]; assumption)
  have a6 := SHT.forL (W := W) (i := 135) (hi := .v 137) (body := GEB)
    (P := FIE (I := I) (ef := ef) (kp := kp) (dst := dst) (σ0 := σ0) v 0) (szN I v)
    (fun i σ => FIE (I := I) (ef := ef) (kp := kp) (dst := dst) (σ0 := σ0) v i σ)
    (by norm_num) (by simp [Ex.depth]) (by omega)
    (fun σ h => FIE_upd 0 σ 0 h)
    (fun j σ _ h => ⟨by simp [Ex.ok], by simp [Ex.eval, h.2.2.2.1]⟩)
    (fun j σ z h => FIE_upd j σ z h)
    (fun j hj => geb_ht hP v j hv hj)
  have a7 : SHT W (.asg 136 (.add (.v 136) (.v 137)))
      (fun σ => FIE (I := I) (ef := ef) (kp := kp) (dst := dst) (σ0 := σ0) v (szN I v) σ ∧
        σ 135 = (szN I v : ℕ))
      (fun σ => FI2 (I := I) (ef := ef) (kp := kp) (dst := dst) (σ0 := σ0) (v + 1) σ ∧ σ 134 = v) 4 := by
    apply SHT.asg (by simp [Ex.depth])
    rintro σ ⟨⟨hF, h136, h134, h137, h131, hG⟩, _⟩
    have eJ : offN (gY I ef kp) (v + 1) =
        offN (gY I ef kp) v + 1 + (kl (renI I) kp v (szN I v)).length := by
      rw [offN_succ, hszY]
    have he := eN_mono' I (show v + 1 ≤ I.n by omega)
    rw [eN_succ] at he
    have hNE := NE_le_zL I
    rw [NE_eq] at hNE
    simp only [Ex.ok, Ex.eval, h136, h137]
    refine ⟨by norm_num, ⟨by norm_num, by norm_num, by push_cast; omega⟩,
      ⟨GF_upd_scr hF _ _ (by norm_num) (by norm_num), ?_, ?_, ?_⟩, ?_⟩
    · rw [Function.update_self, eN_succ]; push_cast; ring
    · rw [Function.update_of_ne (by omega), eJ]; exact h131
    · rw [eJ]; exact GG_upd_low hG _ _ (by omega)
    · rw [Function.update_of_ne (by omega)]; exact h134
  refine (SHT.seq a1 (SHT.seq (SHT.seq a2 a3) (SHT.seq a4 (SHT.seq a5 (SHT.seq a6 a7))))).cost_le ?_
  unfold CGVB
  have m1 := forCost_monoN (S := 1) (T := GCB.cost) hszl
  have m2 := forCost_monoN (S := 1) (T := GEB.cost) hszl
  simp only [Ex.size] at m1 m2 ⊢
  omega

def CGENC (n L : ℕ) : ℕ := 5 + (CGA n + ((6 + 2) + (forCost n 1 (CGVB L) + (1 + 1 + 1))))

theorem genc_ht (hP : GPre I ef kp dst W σ0) :
    SHT W GENC (· = σ0)
      (fun σ => Fr (fun a => (130 ≤ a ∧ a ≤ 139) ∨ dst ≤ a) σ0 σ ∧
        σ dst = (yG I ef kp).length ∧
        ∀ j, σ (dst + 1 + j) = if j < (yG I ef kp).length then (yG I ef kp).getD j 0 else 0)
      (CGENC I.n (zL I)) := by
  have hW := hP.hW; have hd := hP.hd
  have hz : 400 ≤ zN0 I := by have := zArr_ge I 15; have := zArr_lt I 15 (by norm_num); omega
  have hW0 : W ≠ 0 := by rintro rfl; norm_num at hW
  have hnn := nn_le_zL I
  have hnl := n_lt_zL I
  have hly := len_yG (I := I) (ef := ef) (kp := kp)
  have hC0 := GF_const hP (σ := σ0) (fun _ _ _ => rfl)
  have s1 : SHT W (.wr (.add (.v 43) (.c 1)) (.v 40)) (· = σ0)
      (fun σ => GF dst σ0 σ ∧ GG I ef kp dst 1 σ) 5 := by
    apply SHT.wr (by simp [Ex.depth]) (by simp [Ex.depth])
    intro σ e; rw [e]
    simp only [Ex.ok, Ex.eval, hC0.c43, hC0.c40]
    rw [show ((dst : ℤ) + 1).toNat = dst + 1 by omega]
    refine ⟨⟨by norm_num, by simp only [Int.natAbs_one]; omega, by omega⟩, by norm_num, by omega, ?_, ?_, fun j => ?_⟩
    · exact GF_upd_hi (fun _ _ _ => rfl) _ _ (by omega)
    · rw [Function.update_of_ne (by omega)]; exact hP.hfresh dst le_rfl
    · by_cases hj : j = 0
      · subst hj
        rw [Nat.add_zero, Function.update_self, if_pos (by norm_num), yG, gY, enc_gI_zero]; rfl
      · rw [Function.update_of_ne (by omega), hP.hfresh _ (by omega), if_neg (by omega)]
  refine SHT.seq s1 ?_
  apply SHT.of_forall''
  rintro σ1 ⟨hF1, hG1⟩
  refine SHT.seq (ga_ht hP σ1 hF1 hG1) ?_
  have s3 : SHT W (.seq (.asg 131 (.add (.mul (.v 40) (.v 40)) (.c 1))) (.asg 136 (.c 0)))
      (fun σ => GF dst σ0 σ ∧ GG I ef kp dst (1 + I.n * I.n) σ)
      (FI2 (I := I) (ef := ef) (kp := kp) (dst := dst) (σ0 := σ0) 0) (6 + 2) := by
    apply SHT.of_wp (by simp [St.dok, Ex.depth]) _ (by simp [St.cost, Ex.size])
    rintro σ ⟨hF, hG⟩
    have hC := GF_const hP hF
    have ho : offN (gY I ef kp) 0 = 1 + I.n * I.n := by simp [offN, gY, gI_n, renI_n]
    simp only [wp, Ex.ok, Ex.eval, hC.c40]
    refine ⟨by norm_num, ⟨⟨by norm_num, by norm_num, by push_cast; norm_cast; nlinarith⟩, by norm_num; exact hW0,
      by push_cast; norm_cast; omega⟩, by norm_num, by norm_num,
      GF_upd_scr (GF_upd_scr hF _ _ (by norm_num) (by norm_num)) _ _ (by norm_num) (by norm_num), ?_, ?_, ?_⟩
    · rw [Function.update_self]; simp [eN]
    · rw [Function.update_of_ne (by omega), Function.update_self, ho]; push_cast; ring
    · rw [ho]; exact GG_upd_low (GG_upd_low hG _ _ (by omega)) _ _ (by omega)
  refine SHT.seq s3 ?_
  have FI2_upd : ∀ v σ (z : ℤ), FI2 (I := I) (ef := ef) (kp := kp) (dst := dst) (σ0 := σ0) v σ →
      FI2 (I := I) (ef := ef) (kp := kp) (dst := dst) (σ0 := σ0) v (Function.update σ 134 z) := by
    rintro v σ z ⟨hF, h136, h131, hG⟩
    refine ⟨GF_upd_scr hF _ _ (by norm_num) (by norm_num), ?_, ?_, GG_upd_low hG _ _ (by omega)⟩
    all_goals (rw [Function.update_of_ne (by omega)]; assumption)
  have s4 := SHT.forL (W := W) (i := 134) (hi := .v 40) (body := GVB)
    (P := FI2 (I := I) (ef := ef) (kp := kp) (dst := dst) (σ0 := σ0) 0) I.n
    (fun v σ => FI2 (I := I) (ef := ef) (kp := kp) (dst := dst) (σ0 := σ0) v σ)
    (by norm_num) (by simp [Ex.depth]) (by omega)
    (fun σ h => FI2_upd 0 σ 0 h)
    (fun j σ _ h => ⟨by simp [Ex.ok], by simp [Ex.eval, (GF_const hP h.1).c40]⟩)
    (fun j σ z h => FI2_upd j σ z h)
    (fun j hj => gvb_ht hP j hj)
  refine SHT.seq s4 ?_
  apply SHT.wr (by simp [Ex.depth]) (by simp [Ex.depth])
  rintro σ ⟨⟨hF, h136, h131, hG⟩, _⟩
  have hC := GF_const hP hF
  have hyl : offN (gY I ef kp) I.n = (yG I ef kp).length := by
    rw [yG, encList_length]; rfl
  rw [hyl] at h131 hG
  simp only [Ex.ok, Ex.eval, hC.c43, h131]
  rw [show ((dst : ℤ)).toNat = dst by omega]
  refine ⟨by norm_num, by norm_num, by omega, fun a ha => ?_, by rw [Function.update_self], fun j => ?_⟩
  · rw [Function.update_of_ne (by omega)]
    exact hF a (by omega) (by omega)
  · rw [Function.update_of_ne (by omega)]; exact hG.2 j

end

end KColoringFaster.ListBootstrap.BS
end

section
open Classical
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace KColoringFaster.ListBootstrap.BS
open CongruencyTU KColoringFaster.RAM KColoringFaster.ListBootstrap KColoringFaster.ListBootstrap.Enc

theorem PSHT.of_forall3 {W : ℕ} {s : PS} {P Q : (ℕ → ℤ) → Prop} {f g : (ℕ → ℤ) → ℝ} {K T : ℕ}
    (h : ∀ σ0, P σ0 → PSHT W s (· = σ0) Q f g K T) : PSHT W s P Q f g K T := by
  rintro m ⟨σ, hP, hA⟩
  exact h σ hP m ⟨σ, rfl, hA⟩

theorem Inv16_of' {g : (ℕ → ℤ) → ℝ} (S : ℕ → Prop) (hS : ∀ a, S a → 16 ≤ a)
    (h : ∀ σ σ', (∀ a, S a → σ a = σ' a) → g σ = g σ') : Inv16 g :=
  fun r r' hA => h r r' (fun a ha => hA a (hS a ha))

def CPOST : St := .seq (St.ifEq (.rd (.v 43)) (.c 1)
  (St.ifEq (.rd (.add (.v 43) (.c 1))) (.c 1) (.asg 44 (.c 1)) .skip) .skip)
  (.asg 43 (.add (.v 43) (.v 45)))

noncomputable def postS (base STEP : ℕ) (σ1 : ℕ → ℤ) (b : Prop) : ℕ → ℤ :=
  Function.update (Function.update σ1 44 (if b then 1 else σ1 44)) 43 (base + STEP : ℕ)

def CCALL (P : Program) (By : ℕ) : ℕ := 3 + (3 * P.length + 40) * (By + 1) + CPOST.cost

theorem callw {W : ℕ} (P : Program) (y : List ℤ) (By : ℕ) (q : Polynomial ℕ) (base STEP E : ℕ)
    (σ1 : ℕ → ℤ) (hpre : BuildPost y base σ1) (h43 : σ1 43 = base) (h45 : σ1 45 = STEP)
    (hb : 100 ≤ base) (hR : AllRunsBounded P q y By) (hqE : q.eval (bitSize y) ≤ E)
    (hST : 2 ^ E + y.length + CPof P + 1 ≤ STEP)
    (hroom : 4 * (2 ^ E + base + CPof P) + 4 < 2 ^ W) (hroom2 : base + STEP + 2 < 2 ^ W)
    (f : (ℕ → ℤ) → ℝ) (S : ℕ → Prop) (hS : ∀ a, S a → 16 ≤ a ∧ a < base)
    (hfS : ∀ σ σ', (∀ a, S a → σ a = σ' a) → f σ = f σ')
    (F : List ℤ → ℝ) (hF : ∀ o, F o ≤ f (postS base STEP σ1 (o = [1]))) :
    PSHT W (.seq (.call P) (.st CPOST)) (· = σ1)
      (fun σ => (∀ a, 16 ≤ a → a < base → a ≠ 43 → a ≠ 44 → σ a = σ1 a) ∧ σ 43 = (base + STEP : ℕ) ∧
        (σ 44 = 1 ∨ σ 44 = σ1 44) ∧ (∀ a, base + STEP ≤ a → σ a = 0) ∧
        ∃ d : Fin By → Bool, σ 44 = if outputAfter P noOracle (extendCoins d) y By = [1] then 1 else σ1 44)
      f (fun _ => ex By (fun d => F (outputAfter P noOracle d y By))) By (CCALL P By) := by
  have hf : Inv16 f := Inv16_of' S (fun a h => (hS a h).1) hfS
  let fmid : (ℕ → ℤ) → ℝ := fun σ => f (postS base STEP σ1 (σ base = 1 ∧ σ (base + 1) = 1))
  have hfmid : Inv16 fmid := Inv16_of' (fun a => a = base ∨ a = base + 1) (fun a h => by omega)
    (fun σ σ' h => by simp only [fmid, h base (Or.inl rfl), h (base + 1) (Or.inr rfl)])
  have hW0 : W ≠ 0 := by rintro rfl; simp at hroom2
  have hE1 : 1 ≤ 2 ^ E := Nat.one_le_two_pow
  have s2 : PSHT W (.call P) (· = σ1)
      (fun σ => (∀ a, 16 ≤ a → a < base → σ a = σ1 a) ∧ (∀ a, base + STEP ≤ a → σ a = 0) ∧
        ∃ d : Fin By → Bool, (σ base = 1 ∧ σ (base + 1) = 1 ↔ outputAfter P noOracle (extendCoins d) y By = [1]))
      fmid (fun _ => ex By (fun d => F (outputAfter P noOracle d y By))) By
      (3 + (3 * P.length + 40) * (By + 1)) := by
    refine PSHT.call P y By base q σ1 _ fmid F hR hpre (by omega) ?_ ?_
    · have : 2 ^ q.eval (bitSize y) ≤ 2 ^ E := Nat.pow_le_pow_right (by norm_num) hqE
      omega
    · intro σ' d hfr' hreg
      have hrz := run_reg_zero P (extendCoins d) y By q (hR d) (2 ^ E + y.length + CPof P)
        (fun ins h => by have := insMax_le_CP P ins h; omega)
        (by have : 2 ^ q.eval (bitSize y) ≤ 2 ^ E := Nat.pow_le_pow_right (by norm_num) hqE
            omega) (by omega) By
      refine ⟨⟨fun a ha ha' => hfr' a ha ha', fun a ha => ?_, d, ?_⟩, ?_⟩
      · rw [show a = base + (a - base) by omega, hreg]
        exact hrz _ (by omega)
      · simp only [outputAfter, outputOf]
        have h0 := hreg 0
        have h1 := hreg 1
        rw [Nat.add_zero] at h0
        rw [readBlock_single, ← h0, ← h1]
      · refine le_trans (hF _) (le_of_eq ?_)
        simp only [fmid]
        congr 2
        apply propext
        simp only [outputAfter, outputOf]
        have h0 := hreg 0
        have h1 := hreg 1
        rw [Nat.add_zero] at h0
        rw [readBlock_single, ← h0, ← h1]
  have s3 : PSHT W (.st CPOST)
      (fun σ => (∀ a, 16 ≤ a → a < base → σ a = σ1 a) ∧ (∀ a, base + STEP ≤ a → σ a = 0) ∧
        ∃ d : Fin By → Bool, (σ base = 1 ∧ σ (base + 1) = 1 ↔ outputAfter P noOracle (extendCoins d) y By = [1]))
      (fun σ => (∀ a, 16 ≤ a → a < base → a ≠ 43 → a ≠ 44 → σ a = σ1 a) ∧ σ 43 = (base + STEP : ℕ) ∧
        (σ 44 = 1 ∨ σ 44 = σ1 44) ∧ (∀ a, base + STEP ≤ a → σ a = 0) ∧
        ∃ d : Fin By → Bool, σ 44 = if outputAfter P noOracle (extendCoins d) y By = [1] then 1 else σ1 44)
      f fmid 0 CPOST.cost := by
    apply PSHT.st _ hf hfmid
    rintro σ2 ⟨hfr2, hz2, d, hd⟩
    apply SHT.of_wp (by simp [CPOST, St.ifEq, St.dok, Ex.depth]) _ le_rfl
    intro σ e
    rw [e]
    have c43 : σ2 43 = base := by rw [hfr2 43 (by norm_num) (by omega)]; exact h43
    have c45 : σ2 45 = STEP := by rw [hfr2 45 (by norm_num) (by omega)]; exact h45
    have c44 : σ2 44 = σ1 44 := hfr2 44 (by norm_num) (by omega)
    have hbz : ((base : ℤ)).toNat = base := Int.toNat_natCast _
    have hbz1 : ((base : ℤ) + 1).toNat = base + 1 := by omega
    have hc1 : (1 : ℤ).natAbs < 2 ^ W := by simp; omega
    have hb16 : (16 : ℤ) ≤ (base : ℤ) := by omega
    have hb16' : (16 : ℤ) ≤ (base : ℤ) + 1 := by omega
    have hbW : ((base : ℤ) + 1).natAbs < 2 ^ W := by omega
    have hsW : ((base : ℤ) + (STEP : ℤ)).natAbs < 2 ^ W := by omega

    have fin : ∀ (b : Prop) (σ' : ℕ → ℤ), (∀ a, a ≠ 43 → a ≠ 44 → σ' a = σ2 a) →
        σ' 43 = (base + STEP : ℕ) → σ' 44 = (if b then 1 else σ1 44) →
        (b ↔ (σ2 base = 1 ∧ σ2 (base + 1) = 1)) →
        ((∀ a, 16 ≤ a → a < base → a ≠ 43 → a ≠ 44 → σ' a = σ1 a) ∧ σ' 43 = (base + STEP : ℕ) ∧
          (σ' 44 = 1 ∨ σ' 44 = σ1 44) ∧ (∀ a, base + STEP ≤ a → σ' a = 0) ∧
          ∃ d : Fin By → Bool, σ' 44 = if outputAfter P noOracle (extendCoins d) y By = [1] then 1 else σ1 44) ∧
        f (postS base STEP σ1 b) ≤ f σ' := by
      intro b σ' hσ' h43' h44' hb
      refine ⟨⟨fun a ha ha' h1 h2 => by rw [hσ' a h1 h2]; exact hfr2 a ha ha', h43',
        by rw [h44']; split_ifs <;> simp, fun a ha => by rw [hσ' a (by omega) (by omega)]; exact hz2 a ha,
        d, by rw [h44']; exact if_congr (hb.trans hd) rfl rfl⟩,
        le_of_eq (hfS _ _ (fun a ha => ?_))⟩
      have := hS a ha
      unfold postS
      by_cases e3 : a = 43
      · subst e3; rw [Function.update_self, h43']
      · by_cases e4 : a = 44
        · subst e4; rw [Function.update_of_ne (by omega), Function.update_self, h44']
        · rw [Function.update_of_ne e3, Function.update_of_ne e4, hσ' a e3 e4]
          exact (hfr2 a this.1 this.2).symm
    simp only [CPOST, St.ifEq, wp, Ex.ok, Ex.eval, c43, hbz, hbz1]
    refine ⟨⟨by norm_num, hb16⟩, hc1, fun h1 => ⟨hc1, ⟨by norm_num, hb16⟩, fun h2 => ?_, fun h2 => ?_⟩,
      fun h1 => ?_⟩
    · refine ⟨⟨⟨by norm_num, hc1, hbW⟩, hb16'⟩, hc1, fun h3 => ⟨hc1, ⟨⟨by norm_num, hc1, hbW⟩, hb16'⟩,
        fun h4 => ?_, fun h4 => ?_⟩, fun h3 => ?_⟩
      · refine ⟨by norm_num, hc1, by norm_num, ⟨by norm_num, by norm_num, ?_⟩, ?_⟩
        · rw [Function.update_of_ne (by norm_num), Function.update_of_ne (by norm_num), c45, c43]; exact hsW
        · refine fin (σ2 base = 1 ∧ σ2 (base + 1) = 1) _ (fun a h1 h2 => by
            rw [Function.update_of_ne h1, Function.update_of_ne h2])
            (by rw [Function.update_self, Function.update_of_ne (by norm_num),
                Function.update_of_ne (by norm_num), c45, c43]; push_cast; ring)
            (by rw [Function.update_of_ne (by norm_num), Function.update_self, if_pos ⟨by omega, by omega⟩]) Iff.rfl
      · refine ⟨by norm_num, ⟨by norm_num, by norm_num, by rw [c45]; exact hsW⟩, ?_⟩
        exact fin (σ2 base = 1 ∧ σ2 (base + 1) = 1) _ (fun a h1 _ => by rw [Function.update_of_ne h1])
          (by rw [Function.update_self, c45]; push_cast; ring)
          (by rw [Function.update_of_ne (by norm_num), if_neg (by omega), c44]) Iff.rfl
      · refine ⟨by norm_num, ⟨by norm_num, by norm_num, by rw [c45]; exact hsW⟩, ?_⟩
        exact fin (σ2 base = 1 ∧ σ2 (base + 1) = 1) _ (fun a h1 _ => by rw [Function.update_of_ne h1])
          (by rw [Function.update_self, c45]; push_cast; ring)
          (by rw [Function.update_of_ne (by norm_num), if_neg (by omega), c44]) Iff.rfl
    · refine ⟨by norm_num, ⟨by norm_num, by norm_num, by rw [c45]; exact hsW⟩, ?_⟩
      exact fin (σ2 base = 1 ∧ σ2 (base + 1) = 1) _ (fun a h1 _ => by rw [Function.update_of_ne h1])
        (by rw [Function.update_self, c45]; push_cast; ring)
        (by rw [Function.update_of_ne (by norm_num), if_neg (by omega), c44]) Iff.rfl
    · refine ⟨by norm_num, ⟨by norm_num, by norm_num, by rw [c45]; exact hsW⟩, ?_⟩
      exact fin (σ2 base = 1 ∧ σ2 (base + 1) = 1) _ (fun a h1 _ => by rw [Function.update_of_ne h1])
        (by rw [Function.update_self, c45]; push_cast; ring)
        (by rw [Function.update_of_ne (by norm_num), if_neg (by omega), c44]) Iff.rfl
  have := PSHT.seq s2 s3
  simpa [CCALL] using this

end KColoringFaster.ListBootstrap.BS
end

section
open Classical
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace KColoringFaster.ListBootstrap.BS
open CongruencyTU KColoringFaster.RAM KColoringFaster.ListBootstrap KColoringFaster.ListBootstrap.Enc

def OutL (base : ℕ) (l : List ℤ) (σ : ℕ → ℤ) : Prop :=
  ∀ j, σ (base + 1 + j) = if j < l.length then l.getD j 0 else 0

theorem OutL_push {base : ℕ} {l : List ℤ} {σ : ℕ → ℤ} (h : OutL base l σ) (z : ℤ) :
    OutL base (l ++ [z]) (Function.update σ (base + 1 + l.length) z) := by
  intro j
  by_cases hj : j = l.length
  · subst hj; simp
  · rw [Function.update_of_ne (by omega), h j]
    by_cases h2 : j < l.length
    · rw [if_pos h2, if_pos (by simp; omega), List.getD_append _ _ _ _ h2]
    · rw [if_neg h2, if_neg (by simp; omega)]

theorem OutL_set {base : ℕ} {l : List ℤ} {σ : ℕ → ℤ} (h : OutL base l σ) (j0 : ℕ) (hj0 : j0 < l.length)
    (z : ℤ) : OutL base (l.set j0 z) (Function.update σ (base + 1 + j0) z) := by
  intro j
  rw [List.length_set]
  by_cases hj : j = j0
  · subst hj; simp [hj0]
  · rw [Function.update_of_ne (by omega), h j]
    split_ifs with h2
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hj)]
    · rfl

theorem OutL_upd {base : ℕ} {l : List ℤ} {σ : ℕ → ℤ} (h : OutL base l σ) (a : ℕ) (z : ℤ)
    (ha : a < base + 1) : OutL base l (Function.update σ a z) := fun j => by
  rw [Function.update_of_ne (by omega)]; exact h j

theorem OutL_nil {base : ℕ} {σ : ℕ → ℤ} (h : ∀ a, base < a → σ a = 0) : OutL base [] σ := fun j => by
  simp only [List.length_nil, Nat.not_lt_zero, if_false]; exact h _ (by omega)

theorem buildPost_of {y : List ℤ} {base : ℕ} {σ : ℕ → ℤ} (h20 : σ 20 = base) (h0 : σ base = y.length)
    (h : OutL base y σ) : BuildPost y base σ :=
  ⟨h20, h0, fun j hj => by rw [h j, if_pos hj], fun j hj => by
    rw [show base + j = base + 1 + (j - 1) by omega, h, if_neg (by omega)]⟩

def COPYX (e : ℕ) : St :=
  .seq (MAPL 190 191 (.v 16) (.add (.v 43) (.c 1)) (.asg 191 (.rd (.add (.v 60) (.v 190)))))
    (.seq (.wr (.v 43) (.add (.v 16) (.c e))) (.asg 20 (.v 43)))

def XCP (base : ℕ) (a : ℕ) : Prop := a = 190 ∨ a = 191 ∨ a = 20 ∨ base ≤ a

def CCOPYX (L e : ℕ) : ℕ :=
  forCost L 1 ((Ex.size (.rd (.add (.v 60) (.v 190))) + 1) + (Ex.size (.add (.v 43) (.c 1)) + 4)) +
    (Ex.size (.v 43) + Ex.size (.add (.v 16) (.c e)) + 1 + (1 + 1))

theorem copyx_ht (I : ListInstance) (W : ℕ) (base e : ℕ) (σ0 : ℕ → ℤ) (hG : GB I σ0)
    (h43 : σ0 43 = base) (hb : zN0 I ≤ base) (hW : base + zL I + e + 10 < 2 ^ W)
    (hfr : ∀ a, base ≤ a → σ0 a = 0) :
    SHT W (COPYX e) (· = σ0)
      (fun σ => Fr (XCP base) σ0 σ ∧ σ 20 = base ∧ σ base = (zL I + e : ℕ) ∧
        OutL base (encList I ++ List.replicate e 0) σ) (CCOPYX (zL I) e) := by
  have hz : 400 ≤ zN0 I := by have := zArr_ge I 15; have := zArr_lt I 15 (by norm_num); omega
  have l0 := zArr_lt I 0 (by norm_num)
  have g0 := zArr_ge I 0
  have hzs : zS I = zL I + 2 := rfl
  have hW0 : W ≠ 0 := by rintro rfl; norm_num at hW
  have c16 : σ0 16 = zL I := hG.h16
  have c60 : σ0 60 = zArr I 0 := hG.harr 0 (by norm_num)
  let X : ℕ → Prop := fun a => a = 190 ∨ a = 191
  have hm := map_ht (W := W) 190 191 (.v 16) (.add (.v 43) (.c 1)) (.asg 191 (.rd (.add (.v 60) (.v 190))))
    X σ0 (zL I) (base + 1) (fun j => (encList I).getD j 0) _
    (by norm_num) (by norm_num) (Or.inl rfl) (Or.inr rfl)
    (fun a ha => Or.inl (by simp only [X] at ha; omega)) (by simp [Ex.depth]) (by simp [Ex.depth])
    (fun σ hf => by
      have h16 : σ 16 = zL I := by rw [hf 16 (by simp only [X]; omega)]; exact c16
      have h43' : σ 43 = base := by rw [hf 43 (by simp only [X]; omega)]; exact h43
      simp only [Ex.ok, Ex.eval, h16, h43']
      refine ⟨by norm_num, by simp, ⟨by norm_num, by simp; omega, by omega⟩, by push_cast; ring⟩)
    (by omega) (by omega) (by omega)
    (fun j hj σ hf h190 => by
      have h60 : σ 60 = zArr I 0 := by rw [hf 60 (by simp only [X]; omega)]; exact c60
      have hx : σ (zArr I 0 + j) = (encList I).getD j 0 := by
        rw [hf _ (by simp only [X]; omega)]; exact hG.hx j hj
      apply SHT.asg (by simp [Ex.depth])
      intro σ' e'; rw [e']
      simp only [Ex.ok, Ex.eval, h60, h190, tn2]
      refine ⟨by norm_num, ⟨⟨by norm_num, by norm_num, by push_cast; omega⟩, by push_cast; omega⟩,
        fun a ha => ?_, by rw [Function.update_self, hx]⟩
      rw [Function.update_of_ne (fun h => ha ⟨by simp only [X]; omega, by omega⟩)])
  refine SHT.seq hm ?_
  apply SHT.of_forall''
  rintro σ1 ⟨hf1, hv1⟩
  have h16 : σ1 16 = zL I := by rw [hf1 16 (by simp only [X]; omega)]; exact c16
  have h43' : σ1 43 = base := by rw [hf1 43 (by simp only [X]; omega)]; exact h43
  apply SHT.of_wp (by simp [St.dok, Ex.depth]) _ (by simp [St.cost, Ex.size])
  intro σ e'; rw [e']
  simp only [wp, Ex.ok, Ex.eval, h16, h43', Int.toNat_natCast]
  have e43 : Function.update σ1 base ((zL I : ℤ) + (e : ℤ)) 43 = base := by
    rw [Function.update_of_ne (by omega)]; exact h43'
  rw [e43]
  refine ⟨by norm_num, ⟨by norm_num, by simp; omega, by push_cast; omega⟩, by omega,
    by norm_num, by norm_num, ?_, by simp, ?_, ?_⟩
  · intro a ha
    unfold XCP at ha
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hf1 a (by
      simp only [X]; omega)]
  · rw [Function.update_of_ne (by omega), Function.update_self]; push_cast; ring
  · intro j
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    have hL : (encList I).length = zL I := rfl
    simp only [List.length_append, List.length_replicate, hL]
    by_cases hj : j < zL I
    · rw [if_pos (by omega), List.getD_append _ _ _ _ (by omega), ← hv1 j hj]
    · rw [hf1 _ (by simp only [X]; omega), hfr _ (by omega)]
      by_cases hj2 : j < zL I + e
      · rw [if_pos hj2, List.getD_append_right _ _ _ _ (by omega)]
        simp [List.getD_eq_getElem?_getD, hL]
      · rw [if_neg hj2]

def QB : St := St.ifEq (.rd (.add (.v 72) (.v 194))) (.c 0)
  (.seq (.wr (.add (.add (.add (.v 43) (.c 2)) (.v 192)) (.v 193)) (.v 194)) (.asg 193 (.add (.v 193) (.c 1))))
  .skip

def QENC : St := .seq (.seq (.asg 192 (.rd (.v 43))) (.asg 193 (.c 0))) (.seq (St.forL 194 (.v 42) QB)
  (.seq (.wr (.add (.add (.v 43) (.c 1)) (.v 192)) (.v 193))
    (.seq (.wr (.v 43) (.add (.add (.v 192) (.c 1)) (.v 193))) (.asg 20 (.v 43)))))

noncomputable def QF (D : ℕ) (R : ℕ → Prop) : Finset ℕ := (Finset.range D).filter (fun c => ¬ R c)

noncomputable def ql (R : ℕ → Prop) (c : ℕ) : List ℤ :=
  List.map (fun c : ℕ => (c : ℤ)) ((List.range c).filter (fun c => ¬ R c))

theorem ql_succ (R : ℕ → Prop) (c : ℕ) :
    ql R (c + 1) = ql R c ++ (if R c then [] else [(c : ℤ)]) := by
  unfold ql
  rw [List.range_succ, List.filter_append]
  by_cases h : R c <;> simp [h]

theorem sort_QF (D : ℕ) (R : ℕ → Prop) :
    (QF D R).sort (· ≤ ·) = (List.range D).filter (fun c => ¬ R c) := by
  unfold QF
  apply List.Perm.eq_of_pairwise' (r := (· ≤ ·)) (Finset.pairwise_sort _ _)
    ((List.pairwise_le_range (n := D)).filter _)
  apply (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) ((List.nodup_range).filter _)).mpr
  intro a
  simp [Finset.mem_sort]

theorem encFinset_eq' (s : Finset ℕ) :
    encFinset s = (s.card : ℤ) :: (s.sort (· ≤ ·)).map (fun c : ℕ => (c : ℤ)) := by
  unfold encFinset
  congr 1
  simp only [List.map_id']
  have fm : ∀ l : List ℕ, l.flatMap (fun a : ℕ => [(Nat.cast a : ℤ)]) = List.map (fun a : ℕ => (a : ℤ)) l := by
    intro l; induction l <;> simp_all
  exact fm _

theorem encFinset_QF (D : ℕ) (R : ℕ → Prop) : encFinset (QF D R) = ((ql R D).length : ℤ) :: ql R D := by
  have hc : (QF D R).card = (ql R D).length := by
    rw [← Finset.length_sort (· ≤ ·), sort_QF]; simp [ql]
  rw [encFinset_eq', hc, sort_QF]; rfl

theorem ql_len_le (R : ℕ → Prop) (c : ℕ) : (ql R c).length ≤ c := by
  unfold ql; rw [List.length_map]
  exact (List.length_filter_le _ _).trans (List.length_range).le

structure QPre (I : ListInstance) (R : ℕ → Prop) (y : List ℤ) (base W : ℕ) (σ0 : ℕ → ℤ) : Prop where
  hB : Base I σ0
  h43 : σ0 43 = base
  hb : zN0 I ≤ base
  h0 : σ0 base = y.length
  hy : OutL base y σ0
  hyl : y.length ≤ zL I
  hW : base + 3 * zL I + 20 < 2 ^ W
  hpal : ∀ c, c < DC I → σ0 (zArr I 12 + c) = if R c then 1 else 0

def XQ (base : ℕ) (a : ℕ) : Prop := (192 ≤ a ∧ a ≤ 194) ∨ a = 20 ∨ base ≤ a

theorem DC_le_NE (I : ListInstance) : DC I ≤ NE I := by
  rw [DC_eq_first, firstSet]
  exact (Finset.card_filter_le _ _).trans (by simp)

def CQENC (D : ℕ) : ℕ := (3 + 2) + (forCost D 1 QB.cost + (7 + (7 + 2)))

theorem qenc_ht (I : ListInstance) (R : ℕ → Prop) (y : List ℤ) (base W : ℕ) (σ0 : ℕ → ℤ)
    (hP : QPre I R y base W σ0) :
    SHT W QENC (· = σ0)
      (fun σ => Fr (XQ base) σ0 σ ∧ σ 20 = base ∧
        BuildPost (y ++ encFinset (QF (DC I) R)) base σ) (CQENC (DC I)) := by
  have hW := hP.hW; have hb := hP.hb; have hyl := hP.hyl
  have hz : 400 ≤ zN0 I := by have := zArr_ge I 15; have := zArr_lt I 15 (by norm_num); omega
  have l12 := zArr_lt I 12 (by norm_num)
  have g12 := zArr_ge I 12
  have hzs : zS I = zL I + 2 := rfl
  have hW0 : W ≠ 0 := by rintro rfl; norm_num at hW
  have hD := DC_le_NE I
  have hNE := NE_le_zL I
  have hB := hP.hB
  have c42 : σ0 42 = DC I := hB.h42
  have c72 : σ0 72 = zArr I 12 := hB.hR.hG.harr 12 (by norm_num)
  set Ly := y.length with hLy

  let Inv : ℕ → (ℕ → ℤ) → Prop := fun c σ =>
    Fr (fun a => (192 ≤ a ∧ a ≤ 194) ∨ base + 1 + Ly + 1 ≤ a) σ0 σ ∧ σ 192 = Ly ∧
      σ 193 = (ql R c).length ∧ OutL base (y ++ [0] ++ ql R c) σ
  have s1 : SHT W (.seq (.asg 192 (.rd (.v 43))) (.asg 193 (.c 0))) (· = σ0) (Inv 0) (3 + 2) := by
    apply SHT.of_wp (by simp [St.dok, Ex.depth]) _ (by simp [St.cost, Ex.size])
    intro σ e; rw [e]
    simp only [wp, Ex.ok, Ex.eval, hP.h43, Int.toNat_natCast, hP.h0]
    refine ⟨by norm_num, ⟨by norm_num, by omega⟩, by norm_num, by norm_num, fun a ha => ?_, ?_, ?_, ?_⟩
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    · rw [Function.update_of_ne (by omega), Function.update_self]
    · rw [Function.update_self]; simp [ql]
    · have hq : ql R 0 = [] := by simp [ql]
      rw [hq, List.append_nil]
      have := OutL_push hP.hy 0
      rw [show Function.update σ0 (base + 1 + Ly) 0 = σ0 by
        funext a; by_cases h : a = base + 1 + Ly
        · subst h; rw [Function.update_self, hP.hy Ly, if_neg (by omega)]
        · rw [Function.update_of_ne h]] at this
      exact OutL_upd (OutL_upd this _ _ (by omega)) _ _ (by omega)
  have Inv_upd : ∀ c σ (z : ℤ), Inv c σ → Inv c (Function.update σ 194 z) := by
    rintro c σ z ⟨hf, h192, h193, ho⟩
    refine ⟨hf.upd 194 z (Or.inl ⟨by norm_num, by norm_num⟩), ?_, ?_, OutL_upd ho _ _ (by omega)⟩
    · rw [Function.update_of_ne (by omega)]; exact h192
    · rw [Function.update_of_ne (by omega)]; exact h193
  have s2 := SHT.forL (W := W) (i := 194) (hi := .v 42) (body := QB) (P := Inv 0) (DC I) Inv
    (by norm_num) (by simp [Ex.depth]) (by omega) (fun σ h => Inv_upd 0 σ 0 h)
    (fun j σ _ h => ⟨by simp [Ex.ok], by
      simp only [Ex.eval]; rw [h.1 42 (by omega)]; exact c42⟩)
    (fun j σ z h => Inv_upd j σ z h)
    (fun c hc => by
      have hpc := hP.hpal c hc
      apply SHT.ifEq (by simp [Ex.depth]) (by simp [Ex.depth])
        (fun σ ⟨⟨hf, _⟩, h194⟩ => by
          have h72 : σ 72 = zArr I 12 := by rw [hf 72 (by omega)]; exact c72
          simp only [Ex.ok, Ex.eval, h72, h194, tn2]
          exact ⟨⟨⟨by norm_num, by norm_num, by push_cast; omega⟩, by push_cast; omega⟩, by simp⟩)
      · apply SHT.of_wp (by simp [St.dok, Ex.depth]) _ le_rfl
        rintro σ ⟨⟨⟨hf, h192, h193, ho⟩, h194⟩, e⟩
        have h72 : σ 72 = zArr I 12 := by rw [hf 72 (by omega)]; exact c72
        have h43 : σ 43 = base := by rw [hf 43 (by omega)]; exact hP.h43
        have hpal' : σ (zArr I 12 + c) = if R c then 1 else 0 := by
          rw [hf _ (by omega)]; exact hpc
        simp only [Ex.eval, h72, h194, tn2, hpal'] at e
        have hR : ¬ R c := by intro h; rw [if_pos h] at e; norm_num at e
        have hq := ql_succ R c
        rw [if_neg hR] at hq
        have hql := ql_len_le R c
        simp only [wp, Ex.ok, Ex.eval, h43, h192, h193, h194]
        set pos := base + 1 + (y ++ [0] ++ ql R c).length with hpos
        have hpos' : pos = base + 2 + Ly + (ql R c).length := by rw [hpos]; simp; omega
        have ea : ((base : ℤ) + 2 + (Ly : ℤ) + ((ql R c).length : ℤ)).toNat = pos := by omega
        rw [ea, Function.update_of_ne (show 193 ≠ pos by omega), h193]
        have h2W : 2 < 2 ^ W := by omega
        refine ⟨⟨⟨⟨by norm_num, by simp; omega, by push_cast; omega⟩, by norm_num, by push_cast; omega⟩,
          by norm_num, by push_cast; omega⟩, by norm_num, by push_cast; omega, by norm_num,
          ⟨by norm_num, by simp; omega, by push_cast; omega⟩, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
        · refine (hf.upd _ _ (Or.inr (by omega))).upd 193 _ (Or.inl ⟨by norm_num, by norm_num⟩)
        · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact h192
        · rw [Function.update_self, hq, List.length_append]; simp
        · rw [hq, ← List.append_assoc]
          exact OutL_upd (OutL_push ho _) _ _ (by omega)
        · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact h194
      · rintro σ ⟨⟨⟨hf, h192, h193, ho⟩, h194⟩, e⟩
        have h72 : σ 72 = zArr I 12 := by rw [hf 72 (by omega)]; exact c72
        have hpal' : σ (zArr I 12 + c) = if R c then 1 else 0 := by
          rw [hf _ (by omega)]; exact hpc
        simp only [Ex.eval, h72, h194, tn2, hpal'] at e
        have hR : R c := by by_contra h; rw [if_neg h] at e; exact e rfl
        have hq := ql_succ R c
        rw [if_pos hR, List.append_nil] at hq
        exact (HT.skip _).post (fun r hr => ⟨σ, ⟨⟨hf, h192, by rw [hq]; exact h193, by rw [hq]; exact ho⟩,
          h194⟩, hr⟩))
  refine SHT.seq s1 (SHT.seq s2 ?_)
  apply SHT.of_wp (by simp [St.dok, Ex.depth]) _ (by simp [St.cost, Ex.size])
  rintro σ ⟨⟨hf, h192, h193, ho⟩, _⟩
  have h43 : σ 43 = base := by rw [hf 43 (by omega)]; exact hP.h43
  have hql := ql_len_le R (DC I)
  simp only [wp, Ex.ok, Ex.eval, h43, h192, h193]
  have ea : ((base : ℤ) + 1 + (Ly : ℤ)).toNat = base + 1 + Ly := by omega
  rw [ea]
  set L := ql R (DC I) with hL
  have u43 : Function.update σ (base + 1 + Ly) (L.length : ℤ) 43 = base := by
    rw [Function.update_of_ne (by omega)]; exact h43
  have u192 : Function.update σ (base + 1 + Ly) (L.length : ℤ) 192 = Ly := by
    rw [Function.update_of_ne (by omega)]; exact h192
  have u193 : Function.update σ (base + 1 + Ly) (L.length : ℤ) 193 = L.length := by
    rw [Function.update_of_ne (by omega)]; exact h193
  simp only [u43, u192, u193, Int.toNat_natCast]
  have v43 : Function.update (Function.update σ (base + 1 + Ly) (L.length : ℤ)) base
      ((Ly : ℤ) + 1 + (L.length : ℤ)) 43 = base := by
    rw [Function.update_of_ne (by omega), u43]
  rw [v43]
  have hlist : (y ++ [0] ++ L).set Ly (L.length : ℤ) = y ++ encFinset (QF (DC I) R) := by
    rw [encFinset_QF, ← hL]
    rw [List.append_assoc, List.set_append_right _ _ (by omega), show Ly - y.length = 0 by omega]
    rfl
  have ho2 := OutL_set ho Ly (by simp; omega) (L.length : ℤ)
  rw [hlist] at ho2
  have hlen : (y ++ encFinset (QF (DC I) R)).length = Ly + 1 + L.length := by
    rw [encFinset_QF, ← hL]; simp; omega
  refine ⟨⟨⟨by norm_num, by simp; omega, by omega⟩, by norm_num, by omega⟩, by norm_num, by omega, by norm_num,
    ⟨⟨by norm_num, by simp; omega, by omega⟩, by norm_num, by omega⟩, by omega, by norm_num, by norm_num,
    fun a ha => ?_, ?_, ?_⟩
  · unfold XQ at ha
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), hf a (by omega)]
  · rw [Function.update_self]
  · refine buildPost_of (by rw [Function.update_self]) ?_ ?_
    · rw [Function.update_of_ne (by omega), Function.update_self, hlen]; push_cast; ring
    · exact OutL_upd (OutL_upd ho2 _ _ (by omega)) _ _ (by omega)

end KColoringFaster.ListBootstrap.BS
end

section
open Classical
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace KColoringFaster.ListBootstrap.BS
open CongruencyTU KColoringFaster.RAM KColoringFaster.ListBootstrap KColoringFaster.ListBootstrap.Enc

theorem PSHT.affine {W : ℕ} {s : PS} {P Q : (ℕ → ℤ) → Prop} {f g : (ℕ → ℤ) → ℝ} {K T : ℕ}
    (h : PSHT W s P Q f g K T) (a b : ℝ) (hb : 0 ≤ b) :
    PSHT W s P Q (fun σ => a + b * f σ) (fun σ => a + b * g σ) K T := by
  intro m hm
  obtain ⟨h1, h2⟩ := h m hm
  refine ⟨h1, fun F hF => ?_⟩
  have := h2 F hF
  rw [ex_add, ex_const, ex_smul]
  have := mul_le_mul_of_nonneg_left this hb
  linarith

noncomputable def rkF (fl : ℕ → Prop) (u : ℕ) : ℕ := ((Finset.range u).filter fl).card

noncomputable def selF (fl : ℕ → Prop) (x u : ℕ) : ℕ :=
  ∑ u' ∈ Finset.range u, if fl u' ∧ rkF fl u' = x then u' else 0

theorem rkF_succ (fl : ℕ → Prop) (u : ℕ) : rkF fl (u + 1) = rkF fl u + if fl u then 1 else 0 := by
  unfold rkF
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rfl

theorem rkF_mono (fl : ℕ → Prop) {u v : ℕ} (h : u ≤ v) : rkF fl u ≤ rkF fl v :=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_subset_range.mpr h))

theorem rkF_lt (fl : ℕ → Prop) {u v : ℕ} (h : u < v) (hu : fl u) : rkF fl u < rkF fl v := by
  have := rkF_mono fl (show u + 1 ≤ v by omega)
  rw [rkF_succ, if_pos hu] at this; omega

theorem selF_rk (fl : ℕ → Prop) (v n : ℕ) (hv : v < n) (hf : fl v) : selF fl (rkF fl v) n = v := by
  unfold selF
  rw [Finset.sum_eq_single v]
  · simp [hf]
  · intro b _ hb
    rw [if_neg]
    rintro ⟨hb1, hb2⟩
    rcases Nat.lt_or_gt_of_ne hb with h | h
    · have := rkF_lt fl h hb1; omega
    · have := rkF_lt fl h hf; omega
  · intro h; exact absurd (Finset.mem_range.mpr hv) h

theorem rkF_surj (fl : ℕ → Prop) (n x : ℕ) (hx : x < rkF fl n) : ∃ v, v < n ∧ fl v ∧ rkF fl v = x := by
  induction n with
  | zero => simp [rkF] at hx
  | succ n ih =>
    rw [rkF_succ] at hx
    by_cases h : x < rkF fl n
    · obtain ⟨v, h1, h2, h3⟩ := ih h; exact ⟨v, by omega, h2, h3⟩
    · split_ifs at hx with hf
      · exact ⟨n, by omega, hf, by omega⟩
      · omega

theorem sum_selF (fl : ℕ → Prop) (n : ℕ) (F : ℕ → ℝ) :
    ∑ x ∈ Finset.range (rkF fl n), F (selF fl x n) = ∑ v ∈ (Finset.range n).filter fl, F v := by
  symm
  apply Finset.sum_bij (fun v _ => rkF fl v)
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_range] at hv
    exact Finset.mem_range.mpr (rkF_lt fl hv.1 hv.2)
  · intro a ha b hb e
    simp only [Finset.mem_filter, Finset.mem_range] at ha hb
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have := rkF_lt fl h ha.2; omega
    · have := rkF_lt fl h hb.2; omega
  · intro x hx
    obtain ⟨v, h1, h2, h3⟩ := rkF_surj fl n x (Finset.mem_range.mp hx)
    exact ⟨v, by simp [h1, h2], h3⟩
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_range] at hv
    rw [selF_rk fl v n hv.1 hv.2]

theorem selF_spec (fl : ℕ → Prop) (n x : ℕ) (hx : x < rkF fl n) :
    selF fl x n < n ∧ fl (selF fl x n) := by
  obtain ⟨v, h1, h2, h3⟩ := rkF_surj fl n x hx
  rw [← h3, selF_rk fl v n h1 h2]; exact ⟨h1, h2⟩

theorem selF_succ (fl : ℕ → Prop) (x u : ℕ) :
    selF fl x (u + 1) = selF fl x u + if fl u ∧ rkF fl u = x then u else 0 := by
  unfold selF; rw [Finset.sum_range_succ]

theorem selF_le (fl : ℕ → Prop) (x u : ℕ) : selF fl x u ≤ u * u := by
  induction u with
  | zero => simp [selF]
  | succ u ih =>
    rw [selF_succ]; split_ifs
    · nlinarith
    · nlinarith

theorem rkF_le (fl : ℕ → Prop) (u : ℕ) : rkF fl u ≤ u := by
  unfold rkF; exact (Finset.card_filter_le _ _).trans (by simp)

theorem sel_avg_ge (fl : ℕ → Prop) (n B : ℕ) (F : ℕ → ℝ) (a : ℝ) (hc : 1 ≤ rkF fl n)
    (hB : rkF fl n ≤ 2 ^ B) (hF : ∀ v, v < n → fl v → a ≤ F v) :
    a + (∑ v ∈ (Finset.range n).filter fl, (F v - a)) / (2 * rkF fl n) ≤
      (∑ y ∈ Finset.range (2 ^ B), F (selF fl (y % rkF fl n) n)) / 2 ^ B := by
  set N := rkF fl n with hN
  let G : ℕ → ℝ := fun j => if j < N then F (selF fl j n) - a else 0
  have hG : ∀ j, 0 ≤ G j := by
    intro j; simp only [G]; split_ifs with h
    · have := selF_spec fl n j h; linarith [hF _ this.1 this.2]
    · exact le_rfl
  have h1 := (avg_mod_bounds G hG N (2 ^ B) hc hB).1
  have e1 : ∑ j ∈ Finset.range N, G j = ∑ v ∈ (Finset.range n).filter fl, (F v - a) := by
    rw [← sum_selF fl n (fun v => F v - a)]
    apply Finset.sum_congr rfl; intro j hj; simp [G, Finset.mem_range.mp hj]
  have e2 : (∑ y ∈ Finset.range (2 ^ B), G (y % N)) / (2 ^ B : ℕ) =
      (∑ y ∈ Finset.range (2 ^ B), F (selF fl (y % N) n)) / 2 ^ B - a := by
    have hp : (0 : ℝ) < 2 ^ B := by positivity
    rw [Finset.sum_congr rfl (fun y _ => show G (y % N) = F (selF fl (y % N) n) - a by
      simp [G, Nat.mod_lt y (show 0 < N by omega)])]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    field_simp
  rw [e1, e2] at h1
  linarith

def FLG8 : Ex := .rd (.add (.v 68) (.v 142))
def CNTS : St := SUML 142 141 143 (.v 40) (.asg 143 FLG8)
def FB : St := St.ifEq FLG8 (.c 1)
  (.seq (St.ifEq (.v 147) (.v 140) (.asg 148 (.add (.v 148) (.v 142))) .skip) (.asg 147 (.add (.v 147) (.c 1))))
  .skip
def FIND : St := .seq (.seq (.asg 147 (.c 0)) (.asg 148 (.c 0))) (St.forL 142 (.v 40) FB)
def SEL : PS := .seq (.st CNTS) (.seq (SAMPB 140 144 145 40) (.st (.seq (.asg 140 (.mod (.v 140) (.v 141))) FIND)))

def XS (a : ℕ) : Prop := 140 ≤ a ∧ a ≤ 149

def CSEL (n : ℕ) : ℕ := (2 + forCost n 1 (5 + 4)) + ((2 + forCost n 1 (2 + 6)) +
  (4 + ((2 + 2) + forCost n 1 FB.cost)))

section
variable {W : ℕ} (n A : ℕ) (fl : ℕ → Prop) (σ0 : ℕ → ℤ)

structure SPre : Prop where
  h40 : σ0 40 = n
  h68 : σ0 68 = A
  hA : 400 ≤ A
  hfl : ∀ u, u < n → σ0 (A + u) = if fl u then 1 else 0
  hW : A + n * n + n + 10 < 2 ^ W
  hBW : n + 2 < W

theorem cnts_ht (hP : SPre (W := W) n A fl σ0) :
    SHT W CNTS (· = σ0) (fun σ => Fr XS σ0 σ ∧ σ 141 = rkF fl n) (2 + forCost n 1 (5 + 4)) := by
  have hW := hP.hW
  have hA := hP.hA
  have h := sum_ht (W := W) 142 141 143 (.v 40) (.asg 143 FLG8) XS σ0 n
    (fun u => if fl u then 1 else 0) 5 (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    (by norm_num) (by norm_num) (by simp [Ex.depth])
    (fun σ hf => ⟨by simp [Ex.ok], by simp only [Ex.eval]; rw [hf 40 (by simp [XS]), hP.h40]⟩)
    (by omega)
    (fun j hj => by
      have : (∑ t ∈ Finset.range (j + 1), (if fl t then (1 : ℤ) else 0)).natAbs ≤ j + 1 := by
        have h1 : 0 ≤ ∑ t ∈ Finset.range (j + 1), (if fl t then (1 : ℤ) else 0) :=
          Finset.sum_nonneg (fun t _ => by split_ifs <;> norm_num)
        have h2 : ∑ t ∈ Finset.range (j + 1), (if fl t then (1 : ℤ) else 0) ≤ j + 1 := by
          calc _ ≤ ∑ t ∈ Finset.range (j + 1), (1 : ℤ) := Finset.sum_le_sum (fun t _ => by split_ifs <;> norm_num)
            _ = _ := by simp
        omega
      have : j + 1 ≤ n * n + n := by nlinarith
      omega)
    (fun j hj σ hf hσ => by
      apply SHT.asg (by simp [FLG8, Ex.depth])
      intro σ' e; rw [e]
      have e68 : σ 68 = A := by rw [hf 68 (by simp [XS]), hP.h68]
      have ea : (σ 68 + σ 142).toNat = A + j := by rw [e68, hσ]; omega
      have hv : σ (A + j) = if fl j then 1 else 0 := by
        rw [hf _ (by simp [XS]; omega), hP.hfl j hj]
      refine ⟨by norm_num, ⟨⟨by simp [Ex.ok], by simp [Ex.ok] <;> omega, ?_⟩, ?_⟩, fun a ha => ?_, ?_⟩
      · simp only [Ex.eval, e68, hσ]; omega
      · simp only [Ex.eval, e68, hσ]; omega
      · rw [Function.update_of_ne (fun e => ha ⟨by simp [XS, e], by omega, by omega⟩)]
      · simp only [Function.update_self, FLG8, Ex.eval]; rw [ea, hv])
  refine h.mono (fun _ h => h) (fun σ ⟨h1, h2⟩ => ⟨h1, ?_⟩) le_rfl
  rw [h2]; unfold rkF; rw [Finset.card_filter]; push_cast; rfl

theorem find_ht (hP : SPre (W := W) n A fl σ0) (σ1 : ℕ → ℤ) (hF : Fr XS σ0 σ1) (x : ℕ)
    (hx : σ1 140 = x) (hxn : x ≤ n) :
    SHT W FIND (· = σ1) (fun σ => Fr XS σ0 σ ∧ σ 140 = x ∧ σ 148 = selF fl x n)
      ((2 + 2) + forCost n 1 FB.cost) := by
  have hW := hP.hW
  have hA := hP.hA
  have hW0 : W ≠ 0 := by rintro rfl; norm_num at hW
  let Inv : ℕ → (ℕ → ℤ) → Prop := fun u σ => Fr XS σ0 σ ∧ σ 140 = x ∧ σ 147 = rkF fl u ∧
    σ 148 = selF fl x u
  have hupd : ∀ u σ (z : ℤ), Inv u σ → Inv u (Function.update σ 142 z) := by
    rintro u σ z ⟨h1, h2, h3, h4⟩
    exact ⟨h1.upd 142 z (by simp [XS]), by rw [Function.update_of_ne (by norm_num)]; exact h2,
      by rw [Function.update_of_ne (by norm_num)]; exact h3, by rw [Function.update_of_ne (by norm_num)]; exact h4⟩
  have s0 : SHT W (.seq (.asg 147 (.c 0)) (.asg 148 (.c 0))) (· = σ1) (Inv 0) (2 + 2) := by
    apply SHT.seq (R := fun σ => Fr XS σ0 σ ∧ σ 140 = x ∧ σ 147 = 0)
    · apply SHT.asg (by simp [Ex.depth]); intro σ e; rw [e]
      refine ⟨by norm_num, by simp [Ex.ok], hF.upd 147 _ (by simp [XS]), ?_, by simp [Ex.eval]⟩
      rw [Function.update_of_ne (by norm_num)]; exact hx
    · apply SHT.asg (by simp [Ex.depth]); rintro σ ⟨h1, h2, h3⟩
      refine ⟨by norm_num, by simp [Ex.ok], h1.upd 148 _ (by simp [XS]), ?_, ?_, by simp [Ex.eval, selF]⟩
      · rw [Function.update_of_ne (by norm_num)]; exact h2
      · rw [Function.update_of_ne (by norm_num), h3]; simp [rkF]
  have sl := SHT.forL (W := W) (i := 142) (hi := .v 40) (body := FB) (P := Inv 0) n Inv (Tb := FB.cost)
    (by norm_num) (by simp [Ex.depth]) (by omega) (fun σ h => hupd 0 σ 0 h)
    (fun j σ _ h => ⟨by simp [Ex.ok], by simp only [Ex.eval]; rw [h.1 40 (by simp [XS]), hP.h40]⟩)
    hupd
    (fun u hu => by
      apply SHT.of_forall''
      rintro σ ⟨⟨hf, h140, h147, h148⟩, h142⟩
      have e68 : σ 68 = A := by rw [hf 68 (by simp [XS]), hP.h68]
      have ea : (σ 68 + σ 142).toNat = A + u := by rw [e68, h142]; omega
      have hv : σ (A + u) = if fl u then 1 else 0 := by
        rw [hf _ (by simp [XS]; omega), hP.hfl u hu]
      have hrk := rkF_le fl u
      have hsel := selF_le fl x u
      have hu2 : u * u ≤ n * n := Nat.mul_le_mul hu.le hu.le
      apply SHT.ifEq (by simp [FLG8, Ex.depth]) (by simp [Ex.depth])
        (fun σ' e => by
          rw [e]; refine ⟨⟨⟨by simp [Ex.ok], by simp [Ex.ok] <;> omega, ?_⟩, ?_⟩, by simp [Ex.ok] <;> omega⟩
          · simp only [Ex.eval, e68, h142]; omega
          · simp only [Ex.eval, e68, h142]; omega)
      · apply SHT.of_forall''
        rintro σ' ⟨e, hfl⟩; rw [e] at hfl ⊢
        simp only [FLG8, Ex.eval] at hfl; rw [ea, hv] at hfl
        have hfu : fl u := by by_contra h; simp [h] at hfl
        apply SHT.seq (R := fun σ'' => Fr XS σ0 σ'' ∧ σ'' 140 = x ∧ σ'' 147 = rkF fl u ∧
          σ'' 148 = selF fl x (u + 1) ∧ σ'' 142 = u)
        · apply SHT.ifEq (by simp [Ex.depth]) (by simp [Ex.depth])
            (fun σ'' e => by rw [e]; simp [Ex.ok] <;> omega)
          · apply SHT.asg (by simp [Ex.depth]); rintro σ'' ⟨e, heq⟩; rw [e] at heq ⊢
            simp only [Ex.eval, h147, h140] at heq
            have hrx : rkF fl u = x := by exact_mod_cast heq
            refine ⟨by norm_num, ⟨by simp [Ex.ok] <;> omega, by simp [Ex.ok] <;> omega, ?_⟩,
              hf.upd 148 _ (by simp [XS]), ?_, ?_, ?_, ?_⟩
            · simp only [Ex.eval, h148, h142]; omega
            · rw [Function.update_of_ne (by norm_num)]; exact h140
            · rw [Function.update_of_ne (by norm_num)]; exact h147
            · simp only [Function.update_self, Ex.eval, h148, h142]
              rw [selF_succ, if_pos ⟨hfu, hrx⟩]; push_cast; ring
            · rw [Function.update_of_ne (by norm_num)]; exact h142
          · rintro σ'' ⟨e, heq⟩; rw [e] at heq ⊢
            simp only [Ex.eval, h147, h140] at heq
            have hrx : ¬ (fl u ∧ rkF fl u = x) := fun h => heq (by rw [h.2])
            exact (HT.skip _).post (fun r hr => ⟨σ, ⟨hf, h140, h147, by rw [selF_succ, if_neg hrx, h148]; simp,
              h142⟩, hr⟩)
        · apply SHT.asg (by simp [Ex.depth]); rintro σ3 ⟨g1, g2, g3, g4, g5⟩
          refine ⟨by norm_num, ⟨by simp [Ex.ok] <;> omega, by simp [Ex.ok] <;> omega, ?_⟩,
            ⟨g1.upd 147 _ (by simp [XS]), ?_, ?_, ?_⟩, ?_⟩
          · simp only [Ex.eval, g3]; omega
          · rw [Function.update_of_ne (by norm_num)]; exact g2
          · simp only [Function.update_self, Ex.eval, g3]; rw [rkF_succ, if_pos hfu]; push_cast; ring
          · rw [Function.update_of_ne (by norm_num)]; exact g4
          · rw [Function.update_of_ne (by norm_num)]; exact g5
      · rintro σ' ⟨e, hfl⟩; rw [e] at hfl ⊢
        simp only [FLG8, Ex.eval] at hfl; rw [ea, hv] at hfl
        have hfu : ¬ fl u := by intro h; simp [h] at hfl
        exact (HT.skip _).post (fun r hr => ⟨σ, ⟨⟨hf, h140, by rw [rkF_succ, if_neg hfu, h147]; simp,
          by rw [selF_succ, if_neg (fun h => hfu h.1), h148]; simp⟩, h142⟩, hr⟩))
  refine (SHT.seq s0 sl).mono (fun _ h => h) (fun σ h => ⟨h.1.1, h.1.2.1, h.1.2.2.2⟩) (by simp [Ex.size])

theorem sel_ht (hP : SPre (W := W) n A fl σ0) (hc : 1 ≤ rkF fl n)
    (f : (ℕ → ℤ) → ℝ) (hf : Inv16 f)
    (hfS : ∀ σ σ', (∀ a, (a < 140 ∨ 149 < a ∨ a = 148) → σ a = σ' a) → f σ = f σ') :
    PSHT W SEL (· = σ0) (fun σ => Fr XS σ0 σ ∧ ∃ v, v < n ∧ fl v ∧ σ 148 = v) f
      (fun _ => (∑ y ∈ Finset.range (2 ^ n), f (Function.update σ0 148 (selF fl (y % rkF fl n) n))) / 2 ^ n)
      (0 + (n + 0)) (CSEL n) := by
  have hW := hP.hW
  have hBW := hP.hBW
  have hW0 : W ≠ 0 := by omega
  set N := rkF fl n with hN
  have hNn : N ≤ n := rkF_le fl n
  let f' : (ℕ → ℤ) → ℝ := fun σ => f (Function.update σ0 148 (selF fl ((σ 140).toNat % N) n))
  have hf' : Inv16 f' := fun r r' hA => by simp only [f']; rw [hA 140 (by norm_num)]
  have hf'S : ∀ σ σ', σ 140 = σ' 140 → f' σ = f' σ' := fun σ σ' h => by simp only [f']; rw [h]

  have s3 : PSHT W (.st (.seq (.asg 140 (.mod (.v 140) (.v 141))) FIND))
      (fun σ => ∃ σ1, (Fr XS σ0 σ1 ∧ σ1 141 = N) ∧ (∀ a, a ≠ 140 → a ≠ 144 → a ≠ 145 → σ a = σ1 a) ∧
        0 ≤ σ 140 ∧ σ 140 < 2 ^ n)
      (fun σ => Fr XS σ0 σ ∧ ∃ v, v < n ∧ fl v ∧ σ 148 = v) f f' 0 (4 + ((2 + 2) + forCost n 1 FB.cost)) := by
    apply PSHT.st _ hf hf'
    rintro σ ⟨σ1, ⟨hF1, h141⟩, hfr, hx0, hx1⟩
    have hF : Fr XS σ0 σ := fun a ha => by
      by_cases a1 : a = 140
      · exact absurd ⟨by omega, by omega⟩ (a1 ▸ ha)
      · by_cases a2 : a = 144
        · exact absurd ⟨by omega, by omega⟩ (a2 ▸ ha)
        · by_cases a3 : a = 145
          · exact absurd ⟨by omega, by omega⟩ (a3 ▸ ha)
          · rw [hfr a a1 a2 a3, hF1 a ha]
    have c141 : σ 141 = N := by rw [hfr 141 (by norm_num) (by norm_num) (by norm_num), h141]
    set x := (σ 140).toNat % N with hxd
    have hxN : x < N := Nat.mod_lt _ (by omega)
    have e1 : SHT W (.asg 140 (.mod (.v 140) (.v 141))) (· = σ)
        (· = Function.update σ 140 (x : ℤ)) 4 := by
      apply SHT.asg (by simp [Ex.depth]); intro σ' e; rw [e]
      have hp : (2 : ℤ) ^ n ≤ ((2 ^ W : ℕ) : ℤ) := by
        push_cast; exact pow_le_pow_right₀ (by norm_num) (by omega)
      refine ⟨by norm_num, ⟨by simp [Ex.ok] <;> omega, by simp [Ex.ok] <;> omega, ?_⟩, ?_⟩
      · simp only [Ex.eval, c141]
        have := Int.emod_nonneg (σ 140) (show (N : ℤ) ≠ 0 by omega)
        have := Int.emod_lt_of_pos (σ 140) (show (0 : ℤ) < N by omega)
        omega
      · simp only [Ex.eval, c141, hxd]
        congr 1
        rw [Int.natCast_mod, Int.toNat_of_nonneg hx0]
    have hF2 : Fr XS σ0 (Function.update σ 140 (x : ℤ)) := hF.upd 140 _ (by simp [XS])
    have e2 := find_ht n A fl σ0 hP _ hF2 x (by simp) (by omega)
    refine (SHT.seq e1 (SHT.of_forall'' (fun σ' e => by rw [e]; exact e2))).mono (fun _ h => h) ?_ le_rfl
    rintro σ' ⟨h1, h2, h3⟩
    refine ⟨⟨h1, selF fl x n, (selF_spec fl n x hxN).1, (selF_spec fl n x hxN).2, h3⟩, le_of_eq ?_⟩
    simp only [f']
    rw [← hxd]
    apply hfS
    intro a ha
    by_cases e148 : a = 148
    · subst e148; simp [h3]
    · rw [Function.update_of_ne e148]
      rcases ha with ha | ha | ha
      · exact (h1 a (fun h => by simp [XS] at h; omega)).symm
      · exact (h1 a (fun h => by simp [XS] at h; omega)).symm
      · exact absurd ha e148

  have s2 := samp_ht (W := W) 140 144 145 40 ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩ n hBW
    (fun σ => Fr XS σ0 σ ∧ σ 141 = N)
    (fun σ h => by rw [h.1 40 (by simp [XS]), hP.h40]) f' hf'
    (fun σ z => hf'S _ _ (by rw [Function.update_of_ne (by norm_num)]))
    (fun σ z => hf'S _ _ (by rw [Function.update_of_ne (by norm_num)]))
  have s1 : PSHT W (.st CNTS) (· = σ0) (fun σ => Fr XS σ0 σ ∧ σ 141 = N)
      (fun σ => avgP f' 140 n (Function.update σ 140 0))
      (fun _ => (∑ y ∈ Finset.range (2 ^ n), f (Function.update σ0 148 (selF fl (y % N) n))) / 2 ^ n)
      0 (2 + forCost n 1 (5 + 4)) := by
    apply PSHT.st _ (fun r r' hA => by
        simp only [avgP, f', Function.update_self, Function.update_idem]) (Inv16.const _)
    intro σ1 e
    rw [e]
    refine (cnts_ht n A fl σ0 hP).mono (fun _ h => h) (fun σ h => ⟨h, le_of_eq ?_⟩) le_rfl
    rw [avgP_upd0]
    simp [f']
  refine (PSHT.seq s1 (PSHT.seq s2 s3)).mono (fun _ h => h) (fun _ h => h) hf hf (Inv16.const _)
    (Inv16.const _) (fun _ _ => le_rfl) (fun _ _ => le_rfl) le_rfl (by simp [CSEL])

end

end KColoringFaster.ListBootstrap.BS
end

section
open Classical
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace KColoringFaster.ListBootstrap.BS
open CongruencyTU KColoringFaster.RAM KColoringFaster.ListBootstrap KColoringFaster.ListBootstrap.Enc

theorem asgE {W : ℕ} (i : ℕ) (e : Ex) (σ : ℕ → ℤ) (hd : e.depth ≤ 16) (hi : 16 ≤ i) (hok : e.ok W σ) :
    SHT W (.asg i e) (· = σ) (· = Function.update σ i (e.eval σ)) (e.size + 1) := by
  apply SHT.asg hd; intro σ' e'; rw [e']; exact ⟨hi, hok, rfl⟩

theorem seqE {W : ℕ} {s1 s2 : St} {σ σ1 : ℕ → ℤ} {Q : (ℕ → ℤ) → Prop} {T1 T2 : ℕ}
    (h1 : SHT W s1 (· = σ) (· = σ1) T1) (h2 : SHT W s2 (· = σ1) Q T2) :
    SHT W (.seq s1 s2) (· = σ) Q (T1 + T2) :=
  SHT.seq h1 (SHT.of_forall'' (fun σ' e => by rw [e]; exact h2))

def WFr (e : Ex) : Ex := .rd (.add (.v 67) e)
def ADJ (a b : ℕ) : Ex := .rd (.add (.add (.add (.v 60) (.c 1)) (.mul (.v a) (.v 40))) (.v b))
def SZr (e : Ex) : Ex := .rd (.add (.v 63) e)
def DGr (e : Ex) : Ex := .rd (.add (.v 66) e)

structure CP (I : ListInstance) (inW : ℕ → Prop) (W : ℕ) (σ : ℕ → ℤ) : Prop where
  hB : Base I σ
  hW : WOK I W
  hWF : AH I σ 7 I.n (fun u => if inW u then 1 else 0)

def CPa (I : ListInstance) (a : ℕ) : Prop := BaseA I a ∨ Slot I 7 a

theorem CP.fr {I : ListInstance} {inW : ℕ → Prop} {W : ℕ} {σ0 σ : ℕ → ℤ} (h : CP I inW W σ0)
    {X : ℕ → Prop} (hf : Fr X σ0 σ) (hX : ∀ a, X a → ¬ CPa I a) : CP I inW W σ := by
  have hn := n_lt_zL I
  have hzs : zS I = zL I + 2 := rfl
  refine ⟨h.hB.fr I hf (fun a ha h' => hX a ha (Or.inl h')), h.hW, h.hWF.fr I hf (fun a ha => ?_)⟩
  have := hX a ha; unfold CPa Slot at this; omega

theorem reg_not_CPa (I : ListInstance) (a : ℕ) (h1 : 76 ≤ a) (h2 : a < 400) : ¬ CPa I a := by
  have := zArr_ge I 0; have := zArr_ge I 1; have := zArr_ge I 2; have := zArr_ge I 3
  have := zArr_ge I 4; have := zArr_ge I 5; have := zArr_ge I 7
  unfold CPa BaseA GBa Slot; omega

theorem slot_not_CPa (I : ListInstance) (t : ℕ) (ht : t = 6 ∨ (8 ≤ t ∧ t < 16)) (a : ℕ)
    (h1 : zArr I t ≤ a) (h2 : a < zArr I t + zS I) : ¬ CPa I a := by
  have hzs : zS I = zL I + 2 := rfl
  have := zArr_ge I 0
  have d0 : ∀ t', t' < t → zArr I t' + zS I ≤ zArr I t := fun t' h => zArr_disj I t' t h
  have d7 : t = 6 → zArr I 6 + zS I ≤ zArr I 7 := fun _ => zArr_disj I 6 7 (by norm_num)
  have e1 := d0 1 (by omega); have e2 := d0 2 (by omega); have e3 := d0 3 (by omega)
  have e4 := d0 4 (by omega); have e5 := d0 5 (by omega); have e0 := d0 0 (by omega)
  unfold CPa BaseA GBa Slot
  rcases ht with rfl | ⟨h8, _⟩
  · have := d7 rfl; omega
  · have e7 := d0 7 (by omega); omega

section
variable {I : ListInstance} {inW : ℕ → Prop} {W : ℕ} {σ : ℕ → ℤ}

theorem CP.regs (h : CP I inW W σ) :
    σ 40 = I.n ∧ ∀ t, t < 16 → σ (60 + t) = zArr I t := ⟨h.hB.hR.h40, h.hB.hR.hG.harr⟩

theorem CP.big (h : CP I inW W σ) : ∀ t, t < 16 → 400 ≤ zArr I t ∧ zArr I t + zL I + 2 ≤ zN0 I ∧
    4 * zN0 I + 1000 < 2 ^ W := fun t ht => ⟨zArr_ge I t, zArr_lt I t ht, h.hW⟩

theorem rdA_eval (h : CP I inW W σ) (t : ℕ) (ht : t < 16) (rb : ℕ) (hrb : σ rb = zArr I t) (hrb16 : 16 ≤ rb)
    (ri j : ℕ) (hri : 16 ≤ ri) (hj : σ ri = j) (hjl : j < zL I + 2) :
    (Ex.rd (.add (.v rb) (.v ri))).ok W σ ∧ (Ex.rd (.add (.v rb) (.v ri))).eval σ = σ (zArr I t + j) := by
  obtain ⟨h1, h2, h3⟩ := h.big t ht
  simp only [Ex.ok, Ex.eval, hrb, hj]
  refine ⟨⟨⟨hrb16, hri, by omega⟩, by omega⟩, by congr 1⟩

theorem wf_eval (h : CP I inW W σ) (ri u : ℕ) (hri : 16 ≤ ri) (hj : σ ri = u) (hu : u < I.n) :
    (WFr (.v ri)).ok W σ ∧ (WFr (.v ri)).eval σ = if inW u then 1 else 0 := by
  have hn := n_lt_zL I
  have := rdA_eval h 7 (by norm_num) 67 (h.regs.2 7 (by norm_num)) (by norm_num) ri u hri hj (by omega)
  exact ⟨this.1, by rw [WFr, this.2]; exact h.hWF u hu⟩

theorem sz_eval (h : CP I inW W σ) (ri u : ℕ) (hri : 16 ≤ ri) (hj : σ ri = u) (hu : u < I.n) :
    (SZr (.v ri)).ok W σ ∧ (SZr (.v ri)).eval σ = (szN I u : ℤ) := by
  have hn := n_lt_zL I
  have := rdA_eval h 3 (by norm_num) 63 (h.regs.2 3 (by norm_num)) (by norm_num) ri u hri hj (by omega)
  exact ⟨this.1, by rw [SZr, this.2]; exact h.hB.hR.hSZ u hu⟩

theorem adj_eval (h : CP I inW W σ) (a b u w : ℕ) (ha : 16 ≤ a) (hb : 16 ≤ b) (hau : σ a = u) (hbw : σ b = w)
    (hu : u < I.n) (hw : w < I.n) :
    (ADJ a b).ok W σ ∧ (ADJ a b).eval σ = if adjN I u w then 1 else 0 := by
  obtain ⟨h1, h2, h3⟩ := h.big 0 (by norm_num)
  have e60 := h.regs.2 0 (by norm_num)
  have e40 := h.regs.1
  simp only [Nat.add_zero] at e60
  have hnn := nn_le_zL I
  have huw : u * I.n + w < I.n * I.n := by nlinarith
  have hun : u * I.n ≤ I.n * I.n := by nlinarith
  have hx := h.hB.hR.hG.hx (1 + u * I.n + w) (by omega)
  rw [encList_adj I u w hu hw] at hx
  simp only [ADJ, Ex.ok, Ex.eval, e60, e40, hau, hbw]
  have q : (zArr I 0 : ℤ) + 1 + (u : ℤ) * (I.n : ℤ) + (w : ℤ) = ((zArr I 0 + (1 + u * I.n + w) : ℕ) : ℤ) := by
    push_cast; ring
  have q1 : (zArr I 0 : ℤ) + 1 + (u : ℤ) * (I.n : ℤ) = ((zArr I 0 + 1 + u * I.n : ℕ) : ℤ) := by
    push_cast; ring
  have q2 : (u : ℤ) * (I.n : ℤ) = ((u * I.n : ℕ) : ℤ) := by push_cast; ring
  have q3 : (zArr I 0 : ℤ) + 1 = ((zArr I 0 + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [q, q1, q2, q3, Int.toNat_natCast, hx]
  simp only [Int.natAbs_natCast, Int.natAbs_one]
  refine ⟨⟨⟨⟨⟨by omega, by omega, by omega⟩, ⟨ha, by norm_num, by omega⟩, by omega⟩, hb, by omega⟩, by omega⟩, ?_⟩
  have hiff : adjN I u w ↔ I.G.Adj ⟨u, hu⟩ ⟨w, hw⟩ := ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨hu, hw, h⟩⟩
  by_cases hA : I.G.Adj ⟨u, hu⟩ ⟨w, hw⟩
  · rw [if_pos hA, if_pos (hiff.mpr hA)]
  · rw [if_neg hA, if_neg (fun h' => hA (hiff.mp h'))]

noncomputable def degW (I : ListInstance) (inW : ℕ → Prop) (u : ℕ) : ℕ :=
  ((Finset.range I.n).filter (fun w => adjN I u w ∧ (inW u ↔ inW w))).card

noncomputable def lowW (I : ListInstance) (inW : ℕ → Prop) (Dl : ℕ) : ℕ :=
  ((Finset.range I.n).filter (fun u => degW I inW u ≤ Dl)).card

theorem sum_ind_card' (N : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    ∑ t ∈ Finset.range N, (if p t then (1 : ℤ) else 0) = (((Finset.range N).filter p).card : ℤ) := by
  rw [Finset.card_filter]; push_cast; rfl

theorem sum_ind_abs (N j : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    (∑ t ∈ Finset.range j, (if p t then (1 : ℤ) else 0)).natAbs ≤ j := by
  rw [sum_ind_card']
  have := Finset.card_le_card (Finset.filter_subset p (Finset.range j))
  simp at this; omega

def DGB : St := .asg 153 (.mul (ADJ 150 152) (.sub (.c 1) (.mul (.sub (WFr (.v 150)) (WFr (.v 152)))
  (.sub (WFr (.v 150)) (WFr (.v 152))))))
def DEGP : St := MAPL 150 151 (.v 40) (.v 66) (SUML 152 151 153 (.v 40) DGB)

def XD (a : ℕ) : Prop := 150 ≤ a ∧ a ≤ 153

def CDEGP (n : ℕ) : ℕ := forCost n 1 ((2 + forCost n 1 (DGB.cost + 4)) + (1 + 4))

theorem dgb_ht (h : CP I inW W σ) (u w : ℕ) (hu : u < I.n) (hw : w < I.n) (h150 : σ 150 = u)
    (h152 : σ 152 = w) :
    SHT W DGB (· = σ) (· = Function.update σ 153 (if adjN I u w ∧ (inW u ↔ inW w) then 1 else 0)) DGB.cost := by
  obtain ⟨o1, e1⟩ := adj_eval h 150 152 u w (by norm_num) (by norm_num) h150 h152 hu hw
  obtain ⟨o2, e2⟩ := wf_eval h 150 u (by norm_num) h150 hu
  obtain ⟨o3, e3⟩ := wf_eval h 152 w (by norm_num) h152 hw
  have hW := h.hW; unfold WOK at hW
  have hW0 : W ≠ 0 := by rintro rfl; simp at hW
  have := asgE (W := W) 153 (.mul (ADJ 150 152) (.sub (.c 1) (.mul (.sub (WFr (.v 150)) (WFr (.v 152)))
    (.sub (WFr (.v 150)) (WFr (.v 152)))))) σ (by simp [ADJ, WFr, Ex.depth]) (by norm_num) (by
      simp only [Ex.ok, Ex.eval, e1, e2, e3]
      refine ⟨o1, ⟨by simp; omega, ⟨⟨o2, o3, ?_⟩, ⟨o2, o3, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;>
        split_ifs <;> simp [hW0] <;> omega)
  refine this.mono (fun _ h => h) (fun σ' e => ?_) le_rfl
  rw [e]; congr 1
  simp only [Ex.eval, e1, e2, e3]
  by_cases hA : adjN I u w <;> by_cases ha : inW u <;> by_cases hb : inW w <;> simp [hA, ha, hb]

theorem degp_ht (h : CP I inW W σ) :
    SHT W DEGP (· = σ) (fun σ' => Fr (fun a => XD a ∨ Slot I 6 a) σ σ' ∧
      AH I σ' 6 I.n (fun u => (degW I inW u : ℤ))) (CDEGP I.n) := by
  have hW := h.hW; unfold WOK at hW
  have hn := n_lt_zL I
  have hzs : zS I = zL I + 2 := rfl
  have g6 := zArr_ge I 6
  have l6 := zArr_lt I 6 (by norm_num)
  have hnW : I.n + 2 < 2 ^ W := by omega
  have hm := map_ht (W := W) 150 151 (.v 40) (.v 66) (SUML 152 151 153 (.v 40) DGB) XD σ I.n (zArr I 6)
    (fun u => (degW I inW u : ℤ)) (2 + forCost I.n 1 (DGB.cost + 4)) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (fun a ha => by unfold XD at ha; omega)
    (by simp [Ex.depth]) (by simp [Ex.depth])
    (fun σ' hf => ⟨by simp [Ex.ok], by simp only [Ex.eval]; rw [hf 40 (by simp only [XD]; omega), h.regs.1],
      by simp [Ex.ok], by simp only [Ex.eval]; rw [hf 66 (by simp only [XD]; omega), h.regs.2 6 (by norm_num)]⟩)
    (by omega) (by omega) (by omega)
    (fun u hu σ1 hf h150 => by
      have h1 : CP I inW W σ1 := h.fr hf (fun a ha => by
        rcases ha with ha | ha
        · unfold XD at ha; exact reg_not_CPa I a (by omega) (by omega)
        · exact slot_not_CPa I 6 (Or.inl rfl) a ha.1 (by omega))
      have hs := sum_ht (W := W) 152 151 153 (.v 40) DGB (fun a => XD a ∧ a ≠ 150) σ1 I.n
        (fun w => if adjN I u w ∧ (inW u ↔ inW w) then 1 else 0) DGB.cost (by norm_num) (by norm_num)
        (by norm_num) ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩ ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩
        ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩ (by norm_num) (by norm_num) (by simp [Ex.depth])
        (fun σ2 hf2 => ⟨by simp [Ex.ok], by simp only [Ex.eval]; rw [hf2 40 (by simp only [XD]; omega), h1.regs.1]⟩)
        (by omega) (fun j hj => by have := sum_ind_abs I.n (j + 1) (fun w => adjN I u w ∧ (inW u ↔ inW w)); omega)
        (fun w hw σ2 hf2 h152 => by
          have h2 : CP I inW W σ2 := h1.fr hf2 (fun a ha => by
            unfold XD at ha; exact reg_not_CPa I a (by omega) (by omega))
          have h150' : σ2 150 = u := by rw [hf2 150 (by simp only [XD]; omega), h150]
          refine (dgb_ht h2 u w hu hw h150' h152).mono (fun _ h => h) (fun σ' e => ?_) le_rfl
          rw [e]
          refine ⟨fun a ha => ?_, by simp⟩
          rw [Function.update_of_ne (fun e' => ha (by rw [e']; simp [XD]))])
      refine hs.mono (fun _ h => h) (fun σ' ⟨hf', hv⟩ => ⟨hf', ?_⟩) le_rfl
      rw [hv, sum_ind_card']; rfl)
  refine hm.mono (fun _ h => h) (fun σ' ⟨hf, hv⟩ => ⟨fun a ha => hf a (fun h' => ha (by
    rcases h' with h' | h'
    · exact Or.inl h'
    · exact Or.inr ⟨h'.1, by omega⟩)), fun j hj => hv j hj⟩) le_rfl

end

end KColoringFaster.ListBootstrap.BS
end

section
open Classical
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace KColoringFaster.ListBootstrap.BS
open CongruencyTU KColoringFaster.RAM KColoringFaster.ListBootstrap KColoringFaster.ListBootstrap.Enc

def LOWC (Dl : ℕ) : St := SUML 150 154 155 (.v 40) (ILE 155 (DGr (.v 150)) (.c Dl))
def ELB (k Dl : ℕ) : St := .seq (IEQ 156 (SZr (.v 150)) (.c k)) (.seq (ILE 157 (DGr (.v 150)) (.c Dl))
  (.asg 151 (.mul (.mul (.sub (.c 1) (WFr (.v 150))) (.v 156)) (.sub (.c 1) (.v 157)))))
def ELIGP (k Dl : ℕ) : St := MAPL 150 151 (.v 40) (.v 68) (ELB k Dl)
def AVB : St := .asg 151 (.mul (.sub (.c 1) (WFr (.v 150))) (ADJ 158 150))
def AVP : St := MAPL 150 151 (.v 40) (.v 68) AVB

def XL (a : ℕ) : Prop := 150 ≤ a ∧ a ≤ 157

noncomputable def eligW (I : ListInstance) (inW : ℕ → Prop) (k Dl u : ℕ) : Prop :=
  ¬ inW u ∧ szN I u = k ∧ Dl < degW I inW u

def avW (I : ListInstance) (inW : ℕ → Prop) (c u : ℕ) : Prop := ¬ inW u ∧ adjN I c u

def CLOWC (n Dl : ℕ) : ℕ := 2 + forCost n 1 (cILE (DGr (.v 150)) (.c Dl) + 4)
def CELB (k Dl : ℕ) : ℕ := cIEQ (SZr (.v 150)) (.c k) + (cILE (DGr (.v 150)) (.c Dl) +
  (Ex.size (.mul (.mul (.sub (.c 1) (WFr (.v 150))) (.v 156)) (.sub (.c 1) (.v 157))) + 1))
def CELIGP (n k Dl : ℕ) : ℕ := forCost n 1 (CELB k Dl + (1 + 4))
def CAVP (n : ℕ) : ℕ := forCost n 1 (AVB.cost + (1 + 4))

section
variable {I : ListInstance} {inW : ℕ → Prop} {W : ℕ} {σ : ℕ → ℤ}

theorem dg_eval (h : CP I inW W σ) (hD : AH I σ 6 I.n (fun u => (degW I inW u : ℤ)))
    (ri u : ℕ) (hri : 16 ≤ ri) (hj : σ ri = u) (hu : u < I.n) :
    (DGr (.v ri)).ok W σ ∧ (DGr (.v ri)).eval σ = (degW I inW u : ℤ) := by
  have hn := n_lt_zL I
  have := rdA_eval h 6 (by norm_num) 66 (h.regs.2 6 (by norm_num)) (by norm_num) ri u hri hj (by omega)
  exact ⟨this.1, by rw [DGr, this.2]; exact hD u hu⟩

theorem lowc_ht (h : CP I inW W σ) (hD : AH I σ 6 I.n (fun u => (degW I inW u : ℤ))) (Dl : ℕ)
    (hDl : Dl < 2 ^ W) :
    SHT W (LOWC Dl) (· = σ) (fun σ' => Fr XL σ σ' ∧ σ' 154 = lowW I inW Dl) (CLOWC I.n Dl) := by
  have hW := h.hW; unfold WOK at hW
  have hn := n_lt_zL I
  have hzs : zS I = zL I + 2 := rfl
  have l6 := zArr_lt I 6 (by norm_num)
  have hW0 : W ≠ 0 := by rintro rfl; simp at hW
  have hs := sum_ht (W := W) 150 154 155 (.v 40) (ILE 155 (DGr (.v 150)) (.c Dl)) XL σ I.n
    (fun u => if degW I inW u ≤ Dl then 1 else 0) (cILE (DGr (.v 150)) (.c Dl)) (by norm_num) (by norm_num)
    (by norm_num) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    (by norm_num) (by norm_num) (by simp [Ex.depth])
    (fun σ2 hf2 => ⟨by simp [Ex.ok], by simp only [Ex.eval]; rw [hf2 40 (by simp only [XL]; omega), h.regs.1]⟩)
    (by omega) (fun j hj => by have := sum_ind_abs I.n (j + 1) (fun u => degW I inW u ≤ Dl); omega)
    (fun u hu σ2 hf2 h150 => by
      have hfr : ∀ a, ¬ XL a → ¬ CPa I a ∨ True := fun _ _ => Or.inr trivial
      have h2 : CP I inW W σ2 := h.fr hf2 (fun a ha => by unfold XL at ha; exact reg_not_CPa I a (by omega) (by omega))
      have hD2 : AH I σ2 6 I.n (fun u => (degW I inW u : ℤ)) := hD.fr I hf2 (fun a ha => by
        unfold XL at ha; have := zArr_ge I 6; omega)
      obtain ⟨o1, e1⟩ := dg_eval h2 hD2 150 u (by norm_num) h150 hu
      refine (ile_ht (W := W) 155 (DGr (.v 150)) (.c Dl) (by norm_num) (by simp [DGr, Ex.depth])
        (by simp [Ex.depth]) σ2 ⟨o1, by simp [Ex.ok]; omega⟩ hW0).mono (fun _ h => h) (fun σ' e => ?_) le_rfl
      rw [e]
      refine ⟨fun a ha => ?_, ?_⟩
      · rw [Function.update_of_ne (fun e' => ha (by rw [e']; simp [XL]))]
      · simp only [Function.update_self, e1, Ex.eval]
        by_cases hc : degW I inW u ≤ Dl
        · rw [if_pos (by exact_mod_cast hc), if_pos hc]
        · rw [if_neg (by exact_mod_cast hc), if_neg hc])
  refine hs.mono (fun _ h => h) (fun σ' ⟨hf', hv⟩ => ⟨hf', ?_⟩) le_rfl
  rw [hv, sum_ind_card']; rfl

theorem elb_ht (h : CP I inW W σ) (hD : AH I σ 6 I.n (fun u => (degW I inW u : ℤ))) (k Dl : ℕ)
    (hk : k < 2 ^ W) (hDl : Dl < 2 ^ W) (u : ℕ) (hu : u < I.n) (h150 : σ 150 = u) :
    SHT W (ELB k Dl) (· = σ) (fun σ' => Fr (fun a => XL a ∧ a ≠ 150) σ σ' ∧
      σ' 151 = if eligW I inW k Dl u then 1 else 0) (CELB k Dl) := by
  have hW := h.hW; unfold WOK at hW
  have hW0 : W ≠ 0 := by rintro rfl; simp at hW
  obtain ⟨o1, e1⟩ := sz_eval h 150 u (by norm_num) h150 hu
  obtain ⟨o2, e2⟩ := dg_eval h hD 150 u (by norm_num) h150 hu
  set σ1 := Function.update σ 156 (if (SZr (.v 150)).eval σ = (Ex.c k).eval σ then 1 else 0) with hσ1
  have s1 := ieq_ht (W := W) 156 (SZr (.v 150)) (.c k) (by norm_num) (by simp [SZr, Ex.depth])
    (by simp [Ex.depth]) σ ⟨o1, by simp [Ex.ok]; omega⟩ hW0
  have c1 : ∀ a, a < 156 → σ1 a = σ a := fun a ha => Function.update_of_ne (by omega) _ _
  have hfr1 : Fr (fun a => a = 156) σ σ1 := fun a ha => Function.update_of_ne ha _ _
  have h1 : CP I inW W σ1 := h.fr hfr1 (fun a ha => by subst ha; exact reg_not_CPa I _ (by norm_num) (by norm_num))
  have hD1 : AH I σ1 6 I.n (fun u => (degW I inW u : ℤ)) := hD.fr I hfr1 (fun a ha => by
    subst ha; have := zArr_ge I 6; omega)
  obtain ⟨o2', e2'⟩ := dg_eval h1 hD1 150 u (by norm_num) (by rw [c1 150 (by norm_num), h150]) hu
  set σ2 := Function.update σ1 157 (if (DGr (.v 150)).eval σ1 ≤ (Ex.c Dl).eval σ1 then 1 else 0) with hσ2
  have s2 := ile_ht (W := W) 157 (DGr (.v 150)) (.c Dl) (by norm_num) (by simp [DGr, Ex.depth])
    (by simp [Ex.depth]) σ1 ⟨o2', by simp [Ex.ok]; omega⟩ hW0
  have hfr2 : Fr (fun a => a = 157) σ1 σ2 := fun a ha => Function.update_of_ne ha _ _
  have h2 : CP I inW W σ2 := h1.fr hfr2 (fun a ha => by subst ha; exact reg_not_CPa I _ (by norm_num) (by norm_num))
  have c150 : σ2 150 = u := by rw [hfr2 150 (by norm_num), c1 150 (by norm_num), h150]
  obtain ⟨o3, e3⟩ := wf_eval h2 150 u (by norm_num) c150 hu
  have v156 : σ2 156 = if szN I u = k then 1 else 0 := by
    rw [hσ2, Function.update_of_ne (by norm_num), hσ1, Function.update_self, e1]
    simp only [Ex.eval, Nat.cast_inj]
  have v157 : σ2 157 = if degW I inW u ≤ Dl then 1 else 0 := by
    rw [hσ2, Function.update_self, e2']
    simp only [Ex.eval, Nat.cast_le]
  have s3 := asgE (W := W) 151 (.mul (.mul (.sub (.c 1) (WFr (.v 150))) (.v 156)) (.sub (.c 1) (.v 157))) σ2
    (by simp [WFr, Ex.depth]) (by norm_num) (by
      simp only [Ex.ok, Ex.eval, e3, v156, v157]
      refine ⟨⟨⟨by simp; omega, o3, ?_⟩, by norm_num, ?_⟩, ⟨by simp; omega, by norm_num, ?_⟩, ?_⟩ <;>
        split_ifs <;> simp [hW0] <;> omega)
  refine (seqE s1 (seqE s2 s3)).mono (fun _ h => h) (fun σ' e => ⟨fun a ha => ?_, ?_⟩) le_rfl
  · rw [e, Function.update_of_ne (fun e' => ha (by rw [e']; simp [XL])), hfr2 a (fun e' => ha (by rw [e']; simp [XL])),
      hfr1 a (fun e' => ha (by rw [e']; simp [XL]))]
  · rw [e, Function.update_self]
    simp only [Ex.eval, e3, v156, v157, eligW]
    by_cases a1 : inW u <;> by_cases a2 : szN I u = k <;> by_cases a3 : degW I inW u ≤ Dl <;>
      simp [a1, a2, a3] <;> omega

theorem eligp_ht (h : CP I inW W σ) (hD : AH I σ 6 I.n (fun u => (degW I inW u : ℤ))) (k Dl : ℕ)
    (hk : k < 2 ^ W) (hDl : Dl < 2 ^ W) :
    SHT W (ELIGP k Dl) (· = σ) (fun σ' => Fr (fun a => XL a ∨ Slot I 8 a) σ σ' ∧
      AH I σ' 8 I.n (fun u => if eligW I inW k Dl u then 1 else 0)) (CELIGP I.n k Dl) := by
  have hW := h.hW; unfold WOK at hW
  have hn := n_lt_zL I
  have hzs : zS I = zL I + 2 := rfl
  have g8 := zArr_ge I 8
  have l8 := zArr_lt I 8 (by norm_num)
  have hm := map_ht (W := W) 150 151 (.v 40) (.v 68) (ELB k Dl) XL σ I.n (zArr I 8)
    (fun u => if eligW I inW k Dl u then 1 else 0) (CELB k Dl) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (fun a ha => by unfold XL at ha; omega)
    (by simp [Ex.depth]) (by simp [Ex.depth])
    (fun σ' hf => ⟨by simp [Ex.ok], by simp only [Ex.eval]; rw [hf 40 (by simp only [XL]; omega), h.regs.1],
      by simp [Ex.ok], by simp only [Ex.eval]; rw [hf 68 (by simp only [XL]; omega), h.regs.2 8 (by norm_num)]⟩)
    (by omega) (by omega) (by omega)
    (fun u hu σ1 hf h150 => by
      have h1 : CP I inW W σ1 := h.fr hf (fun a ha => by
        rcases ha with ha | ha
        · unfold XL at ha; exact reg_not_CPa I a (by omega) (by omega)
        · exact slot_not_CPa I 8 (Or.inr ⟨le_rfl, by norm_num⟩) a ha.1 (by omega))
      have hD1 : AH I σ1 6 I.n (fun u => (degW I inW u : ℤ)) := hD.fr I hf (fun a ha => by
        have := zArr_disj I 6 8 (by norm_num); have := zArr_ge I 6
        rcases ha with ha | ha
        · unfold XL at ha; omega
        · omega)
      exact elb_ht h1 hD1 k Dl hk hDl u hu h150)
  refine hm.mono (fun _ h => h) (fun σ' ⟨hf, hv⟩ => ⟨fun a ha => hf a (fun h' => ha (by
    rcases h' with h' | h'
    · exact Or.inl h'
    · exact Or.inr ⟨h'.1, by omega⟩)), fun j hj => hv j hj⟩) le_rfl

theorem avp_ht (h : CP I inW W σ) (c : ℕ) (hc : c < I.n) (h158 : σ 158 = c) :
    SHT W AVP (· = σ) (fun σ' => Fr (fun a => XL a ∨ Slot I 8 a) σ σ' ∧
      AH I σ' 8 I.n (fun u => if avW I inW c u then 1 else 0)) (CAVP I.n) := by
  have hW := h.hW; unfold WOK at hW
  have hW0 : W ≠ 0 := by rintro rfl; simp at hW
  have hn := n_lt_zL I
  have hzs : zS I = zL I + 2 := rfl
  have g8 := zArr_ge I 8
  have l8 := zArr_lt I 8 (by norm_num)
  have hm := map_ht (W := W) 150 151 (.v 40) (.v 68) AVB XL σ I.n (zArr I 8)
    (fun u => if avW I inW c u then 1 else 0) AVB.cost (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (fun a ha => by unfold XL at ha; omega)
    (by simp [Ex.depth]) (by simp [Ex.depth])
    (fun σ' hf => ⟨by simp [Ex.ok], by simp only [Ex.eval]; rw [hf 40 (by simp only [XL]; omega), h.regs.1],
      by simp [Ex.ok], by simp only [Ex.eval]; rw [hf 68 (by simp only [XL]; omega), h.regs.2 8 (by norm_num)]⟩)
    (by omega) (by omega) (by omega)
    (fun u hu σ1 hf h150 => by
      have h1 : CP I inW W σ1 := h.fr hf (fun a ha => by
        rcases ha with ha | ha
        · unfold XL at ha; exact reg_not_CPa I a (by omega) (by omega)
        · exact slot_not_CPa I 8 (Or.inr ⟨le_rfl, by norm_num⟩) a ha.1 (by omega))
      have c158 : σ1 158 = c := by rw [hf 158 (by simp only [XL]; omega), h158]
      obtain ⟨o1, e1⟩ := wf_eval h1 150 u (by norm_num) h150 hu
      obtain ⟨o2, e2⟩ := adj_eval h1 158 150 c u (by norm_num) (by norm_num) c158 h150 hc hu
      refine (asgE (W := W) 151 (.mul (.sub (.c 1) (WFr (.v 150))) (ADJ 158 150)) σ1 (by simp [WFr, ADJ, Ex.depth])
        (by norm_num) (by
          simp only [Ex.ok, Ex.eval, e1, e2]
          refine ⟨⟨by simp; omega, o1, ?_⟩, o2, ?_⟩ <;> split_ifs <;> simp [hW0] <;> omega)).mono
        (fun _ h => h) (fun σ' e => ⟨fun a ha => ?_, ?_⟩) le_rfl
      · rw [e, Function.update_of_ne (fun e' => ha (by rw [e']; simp [XL]))]
      · rw [e, Function.update_self]
        simp only [Ex.eval, e1, e2, avW]
        by_cases a1 : inW u <;> by_cases a2 : adjN I c u <;> simp [a1, a2])
  refine hm.mono (fun _ h => h) (fun σ' ⟨hf, hv⟩ => ⟨fun a ha => hf a (fun h' => ha (by
    rcases h' with h' | h'
    · exact Or.inl h'
    · exact Or.inr ⟨h'.1, by omega⟩)), fun j hj => hv j hj⟩) le_rfl

end

end KColoringFaster.ListBootstrap.BS
end

section
open Classical
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace KColoringFaster.ListBootstrap.BS
open CongruencyTU KColoringFaster.RAM KColoringFaster.ListBootstrap.Enc

theorem xtn (x y : ℕ) : ((x : ℤ) + (y : ℤ)).toNat = x + y := by omega
theorem xtn1 (x y : ℕ) : ((x : ℤ) + 1 + (y : ℤ)).toNat = x + 1 + y := by omega
theorem xtn11 (x y z : ℕ) : ((x : ℤ) + (y : ℤ) + 1 + (z : ℤ)).toNat = x + y + 1 + z := by omega
theorem xtnA (x y z : ℕ) : ((x : ℤ) + 1 + ((y : ℤ) + 1 + (z : ℤ))).toNat = x + 1 + (y + 1 + z) := by omega
theorem xtn0 (x : ℕ) : ((x : ℤ)).toNat = x := by omega

theorem xoffN_le_len (J : ListInstance) (u : ℕ) (hu : u ≤ J.n) : offN J u ≤ (encList J).length := by
  rw [encList_length]
  unfold offN
  have : ∑ w ∈ Finset.range u, (1 + szN J w) ≤ ∑ w ∈ Finset.range J.n, (1 + szN J w) :=
    Finset.sum_le_sum_of_subset (Finset.range_mono hu)
  omega

theorem xoffN_succ_le_len (J : ListInstance) (u : ℕ) (hu : u < J.n) :
    offN J u + 1 + szN J u ≤ (encList J).length := by
  rw [← offN_succ]; exact xoffN_le_len J (u + 1) hu

theorem xnn_le_len (J : ListInstance) : 1 + J.n * J.n ≤ (encList J).length := by
  rw [encList_length, offN]; omega

theorem xforCost_mono_N {N N' S T : ℕ} (h : N ≤ N') : forCost N S T ≤ forCost N' S T := by
  unfold forCost; have := Nat.mul_le_mul_right (T + 4 + (1 + (S + 2)) + 2) h; omega

theorem encList_getD_zero (J : ListInstance) : (encList J).getD 0 0 = J.n := by
  rw [encList_eq]; rfl

def MemOK (I : ListInstance) (y : List ℤ) (v : ℕ) : Prop :=
  ∃ i, i < szN I v ∧ (colN I v i : ℤ) = y.getD v 0

def EdgeOK (I : ListInstance) (y : List ℤ) (u w : ℕ) : Prop :=
  adjN I u w → y.getD u 0 ≠ y.getD w 0

def VOK (I : ListInstance) (y : List ℤ) : Prop :=
  y.length = I.n ∧ (∀ v, v < I.n → MemOK I y v) ∧ ∀ u, u < I.n → ∀ w, w < I.n → EdgeOK I y u w

theorem mem_LN_iff (I : ListInstance) (v c : ℕ) :
    c ∈ LN I v ↔ ∃ i, i < szN I v ∧ colN I v i = c := by
  rw [← Finset.mem_sort (· ≤ ·), List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, e⟩
    refine ⟨i, by rwa [Finset.length_sort] at hi, ?_⟩
    rw [colN, List.getD_eq_getElem _ _ hi, e]
  · rintro ⟨i, hi, e⟩
    have hi' : i < ((LN I v).sort (· ≤ ·)).length := by rwa [Finset.length_sort]
    refine ⟨i, hi', ?_⟩
    rw [← e, colN, List.getD_eq_getElem _ _ hi']

theorem LN_of_lt (I : ListInstance) (v : ℕ) (hv : v < I.n) : LN I v = I.L ⟨v, hv⟩ := by
  simp [LN, hv]

theorem encColoring_getD {n : ℕ} (c : Fin n → ℕ) (v : ℕ) (hv : v < n) :
    (encColoring c).getD v 0 = c ⟨v, hv⟩ := by
  rw [encColoring, List.getD_eq_getElem _ _ (by simp; exact hv)]
  simp

theorem VOK_iff (I : ListInstance) (y : List ℤ) : VOK I y ↔ IsColoringOutput I y := by
  constructor
  · rintro ⟨hl, hm, he⟩
    have hnn : ∀ v, v < I.n → 0 ≤ y.getD v 0 := by
      intro v hv; obtain ⟨i, _, e⟩ := hm v hv; rw [← e]; positivity
    refine ⟨fun v => (y.getD v.val 0).toNat, ⟨fun v => ?_, fun u w huw => ?_⟩, ?_⟩
    · obtain ⟨i, hi, e⟩ := hm v.val v.isLt
      rw [← LN_of_lt I v.val v.isLt, mem_LN_iff]
      refine ⟨i, hi, ?_⟩
      show colN I v.val i = (y.getD v.val 0).toNat
      rw [← e]; simp
    · intro h
      have := he u.val u.isLt w.val w.isLt ⟨u.isLt, w.isLt, huw⟩
      apply this
      have h1 := hnn u.val u.isLt; have h2 := hnn w.val w.isLt
      have : ((y.getD u.val 0).toNat : ℤ) = ((y.getD w.val 0).toNat : ℤ) := by
        exact_mod_cast h
      rwa [Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h2] at this
    · apply List.ext_getElem (by simp [encColoring, hl])
      intro v h1 h2
      rw [hl] at h1
      have := encColoring_getD (fun v : Fin I.n => (y.getD v.val 0).toNat) v h1
      rw [List.getD_eq_getElem _ _ h2] at this
      rw [this, ← List.getD_eq_getElem _ 0 (by omega)]
      simp only
      rw [Int.toNat_of_nonneg (hnn v h1)]
  · rintro ⟨c, ⟨hmem, hadj⟩, rfl⟩
    refine ⟨by simp [encColoring], fun v hv => ?_, fun u hu w hw h => ?_⟩
    · have := hmem ⟨v, hv⟩
      rw [← LN_of_lt I v hv, mem_LN_iff] at this
      obtain ⟨i, hi, e⟩ := this
      exact ⟨i, hi, by rw [encColoring_getD c v hv, e]⟩
    · obtain ⟨hu', hw', ha⟩ := h
      rw [encColoring_getD c u hu, encColoring_getD c w hw]
      exact_mod_cast hadj _ _ ha

def MB : St := St.ifEq (.rd (.add (.add (.v 105) (.c 1)) (.v 107)))
  (.rd (.add (.add (.v 102) (.c 1)) (.v 106))) (.asg 109 (.c 1)) .skip
def MCHK : St := St.ifEq (.v 109) (.c 0) (.asg 100 (.c 0)) .skip
def MEMB : St := .seq (.asg 108 (.rd (.v 105))) (.seq (.asg 109 (.c 0))
  (.seq (St.forL 107 (.v 108) MB) (.seq MCHK (.asg 105 (.add (.add (.v 105) (.c 1)) (.v 108))))))
def ADJE : Ex := .rd (.add (.add (.add (.v 101) (.c 1)) (.mul (.v 106) (.v 104))) (.v 107))
def EDGEB : St := St.ifEq ADJE (.c 1)
  (St.ifEq (.rd (.add (.add (.v 102) (.c 1)) (.v 106))) (.rd (.add (.add (.v 102) (.c 1)) (.v 107)))
    (.asg 100 (.c 0)) .skip) .skip
def VBODY : St := .seq (.asg 105 (.add (.add (.v 101) (.c 1)) (.mul (.v 104) (.v 104))))
  (.seq (St.forL 106 (.v 104) MEMB) (St.forL 106 (.v 104) (St.forL 107 (.v 104) EDGEB)))
def VERIFY : St := .seq (.asg 100 (.c 1)) (.seq (.asg 103 (.rd (.v 102))) (.seq (.asg 104 (.rd (.v 101)))
  (St.ifEq (.v 103) (.v 104) VBODY (.asg 100 (.c 0)))))

noncomputable def bit (p : Prop) : ℤ := if p then 1 else 0

structure VPre (I : ListInstance) (y : List ℤ) (src yb W : ℕ) (σ0 : ℕ → ℤ) : Prop where
  h101 : σ0 101 = src
  h102 : σ0 102 = yb
  hsrc : ∀ j, j < (encList I).length → σ0 (src + j) = (encList I).getD j 0
  hyl : y.length = (σ0 yb).toNat
  hy : ∀ j, j < y.length → σ0 (yb + 1 + j) = y.getD j 0
  hs : 110 ≤ src
  hyb : 110 ≤ yb
  hW : src + (encList I).length + yb + y.length + 100 < 2 ^ W

def VF (σ0 σ : ℕ → ℤ) : Prop := ∀ a, a ≠ 100 → (a < 103 ∨ 109 < a) → σ a = σ0 a

theorem VF_upd {σ0 σ : ℕ → ℤ} (h : VF σ0 σ) (a : ℕ) (z : ℤ) (h1 : a = 100 ∨ (103 ≤ a ∧ a ≤ 109)) :
    VF σ0 (Function.update σ a z) := fun b hb hb' => by
  rw [Function.update_of_ne (by omega)]; exact h b hb hb'

section
variable {I : ListInstance} {y : List ℤ} {src yb W : ℕ} {σ0 : ℕ → ℤ}

theorem VF_src (hP : VPre I y src yb W σ0) {σ : ℕ → ℤ} (h : VF σ0 σ) (j : ℕ)
    (hj : j < (encList I).length) : σ (src + j) = (encList I).getD j 0 := by
  have := hP.hs; rw [h _ (by omega) (by omega)]; exact hP.hsrc j hj

theorem VF_y (hP : VPre I y src yb W σ0) {σ : ℕ → ℤ} (h : VF σ0 σ) (j : ℕ)
    (hj : j < y.length) : σ (yb + 1 + j) = y.getD j 0 := by
  have := hP.hyb; rw [h _ (by omega) (by omega)]; exact hP.hy j hj

theorem VF_regs (hP : VPre I y src yb W σ0) {σ : ℕ → ℤ} (h : VF σ0 σ) :
    σ 101 = src ∧ σ 102 = yb :=
  ⟨(h 101 (by norm_num) (by norm_num)).trans hP.h101, (h 102 (by norm_num) (by norm_num)).trans hP.h102⟩

theorem bit_and_false {p q : Prop} (hq : ¬ q) : (0 : ℤ) = bit (p ∧ q) := by simp [bit, hq]
theorem bit_and_true {p q : Prop} (hq : q) : bit p = bit (p ∧ q) := by simp [bit, hq]

def MI (I : ListInstance) (y : List ℤ) (src : ℕ) (σ0 : ℕ → ℤ) (u : ℕ) (σ : ℕ → ℤ) : Prop :=
  VF σ0 σ ∧ σ 103 = y.length ∧ σ 104 = I.n ∧ σ 105 = src + offN I u ∧
    σ 100 = bit (∀ v, v < u → MemOK I y v)

def MJ (I : ListInstance) (y : List ℤ) (src : ℕ) (σ0 : ℕ → ℤ) (u i : ℕ) (σ : ℕ → ℤ) : Prop :=
  MI I y src σ0 u σ ∧ σ 106 = u ∧ σ 108 = szN I u ∧
    σ 109 = bit (∃ i', i' < i ∧ (colN I u i' : ℤ) = y.getD u 0)

theorem mb_ht (hP : VPre I y src yb W σ0) (hl : y.length = I.n) (u i : ℕ) (hu : u < I.n)
    (hi : i < szN I u) :
    SHT W MB (fun σ => MJ I y src σ0 u i σ ∧ σ 107 = i)
      (fun σ => MJ I y src σ0 u (i + 1) σ ∧ σ 107 = i) MB.cost := by
  have hW := hP.hW; have hs := hP.hs; have hyb := hP.hyb
  have hl1 := xoffN_succ_le_len I u hu
  have hW0 : W ≠ 0 := by rintro rfl; norm_num at hW
  have key : ∀ σ, MJ I y src σ0 u i σ → σ 107 = i →
      (Ex.eval σ (.rd (.add (.add (.v 105) (.c 1)) (.v 107))) = (colN I u i : ℤ)) ∧
      (Ex.eval σ (.rd (.add (.add (.v 102) (.c 1)) (.v 106))) = y.getD u 0) ∧
      Ex.ok W σ (.rd (.add (.add (.v 105) (.c 1)) (.v 107))) ∧
      Ex.ok W σ (.rd (.add (.add (.v 102) (.c 1)) (.v 106))) := by
    rintro σ ⟨⟨hF, h103, h104, h105, h100⟩, h106, h108, h109⟩ h107
    obtain ⟨c101, c102⟩ := VF_regs hP hF
    simp only [Ex.ok, Ex.eval, h105, h107, c102, h106]
    have e1 : ((src : ℤ) + (offN I u : ℕ) + 1 + (i : ℤ)).toNat = src + (offN I u + 1 + i) := by omega
    have e2 : ((yb : ℤ) + 1 + (u : ℤ)).toNat = yb + 1 + u := by omega
    push_cast
    rw [e1, e2, VF_src hP hF _ (by omega), encList_col I u i hu hi, VF_y hP hF _ (by omega)]
    refine ⟨?_, ?_, by and_intros <;> (first | (norm_num; done) | omega | (norm_num; omega) | (simp; omega)),
      by and_intros <;> (first | (norm_num; done) | omega | (norm_num; omega) | (simp; omega))⟩
    all_goals rfl
  apply SHT.ifEq (by simp [Ex.depth]) (by simp [Ex.depth])
    (fun σ ⟨h, h107⟩ => ⟨(key σ h h107).2.2.1, (key σ h h107).2.2.2⟩)
  · apply SHT.asg (by simp [Ex.depth])
    rintro σ ⟨⟨⟨⟨hF, h103, h104, h105, h100⟩, h106, h108, h109⟩, h107⟩, e⟩
    obtain ⟨k1, k2, _, _⟩ := key σ ⟨⟨hF, h103, h104, h105, h100⟩, h106, h108, h109⟩ h107
    rw [k1, k2] at e
    refine ⟨by norm_num, by simp only [Ex.ok, Int.natAbs_one]; omega,
      ⟨⟨VF_upd hF _ _ (by norm_num), ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ?_⟩
    · rw [Function.update_of_ne (by norm_num)]; exact h103
    · rw [Function.update_of_ne (by norm_num)]; exact h104
    · rw [Function.update_of_ne (by norm_num)]; exact h105
    · rw [Function.update_of_ne (by norm_num)]; exact h100
    · rw [Function.update_of_ne (by norm_num)]; exact h106
    · rw [Function.update_of_ne (by norm_num)]; exact h108
    · rw [Function.update_self]; simp only [Ex.eval, bit]
      rw [if_pos ⟨i, by omega, e⟩]
    · rw [Function.update_of_ne (by norm_num)]; exact h107
  · rintro σ ⟨⟨⟨⟨hF, h103, h104, h105, h100⟩, h106, h108, h109⟩, h107⟩, e⟩
    obtain ⟨k1, k2, _, _⟩ := key σ ⟨⟨hF, h103, h104, h105, h100⟩, h106, h108, h109⟩ h107
    rw [k1, k2] at e
    have eq : (∃ i', i' < i + 1 ∧ (colN I u i' : ℤ) = y.getD u 0) ↔
        (∃ i', i' < i ∧ (colN I u i' : ℤ) = y.getD u 0) := by
      constructor
      · rintro ⟨i', h1, h2⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp h1 with h | h
        · exact ⟨i', h, h2⟩
        · subst h; exact absurd h2 e
      · rintro ⟨i', h1, h2⟩; exact ⟨i', by omega, h2⟩
    exact (HT.skip _).post (fun r hr => ⟨σ, ⟨⟨⟨hF, h103, h104, h105, h100⟩, h106, h108,
      by rw [h109, bit, bit, eq]⟩, h107⟩, hr⟩)

def CMEMB (L : ℕ) : ℕ := 3 + 2 + forCost L 1 MB.cost + MCHK.cost + 6

theorem memb_ht (hP : VPre I y src yb W σ0) (hl : y.length = I.n) (u : ℕ) (hu : u < I.n) :
    SHT W MEMB (fun σ => MI I y src σ0 u σ ∧ σ 106 = u)
      (fun σ => MI I y src σ0 (u + 1) σ ∧ σ 106 = u) (CMEMB (encList I).length) := by
  have hW := hP.hW; have hs := hP.hs; have hyb := hP.hyb
  have hl1 := xoffN_succ_le_len I u hu
  have hW0 : W ≠ 0 := by rintro rfl; norm_num at hW
  have m1 : SHT W (.asg 108 (.rd (.v 105))) (fun σ => MI I y src σ0 u σ ∧ σ 106 = u)
      (fun σ => MI I y src σ0 u σ ∧ σ 106 = u ∧ σ 108 = szN I u) 3 := by
    apply SHT.asg (by simp [Ex.depth])
    rintro σ ⟨⟨hF, h103, h104, h105, h100⟩, h106⟩
    have ev : σ (src + offN I u) = szN I u := by
      rw [VF_src hP hF _ (by omega)]; exact encList_size I u hu
    simp only [Ex.ok, Ex.eval, h105]
    push_cast
    rw [xtn, ev]
    refine ⟨by norm_num, ⟨by norm_num, by omega⟩, ⟨VF_upd hF _ _ (by norm_num), ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    all_goals first
      | (rw [Function.update_self])
      | (rw [Function.update_of_ne (by norm_num)]; assumption)
  have m2 : SHT W (.asg 109 (.c 0)) (fun σ => MI I y src σ0 u σ ∧ σ 106 = u ∧ σ 108 = szN I u)
      (MJ I y src σ0 u 0) 2 := by
    apply SHT.asg (by simp [Ex.depth])
    rintro σ ⟨⟨hF, h103, h104, h105, h100⟩, h106, h108⟩
    refine ⟨by norm_num, by simp [Ex.ok], ⟨VF_upd hF _ _ (by norm_num), ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    all_goals first
      | (rw [Function.update_self]; simp [Ex.eval, bit])
      | (rw [Function.update_of_ne (by norm_num)]; assumption)
  have MJ_upd : ∀ i σ (z : ℤ), MJ I y src σ0 u i σ → MJ I y src σ0 u i (Function.update σ 107 z) := by
    rintro i σ z ⟨⟨hF, h103, h104, h105, h100⟩, h106, h108, h109⟩
    refine ⟨⟨VF_upd hF _ _ (by norm_num), ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    all_goals (rw [Function.update_of_ne (by norm_num)]; assumption)
  have m3 := SHT.forL (W := W) (i := 107) (hi := .v 108) (body := MB)
    (P := MJ I y src σ0 u 0) (szN I u) (fun i σ => MJ I y src σ0 u i σ)
    (by norm_num) (by simp [Ex.depth]) (by omega)
    (fun σ h => MJ_upd 0 σ 0 h)
    (fun j σ _ h => ⟨by simp [Ex.ok], by simp [Ex.eval, h.2.2.1]⟩)
    (fun j σ z h => MJ_upd j σ z h)
    (fun j hj => mb_ht hP hl u j hu hj)
  have m4 : SHT W MCHK (fun σ => MJ I y src σ0 u (szN I u) σ ∧ σ 107 = (szN I u : ℕ))
      (fun σ => VF σ0 σ ∧ σ 103 = y.length ∧ σ 104 = I.n ∧ σ 105 = src + offN I u ∧
        σ 100 = bit (∀ v, v < u + 1 → MemOK I y v) ∧ σ 106 = u ∧ σ 108 = szN I u) MCHK.cost := by
    have eqv : (∀ v, v < u + 1 → MemOK I y v) ↔ (∀ v, v < u → MemOK I y v) ∧ MemOK I y u := by
      constructor
      · intro h; exact ⟨fun v hv => h v (by omega), h u (by omega)⟩
      · rintro ⟨h1, h2⟩ v hv
        rcases Nat.lt_succ_iff_lt_or_eq.mp hv with h | h
        · exact h1 v h
        · subst h; exact h2
    apply SHT.ifEq (by simp [Ex.depth]) (by simp [Ex.depth]) (fun σ _ => ⟨by simp [Ex.ok], by simp [Ex.ok]⟩)
    · apply SHT.asg (by simp [Ex.depth])
      rintro σ ⟨⟨⟨⟨hF, h103, h104, h105, h100⟩, h106, h108, h109⟩, h107⟩, e⟩
      have hn : ¬ MemOK I y u := by
        rintro ⟨i, hi, he⟩
        simp only [Ex.eval, h109, bit] at e
        rw [if_pos ⟨i, hi, he⟩] at e; norm_num at e
      refine ⟨by norm_num, by simp [Ex.ok], VF_upd hF _ _ (by norm_num), ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals first
        | (rw [Function.update_self]; simp only [Ex.eval]; rw [eqv]; exact bit_and_false hn)
        | (rw [Function.update_of_ne (by norm_num)]; assumption)
    · rintro σ ⟨⟨⟨⟨hF, h103, h104, h105, h100⟩, h106, h108, h109⟩, h107⟩, e⟩
      have hm : MemOK I y u := by
        by_contra hn
        simp only [Ex.eval, h109, bit] at e
        rw [if_neg (fun ⟨i, hi, he⟩ => hn ⟨i, hi, he⟩)] at e; exact e rfl
      exact (HT.skip _).post (fun r hr => ⟨σ, ⟨hF, h103, h104, h105,
        by rw [h100, eqv]; exact bit_and_true hm, h106, h108⟩, hr⟩)
  have m5 : SHT W (.asg 105 (.add (.add (.v 105) (.c 1)) (.v 108)))
      (fun σ => VF σ0 σ ∧ σ 103 = y.length ∧ σ 104 = I.n ∧ σ 105 = src + offN I u ∧
        σ 100 = bit (∀ v, v < u + 1 → MemOK I y v) ∧ σ 106 = u ∧ σ 108 = szN I u)
      (fun σ => MI I y src σ0 (u + 1) σ ∧ σ 106 = u) 6 := by
    apply SHT.asg (by simp [Ex.depth])
    rintro σ ⟨hF, h103, h104, h105, h100, h106, h108⟩
    simp only [Ex.ok, Ex.eval, h105, h108]
    refine ⟨by norm_num, ⟨⟨by norm_num, by simp only [Int.natAbs_one]; omega, by omega⟩, by norm_num, by omega⟩,
      ⟨VF_upd hF _ _ (by norm_num), ?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [Function.update_of_ne (by norm_num)]; exact h103
    · rw [Function.update_of_ne (by norm_num)]; exact h104
    · rw [Function.update_self, offN_succ]; push_cast; ring
    · rw [Function.update_of_ne (by norm_num)]; exact h100
    · rw [Function.update_of_ne (by norm_num)]; exact h106
  refine (SHT.seq m1 (SHT.seq m2 (SHT.seq m3 (SHT.seq m4 m5)))).cost_le ?_
  unfold CMEMB
  have := xforCost_mono_N (S := 1) (T := MB.cost) (show szN I u ≤ (encList I).length by omega)
  simp only [Ex.size] at this ⊢
  omega

def EP (I : ListInstance) (y : List ℤ) (u w : ℕ) : Prop :=
  ∀ u' w', u' < I.n → w' < I.n → (u' < u ∨ (u' = u ∧ w' < w)) → EdgeOK I y u' w'

theorem EP_succ (u w : ℕ) (hu : u < I.n) (hw : w < I.n) :
    EP I y u (w + 1) ↔ EP I y u w ∧ EdgeOK I y u w := by
  constructor
  · intro h; exact ⟨fun u' w' h1 h2 h3 => h u' w' h1 h2 (by omega), h u w hu hw (by omega)⟩
  · rintro ⟨h, he⟩ u' w' h1 h2 h3
    by_cases e : u' = u ∧ w' = w
    · obtain ⟨rfl, rfl⟩ := e; exact he
    · exact h u' w' h1 h2 (by omega)

theorem EP_row (u : ℕ) : EP I y u I.n ↔ EP I y (u + 1) 0 := by
  constructor
  · intro h u' w' h1 h2 h3; exact h u' w' h1 h2 (by omega)
  · intro h u' w' h1 h2 h3; exact h u' w' h1 h2 (by omega)

def EI (I : ListInstance) (σ0 : ℕ → ℤ) (y : List ℤ) (u w : ℕ) (σ : ℕ → ℤ) : Prop :=
  VF σ0 σ ∧ σ 104 = I.n ∧ σ 106 = u ∧
    σ 100 = bit ((∀ v, v < I.n → MemOK I y v) ∧ EP I y u w)

theorem adjN_iff (u w : ℕ) (hu : u < I.n) (hw : w < I.n) :
    adjN I u w ↔ I.G.Adj ⟨u, hu⟩ ⟨w, hw⟩ :=
  ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨hu, hw, h⟩⟩

theorem edgeb_ht (hP : VPre I y src yb W σ0) (hl : y.length = I.n) (u w : ℕ) (hu : u < I.n)
    (hw : w < I.n) :
    SHT W EDGEB (fun σ => EI I σ0 y u w σ ∧ σ 107 = w)
      (fun σ => EI I σ0 y u (w + 1) σ ∧ σ 107 = w) EDGEB.cost := by
  have hW := hP.hW; have hs := hP.hs; have hyb := hP.hyb
  have hnn := xnn_le_len I
  have hW0 : W ≠ 0 := by rintro rfl; norm_num at hW
  have hun : u * I.n + w < I.n * I.n := by nlinarith
  have hun' : u * I.n ≤ I.n * I.n := by nlinarith
  have kA : ∀ σ, EI I σ0 y u w σ → σ 107 = w →
      Ex.ok W σ ADJE ∧ (Ex.eval σ ADJE = Ex.eval σ (.c 1) ↔ adjN I u w) := by
    rintro σ ⟨hF, h104, h106, _⟩ h107
    obtain ⟨c101, _⟩ := VF_regs hP hF
    simp only [ADJE, Ex.ok, Ex.eval, c101, h104, h106, h107]
    have e1 : ((src : ℤ) + 1 + (u : ℤ) * (I.n : ℤ) + (w : ℤ)).toNat = src + (1 + u * I.n + w) := by
      have : ((u : ℤ) * (I.n : ℤ)) = ((u * I.n : ℕ) : ℤ) := by push_cast; ring
      rw [this]; omega
    rw [e1, VF_src hP hF _ (by omega), encList_adj I u w hu hw, adjN_iff u w hu hw]
    have hm : ((u : ℤ) * (I.n : ℤ)) = ((u * I.n : ℕ) : ℤ) := by push_cast; ring
    refine ⟨?_, ?_⟩
    · rw [hm]; and_intros <;> (first | (norm_num; done) | omega | (norm_num; omega) | (simp; omega))
    · split_ifs with h <;> simp [h]
  have kY : ∀ σ, EI I σ0 y u w σ → σ 107 = w →
      Ex.ok W σ (.rd (.add (.add (.v 102) (.c 1)) (.v 106))) ∧
      Ex.ok W σ (.rd (.add (.add (.v 102) (.c 1)) (.v 107))) ∧
      Ex.eval σ (.rd (.add (.add (.v 102) (.c 1)) (.v 106))) = y.getD u 0 ∧
      Ex.eval σ (.rd (.add (.add (.v 102) (.c 1)) (.v 107))) = y.getD w 0 := by
    rintro σ ⟨hF, h104, h106, _⟩ h107
    obtain ⟨_, c102⟩ := VF_regs hP hF
    simp only [Ex.ok, Ex.eval, c102, h106, h107, xtn1]
    rw [VF_y hP hF _ (by omega), VF_y hP hF _ (by omega)]
    refine ⟨by and_intros <;> (first | (norm_num; done) | omega | (norm_num; omega) | (simp; omega)),
      by and_intros <;> (first | (norm_num; done) | omega | (norm_num; omega) | (simp; omega)), rfl, rfl⟩
  apply SHT.ifEq (by simp [ADJE, Ex.depth]) (by simp [Ex.depth])
    (fun σ ⟨h, h107⟩ => ⟨(kA σ h h107).1, by simp only [Ex.ok, Int.natAbs_one]; omega⟩)
  · apply SHT.ifEq (by simp [Ex.depth]) (by simp [Ex.depth])
      (fun σ ⟨⟨h, h107⟩, _⟩ => ⟨(kY σ h h107).1, (kY σ h h107).2.1⟩)
    · apply SHT.asg (by simp [Ex.depth])
      rintro σ ⟨⟨⟨⟨hF, h104, h106, h100⟩, h107⟩, ea⟩, ey⟩
      have hadj := (kA σ ⟨hF, h104, h106, h100⟩ h107).2.mp ea
      obtain ⟨_, _, k1, k2⟩ := kY σ ⟨hF, h104, h106, h100⟩ h107
      rw [k1, k2] at ey
      have hn : ¬ EdgeOK I y u w := fun h => h hadj ey
      refine ⟨by norm_num, by simp [Ex.ok], ⟨VF_upd hF _ _ (by norm_num), ?_, ?_, ?_⟩, ?_⟩
      · rw [Function.update_of_ne (by norm_num)]; exact h104
      · rw [Function.update_of_ne (by norm_num)]; exact h106
      · rw [Function.update_self, EP_succ u w hu hw]; simp only [Ex.eval]
        simp [bit, hn]
      · rw [Function.update_of_ne (by norm_num)]; exact h107
    · rintro σ ⟨⟨⟨⟨hF, h104, h106, h100⟩, h107⟩, ea⟩, ey⟩
      obtain ⟨_, _, k1, k2⟩ := kY σ ⟨hF, h104, h106, h100⟩ h107
      rw [k1, k2] at ey
      have hok : EdgeOK I y u w := fun _ => ey
      exact (HT.skip _).post (fun r hr => ⟨σ, ⟨⟨hF, h104, h106,
        by rw [h100, EP_succ u w hu hw]; simp [bit, hok]⟩, h107⟩, hr⟩)
  · rintro σ ⟨⟨⟨hF, h104, h106, h100⟩, h107⟩, ea⟩
    have hna : ¬ adjN I u w := fun h => ea ((kA σ ⟨hF, h104, h106, h100⟩ h107).2.mpr h)
    have hok : EdgeOK I y u w := fun h => absurd h hna
    exact (HT.skip _).post (fun r hr => ⟨σ, ⟨⟨hF, h104, h106,
      by rw [h100, EP_succ u w hu hw]; simp [bit, hok]⟩, h107⟩, hr⟩)

def EO (I : ListInstance) (σ0 : ℕ → ℤ) (y : List ℤ) (u : ℕ) (σ : ℕ → ℤ) : Prop :=
  VF σ0 σ ∧ σ 104 = I.n ∧ σ 100 = bit ((∀ v, v < I.n → MemOK I y v) ∧ EP I y u 0)

def CVB (n L : ℕ) : ℕ := 8 + forCost n 1 (CMEMB L) + forCost n 1 (forCost n 1 EDGEB.cost)

theorem vbody_ht (hP : VPre I y src yb W σ0) (hl : y.length = I.n) :
    SHT W VBODY (fun σ => VF σ0 σ ∧ σ 100 = 1 ∧ σ 103 = y.length ∧ σ 104 = I.n)
      (fun σ => VF σ0 σ ∧ σ 100 = bit (VOK I y)) (CVB I.n (encList I).length) := by
  have hW := hP.hW; have hs := hP.hs; have hyb := hP.hyb
  have hnn := xnn_le_len I
  have hW0 : W ≠ 0 := by rintro rfl; norm_num at hW
  have hn2 : I.n ≤ I.n * I.n := Nat.le_mul_self _
  have v1 : SHT W (.asg 105 (.add (.add (.v 101) (.c 1)) (.mul (.v 104) (.v 104))))
      (fun σ => VF σ0 σ ∧ σ 100 = 1 ∧ σ 103 = y.length ∧ σ 104 = I.n) (MI I y src σ0 0) 8 := by
    apply SHT.asg (by simp [Ex.depth])
    rintro σ ⟨hF, h100, h103, h104⟩
    obtain ⟨c101, _⟩ := VF_regs hP hF
    have hm : ((I.n : ℤ) * I.n) = ((I.n * I.n : ℕ) : ℤ) := by push_cast; ring
    simp only [Ex.ok, Ex.eval, c101, h104, hm]
    refine ⟨by norm_num, ⟨⟨by norm_num, by simp only [Int.natAbs_one]; omega, by omega⟩,
      ⟨by norm_num, by norm_num, by simp only [Int.natAbs_natCast]; omega⟩, by omega⟩,
      VF_upd hF _ _ (by norm_num), ?_, ?_, ?_, ?_⟩
    · rw [Function.update_of_ne (by norm_num)]; exact h103
    · rw [Function.update_of_ne (by norm_num)]; exact h104
    · rw [Function.update_self]; simp [offN]; ring
    · rw [Function.update_of_ne (by norm_num), h100]; simp [bit]
  have MI_upd : ∀ u σ (z : ℤ), MI I y src σ0 u σ → MI I y src σ0 u (Function.update σ 106 z) := by
    rintro u σ z ⟨hF, h103, h104, h105, h100⟩
    refine ⟨VF_upd hF _ _ (by norm_num), ?_, ?_, ?_, ?_⟩
    all_goals (rw [Function.update_of_ne (by norm_num)]; assumption)
  have v2 := SHT.forL (W := W) (i := 106) (hi := .v 104) (body := MEMB)
    (P := MI I y src σ0 0) I.n (fun u σ => MI I y src σ0 u σ)
    (by norm_num) (by simp [Ex.depth]) (by omega)
    (fun σ h => MI_upd 0 σ 0 h)
    (fun j σ _ h => ⟨by simp [Ex.ok], by simp [Ex.eval, h.2.2.1]⟩)
    (fun j σ z h => MI_upd j σ z h)
    (fun u hu => memb_ht hP hl u hu)
  have EO_upd : ∀ u σ (z : ℤ), EO I σ0 y u σ → EO I σ0 y u (Function.update σ 106 z) := by
    rintro u σ z ⟨hF, h104, h100⟩
    refine ⟨VF_upd hF _ _ (by norm_num), ?_, ?_⟩
    all_goals (rw [Function.update_of_ne (by norm_num)]; assumption)
  have EI_upd : ∀ u w σ (z : ℤ), EI I σ0 y u w σ → EI I σ0 y u w (Function.update σ 107 z) := by
    rintro u w σ z ⟨hF, h104, h106, h100⟩
    refine ⟨VF_upd hF _ _ (by norm_num), ?_, ?_, ?_⟩
    all_goals (rw [Function.update_of_ne (by norm_num)]; assumption)
  have v3 := SHT.forL (W := W) (i := 106) (hi := .v 104) (body := St.forL 107 (.v 104) EDGEB)
    (P := fun σ => MI I y src σ0 I.n σ ∧ σ 106 = (I.n : ℕ)) I.n (fun u σ => EO I σ0 y u σ)
    (by norm_num) (by simp [Ex.depth]) (by omega)
    (fun σ ⟨⟨hF, h103, h104, h105, h100⟩, _⟩ => EO_upd 0 σ 0 ⟨hF, h104, by
      rw [h100]; congr 1; apply propext
      exact ⟨fun h => ⟨h, fun u' w' _ _ h3 => by omega⟩, fun h => h.1⟩⟩)
    (fun j σ _ h => ⟨by simp [Ex.ok], by simp [Ex.eval, h.2.1]⟩)
    (fun j σ z h => EO_upd j σ z h)
    (fun u hu => by
      have := SHT.forL (W := W) (i := 107) (hi := .v 104) (body := EDGEB)
        (P := fun σ => EO I σ0 y u σ ∧ σ 106 = u) I.n (fun w σ => EI I σ0 y u w σ)
        (by norm_num) (by simp [Ex.depth]) (by omega)
        (fun σ ⟨⟨hF, h104, h100⟩, h106⟩ => EI_upd u 0 σ 0 ⟨hF, h104, h106, h100⟩)
        (fun j σ _ h => ⟨by simp [Ex.ok], by simp [Ex.eval, h.2.1]⟩)
        (fun j σ z h => EI_upd u j σ z h)
        (fun w hw => edgeb_ht hP hl u w hu hw)
      refine this.mono (fun _ h => h) ?_ le_rfl
      rintro σ ⟨⟨hF, h104, h106, h100⟩, _⟩
      exact ⟨⟨hF, h104, by rw [h100, EP_row]⟩, h106⟩)
  refine (SHT.seq v1 (SHT.seq v2 v3)).mono (fun _ h => h) ?_ (by simp only [CVB, Ex.size]; omega)
  rintro σ ⟨⟨hF, h104, h100⟩, _⟩
  refine ⟨hF, by rw [h100]; congr 1; apply propext; exact ⟨fun ⟨h1, h2⟩ => ⟨hl, h1,
    fun u hu w hw => h2 u w hu hw (Or.inl hu)⟩, fun ⟨_, h1, h2⟩ => ⟨h1, fun u w hu hw _ => h2 u hu w hw⟩⟩⟩

def CVER (n L : ℕ) : ℕ := 2 + 3 + 3 + (1 + 1 + ((1 + 1 + (CVB n L + 2 + 2)) + 2 + 2))

theorem verify_ht (hP : VPre I y src yb W σ0) :
    SHT W VERIFY (· = σ0) (fun σ => VF σ0 σ ∧ σ 100 = bit (VOK I y ∧ σ0 yb = y.length)) (CVER I.n (encList I).length) := by
  have hW := hP.hW; have hs := hP.hs; have hyb := hP.hyb
  have hnn := xnn_le_len I
  have hW0 : W ≠ 0 := by rintro rfl; norm_num at hW
  have hF0 : VF σ0 σ0 := fun _ _ _ => rfl
  obtain ⟨c101, c102⟩ := VF_regs hP hF0
  have ex : σ0 src = I.n := by
    have := VF_src hP hF0 0 (by omega); rw [Nat.add_zero] at this
    rw [this, encList_getD_zero]
  have t1 : SHT W (.asg 100 (.c 1)) (· = σ0) (fun σ => VF σ0 σ ∧ σ 100 = 1) 2 := by
    apply SHT.asg (by simp [Ex.depth])
    rintro σ rfl
    refine ⟨by norm_num, by simp only [Ex.ok, Int.natAbs_one]; omega, VF_upd hF0 _ _ (by norm_num), ?_⟩
    rw [Function.update_self]; rfl
  have t2 : SHT W (.asg 103 (.rd (.v 102))) (fun σ => VF σ0 σ ∧ σ 100 = 1)
      (fun σ => VF σ0 σ ∧ σ 100 = 1 ∧ σ 103 = σ0 yb) 3 := by
    apply SHT.asg (by simp [Ex.depth])
    rintro σ ⟨hF, h100⟩
    obtain ⟨_, d102⟩ := VF_regs hP hF
    have ey : σ yb = σ0 yb := hF _ (by omega) (by omega)
    simp only [Ex.ok, Ex.eval, d102, xtn0, ey]
    refine ⟨by norm_num, ⟨by norm_num, by omega⟩, VF_upd hF _ _ (by norm_num), ?_, ?_⟩
    · rw [Function.update_of_ne (by norm_num)]; exact h100
    · rw [Function.update_self]
  have t3 : SHT W (.asg 104 (.rd (.v 101))) (fun σ => VF σ0 σ ∧ σ 100 = 1 ∧ σ 103 = σ0 yb)
      (fun σ => VF σ0 σ ∧ σ 100 = 1 ∧ σ 103 = σ0 yb ∧ σ 104 = I.n) 3 := by
    apply SHT.asg (by simp [Ex.depth])
    rintro σ ⟨hF, h100, h103⟩
    obtain ⟨d101, _⟩ := VF_regs hP hF
    have ey : σ src = I.n := by rw [hF _ (by omega) (by omega)]; exact ex
    simp only [Ex.ok, Ex.eval, d101, xtn0, ey]
    refine ⟨by norm_num, ⟨by norm_num, by omega⟩, VF_upd hF _ _ (by norm_num), ?_, ?_, ?_⟩
    · rw [Function.update_of_ne (by norm_num)]; exact h100
    · rw [Function.update_of_ne (by norm_num)]; exact h103
    · rw [Function.update_self]
  have s2 : SHT W (St.ifEq (.v 103) (.v 104) VBODY (.asg 100 (.c 0)))
      (fun σ => VF σ0 σ ∧ σ 100 = 1 ∧ σ 103 = σ0 yb ∧ σ 104 = I.n)
      (fun σ => VF σ0 σ ∧ σ 100 = bit (VOK I y ∧ σ0 yb = y.length)) (1 + 1 + ((1 + 1 + (CVB I.n (encList I).length + 2 + 2)) + 2 + 2)) := by
    apply SHT.ifEq (by simp [Ex.depth]) (by simp [Ex.depth]) (fun σ _ => ⟨by simp [Ex.ok], by simp [Ex.ok]⟩)
    · by_cases hl : σ0 yb = I.n
      · have hl' : y.length = I.n := by rw [hP.hyl, hl]; simp
        refine (vbody_ht hP hl').mono (fun σ ⟨⟨h1, h2, h3, h4⟩, _⟩ => ⟨h1, h2, by rw [h3, hl, hl'], h4⟩)
          (fun σ ⟨h1, h2⟩ => ⟨h1, by rw [h2]; exact bit_and_true (by rw [hl, hl'])⟩) le_rfl
      · rintro σ ⟨⟨_, _, h103, h104⟩, e⟩
        simp only [Ex.eval, h103, h104] at e
        exact absurd e hl
    · apply SHT.asg (by simp [Ex.depth])
      rintro σ ⟨⟨hF, _, h103, h104⟩, e⟩
      simp only [Ex.eval, h103, h104] at e
      have hn : ¬ (VOK I y ∧ σ0 yb = y.length) := fun h => e (by rw [h.2, h.1.1])
      refine ⟨by norm_num, by simp [Ex.ok], VF_upd hF _ _ (by norm_num), ?_⟩
      rw [Function.update_self]; simp [Ex.eval, bit, hn]
  refine (SHT.seq t1 (SHT.seq t2 (SHT.seq t3 s2))).cost_le ?_
  simp only [CVER]; omega

end

end KColoringFaster.ListBootstrap.BS
end



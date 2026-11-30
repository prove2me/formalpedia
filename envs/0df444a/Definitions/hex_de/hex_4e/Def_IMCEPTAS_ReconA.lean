-- Prove2me | Definitions.hex_de.hex_4e.Def_IMCEPTAS_ReconA
-- name    : IMCEPTAS_ReconA
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T03:11:46.500492+00:00
-- url     : https://prove2.me/theorems/de4eca55-7ddd-42f3-b4d8-5a4c87ca89e8
-- title:
--   EPTAS for interval Max-Cut: reconstruction I (summation and argmax)
-- statement:
--   Reconstruction for the program of Theorem 1.1, part 1: the arithmetic of allowed counts and table indices used to read the tables (digits of $D_g$, congruence of table entries under agreement of the boundary vectors, bounds), the summation procedure, and the **argmax** procedure that returns a best finite entry $t^\ast$ of the root table.
--
--   This is a building block of the formal proof of Theorem 1.1.
-- source:
--   Ahmadzadeh, Alimi: An EPTAS for Max-Cut on Interval Graphs (STOC 2027 submission #636), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/636.pdf, Sections 4-5 and Theorem 1.1

import Definitions.hex_ce.hex_9f.Def_IMCEPTAS_ReconM

section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IntervalMaxCutEPTAS.Impl.F6

open IntervalMaxCutEPTAS.Scheme IntervalMaxCutEPTAS.Impl Light Classical

variable {n : ℕ}

theorem okW {lim : Limits} {n K b p q d : ℕ} (h : Ok lim n K b p q d) :
    (2 ^ 20 * ((n : ℤ) + 1) ^ 4 + 4 * (lim.space : ℤ)) ≤ lim.word := by
  have h1 := h.hword; push_cast at h1
  have : ((n : ℤ) + 1) ^ 4 ≤ ((n : ℤ) + q + 2) ^ 4 := by
    apply pow_le_pow_left₀ (by positivity); linarith [(Nat.cast_nonneg q : (0:ℤ) ≤ q)]
  nlinarith

theorem okS {lim : Limits} {n K b p q d : ℕ} (h : Ok lim n K b p q d) :
    3 + 29 * n + 8 * K + 2 * b + 8 ≤ lim.space := by
  have := h.hspace; unfold tbl0 upB at this; omega

theorem pow4_ge (n : ℕ) : ((n : ℤ) + 1) ≤ ((n : ℤ) + 1) ^ 4 ∧ ((n : ℤ) + 1) ^ 2 ≤ ((n : ℤ) + 1) ^ 4 ∧
    ((n : ℤ) + 1) ^ 3 ≤ ((n : ℤ) + 1) ^ 4 := by
  have h : (1 : ℤ) ≤ n + 1 := by linarith [(Nat.cast_nonneg n : (0:ℤ) ≤ n)]
  refine ⟨?_, ?_, ?_⟩
  · calc (n : ℤ) + 1 = (n + 1) ^ 1 := by ring
      _ ≤ _ := pow_le_pow_right₀ h (by norm_num)
  · exact pow_le_pow_right₀ h (by norm_num)
  · exact pow_le_pow_right₀ h (by norm_num)

theorem list_sum_bound (l : List ℤ) (B : ℤ) (h : ∀ x ∈ l, 0 ≤ x ∧ x ≤ B) :
    0 ≤ l.sum ∧ l.sum ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := h a (by simp)
    have := ih fun x hx => h x (by simp [hx])
    simp only [List.sum_cons, List.length_cons]; push_cast
    constructor <;> linarith

theorem setV {lim : Limits} {P : Program} {d : ℕ} {σ : State} {T : ℕ} {Q : State → Prop} {x : ℕ}
    {e : Expr} {s : Stmt} (c : ℤ) (hs : e.Safe lim σ) (hv : e.val σ = c) (hT : e.cost + 1 ≤ T)
    (h : Ends lim P d s (σ.setv x c) (T - (e.cost + 1)) Q) :
    Ends lim P d (.seq (.set x e) s) σ T Q :=
  Ends.setB hs hT (by rw [hv]; exact h)

theorem ldB {lim : Limits} {P : Program} {d : ℕ} {σ : State} {T : ℕ} {Q : State → Prop}
    {x y : ℕ} {s : Stmt} (a : ℕ) (hy : σ.loc y = a) (ha : a < lim.space) (hT : 3 ≤ T)
    (h : Ends lim P d s (σ.setv x (σ.mem a)) (T - 3) Q) :
    Ends lim P d (.seq (.set x (.load (.var y))) s) σ T Q :=
  Ends.setB (by simp [Limits.Addr, hy]; omega) (by simp; omega) (by simpa [hy] using h)

abbrev aV (j : ℕ) : Expr := k 3 +' k (2 + j) *' v 0

abbrev aC (j : ℕ) (e : Expr) : Expr := k 3 +' k 29 *' v 0 +' k j *' v 1 +' e

abbrev aL (j : ℕ) : Expr := k 3 +' k 29 *' v 0 +' k 8 *' v 1 +' k 2 *' v 2 +' k (2 + j)

theorem aV_ok {lim : Limits} (σ : State) (n j : ℕ) (hn : σ.loc 0 = n)
    (hw : ((3 + (2 + j) * n + (2 + j) : ℕ) : ℤ) ≤ lim.word) :
    (aV j).Safe lim σ ∧ (aV j).val σ = ((vb n j : ℕ) : ℤ) := by
  have h1 : (0 : ℤ) ≤ n := by positivity
  push_cast at hw
  refine ⟨?_, ?_⟩
  · have p1 : (0 : ℤ) ≤ (2 + j) * n := by positivity
    simp only [Expr.Safe, Expr.val, Op.eval, hn, abs_le]
    push_cast
    constructorm* _ ∧ _ <;> first | trivial | nlinarith
  · simp only [Expr.val, Op.eval, hn, vb]; push_cast; ring

theorem aC_ok {lim : Limits} (σ : State) (n K j : ℕ) (e : Expr) (c : ℤ) (hn : σ.loc 0 = n)
    (hK : σ.loc 1 = K) (he : e.Safe lim σ) (hc : e.val σ = c) (hc0 : 0 ≤ c) (hj : j ≤ 29)
    (hw : ((cb n K j : ℕ) : ℤ) + c + 30 ≤ lim.word) :
    (aC j e).Safe lim σ ∧ (aC j e).val σ = ((cb n K j : ℕ) : ℤ) + c := by
  have h1 : (0 : ℤ) ≤ n := by positivity
  have h2 : (0 : ℤ) ≤ K := by positivity
  have hj' : (j : ℤ) ≤ 29 := by exact_mod_cast hj
  have hj0 : (0 : ℤ) ≤ j := by positivity
  simp only [cb] at hw; push_cast at hw
  refine ⟨?_, ?_⟩
  · have p1 : (0 : ℤ) ≤ j * K := by positivity
    simp only [Expr.Safe, Expr.val, Op.eval, hn, hK, hc, abs_le]
    push_cast
    constructorm* _ ∧ _ <;> first | trivial | exact he | nlinarith
  · simp only [Expr.val, Op.eval, hn, hK, hc, cb]; push_cast; ring

theorem aL_ok {lim : Limits} (σ : State) (n K b j : ℕ) (hn : σ.loc 0 = n) (hK : σ.loc 1 = K)
    (hb : σ.loc 2 = b) (hj : j ≤ 10) (hw : ((lensB n K b + j + 30 : ℕ) : ℤ) ≤ lim.word) :
    (aL j).Safe lim σ ∧ (aL j).val σ = ((lensB n K b + j : ℕ) : ℤ) := by
  have h1 : (0 : ℤ) ≤ n := by positivity
  have h2 : (0 : ℤ) ≤ K := by positivity
  have h3 : (0 : ℤ) ≤ b := by positivity
  simp only [lensB, upB] at hw; push_cast at hw
  refine ⟨?_, ?_⟩
  · simp only [Expr.Safe, Expr.val, Op.eval, hn, hK, hb, abs_le]
    push_cast
    constructorm* _ ∧ _ <;> first | trivial | nlinarith
  · simp only [Expr.val, Op.eval, hn, hK, hb, lensB, upB]; push_cast; ring

theorem setC {lim : Limits} {P : Program} {d : ℕ} {σ : State} {T : ℕ} {Q : State → Prop} {x : ℕ}
    {s : Stmt} (n K j : ℕ) (e : Expr) (c : ℤ) (hn : σ.loc 0 = n)
    (hK : σ.loc 1 = K) (he : e.Safe lim σ) (hc : e.val σ = c) (hc0 : 0 ≤ c) (hj : j ≤ 29)
    (hw : ((cb n K j : ℕ) : ℤ) + c + 30 ≤ lim.word) (hT : (aC j e).cost + 1 ≤ T)
    (h : Ends lim P d s (σ.setv x (((cb n K j : ℕ) : ℤ) + c)) (T - ((aC j e).cost + 1)) Q) :
    Ends lim P d (.seq (.set x (aC j e)) s) σ T Q :=
  setV _ (aC_ok σ n K j e c hn hK he hc hc0 hj hw).1 (aC_ok σ n K j e c hn hK he hc hc0 hj hw).2 hT h

theorem setVb {lim : Limits} {P : Program} {d : ℕ} {σ : State} {T : ℕ} {Q : State → Prop} {x : ℕ}
    {s : Stmt} (n j : ℕ) (hn : σ.loc 0 = n)
    (hw : ((3 + (2 + j) * n + (2 + j) : ℕ) : ℤ) ≤ lim.word) (hT : (aV j).cost + 1 ≤ T)
    (h : Ends lim P d s (σ.setv x ((vb n j : ℕ) : ℤ)) (T - ((aV j).cost + 1)) Q) :
    Ends lim P d (.seq (.set x (aV j)) s) σ T Q :=
  setV _ (aV_ok σ n j hn hw).1 (aV_ok σ n j hn hw).2 hT h

theorem setLb {lim : Limits} {P : Program} {d : ℕ} {σ : State} {T : ℕ} {Q : State → Prop} {x : ℕ}
    {s : Stmt} (n K b j : ℕ) (hn : σ.loc 0 = n) (hK : σ.loc 1 = K)
    (hb : σ.loc 2 = b) (hj : j ≤ 10) (hw : ((lensB n K b + j + 30 : ℕ) : ℤ) ≤ lim.word)
    (hT : (aL j).cost + 1 ≤ T)
    (h : Ends lim P d s (σ.setv x ((lensB n K b + j : ℕ) : ℤ)) (T - ((aL j).cost + 1)) Q) :
    Ends lim P d (.seq (.set x (aL j)) s) σ T Q :=
  setV _ (aL_ok σ n K b j hn hK hb hj hw).1 (aL_ok σ n K b j hn hK hb hj hw).2 hT h

def bodySum : Stmt :=
  .set 8 (k 0) ;;
  forL 9 (k 0) (v 6) (.set 12 (v 5 +' v 9) ;; .set 10 (M (v 12)) ;; .set 12 (v 7 +' v 10) ;;
    .set 11 (M (v 12)) ;; .set 8 (v 8 +' v 11)) ;;
  .set 0 (v 8)

theorem sum_run (lim : Limits) (P : Program) (d : ℕ) (σ : State) (lb ab : ℕ) (L : List (Fin n))
    (f : Fin n → ℤ) (h5 : σ.loc 5 = lb) (h6 : σ.loc 6 = L.length) (h7 : σ.loc 7 = ab)
    (hL : ArrL σ.mem lb L) (hlb : lb + L.length ≤ lim.space) (hab : ab + n ≤ lim.space)
    (hf : ∀ g ∈ L, σ.mem (ab + g) = f g ∧ 0 ≤ f g ∧ f g ≤ n)
    (hw : (lim.space : ℤ) + ((L.length : ℤ) + 1) * ((n : ℤ) + 1) ≤ lim.word) :
    Ends lim P d bodySum σ (40 * (L.length + 1))
      (fun σ' => σ'.loc 0 = (L.map f).sum ∧ σ'.mem = σ.mem) := by
  set len := L.length with hlen
  have hsp0 : (0 : ℤ) ≤ lim.space := by positivity
  have hn0 : (0 : ℤ) ≤ n := by positivity
  have hw0 : (0 : ℤ) ≤ lim.word := by nlinarith
  have hspw : (lim.space : ℤ) ≤ lim.word := by nlinarith
  unfold bodySum
  refine Ends.setB (by simp [hw0]) (by simp; omega) ?_
  refine Ends.forB (B := 20) 0 len
    (fun j τ => τ.loc 5 = lb ∧ τ.loc 6 = len ∧ τ.loc 7 = ab ∧ τ.loc 9 = j ∧
      τ.loc 8 = ((L.map f).take j).sum ∧ τ.mem = σ.mem)
    (by simp [hw0]) (by simp) (Nat.zero_le _) (by nlinarith) ?_ ?_ ?_ ?_ ?_
  · simp [State.setv, h5, h6, h7]
  · rintro j τ - hj ⟨t5, t6, t7, t9, t8, tm⟩
    exact ⟨t9, by simp, by simp [t6]⟩
  · rintro j τ - hj ⟨t5, t6, t7, t9, t8, tm⟩
    have hjl : j < L.length := hj
    set g := L[j] with hg
    have hgL : g ∈ L := List.getElem_mem _
    have hLj : σ.mem (lb + j) = ((g : ℕ) : ℤ) := hL j hjl
    obtain ⟨hfg, hf0, hfn⟩ := hf g hgL
    have hgn := g.isLt
    have hb := list_sum_bound ((L.map f).take j) n fun x hx => by
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (List.mem_of_mem_take hx)
      exact ⟨(hf u hu).2.1, (hf u hu).2.2⟩
    have hlt : (((L.map f).take j).length : ℤ) ≤ j := by
      have := List.length_take_le j (L.map f); exact_mod_cast this
    have hjz : (j : ℤ) + 1 ≤ len := by exact_mod_cast hj
    refine setV ((lb + j : ℕ) : ℤ) (by simp [t5, t9, abs_le]; omega) (by simp [t5, t9]) (by simp) ?_
    refine ldB (lb + j) (by simp) (by omega) (by simp) ?_
    refine setV ((ab + g : ℕ) : ℤ) (by simp [t7, tm, hLj, abs_le]; omega)
      (by simp [t7, tm, hLj]) (by simp) ?_
    refine ldB (ab + g) (by simp) (by omega) (by simp) ?_
    refine Ends.setL ?_ (by simp) ?_
    · simp [t7, t8, tm, hLj, hfg, abs_le]
      constructor <;> nlinarith
    · simp only [State.setv_loc, State.setv_mem, Function.update_apply]
      refine ⟨by simp [t9], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [t5, t6, t7, t8, tm, hLj, hfg]
      rw [List.sum_take_succ _ _ (by simpa using hjl)]
      simp [hg]
  · simp [forOv]; omega
  · rintro τ ⟨t5, t6, t7, t9, t8, tm⟩
    refine Ends.setL (by simp) (by simp [forOv]; omega) ?_
    simp [t8, tm, hlen]
    rw [List.take_of_length_le (by simp)]

theorem descend_pos (n : ℕ) (a b : ℤ) : ∀ fuel C, 1 ≤ C → 1 ≤ descend n a b fuel C
  | 0, C, h => by simp [descend]; exact h
  | fuel + 1, C, h => by
    unfold descend
    split_ifs
    · exact descend_pos n a b fuel _ (by omega)
    · exact descend_pos n a b fuel _ (by omega)
    · exact h

theorem anchor_pos (S : Setup n) (g : Fin n) : 1 ≤ anchor S g := by
  unfold anchor
  apply descend_pos
  unfold home
  have := Nat.one_le_two_pow (n := Nat.log 2 (4 * bigM n) - Nat.log 2 (homeLen S g))
  omega

theorem recent_one (S : Setup n) : recent S 1 = ∅ := by
  ext g
  simp only [Finset.notMem_empty, iff_false]
  intro hg
  have h1 := recent_anchor S 1 g hg
  have h2 := anchor_pos S g
  omega

theorem recList_one (S : Setup n) : recList S 1 = [] := by
  unfold recList; rw [recent_one]; simp

theorem tidx_one (S : Setup n) (γ : ℝ) (x : Fin n → ℕ) : tidx S γ 1 x = 0 := by
  unfold tidx; rw [recList_one]; rfl

theorem F_zero_ne_bot (S : Setup n) (γ : ℝ) (C : ℕ) (x : Fin n → ℕ) : F S γ C x 0 ≠ ⊥ := by
  unfold F
  intro h
  rw [Finset.max_eq_bot, Finset.image_eq_empty] at h
  have : (∅ : Finset (Fin n)) ∈ (Finset.univ.powerset.filter
      (fun T => T ⊆ VC S C ∧ Allowed S γ T ∧ T.card = 0)) := by
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.empty_subset, true_and,
      Finset.card_empty, and_true]
    intro g _
    simp [zero_mem_Dset]
  rw [h] at this; simp at this

theorem boundary_zero (S : Setup n) (γ : ℝ) (C : ℕ) : IsBoundary S γ C (fun _ => 0) :=
  fun g _ => zero_mem_Dset S γ g

theorem nRows_pos (S : Setup n) (γ : ℝ) (C : ℕ) : 1 ≤ nRows S γ C := by
  unfold nRows
  induction recList S C with
  | nil => simp
  | cons g gs ih => simp only [List.map_cons, List.prod_cons]; nlinarith [Dset_card_pos S γ g]

end IntervalMaxCutEPTAS.Impl.F6

namespace IntervalMaxCutEPTAS.Impl

open IntervalMaxCutEPTAS.Scheme Light Classical

def bodyArgmax : Stmt :=
  .set 11 (k 3 +' k 29 *' v 0 +' k 6 *' v 1 +' k 1) ;;
  .set 5 (M (v 11)) ;;
  .set 11 (k 3 +' k 29 *' v 0 +' k 5 *' v 1 +' k 1) ;;
  .set 6 (M (v 11)) ;;
  .set 7 (M (v 5)) ;;
  .set 8 (k 0) ;;
  forL 9 (k 1) (v 6 +' k 1)
    (.set 11 (v 5 +' v 9) ;; .set 10 (M (v 11)) ;;
      .ite (v 7 <' v 10) (.set 7 (v 10) ;; .set 8 (v 9)) .skip) ;;
  .set 0 (v 8)

end IntervalMaxCutEPTAS.Impl

namespace IntervalMaxCutEPTAS.Impl.F6

open IntervalMaxCutEPTAS.Scheme IntervalMaxCutEPTAS.Impl Light Classical

set_option maxHeartbeats 1000000 in
theorem specArgmax_aux (P : Program) (hP : P[iArgmax]? = some bodyArgmax) : SpecArgmax P := by
  refine ⟨bodyArgmax, hP, ?_⟩
  intro lim d n K b p q S mem hok hSb hθ hsp hsm htm
  set γ := gam p q with hγ
  have hK : K = 8 * bigM n := hok.hK
  have hM := F3.bigM_pos n
  have hsS := okS hok
  have hwd := okW hok
  obtain ⟨hp4a, hp4b, hp4c⟩ := pow4_ge n
  have hsp0 : (0 : ℤ) ≤ lim.space := by positivity
  have hspz : (3 + 29 * (n : ℤ) + 8 * K + 2 * b + 8) ≤ lim.space := by exact_mod_cast hsS
  have hn0 : (0 : ℤ) ≤ n := by positivity
  obtain ⟨htb1, htb0, htb2, htbE⟩ := htm 1 le_rfl (by omega)
  set tb := (mem (cb n K 6 + 1)).toNat with htb
  have htbz : mem (cb n K 6 + 1) = (tb : ℤ) := by omega
  have hW1 : mem (cb n K 5 + 1) = (W S 1 : ℤ) := hsm.wc 1 le_rfl (by omega)
  have hWn := W_le S 1
  have hnr := nRows_pos S γ 1
  have hroom : tb + W S 1 + 1 ≤ lim.space := by
    have : W S 1 + 1 ≤ nRows S γ 1 * (W S 1 + 1) := Nat.le_mul_of_pos_left _ hnr
    omega
  have hent : ∀ t ≤ W S 1, mem (tb + t) = enc (F S γ 1 (fun _ => 0) t) := by
    intro t ht
    have := htbE (fun _ => 0) (boundary_zero S γ 1) t ht
    rwa [tidx_one, zero_mul, add_zero] at this
  have h0ne := F_zero_ne_bot S γ 1 (fun _ => 0)
  obtain ⟨z0, hz0, -⟩ := F_fin S γ 1 (fun _ => 0) 0 (boundary_zero S γ 1) h0ne
  unfold bodyArgmax
  have hf0 : (frame (stdArgs n K b p q)) 0 = n := rfl
  have hf1 : (frame (stdArgs n K b p q)) 1 = K := rfl
  have hcbw : ∀ j ≤ 7, ((cb n K j : ℕ) : ℤ) + 1 + 30 ≤ lim.word := fun j hj => by
    have : cb n K j + 1 + 30 ≤ lim.space + 40 := by unfold cb; nlinarith
    have : ((cb n K j + 1 + 30 : ℕ) : ℤ) ≤ lim.space + 40 := by exact_mod_cast this
    push_cast at this; nlinarith
  have hsq : 100 * (n + 1) ≤ 100 * (n + 1) ^ 2 := by nlinarith
  refine setC n K 6 (k 1) 1 (by simp [frame, stdArgs]) (by simp [frame, stdArgs]) (by simp; nlinarith)
    rfl (by norm_num) (by norm_num) (hcbw 6 (by norm_num)) (by simp; omega) ?_
  refine ldB (cb n K 6 + 1) (by simp) (by unfold cb; omega) (by simp; omega) ?_
  refine setC n K 5 (k 1) 1 (by simp [frame, stdArgs]) (by simp [frame, stdArgs]) (by simp; nlinarith)
    rfl (by norm_num) (by norm_num) (hcbw 5 (by norm_num)) (by simp; omega) ?_
  refine ldB (cb n K 5 + 1) (by simp) (by unfold cb; omega) (by simp; omega) ?_
  refine ldB tb (by simp [htbz]) (by omega) (by simp; omega) ?_
  refine Ends.setB (by simp; nlinarith) (by simp; omega) ?_
  refine Ends.forB (B := 20) 1 (W S 1 + 1)
    (fun j τ => τ.loc 5 = tb ∧ τ.loc 6 = W S 1 ∧ τ.loc 9 = j ∧ τ.mem = mem ∧
      ∃ bt : ℕ, ∃ z : ℕ, τ.loc 8 = bt ∧ τ.loc 7 = z ∧ bt < j ∧ bt ≤ W S 1 ∧
        F S γ 1 (fun _ => 0) bt = ((z : ℤ) : WithBot ℤ) ∧
        ∀ t' < j, F S γ 1 (fun _ => 0) t' ≤ F S γ 1 (fun _ => 0) bt)
    (by simp; nlinarith) (by simp) (by omega) (by push_cast; nlinarith) ?_ ?_ ?_ ?_ ?_
  · simp only [State.setv_loc, State.setv_mem, Function.update_apply]
    refine ⟨by simp [htbz], by simp [hW1], by simp, by simp, 0, z0, by simp, ?_, by omega, by omega,
      hz0, ?_⟩
    · have := hent 0 (Nat.zero_le _); simp only [add_zero] at this; simp [this, hz0, enc_coe]
    · intro t' ht'; rw [show t' = 0 by omega]
  · rintro j τ - hj ⟨t5, t6, t9, tm, -⟩
    have hWz : (W S 1 : ℤ) ≤ n := by exact_mod_cast hWn
    have hq0 : (0 : ℤ) ≤ (n + 1) ^ 4 := by positivity
    have hW1w : (W S 1 : ℤ) + 1 ≤ lim.word := by nlinarith
    exact ⟨t9, by simp [t6, abs_le]; omega, by simp [t6]⟩
  · rintro j τ hj1 hj ⟨t5, t6, t9, tm, bt, z, t8, t7, hbt, hbtW, hFbt, hmax⟩
    have hjW : j ≤ W S 1 := by omega
    have hej := hent j hjW
    refine setV ((tb + j : ℕ) : ℤ) (by simp [t5, t9, abs_le]; constructor <;> nlinarith)
      (by simp [t5, t9]) (by simp) ?_
    refine ldB (tb + j) (by simp) (by omega) (by simp) ?_
    simp only [State.setv_mem, tm, hej]
    refine Ends.iteL (by simp) (by simp) ?_ ?_
    · intro hlt
      simp [State.setv, Function.update_apply, t7] at hlt
      have hz : (0 : ℤ) ≤ z := by positivity
      obtain ⟨hne, hcoe⟩ := enc_nonneg_ne_bot (F S γ 1 (fun _ => 0) j) (by linarith)
      have hen : 0 ≤ enc (F S γ 1 (fun _ => 0) j) := by linarith
      refine Ends.setB (by simp) (by simp) ?_
      refine Ends.setL (by simp) (by simp) ?_
      simp only [State.setv_loc, State.setv_mem, Function.update_apply]
      refine ⟨by simp [t9], ?_⟩
      refine ⟨by simp [t5], by simp [t6], by simp, by simp [tm], j,
        (enc (F S γ 1 (fun _ => 0) j)).toNat, by simp [t9], ?_, by omega, hjW, ?_, ?_⟩
      · simp; omega
      · conv_lhs => rw [hcoe]
        rw [Int.toNat_of_nonneg hen]
      · intro t' ht'
        rcases Nat.lt_succ_iff_lt_or_eq.1 ht' with h' | rfl
        · refine le_trans (hmax t' h') ?_
          rw [hFbt, hcoe]; exact_mod_cast hlt.le
        · exact le_rfl
    · intro hge
      simp [State.setv, Function.update_apply, t7] at hge
      refine Ends.skip' ?_
      simp only [State.setv_loc, State.setv_mem, Function.update_apply]
      refine ⟨by simp [t9], ?_⟩
      refine ⟨by simp [t5], by simp [t6], by simp, by simp [tm], bt, z, by simp [t8], by simp [t7],
        by omega, hbtW, hFbt, ?_⟩
      intro t' ht'
      rcases Nat.lt_succ_iff_lt_or_eq.1 ht' with h' | rfl
      · exact hmax t' h'
      · rw [hFbt]
        induction hF : F S γ 1 (fun _ => 0) t' with
        | bot => exact bot_le
        | coe a =>
          rw [hF] at hge
          simp [enc_coe] at hge
          exact_mod_cast hge
  · simp [forOv]; omega
  · rintro τ ⟨t5, t6, t9, tm, bt, z, t8, t7, hbt, hbtW, hFbt, hmax⟩
    refine Ends.setL (by simp) (by simp [forOv]; omega) ?_
    refine ⟨bt, by simp [t8], hbtW, by rw [hFbt]; exact WithBot.coe_ne_bot, fun t' ht' => hmax t' (by omega), tm⟩

end IntervalMaxCutEPTAS.Impl.F6

namespace IntervalMaxCutEPTAS.Impl

open IntervalMaxCutEPTAS.Scheme Light

theorem specArgmax (P : Program) (hP : P[iArgmax]? = some bodyArgmax) : SpecArgmax P :=
  F6.specArgmax_aux P hP

end IntervalMaxCutEPTAS.Impl
end



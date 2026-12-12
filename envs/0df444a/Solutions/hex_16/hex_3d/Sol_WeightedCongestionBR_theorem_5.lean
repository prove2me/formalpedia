-- Prove2me | solution 1 for WeightedCongestionBR.theorem_5
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-12T14:24:14.735224+00:00
-- url     : https://prove2.me/submissions/4e8c963c-3993-4c0c-a7d6-f1a53b512239

import Mathlib
import Theorems.hex_75.hex_67.Thm_WeightedCongestionBR_theorem_3
import Definitions.hex_7d.hex_53.Def_WeightedCongestionBR_runTime
import Definitions.hex_28.hex_3d.Def_WeightedCongestionBR_IsRatInstance
import Definitions.hex_16.hex_12.Def_WeightedCongestionBR_IsRun
import Definitions.hex_4b.hex_ad.Def_WeightedCongestionBR_sigmaSize
import Definitions.hex_a6.hex_9c.Def_WeightedCongestionBR_numMoves
import Definitions.hex_36.hex_2c.Def_WeightedCongestionBR_moveBound
import Definitions.hex_0f.hex_b4.Def_WeightedCongestionBR_rhoBar
import Definitions.hex_73.hex_be.Def_WeightedCongestionBR_IsGroupEq
import Theorems.hex_97.hex_6e.Thm_WeightedCongestionBR_lemma_2
import Theorems.hex_40.hex_4c.Thm_WeightedCongestionBR_lemma_5
import Theorems.hex_26.hex_4a.Thm_WeightedCongestionBR_lemma_6
import Theorems.hex_50.hex_c6.Thm_WeightedCongestionBR_lemma_7
import Theorems.hex_43.hex_64.Thm_WeightedCongestionBR_lemma_8
import Theorems.hex_41.hex_e6.Thm_WeightedCongestionBR_lemma_10
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
open scoped NNReal
open HarksKlimm.Consistency WeightedCongestionBR
noncomputable section
namespace WC
/- Adaptation of shivm’s weighted smoothness proof, Prove2Me 5ded38ef-deb7-46d4-813e-2c265ecdec0d (Apache-2.0), with an additive slack. -/
noncomputable def gl {n r : ℕ} (G : Game n r) (s : G.Profile) (R : Finset (Fin n)) (e : Fin r) : ℝ :=
  ∑ u ∈ R, if e ∈ (s u).val then (G.demand u : ℝ) else 0

theorem load_eq {n r : ℕ} (G : Game n r) (s : G.Profile) (e : Fin r) :
    ((load G s e : ℝ≥0) : ℝ) = gl G s Finset.univ e := by
  unfold load gl
  rw [NNReal.coe_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  split_ifs <;> simp

theorem gl_split {n r : ℕ} (G : Game n r) (s : G.Profile) (R : Finset (Fin n)) (e : Fin r) :
    gl G s Finset.univ e = gl G s Rᶜ e + gl G s R e := by
  unfold gl
  rw [← Finset.sum_add_sum_compl R]
  ring

theorem gl_nonneg {n r : ℕ} (G : Game n r) (s : G.Profile) (R : Finset (Fin n)) (e : Fin r) :
    0 ≤ gl G s R e := by
  unfold gl
  refine Finset.sum_nonneg (fun u _ => ?_)
  split_ifs
  · exact NNReal.coe_nonneg _
  · exact le_rfl

theorem eval_mono (P : Polynomial ℝ) (hP : ∀ j, 0 ≤ P.coeff j) (a b : ℝ) (ha : 0 ≤ a)
    (hab : a ≤ b) : P.eval a ≤ P.eval b := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  refine Finset.sum_le_sum (fun i _ => ?_)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hab i) (hP i)

theorem swap {n r : ℕ} (G : Game n r) (t : G.Profile) (R : Finset (Fin n)) (F : Fin r → ℝ) :
    ∑ u ∈ R, ∑ e ∈ (t u).val, (G.demand u : ℝ) * F e = ∑ e : Fin r, gl G t R e * F e := by
  unfold gl
  simp_rw [Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  simp_rw [ite_mul, zero_mul]
  rw [Finset.sum_ite_mem_eq]

theorem gl_update_le {n r : ℕ} (G : Game n r) (s : G.Profile) (u : Fin n) (t : G.Strategy u)
    (e : Fin r) (he : e ∈ t.val) :
    gl G (Function.update s u t) Finset.univ e ≤ gl G s Finset.univ e + G.demand u := by
  unfold gl
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), ← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
  have hS : ∑ v ∈ Finset.univ.erase u,
      (if e ∈ (Function.update s u t v).val then (G.demand v : ℝ) else 0) =
      ∑ v ∈ Finset.univ.erase u, (if e ∈ (s v).val then (G.demand v : ℝ) else 0) := by
    refine Finset.sum_congr rfl (fun v hv => ?_)
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hv)]
  rw [hS, Function.update_self, if_pos he]
  have h0 : 0 ≤ (if e ∈ (s u).val then (G.demand u : ℝ) else 0) := by
    split_ifs
    · exact NNReal.coe_nonneg _
    · exact le_rfl
  linarith

theorem demand_le_gl {n r : ℕ} (G : Game n r) (t : G.Profile) (R : Finset (Fin n)) (u : Fin n)
    (hu : u ∈ R) (e : Fin r) (he : e ∈ (t u).val) : (G.demand u : ℝ) ≤ gl G t R e := by
  unfold gl
  have hle := Finset.single_le_sum (f := fun v => if e ∈ (t v).val then (G.demand v : ℝ) else 0)
    (fun v _ => by
      show 0 ≤ (if e ∈ (t v).val then (G.demand v : ℝ) else 0)
      split_ifs
      · exact NNReal.coe_nonneg _
      · exact le_rfl) hu
  simp only [he, ↓reduceIte] at hle
  exact hle

theorem groupCost_eq {n r : ℕ} (G : Game n r) (P : Fin r → Polynomial ℝ)
    (hcost : ∀ e (x : ℝ≥0), G.cost e x = (P e).eval (x : ℝ)) (R : Finset (Fin n)) (t : G.Profile) :
    groupCost G R t = ∑ e : Fin r, gl G t R e * (P e).eval (gl G t Rᶜ e + gl G t R e) := by
  unfold groupCost privateCost
  refine (swap G t R (fun e => G.cost e (load G t e))).trans ?_
  refine Finset.sum_congr rfl (fun e _ => ?_)
  show gl G t R e * G.cost e (load G t e) = _
  rw [hcost e, load_eq, gl_split G t R e]


variable {n r d m : ℕ} {G : Game n r} {sinit : G.Profile}
abbrev θ (d : ℕ) := alphaC d + 1/pConst d
lemma apos (d : ℕ) : 0 < alphaC d := by unfold alphaC; positivity
lemma pbound (hd : 1 ≤ d) : alphaC d + 3 ≤ pConst d := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have h1 : 1 ≤ (4*(d:ℝ))^(d+1) := one_le_pow₀ (by linarith)
  unfold pConst alphaC
  nlinarith [mul_le_mul_of_nonneg_left h1
    (show 0 ≤ (2*(d:ℝ)+3)*(d+1) by positivity)]
lemma pbig (hd : 1 ≤ d) : 4 ≤ pConst d := by
  have h := pbound hd
  unfold alphaC at h; linarith [Nat.cast_nonneg (α := ℝ) d]
lemma ppos (hd : 1 ≤ d) : 0 < pConst d := by linarith [pbig hd]
lemma theta_lb (hd : 1 ≤ d) : 1 ≤ θ d := by
  unfold θ alphaC
  linarith [Nat.cast_nonneg (α := ℝ) d, one_div_pos.mpr (ppos hd)]
lemma theta_ub (hd : 1 ≤ d) : θ d ≤ pConst d := by
  unfold θ
  linarith [pbound hd, (div_le_self (show (0:ℝ) ≤ 1 by norm_num)
    (show 1 ≤ pConst d by linarith [pbig hd]))]
lemma gbig (n d m : ℕ) : 1 ≤ gConst n d m := by
  unfold gConst pConst; exact le_add_of_nonneg_left (by positivity)

lemma costmono (hG : CongestionApproxPNE.IsPolyGame d G) (e : Fin r) :
    Monotone (G.cost e) := by
  obtain ⟨P,_,h,hc⟩ := hG e
  intro x y hxy
  rw [hc,hc]
  exact eval_mono P h _ _ (NNReal.coe_nonneg _) hxy

lemma private_low (hG : CongestionApproxPNE.IsPolyGame d G) (s : G.Profile) (u : Fin n) :
    cmin G ≤ privateCost G s u := by
  unfold cmin privateCost
  refine le_trans (Finset.inf'_le _ (Finset.mem_univ u)) ?_
  refine le_trans (Finset.inf'_le _ (s u).property) ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro e he
  refine mul_le_mul_of_nonneg_left (costmono hG e ?_) (NNReal.coe_nonneg _)
  change (G.demand u : ℝ) ≤ (load G s e : ℝ)
  rw [load_eq]
  exact demand_le_gl G s _ u (Finset.mem_univ u) e he

lemma cmax_upper (s : G.Profile) (u : Fin n) : privateCost G s u ≤ cmax G s :=
  Finset.le_sup' _ (Finset.mem_univ u)
lemma cmax_pos (hG : CongestionApproxPNE.IsPolyGame d G) (hcmin : 0 < cmin G)
    (s : G.Profile) : 0 < cmax G s :=
  hcmin.trans_le ((private_low hG s ⟨0,G.players_pos⟩).trans (cmax_upper s _))

lemma bpos (hG : CongestionApproxPNE.IsPolyGame d G) (hcmin : 0 < cmin G)
    (s : G.Profile) (m i : ℕ) : 0 < bnd G d m s i :=
  div_pos (cmax_pos hG hcmin _) (pow_pos (lt_of_lt_of_le zero_lt_one (gbig _ _ _)) _)

lemma bmono (hG : CongestionApproxPNE.IsPolyGame d G) (hcmin : 0 < cmin G)
    (s : G.Profile) (m : ℕ) : Antitone (bnd G d m s) := by
  intro i j h
  exact div_le_div_of_nonneg_left (cmax_pos hG hcmin _).le
    (pow_pos (lt_of_lt_of_le zero_lt_one (gbig _ _ _)) _) (pow_le_pow_right₀ (gbig _ _ _) h)

lemma bstep (s : G.Profile) (d m i : ℕ) :
    bnd G d m s (i+1) * gConst n d m = bnd G d m s i := by
  unfold bnd; rw [pow_succ,← div_div,div_mul_cancel₀ _ (by linarith [gbig n d m])]

lemma strong_improve {ρ : ℝ} (hρ : 0 ≤ ρ) {s : G.Profile} {u : Fin n} {t : G.Strategy u}
    (h : HasRhoMove G ρ s u) (ht : IsBestResponse G s u t) :
    ρ * privateCost G (Function.update s u t) u < privateCost G s u := by
  obtain ⟨t',h'⟩ := h
  exact (mul_le_mul_of_nonneg_left (ht t') hρ).trans_lt h'

lemma move_data (hd : 1 ≤ d) (hG : CongestionApproxPNE.IsPolyGame d G) (hcmin : 0 < cmin G)
    {c c' : Config G} (h : AlgStep G d m sinit c c') (he : c'.phase = c.phase) :
    c'.F = c.F ∧ ∃ u : Fin n, ∃ t : G.Strategy u,
    (c.phase ≠ 0 → u ∉ c.F) ∧ c'.s = Function.update c.s u t ∧ c.s u ≠ c'.s u ∧
    bnd G d m sinit (c.phase+1) ≤ privateCost G c.s u ∧
    θ d * privateCost G c'.s u < privateCost G c.s u ∧
    (c.phase ≠ 0 → privateCost G c'.s u ≤ bnd G d m sinit c.phase ∨
      pConst d * privateCost G c'.s u < privateCost G c.s u) := by
  have hp := ppos hd
  have hθ := theta_lb hd
  have hneq (s : G.Profile) (u : Fin n) (t : G.Strategy u)
      (h : θ d * privateCost G (Function.update s u t) u < privateCost G s u) :
      s u ≠ (Function.update s u t) u := by
    rw [Function.update_self]
    rintro rfl
    rw [Function.update_eq_self] at h
    exact (not_lt.mpr (le_mul_of_one_le_left (hcmin.le.trans (private_low hG s u)) hθ)) h
  cases h with
  | move0 u t hz hb h ht =>
    have hs := strong_improve (by linarith : 0 ≤ θ d) h ht
    refine ⟨rfl,u,t,fun h => False.elim (h hz),rfl,hneq _ _ _ hs,by simpa [hz] using hb,hs,fun h => False.elim (h hz)⟩
  | end0 hz _ => simp [hz] at he
  | endI _ _ _ => simp at he
  | moveI u t _ _ hu h ht =>
    refine ⟨rfl,u,t,fun _ => hu,rfl,?_⟩
    rcases h with ⟨hb,hb',h⟩ | ⟨hb,h⟩
    · have hs := strong_improve (by linarith : 0 ≤ θ d) h ht
      have hn := hcmin.le.trans (private_low hG (Function.update c.s u t) u)
      exact ⟨hneq _ _ _ hs,hb,hs,fun _ => Or.inl
        ((le_mul_of_one_le_left hn hθ).trans (hs.trans hb').le)⟩
    · have hs := strong_improve hp.le h ht
      have hn := hcmin.le.trans (private_low hG (Function.update c.s u t) u)
      have hl := (mul_le_mul_of_nonneg_right (theta_ub hd) hn).trans_lt hs
      exact ⟨hneq _ _ _ hl,(bmono hG hcmin sinit m (Nat.le_succ _)).trans hb,hl, fun _ => Or.inr hs⟩
lemma last_mem {α : Type} {l : List α} {a : α} (h : l.getLast? = some a) : a ∈ l := by
  obtain ⟨k,rfl⟩ := List.getLast?_eq_some_iff.mp h; simp


lemma fixed_prefix (hd : 1 ≤ d) (hG : CongestionApproxPNE.IsPolyGame d G)
    (hcmin : 0 < cmin G) {a b : Config G} (l : List (Config G)) (hc : l.IsChain (AlgStep G d m sinit))
    (hp : ∀ y ∈ l, y.phase = a.phase) (hs : l.head? = some a) (he : l.getLast? = some b) :
    b.F = a.F := by
  induction l using List.reverseRecOn generalizing b with
  | nil => simp at hs
  | append_singleton l z ih =>
    simp at he; subst z
    by_cases hl : l = []
    · subst l; simp at hs; rw [hs]
    have hlast := List.getLast?_eq_getLast hl
    rw [List.head?_append_of_ne_nil _ hl] at hs
    obtain ⟨h1,_,h2⟩ := List.isChain_append.mp hc
    have h3 := h2 _ hlast b rfl
    have h4 := (hp b (by simp)).trans (hp _ (List.mem_append_left _ (last_mem hlast))).symm
    exact (move_data hd hG hcmin h3 h4).1.trans
      (ih h1 (fun y hy => hp _ (List.mem_append_left _ hy)) hs hlast)
def Start (G : Game n r) (d m : ℕ) (s : G.Profile) (c : Config G) :=
  c = ⟨0,s,∅⟩ ∨ ∃ p, Reach G d m s p ∧ AlgStep G d m s p c ∧ c.phase = p.phase + 1

lemma dichotomy {a b : Config G} (h : AlgStep G d m sinit a b) :
    b.phase = a.phase ∨ b.phase = a.phase + 1 := by
  cases h <;> simp_all

lemma end_data {a b : Config G} (h : AlgStep G d m sinit a b)
    (he : b.phase = a.phase + 1) (hm : 1 ≤ m) :
    b.phase ≤ m ∧ b.s = a.s ∧ a.F ⊆ b.F := by
  cases h
  · simp at he
  · exact ⟨hm,rfl,Finset.Subset.refl _⟩
  · simp at he
  · exact ⟨by assumption,rfl,Finset.subset_union_left⟩

lemma singleton_prefix {a : Config G} (h : Start G d m sinit a) :
    PhasePrefix G d m sinit [a] :=
  ⟨a,[],rfl,h,List.IsChain.singleton _,by simp⟩

lemma extend_prefix {l : List (Config G)} {a b : Config G} (hl : PhasePrefix G d m sinit l)
    (ha : l.getLast? = some a) (h : AlgStep G d m sinit a b) (he : b.phase = a.phase) :
    PhasePrefix G d m sinit (l ++ [b]) := by
  obtain ⟨z,rest,e,hi,hc,hp⟩ := hl
  refine ⟨z,rest ++ [b],by simp [e],hi,?_,?_⟩
  · exact hc.append (List.IsChain.singleton _) (by simpa [ha] using h)
  intro v hv
  rcases List.mem_append.mp hv with h'|h'
  · exact hp _ h'
  replace h' := List.mem_singleton.mp h'
  rw [h',he,hp _ (last_mem ha)]

lemma prefix_head_phase {l : List (Config G)} {a b : Config G} (hl : PhasePrefix G d m sinit l)
    (ha : l.head? = some a) (hb : l.getLast? = some b) : b.phase = a.phase := by
  obtain ⟨z,rest,e,_,_,hp⟩ := hl
  rw [e,List.head?_cons,Option.some.injEq] at ha
  rw [← ha]; exact hp _ (last_mem hb)

lemma stuck {a b : Config G} (hm : 1 ≤ m) (ha : a.phase = m) (h : AlgStep G d m sinit a b) :
    False := by cases h <;> omega

lemma at_end {a c : Config G} (hm : 1 ≤ m) (ha : a.phase = m)
    (h : Relation.ReflTransGen (AlgStep G d m sinit) a c) : c = a := by
  rcases Relation.ReflTransGen.cases_head h with h|⟨b,h,_⟩
  · exact h.symm
  · exact (stuck hm ha h).elim

lemma phase_induction (hm : 1 ≤ m) (P : Config G → Prop)
    {a c : Config G} (ha : Start G d m sinit a) (hra : Reach G d m sinit a) (h0 : P a)
    (hc : Relation.ReflTransGen (AlgStep G d m sinit) a c) (he : c.phase = m)
    (hstep : ∀ (l : List (Config G)) (z y w : Config G), PhasePrefix G d m sinit l →
      l.head? = some z → l.getLast? = some y → Reach G d m sinit y →
      AlgStep G d m sinit y w → w.phase = y.phase+1 → P z → P w) : P c := by
  suffices ∃ (l : List (Config G)) (z : Config G), PhasePrefix G d m sinit l ∧ l.head? = some z ∧
      l.getLast? = some c ∧ P z ∧ (c.phase = m → z = c) by
    obtain ⟨_,z,_,_,_,hp,hz⟩ := this
    exact hz he ▸ hp
  clear he
  induction hc with
  | refl => exact ⟨[a],a,singleton_prefix ha,rfl,rfl,h0,fun _ => rfl⟩
  | @tail b w h hbw ih =>
    obtain ⟨l,z,hl,hz,hb,hp,_⟩ := ih
    rcases dichotomy hbw with hh|hh
    · exact ⟨l ++ [w],z,extend_prefix hl hb hbw hh,
        by rw [List.head?_append_of_ne_nil _ (by intro e; simp [e] at hb),hz],
        by simp,hp,fun hw => (stuck hm (hh.symm.trans hw) hbw).elim⟩
    · have hr := Relation.ReflTransGen.trans hra h
      exact ⟨[w],w,singleton_prefix (.inr ⟨b,hr,hbw,hh⟩),rfl,rfl,
        hstep l z b w hl hz hb hr hbw hh hp,fun _ => rfl⟩

def eps (d m : ℕ) := 1 / ((m:ℝ)*(1+pConst d))
def budget (G : Game n r) (d m : ℕ) (s : G.Profile) (i : ℕ) :=
  bnd G d m s i * gConst n d m / (pConst d)^2

lemma eps_pos (hd : 1 ≤ d) (hm : 1 ≤ m) : 0 < eps d m := by
  have := ppos hd; unfold eps; positivity

lemma infl (hd : 1 ≤ d) (hm : 1 ≤ m) {k : ℕ} (hk : k ≤ m) :
    (1+eps d m)^k ≤ 1 + 1/pConst d := by
  have hp := ppos hd
  have hpos := eps_pos hd hm
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have he : eps d m ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < (m:ℝ)*(1+pConst d))).mpr
    nlinarith
  have hber := one_add_mul_le_pow (show (-2:ℝ) ≤ -eps d m by linarith) m
  have hmul : (m:ℝ)*eps d m = 1/(1+pConst d) := by unfold eps; field_simp
  have hh : pConst d / (1+pConst d) ≤ (1 + -eps d m)^m := by
    rw [show pConst d / (1+pConst d) = 1 - (m:ℝ) * eps d m by rw [hmul]; field_simp; ring]
    linarith
  apply le_trans (pow_le_pow_right₀ (show 1 ≤ 1+eps d m by linarith) hk)
  apply le_of_mul_le_mul_right _ (show 0 < pConst d / (1+pConst d) by positivity)
  calc
    _ ≤ (1+eps d m)^m * (1 + -eps d m)^m := by gcongr
    _ ≤ 1 := by rw [← mul_pow]; exact pow_le_one₀
                    (mul_nonneg (by linarith) (by linarith)) (by nlinarith [sq_nonneg (eps d m)])
    _ = _ := by field_simp; ring

lemma budget_eq (hd : 1 ≤ d) (hm : 1 ≤ m) (s : G.Profile) (i : ℕ) :
    (1+1/eps d m)^d * (d:ℝ)^d * (n * pConst d * bnd G d m s i) =
    budget G d m s i - budget G d m s (i+1) := by
  have hp := ppos hd
  unfold budget
  rw [bstep]
  have he : 1 / eps d m = (m:ℝ)*(1+pConst d) := by simp [eps]
  rw [he,gConst]
  field_simp
  ring

lemma budget_nonneg (hG : CongestionApproxPNE.IsPolyGame d G) (hcmin : 0 < cmin G)
    (m i : ℕ) (s : G.Profile) : 0 ≤ budget G d m s i :=
  div_nonneg (mul_nonneg (bpos hG hcmin _ _ _).le (zero_le_one.trans (gbig _ _ _))) (sq_nonneg _)

lemma fix_info (hd : 1 ≤ d) (hG : CongestionApproxPNE.IsPolyGame d G)
    (hcmin : 0 < cmin G) {a b : Config G}
    (h : AlgStep G d m sinit a b) (he : b.phase = a.phase+1)
    (u : Fin n) (hfix : u ∉ a.F ∧ u ∈ b.F) :
    budget G d m sinit b.phase ≤ privateCost G b.s u / pConst d ^ 2 ∧
    ∀ t : G.Strategy u, privateCost G b.s u ≤ pConst d * privateCost G (Function.update b.s u t) u := by
  cases h with
  | move0 _ _ _ _ _ _ => simp at he
  | end0 _ _ => exact (hfix.1 hfix.2).elim
  | moveI _ _ _ _ _ _ _ => simp at he
  | endI _ _ hx =>
    obtain ⟨hu,hb⟩ := hfix
    simp only [Finset.mem_union,Finset.mem_filter,Finset.mem_univ,hu,false_or,true_and,not_false_eq_true] at hb
    refine ⟨?_,fun t => le_of_not_gt (fun hn => hx u hu (Or.inr ⟨hb,t,hn⟩))⟩
    simp only [budget,bstep]
    exact div_le_div_of_nonneg_right hb (sq_nonneg _)
lemma upper_final {p x y B D F : ℝ} (hp : 4 ≤ p) (hx : 0 ≤ x) (hB : B ≤ x/p^2)
    (hD : 0 ≤ D) (hF : F ≤ 1+1/p) (hF' : 0 ≤ F) (h : y + D ≤ F * (x+B)) :
    y ≤ (1 + 3/p)*x := by
  have hp' : 0 < p := by linarith
  calc
    y ≤ F * (x+B) := by linarith
    _ ≤ F * (x+x/p^2) := by gcongr
    _ ≤ (1+1/p) * (x+x/p^2) := by gcongr
    _ ≤ _ := by
      rw [show x + x/p^2 = (1+1/p^2)*x by ring,← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ hx
      field_simp
      nlinarith

lemma lower_final {p x y B D F : ℝ} (hp : 4 ≤ p) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hB : B ≤ x/p) (hD : 0 ≤ D) (hF : F ≤ 1+1/p) (hF' : 0 ≤ F)
    (h : x ≤ F*y + (1+1/p)*(B-D)) :
    (1 - 2/p)*x ≤ y := by
  have hp' : 0 < p := by linarith
  have h' : x ≤ (1+1/p)*(y+x/p) := by
    have hs := mul_le_mul_of_nonneg_right hF hy
    have hb := mul_le_mul_of_nonneg_left hB (show 0 ≤ 1+1/p by positivity)
    linarith [mul_nonneg (show 0 ≤ 1 + 1/p by positivity) hD]
  apply le_of_mul_le_mul_left _ (show 0 < 1+1/p by positivity)
  have hc : (1+1/p)*(1-2/p) + (1+1/p)*(1/p) ≤ 1 := by field_simp; nlinarith
  rw [show x/p = (1/p)*x by ring] at h'
  linarith [mul_le_mul_of_nonneg_right hc hx]

lemma drift (hd : 1 ≤ d) (hG : CongestionApproxPNE.IsPolyGame d G)
    (hw : ∀ u, 1 ≤ G.demand u) (hm : 1 ≤ m) (hcmin : 0 < cmin G)
    (hratio : cmax G sinit / cmin G ≤ gConst n d m ^ m)
    {cprev cj cf : Config G} (hprev : Reach G d m sinit cprev) (hstep : AlgStep G d m sinit cprev cj)
    (hend : cj.phase = cprev.phase + 1) (hcf : Relation.ReflTransGen (AlgStep G d m sinit) cj cf)
    (hfm : cf.phase = m) (u : Fin n)
    (hfix : (u ∉ cprev.F ∧ u ∈ cj.F) ∨
      (cj.phase = m ∧ u ∉ cj.F ∧ bnd G d m sinit m ≤ privateCost G cj.s u)) :
    privateCost G cf.s u ≤ (1 + 3 / pConst d) * privateCost G cj.s u ∧
      ∀ t : G.Strategy u,
        (1 - 2 / pConst d) * privateCost G (Function.update cj.s u t) u ≤
          privateCost G (Function.update cf.s u t) u := by
  have hp := ppos hd
  have he := eps_pos hd hm
  have ha : 0 < 1 + eps d m := by linarith
  have nn (s : G.Profile) := hcmin.le.trans (private_low hG s u)
  rcases hfix with hfix|⟨hj,-,-⟩
  case inr =>
    rw [at_end hm hj hcf]
    exact ⟨le_mul_of_one_le_left (nn _) (le_add_of_nonneg_right (by positivity)),
      fun t => mul_le_of_le_one_left (nn _) (sub_le_self _ (by positivity))⟩
  obtain ⟨hB,hcost⟩ := fix_info hd hG hcmin hstep hend u hfix
  let B := budget G d m sinit
  let A (z : Config G) := (1+eps d m)^(z.phase-cj.phase)
  let dev (z : Config G) (t : G.Strategy u) := privateCost G (Function.update z.s u t) u
  let P (z : Config G) := u ∈ z.F ∧ cj.phase ≤ z.phase ∧
    privateCost G z.s u + B z.phase ≤ A z * (privateCost G cj.s u + B cj.phase) ∧
    ∀ t, dev cj t ≤ A z * dev z t + (1+1/pConst d)*(B cj.phase-B z.phase)
  have h0 : P cj := by
    refine ⟨hfix.2,le_rfl,by simp [A],fun t => ?_⟩
    simp [A]
  have hcf' : P cf := by
    refine phase_induction hm P (.inr ⟨cprev,hprev,hstep,hend⟩)
      (Relation.ReflTransGen.tail hprev hstep) h0 hcf hfm ?_
    intro l z y w hl hz hy _ hyw hi hP
    obtain ⟨hu,hzj,hup,hlo⟩ := hP
    have hzy := prefix_head_phase hl hz hy
    have hwi : w.phase = z.phase + 1 := hi.trans (congrArg Nat.succ hzy)
    have hzi : 1 ≤ z.phase := by omega
    obtain ⟨hwm,hws,hf⟩ := end_data hyw hi hm
    have huy : u ∈ y.F := by
      obtain ⟨z',rest,hz',_,hchain,hphase⟩ := hl
      have e : z' = z := by simpa [hz'] using hz
      subst z'
      rw [fixed_prefix hd hG hcmin l hchain hphase hz hy]; exact hu
    have hr : PhaseRun G d m sinit l := ⟨hl,y,w,hy,hyw,hi⟩
    obtain ⟨hc,hdv⟩ := lemma_10 G d m sinit hd hG hw hm hcmin hratio l z y hr hz hy u hu _ he
    have hk := theorem_3 G d m sinit hd hG hw hm hcmin hratio l z hl hz hzi
    have ht := mul_le_mul_of_nonneg_left hk
      (show 0 ≤ (1+1/eps d m)^d * (d:ℝ)^d by positivity)
    rw [budget_eq hd hm, ← hwi] at ht
    change _ ≤ B z.phase - B w.phase at ht
    have hA : A w = A z * (1+eps d m) := by
      unfold A; rw [show w.phase-cj.phase = z.phase-cj.phase+1 by omega,pow_succ]
    refine ⟨hf huy,by omega,?_,fun t => ?_⟩
    · rw [hws,hA]
      have hBz : 0 ≤ B z.phase := budget_nonneg hG hcmin _ _ _
      linarith [mul_le_mul_of_nonneg_left hup ha.le,mul_nonneg he.le hBz]
    · have hh := hdv t
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← sub_div, div_le_iff₀ ha] at hh
      have hn : dev z t ≤ (1+eps d m)*dev w t + (B z.phase - B w.phase) := by
        unfold dev; rw [hws]
        linarith
      have hB : B w.phase ≤ B z.phase := by
        unfold B budget
        gcongr
        · linarith [gbig n d m]
        · exact bmono hG hcmin _ _ (by omega)
      have hF : A z ≤ 1 + 1/pConst d := infl hd hm (by omega)
      rw [hA]
      linarith [hlo t,mul_le_mul_of_nonneg_left hn (show 0 ≤ A z by unfold A; positivity),
        mul_le_mul_of_nonneg_right hF (sub_nonneg.mpr hB)]
  obtain ⟨_,_,hup,hlo⟩ := hcf'
  have hF : A cf ≤ 1 + 1/pConst d := infl hd hm (by omega)
  have hF' : 0 ≤ A cf := by unfold A; positivity
  have hD : 0 ≤ B cf.phase := budget_nonneg hG hcmin _ _ _
  refine ⟨upper_final (pbig hd) (nn _) hB hD hF hF' hup,fun t =>
    lower_final (pbig hd) (nn _) (nn _) ?_ hD hF hF' (hlo t)⟩
  apply hB.trans
  field_simp
  simpa [mul_comm] using hcost t

end WC
end

open WC
theorem solution {n r : ℕ} (G : Game n r) (d m : ℕ) (sinit : G.Profile) (hd : 1 ≤ d)
    (hG : CongestionApproxPNE.IsPolyGame d G) (hw : ∀ u, 1 ≤ G.demand u) (hm : 1 ≤ m)
    (hcmin : 0 < cmin G) (hratio : cmax G sinit / cmin G ≤ gConst n d m ^ m)
    (cprev cj cf : Config G) (hprev : Reach G d m sinit cprev) (hstep : AlgStep G d m sinit cprev cj)
    (hend : cj.phase = cprev.phase + 1) (hcf : Relation.ReflTransGen (AlgStep G d m sinit) cj cf)
    (hfm : cf.phase = m) (u : Fin n)
    (hfix : (u ∉ cprev.F ∧ u ∈ cj.F) ∨
      (cj.phase = m ∧ u ∉ cj.F ∧ bnd G d m sinit m ≤ privateCost G cj.s u)) :
    privateCost G cf.s u ≤ (1 + 3 / pConst d) * privateCost G cj.s u ∧
      ∀ t : G.Strategy u,
        (1 - 2 / pConst d) * privateCost G (Function.update cj.s u t) u ≤
          privateCost G (Function.update cf.s u t) u := by exact drift hd hG hw hm hcmin hratio hprev hstep hend hcf hfm u hfix

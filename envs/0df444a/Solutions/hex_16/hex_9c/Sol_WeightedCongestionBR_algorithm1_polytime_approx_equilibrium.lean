-- Prove2me | solution 1 for WeightedCongestionBR.algorithm1_polytime_approx_equilibrium
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-12T14:34:17.271669+00:00
-- url     : https://prove2.me/submissions/96ee436a-66d6-40a1-b653-73e57d711cfa

import Mathlib
import Theorems.hex_75.hex_67.Thm_WeightedCongestionBR_theorem_3
import Theorems.hex_16.hex_3d.Thm_WeightedCongestionBR_theorem_5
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
/- Load identities adapted from shivm’s weighted smoothness proof, Prove2Me 5ded38ef-deb7-46d4-813e-2c265ecdec0d (Apache-2.0). -/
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
lemma zip_extend {α : Type} {l : List α} {a : α} (b : α) (h : l.getLast? = some a) :
    (l ++ [b]).zip (l ++ [b]).tail = l.zip l.tail ++ [(a,b)] := by
  obtain ⟨l,rfl⟩ := List.getLast?_eq_some_iff.mp h
  induction l with
  | nil => rfl
  | cons u l ih =>
    cases l with
    | nil => rfl
    | cons v l =>
      simp only [List.cons_append,List.tail_cons,List.zip_cons_cons] at *
      rw [ih h]

lemma movers_extend {l : List (Config G)} {a a' : Config G}
    (h : l.getLast? = some a) {u : Fin n} {t : G.Strategy u}
    (he : a'.s = Function.update a.s u t) (hne : a.s u ≠ a'.s u) :
    cfgMovers (l ++ [a']) = insert u (cfgMovers l) := by
  classical
  unfold cfgMovers
  rw [zip_extend _ h]
  ext v
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,List.mem_append,
    List.mem_singleton,or_and_right,exists_or,exists_eq_left]
  by_cases hv : v = u
  · subst v; simp [hne]
  · simp [he,Function.update_of_ne hv,hv]

def charge (b p a : ℝ) (x : ℝ) := (p-a) * max (x-b) 0

lemma charge_nonneg (hd : 1 ≤ d) (x b : ℝ) : 0 ≤ charge b (pConst d) (alphaC d) x :=
  mul_nonneg (by linarith [pbound hd]) (le_max_right _ _)

lemma pay (hd : 1 ≤ d) {b x y z : ℝ} (hb : 0 ≤ b) (hy : 0 ≤ y) (hx : (alphaC d + 1/pConst d) * y < x)
    (hc : y ≤ b ∨ pConst d * y < x) (hz : x - alphaC d * y ≤ z) :
    charge b (pConst d) (alphaC d) y ≤ z := by
  have hp := ppos hd
  have hn := mul_nonneg (one_div_pos.mpr hp).le hy
  have hz' : 0 ≤ z := by linarith
  unfold charge
  rw [mul_max_of_nonneg _ _ (show 0 ≤ pConst d - alphaC d by linarith [pbound hd]),mul_zero]
  refine max_le ?_ hz'
  rcases hc with h|h
  · exact (mul_nonpos_of_nonneg_of_nonpos (by linarith [pbound hd]) (by linarith)).trans hz'
  · nlinarith [mul_nonneg (show 0 ≤ pConst d - alphaC d by linarith [pbound hd]) hb]

lemma sum_update (hd : 1 ≤ d) (f : Fin n → ℝ) (b y : ℝ) (u : Fin n) (R : Finset (Fin n)) :
    ∑ v ∈ R, charge b (pConst d) (alphaC d) (Function.update f u y v) ≤
      (∑ v ∈ R, charge b (pConst d) (alphaC d) (f v)) + charge b (pConst d) (alphaC d) y := by
  classical
  let ch := charge b (pConst d) (alphaC d)
  calc
    _ ≤ ∑ v ∈ R, (ch (f v) + if v = u then ch y else 0) := by
      refine Finset.sum_le_sum fun v _ => ?_
      by_cases h : v = u
      · subst v
        simp only [Function.update_self,if_true]
        exact le_add_of_nonneg_left (charge_nonneg hd _ _)
      · simp [Function.update_of_ne h,h,ch]
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,Finset.sum_ite_eq']
      split
      · exact le_rfl
      · exact add_le_add le_rfl (charge_nonneg hd _ _)


abbrev Trail (G : Game n r) := List (Σ u : Fin n, G.Strategy u)
lemma last_mem {α : Type} {l : List α} {a : α} (h : l.getLast? = some a) : a ∈ l := by
  obtain ⟨k,rfl⟩ := List.getLast?_eq_some_iff.mp h; simp

lemma drop_floor {x y z B : ℝ} (hd : 1 ≤ d) (h : θ d * y < x)
    (hz : x - alphaC d * y ≤ z) (hb : B ≤ x) : B ≤ (alphaC d * pConst d+1) * z := by
  have hp := ppos hd
  have ha := apos d
  unfold θ at h
  have h' := mul_lt_mul_of_pos_left h hp
  field_simp at h
  have hh := mul_le_mul_of_nonneg_left hz (show 0 ≤ alphaC d * pConst d+1 by positivity)
  nlinarith [mul_lt_mul_of_pos_left h ha]

lemma prefix_data (hd : 1 ≤ d) (hG : CongestionApproxPNE.IsPolyGame d G)
    (hw : ∀ u, 1 ≤ G.demand u) (hcmin : 0 < cmin G)
    (l : List (Config G)) (c : Config G) (hl : l.IsChain (AlgStep G d m sinit))
    (hc : l.head? = some c) (hs : ∀ a ∈ l, a.phase = c.phase)
    (R : Finset (Fin n)) (hR : cfgMovers l ⊆ R) :
    ∃ a : Config G, l.getLast? = some a ∧ a.F = c.F ∧
      (∀ u ∉ cfgMovers l, c.s u = a.s u) ∧
      ((l.length:ℝ) - 1) * bnd G d m sinit (c.phase+1) ≤
        (alphaC d * pConst d + 1) * (partialPot G R c.s - partialPot G R a.s) ∧
      (c.phase ≠ 0 → (∀ u ∈ cfgMovers l, u ∉ c.F) ∧
        ∃ mv : Trail G, (mv.map Sigma.fst).toFinset = cfgMovers l ∧ (runCosts G c.s mv).1 = a.s ∧
          ∑ v ∈ R, charge (bnd G d m sinit c.phase) (pConst d) (alphaC d)
            ((runCosts G c.s mv).2 v) ≤ partialPot G R c.s - partialPot G R a.s) := by
  classical
  induction l using List.reverseRecOn with
  | nil => simp at hc
  | append_singleton l a ih =>
    by_cases he : l = []
    · subst l
      simp only [List.nil_append,List.head?_cons,Option.some.injEq] at hc
      subst a
      have hb := bpos hG hcmin sinit m c.phase
      refine ⟨c,rfl,rfl,fun u _ => rfl,by simp,fun h => ?_⟩
      exact ⟨by simp [cfgMovers],[],by simp [cfgMovers],rfl,
        by simp [runCosts,charge,max_eq_right (neg_nonpos.mpr hb.le)]⟩
    rw [List.head?_append_of_ne_nil _ he] at hc
    obtain ⟨hl',_,hb⟩ := List.isChain_append.mp hl
    let b := l.getLast he
    have hlast : l.getLast? = some b := List.getLast?_eq_getLast he
    have hba : AlgStep G d m sinit b a := hb b hlast a rfl
    have hbp := hs b (List.mem_append_left _ (last_mem hlast))
    have hap := hs a (by simp)
    obtain ⟨hf,u,t,hu,heq,hne,hlo,hi,hcond⟩ := move_data hd hG hcmin hba (hap.trans hbp.symm)
    have hmv := movers_extend hlast heq hne
    rw [hmv] at hR ⊢
    obtain ⟨huR,hR'⟩ := Finset.insert_subset_iff.mp hR
    obtain ⟨b',hb',hF,hout,hlen,hpos⟩ := ih hl' hc
      (fun y hy => hs y (List.mem_append_left _ hy)) hR'
    have eb : b' = b := Option.some.inj (hb'.symm.trans hlast)
    subst b'
    have hstep := lemma_6 G d hd hG hw u R huR b.s a.s (fun v hv => by
      rw [heq,Function.update_of_ne hv])
    refine ⟨a,by simp, hf.trans hF,?_,?_,fun h => ?_⟩
    · intro v hv
      simp only [Finset.mem_insert,not_or] at hv
      rw [hout v hv.2,heq,Function.update_of_ne hv.1]
    · rw [hbp] at hlo
      simp only [List.length_append,List.length_singleton,Nat.cast_add,Nat.cast_one]
      linarith [drop_floor hd hi hstep hlo]
    · obtain ⟨ha,mv,hmap,hmv',hsum⟩ := hpos h
      have hb0 : b.phase ≠ 0 := hbp.symm ▸ h
      refine ⟨?_,mv ++ [⟨u,t⟩],by simp [hmap],?_,?_⟩
      · intro v hv
        rcases Finset.mem_insert.mp hv with rfl|hv
        · rw [← hF]; exact hu hb0
        · exact ha v hv
      · unfold runCosts at hmv' ⊢
        simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,hmv']
        exact heq.symm
      · have e : (runCosts G c.s (mv ++ [⟨u,t⟩])).2 =
            Function.update (runCosts G c.s mv).2 u (privateCost G a.s u) := by
          unfold runCosts at hmv' ⊢
          simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,hmv',heq]
        rw [e]
        refine le_trans (sum_update hd _ _ _ _ _) ?_
        rw [← hbp]
        rw [← hbp] at hsum
        linarith [pay hd (bpos hG hcmin sinit m b.phase).le
          (hcmin.le.trans (private_low hG a.s u)) hi (hcond hb0) hstep]

lemma closed_phase {c0 c : Config G} (h : AlgStep G d m sinit c0 c)
    (he : c.phase = c0.phase + 1) {u : Fin n} (hu : u ∉ c.F)
    (hb : bnd G d m sinit c.phase ≤ privateCost G c.s u) :
    ¬ HasRhoMove G (θ d) c.s u := by
  intro hm
  cases h with
  | move0 _ _ _ _ _ _ => simp at he
  | end0 _ h => exact h u ⟨hb,hm⟩
  | moveI _ _ _ _ _ _ _ => simp at he
  | endI _ _ h =>
    simp only [Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and,not_or] at hu
    exact h u hu.1 (Or.inl ⟨hb,lt_of_not_ge (fun h => hu.2 ⟨hu.1,h⟩),hm⟩)

lemma group_nn (hG : CongestionApproxPNE.IsPolyGame d G)
    (hcmin : 0 < cmin G) (R : Finset (Fin n)) (s : G.Profile) :
    0 ≤ groupCost G R s := Finset.sum_nonneg (fun u _ => hcmin.le.trans (private_low hG s u))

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

def budget (G : Game n r) (d m : ℕ) (s : G.Profile) (i : ℕ) :=
  bnd G d m s i * gConst n d m / (pConst d)^2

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
def chunk (n d m i : ℕ) := (n:ℝ) * (if i = 0 then alphaC d else pConst d)
def cap (n d m i : ℕ) := chunk n d m i * gConst n d m * (alphaC d*pConst d+1)
def total (n d m i : ℕ) := if i = 0 then (0:ℝ) else cap n d m 0 + ((i:ℝ)-1)*cap n d m 1

lemma cap_nonneg (hd : 1 ≤ d) (i : ℕ) : 0 ≤ cap n d m i := by
  have := apos d; have := ppos hd
  have hg : 0 < gConst n d m := by linarith [gbig n d m]
  unfold cap chunk; split <;> positivity

lemma total_step (i : ℕ) : total n d m (i+1) = total n d m i + cap n d m i := by
  by_cases h : i = 0
  · simp [h,total]
  simp [total,h,cap,chunk]; ring

lemma total_mono (hd : 1 ≤ d) : Monotone (total n d m) :=
  monotone_nat_of_le_succ (fun i => by rw [total_step]; exact le_add_of_nonneg_right (cap_nonneg hd i))

lemma total_eq (hm : 1 ≤ m) : total n d m m = moveBound n m d := by
  simp [total,show m ≠ 0 by omega,cap,chunk,moveBound]; ring

lemma single_phase (hd : 1 ≤ d) (hG : CongestionApproxPNE.IsPolyGame d G)
    (hw : ∀ u, 1 ≤ G.demand u) (hm : 1 ≤ m) (hcmin : 0 < cmin G)
    (hratio : cmax G sinit / cmin G ≤ gConst n d m ^ m)
    (l : List (Config G)) (b : Config G) (hl : PhasePrefix G d m sinit l)
    (hc : l.getLast? = some b) :
    (l.length:ℝ) - 1 ≤ cap n d m b.phase := by
  obtain ⟨z,rest,he,hbeg,hchain,hs⟩ := id hl
  have hhead : l.head? = some z := by simp [he]
  have hb := hs _ (last_mem hc)
  rw [hb]
  let R := cfgMovers l
  obtain ⟨a,ha,_,_,hlen,_⟩ := prefix_data hd hG hw hcmin l z hchain hhead hs R (Finset.Subset.refl _)
  have hnn := (group_nn hG hcmin R a.s).trans (lemma_5 G d hd hG hw R a.s).1
  have hub : partialPot G R z.s ≤ chunk n d m z.phase * bnd G d m sinit z.phase := by
    by_cases hz : z.phase = 0
    · rcases hbeg with rfl|⟨c0,_,_,hend⟩
      · apply (lemma_5 G d hd hG hw R sinit).2.trans
        have hcost : groupCost G R sinit ≤ n * cmax G sinit := by
          calc
            _ ≤ ∑ _u ∈ R, cmax G sinit := Finset.sum_le_sum (fun u _ => cmax_upper _ u)
            _ ≤ _ := by
              rw [Finset.sum_const,nsmul_eq_mul]
              exact mul_le_mul_of_nonneg_right
                (by exact_mod_cast (Finset.card_le_univ R).trans_eq (Fintype.card_fin n))
                (cmax_pos hG hcmin _).le
        simp only [chunk,bnd,if_true,pow_zero,div_one]
        linarith [mul_le_mul_of_nonneg_left hcost (apos d).le]
      · omega
    simpa only [chunk,if_neg hz] using theorem_3 G d m sinit hd hG hw hm hcmin hratio l z hl hhead (by omega)
  apply le_of_mul_le_mul_right _ (bpos hG hcmin sinit m (z.phase+1))
  calc
    _ ≤ _ := hlen
    _ ≤ (alphaC d * pConst d + 1) * (chunk n d m z.phase * bnd G d m sinit z.phase) := by
      apply mul_le_mul_of_nonneg_left (by linarith)
      have := apos d; have := ppos hd; positivity
    _ = _ := by
      unfold cap; conv_lhs => rw [← bstep sinit d m z.phase]
      ring

lemma num_extend {l : List (Config G)} {a : Config G} (b : Config G) (h : l.getLast? = some a) :
    numMoves (l ++ [b]) = numMoves l + if a.phase = b.phase then 1 else 0 := by
  unfold numMoves
  rw [zip_extend _ h,List.filter_append,List.length_append]
  by_cases hh : a.phase = b.phase <;> simp [hh]

lemma run_info (hd : 1 ≤ d) (hG : CongestionApproxPNE.IsPolyGame d G)
    (hw : ∀ u, 1 ≤ G.demand u) (hm : 1 ≤ m) (hcmin : 0 < cmin G)
    (hratio : cmax G sinit / cmin G ≤ gConst n d m ^ m)
    (l : List (Config G)) (hl : IsRun G d m sinit l) :
    ∃ b : Config G, l.getLast? = some b ∧ Reach G d m sinit b ∧ b.phase ≤ m ∧
      l.length = numMoves l + b.phase + 1 ∧
      ∃ q : List (Config G), PhasePrefix G d m sinit q ∧ q.getLast? = some b ∧
        (numMoves l : ℝ) ≤ total n d m b.phase + (q.length - (1:ℝ)) ∧
        (b.phase = m → q.length = 1) := by
  induction l using List.reverseRecOn with
  | nil => simp [IsRun] at hl
  | append_singleton l b ih =>
    obtain ⟨hh,hc⟩ := hl
    by_cases he : l = []
    · subst l; simp at hh; subst b
      let a : Config G := ⟨0,sinit,∅⟩
      exact ⟨a,rfl,.refl,Nat.zero_le _,rfl,[a],singleton_prefix (.inl rfl),rfl,
        by simp [a,total,numMoves],fun _ => rfl⟩
    rw [List.head?_append_of_ne_nil _ he] at hh
    obtain ⟨hc,_,hs⟩ := List.isChain_append.mp hc
    obtain ⟨a,ha,hr,hma,hlen,q,hq,hqa,hlt,hmq⟩ := ih ⟨hh,hc⟩
    have hab := hs _ ha b rfl
    have ham : a.phase ≠ m := fun e => stuck hm e hab
    refine ⟨b,by simp,Relation.ReflTransGen.tail hr hab,?_⟩
    rw [num_extend _ ha,List.length_append,List.length_singleton]
    rcases dichotomy hab with e|e
    · rw [if_pos e.symm]
      refine ⟨by omega,by omega,q ++ [b],extend_prefix hq hqa hab e,by simp,?_,fun h => by omega⟩
      rw [e,List.length_append,List.length_singleton]
      push_cast; linarith
    · rw [if_neg (by omega)]
      refine ⟨by omega,by omega,[b],singleton_prefix (.inr ⟨a,hr,hab,e⟩),rfl,?_,fun _ => rfl⟩
      rw [e,total_step,List.length_singleton]
      push_cast
      linarith [single_phase hd hG hw hm hcmin hratio _ _ hq hqa]

lemma run_bound (hd : 1 ≤ d) (hG : CongestionApproxPNE.IsPolyGame d G)
    (hw : ∀ u, 1 ≤ G.demand u) (hm : 1 ≤ m) (hcmin : 0 < cmin G)
    (hratio : cmax G sinit / cmin G ≤ gConst n d m ^ m)
    (l : List (Config G)) (hl : IsRun G d m sinit l) :
    (numMoves l : ℝ) ≤ moveBound n m d ∧ (l.length : ℝ) ≤ moveBound n m d + m + 1 := by
  obtain ⟨a,_,_,hma,hlen,q,hq,hqa,hlt,hmq⟩ := run_info hd hG hw hm hcmin hratio l hl
  suffices (numMoves l : ℝ) ≤ moveBound n m d from ⟨this,by rw [hlen]; push_cast; gcongr⟩
  rw [← total_eq hm]
  rcases hma.eq_or_lt with he|he
  · simpa [he,hmq he] using hlt
  apply le_trans _ (total_mono hd he)
  rw [total_step]
  exact hlt.trans (add_le_add le_rfl (single_phase hd hG hw hm hcmin hratio q a hq hqa))

lemma br (G : Game n r) (s : G.Profile) (u : Fin n) : ∃ t, IsBestResponse G s u t := by
  classical
  letI : Nonempty (G.Strategy u) := by
    obtain ⟨t,ht⟩ := G.strategies_nonempty u
    exact ⟨t,ht⟩
  obtain ⟨t,_,h⟩ := Finset.exists_min_image (Finset.univ : Finset (G.Strategy u))
    (fun t => privateCost G (Function.update s u t) u) Finset.univ_nonempty
  exact ⟨t,fun v => h v (Finset.mem_univ _)⟩

lemma progress (c : Config G) (hm : c.phase < m) : ∃ b, AlgStep G d m sinit c b := by
  by_cases h0 : c.phase = 0
  · by_cases hg : ∃ u, bnd G d m sinit 1 ≤ privateCost G c.s u ∧ HasRhoMove G (θ d) c.s u
    · obtain ⟨u,hb,h⟩ := hg
      obtain ⟨t,ht⟩ := br G c.s u
      exact ⟨_,.move0 c u t h0 hb h ht⟩
    · exact ⟨_,.end0 c h0 (fun u h => hg ⟨u,h⟩)⟩
  by_cases hg : ∃ u, u ∉ c.F ∧
      ((bnd G d m sinit (c.phase+1) ≤ privateCost G c.s u ∧
        privateCost G c.s u < bnd G d m sinit c.phase ∧ HasRhoMove G (θ d) c.s u) ∨
      (bnd G d m sinit c.phase ≤ privateCost G c.s u ∧ HasRhoMove G (pConst d) c.s u))
  · obtain ⟨u,hu,h⟩ := hg
    obtain ⟨t,ht⟩ := br G c.s u
    exact ⟨_,.moveI c u t (by omega) hm hu h ht⟩
  · exact ⟨_,.endI c (by omega) hm (fun u hu h => hg ⟨u,hu,h⟩)⟩

lemma bound_end (hcmin : 0 < cmin G)
    (hratio : cmax G sinit / cmin G ≤ gConst n d m ^ m) :
    bnd G d m sinit m ≤ cmin G := by
  apply (div_le_iff₀ (pow_pos (zero_lt_one.trans_le (gbig n d m)) m)).mpr
  rw [mul_comm]
  exact (div_le_iff₀ hcmin).mp hratio

lemma stop_early (hd : 1 ≤ d) (hG : CongestionApproxPNE.IsPolyGame d G)
    (hcmin : 0 < cmin G) (hratio : cmax G sinit / cmin G ≤ gConst n d m ^ m)
    {a b : Config G} (h : AlgStep G d m sinit a b) (he : b.phase = a.phase+1)
    (hb : b.phase = m) {u : Fin n} (hu : u ∉ b.F) (t : G.Strategy u) :
    privateCost G b.s u ≤ pConst d * privateCost G (Function.update b.s u t) u := by
  have hl := (bound_end hcmin hratio).trans (private_low hG b.s u)
  have heq : bnd G d m sinit b.phase ≤ privateCost G b.s u := by rw [hb]; exact hl
  have hx := closed_phase h he hu heq
  exact le_trans (le_of_not_gt (fun h => hx ⟨t,h⟩))
    (mul_le_mul_of_nonneg_right (theta_ub hd) (hcmin.le.trans (private_low hG _ _)))

lemma combine_factor {x y u v p : ℝ} (hp : 4 ≤ p)
    (h : x ≤ (1+3/p)*u) (hu : u ≤ p*v) (hv : (1-2/p)*v ≤ y) :
    x ≤ p * (1+3/p) / (1-2/p) * y := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < 1-2/p := by field_simp; linarith
  rw [div_mul_eq_mul_div,le_div_iff₀ hp1]
  calc
    _ ≤ (1+3/p)*(p*v)*(1-2/p) := by gcongr; exact h.trans (by gcongr)
    _ = p*(1+3/p)*((1-2/p)*v) := by ring
    _ ≤ _ := by gcongr

lemma final_eq (hd : 1 ≤ d) (hG : CongestionApproxPNE.IsPolyGame d G)
    (hw : ∀ u, 1 ≤ G.demand u) (hm : 1 ≤ m) (hcmin : 0 < cmin G)
    (hratio : cmax G sinit / cmin G ≤ gConst n d m ^ m)
    (cf : Config G) (hf : Reach G d m sinit cf) (he : cf.phase = m) :
    IsGroupEq G (rhoBar d) Finset.univ cf.s := by
  intro u _ t
  by_cases hu : u ∈ cf.F
  · have hx {c : Config G} (hr : Reach G d m sinit c) (hc : u ∈ c.F) :
        ∃ a b, Reach G d m sinit a ∧ AlgStep G d m sinit a b ∧ b.phase = a.phase + 1 ∧
          (u ∉ a.F ∧ u ∈ b.F) ∧ Relation.ReflTransGen (AlgStep G d m sinit) b c := by
      unfold Reach at hr
      induction hr with
      | refl => simp at hc
      | @tail a b h hs ih =>
        by_cases h0 : u ∈ a.F
        · obtain ⟨p,q,hp,hq,he,hf,hm⟩ := ih h0
          exact ⟨p,q,hp,hq,he,hf,hm.tail hs⟩
        · rcases dichotomy hs with e|e
          · rw [(move_data hd hG hcmin hs e).1] at hc; contradiction
          exact ⟨a,b,h,hs,e,⟨h0,hc⟩,.refl⟩
    obtain ⟨a,b,ha,hab,hp,hfix,hbf⟩ := hx hf hu
    obtain ⟨hl,hdv⟩ := theorem_5 G d m sinit hd hG hw hm hcmin hratio _ _ _ ha hab hp hbf he u (.inl hfix)
    exact combine_factor (pbig hd) hl ((fix_info hd hG hcmin hab hp u hfix).2 t) (hdv t)
  obtain ⟨a,ha,h⟩ : ∃ a, Reach G d m sinit a ∧ AlgStep G d m sinit a cf := by
    rcases Relation.ReflTransGen.cases_tail hf with h|h
    · subst cf; simp at he; omega
    exact h
  have hend : cf.phase = a.phase+1 := (dichotomy h).resolve_left
    (fun e => stuck hm (e.symm.trans he) h)
  obtain ⟨hl,hdv⟩ := theorem_5 G d m sinit hd hG hw hm hcmin hratio _ _ _ ha h hend .refl he u
    (.inr ⟨he,hu,(bound_end hcmin hratio).trans (private_low hG _ u)⟩)
  exact combine_factor (pbig hd) hl (stop_early hd hG hcmin hratio h hend he hu t) (hdv t)

abbrev Scale := {k : ℝ≥0 // 0 < k}
abbrev scaled (G : Game n r) (k : Scale) : Game n r :=
  { G with demand := fun u => k.val * G.demand u
           demand_pos := fun u => mul_pos k.property (G.demand_pos u)
           cost := fun e x => (k.val:ℝ)⁻¹ * G.cost e (k.val⁻¹*x) }

lemma normalize (G : Game n r) : ∃ k, ∀ u, 1 ≤ (scaled G k).demand u := by
  let s : ℝ≥0 := ∑ u, (G.demand u)⁻¹
  refine ⟨⟨s+1,by positivity⟩,fun u => ?_⟩
  have h : (G.demand u)⁻¹ ≤ s := Finset.single_le_sum
    (f := fun v => (G.demand v)⁻¹) (fun _ _ => by positivity) (Finset.mem_univ u)
  change 1 ≤ (s+1)*G.demand u
  rw [← div_le_iff₀ (G.demand_pos _),one_div]
  exact h.trans (le_add_of_nonneg_right zero_le_one)

lemma scaled_poly (k : Scale) (hG : CongestionApproxPNE.IsPolyGame d G) :
    CongestionApproxPNE.IsPolyGame d (scaled G k) := by
  open Polynomial in
    intro e
    obtain ⟨P,hd,hc,h⟩ := hG e
    let x := (k.val:ℝ)⁻¹
    have hx : 0 ≤ x := by unfold x; positivity
    refine ⟨C x * P.comp (C x * X),?_,fun j => ?_,fun z => ?_⟩
    · refine (natDegree_C_mul_le _ _).trans (natDegree_comp_le.trans ?_)
      have h1 : (C x * X).natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans_eq natDegree_X
      simpa using (Nat.mul_le_mul hd h1)
    · rw [coeff_C_mul,comp_C_mul_X_coeff]
      exact mul_nonneg hx (mul_nonneg (hc _) (pow_nonneg hx _))
    · simp [scaled,h,eval_comp,x]

lemma scaled_load (k : Scale) (s : G.Profile) (e : Fin r) :
    load (scaled G k) s e = k.val * load G s e := by
  unfold load
  simp [scaled,Finset.mul_sum,mul_ite]

lemma scaled_mult (k : Scale) (e : Fin r) (w x : ℝ≥0) :
    ((k.val*w:ℝ≥0):ℝ) * (scaled G k).cost e (k.val*x) = (w:ℝ) * G.cost e x := by
  have hk : (k.val:ℝ) ≠ 0 := by exact_mod_cast k.property.ne'
  simp only [scaled,NNReal.coe_mul,inv_mul_cancel_left₀ k.property.ne']
  field_simp

lemma scaled_private (k : Scale) (s : G.Profile) (u : Fin n) :
    privateCost (scaled G k) s u = privateCost G s u := by
  unfold privateCost
  apply Finset.sum_congr rfl
  intro e _
  rw [scaled_load]
  exact scaled_mult k _ _ _

lemma scaled_min (k : Scale) : cmin (scaled G k) = cmin G := by
  unfold cmin
  apply Finset.inf'_congr _ rfl; intro u _
  apply Finset.inf'_congr _ rfl; intro t _
  rw [Finset.mul_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => scaled_mult k _ _ _)
lemma scaled_max (k : Scale) (s : G.Profile) : cmax (scaled G k) s = cmax G s :=
  Finset.sup'_congr _ rfl (fun _ _ => scaled_private k _ _)
lemma scaled_bnd (k : Scale) (s : G.Profile) (d m i : ℕ) :
    bnd (scaled G k) d m s i = bnd G d m s i := by rw [bnd,bnd,scaled_max]
lemma scaled_move (k : Scale) (s : G.Profile) (ρ : ℝ) (u : Fin n) :
    HasRhoMove (scaled G k) ρ s u ↔ HasRhoMove G ρ s u := by
  unfold HasRhoMove
  apply exists_congr
  intro t; rw [scaled_private,scaled_private]
lemma scaled_br (k : Scale) (s : G.Profile) (u : Fin n) (t : G.Strategy u) :
    IsBestResponse (scaled G k) s u t ↔ IsBestResponse G s u t := by
  unfold IsBestResponse
  apply forall_congr'
  intro t'; rw [scaled_private,scaled_private]

abbrev ctx (k : Scale) (c : Config G) : Config (scaled G k) := ⟨c.phase,c.s,c.F⟩

lemma scaled_step (k : Scale) {c c' : Config G} (h : AlgStep G d m sinit c c') :
    AlgStep (scaled G k) d m sinit (ctx k c) (ctx k c') := by
  cases h with
  | move0 u t h0 hb hg ht =>
    exact .move0 (G := scaled G k) (ctx k c) u t h0 (by simpa only [ctx,scaled_bnd,scaled_private] using hb)
      ((scaled_move k _ _ _).mpr hg) ((scaled_br k _ _ _).mpr ht)
  | moveI u t hp hm hu hg ht =>
    exact .moveI (G := scaled G k) (ctx k c) u t hp hm hu (by simpa only [ctx,scaled_bnd,scaled_private,scaled_move] using hg)
      ((scaled_br k _ _ _).mpr ht)
  | end0 h0 h =>
    exact .end0 _ h0 (by simpa only [ctx,scaled_bnd,scaled_private,scaled_move] using h)
  | endI hp hm h =>
    have hh := AlgStep.endI (G := scaled G k) (d := d) (m := m) (sinit := sinit)
      (ctx k c) hp hm (by simpa only [ctx,scaled_bnd,scaled_private,scaled_move] using h)
    simpa only [ctx,scaled_bnd,scaled_private] using hh

lemma scaled_run (k : Scale) {l : List (Config G)} (hl : IsRun G d m sinit l) :
    IsRun (scaled G k) d m sinit (l.map (ctx k)) := by
  refine ⟨?_,(List.isChain_map _).mpr (List.IsChain.imp (fun _ _ h => scaled_step k h) hl.2)⟩
  rw [List.head?_map,hl.1]; rfl
lemma scaled_count (k : Scale) (l : List (Config G)) :
    numMoves (l.map (ctx k)) = numMoves l := by
  rw [numMoves,← List.map_tail,List.zip_map,List.filter_map,List.length_map]
  rfl

lemma full_bound (hd : 1 ≤ d) (hG : CongestionApproxPNE.IsPolyGame d G)
    (hm : 1 ≤ m) (hcmin : 0 < cmin G)
    (hratio : cmax G sinit / cmin G ≤ gConst n d m ^ m)
    (l : List (Config G)) (hl : IsRun G d m sinit l) :
    (numMoves l : ℝ) ≤ moveBound n m d ∧ (l.length : ℝ) ≤ moveBound n m d + m + 1 := by
  obtain ⟨k,hk⟩ := normalize G
  have h := run_bound (G := scaled G k) hd (scaled_poly k hG) hk hm (by rwa [scaled_min])
    (sinit := sinit) (by rwa [scaled_max,scaled_min]) _ (scaled_run k hl)
  rwa [scaled_count,List.length_map] at h

lemma full_eq (hd : 1 ≤ d) (hG : CongestionApproxPNE.IsPolyGame d G)
    (hm : 1 ≤ m) (hcmin : 0 < cmin G)
    (hratio : cmax G sinit / cmin G ≤ gConst n d m ^ m)
    (cf : Config G) (hf : Reach G d m sinit cf) (he : cf.phase = m) :
    IsGroupEq G (rhoBar d) Finset.univ cf.s := by
  obtain ⟨k,hk⟩ := normalize G
  have hr : Reach (scaled G k) d m sinit (ctx k cf) :=
    Relation.ReflTransGen.lift (r := AlgStep G d m sinit) (p := AlgStep (scaled G k) d m sinit)
      (ctx k) (fun _ _ h => scaled_step k h) _ _ hf
  have h := final_eq (G := scaled G k) hd (scaled_poly k hG) hk hm (by rwa [scaled_min])
    (sinit := sinit) (by rwa [scaled_max,scaled_min]) _ hr he
  intro u hu t
  simpa only [ctx,scaled_private] using h u hu t

lemma run_reach (hm : 1 ≤ m) (l : List (Config G)) (hl : IsRun G d m sinit l) :
    ∃ b : Config G, l.getLast? = some b ∧ Reach G d m sinit b ∧ b.phase ≤ m := by
  induction l using List.reverseRecOn with
  | nil => simp [IsRun] at hl
  | append_singleton l b ih =>
    obtain ⟨hh,hc⟩ := hl
    by_cases he : l = []
    · subst l; simp at hh; subst b
      exact ⟨_,rfl,.refl,Nat.zero_le _⟩
    rw [List.head?_append_of_ne_nil _ he] at hh
    obtain ⟨hc,_,hs⟩ := List.isChain_append.mp hc
    obtain ⟨a,ha,hr,hma⟩ := ih ⟨hh,hc⟩
    have hab := hs _ ha b rfl
    have ham : a.phase ≠ m := fun e => stuck hm e hab
    refine ⟨b,by simp,Relation.ReflTransGen.tail hr hab,?_⟩
    rcases dichotomy hab with e|e <;> omega
lemma full_reaches (hd : 1 ≤ d) (hG : CongestionApproxPNE.IsPolyGame d G)
    (hm : 1 ≤ m) (hcmin : 0 < cmin G)
    (hratio : cmax G sinit / cmin G ≤ gConst n d m ^ m) :
    ∃ c, Reach G d m sinit c ∧ c.phase = m := by
  by_contra h
  have build (k : ℕ) : ∃ l : List (Config G), IsRun G d m sinit l ∧ l.length = k + 1 := by
    induction k with
    | zero => exact ⟨[⟨0,sinit,∅⟩],⟨rfl,List.IsChain.singleton _⟩,rfl⟩
    | succ k ih =>
      obtain ⟨l,hl,hk⟩ := ih
      obtain ⟨b,hb,hr,hb'⟩ := run_reach hm l hl
      have hlt := hb'.lt_of_ne (fun e => h ⟨_,hr,e⟩)
      obtain ⟨z,hz⟩ := progress (d := d) (sinit := sinit) b hlt
      refine ⟨l ++ [z],⟨?_,hl.2.append (List.IsChain.singleton _) (by simpa [hb] using hz)⟩,by simp [hk]⟩
      rw [List.head?_append_of_ne_nil _ (by intro e; simp [e] at hb),hl.1]
  obtain ⟨k,hk⟩ := exists_nat_gt (moveBound n m d + m + 1)
  obtain ⟨l,hl,he⟩ := build k
  have hlen := (full_bound hd hG hm hcmin hratio _ hl).2
  rw [he] at hlen; push_cast at hlen; linarith

lemma rho_bounds (hd : 2 ≤ d) :
    (d:ℝ)^d ≤ rhoBar d ∧ rhoBar d ≤ (4*(d:ℝ))^(d+4) := by
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hp := pbig (d := d) (by omega)
  have hpos : 0 < pConst d := by linarith
  have hden : 0 < 1 - 2/pConst d := by field_simp; linarith
  have h1 : pConst d ≤ rhoBar d := by
    rw [rhoBar,le_div_iff₀ hden]
    apply mul_le_mul_of_nonneg_left _ hpos.le; field_simp; linarith
  have h2 : rhoBar d ≤ 4 * pConst d := by
    rw [rhoBar,div_le_iff₀ hden]
    field_simp
    nlinarith
  constructor
  · apply le_trans _ h1
    unfold pConst
    refine le_trans ?_ (le_mul_of_one_le_left (by positivity) (by nlinarith))
    apply le_trans (pow_le_pow_left₀ (by positivity) (show (d:ℝ) ≤ 4*d by linarith) d)
    exact pow_le_pow_right₀ (by linarith) (by omega)
  · apply le_trans h2
    rw [pConst,← mul_assoc,← mul_assoc, show d+4 = 3 + (d+1) by omega,pow_add _ 3 (d+1)]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [show (4*(d:ℝ))^3 = 4*d*(4*d)*(4*d) by ring]
    gcongr <;> linarith

open Filter Topology in
lemma asymp :
    (fun d : ℕ => Real.logb (d : ℝ) (rhoBar d) - (d : ℝ)) =o[Filter.atTop] (fun d : ℕ => (d : ℝ)) := by
  apply Asymptotics.isLittleO_of_tendsto
  · intro x hx
    simp [hx, Real.logb]
  have ht : Tendsto (fun d : ℕ => (d:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h0 : Tendsto (fun d : ℕ => (4:ℝ)/d + (3*Real.log 4) / Real.log d) atTop (𝓝 0) := by
    simpa using (ht.const_div_atTop (4:ℝ)).add
      ((Real.tendsto_log_atTop.comp ht).const_div_atTop (3*Real.log 4))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0 ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with d hd
    have hd' : (1:ℝ) < d := by exact_mod_cast hd
    have hh := Real.logb_le_logb_of_le hd' (by positivity) (rho_bounds hd).1
    rw [Real.logb_pow,Real.logb_self_eq_one hd'] at hh
    exact div_nonneg (by linarith) (by positivity)
  · filter_upwards [eventually_ge_atTop 2] with d hd
    have hd2 : (2:ℝ) ≤ d := by exact_mod_cast hd
    have hd' : (1:ℝ) < d := by linarith
    obtain ⟨hl,hu⟩ := rho_bounds hd
    have hh := Real.logb_le_logb_of_le hd' (lt_of_lt_of_le (by positivity) hl) hu
    rw [Real.logb_pow,Real.logb_mul (by norm_num) (by positivity),
      Real.logb_self_eq_one hd'] at hh
    have hk : 0 ≤ Real.logb (d:ℝ) 4 := div_nonneg (Real.log_nonneg (by norm_num)) (Real.log_nonneg hd'.le)
    rw [show 3*Real.log 4 / Real.log d = 3*Real.logb d 4 by rw [Real.logb,mul_div_assoc],
      div_le_iff₀ (by positivity : 0 < (d:ℝ)),add_mul,div_mul_cancel₀ _ (by positivity : (d:ℝ) ≠ 0)]
    push_cast at hh
    nlinarith

def Small (q : ℚ) (k : ℕ) := q.num.natAbs ≤ 2^k ∧ q.den ≤ 2^k

namespace Small
variable {x y : ℚ} {a b : ℕ}
lemma weaken (h : Small x a) (ha : a ≤ b) : Small x b :=
  ⟨h.1.trans (Nat.pow_le_pow_right (by decide) ha), h.2.trans (Nat.pow_le_pow_right (by decide) ha)⟩
lemma nat (n : ℕ) : Small n n := by
  simpa [Small] using And.intro (Nat.lt_two_pow_self (n := n)).le (one_le_pow₀ (show 1 ≤ (2:ℕ) by decide) (n := n))
lemma zero (k : ℕ) : Small 0 k := by simp [Small]; exact Nat.one_le_two_pow
lemma one (k : ℕ) : Small 1 k := by simp [Small]; exact Nat.one_le_two_pow
lemma mul (h : Small x a) (g : Small y b) : Small (x*y) (a+b) := by
  rw [Small,Rat.num_mul,Rat.den_mul,pow_add]
  refine ⟨(Int.natAbs_ediv_le_natAbs _ _).trans ?_, (Nat.div_le_self _ _).trans (Nat.mul_le_mul h.2 g.2)⟩
  rw [Int.natAbs_mul]
  exact Nat.mul_le_mul h.1 g.1
lemma add (h : Small x a) (g : Small y b) : Small (x+y) (a+b+1) := by
  rw [Small,Rat.num_add,Rat.den_add,pow_succ,pow_add]
  refine ⟨(Int.natAbs_ediv_le_natAbs _ _).trans ((Int.natAbs_add_le _ _).trans ?_),
    (Nat.div_le_self _ _).trans ((Nat.mul_le_mul h.2 g.2).trans (by omega))⟩
  rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast,mul_two]
  exact Nat.add_le_add (Nat.mul_le_mul h.1 g.2) ((Nat.mul_le_mul g.1 h.2).trans_eq (mul_comm _ _))
lemma inv (h : Small x a) : Small x⁻¹ a := by
  rw [Small,Rat.num_inv,Rat.den_inv,Int.natAbs_mul,Int.natAbs_natCast]
  refine ⟨?_,by split; exact Nat.one_le_two_pow; exact h.1⟩
  have e : x.num.sign.natAbs ≤ 1 := by cases x.num with | ofNat n => cases n <;> simp [Int.sign] | negSucc n => exact le_rfl
  exact (Nat.mul_le_mul e h.2).trans_eq (one_mul _)
lemma div (h : Small x a) (g : Small y b) : Small (x/y) (a+b) := by
  rw [div_eq_mul_inv]; exact h.mul g.inv
lemma pow (h : Small x a) (k : ℕ) : Small (x^k) (k*a) := by
  induction k with
  | zero => simpa using one 0
  | succ k ih => rw [pow_succ,Nat.succ_mul]; exact ih.mul h
lemma sum {ι : Type} (s : Finset ι) (f : ι → ℚ) (h : ∀ i ∈ s, Small (f i) a) :
    Small (∑ i ∈ s, f i) (s.card*(a+1)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero 0
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.card_insert_of_notMem hi]
    exact ((h i (by simp)).add (ih (fun j hj => h j (by simp [hj])))).weaken
      (by rw [Nat.succ_mul]; omega)

lemma from_size (q : ℚ) {s : ℕ} (h : bitLen q ≤ s) : Small q s := by
  unfold bitLen at h
  exact ⟨(Nat.size_le.mp (show q.num.natAbs.size ≤ s by omega)).le,
    (Nat.size_le.mp (show q.den.size ≤ s by omega)).le⟩
lemma size (h : Small x a) : bitLen x ≤ 1 + (a+1) + (a+1) := by
  have h1 : 2^a < (2:ℕ)^(a+1) := by rw [pow_succ]; have := Nat.one_le_two_pow (n := a); omega
  exact Nat.add_le_add (Nat.add_le_add_left (Nat.size_le.mpr (h.1.trans_lt h1)) 1)
    (Nat.size_le.mpr (h.2.trans_lt h1))
lemma real (h : Small x a) : (x : ℝ) ≤ 2^a := by
  rw [Rat.cast_def,div_le_iff₀ (show 0 < (x.den : ℝ) by exact_mod_cast x.den_pos)]
  have hn : (x.num : ℝ) ≤ (x.num.natAbs : ℝ) := by rw [← Int.cast_natCast]; exact Int.cast_le.mpr Int.le_natAbs
  have hd : 1 ≤ (x.den : ℝ) := by exact_mod_cast x.den_pos
  exact hn.trans ((show (x.num.natAbs:ℝ) ≤ 2^a by exact_mod_cast h.1).trans
    (le_mul_of_one_le_right (by positivity) hd))
end Small

lemma rat_poly {D : RatData n r d} (h : IsRatInstance G D) : CongestionApproxPNE.IsPolyGame d G := by
  open Polynomial in
    intro e
    refine ⟨∑ ν : Fin (d+1), C (D.a e ν : ℝ) * X^ν.val,?_,?_,?_⟩
    · apply natDegree_sum_le_of_forall_le
      intro i _
      exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow]; omega)
    · intro j
      rw [finset_sum_coeff]
      refine Finset.sum_nonneg fun i _ => ?_
      rw [coeff_C_mul, coeff_X_pow]
      exact mul_nonneg (by exact_mod_cast h.2.1 e i) (by split <;> norm_num)
    · intro x; simp [eval_finsetSum,h.2.2]

variable (G) (D : RatData n r d)
def qLoad (s : G.Profile) (e : Fin r) := ∑ u, if e ∈ (s u).val then D.w u else 0
def qCost (e : Fin r) (x : ℚ) := ∑ ν : Fin (d+1), D.a e ν * x^ν.val
def qPart (s : G.Profile) (u : Fin n) (k : ℕ) :=
  ∑ e ∈ (s u).val.filter (fun e => e.val < k), qCost D e (qLoad G D s e)
def qEmpty (u : Fin n) (t : Finset (Fin r)) (k : ℕ) :=
  ∑ e ∈ t.filter (fun e => e.val < k), qCost D e (D.w u)
def qMax (s : G.Profile) := Finset.univ.sup' ⟨⟨0,G.players_pos⟩,Finset.mem_univ _⟩
  (fun u => D.w u * qPart G D s u r)
def qMin := Finset.univ.inf' ⟨⟨0,G.players_pos⟩,Finset.mem_univ _⟩ (fun u =>
    (G.strategies u).inf' (G.strategies_nonempty u) (fun t => D.w u * qEmpty D u t r))

lemma cast_load (h : IsRatInstance G D) (s : G.Profile) (e : Fin r) :
    (qLoad G D s e : ℝ) = (load G s e : ℝ) := by
  simp [qLoad,load_eq,gl,h.1,apply_ite Rat.cast]
lemma cast_qcost (h : IsRatInstance G D) (e : Fin r) (x : ℚ) (y : ℝ≥0) (he : (x:ℝ) = (y:ℝ)) :
    (qCost D e x : ℝ) = G.cost e y := by simp [qCost,h.2.2,he]
lemma cast_sup {ι : Type} {s : Finset ι} (hs : s.Nonempty) (f : ι → ℚ) :
    ((s.sup' hs f : ℚ) : ℝ) = s.sup' hs (fun i => (f i : ℝ)) := by
  obtain ⟨i,hi,e⟩ := Finset.exists_mem_eq_sup' hs f
  apply le_antisymm
  · rw [e]; exact Finset.le_sup' (fun j => (f j:ℝ)) hi
  exact Finset.sup'_le _ _ (fun j hj => Rat.cast_mono (Finset.le_sup' _ hj))
lemma cast_inf {ι : Type} {s : Finset ι} (hs : s.Nonempty) (f : ι → ℚ) :
    ((s.inf' hs f : ℚ) : ℝ) = s.inf' hs (fun i => (f i : ℝ)) := by
  obtain ⟨i,hi,e⟩ := Finset.exists_mem_eq_inf' hs f
  apply le_antisymm
  · exact Finset.le_inf' _ _ (fun j hj => Rat.cast_mono (Finset.inf'_le _ hj))
  rw [e]; exact Finset.inf'_le (fun j => (f j:ℝ)) hi
lemma cast_qmax (h : IsRatInstance G D) (s : G.Profile) :
    (qMax G D s : ℝ) = cmax G s := by
  have e (u : Fin n) : ((D.w u * qPart G D s u r : ℚ) : ℝ) = privateCost G s u := by
    unfold privateCost qPart
    rw [Rat.cast_mul,Rat.cast_sum,← h.1,Finset.mul_sum,Finset.filter_true_of_mem (fun e _ => e.isLt)]
    apply Finset.sum_congr rfl; intro e _
    rw [cast_qcost G D h e _ (load G s e) (cast_load G D h _ _)]
  unfold qMax cmax
  erw [cast_sup]
  exact Finset.sup'_congr _ rfl (fun u _ => e u)
lemma cast_qmin (h : IsRatInstance G D) : (qMin G D : ℝ) = cmin G := by
  unfold qMin cmin
  erw [cast_inf]
  apply Finset.inf'_congr _ rfl
  intro u _
  erw [cast_inf]
  apply Finset.inf'_congr _ rfl
  intro t _
  unfold qEmpty
  rw [Rat.cast_mul,Rat.cast_sum,← h.1,Finset.filter_true_of_mem (fun e _ => e.isLt)]
  apply congrArg ((G.demand u:ℝ) * ·)
  exact Finset.sum_congr rfl (fun e _ => cast_qcost G D h e _ _ (h.1 u).symm)

def sizeLoad (s : ℕ) := s + s*(s+1)
def sizeTerm (s d : ℕ) := s + d*sizeLoad s
def sizeVal (s d : ℕ) := (d+1)*(sizeTerm s d + 1)
def sizePart (s d : ℕ) := s*(sizeVal s d + 1)
def sizeCost (s d : ℕ) := s + sizePart s d
def phases (s d : ℕ) := 1 + (sizeCost s d + sizeCost s d)
lemma sigma_n : n ≤ sigmaSize D := by unfold sigmaSize; omega
lemma sigma_r : r ≤ sigmaSize D := by unfold sigmaSize; omega
lemma weight_small (u : Fin n) : Small (D.w u) (sigmaSize D) := by
  apply Small.from_size
  have h := Finset.single_le_sum (f := fun u => bitLen (D.w u)) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ u)
  unfold sigmaSize; omega
lemma coeff_small (e : Fin r) (ν : Fin (d+1)) : Small (D.a e ν) (sigmaSize D) := by
  apply Small.from_size
  have h := Finset.single_le_sum (f := fun v => bitLen (D.a e v)) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ ν)
  have h' := Finset.single_le_sum (f := fun t => ∑ v, bitLen (D.a t v)) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ e)
  unfold sigmaSize; omega
lemma load_small_gen (s : G.Profile) (e : Fin r) (S : Finset (Fin n)) :
    Small (∑ u ∈ S, if e ∈ (s u).val then D.w u else 0) (sizeLoad (sigmaSize D)) := by
  refine (Small.sum (a := sigmaSize D) _ _ ?_).weaken ?_
  · intro i _; split; exact weight_small D i; exact Small.zero _
  · apply le_trans _ (Nat.le_add_left _ _)
    exact Nat.mul_le_mul_right _ (((Finset.card_le_univ S).trans_eq (Fintype.card_fin n)).trans (sigma_n D))

lemma term_small {x : ℚ} (hx : Small x (sizeLoad (sigmaSize D))) (e : Fin r) (ν : Fin (d+1)) :
    Small (D.a e ν * x^ν.val) (sizeTerm (sigmaSize D) d) := by
  exact ((coeff_small D e ν).mul (hx.pow ν.val)).weaken
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)
lemma value_small {x : ℚ} (hx : Small x (sizeLoad (sigmaSize D))) (e : Fin r) (S : Finset (Fin (d+1))) :
    Small (∑ ν ∈ S, D.a e ν * x^ν.val) (sizeVal (sigmaSize D) d) :=
  (Small.sum S _ (fun i _ => term_small D hx e i)).weaken
    (Nat.mul_le_mul_right _ ((Finset.card_le_univ S).trans_eq (Fintype.card_fin _)))
lemma part_small (s : G.Profile) (u : Fin n) (k : ℕ) :
    Small (qPart G D s u k) (sizePart (sigmaSize D) d) := by
  apply Small.weaken (Small.sum _ _ (fun e _ => value_small D (load_small_gen G D s e _) e _))
  apply Nat.mul_le_mul_right
  exact ((Finset.card_le_univ _).trans_eq (Fintype.card_fin _)).trans (sigma_r D)
lemma empty_small (u : Fin n) (t : Finset (Fin r)) (k : ℕ) :
    Small (qEmpty D u t k) (sizePart (sigmaSize D) d) := by
  have hw : Small (D.w u) (sizeLoad (sigmaSize D)) := (weight_small D u).weaken (Nat.le_add_right _ _)
  apply Small.weaken (Small.sum _ _ (fun e _ => value_small D hw e _))
  apply Nat.mul_le_mul_right
  exact ((Finset.card_le_univ _).trans_eq (Fintype.card_fin _)).trans (sigma_r D)

lemma max_small (s : G.Profile) : Small (qMax G D s) (sizeCost (sigmaSize D) d) := by
  unfold qMax
  obtain ⟨u,_,h⟩ := Finset.exists_mem_eq_sup' (s := Finset.univ)
    (show (Finset.univ : Finset (Fin n)).Nonempty from ⟨⟨0,G.players_pos⟩,Finset.mem_univ _⟩)
    (fun i => D.w i * qPart G D s i r)
  erw [h]
  exact (weight_small D u).mul (part_small G D _ _ _)
lemma min_small : Small (qMin G D) (sizeCost (sigmaSize D) d) := by
  unfold qMin
  obtain ⟨u,_,h⟩ := Finset.exists_mem_eq_inf' (s := Finset.univ)
    (show (Finset.univ : Finset (Fin n)).Nonempty from ⟨⟨0,G.players_pos⟩,Finset.mem_univ _⟩)
    (fun i => (G.strategies i).inf' (G.strategies_nonempty i) (fun t => D.w i * qEmpty D i t r))
  obtain ⟨t,_,ht⟩ := Finset.exists_mem_eq_inf' (G.strategies_nonempty u)
    (fun t => D.w u * qEmpty D u t r)
  erw [h,ht]
  exact (weight_small D u).mul (empty_small D _ _ _)

lemma m_bound (h : IsRatInstance G D) (s : G.Profile) (hcmin : 0 < cmin G)
    (hm : m ≤ 1 + ⌈Real.logb 2 (cmax G s / cmin G)⌉₊) : m ≤ phases (sigmaSize D) d := by
  have hq := ((max_small G D s).div (min_small G D)).real
  rw [Rat.cast_div,cast_qmax G D h,cast_qmin G D h] at hq
  have hh := Real.logb_le_logb_of_le (show (1:ℝ) < 2 by norm_num)
    (div_pos (cmax_pos (rat_poly h) hcmin s) hcmin) hq
  rw [Real.logb_pow,Real.logb_self_eq_one (by norm_num),mul_one] at hh
  exact hm.trans (Nat.add_le_add_left (Nat.ceil_le.mpr hh) _)
def pN (d : ℕ) := (2*d+3)*(d+1)*(4*d)^(d+1)
def gN (n d m : ℕ) := n*pN d^3*(1+m*(1+pN d))^d*d^d+1
def sizeRatio (d : ℕ) := d+1 + (0+pN d)+1
def sizeAll (s d : ℕ) :=
  pN d + sizeRatio d + 3*pN d + (s + 3*pN d) +
    (1+phases s d*(1+pN d)) + gN s d (phases s d) +
    (sizeCost s d + sizeCost s d) + d*(1+phases s d*(1+pN d)) + d*d +
    (sizeCost s d + phases s d * gN s d (phases s d)) +
    sizeLoad s + sizeTerm s d + sizeVal s d + sizePart s d +
    (sizeRatio d + sizeCost s d) + (pN d + sizeCost s d)

lemma size_ratio (d : ℕ) : Small ((d:ℚ)+1+1/pN d) (sizeRatio d) := by
  have h := (Small.nat (d+1)).add ((Small.one 0).div (Small.nat (pN d)))
  push_cast at h
  exact h

lemma gN_mono {n d m s v : ℕ} (hn : n ≤ s) (hm : m ≤ v) :
    gN n d m ≤ gN s d v := by unfold gN; gcongr

lemma in_range (s : G.Profile) (hm : m ≤ phases (sigmaSize D) d)
    (q : ℚ) (hq : q ∈ ratValues G D m s) : Small q (sizeAll (sigmaSize D) d) := by
  let p : ℚ := (2 * d + 3) * (d + 1) * (4 * d) ^ (d + 1)
  let g : ℚ := n * p ^ 3 * (1 + m * (1 + p)) ^ d * (d : ℚ) ^ d + 1
  have ep : p = (pN d:ℚ) := by simp [pN,p]
  have eg : g = (gN n d m:ℚ) := by simp [gN,g,pN,p]
  have epow : 1 + (m:ℚ)*(1+p) = ↑(1+m*(1+pN d) : ℕ) := by simp [ep]
  have hp : Small p (pN d) := ep.symm ▸ Small.nat (pN d)
  have hr : Small ((d:ℚ)+1+1/p) (sizeRatio d) := by rw [ep]; exact size_ratio d
  have hn : Small (n:ℚ) (sigmaSize D) := (Small.nat n).weaken (sigma_n D)
  have hg : Small g (gN (sigmaSize D) d (phases (sigmaSize D) d)) := by
    rw [eg]; exact (Small.nat _).weaken (gN_mono (sigma_n D) hm)
  have hf : Small (1 + (m:ℚ)*(1+p)) (1+phases (sigmaSize D) d*(1+pN d)) := by
    rw [epow]; exact (Small.nat _).weaken (by gcongr)
  have hmax := max_small G D s
  have hmin := min_small G D
  unfold sizeAll
  rcases hq with e | e | e | e | e | e | e | e | e | ⟨ν,hν,e|e⟩ | ⟨i,hi,e|e⟩ |
    ⟨t,e,k,_,he⟩ | ⟨x,e,ν,hx,h⟩ | ⟨t,u,h⟩ | ⟨u,t,_,k,_,h⟩
  · exact e.symm ▸ hp.weaken (by omega)
  · exact e.symm ▸ hr.weaken (by omega)
  · exact e.symm ▸ (hp.pow 3).weaken (by omega)
  · exact e.symm ▸ (hn.mul (hp.pow 3)).weaken (by omega)
  · exact e.symm ▸ hf.weaken (by omega)
  · exact e.symm ▸ hg.weaken (by omega)
  · exact e.symm ▸ hmax.weaken (by omega)
  · exact e.symm ▸ hmin.weaken (by omega)
  · exact e.symm ▸ (hmax.div hmin).weaken (by omega)
  · subst q; apply (hf.pow ν).weaken
    have := Nat.mul_le_mul_right (1+phases (sigmaSize D) d*(1+pN d)) hν; omega
  · subst q; apply ((Small.nat d).pow ν).weaken
    have := Nat.mul_le_mul_right d hν; omega
  · subst q; apply (hg.pow i).weaken
    have := Nat.mul_le_mul_right (gN (sigmaSize D) d (phases (sigmaSize D) d)) (hi.trans hm); omega
  · subst q; apply (hmax.div (hg.pow i)).weaken
    have := Nat.mul_le_mul_right (gN (sigmaSize D) d (phases (sigmaSize D) d)) (hi.trans hm); omega
  · subst q; exact (load_small_gen G D t e _).weaken (by omega)
  · have hxs : Small x (sizeLoad (sigmaSize D)) := by
      rcases hx with ⟨t,v,rfl⟩|⟨u,rfl⟩
      · exact load_small_gen G D t v _
      · exact (weight_small D u).weaken (Nat.le_add_right _ _)
    rcases h with rfl | rfl | rfl
    · apply (hxs.pow ν.val).weaken
      unfold sizeTerm
      have := Nat.mul_le_mul_right (sizeLoad (sigmaSize D)) (show ν.val ≤ d by omega); omega
    · exact (term_small D hxs e ν).weaken (by omega)
    · exact (value_small D hxs e _).weaken (by omega)
  · have hC : Small (D.w u * qPart G D t u r) (sizeCost (sigmaSize D) d) :=
      (weight_small D u).mul (part_small G D _ _ _)
    rcases h with rfl | rfl | rfl | ⟨k,_,rfl⟩
    · exact hC.weaken (by omega)
    · exact (hr.mul hC).weaken (by omega)
    · exact (hp.mul hC).weaken (by omega)
    · exact (part_small G D t u _).weaken (by omega)
  · rcases h with rfl|rfl
    · exact (empty_small D u t k).weaken (by omega)
    · exact ((weight_small D u).mul (empty_small D u t k)).weaken
        (by unfold sizeCost; omega)

def digits (s d : ℕ) := 1 + (sizeAll s d+1) + (sizeAll s d+1)
lemma max_bit (s : G.Profile) (hm : m ≤ phases (sigmaSize D) d) :
    maxBitLen G D m s ≤ digits (sigmaSize D) d := by
  unfold maxBitLen
  apply csSup_le'
  rintro _ ⟨q,hq,rfl⟩
  exact (in_range G D s hm q hq).size

def runN (s d : ℕ) :=
  s * (d+1) * gN s d (phases s d) * ((d+1)*pN d+1) +
    phases s d * s * gN s d (phases s d) * ((d+1)*pN d+1)*pN d + phases s d+1

lemma pN_cast (d : ℕ) : (pN d:ℝ) = pConst d := by simp [pN,pConst]
lemma gN_cast (n d m : ℕ) : (gN n d m:ℝ) = gConst n d m := by simp [gN,pN_cast,gConst]
lemma count_bound (hm : m ≤ phases (sigmaSize D) d) {k : ℕ}
    (hk : (k:ℝ) ≤ moveBound n m d + m + 1) : k ≤ runN (sigmaSize D) d := by
  have hn := sigma_n D
  have hg := gN_mono (d := d) hn hm
  have hr : gConst n d m ≤ gConst (sigmaSize D) d (phases (sigmaSize D) d) := by
    rw [← gN_cast,← gN_cast]; exact_mod_cast hg
  have hnn : 0 ≤ gConst n d m := zero_le_one.trans (gbig _ _ _)
  have hnn' : 0 ≤ gConst (sigmaSize D) d (phases (sigmaSize D) d) := zero_le_one.trans (gbig _ _ _)
  have hp : 0 ≤ pConst d := by unfold pConst; positivity
  suffices (k:ℝ) ≤ runN (sigmaSize D) d by exact_mod_cast this
  apply hk.trans
  unfold runN moveBound alphaC
  push_cast [gN_cast,pN_cast]
  have hb : (m:ℝ)-1 ≤ (phases (sigmaSize D) d : ℝ) := by
    apply le_trans (sub_le_self _ zero_le_one); exact_mod_cast hm
  gcongr

def timeN (d : ℕ) (B : Polynomial ℕ) (s : ℕ) :=
  (s + phases s d + 3) * digits s d ^ 2 + s * B.eval s +
    runN s d * s * (B.eval s + (2 * s * (s + d + 2) + 3) * digits s d ^ 2)

lemma time_bound (s : G.Profile) (hm : m ≤ phases (sigmaSize D) d)
    {B : Polynomial ℕ} {t : ℕ} (ht : t ≤ B.eval (sigmaSize D))
    (l : List (Config G)) (hl : (l.length:ℝ) ≤ moveBound n m d + m + 1) :
    runTime G D m s t l ≤ timeN d B (sigmaSize D) := by
  have hn := sigma_n D
  have hr := sigma_r D
  have hq := max_bit G D s hm
  have hk := count_bound D hm hl
  unfold runTime timeN
  gcongr

def IsPol (f : ℕ → ℕ) := ∃ p : Polynomial ℕ, ∀ x, p.eval x = f x
lemma pol_add {f g : ℕ → ℕ} (hf : IsPol f) (hg : IsPol g) : IsPol (fun x => f x + g x) := by
  obtain ⟨p,hp⟩ := hf; obtain ⟨q,hq⟩ := hg
  exact ⟨p+q,fun x => by rw [Polynomial.eval_add,hp,hq]⟩
lemma pol_mul {f g : ℕ → ℕ} (hf : IsPol f) (hg : IsPol g) : IsPol (fun x => f x * g x) := by
  obtain ⟨p,hp⟩ := hf; obtain ⟨q,hq⟩ := hg
  exact ⟨p*q,fun x => by rw [Polynomial.eval_mul,hp,hq]⟩
lemma pol_pow {f : ℕ → ℕ} (k : ℕ) (hf : IsPol f) : IsPol (fun x => f x ^ k) := by
  obtain ⟨p,hp⟩ := hf
  exact ⟨p^k,fun x => by rw [Polynomial.eval_pow,hp]⟩
lemma pol_const (k : ℕ) : IsPol (fun _ => k) := ⟨Polynomial.C k, fun x => by simp⟩
lemma pol_id : IsPol (fun x => x) := ⟨Polynomial.X,fun x => by simp⟩
lemma pol_eval (B : Polynomial ℕ) : IsPol (fun x => B.eval x) := ⟨B,fun _ => rfl⟩

lemma pol_time (d : ℕ) (B : Polynomial ℕ) : IsPol (timeN d B) := by
  have h_sizeLoad : IsPol (fun x => sizeLoad x) := by
    unfold sizeLoad
    repeat' first | assumption | exact pol_const _ | exact pol_id | apply pol_add | apply pol_mul | apply pol_pow
  have h_sizeTerm : IsPol (fun x => sizeTerm x d) := by
    unfold sizeTerm
    repeat' first | assumption | exact pol_const _ | exact pol_id | apply pol_add | apply pol_mul | apply pol_pow
  have h_sizeVal : IsPol (fun x => sizeVal x d) := by
    unfold sizeVal
    repeat' first | assumption | exact pol_const _ | exact pol_id | apply pol_add | apply pol_mul | apply pol_pow
  have h_sizePart : IsPol (fun x => sizePart x d) := by
    unfold sizePart
    repeat' first | assumption | exact pol_const _ | exact pol_id | apply pol_add | apply pol_mul | apply pol_pow
  have h_sizeCost : IsPol (fun x => sizeCost x d) := by
    unfold sizeCost
    repeat' first | assumption | exact pol_const _ | exact pol_id | apply pol_add | apply pol_mul | apply pol_pow
  have h_phases : IsPol (fun x => phases x d) := by
    unfold phases
    repeat' first | assumption | exact pol_const _ | exact pol_id | apply pol_add | apply pol_mul | apply pol_pow
  have h_gN : IsPol (fun x => gN x d (phases x d)) := by
    unfold gN
    repeat' first | assumption | exact pol_const _ | exact pol_id | apply pol_add | apply pol_mul | apply pol_pow
  have h_sizeAll : IsPol (fun x => sizeAll x d) := by
    unfold sizeAll
    repeat' first | assumption | exact pol_const _ | exact pol_id | apply pol_add | apply pol_mul | apply pol_pow
  have h_digits : IsPol (fun x => digits x d) := by
    unfold digits
    repeat' first | assumption | exact pol_const _ | exact pol_id | apply pol_add | apply pol_mul | apply pol_pow
  have h_runN : IsPol (fun x => runN x d) := by
    unfold runN
    repeat' first | assumption | exact pol_const _ | exact pol_id | apply pol_add | apply pol_mul | apply pol_pow
  unfold timeN
  repeat' first | assumption | exact pol_const _ | exact pol_id | exact pol_eval _ | apply pol_add | apply pol_mul | apply pol_pow

end WC
end

open WC
theorem solution :
    (∀ d : ℕ, 1 ≤ d → ∀ {n r : ℕ} (G : Game n r), CongestionApproxPNE.IsPolyGame d G →
      ∀ (sinit : G.Profile) (m : ℕ), 1 ≤ m → 0 < cmin G →
        cmax G sinit / cmin G ≤ gConst n d m ^ m →
        ((∀ l : List (Config G), IsRun G d m sinit l →
            (numMoves l : ℝ) ≤ moveBound n m d ∧ (l.length : ℝ) ≤ moveBound n m d + m + 1) ∧
          (∀ c : Config G, Reach G d m sinit c → c.phase < m →
            ∃ c' : Config G, AlgStep G d m sinit c c') ∧
          (∃ c : Config G, Reach G d m sinit c ∧ c.phase = m)) ∧
        (∀ c : Config G, Reach G d m sinit c → c.phase = m →
          IsGroupEq G (rhoBar d) Finset.univ c.s)) ∧
    (fun d : ℕ => Real.logb (d : ℝ) (rhoBar d) - (d : ℝ)) =o[Filter.atTop] (fun d : ℕ => (d : ℝ)) ∧
    (∀ d : ℕ, 1 ≤ d → ∀ B : Polynomial ℕ, ∃ P : Polynomial ℕ,
      ∀ {n r : ℕ} (G : Game n r) (D : RatData n r d), IsRatInstance G D →
        ∀ sinit : G.Profile, 0 < cmin G → ∀ m : ℕ, 1 ≤ m →
          m ≤ 1 + ⌈Real.logb 2 (cmax G sinit / cmin G)⌉₊ →
          cmax G sinit / cmin G ≤ gConst n d m ^ m →
          ∀ tBR : ℕ, tBR ≤ B.eval (sigmaSize D) →
            ∀ l : List (Config G), IsRun G d m sinit l →
              runTime G D m sinit tBR l ≤ P.eval (sigmaSize D)) := by
  refine ⟨?_,asymp,?_⟩
  · intro d hd n r G hG s m hm hmin hr
    refine ⟨⟨full_bound hd hG hm hmin hr,fun c _ hc => progress c hc,
      full_reaches hd hG hm hmin hr⟩,full_eq hd hG hm hmin hr⟩
  · intro d hd B
    obtain ⟨P,hP⟩ := pol_time d B
    refine ⟨P,?_⟩
    intro n r G D hD s hmin m hm hlog hr t hB l hl
    rw [hP]
    exact time_bound G D s (m_bound G D hD s hmin hlog) hB l
      (full_bound hd (rat_poly hD) hm hmin hr l hl).2

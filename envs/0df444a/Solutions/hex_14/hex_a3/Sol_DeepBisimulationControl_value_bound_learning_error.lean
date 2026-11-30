-- Prove2me | solution 1 for DeepBisimulationControl.value_bound_learning_error
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T20:10:13.929971+00:00
-- url     : https://prove2.me/submissions/7deda110-11bc-462f-b56e-244f3f62f4cd

import Mathlib
import Definitions.hex_85.hex_1e.Def_DeepBisimulationControl_Basic

open Filter Topology

namespace DeepBisimulationControl

theorem _root_.solution {S A C : Type*} [Fintype S] [DecidableEq S] [Fintype A]
    [Nonempty A] [Fintype C] [DecidableEq C]
    (P : S → A → S → ℝ) (hP : IsKernel P) (R : S → A → ℝ) (gamma c : ℝ)
    (hg0 : 0 ≤ gamma) (hg1 : gamma < 1) (hc1 : c < 1) (hgc : gamma ≤ c)
    {m : ℕ} (psi : S → Fin m → ℝ) (eps : ℝ) (heps : 0 < eps) (phi : S → C)
    (hphi : Function.Surjective phi)
    (hnbhd : IsEpsAggregation (fun u v => l1Dist (psi u) (psi v)) phi eps) (s : S) :
    |optValue P R gamma s - optValue (aggKernel P phi) (aggReward R phi) gamma (phi s)| ≤
      (2 * eps + 2 * learningError (bisimMetric P R c) psi) / ((1 - gamma) * (1 - c)) := by
  classical
  let d := bisimMetric P R c
  let L := learningError d psi
  have hdiff (u v : S) : |l1Dist (psi u) (psi v) - d u v| ≤ L := by
    exact le_ciSup (f := fun st : S × S => |l1Dist (psi st.1) (psi st.2) - d st.1 st.2|)
      (Set.finite_range _).bddAbove (u,v)
  have hL : 0 ≤ L := (abs_nonneg _).trans (hdiff s s)
  have hrad : IsEpsAggregation d phi (eps + L) := by
    intro k
    obtain ⟨z,hz⟩ := hnbhd k
    refine ⟨z, fun u hu => ?_⟩
    have h := (abs_le.mp (hdiff z u)).1
    linarith [hz u hu]
  have hpos : 0 < eps + L := add_pos_of_pos_of_nonneg heps hL
  rw [← show 2 * (eps + L) = 2 * eps + 2 * learningError (bisimMetric P R c) psi by dsimp [L,d]; ring]
  suffices bound : ∀ (eps : ℝ), 0 < eps → IsEpsAggregation (bisimMetric P R c) phi eps →
      |optValue P R gamma s - optValue (aggKernel P phi) (aggReward R phi) gamma (phi s)| ≤
        2 * eps / ((1 - gamma) * (1 - c)) from bound (eps + L) hpos hrad
  clear hpos hrad hL hdiff L d hnbhd heps eps psi m
  intro eps heps hnbhd
  let d := bisimMetric P R c
  have hdiam (hd : IsPseudometric d) (u v : S) (huv : phi u = phi v) : d u v ≤ 2 * eps := by
    obtain ⟨z,hz⟩ := hnbhd (phi v)
    have h := hd.2.2.2 u z v
    rw [hd.2.2.1 u z] at h
    linarith [hz u huv, hz v rfl]
  have havg (hd : IsPseudometric d) (u : S) : avgClusterDist d phi u ≤ 2 * eps := by
    let F := cluster phi (phi u)
    have hu : u ∈ F := by simp [F,cluster]
    have hp : 0 < (F.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨u,hu⟩
    apply (div_le_iff₀ hp).mpr
    calc
      ∑ v ∈ F, d u v ≤ ∑ _v ∈ F, 2 * eps := Finset.sum_le_sum fun v hv =>
        hdiam hd u v ((Finset.mem_filter.mp hv).2.symm)
      _ = _ := by simp [mul_comm]
  have hfinish (hd : IsPseudometric d)
      (hb : (1-c) * |optValue P R gamma s - optValue (aggKernel P phi) (aggReward R phi) gamma (phi s)| ≤
        avgClusterDist d phi s + gamma/(1-gamma) * ⨆ u, avgClusterDist d phi u) :
      |optValue P R gamma s - optValue (aggKernel P phi) (aggReward R phi) gamma (phi s)| ≤
        2*eps/((1-gamma)*(1-c)) := by
    haveI : Nonempty S := ⟨s⟩
    have hsup : (⨆ u, avgClusterDist d phi u) ≤ 2*eps := ciSup_le (havg hd)
    have hg : 0 < 1-gamma := sub_pos.mpr hg1
    have hc : 0 < 1-c := sub_pos.mpr hc1
    have h := hb.trans (add_le_add (havg hd s) (mul_le_mul_of_nonneg_left hsup (div_nonneg hg0 hg.le)))
    apply (le_div_iff₀ (mul_pos hg hc)).mpr
    field_simp [hg.ne'] at h
    nlinarith
  have hd : IsPseudometric (bisimMetric P R c) := by
    have hc0 := hg0.trans hgc
    classical
    have prodCouple (s t : S) (a : A) : IsCoupling (P s a) (P t a)
        (fun x y => P s a x * P t a y) := by
      exact ⟨fun x y => mul_nonneg (hP.1 ..) (hP.1 ..),
        fun x => by rw [← Finset.mul_sum, hP.2, mul_one],
        fun y => by rw [← Finset.sum_mul, hP.2, one_mul]⟩
    have costShift (mu nu : S → ℝ) (hmu : ∑ x, mu x = 1)
        (g : S → S → ℝ) (hg : IsCoupling mu nu g) (d e : S → S → ℝ)
        (B : ℝ) (hb : ∀ x y, d x y ≤ e x y + B) :
        (∑ x, ∑ y, g x y * d x y) ≤ (∑ x, ∑ y, g x y * e x y) + B := by
      calc
        _ ≤ ∑ x, ∑ y, g x y * (e x y + B) := Finset.sum_le_sum fun x _ =>
          Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hb x y) (hg.1 x y)
        _ = _ := by simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hg.2.1, hmu, one_mul]
    let cost (d g : S → S → ℝ) := ∑ x, ∑ y, g x y * d x y
    let W (d : S → S → ℝ) (s t : S) (a : A) := wasserstein1 d (P s a) (P t a)
    have lower (d : S → S → ℝ) (s t : S) (a : A) (b : ℝ)
        (h : ∀ g, IsCoupling (P s a) (P t a) g → b ≤ cost d g) : b ≤ W d s t a :=
      le_csInf ⟨_, _, prodCouple s t a, rfl⟩ (by rintro _ ⟨g,hg,rfl⟩; exact h g hg)
    have point (d e : S → S → ℝ) (x y : S) : d x y ≤ e x y + dist d e := by
      have H := (dist_le_pi_dist (d x) (e x) y).trans (dist_le_pi_dist d e x)
      rw [Real.dist_eq] at H
      linarith [le_abs_self (d x y - e x y)]
    have upper (d : S → S → ℝ) (s t : S) (a : A) (g) (hg : IsCoupling (P s a) (P t a) g) :
        W d s t a ≤ cost d g := by
      unfold W wasserstein1
      apply csInf_le
      swap
      · exact ⟨g,hg,rfl⟩
      refine ⟨-dist (0 : S → S → ℝ) d, ?_⟩
      rintro _ ⟨f,hf,rfl⟩
      have H := costShift _ _ (hP.2 s a) f hf 0 d _ (point 0 d)
      simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero] at H
      linarith
    have wshift (d e : S → S → ℝ) (B) (hb : ∀ x y, d x y ≤ e x y + B) (s t a) :
        W d s t a ≤ W e s t a + B := by
      apply sub_le_iff_le_add.mp
      apply lower
      intro g hg
      exact sub_le_iff_le_add.mpr ((upper d s t a g hg).trans (costShift _ _ (hP.2 ..) g hg d e B hb))
    let F := bisimOperator P R c
    let Q (d : S → S → ℝ) (s t : S) (a : A) := (1-c)*|R s a - R t a| + c * W d s t a
    have qle (d s t a) : Q d s t a ≤ F d s t := le_ciSup (Set.finite_range _).bddAbove a
    have fshift (d e : S → S → ℝ) (B) (hb : ∀ x y, d x y ≤ e x y + B) (s t) :
        F d s t ≤ F e s t + c*B := by
      apply ciSup_le
      intro a
      have H := mul_le_mul_of_nonneg_left (wshift d e B hb s t a) hc0
      have J := qle e s t a
      change (1-c)*_ + c * W d s t a ≤ _
      dsimp only [Q] at J
      linarith
    have contract : ContractingWith ⟨c,hc0⟩ F := by
      refine ⟨hc1, LipschitzWith.of_dist_le_mul fun d e => ?_⟩
      change dist (F d) (F e) ≤ c * dist d e
      apply (dist_pi_le_iff (mul_nonneg hc0 dist_nonneg)).2
      intro s
      apply (dist_pi_le_iff (mul_nonneg hc0 dist_nonneg)).2
      intro t
      rw [Real.dist_eq, abs_le]
      have H := fshift e d _ (point e d) s t
      rw [dist_comm e d] at H
      constructor <;> linarith [fshift d e _ (point d e) s t]
    have wnn (d : S → S → ℝ) (h : ∀ x y, 0 ≤ d x y) (s t a) : 0 ≤ W d s t a :=
      lower _ _ _ _ _ fun g hg => Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
        mul_nonneg (hg.1 x y) (h x y)
    have fnn (d : S → S → ℝ) (h : ∀ x y, 0 ≤ d x y) (s t) : 0 ≤ F d s t := by
      let a : A := Classical.arbitrary A
      exact (add_nonneg (mul_nonneg (sub_nonneg.mpr hc1.le) (abs_nonneg _))
        (mul_nonneg hc0 (wnn d h s t a))).trans (qle d s t a)
    let D (n : ℕ) := F^[n] 0
    have step (n) : D (n+1) = F (D n) := Function.iterate_succ_apply' ..
    have inc (n : ℕ) : D n ≤ D (n+1) := by
      induction n with
      | zero => exact fnn 0 (fun _ _ => le_rfl)
      | succ n ih =>
        rw [step (n+1), step n]
        intro s t
        simpa only [mul_zero, add_zero, step n] using fshift (D n) (D (n+1)) 0 (fun x y => by simpa using ih x y) s t
    let L := contract.fixedPoint F
    have lim (s t : S) : Tendsto (fun n => D n s t) atTop (𝓝 (L s t)) :=
      (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (contract.tendsto_iterate_fixedPoint 0) s) t)
    have ident : bisimMetric P R c = L := by
      funext s t
      have mono : Monotone (fun n => D n s t) := monotone_nat_of_le_succ fun n => inc n s t
      exact tendsto_nhds_unique (tendsto_atTop_ciSup mono
        ⟨L s t, by rintro _ ⟨n,rfl⟩; exact mono.ge_of_tendsto (lim s t) n⟩) (lim s t)
    rw [ident]
    have preserves (d : S → S → ℝ) (hd : IsPseudometric d) : IsPseudometric (F d) := by
      obtain ⟨diag,nn,sym,tri⟩ := hd
      have wd (s : S) (a : A) : W d s s a = 0 := by
        apply le_antisymm _ (wnn d nn ..)
        let g (x y : S) := if x = y then P s a x else 0
        have hg : IsCoupling (P s a) (P s a) g :=
          ⟨fun x y => by dsimp [g]; split <;> simp [hP.1], fun x => by simp [g],
            fun y => by simp [g]⟩
        simpa [cost,g,ite_mul,diag] using upper d s s a g hg
      have ws (s t : S) (a : A) : W d s t a ≤ W d t s a := by
        apply lower
        intro g hg
        have H := upper d s t a (fun x y => g y x) ⟨fun x y => hg.1 y x,hg.2.2,hg.2.1⟩
        unfold cost at H ⊢
        rw [Finset.sum_comm] at H
        simpa only [sym] using H
      have wt (s t u : S) (a : A) : W d s u a ≤ W d s t a + W d t u a := by
        apply sub_le_iff_le_add'.mp
        apply lower
        intro g hg
        apply sub_le_iff_le_add'.mpr
        apply sub_le_iff_le_add.mp
        apply lower
        intro f hf
        let T (x y z : S) := f x y * g y z / P t a y
        have tn (x y z) : 0 ≤ T x y z := div_nonneg (mul_nonneg (hf.1 ..) (hg.1 ..)) (hP.1 ..)
        have row (x y) : ∑ z, T x y z = f x y := by
          simp only [T, ← Finset.sum_div, ← Finset.mul_sum, hg.2.1]
          by_cases h : P t a y = 0
          · have H := Finset.single_le_sum (f := fun i => f i y) (fun i _ => hf.1 i y) (Finset.mem_univ x)
            rw [hf.2.2, h] at H
            simp [h, le_antisymm H (hf.1 x y)]
          · field_simp
        have col (y z) : ∑ x, T x y z = g y z := by
          simp only [T, ← Finset.sum_div, ← Finset.sum_mul, hf.2.2]
          by_cases h : P t a y = 0
          · have H := Finset.single_le_sum (f := fun i => g y i) (fun i _ => hg.1 y i) (Finset.mem_univ z)
            rw [hg.2.1, h] at H
            simp [h, le_antisymm H (hg.1 y z)]
          · field_simp
        let j (x z : S) := ∑ y, T x y z
        have hj : IsCoupling (P s a) (P u a) j := by
          refine ⟨fun x z => Finset.sum_nonneg fun y _ => tn x y z, ?_, ?_⟩
          · intro x
            simp only [j, Finset.sum_comm (f := fun z y => T x y z), row, hf.2.1]
          · intro z
            simp only [j, Finset.sum_comm (f := fun x y => T x y z), col, hg.2.2]
        apply sub_le_iff_le_add.mpr
        apply (upper d s u a j hj).trans
        have perm (k : S → S → S → ℝ) :
            (∑ x, ∑ z, ∑ y, k x y z) = ∑ x, ∑ y, ∑ z, k x y z :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        unfold cost
        simp only [j, Finset.sum_mul]
        rw [perm]
        calc
          _ ≤ ∑ x, ∑ y, ∑ z, T x y z * (d x y + d y z) := Finset.sum_le_sum fun x _ =>
            Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun z _ =>
              mul_le_mul_of_nonneg_left (tri x y z) (tn x y z)
          _ = _ := by
            simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, row]
            rw [Finset.sum_comm (f := fun x y => ∑ z, T x y z * d y z)]
            congr 1
            apply Finset.sum_congr rfl
            intro y _
            rw [Finset.sum_comm]
            simp only [← Finset.sum_mul, col]
      refine ⟨fun s => le_antisymm (ciSup_le fun a => ?_) (fnn d nn s s), fnn d nn, ?_, ?_⟩
      · change (1-c)*|R s a - R s a| + c * W d s s a ≤ 0
        simp [wd]
      · have one (s t) : F d s t ≤ F d t s := by
          apply ciSup_le
          intro a
          apply le_trans _ (qle d t s a)
          change (1-c)*|R s a - R t a| + c*W d s t a ≤ (1-c)*|R t a - R s a| + c*W d t s a
          rw [abs_sub_comm (R s a)]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (ws s t a) hc0)
        exact fun s t => le_antisymm (one s t) (one t s)
      · intro s t u
        apply ciSup_le
        intro a
        apply le_trans _ (add_le_add (qle d s t a) (qle d t u a))
        have H := mul_le_mul_of_nonneg_left (wt s t u a) hc0
        have J := mul_le_mul_of_nonneg_left (abs_sub_le (R s a) (R t a) (R u a)) (sub_nonneg.mpr hc1.le)
        change (1-c)*_ + c*W d s u a ≤ (1-c)*_ + c*W d s t a + ((1-c)*_ + c*W d t u a)
        linarith
    have dp (n : ℕ) : IsPseudometric (D n) := by
      induction n with
      | zero => exact ⟨fun _ => rfl, fun _ _ => le_rfl, fun _ _ => rfl, fun _ _ _ => by simp [D]⟩
      | succ n ih => rw [step]; exact preserves _ ih
    exact ⟨fun s => tendsto_nhds_unique (lim s s) (by simpa only [(dp _).1] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0))),
      fun s t => ge_of_tendsto (lim s t) (Eventually.of_forall fun n => (dp n).2.1 s t),
      fun s t => tendsto_nhds_unique (lim s t) ((lim t s).congr fun n => (dp n).2.2.1 t s),
      fun s t u => le_of_tendsto_of_tendsto' (lim s u) ((lim s t).add (lim t u)) fun n => (dp n).2.2.2 s t u⟩

  apply hfinish hd
  change (1-c) * |optValue P R gamma s - optValue (aggKernel P phi) (aggReward R phi) gamma (phi s)| ≤
    avgClusterDist (bisimMetric P R c) phi s + gamma/(1-gamma) * ⨆ u, avgClusterDist (bisimMetric P R c) phi u
  clear hfinish havg hdiam hd d hnbhd heps eps
  classical
  let V := optValue P R gamma
  let W := optValue (aggKernel P phi) (aggReward R phi) gamma
  let e := fun u => (1-c) * |V u - W (phi u)|
  let g := avgClusterDist (bisimMetric P R c) phi
  let E := ⨆ u, e u
  let G := ⨆ u, g u
  haveI : Nonempty S := ⟨s⟩
  have finish (hstep : ∀ u, e u ≤ g u + gamma * E) : e s ≤ g s + gamma/(1-gamma)*G := by
    have hg (u : S) : g u ≤ G := le_ciSup (f := g) (Set.finite_range _).bddAbove u
    have hb : E ≤ G + gamma*E := ciSup_le fun u => (hstep u).trans (add_le_add (hg u) le_rfl)
    have hE : E ≤ G/(1-gamma) := (le_div_iff₀ (sub_pos.mpr hg1)).mpr (by linarith)
    calc
      e s ≤ g s + gamma * E := hstep s
      _ ≤ g s + gamma * (G / (1-gamma)) := by gcongr
      _ = _ := by ring
  let Q (v : S → ℝ) (x : S) (a : A) := R x a + gamma * ∑ z, P x a z * v z
  let T (v : S → ℝ) (x : S) := ⨆ a, Q v x a
  let U (k : C) (a : A) := aggReward R phi k a + gamma * ∑ j, aggKernel P phi k a j * W j
  have cardpos (k : C) : 0 < ((cluster phi k).card : ℝ) := by
    obtain ⟨x,hx⟩ := hphi k
    exact_mod_cast Finset.card_pos.mpr ⟨x, by simp [cluster,hx]⟩
  have fibers (f : S → ℝ) : (∑ j, ∑ z ∈ cluster phi j, f z) = ∑ z, f z :=
    Finset.sum_fiberwise Finset.univ phi f
  have hkernel : IsKernel (aggKernel P phi) := by
    constructor
    · intro k a j
      exact div_nonneg (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun z _ => hP.1 x a z) (cardpos k).le
    · intro k a
      simp only [aggKernel, ← Finset.sum_div]
      rw [Finset.sum_comm]
      simp_rw [fibers, hP.2]
      simp [ne_of_gt (cardpos k)]
  have avgQ (k a) : U k a = (∑ y ∈ cluster phi k, Q (W ∘ phi) y a) / (cluster phi k).card := by
    have inner (y : S) : (∑ j, (∑ z ∈ cluster phi j, P y a z) * W j) = ∑ z, P y a z * W (phi z) := by
      rw [← fibers (fun z => P y a z * W (phi z))]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro z hz
      rw [(Finset.mem_filter.mp hz).2]
    simp only [U, aggReward, aggKernel, div_mul_eq_mul_div, ← Finset.sum_div,
      Q, Finset.sum_add_distrib, ← Finset.mul_sum, Function.comp_apply]
    have swap : (∑ j, (∑ y ∈ cluster phi k, ∑ z ∈ cluster phi j, P y a z) * W j) =
        ∑ y ∈ cluster phi k, ∑ z, P y a z * W (phi z) := by
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun y _ => by simpa only [Finset.sum_mul] using inner y
    rw [swap]
    ring
  have havg (u : S) (a : A)
      (hl : ∀ y, (1-c)*|Q V u a - Q V y a| ≤ bisimMetric P R c u y) :
      (1-c)*|Q V u a - U (phi u) a| ≤ g u + gamma * E := by
    let F := cluster phi (phi u)
    have sc : 0 ≤ 1-c := sub_nonneg.mpr hc1.le
    have next (y : S) : (1-c)*|Q V y a - Q (W ∘ phi) y a| ≤ gamma * E := by
      have eq : Q V y a - Q (W ∘ phi) y a = gamma * ∑ z, P y a z * (V z - W (phi z)) := by
        simp [Q,mul_sub,Finset.sum_sub_distrib]
      rw [eq, abs_mul, abs_of_nonneg hg0, mul_left_comm]
      apply mul_le_mul_of_nonneg_left _ hg0
      calc
        _ ≤ (1-c)* ∑ z, |P y a z * (V z - W (phi z))| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs ..) sc
        _ ≤ ∑ z, P y a z * E := by
          rw [Finset.mul_sum]
          apply Finset.sum_le_sum
          intro z _
          rw [abs_mul, abs_of_nonneg (hP.1 ..), mul_left_comm]
          exact mul_le_mul_of_nonneg_left (le_ciSup (f := e) (Set.finite_range _).bddAbove z) (hP.1 ..)
        _ = E := by rw [← Finset.sum_mul,hP.2,one_mul]
    have each (y : S) : (1-c)*|Q V u a - Q (W ∘ phi) y a| ≤ bisimMetric P R c u y + gamma*E := by
      have h := mul_le_mul_of_nonneg_left (abs_sub_le (Q V u a) (Q V y a) (Q (W ∘ phi) y a)) sc
      rw [mul_add] at h
      exact h.trans (add_le_add (hl y) (next y))
    have den := cardpos (phi u)
    change 0 < (F.card : ℝ) at den
    rw [avgQ]
    change (1-c)*|_ - (∑ y ∈ F, _) / (F.card : ℝ)| ≤ (∑ y ∈ F, _) / (F.card : ℝ) + _
    have eq : Q V u a - (∑ y ∈ F, Q (W ∘ phi) y a) / F.card =
        (∑ y ∈ F, (Q V u a - Q (W ∘ phi) y a)) / F.card := by
      rw [Finset.sum_sub_distrib]; simp; field_simp
    rw [eq, abs_div, abs_of_pos den, ← mul_div_assoc]
    apply (div_le_iff₀ den).mpr
    calc
      _ ≤ (1-c)* ∑ y ∈ F, |Q V u a - Q (W ∘ phi) y a| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs ..) sc
      _ ≤ ∑ y ∈ F, (bisimMetric P R c u y + gamma*E) := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun y _ => each y
      _ = _ := by simp [Finset.sum_add_distrib]; field_simp <;> ring
  have supdiff (f h : A → ℝ) (b : ℝ) (hh : ∀ a, (1-c)*|f a-h a| ≤ b) :
      (1-c)*|(⨆ a, f a) - ⨆ a, h a| ≤ b := by
    have step (v w : A → ℝ) (hw : ∀ a, v a - w a ≤ b/(1-c)) :
        (⨆ a, v a) ≤ (⨆ a, w a) + b/(1-c) :=
      ciSup_le fun a => by linarith [hw a, le_ciSup (f := w) (Set.finite_range _).bddAbove a]
    have ep (a) := (le_div_iff₀ (sub_pos.mpr hc1)).2 (by simpa [mul_comm] using hh a)
    rw [mul_comm, ← le_div_iff₀ (sub_pos.mpr hc1), abs_le]
    constructor
    · linarith [step h f (fun a => by linarith [(abs_le.mp (ep a)).1])]
    · linarith [step f h (fun a => (abs_le.mp (ep a)).2)]
  have reduce (hV : ∀ x, V x = T V x) (hW : ∀ k, W k = ⨆ a, U k a)
      (hQ : ∀ x y a, (1-c)*|Q V x a-Q V y a| ≤ bisimMetric P R c x y) :
      e s ≤ g s + gamma/(1-gamma)*G := by
    apply finish
    intro x
    change (1-c)*|V x-W (phi x)| ≤ _
    rw [hV, hW]
    exact supdiff _ _ _ (fun a => havg x a (fun y => hQ x y a))
  have : Nonempty C := ⟨phi s⟩
  have facts : (T V = V ∧ Tendsto (fun n : ℕ => T^[n] 0) atTop (𝓝 V)) ∧
      (∀ k, W k = ⨆ a, U k a) := by
    constructor
    all_goals
      have bellS {X : Type _} [Fintype X] [DecidableEq X] [Nonempty X]
          (p : X → A → X → ℝ) (hp : IsKernel p) (rwd : X → A → ℝ) :
          let q := fun (v : X → ℝ) x a => rwd x a + gamma * ∑ y, p x a y * v y
          let t := fun v x => ⨆ a, q v x a
          t (optValue p rwd gamma) = optValue p rwd gamma ∧
            Tendsto (fun n : ℕ => t^[n] 0) atTop (𝓝 (optValue p rwd gamma)) := by
        intro q t
        have shift (v w : X → ℝ) (b : ℝ) (h : ∀ x, v x ≤ w x + b) (x a) :
            q v x a ≤ q w x a + gamma*b := by
          have hh := Finset.sum_le_sum (s := Finset.univ) fun y _ =>
            mul_le_mul_of_nonneg_left (h y) (hp.1 x a y)
          simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,hp.2,one_mul] at hh
          dsimp only [q]
          linarith [mul_le_mul_of_nonneg_left hh hg0]
        have upper (v : X → ℝ) (x a) : q v x a ≤ t v x := le_ciSup (Set.finite_range _).bddAbove a
        have td (v w : X → ℝ) (x : X) : t v x ≤ t w x + gamma * dist v w := by
          apply ciSup_le
          intro a
          have h (y : X) : v y ≤ w y + dist v w := by
            have hh := dist_le_pi_dist v w y
            rw [Real.dist_eq] at hh
            linarith [le_abs_self (v y-w y)]
          linarith [shift v w _ h x a, upper w x a]
        have con : ContractingWith ⟨gamma,hg0⟩ t := by
          refine ⟨hg1,LipschitzWith.of_dist_le_mul fun v w => ?_⟩
          apply (dist_pi_le_iff (mul_nonneg hg0 dist_nonneg)).2
          intro x
          rw [Real.dist_eq,abs_le]
          have hh := td w v x
          rw [dist_comm w v] at hh
          constructor <;> linarith [td v w x]
        let L := con.fixedPoint t
        have fix : t L = L := con.fixedPoint_isFixedPt
        have pol (pi : X → A → ℝ) (hpi : IsPolicy pi) (x : X) :
            policyValue p rwd gamma pi x = ∑ a, pi x a * q (policyValue p rwd gamma pi) x a := by
          let K : X → X → ℝ := policyKernel p pi
          let r : X → ℝ := policyReward rwd pi
          let M : Matrix X X ℝ := Matrix.of K
          let u : ℕ → X → ℝ := fun n x => gamma ^ n * ((M ^ n).mulVec r) x
          let V : ℕ → X → ℝ := fun N x => ∑ n ∈ Finset.range N, u n x
          let Br : ℝ := ∑ x : X, |r x|
          have hK_nonneg : ∀ x y, 0 ≤ K x y := by
            intro x y
            exact Finset.sum_nonneg fun a _ => mul_nonneg (hpi.1 x a) (hp.1 x a y)
          have hK_sum : ∀ x, ∑ y, K x y = 1 := by
            intro x
            change ∑ y, ∑ a, pi x a * p x a y = 1
            rw [Finset.sum_comm]
            have h1 : ∀ a, ∑ y, pi x a * p x a y = pi x a := by
              intro a
              rw [← Finset.mul_sum, hp.2 x a, mul_one]
            rw [Finset.sum_congr rfl fun a _ => h1 a]
            exact hpi.2 x
          have hr_le : ∀ x, |r x| ≤ Br := fun x =>
            Finset.single_le_sum (fun y _ => abs_nonneg (r y)) (Finset.mem_univ x)
          have hu_zero : ∀ x, u 0 x = r x := by
            intro x
            change gamma ^ 0 * (((M ^ 0).mulVec r) x) = r x
            rw [pow_zero, pow_zero, one_mul, Matrix.one_mulVec]
          have hu_succ : ∀ n x, u (n + 1) x = gamma * ∑ x', K x x' * u n x' := by
            intro n x
            have hM : ((M ^ (n + 1)).mulVec r) x = ∑ x', K x x' * ((M ^ n).mulVec r) x' := by
              rw [pow_succ', ← Matrix.mulVec_mulVec]
              rfl
            change gamma ^ (n + 1) * (((M ^ (n + 1)).mulVec r) x) = _
            rw [hM, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x' _ => ?_
            change gamma ^ (n + 1) * (K x x' * ((M ^ n).mulVec r) x') =
              gamma * (K x x' * (gamma ^ n * ((M ^ n).mulVec r) x'))
            ring
          have hV_zero : ∀ x, V 0 x = 0 := fun _ => rfl
          have hV_succ : ∀ N x, V (N + 1) x = r x + gamma * ∑ x', K x x' * V N x' := by
            intro N x
            change ∑ n ∈ Finset.range (N + 1), u n x = _
            rw [Finset.sum_range_succ', hu_zero x, add_comm]
            congr 1
            calc ∑ n ∈ Finset.range N, u (n + 1) x
                = ∑ n ∈ Finset.range N, gamma * ∑ x', K x x' * u n x' :=
                  Finset.sum_congr rfl fun n _ => hu_succ n x
              _ = gamma * ∑ n ∈ Finset.range N, ∑ x', K x x' * u n x' := by
                  rw [← Finset.mul_sum]
              _ = gamma * ∑ x', ∑ n ∈ Finset.range N, K x x' * u n x' := by
                  rw [Finset.sum_comm]
              _ = gamma * ∑ x', K x x' * V N x' := by
                  congr 1
                  refine Finset.sum_congr rfl fun x' _ => ?_
                  rw [← Finset.mul_sum]
          have hM_bound : ∀ n x, |((M ^ n).mulVec r) x| ≤ Br := by
            intro n
            induction n with
            | zero =>
              intro x
              have h0 : ((M ^ 0).mulVec r) x = r x := by
                rw [pow_zero, Matrix.one_mulVec]
              rw [h0]
              exact hr_le x
            | succ n ih =>
              intro x
              have hM : ((M ^ (n + 1)).mulVec r) x = ∑ x', K x x' * ((M ^ n).mulVec r) x' := by
                rw [pow_succ', ← Matrix.mulVec_mulVec]
                rfl
              rw [hM]
              calc |∑ x', K x x' * ((M ^ n).mulVec r) x'|
                  ≤ ∑ x', |K x x' * ((M ^ n).mulVec r) x'| := Finset.abs_sum_le_sum_abs _ _
                _ = ∑ x', K x x' * |((M ^ n).mulVec r) x'| := by
                    refine Finset.sum_congr rfl fun x' _ => ?_
                    rw [abs_mul, abs_of_nonneg (hK_nonneg x x')]
                _ ≤ ∑ x', K x x' * Br :=
                    Finset.sum_le_sum fun x' _ => mul_le_mul_of_nonneg_left (ih x') (hK_nonneg x x')
                _ = Br := by
                    rw [← Finset.sum_mul, hK_sum x, one_mul]
          have hu_bound : ∀ x n, ‖u n x‖ ≤ gamma ^ n * Br := by
            intro x n
            rw [Real.norm_eq_abs]
            change |gamma ^ n * ((M ^ n).mulVec r) x| ≤ gamma ^ n * Br
            rw [abs_mul, abs_of_nonneg (pow_nonneg hg0 n)]
            exact mul_le_mul_of_nonneg_left (hM_bound n x) (pow_nonneg hg0 n)
          have hu_summable : ∀ x, Summable (fun n => u n x) := by
            intro x
            have h1 : Summable (fun n : ℕ => gamma ^ n * Br) :=
              (summable_geometric_of_lt_one hg0 hg1).mul_right Br
            have h2 : Summable (fun n : ℕ => ‖u n x‖) :=
              Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (hu_bound x) h1
            exact h2.of_norm
          have hV_tendsto : ∀ x, Tendsto (fun N => V N x) atTop (𝓝 (policyValue p rwd gamma pi x)) := by
            intro x
            exact ((hu_summable x).hasSum).tendsto_sum_nat

          let z := policyValue p rwd gamma pi
          have lim : Tendsto (fun n => r x + gamma * ∑ y, K x y * V n y) atTop
              (𝓝 (r x + gamma * ∑ y, K x y * z y)) :=
            tendsto_const_nhds.add ((tendsto_finsetSum _ fun y _ => (hV_tendsto y).const_mul _).const_mul _)
          have val : z x = r x + gamma * ∑ y, K x y * z y := by
            apply tendsto_nhds_unique ((hV_tendsto x).comp (tendsto_add_atTop_nat 1))
            simpa only [Function.comp_def,hV_succ] using lim
          change z x = _
          rw [val]
          dsimp only [q,r,policyReward,K,policyKernel]
          simp only [mul_add,Finset.sum_add_distrib]
          congr 1
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro a _
          simp_rw [mul_assoc, ← Finset.mul_sum]
          ring
        have avgshift (pi : X → A → ℝ) (hpi : IsPolicy pi) (v w : X → ℝ) (x : X)
            (b : ℝ) (h : ∀ y, v y ≤ w y+b) :
            (∑ a, pi x a * q v x a) ≤ (∑ a, pi x a * q w x a) + gamma*b := by
          have hh := Finset.sum_le_sum (s := Finset.univ) fun a _ =>
            mul_le_mul_of_nonneg_left (shift v w b h x a) (hpi.1 x a)
          simpa only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,hpi.2,one_mul] using hh
        have compare (v w : X → ℝ) (h : ∀ b, (∀ y, v y ≤ w y+b) → ∀ x, v x ≤ w x + gamma*b) :
            ∀ x, v x ≤ w x := by
          let b := ⨆ x, v x - w x
          have hb (x) : v x-w x ≤ b := le_ciSup (f := fun y => v y - w y) (Set.finite_range _).bddAbove x
          have hb' : b ≤ gamma*b := ciSup_le fun x => by linarith [h b (fun y => by linarith [hb y]) x]
          have hn : b ≤ 0 := by
            by_contra! hpos
            nlinarith [mul_pos (sub_pos.mpr hg1) hpos] 
          intro x
          linarith [hb x]
        have dom (pi : {pi : X → A → ℝ // IsPolicy pi}) : ∀ x, policyValue p rwd gamma pi x ≤ L x := by
          apply compare
          intro b hb x
          rw [pol pi pi.2 x]
          apply (avgshift _ pi.2 _ _ x b hb).trans
          apply add_le_add_left
          have hh := Finset.sum_le_sum (s := Finset.univ) fun a _ =>
            mul_le_mul_of_nonneg_left (upper L x a) (pi.2.1 x a)
          simpa only [← Finset.sum_mul, pi.2.2, one_mul, fix] using hh
        have sel (x : X) : ∃ a, q L x a = L x := by
          obtain ⟨a,_,ha⟩ := Finset.exists_max_image Finset.univ (q L x) Finset.univ_nonempty
          have he : t L x ≤ q L x a := ciSup_le fun i => ha i (Finset.mem_univ i)
          exact ⟨a, by rw [← congrFun fix x]; exact le_antisymm (upper L x a) he⟩
        choose sigma hs using sel
        let pi := detPolicy sigma
        have hp' : IsPolicy pi := ⟨fun x a => by dsimp [pi,detPolicy]; split <;> norm_num,
          fun x => by simp [pi,detPolicy]⟩
        have rev : ∀ x, L x ≤ policyValue p rwd gamma pi x := by
          apply compare
          intro b hb x
          have hh := shift _ _ b hb x (sigma x)
          have hv := pol pi hp' x
          simp [pi,detPolicy] at hv
          rw [hs,hv.symm] at hh
          exact hh
        have ident : optValue p rwd gamma = L := by
          funext x
          let i : {pi : X → A → ℝ // IsPolicy pi} := ⟨pi,hp'⟩
          have : Nonempty {pi : X → A → ℝ // IsPolicy pi} := ⟨i⟩
          exact le_antisymm (ciSup_le fun j => dom j x) ((rev x).trans
            (le_ciSup (f := fun j : {pi : X → A → ℝ // IsPolicy pi} => policyValue p rwd gamma j x)
              ⟨L x,by rintro _ ⟨j,rfl⟩; exact dom j x⟩ i))
        rw [ident]
        exact ⟨fix,con.tendsto_iterate_fixedPoint 0⟩
      first
      | exact bellS P hP R
      | exact fun k => (congrFun (bellS (aggKernel P phi) hkernel (aggReward R phi)).1 k).symm
  obtain ⟨orig,agg⟩ := facts
  have hc0 := hg0.trans hgc
  have hc_sub_nn := (sub_pos.mpr hc1).le
  have metricBound (n : ℕ) (x y : S) : ((bisimOperator P R c)^[n] 0) x y ≤ bisimMetric P R c x y := by
    have prodCouple (s t : S) (a : A) : IsCoupling (P s a) (P t a)
        (fun x y => P s a x * P t a y) := by
      exact ⟨fun x y => mul_nonneg (hP.1 ..) (hP.1 ..),
        fun x => by rw [← Finset.mul_sum, hP.2, mul_one],
        fun y => by rw [← Finset.sum_mul, hP.2, one_mul]⟩
    have costShift (mu nu : S → ℝ) (hmu : ∑ x, mu x = 1)
        (g : S → S → ℝ) (hg : IsCoupling mu nu g) (d e : S → S → ℝ)
        (B : ℝ) (hb : ∀ x y, d x y ≤ e x y + B) :
        (∑ x, ∑ y, g x y * d x y) ≤ (∑ x, ∑ y, g x y * e x y) + B := by
      calc
        _ ≤ ∑ x, ∑ y, g x y * (e x y + B) := Finset.sum_le_sum fun x _ =>
          Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hb x y) (hg.1 x y)
        _ = _ := by simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hg.2.1, hmu, one_mul]
    let cost (d g : S → S → ℝ) := ∑ x, ∑ y, g x y * d x y
    let W (d : S → S → ℝ) (s t : S) (a : A) := wasserstein1 d (P s a) (P t a)
    have lower (d : S → S → ℝ) (s t : S) (a : A) (b : ℝ)
        (h : ∀ g, IsCoupling (P s a) (P t a) g → b ≤ cost d g) : b ≤ W d s t a :=
      le_csInf ⟨_, _, prodCouple s t a, rfl⟩ (by rintro _ ⟨g,hg,rfl⟩; exact h g hg)
    have point (d e : S → S → ℝ) (x y : S) : d x y ≤ e x y + dist d e := by
      have H := (dist_le_pi_dist (d x) (e x) y).trans (dist_le_pi_dist d e x)
      rw [Real.dist_eq] at H
      linarith [le_abs_self (d x y - e x y)]
    have upper (d : S → S → ℝ) (s t : S) (a : A) (g) (hg : IsCoupling (P s a) (P t a) g) :
        W d s t a ≤ cost d g := by
      unfold W wasserstein1
      apply csInf_le
      swap
      · exact ⟨g,hg,rfl⟩
      refine ⟨-dist (0 : S → S → ℝ) d, ?_⟩
      rintro _ ⟨f,hf,rfl⟩
      have H := costShift _ _ (hP.2 s a) f hf 0 d _ (point 0 d)
      simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero] at H
      linarith
    have wshift (d e : S → S → ℝ) (B) (hb : ∀ x y, d x y ≤ e x y + B) (s t a) :
        W d s t a ≤ W e s t a + B := by
      apply sub_le_iff_le_add.mp
      apply lower
      intro g hg
      exact sub_le_iff_le_add.mpr ((upper d s t a g hg).trans (costShift _ _ (hP.2 ..) g hg d e B hb))
    let F := bisimOperator P R c
    let Q (d : S → S → ℝ) (s t : S) (a : A) := (1-c)*|R s a - R t a| + c * W d s t a
    have qle (d s t a) : Q d s t a ≤ F d s t := le_ciSup (Set.finite_range _).bddAbove a
    have fshift (d e : S → S → ℝ) (B) (hb : ∀ x y, d x y ≤ e x y + B) (s t) :
        F d s t ≤ F e s t + c*B := by
      apply ciSup_le
      intro a
      have H := mul_le_mul_of_nonneg_left (wshift d e B hb s t a) hc0
      have J := qle e s t a
      change (1-c)*_ + c * W d s t a ≤ _
      dsimp only [Q] at J
      linarith
    have contract : ContractingWith ⟨c,hc0⟩ F := by
      refine ⟨hc1, LipschitzWith.of_dist_le_mul fun d e => ?_⟩
      change dist (F d) (F e) ≤ c * dist d e
      apply (dist_pi_le_iff (mul_nonneg hc0 dist_nonneg)).2
      intro s
      apply (dist_pi_le_iff (mul_nonneg hc0 dist_nonneg)).2
      intro t
      rw [Real.dist_eq, abs_le]
      have H := fshift e d _ (point e d) s t
      rw [dist_comm e d] at H
      constructor <;> linarith [fshift d e _ (point d e) s t]
    have wnn (d : S → S → ℝ) (h : ∀ x y, 0 ≤ d x y) (s t a) : 0 ≤ W d s t a :=
      lower _ _ _ _ _ fun g hg => Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
        mul_nonneg (hg.1 x y) (h x y)
    have fnn (d : S → S → ℝ) (h : ∀ x y, 0 ≤ d x y) (s t) : 0 ≤ F d s t := by
      let a : A := Classical.arbitrary A
      exact (add_nonneg (mul_nonneg (sub_nonneg.mpr hc1.le) (abs_nonneg _))
        (mul_nonneg hc0 (wnn d h s t a))).trans (qle d s t a)
    let D (n : ℕ) := F^[n] 0
    have step (n) : D (n+1) = F (D n) := Function.iterate_succ_apply' ..
    have inc (n : ℕ) : D n ≤ D (n+1) := by
      induction n with
      | zero => exact fnn 0 (fun _ _ => le_rfl)
      | succ n ih =>
        rw [step (n+1), step n]
        intro s t
        simpa only [mul_zero, add_zero, step n] using fshift (D n) (D (n+1)) 0 (fun x y => by simpa using ih x y) s t
    let L := contract.fixedPoint F
    have lim (s t : S) : Tendsto (fun n => D n s t) atTop (𝓝 (L s t)) :=
      (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (contract.tendsto_iterate_fixedPoint 0) s) t)
    have ident : bisimMetric P R c = L := by
      funext s t
      have mono : Monotone (fun n => D n s t) := monotone_nat_of_le_succ fun n => inc n s t
      exact tendsto_nhds_unique (tendsto_atTop_ciSup mono
        ⟨L s t, by rintro _ ⟨n,rfl⟩; exact mono.ge_of_tendsto (lim s t) n⟩) (lim s t)
    rw [ident]
    exact (monotone_nat_of_le_succ (fun m => inc m x y)).ge_of_tendsto (lim x y) n
  let d (n : ℕ) := (bisimOperator P R c)^[n] 0
  let v (n : ℕ) := T^[n] 0
  have advance (n : ℕ) (ih : ∀ x y, (1-c)*|v n x-v n y| ≤ d n x y) (x y : S) (a : A) :
      (1-c)*|Q (v n) x a - Q (v n) y a| ≤ d (n+1) x y := by
    let K (x z : S) := P x a z
    have coupling : IsCoupling (K x) (K y) (fun i j => K x i * K y j) :=
      ⟨fun i j => mul_nonneg (hP.1 ..) (hP.1 ..),
        fun i => by rw [← Finset.mul_sum, show ∑ j, K y j = 1 from hP.2 y a,mul_one],
        fun j => by rw [← Finset.sum_mul, show ∑ i, K x i = 1 from hP.2 x a,one_mul]⟩
    let D : ℝ := |∑ x', K x x' * v n x' - ∑ y', K y y' * v n y'|
    have hD_nonneg : 0 ≤ D := abs_nonneg _
    have hD_le : (1 - c) * D ≤ wasserstein1 (d n) (K x) (K y) := by
      unfold wasserstein1
      apply le_csInf
      · exact ⟨_, ⟨fun x' y' => K x x' * K y y', coupling, rfl⟩⟩
      rintro _ ⟨g, hg, rfl⟩
      have h_diff : ∑ x', K x x' * v n x' - ∑ y', K y y' * v n y' =
          ∑ x', ∑ y', g x' y' * (v n x' - v n y') := by
        have h1 : ∑ x', K x x' * v n x' = ∑ x', ∑ y', g x' y' * v n x' := by
          refine Finset.sum_congr rfl fun x' _ => ?_
          rw [← hg.2.1 x', Finset.sum_mul]
        have h2 : ∑ y', K y y' * v n y' = ∑ x', ∑ y', g x' y' * v n y' := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y' _ => ?_
          rw [← hg.2.2 y', Finset.sum_mul]
        rw [h1, h2, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x' _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun y' _ => ?_
        rw [← mul_sub]
      have h_abs : D ≤ ∑ x', ∑ y', g x' y' * |v n x' - v n y'| := by
        change |∑ x', K x x' * v n x' - ∑ y', K y y' * v n y'| ≤ _
        rw [h_diff]
        calc |∑ x', ∑ y', g x' y' * (v n x' - v n y')|
            ≤ ∑ x', |∑ y', g x' y' * (v n x' - v n y')| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ x', ∑ y', |g x' y' * (v n x' - v n y')| :=
              Finset.sum_le_sum fun x' _ => Finset.abs_sum_le_sum_abs _ _
          _ = ∑ x', ∑ y', g x' y' * |v n x' - v n y'| := by
              refine Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun y' _ => ?_
              rw [abs_mul, abs_of_nonneg (hg.1 x' y')]
      calc (1 - c) * D
          ≤ (1 - c) * ∑ x', ∑ y', g x' y' * |v n x' - v n y'| :=
            mul_le_mul_of_nonneg_left h_abs hc_sub_nn
        _ = ∑ x', ∑ y', g x' y' * ((1 - c) * |v n x' - v n y'|) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x' _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y' _ => ?_
            ring
        _ ≤ ∑ x', ∑ y', g x' y' * d n x' y' :=
            Finset.sum_le_sum fun x' _ => Finset.sum_le_sum fun y' _ =>
              mul_le_mul_of_nonneg_left (ih x' y') (hg.1 x' y')
    have hab : |Q (v n) x a - Q (v n) y a| ≤ |R x a - R y a| + gamma*D := by
      dsimp only [Q]
      rw [show R x a + gamma * (∑ z, P x a z * v n z) - (R y a + gamma * ∑ z, P y a z * v n z) =
        (R x a - R y a) + gamma*((∑ z, K x z * v n z) - ∑ z, K y z * v n z) by dsimp [K]; ring]
      simpa only [abs_mul, abs_of_nonneg hg0,D] using abs_add_le (R x a - R y a)
        (gamma*((∑ z, K x z * v n z) - ∑ z, K y z * v n z))
    have ha : (1-c)*|R x a-R y a| + c*wasserstein1 (d n) (K x) (K y) ≤ d (n+1) x y := by
      dsimp only [d]
      rw [Function.iterate_succ_apply']
      exact le_ciSup (f := fun b => (1-c)*|R x b-R y b| +
        c*wasserstein1 (d n) (P x b) (P y b)) (Set.finite_range _).bddAbove a
    apply le_trans _ ha
    nlinarith only [mul_le_mul_of_nonneg_left hab hc_sub_nn,
      mul_le_mul_of_nonneg_left hD_le hc0,
      mul_le_mul_of_nonneg_right hgc (mul_nonneg hc_sub_nn hD_nonneg)]
  have vlip (n : ℕ) : ∀ x y, (1-c)*|v n x-v n y| ≤ d n x y := by
    induction n with
    | zero => simp [v,d]
    | succ n ih =>
      intro x y
      change (1-c)*|(T^[n+1] 0) x - (T^[n+1] 0) y| ≤ _
      rw [Function.iterate_succ_apply']
      exact supdiff _ _ _ (advance n ih x y)
  apply reduce (fun x => (congrFun orig.1 x).symm) agg
  intro x y a
  have limq (j : S) : Tendsto (fun n => Q (v n) j a) atTop (𝓝 (Q V j a)) :=
    tendsto_const_nhds.add ((tendsto_finsetSum _ fun z _ =>
      (tendsto_pi_nhds.mp orig.2 z).const_mul (P j a z)).const_mul gamma)
  exact le_of_tendsto (((limq x).sub (limq y)).abs.const_mul (1-c)) (Filter.Eventually.of_forall
    fun n => (advance n (vlip n) x y a).trans (metricBound (n+1) x y))

end DeepBisimulationControl

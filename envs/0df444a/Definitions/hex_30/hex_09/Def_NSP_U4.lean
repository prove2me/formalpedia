-- Prove2me | Definitions.hex_30.hex_09.Def_NSP_U4
-- name    : NSP_U4
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T14:26:05.863186+00:00
-- url     : https://prove2.me/theorems/30094e96-f7d3-558d-80c5-b3f7212173bb
-- title:
--   Measurability and the probability of the good event
-- statement:
--   Support library (part 4). Proves measurability and tape-locality of the abstract randomized run, and that with probability at least -\delta$ under the Gaussian tape law every Monte Carlo center is untruncated and within $\varepsilon/64$ of its expected numerical sample (adaptive union bound over centers with fresh Gaussian blocks and a Hilbert-space Bernstein inequality).
-- source:
--   Martinez-Rubio, Guzman: Stable Movement for Nondual Lipschitz Convex Optimization (mission resource); formalization support library

import Definitions.hex_58.hex_07.Def_NSP_U3b
import Theorems.hex_8b.hex_ae.Thm_SupportVectorMachines_Concentration_theorem_6_14_bernstein_hilbert_space

section
open NondualStable.Optimization

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace NSI.MEAS
variable {d : ℕ} {α : Type*} [MeasurableSpace α]

lemma comap_meas_iff {β γ : Type*} [mγ : MeasurableSpace γ] (e : β → γ) {f : α → β} :
    @Measurable α β _ (mγ.comap e) f ↔ Measurable (e ∘ f) := by
  rw [measurable_iff_comap_le, measurable_iff_comap_le, MeasurableSpace.comap_comp]

@[fun_prop] lemma m_dotV {x y : α → Vec d} (hx : Measurable x) (hy : Measurable y) :
    Measurable (fun a => dotV (x a) (y a)) := by
  unfold dotV; fun_prop

@[fun_prop] lemma m_nrm (e : ℝ) {x : α → Vec d} (hx : Measurable x) :
    Measurable (fun a => nrm e (x a)) := by
  unfold nrm powSum; fun_prop

lemma m_sgnR : Measurable sgnR := by
  unfold sgnR
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
    (Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const measurable_const)

@[fun_prop] lemma m_sgnR' {x : α → ℝ} (hx : Measurable x) : Measurable (fun a => sgnR (x a)) :=
  m_sgnR.comp hx

@[fun_prop] lemma m_supAbs {x : α → Vec d} (hx : Measurable x) : Measurable (fun a => supAbs (x a)) := by
  unfold supAbs; exact Measurable.iSup fun i => by fun_prop

@[fun_prop] lemma m_cutVal {C : α → ℕ → Vec d × ℝ} (hC : Measurable C) (i : ℕ) {x : α → Vec d}
    (hx : Measurable x) : Measurable (fun a => cutVal (C a) i (x a)) := by
  unfold cutVal; fun_prop

lemma m_foldl {β γ : Type*} [MeasurableSpace β] (l : List γ) (f : α → β → γ → β)
    (hf : ∀ c, Measurable (fun p : α × β => f p.1 p.2 c)) {init : α → β} (hi : Measurable init) :
    Measurable (fun a => l.foldl (f a) (init a)) := by
  induction l generalizing init with
  | nil => simpa
  | cons c l ih => simp only [List.foldl_cons]; exact ih ((hf c).comp (measurable_id.prodMk hi))

lemma m_iterate {β : Type*} [MeasurableSpace β] (F : α → β → β)
    (hF : Measurable (fun p : α × β => F p.1 p.2)) (K : ℕ) {init : α → β} (hi : Measurable init) :
    Measurable (fun a => (F a)^[K] (init a)) := by
  induction K with
  | zero => simpa
  | succ K ih =>
    simp only [Function.iterate_succ_apply']
    exact hF.comp (measurable_id.prodMk ih)

@[fun_prop] lemma m_model (n : ℕ) {C : α → ℕ → Vec d × ℝ} (hC : Measurable C) {x : α → Vec d}
    (hx : Measurable x) : Measurable (fun a => model n (C a) (x a)) := by
  unfold model
  exact m_foldl _ (fun a m i => max m (cutVal (C a) i (x a))) (fun i => by fun_prop) (by fun_prop)

lemma m_vget (i : ℕ) : Measurable (fun x : Vec d => vget x i) := by
  unfold vget; split_ifs <;> fun_prop

lemma m_argmaxAbs : Measurable (argmaxAbs : Vec d → ℕ) := by
  unfold argmaxAbs
  refine measurable_fst.comp (m_foldl _ (fun (c : Vec d) (p : ℕ × ℝ) i =>
    if p.2 < |vget c i| then (i, |vget c i|) else p) (fun i => ?_) measurable_const)
  refine Measurable.ite (measurableSet_lt (by fun_prop) ((m_vget i).comp measurable_fst).abs) ?_ ?_
  · exact measurable_const.prodMk ((m_vget i).comp measurable_fst).abs
  · fun_prop

@[fun_prop] lemma m_lmo (a1 : Bool) (ex : ℝ) {c : α → Vec d} (hc : Measurable c) :
    Measurable (fun a => lmo a1 ex (c a)) := by
  unfold lmo
  cases a1
  · simp only [Bool.false_eq_true, if_false]; fun_prop
  · simp only [if_true]
    refine measurable_pi_lambda _ fun i => ?_
    refine Measurable.ite ?_ (Measurable.ite (measurableSet_lt (by fun_prop) measurable_const)
      measurable_const measurable_const) measurable_const
    have h1 : MeasurableSet {a | argmaxAbs (c a) = i.val} :=
      (m_argmaxAbs.comp hc) (measurableSet_singleton i.val)
    simpa only [eq_comm] using h1

def encMW (s : MWState d) : (ℕ → ℝ) × Vec d × ℝ := (s.w, s.xs, s.dbest)
@[instance_reducible] def mMW : MeasurableSpace (MWState d) := MeasurableSpace.comap encMW inferInstance
attribute [local instance] mMW

lemma m_MW_iff {f : α → MWState d} :
    Measurable f ↔ Measurable (fun a => (f a).w) ∧ Measurable (fun a => (f a).xs) ∧
      Measurable (fun a => (f a).dbest) := by
  rw [show Measurable f ↔ Measurable (encMW ∘ f) from comap_meas_iff encMW]
  simp only [encMW, Function.comp_def]
  constructor
  · intro h
    exact ⟨measurable_fst.comp h, measurable_fst.comp (measurable_snd.comp h),
      measurable_snd.comp (measurable_snd.comp h)⟩
  · rintro ⟨h1, h2, h3⟩
    exact h1.prodMk (h2.prodMk h3)

lemma m_mwRound (n : ℕ) (a1 : Bool) (ex η : ℝ) {C : α → ℕ → Vec d × ℝ} (hC : Measurable C)
    {U : α → ℝ} (hU : Measurable U) :
    Measurable (fun p : α × MWState d => mwRound n (C p.1) a1 ex (U p.1) η p.2) := by
  have hs := (m_MW_iff (f := fun p : α × MWState d => p.2)).1 measurable_snd
  obtain ⟨hw, hxs, hdb⟩ := hs
  have hw' : ∀ i, Measurable (fun p : α × MWState d => p.2.w i) := fun i =>
    (measurable_pi_apply i).comp hw
  have hf : Measurable (fun p : α × MWState d => p.1) := measurable_fst
  have hC' := hC.comp hf
  have hU' := hU.comp hf
  have hc : Measurable (fun p : α × MWState d => (fun k => ∑ i ∈ Finset.range n,
      p.2.w i / (∑ i ∈ Finset.range n, p.2.w i) * (C p.1 i).1 k : Vec d)) := by
    refine measurable_pi_lambda _ fun k => ?_
    simp only [Function.comp_def] at hC'
    fun_prop
  rw [m_MW_iff]
  refine ⟨?_, ?_, ?_⟩
  · refine measurable_pi_lambda _ fun i => ?_
    simp only [mwRound]
    simp only [Function.comp_def] at hC' hU'
    have := m_lmo a1 ex hc
    fun_prop
  · simp only [mwRound]
    have := m_lmo a1 ex hc
    fun_prop
  · simp only [mwRound]
    have := m_lmo a1 ex hc
    simp only [Function.comp_def] at hC'
    fun_prop

lemma m_cert (n : ℕ) (a1 : Bool) (ex η : ℝ) (K : ℕ) {C : α → ℕ → Vec d × ℝ} (hC : Measurable C)
    {U ell : α → ℝ} (hU : Measurable U) (hell : Measurable ell) :
    Measurable (fun a => cert n (C a) a1 ex (U a) (ell a) η K) := by
  have hit : Measurable (fun a => (mwRound n (C a) a1 ex (U a) η)^[K] ⟨fun _ => 1, 0, ell a⟩) :=
    m_iterate _ (m_mwRound n a1 ex η hC hU) K ((m_MW_iff).2 ⟨measurable_const, measurable_const, hell⟩)
  obtain ⟨_, hxs, hdb⟩ := (m_MW_iff).1 hit
  have hy : Measurable (fun a => (1 / (K : ℝ)) •
      ((mwRound n (C a) a1 ex (U a) η)^[K] ⟨fun _ => 1, 0, ell a⟩).xs) := (measurable_const (a := (1 / (K : ℝ)))).smul hxs
  exact hdb.prodMk ((m_model n hC hy).prodMk hy)

@[fun_prop] lemma m_gradNorm (e : ℝ) {x : α → Vec d} (hx : Measurable x) :
    Measurable (fun a => gradNorm e (x a)) := by
  unfold gradNorm; exact measurable_pi_lambda _ fun i => by fun_prop

@[fun_prop] lemma m_gradHalfSq (e : ℝ) {x : α → Vec d} (hx : Measurable x) :
    Measurable (fun a => gradHalfSq e (x a)) := by
  unfold gradHalfSq; exact measurable_pi_lambda _ fun i => by fun_prop

@[fun_prop] lemma m_posP {x : α → ℝ} (hx : Measurable x) : Measurable (fun a => posP (x a)) := by
  unfold posP; fun_prop

lemma m_ind_pos {x : α → ℝ} (hx : Measurable x) : Measurable (fun a => ind (0 < x a)) := by
  unfold ind
  exact Measurable.ite (measurableSet_lt measurable_const hx) measurable_const measurable_const

section SPsec
variable (P : SP) (n : ℕ) {C : α → ℕ → Vec d × ℝ} (hC : Measurable C) {h : α → ℝ} (hh : Measurable h)
  {g : α → Vec d} (hg : Measurable g) {u v : α → Vec d} (hu : Measurable u) (hv : Measurable v)
include hC hh hu hv

lemma m_pen : Measurable (fun a => pen P n (C a) (h a) (u a) (v a)) := by
  unfold pen; fun_prop

lemma m_viol : Measurable (fun a => viol P n (C a) (h a) (u a) (v a)) := by
  unfold viol
  exact m_foldl _ (fun a m i => max m (cutVal (C a) i (u a + v a) - h a)) (fun i => by fun_prop)
    (by fun_prop)

include hg in
lemma m_Phi : Measurable (fun a => Phi P n (C a) (h a) (g a) (u a) (v a)) := by
  unfold Phi Fobj; have := m_pen P n hC hh hu hv; fun_prop

include hg in
lemma m_subgrad : Measurable (fun a => subgrad P n (C a) (h a) (g a) (u a) (v a)) := by
  unfold subgrad
  simp only
  have i1 := m_ind_pos (x := fun a => nrm 1 (u a) - P.R1) (by fun_prop)
  have i2 := m_ind_pos (x := fun a => nrm P.a (u a + v a) - 1) (by fun_prop)
  have i3 := m_ind_pos (x := fun a => nrm P.b (v a) - P.Rb) (by fun_prop)
  have i4 : ∀ i, Measurable (fun a => ind (0 < cutVal (C a) i (u a + v a) - h a)) := fun i =>
    m_ind_pos (by fun_prop)
  refine Measurable.prodMk (measurable_pi_lambda _ fun k => ?_) (measurable_pi_lambda _ fun k => ?_)
  · fun_prop
  · fun_prop
end SPsec

lemma m_projB (ρ : ℝ) {u v : α → Vec d} (hu : Measurable u) (hv : Measurable v) :
    Measurable (fun a => projB ρ (u a) (v a)) := by
  unfold projB
  simp only
  exact Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) (by fun_prop) (by fun_prop)

def encSG (s : SGState d) : Vec d × Vec d × Vec d × Vec d × ℝ := (s.u, s.v, s.bu, s.bv, s.bval)
@[instance_reducible] def mSG : MeasurableSpace (SGState d) := MeasurableSpace.comap encSG inferInstance
attribute [local instance] mSG

lemma m_SG_iff {f : α → SGState d} :
    Measurable f ↔ Measurable (fun a => (f a).u) ∧ Measurable (fun a => (f a).v) ∧
      Measurable (fun a => (f a).bu) ∧ Measurable (fun a => (f a).bv) ∧
      Measurable (fun a => (f a).bval) := by
  rw [show Measurable f ↔ Measurable (encSG ∘ f) from comap_meas_iff encSG]
  simp only [encSG, Function.comp_def]
  constructor
  · intro h
    refine ⟨measurable_fst.comp h, measurable_fst.comp (measurable_snd.comp h),
      measurable_fst.comp (measurable_snd.comp (measurable_snd.comp h)),
      measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp h))),
      measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp h)))⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact h1.prodMk (h2.prodMk (h3.prodMk (h4.prodMk h5)))

lemma m_sgStep (P : SP) (n : ℕ) {C : α → ℕ → Vec d × ℝ} (hC : Measurable C) {h : α → ℝ}
    (hh : Measurable h) {g : α → Vec d} (hg : Measurable g) :
    Measurable (fun p : α × SGState d => sgStep P n (C p.1) (h p.1) (g p.1) p.2) := by
  obtain ⟨hu, hv, hbu, hbv, hbval⟩ := (m_SG_iff (f := fun p : α × SGState d => p.2)).1 measurable_snd
  have hf : Measurable (fun p : α × SGState d => p.1) := measurable_fst
  have hC' := hC.comp hf
  have hh' := hh.comp hf
  have hg' := hg.comp hf
  simp only [Function.comp_def] at hC' hh' hg'
  have hPhi := m_Phi P n hC' hh' hg' hu hv
  have hsg := m_subgrad P n hC' hh' hg' hu hv
  have hs1 : Measurable (fun p : α × SGState d =>
      P.step • (subgrad P n (C p.1) (h p.1) (g p.1) p.2.u p.2.v).1) :=
    Measurable.const_smul hsg.fst P.step
  have hs2 : Measurable (fun p : α × SGState d =>
      P.step • (subgrad P n (C p.1) (h p.1) (g p.1) p.2.u p.2.v).2) :=
    Measurable.const_smul hsg.snd P.step
  have hpr := m_projB P.rho (u := fun p : α × SGState d =>
      p.2.u - P.step • (subgrad P n (C p.1) (h p.1) (g p.1) p.2.u p.2.v).1)
    (v := fun p : α × SGState d =>
      p.2.v - P.step • (subgrad P n (C p.1) (h p.1) (g p.1) p.2.u p.2.v).2)
    (hu.sub hs1) (hv.sub hs2)
  have hset : MeasurableSet {p : α × SGState d |
      decide (Phi P n (C p.1) (h p.1) (g p.1) p.2.u p.2.v < p.2.bval) = true} := by
    simp only [decide_eq_true_eq]; exact measurableSet_lt hPhi hbval
  rw [m_SG_iff]
  simp only [sgStep]
  exact ⟨hpr.fst, hpr.snd, Measurable.ite hset hu hbu, Measurable.ite hset hv hbv,
    Measurable.ite hset hPhi hbval⟩

lemma m_slaterLift (P : SP) {Γ : α → ℝ} (hΓ : Measurable Γ) {y : α → Vec d} (hy : Measurable y) :
    Measurable (fun a => slaterLift P (Γ a) (y a)) := by
  unfold slaterLift
  simp only
  have hu : Measurable (fun a => (fun i => if P.thr < |y a i| then y a i else 0 : Vec d)) :=
    measurable_pi_lambda _ fun i =>
      Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) (by fun_prop) measurable_const
  exact ((measurable_const.sub (hΓ.div_const 64)).smul hu).prodMk
    ((measurable_const.sub (hΓ.div_const 64)).smul (hy.sub hu))

lemma m_solveSample (P : SP) (n : ℕ) {C : α → ℕ → Vec d × ℝ} (hC : Measurable C) {h Γ : α → ℝ}
    (hh : Measurable h) (hΓ : Measurable Γ) {y g : α → Vec d} (hy : Measurable y)
    (hg : Measurable g) :
    Measurable (fun a => solveSample P n (C a) (h a) (Γ a) (y a) (g a)) := by
  unfold solveSample
  simp only
  have hw := m_slaterLift P hΓ hy
  have h0 : Measurable (fun a => (⟨(slaterLift P (Γ a) (y a)).1, (slaterLift P (Γ a) (y a)).2,
      (slaterLift P (Γ a) (y a)).1, (slaterLift P (Γ a) (y a)).2,
      Phi P n (C a) (h a) (g a) (slaterLift P (Γ a) (y a)).1 (slaterLift P (Γ a) (y a)).2⟩ :
        SGState d)) :=
    (m_SG_iff).2 ⟨hw.fst, hw.snd, hw.fst, hw.snd, m_Phi P n hC hh hg hw.fst hw.snd⟩
  have hit := m_iterate (fun a => sgStep P n (C a) (h a) (g a)) (m_sgStep P n hC hh hg) P.K h0
  obtain ⟨-, -, hbu, hbv, -⟩ := (m_SG_iff).1 hit
  have hV := m_viol P n hC hh hbu hbv
  fun_prop

lemma m_natDep {β : Type*} [MeasurableSpace β] {F : ℕ → α → β} (hF : ∀ m, Measurable (F m))
    {N : α → ℕ} (hN : Measurable N) : Measurable (fun a => F (N a) a) :=
  (measurable_from_prod_countable_left (f := fun p : α × ℕ => F p.2 p.1) (fun m => hF m)).comp
    (measurable_id.prodMk hN)

lemma ms_natDep {Q : ℕ → α → Prop} (hQ : ∀ m, MeasurableSet {a | Q m a})
    {N : α → ℕ} (hN : Measurable N) : MeasurableSet {a | Q (N a) a} :=
  measurableSet_setOfPred.2 (m_natDep (F := fun m a => Q m a) (fun m => measurableSet_setOfPred.1 (hQ m)) hN)

lemma m_decide {q : α → Prop} [DecidablePred q] (hq : MeasurableSet {a | q a}) :
    Measurable (fun a => decide (q a)) := by
  refine measurable_to_countable' fun b => ?_
  cases b
  · have : (fun a => decide (q a)) ⁻¹' {false} = {a | q a}ᶜ := by ext; simp
    rw [this]; exact hq.compl
  · have : (fun a => decide (q a)) ⁻¹' {true} = {a | q a} := by ext; simp
    rw [this]; exact hq

lemma ms_bool {b : α → Bool} (hb : Measurable b) (c : Bool) : MeasurableSet {a | b a = c} :=
  hb (measurableSet_singleton c)

def obsOf (e : Vec d × (ℝ × Vec d)) : Observation d := ⟨e.1, ⟨e.2.1, e.2.2⟩⟩

lemma hist_rebuild (h : History d) :
    h = (List.finRange h.length).map (fun i : Fin h.length => obsOf ((encHistA h).2 i.val)) := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_finRange, encHistA, obsOf, Fin.val_cast]
  rw [List.getElem?_eq_getElem h1]

lemma m_oracle {O : Oracle d} (hO : OracleMeasurable O) {H : α → History d}
    (hL : Measurable (fun a => (H a).length)) (hE : Measurable (fun a => (encHistA (H a)).2))
    {x : α → Vec d} (hx : Measurable x) :
    Measurable (fun a => ((O (H a) (x a)).val, (O (H a) (x a)).grad)) := by
  have key : ∀ a, O (H a) (x a) = O ((List.finRange (H a).length).map
      (fun i : Fin (H a).length => obsOf ((encHistA (H a)).2 i.val))) (x a) := fun a => by
    rw [← hist_rebuild]
  simp only [key]
  refine m_natDep (F := fun m a => ((O ((List.finRange m).map
      (fun i : Fin m => obsOf ((encHistA (H a)).2 i.val))) (x a)).val, (O ((List.finRange m).map
      (fun i : Fin m => obsOf ((encHistA (H a)).2 i.val))) (x a)).grad)) (fun m => ?_) hL
  have hr : Measurable (fun a => ((fun i : Fin m => (encHistA (H a)).2 i.val), x a)) :=
    (measurable_pi_lambda _ fun (i : Fin m) => (measurable_pi_apply i.val).comp hE).prodMk hx
  exact (hO m).comp hr

lemma encHistA_append (h : History d) (o : Observation d) :
    encHistA (h ++ [o]) = (h.length + 1, fun i => if i < h.length then (encHistA h).2 i else
      if i = h.length then (o.point, o.answer.val, o.answer.grad) else (0, 0, 0)) := by
  simp only [encHistA, List.length_append, List.length_singleton, Prod.mk.injEq, true_and]
  funext i
  split_ifs with h1 h2
  · rw [List.getElem?_append_left h1]
  · subst h2; simp
  · rw [List.getElem?_eq_none (by simp; omega)]

lemma m_AState_iff {f : α → AState d} :
    Measurable f ↔ Measurable (fun a => (f a).n) ∧ Measurable (fun a => (f a).C) ∧
      Measurable (fun a => (f a).lower) ∧ Measurable (fun a => (f a).upper) ∧
      Measurable (fun a => (f a).best) ∧ Measurable (fun a => (f a).inPh) ∧
      Measurable (fun a => (f a).l0) ∧ Measurable (fun a => (f a).gap) ∧
      Measurable (fun a => (f a).done) ∧ Measurable (fun a => (f a).hist.length) ∧
      Measurable (fun a => (encHistA (f a).hist).2) := by
  rw [show Measurable f ↔ Measurable (AState.enc ∘ f) from comap_meas_iff AState.enc]
  simp only [AState.enc, encHistA, Function.comp_def, measurable_fun_prod]

lemma m_CData_iff {f : α → CData d} :
    Measurable f ↔ Measurable (fun a => (f a).n) ∧ Measurable (fun a => (f a).C) ∧
      Measurable (fun a => (f a).h) ∧ Measurable (fun a => (f a).Γ) ∧
      Measurable (fun a => (f a).y) := by
  rw [show Measurable f ↔ Measurable (CData.enc ∘ f) from comap_meas_iff CData.enc]
  simp only [CData.enc, Function.comp_def, measurable_fun_prod]

lemma m_startPhase {f : α → AState d} (hf : Measurable f) :
    Measurable (fun a => startPhase (f a)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := m_AState_iff.1 hf
  unfold startPhase
  refine Measurable.ite (ms_bool h6 true) hf ?_
  rw [m_AState_iff]
  exact ⟨h1, h2, h3, h4, h5, measurable_const, h3, h4.sub h3, h9, h10, h11⟩

noncomputable def qstep (P : AP) (O : Oracle d) (s1 : AState d) (z0 : Vec d) : AState d :=
  let z := clampA P.sp.a z0
  let ans := O s1.hist (P.R • z)
  let fz := ans.val / (P.G * P.R)
  let gz : Vec d := (1 / P.G) • ans.grad
  {s1 with n := s1.n + 1,
           C := Function.update s1.C s1.n (gz, fz - dotV gz z),
           hist := s1.hist ++ [⟨P.R • z, ans⟩],
           upper := if fz < s1.upper then fz else s1.upper,
           best := if fz < s1.upper then z else s1.best,
           inPh := decide (s1.l0 + 3 * s1.gap / 4 < fz)}

noncomputable def crOf (P : AP) (s : AState d) : ℝ × ℝ × Vec d :=
  cert (startPhase s).n (startPhase s).C P.a1 P.exA (startPhase s).upper (startPhase s).lower
    P.etaMW P.K1

noncomputable def avgOf (P : AP) (s : AState d) (ω : Tape) : Vec d :=
  (1 / (P.Ns : ℝ)) • ∑ j ∈ Finset.range P.Ns, solveSample P.sp (startPhase s).n (startPhase s).C
    ((startPhase s).l0 + (startPhase s).gap / 4) (startPhase s).gap (crOf P s).2.2
    (blockOf P.Ns ((startPhase s).n - 1) ω j)

lemma astep_eq (P : AP) (O : Oracle d) (ω : Tape) (s : AState d) : astep P O ω s =
    if s.done then s else
    if s.inPh = false ∧ s.upper - s.lower ≤ P.eps then {s with done := true} else
    if (startPhase s).l0 + (startPhase s).gap / 8 ≤ (crOf P s).1 then
      {startPhase s with lower := max (startPhase s).lower (crOf P s).1, inPh := false} else
    if P.T ≤ (startPhase s).n then {startPhase s with done := true} else
    if ∃ j < P.Ns, P.theta < supAbs (blockOf P.Ns ((startPhase s).n - 1) ω j : Vec d) then
      {startPhase s with done := true}
    else qstep P O (startPhase s) (avgOf P s ω) := by
  unfold astep centerA crOf avgOf
  dsimp only
  split_ifs <;> rfl

lemma m_clampA (a : ℝ) {z : α → Vec d} (hz : Measurable z) :
    Measurable (fun x => clampA a (z x)) := by
  unfold clampA
  have h2 : Measurable (fun x => (1 / nrm a (z x)) • z x) :=
    (measurable_const.div (m_nrm a hz)).smul hz
  exact Measurable.ite (measurableSet_le (m_nrm a hz) measurable_const) hz h2

lemma m_qstep (P : AP) {O : Oracle d} (hO : OracleMeasurable O) {s : α → AState d}
    (hs : Measurable s) {z0 : α → Vec d} (hz0 : Measurable z0) :
    Measurable (fun a => qstep P O (s a) (z0 a)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := m_AState_iff.1 hs
  have hz := m_clampA P.sp.a hz0
  have hRz : Measurable (fun a => P.R • clampA P.sp.a (z0 a)) := Measurable.const_smul hz P.R
  have hans := m_oracle hO (H := fun a => (s a).hist) h10 h11 hRz
  have hval : Measurable (fun a => (O (s a).hist (P.R • clampA P.sp.a (z0 a))).val) := hans.fst
  have hgrad : Measurable (fun a => (O (s a).hist (P.R • clampA P.sp.a (z0 a))).grad) := hans.snd
  have hfz : Measurable (fun a => (O (s a).hist (P.R • clampA P.sp.a (z0 a))).val / (P.G * P.R)) :=
    hval.div_const _
  have hgz : Measurable (fun a => (1 / P.G) • (O (s a).hist (P.R • clampA P.sp.a (z0 a))).grad) :=
    Measurable.const_smul hgrad (1 / P.G)
  have hlt : MeasurableSet {a | (O (s a).hist (P.R • clampA P.sp.a (z0 a))).val / (P.G * P.R) <
      (s a).upper} := measurableSet_lt hfz h4
  have hC : Measurable (fun a => Function.update (s a).C (s a).n
      ((1 / P.G) • (O (s a).hist (P.R • clampA P.sp.a (z0 a))).grad,
       (O (s a).hist (P.R • clampA P.sp.a (z0 a))).val / (P.G * P.R) -
        dotV ((1 / P.G) • (O (s a).hist (P.R • clampA P.sp.a (z0 a))).grad)
          (clampA P.sp.a (z0 a)))) := by
    refine measurable_pi_lambda _ fun i => ?_
    simp only [Function.update_apply]
    have hi : MeasurableSet {a | i = (s a).n} := by
      have : MeasurableSet {a | (s a).n = i} := h1 (measurableSet_singleton i)
      simpa only [eq_comm] using this
    exact Measurable.ite hi (hgz.prodMk (hfz.sub (m_dotV hgz hz))) ((measurable_pi_apply i).comp h2)
  have hH : Measurable (fun a => (encHistA ((s a).hist ++
      [⟨P.R • clampA P.sp.a (z0 a), O (s a).hist (P.R • clampA P.sp.a (z0 a))⟩])).2) := by
    simp only [encHistA_append]
    refine measurable_pi_lambda _ fun i => ?_
    refine Measurable.ite (measurableSet_lt measurable_const h10) ((measurable_pi_apply i).comp h11) ?_
    have hi : MeasurableSet {a | i = (s a).hist.length} := by
      have : MeasurableSet {a | (s a).hist.length = i} := h10 (measurableSet_singleton i)
      simpa only [eq_comm] using this
    exact Measurable.ite hi (hRz.prodMk (hval.prodMk hgrad)) measurable_const
  rw [m_AState_iff]
  refine ⟨h1.add_const 1, hC, h3, Measurable.ite hlt hfz h4, Measurable.ite hlt hz h5,
    m_decide (measurableSet_lt (by fun_prop) hfz), h7, h8, h9, ?_, hH⟩
  simp only [qstep, List.length_append, List.length_singleton]
  exact h10.add_const 1

lemma m_crOf (P : AP) {s : α → AState d} (hs : Measurable s) :
    Measurable (fun a => crOf P (s a)) := by
  obtain ⟨h1, h2, h3, h4, -⟩ := m_AState_iff.1 (m_startPhase hs)
  unfold crOf
  exact m_natDep (F := fun m a => cert m (startPhase (s a)).C P.a1 P.exA (startPhase (s a)).upper
    (startPhase (s a)).lower P.etaMW P.K1) (fun m => m_cert m _ _ _ _ h2 h4 h3) h1

lemma m_blockOf (Ns t j : ℕ) : Measurable (fun ω : Tape => (blockOf Ns t ω j : Vec d)) := by
  unfold blockOf sampleGaussian
  exact measurable_pi_lambda _ fun i => measurable_pi_apply _

lemma m_avgOf (P : AP) {s : α → AState d} (hs : Measurable s) {ω : α → Tape} (hω : Measurable ω) :
    Measurable (fun a => avgOf P (s a) (ω a)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, -⟩ := m_AState_iff.1 (m_startPhase hs)
  have hcr := m_crOf P hs
  unfold avgOf
  refine m_natDep (F := fun m a => (1 / (P.Ns : ℝ)) • ∑ j ∈ Finset.range P.Ns, solveSample P.sp m
    (startPhase (s a)).C ((startPhase (s a)).l0 + (startPhase (s a)).gap / 4) (startPhase (s a)).gap
    (crOf P (s a)).2.2 (blockOf P.Ns (m - 1) (ω a) j)) (fun m => ?_) h1
  have hj : ∀ j, Measurable (fun a => solveSample P.sp m
      (startPhase (s a)).C ((startPhase (s a)).l0 + (startPhase (s a)).gap / 4) (startPhase (s a)).gap
      (crOf P (s a)).2.2 (blockOf P.Ns (m - 1) (ω a) j)) := fun j =>
    m_solveSample P.sp m h2 (h7.add (h8.div_const 4)) h8 hcr.snd.snd ((m_blockOf _ _ j).comp hω)
  exact Measurable.const_smul (Finset.measurable_sum _ fun j _ => hj j) (1 / (P.Ns : ℝ))

lemma ms_trunc (P : AP) {s : α → AState d} (hs : Measurable s) {ω : α → Tape}
    (hω : Measurable ω) : MeasurableSet {a | ∃ j < P.Ns,
      P.theta < supAbs (blockOf P.Ns ((startPhase (s a)).n - 1) (ω a) j : Vec d)} := by
  have h1 := (m_AState_iff.1 (m_startPhase hs)).1
  refine ms_natDep (Q := fun m a => ∃ j < P.Ns,
    P.theta < supAbs (blockOf P.Ns (m - 1) (ω a) j : Vec d)) (fun m => ?_) h1
  simp only [Set.ofPred_exists]
  refine MeasurableSet.iUnion fun j => ?_
  simp only [Set.ofPred_and]
  exact (MeasurableSet.const _).inter
    (measurableSet_lt measurable_const (m_supAbs ((m_blockOf _ _ j).comp hω)))

lemma m_astep (P : AP) {O : Oracle d} (hO : OracleMeasurable O) :
    Measurable (fun p : Tape × AState d => astep P O p.1 p.2) := by
  have hs : Measurable (fun p : Tape × AState d => p.2) := measurable_snd
  have hω : Measurable (fun p : Tape × AState d => p.1) := measurable_fst
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := m_AState_iff.1 hs
  have hs1 := m_startPhase hs
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11⟩ := m_AState_iff.1 hs1
  have hcr := m_crOf P hs
  simp only [astep_eq]
  refine Measurable.ite (ms_bool h9 true) hs ?_
  refine Measurable.ite ((ms_bool h6 false).inter
    (measurableSet_le (h4.sub h3) measurable_const)) ?_ ?_
  · rw [m_AState_iff]; exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, measurable_const, h10, h11⟩
  refine Measurable.ite (measurableSet_le (g7.add (g8.div_const 8)) hcr.fst) ?_ ?_
  · rw [m_AState_iff]
    exact ⟨g1, g2, g3.max hcr.fst, g4, g5, measurable_const, g7, g8, g9, g10, g11⟩
  have hdone : Measurable (fun p : Tape × AState d => {startPhase p.2 with done := true}) := by
    rw [m_AState_iff]; exact ⟨g1, g2, g3, g4, g5, g6, g7, g8, measurable_const, g10, g11⟩
  refine Measurable.ite (g1 (MeasurableSet.of_discrete (s := {m : ℕ | P.T ≤ m}))) hdone ?_
  exact Measurable.ite (ms_trunc P hs hω) hdone (m_qstep P hO hs1 (m_avgOf P hs hω))

theorem meas_run_main (P : AP) (O : Oracle d) (hO : OracleMeasurable O) (k : ℕ) :
    Measurable (fun ω : Tape => aRun P O ω k) := by
  induction k with
  | zero => simp only [aRun, Function.iterate_zero, id]; exact measurable_const
  | succ k ih =>
    simp only [aRun, Function.iterate_succ_apply'] at ih ⊢
    exact (m_astep P hO).comp (measurable_id.prodMk ih)

def cdCond (P : AP) (s : AState d) : Prop :=
  ¬ (s.done = true) ∧ ¬ (s.inPh = false ∧ s.upper - s.lower ≤ P.eps) ∧
    ¬ ((startPhase s).l0 + (startPhase s).gap / 8 ≤ (crOf P s).1) ∧ ¬ (P.T ≤ (startPhase s).n)

noncomputable def cdOf (P : AP) (s : AState d) : CData d :=
  ⟨(startPhase s).n, (startPhase s).C, (startPhase s).l0 + (startPhase s).gap / 4,
    (startPhase s).gap, (crOf P s).2.2⟩

open Classical in
lemma centerData_eq (P : AP) (s : AState d) :
    centerData P s = if cdCond P s then some (cdOf P s) else none := by
  classical
  unfold centerData cdCond cdOf crOf
  dsimp only
  by_cases c0 : s.done = true
  · simp [c0]
  by_cases c1 : s.inPh = false ∧ s.upper - s.lower ≤ P.eps
  · rw [if_neg c0, if_pos c1, if_neg (fun h => h.2.1 c1)]
  rw [if_neg c0, if_neg c1]
  by_cases c2 : (startPhase s).l0 + (startPhase s).gap / 8 ≤ (cert (startPhase s).n (startPhase s).C
      P.a1 P.exA (startPhase s).upper (startPhase s).lower P.etaMW P.K1).1
  · rw [if_pos c2, if_neg (fun h => h.2.2.1 c2)]
  rw [if_neg c2]
  by_cases c3 : P.T ≤ (startPhase s).n
  · rw [if_pos c3, if_neg (fun h => h.2.2.2 c3)]
  rw [if_neg c3, if_pos ⟨c0, c1, c2, c3⟩]

lemma ms_cdCond (P : AP) : MeasurableSet {s : AState d | cdCond P s} := by
  have hs : Measurable (fun s : AState d => s) := measurable_id
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := m_AState_iff.1 hs
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11⟩ := m_AState_iff.1 (m_startPhase hs)
  have hcr := m_crOf P hs
  exact (ms_bool h9 true).compl.inter (((ms_bool h6 false).inter
    (measurableSet_le (h4.sub h3) measurable_const)).compl.inter
    ((measurableSet_le (g7.add (g8.div_const 8)) hcr.fst).compl.inter
    (g1 (MeasurableSet.of_discrete (s := {m : ℕ | P.T ≤ m}))).compl))

lemma m_cdOf (P : AP) : Measurable (fun s : AState d => cdOf P s) := by
  have hs : Measurable (fun s : AState d => s) := measurable_id
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11⟩ := m_AState_iff.1 (m_startPhase hs)
  have hcr := m_crOf P hs
  rw [m_CData_iff]
  exact ⟨g1, g2, g7.add (g8.div_const 4), g8, hcr.snd.snd⟩

theorem meas_centerData_main (P : AP) :
    MeasurableSet {s : AState d | (centerData P s).isSome} ∧
    Measurable (fun s : AState d => (centerData P s).getD CData.dflt) := by
  classical
  constructor
  · have : {s : AState d | (centerData P s).isSome} = {s | cdCond P s} := by
      ext s
      simp only [Set.mem_ofPred_eq, centerData_eq]
      split_ifs with h <;> simp [h]
    rw [this]; exact ms_cdCond P
  · have : (fun s : AState d => (centerData P s).getD CData.dflt) =
        fun s => if cdCond P s then cdOf P s else CData.dflt := by
      funext s
      rw [centerData_eq]
      split_ifs <;> rfl
    rw [this]
    exact Measurable.ite (ms_cdCond P) (m_cdOf P) measurable_const

lemma m_chat (P : SP) (n : ℕ) {C : α → ℕ → Vec d × ℝ} (hC : Measurable C) {h Γ : α → ℝ}
    (hh : Measurable h) (hΓ : Measurable Γ) {y : α → Vec d} (hy : Measurable y) :
    Measurable (fun a => chat P n (C a) (h a) (Γ a) (y a)) := by
  have : SFinite (gaussian d) := by unfold gaussian; infer_instance
  have hj : Measurable (fun q : α × Vec d => solveSample P n (C q.1) (h q.1) (Γ q.1) (y q.1) q.2) :=
    m_solveSample P n (hC.comp measurable_fst) (hh.comp measurable_fst) (hΓ.comp measurable_fst)
      (hy.comp measurable_fst) measurable_snd
  exact (StronglyMeasurable.integral_prod_right (ν := gaussian d)
    (f := fun a g => solveSample P n (C a) (h a) (Γ a) (y a) g) hj.stronglyMeasurable).measurable

theorem meas_good_main (P : AP) :
    MeasurableSet {z : CData d × (ℕ → Vec d) | GoodCenter P z.1 z.2} := by
  have hD : Measurable (fun z : CData d × (ℕ → Vec d) => z.1) := measurable_fst
  obtain ⟨hn, hC, hh, hΓ, hy⟩ := m_CData_iff.1 hD
  have hb : Measurable (fun z : CData d × (ℕ → Vec d) => z.2) := measurable_snd
  have hA : MeasurableSet {z : CData d × (ℕ → Vec d) | ∀ j < P.Ns, supAbs (z.2 j) ≤ P.theta} := by
    simp only [Set.ofPred_forall]
    refine MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => ?_
    exact measurableSet_le (m_supAbs ((measurable_pi_apply j).comp hb)) measurable_const
  have hw := m_slaterLift P.sp hΓ hy
  have hS : MeasurableSet {z : CData d × (ℕ → Vec d) |
      SlaterOK P.sp z.1.n z.1.C z.1.h z.1.Γ z.1.y} := by
    unfold SlaterOK
    refine (measurableSet_le (m_nrm 1 hw.fst) measurable_const).inter
      ((measurableSet_le (m_nrm _ hw.snd) measurable_const).inter
      ((measurableSet_le (m_nrm _ (hw.fst.add hw.snd)) measurable_const).inter ?_))
    refine ms_natDep (Q := fun m (z : CData d × (ℕ → Vec d)) => ∀ i < m,
      cutVal z.1.C i ((slaterLift P.sp z.1.Γ z.1.y).1 + (slaterLift P.sp z.1.Γ z.1.y).2) ≤
        z.1.h - P.sp.sig) (fun m => ?_) hn
    simp only [Set.ofPred_forall]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => ?_
    exact measurableSet_le (m_cutVal hC i (hw.fst.add hw.snd)) (hh.sub_const _)
  have havg : Measurable (fun z : CData d × (ℕ → Vec d) => avgS P z.1 z.2) := by
    unfold avgS
    refine m_natDep (F := fun m (z : CData d × (ℕ → Vec d)) => (1 / (P.Ns : ℝ)) •
      ∑ j ∈ Finset.range P.Ns, solveSample P.sp m z.1.C z.1.h z.1.Γ z.1.y (z.2 j)) (fun m => ?_) hn
    exact Measurable.const_smul (Finset.measurable_sum _ fun j _ =>
      m_solveSample P.sp m hC hh hΓ hy ((measurable_pi_apply j).comp hb)) (1 / (P.Ns : ℝ))
  have hch : Measurable (fun z : CData d × (ℕ → Vec d) =>
      chat P.sp z.1.n z.1.C z.1.h z.1.Γ z.1.y) :=
    m_natDep (F := fun m (z : CData d × (ℕ → Vec d)) => chat P.sp m z.1.C z.1.h z.1.Γ z.1.y)
      (fun m => m_chat P.sp m hC hh hΓ hy) hn
  have hB : MeasurableSet {z : CData d × (ℕ → Vec d) |
      nrm P.sp.b (avgS P z.1 z.2 - chat P.sp z.1.n z.1.C z.1.h z.1.Γ z.1.y) ≤ P.eps / 64} :=
    measurableSet_le (m_nrm _ (havg.sub hch)) measurable_const
  have e : {z : CData d × (ℕ → Vec d) | GoodCenter P z.1 z.2} =
      {z | ∀ j < P.Ns, supAbs (z.2 j) ≤ P.theta} ∩
        ({z | SlaterOK P.sp z.1.n z.1.C z.1.h z.1.Γ z.1.y}ᶜ ∪
          {z | nrm P.sp.b (avgS P z.1 z.2 - chat P.sp z.1.n z.1.C z.1.h z.1.Γ z.1.y) ≤ P.eps / 64}) := by
    ext z
    simp only [GoodCenter, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_union, Set.mem_compl_iff,
      imp_iff_not_or]
  rw [e]
  exact hA.inter (hS.compl.union hB)

lemma astep_of_done (P : AP) (O : Oracle d) (ω : Tape) (s : AState d) (h : s.done = true) :
    astep P O ω s = s := by
  simp [astep, h]

lemma startPhase_n (s : AState d) : (startPhase s).n = s.n := by
  unfold startPhase; split_ifs <;> rfl

lemma astep_n_ge (P : AP) (O : Oracle d) (ω : Tape) (s : AState d) :
    s.n ≤ (astep P O ω s).n := by
  rw [astep_eq]
  split_ifs <;> simp [startPhase_n, qstep]

lemma aRun_n_pos (P : AP) (O : Oracle d) (ω : Tape) (k : ℕ) : 1 ≤ (aRun P O ω k).n := by
  induction k with
  | zero => simp [aRun, aInit]
  | succ k ih =>
    simp only [aRun, Function.iterate_succ_apply'] at ih ⊢
    exact ih.trans (astep_n_ge _ _ _ _)

lemma block_agree (Ns t : ℕ) (ω ω' : Tape) (hω : ∀ i < (t + 1) * Ns * d, ω i = ω' i) :
    ∀ j < Ns, (blockOf Ns t ω j : Vec d) = blockOf Ns t ω' j := by
  intro j hj
  funext i
  unfold blockOf sampleGaussian
  apply hω
  have hi := i.isLt
  calc (t * Ns + j) * d + i.val < (t * Ns + j) * d + d := by omega
    _ = (t * Ns + j + 1) * d := by ring
    _ ≤ (t + 1) * Ns * d := by
      apply Nat.mul_le_mul_right; nlinarith

lemma astep_local (P : AP) (O : Oracle d) (ω ω' : Tape) (s : AState d) (hn : 1 ≤ s.n)
    (hd : (astep P O ω s).done = false)
    (hag : ∀ i < ((astep P O ω s).n - 1) * P.Ns * d, ω i = ω' i) :
    astep P O ω' s = astep P O ω s := by
  have key : (¬ ∃ j < P.Ns, P.theta < supAbs (blockOf P.Ns ((startPhase s).n - 1) ω j : Vec d)) →
      ¬ (s.done = true) → ¬ (s.inPh = false ∧ s.upper - s.lower ≤ P.eps) →
      ¬ ((startPhase s).l0 + (startPhase s).gap / 8 ≤ (crOf P s).1) → ¬ (P.T ≤ (startPhase s).n) →
      ∀ j < P.Ns, (blockOf P.Ns ((startPhase s).n - 1) ω j : Vec d) =
        blockOf P.Ns ((startPhase s).n - 1) ω' j := by
    intro c4 c0 c1 c2 c3
    apply block_agree
    intro i hi
    apply hag
    rw [astep_eq, if_neg c0, if_neg c1, if_neg c2, if_neg c3, if_neg c4]
    have e1 : (startPhase s).n - 1 + 1 = s.n := by rw [startPhase_n]; omega
    rw [e1] at hi
    simp only [qstep, startPhase_n, Nat.add_sub_cancel]
    exact hi
  rw [astep_eq] at hd
  rw [astep_eq, astep_eq]
  by_cases c0 : s.done = true
  · rw [if_pos c0, if_pos c0]
  rw [if_neg c0] at hd ⊢; rw [if_neg c0]
  by_cases c1 : s.inPh = false ∧ s.upper - s.lower ≤ P.eps
  · rw [if_pos c1, if_pos c1]
  rw [if_neg c1] at hd ⊢; rw [if_neg c1]
  by_cases c2 : (startPhase s).l0 + (startPhase s).gap / 8 ≤ (crOf P s).1
  · rw [if_pos c2, if_pos c2]
  rw [if_neg c2] at hd ⊢; rw [if_neg c2]
  by_cases c3 : P.T ≤ (startPhase s).n
  · rw [if_pos c3, if_pos c3]
  rw [if_neg c3] at hd ⊢; rw [if_neg c3]
  by_cases c4 : ∃ j < P.Ns, P.theta < supAbs (blockOf P.Ns ((startPhase s).n - 1) ω j : Vec d)
  · rw [if_pos c4] at hd; exact absurd hd (by simp)
  have hb := key c4 c0 c1 c2 c3
  have c4' : ¬ ∃ j < P.Ns, P.theta < supAbs (blockOf P.Ns ((startPhase s).n - 1) ω' j : Vec d) := by
    rintro ⟨j, hj, h⟩; exact c4 ⟨j, hj, by rwa [hb j hj]⟩
  rw [if_neg c4, if_neg c4']
  have : avgOf P s ω' = avgOf P s ω := by
    unfold avgOf
    congr 1
    exact Finset.sum_congr rfl fun j hj => by rw [hb j (Finset.mem_range.1 hj)]
  rw [this]

theorem run_local_main (P : AP) (O : Oracle d) (k : ℕ) (ω ω' : Tape)
    (hdone : (aRun P O ω k).done = false)
    (hag : ∀ i < ((aRun P O ω k).n - 1) * P.Ns * d, ω i = ω' i) :
    aRun P O ω' k = aRun P O ω k := by
  induction k with
  | zero => simp only [aRun, Function.iterate_zero, id]
  | succ k ih =>
    have e : ∀ ω, aRun P O ω (k + 1) = astep P O ω (aRun P O ω k) := fun ω =>
      Function.iterate_succ_apply' _ _ _
    rw [e] at hdone hag ⊢
    rw [e]
    have hd : (aRun P O ω k).done = false := by
      by_contra hc
      rw [astep_of_done P O ω _ (by simpa using hc)] at hdone
      exact hc hdone
    have hmono := astep_n_ge P O ω (aRun P O ω k)
    have ih' := ih hd (fun i hi => hag i (lt_of_lt_of_le hi (by gcongr)))
    rw [ih']
    exact astep_local P O ω ω' _ (aRun_n_pos P O ω k) hdone hag
end NSI.MEAS

namespace NSI

variable {d : ℕ}

theorem meas_run (P : AP) (O : Oracle d) (hO : OracleMeasurable O) (k : ℕ) :
    Measurable (fun ω : Tape => aRun P O ω k) :=
  MEAS.meas_run_main P O hO k

theorem meas_centerData (P : AP) :
    MeasurableSet {s : AState d | (centerData P s).isSome} ∧
    Measurable (fun s : AState d => (centerData P s).getD CData.dflt) :=
  MEAS.meas_centerData_main P

theorem meas_good (P : AP) :
    MeasurableSet {z : CData d × (ℕ → Vec d) | GoodCenter P z.1 z.2} :=
  MEAS.meas_good_main P

theorem run_local (P : AP) (O : Oracle d) (k : ℕ) (ω ω' : Tape)
    (hdone : (aRun P O ω k).done = false)
    (hag : ∀ i < ((aRun P O ω k).n - 1) * P.Ns * d, ω i = ω' i) :
    aRun P O ω' k = aRun P O ω k :=
  MEAS.run_local_main P O k ω ω' hdone hag

end NSI
end

section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
open NondualStable.Optimization

namespace NSI.PROB

variable {d : ℕ}

theorem astep_of_done (P : AP) (O : Oracle d) (ω : Tape) (s : AState d) (h : s.done = true) :
    astep P O ω s = s := by
  unfold astep; simp [h]

theorem startPhase_n (s : AState d) : (startPhase s).n = s.n := by
  unfold startPhase; split_ifs <;> rfl

theorem startPhase_done (s : AState d) : (startPhase s).done = s.done := by
  unfold startPhase; split_ifs <;> rfl

theorem astep_n_mono (P : AP) (O : Oracle d) (ω : Tape) (s : AState d) :
    s.n ≤ (astep P O ω s).n := by
  unfold astep
  split_ifs
  · exact le_rfl
  · exact le_rfl
  · simp only [startPhase_n]
    split_ifs
    · exact le_rfl
    · exact le_rfl
    · split
      · exact le_rfl
      · exact Nat.le_succ _

theorem astep_done_mono (P : AP) (O : Oracle d) (ω : Tape) (s : AState d) (h : s.done = true) :
    (astep P O ω s).done = true := by
  rw [astep_of_done P O ω s h]; exact h

theorem centerData_some (P : AP) (s : AState d) (D : CData d) (h : centerData P s = some D) :
    s.done = false ∧ D.n = s.n ∧ D.n < P.T := by
  unfold centerData at h
  dsimp only at h
  split_ifs at h with h1 h2 h3 h4
  cases h
  refine ⟨by simpa using h1, startPhase_n s, ?_⟩
  simp only [startPhase_n] at h4 ⊢
  omega

theorem astep_of_centerData (P : AP) (O : Oracle d) (ω : Tape) (s : AState d) (D : CData d)
    (h : centerData P s = some D) :
    (astep P O ω s).done = true ∨ (astep P O ω s).n = s.n + 1 := by
  unfold centerData at h
  unfold astep
  dsimp only at h ⊢
  split_ifs at h with h1 h2 h3 h4
  rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4]
  split
  · left; simp
  · right; simp [startPhase_n]

theorem aRun_succ (P : AP) (O : Oracle d) (ω : Tape) (k : ℕ) :
    aRun P O ω (k + 1) = astep P O ω (aRun P O ω k) := by
  unfold aRun; rw [Function.iterate_succ_apply']

theorem aRun_mono (P : AP) (O : Oracle d) (ω : Tape) (k j : ℕ) :
    ((aRun P O ω k).done = true → (aRun P O ω (k + j)).done = true) ∧
      (aRun P O ω k).n ≤ (aRun P O ω (k + j)).n := by
  induction j with
  | zero => exact ⟨id, le_rfl⟩
  | succ j ih =>
    rw [← add_assoc, aRun_succ]
    exact ⟨fun h => astep_done_mono _ _ _ _ (ih.1 h),
      ih.2.trans (astep_n_mono _ _ _ _)⟩

theorem center_unique_lt (P : AP) (O : Oracle d) (ω : Tape) (k k' : ℕ) (hk : k < k')
    (D D' : CData d) (h : centerData P (aRun P O ω k) = some D)
    (h' : centerData P (aRun P O ω k') = some D') : D.n < D'.n := by
  obtain ⟨-, hn, -⟩ := centerData_some P _ D h
  obtain ⟨hd', hn', -⟩ := centerData_some P _ D' h'
  have hstep := astep_of_centerData P O ω _ D h
  rw [← aRun_succ] at hstep
  obtain ⟨j, rfl⟩ : ∃ j, k' = k + 1 + j := ⟨k' - (k + 1), by omega⟩
  have hm := aRun_mono P O ω (k + 1) j
  rcases hstep with hs | hs
  · have := hm.1 hs; rw [this] at hd'; exact absurd hd' (by simp)
  · omega

theorem center_unique (P : AP) (O : Oracle d) (ω : Tape) (k k' : ℕ)
    (D D' : CData d) (h : centerData P (aRun P O ω k) = some D)
    (h' : centerData P (aRun P O ω k') = some D') (hn : D.n = D'.n) : D = D' := by
  rcases lt_trichotomy k k' with hk | rfl | hk
  · exact absurd hn (center_unique_lt P O ω k k' hk D D' h h').ne
  · rw [h] at h'; exact Option.some_injective _ h'
  · exact absurd hn.symm (center_unique_lt P O ω k' k hk D' D h' h).ne

theorem Dpos (c : Consts) (hc : c.WF) (d T : ℕ) (δ : ℝ) (hd : 0 < d) (hT : 2 ≤ T) :
    0 < (mkNat c d T δ).D := by
  have hD0 : 0 < c.D0 := by
    rcases Nat.eq_zero_or_pos c.D0 with h | h
    · have := hc.D0; rw [h] at this; simp at this; linarith
    · exact h
  have hL : 0 < ⌈Real.log (2 * (d : ℝ) + 2)⌉₊ := by
    apply Nat.ceil_pos.mpr
    apply Real.log_pos; have : (0:ℝ) ≤ d := by positivity
    linarith
  show 0 < c.D0 * T * ⌈Real.log (2 * (d : ℝ) + 2)⌉₊
  have : 0 < T := by omega
  positivity

theorem a_eq (c : Consts) (d T : ℕ) (G R δ : ℝ) :
    (mkAP c d T G R δ).sp.a = ((⌊c.pr * (mkNat c d T δ).D⌋₊ : ℕ) : ℝ) / (mkNat c d T δ).D := rfl

theorem b_eq (c : Consts) (d T : ℕ) (G R δ : ℝ) :
    (mkAP c d T G R δ).sp.b =
      ((if c.q2 then 2 * (mkNat c d T δ).D else ⌊c.qr * (mkNat c d T δ).D⌋₊ : ℕ) : ℝ) /
        (mkNat c d T δ).D := rfl

theorem params_ab (c : Consts) (hc : c.WF) (d T : ℕ) (G R δ : ℝ) (hd : 0 < d) (hT : 2 ≤ T) :
    1 ≤ (mkAP c d T G R δ).sp.a ∧ (mkAP c d T G R δ).sp.a ≤ 2 ∧
      1 ≤ (mkAP c d T G R δ).sp.b ∧ (mkAP c d T G R δ).sp.b ≤ 2 := by
  rw [a_eq, b_eq]
  set D := (mkNat c d T δ).D
  have hD : (0 : ℝ) < D := by exact_mod_cast Dpos c hc d T δ hd hT
  have h1 := hc.pr1; have h2 := hc.prq; have h3 := hc.qr2; have h4 := hc.qr1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ hD, one_mul]
    have : (D : ℝ) ≤ c.pr * D := by nlinarith
    exact_mod_cast Nat.le_floor (by exact_mod_cast this)
  · rw [div_le_iff₀ hD]
    have := Nat.floor_le (a := c.pr * D) (by positivity)
    nlinarith
  · rw [le_div_iff₀ hD, one_mul]
    split_ifs
    · push_cast; linarith
    · have : (D : ℝ) ≤ c.qr * D := by nlinarith
      exact_mod_cast Nat.le_floor (by exact_mod_cast this)
  · rw [div_le_iff₀ hD]
    split_ifs
    · push_cast; linarith
    · have := Nat.floor_le (a := c.qr * D) (by positivity)
      nlinarith

theorem eps_eq (c : Consts) (d T : ℕ) (G R δ : ℝ) :
    (mkAP c d T G R δ).eps = c.cE * ((T : ℝ) ^ (-(1 / (mkAP c d T G R δ).sp.a)) *
      (T : ℝ) ^ (1 / (mkAP c d T G R δ).sp.b) * (T : ℝ) ^ (-(1 / 2 : ℝ))) *
      (1 + Real.sqrt ((mkNat c d T δ).L : ℝ) * (Real.log (2 * (T : ℝ))) ^ (1 - 1 / (mkAP c d T G R δ).sp.b)) := rfl

theorem eps_ge (c : Consts) (hc : c.WF) (d T : ℕ) (G R δ : ℝ) (hd : 0 < d) (hT : 2 ≤ T) :
    1 / (T : ℝ) ≤ (mkAP c d T G R δ).eps := by
  obtain ⟨ha1, ha2, hb1, hb2⟩ := params_ab c hc d T G R δ hd hT
  rw [eps_eq]
  set a := (mkAP c d T G R δ).sp.a
  set b := (mkAP c d T G R δ).sp.b
  have hT0 : (1 : ℝ) ≤ T := by exact_mod_cast (by omega : 1 ≤ T)
  have hTp : (0 : ℝ) < T := by linarith
  have hPsi : 1 ≤ 1 + Real.sqrt ((mkNat c d T δ).L : ℝ) * (Real.log (2 * (T : ℝ))) ^ (1 - 1 / b) := by
    have : 0 ≤ Real.log (2 * (T : ℝ)) := Real.log_nonneg (by linarith)
    have := Real.rpow_nonneg this (1 - 1 / b)
    have := Real.sqrt_nonneg ((mkNat c d T δ).L : ℝ)
    nlinarith
  have hprod : (T : ℝ) ^ (-(1 / a)) * (T : ℝ) ^ (1 / b) * (T : ℝ) ^ (-(1 / 2 : ℝ)) =
      (T : ℝ) ^ (-(1 / a) + 1 / b + (-(1 / 2 : ℝ))) := by
    rw [Real.rpow_add hTp, Real.rpow_add hTp]
  have hexp : (-1 : ℝ) ≤ -(1 / a) + 1 / b + (-(1 / 2 : ℝ)) := by
    have : 1 / a ≤ 1 := by rw [div_le_one (by linarith)]; exact ha1
    have : 1 / 2 ≤ 1 / b := one_div_le_one_div_of_le (by linarith) hb2
    linarith
  have hge : 1 / (T : ℝ) ≤ (T : ℝ) ^ (-(1 / a) + 1 / b + (-(1 / 2 : ℝ))) := by
    calc 1 / (T : ℝ) = (T : ℝ) ^ (-1 : ℝ) := by rw [Real.rpow_neg_one, one_div]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hT0 hexp
  rw [hprod]
  have hcE := hc.cE
  have h0 : 0 ≤ (T : ℝ) ^ (-(1 / a) + 1 / b + (-(1 / 2 : ℝ))) := by positivity
  calc 1 / (T : ℝ) ≤ (T : ℝ) ^ (-(1 / a) + 1 / b + (-(1 / 2 : ℝ))) := hge
    _ = 1 * (T : ℝ) ^ (-(1 / a) + 1 / b + (-(1 / 2 : ℝ))) * 1 := by ring
    _ ≤ _ := by gcongr

theorem sig_pos (c : Consts) (hc : c.WF) (d T : ℕ) (G R δ : ℝ) (hd : 0 < d) (hT : 2 ≤ T) :
    0 < (mkAP c d T G R δ).sp.sig := by
  have he := eps_ge c hc d T G R δ hd hT
  have hTp : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  have he0 : 0 < (mkAP c d T G R δ).eps := lt_of_lt_of_le (by positivity) he
  show 0 < (mkAP c d T G R δ).eps * (T : ℝ) ^ (1 / (mkAP c d T G R δ).sp.b - 1 / (mkAP c d T G R δ).sp.a) / 64
  have := Real.rpow_pos_of_pos hTp (1 / (mkAP c d T G R δ).sp.b - 1 / (mkAP c d T G R δ).sp.a)
  positivity

theorem Ns_eq (c : Consts) (d T : ℕ) (G R δ : ℝ) :
    (mkAP c d T G R δ).Ns = 2 ^ 20 * d * T ^ 2 * (T + ⌈Real.log (1 / δ)⌉₊ + 2) := rfl

theorem theta_eq (c : Consts) (d T : ℕ) (G R δ : ℝ) :
    (mkAP c d T G R δ).theta = Real.sqrt (2 * (Real.log (4 * ((T : ℝ) * ((mkAP c d T G R δ).Ns : ℝ) * d)) +
      Real.log (1 / δ))) := rfl

theorem tape_map_fin (n : ℕ) :
    tapeLaw.map (fun ω (k : Fin n) => ω k.val) = Measure.pi (fun _ : Fin n => gaussianReal 0 1) := by
  unfold tapeLaw
  rw [Measure.map_infinitePi_infinitePi_of_inj (f := fun k : Fin n => k.val) Fin.val_injective,
    Measure.infinitePi_eq_pi]

theorem split_bound (m n : ℕ) (S : Set ((Fin m → ℝ) × (Fin n → ℝ))) (hS : MeasurableSet S)
    (ε : ℝ≥0∞) (h : ∀ x, tapeLaw {ω | (x, fun k : Fin n => ω k.val) ∈ S} ≤ ε) :
    tapeLaw {ω | ((fun i : Fin m => ω i.val), (fun k : Fin n => ω (m + k.val))) ∈ S} ≤ ε := by
  let f : Fin m ⊕ Fin n → ℕ := Sum.elim (fun i => i.val) (fun k => m + k.val)
  have hf : Function.Injective f := by
    rintro (i | i) (j | j) hij <;> simp [f] at hij
    · exact congrArg Sum.inl (Fin.ext hij)
    · omega
    · omega
    · exact congrArg Sum.inr (Fin.ext hij)
  let g : Tape → (Fin m ⊕ Fin n → ℝ) := fun ω s => ω (f s)
  have hg : Measurable g := by fun_prop
  have hmap : tapeLaw.map g = Measure.pi (fun _ : Fin m ⊕ Fin n => gaussianReal 0 1) := by
    unfold tapeLaw
    rw [Measure.map_infinitePi_infinitePi_of_inj hf, Measure.infinitePi_eq_pi]
  let e := MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Fin n => ℝ)
  have hmp := measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin m ⊕ Fin n => gaussianReal 0 1)
  have hprod : (Measure.pi (fun _ : Fin m ⊕ Fin n => gaussianReal 0 1)).map e =
      (Measure.pi fun _ : Fin m => gaussianReal 0 1).prod (Measure.pi fun _ : Fin n => gaussianReal 0 1) := by
    rw [← hmp.map_eq, Measure.map_map e.measurable e.symm.measurable]
    simp
  have hset : {ω | ((fun i : Fin m => ω i.val), (fun k : Fin n => ω (m + k.val))) ∈ S} =
      (e ∘ g) ⁻¹' S := by
    ext ω; rfl
  rw [hset, ← Measure.map_apply (e.measurable.comp hg) hS, ← Measure.map_map e.measurable hg, hmap,
    hprod, Measure.prod_apply hS]
  calc ∫⁻ x, (Measure.pi fun _ : Fin n => gaussianReal 0 1) (Prod.mk x ⁻¹' S)
        ∂(Measure.pi fun _ : Fin m => gaussianReal 0 1)
      ≤ ∫⁻ _, ε ∂(Measure.pi fun _ : Fin m => gaussianReal 0 1) := by
        apply lintegral_mono
        intro x
        dsimp only
        rw [← tape_map_fin, Measure.map_apply (by fun_prop) (measurable_prodMk_left hS)]
        exact h x
    _ = ε := by simp

theorem gauss_tail (θ : ℝ) (hθ : 0 ≤ θ) :
    gaussianReal 0 1 {x | θ < |x|} ≤ ENNReal.ofReal (2 * Real.exp (-θ ^ 2 / 2)) := by
  have h1 : (gaussianReal 0 1).real {x | θ ≤ x} ≤ Real.exp (-θ ^ 2 / 2) := by
    have := measure_ge_le_exp_mul_mgf (μ := gaussianReal 0 1) (X := fun x => x) θ hθ
      (integrable_exp_mul_gaussianReal θ)
    rw [mgf_fun_id_gaussianReal] at this
    convert this using 1
    rw [← Real.exp_add]; congr 1; push_cast; ring
  have h2 : (gaussianReal 0 1).real {x | θ ≤ -x} ≤ Real.exp (-θ ^ 2 / 2) := by
    have hint : Integrable (fun x => Real.exp (θ * -x)) (gaussianReal 0 1) := by
      have := integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (-θ)
      simpa [neg_mul, mul_neg] using this
    have := measure_ge_le_exp_mul_mgf (μ := gaussianReal 0 1) (X := fun x => -x) θ hθ hint
    rw [mgf_gaussianReal (μ := 0) (v := 1) (by rw [gaussianReal_map_neg]; simp)] at this
    convert this using 1
    rw [← Real.exp_add]; congr 1; push_cast; ring
  have hsub : {x : ℝ | θ < |x|} ⊆ {x | θ ≤ x} ∪ {x | θ ≤ -x} := by
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx
    rcases le_or_gt 0 x with h | h
    · left; rw [abs_of_nonneg h] at hx; exact hx.le
    · right; rw [abs_of_neg h] at hx; exact hx.le
  calc gaussianReal 0 1 {x | θ < |x|} ≤ gaussianReal 0 1 ({x | θ ≤ x} ∪ {x | θ ≤ -x}) :=
        measure_mono hsub
    _ ≤ gaussianReal 0 1 {x | θ ≤ x} + gaussianReal 0 1 {x | θ ≤ -x} := measure_union_le _ _
    _ = ENNReal.ofReal ((gaussianReal 0 1).real {x | θ ≤ x}) +
          ENNReal.ofReal ((gaussianReal 0 1).real {x | θ ≤ -x}) := by
        simp [measureReal_def]
    _ ≤ ENNReal.ofReal (Real.exp (-θ ^ 2 / 2)) + ENNReal.ofReal (Real.exp (-θ ^ 2 / 2)) := by
        gcongr
    _ = ENNReal.ofReal (2 * Real.exp (-θ ^ 2 / 2)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf

theorem tape_coord_tail (k : ℕ) (θ : ℝ) (hθ : 0 ≤ θ) :
    tapeLaw {ω | θ < |ω k|} ≤ ENNReal.ofReal (2 * Real.exp (-θ ^ 2 / 2)) := by
  have hmp := measurePreserving_eval_infinitePi (fun _ : ℕ => gaussianReal 0 1) k
  have : {ω : Tape | θ < |ω k|} = Function.eval k ⁻¹' {x | θ < |x|} := rfl
  rw [this]
  unfold tapeLaw
  rw [hmp.measure_preimage (measurableSet_lt measurable_const measurable_abs).nullMeasurableSet]
  exact gauss_tail θ hθ

theorem lt_supAbs (x : Vec d) (θ : ℝ) (hθ : 0 ≤ θ) (h : θ < supAbs x) : ∃ i, θ < |x i| := by
  unfold supAbs at h
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd; simp at h; linarith
  · have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    exact exists_lt_of_lt_ciSup h

theorem trunc_bound (N t : ℕ) (θ : ℝ) (hθ : 0 ≤ θ) :
    tapeLaw {ω | ∃ j < N, θ < supAbs (blockOf (d := d) N t ω j)} ≤
      (N * d : ℕ) * ENNReal.ofReal (2 * Real.exp (-θ ^ 2 / 2)) := by
  have hsub : {ω | ∃ j < N, θ < supAbs (blockOf (d := d) N t ω j)} ⊆
      ⋃ j ∈ Finset.range N, ⋃ i : Fin d, {ω : Tape | θ < |ω ((t * N + j) * d + i.val)|} := by
    intro ω ⟨j, hj, hθj⟩
    obtain ⟨i, hi⟩ := lt_supAbs _ θ hθ hθj
    simp only [Set.mem_iUnion, Finset.mem_range]
    exact ⟨j, hj, i, hi⟩
  refine (measure_mono hsub).trans ?_
  refine (measure_biUnion_finset_le _ _).trans ?_
  calc ∑ j ∈ Finset.range N, tapeLaw (⋃ i : Fin d, {ω : Tape | θ < |ω ((t * N + j) * d + i.val)|})
      ≤ ∑ j ∈ Finset.range N, ∑ i : Fin d, ENNReal.ofReal (2 * Real.exp (-θ ^ 2 / 2)) := by
        gcongr with j hj
        refine (measure_iUnion_fintype_le _ _).trans ?_
        gcongr with i
        exact tape_coord_tail _ θ hθ
    _ = (N * d : ℕ) * ENNReal.ofReal (2 * Real.exp (-θ ^ 2 / 2)) := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

end NSI.PROB
end

section
open MeasureTheory
open NondualStable.Optimization

namespace NSI.PROB

variable {d : ℕ}

@[fun_prop] lemma m_sgnR : Measurable sgnR := by
  unfold sgnR
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
    (Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const measurable_const)

noncomputable def indR (t : ℝ) : ℝ := if 0 < t then 1 else 0

lemma ind_eq (t : ℝ) : ind (0 < t) = indR t := rfl

@[fun_prop] lemma m_indR : Measurable indR := by
  unfold indR
  exact Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
    measurable_const

@[fun_prop] lemma m_posP : Measurable posP := by
  unfold posP; fun_prop

@[fun_prop] lemma m_nrm (e : ℝ) : Measurable (nrm e : Vec d → ℝ) := by
  unfold nrm powSum; fun_prop

@[fun_prop] lemma m_dotV : Measurable (fun p : Vec d × Vec d => dotV p.1 p.2) := by
  unfold dotV; fun_prop

@[fun_prop] lemma m_dotV' {α : Type*} [MeasurableSpace α] {f g : α → Vec d}
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun x => dotV (f x) (g x)) :=
  m_dotV.comp (hf.prodMk hg)

@[fun_prop] lemma m_cutVal (C : ℕ → Vec d × ℝ) (i : ℕ) : Measurable (cutVal C i) := by
  unfold cutVal; fun_prop

lemma m_foldl {α : Type*} [MeasurableSpace α] (L : List ℕ) (f : ℕ → α → ℝ)
    (hf : ∀ i, Measurable (f i)) (init : α → ℝ) (hi : Measurable init) :
    Measurable (fun x => L.foldl (fun m i => max m (f i x)) (init x)) := by
  induction L generalizing init with
  | nil => simpa using hi
  | cons a l ih =>
    simp only [List.foldl_cons]
    exact ih (fun x => max (init x) (f a x)) (hi.max (hf a))

@[fun_prop] lemma m_model (n : ℕ) (C : ℕ → Vec d × ℝ) : Measurable (model n C) := by
  unfold model
  exact m_foldl (List.range n) (fun i x => cutVal C i x) (fun i => m_cutVal C i) _ (m_cutVal C 0)

@[fun_prop] lemma m_gradNorm (e : ℝ) : Measurable (gradNorm e : Vec d → Vec d) := by
  unfold gradNorm; fun_prop

@[fun_prop] lemma m_gradHalfSq (e : ℝ) : Measurable (gradHalfSq e : Vec d → Vec d) := by
  unfold gradHalfSq; fun_prop

lemma m_add : Measurable (fun p : Vec d × Vec d => p.1 + p.2) := measurable_fst.add measurable_snd

lemma m_viol (P : SP) (n : ℕ) (C : ℕ → Vec d × ℝ) (h : ℝ) :
    Measurable (fun p : Vec d × Vec d => viol P n C h p.1 p.2) := by
  have e1 : Measurable (fun p : Vec d × Vec d => nrm 1 p.1 - P.R1) :=
    ((m_nrm 1).comp measurable_fst).sub_const _
  have e2 : Measurable (fun p : Vec d × Vec d => nrm P.b p.2 - P.Rb) :=
    ((m_nrm P.b).comp measurable_snd).sub_const _
  have e3 : Measurable (fun p : Vec d × Vec d => nrm P.a (p.1 + p.2) - 1) :=
    ((m_nrm P.a).comp m_add).sub_const _
  have hi := (((measurable_const (a := (0:ℝ))).max e1).max e2).max e3
  have key := m_foldl (List.range n) (fun i p => cutVal C i (p.1 + p.2) - h)
    (fun i => ((m_cutVal C i).comp m_add).sub_const _) _ hi
  unfold viol
  exact key

lemma m_Fobj (P : SP) :
    Measurable (fun p : Vec d × Vec d × Vec d => Fobj P p.1 p.2.1 p.2.2) := by
  unfold Fobj
  have h1 : Measurable (fun p : Vec d × Vec d × Vec d => nrm P.b p.2.2) :=
    (m_nrm P.b).comp (measurable_snd.snd)
  have h2 : Measurable (fun p : Vec d × Vec d × Vec d => nrm P.s p.2.1) :=
    (m_nrm P.s).comp (measurable_snd.fst)
  have h3 : Measurable (fun p : Vec d × Vec d × Vec d => dotV p.1 p.2.1) :=
    m_dotV' measurable_fst measurable_snd.fst
  exact ((h1.pow_const 2).div_const 2).add (measurable_const.mul (h2.pow_const 2)) |>.sub
    (measurable_const.mul h3)

lemma m_pen (P : SP) (n : ℕ) (C : ℕ → Vec d × ℝ) (h : ℝ) :
    Measurable (fun p : Vec d × Vec d => pen P n C h p.1 p.2) := by
  unfold pen
  have e1 : Measurable (fun p : Vec d × Vec d => posP (nrm 1 p.1 - P.R1)) := by fun_prop
  have e2 : Measurable (fun p : Vec d × Vec d => posP (nrm P.b p.2 - P.Rb)) := by fun_prop
  have e3 : Measurable (fun p : Vec d × Vec d => posP (nrm P.a (p.1 + p.2) - 1)) := by fun_prop
  have e4 : Measurable (fun p : Vec d × Vec d =>
      ∑ i ∈ Finset.range n, posP (cutVal C i (p.1 + p.2) - h)) := by
    apply Finset.measurable_sum; intro i _; fun_prop
  exact ((e1.add e2).add e3).add e4

lemma m_Phi (P : SP) (n : ℕ) (C : ℕ → Vec d × ℝ) (h : ℝ) :
    Measurable (fun p : Vec d × Vec d × Vec d => Phi P n C h p.1 p.2.1 p.2.2) := by
  unfold Phi
  exact (m_Fobj P).add (measurable_const.mul ((m_pen P n C h).comp measurable_snd))

lemma m_subgrad (P : SP) (n : ℕ) (C : ℕ → Vec d × ℝ) (h : ℝ) :
    Measurable (fun p : Vec d × Vec d × Vec d => subgrad P n C h p.1 p.2.1 p.2.2) := by
  unfold subgrad
  simp only [ind_eq]
  fun_prop

lemma m_projB (ρ : ℝ) :
    Measurable (fun p : Vec d × Vec d => projB ρ p.1 p.2) := by
  unfold projB
  have hr : Measurable (fun p : Vec d × Vec d => dotV p.1 p.1 + dotV p.2 p.2) :=
    (m_dotV' measurable_fst measurable_fst).add (m_dotV' measurable_snd measurable_snd)
  refine Measurable.ite (measurableSet_lt measurable_const hr) ?_ (measurable_fst.prodMk measurable_snd)
  have hc : Measurable (fun p : Vec d × Vec d => ρ / Real.sqrt (dotV p.1 p.1 + dotV p.2 p.2)) :=
    measurable_const.div hr.sqrt
  exact (hc.smul measurable_fst).prodMk (hc.smul measurable_snd)

def sgEnc (s : SGState d) : Vec d × Vec d × Vec d × Vec d × ℝ := (s.u, s.v, s.bu, s.bv, s.bval)

def sgMS : MeasurableSpace (SGState d) := MeasurableSpace.comap sgEnc inferInstance

attribute [local instance] sgMS

lemma m_sgEnc : Measurable (sgEnc : SGState d → _) := comap_measurable _

lemma m_to_sg {α : Type*} [MeasurableSpace α] {f : α → SGState d}
    (h : Measurable (fun x => sgEnc (f x))) : Measurable f := by
  rintro _ ⟨t, ht, rfl⟩
  exact h ht

lemma m_u : Measurable (SGState.u : SGState d → Vec d) := measurable_fst.comp m_sgEnc
lemma m_v : Measurable (SGState.v : SGState d → Vec d) := measurable_fst.comp (measurable_snd.comp m_sgEnc)
lemma m_bu : Measurable (SGState.bu : SGState d → Vec d) :=
  measurable_fst.comp (measurable_snd.comp (measurable_snd.comp m_sgEnc))
lemma m_bv : Measurable (SGState.bv : SGState d → Vec d) :=
  measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp m_sgEnc)))
lemma m_bval : Measurable (SGState.bval : SGState d → ℝ) :=
  measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp m_sgEnc)))

lemma sgStep_enc (P : SP) (n : ℕ) (C : ℕ → Vec d × ℝ) (h : ℝ) (g : Vec d) (s : SGState d) :
    sgEnc (sgStep P n C h g s) =
      ((projB P.rho (s.u - P.step • (subgrad P n C h g s.u s.v).1)
        (s.v - P.step • (subgrad P n C h g s.u s.v).2)).1,
       (projB P.rho (s.u - P.step • (subgrad P n C h g s.u s.v).1)
        (s.v - P.step • (subgrad P n C h g s.u s.v).2)).2,
       (if Phi P n C h g s.u s.v < s.bval then s.u else s.bu),
       (if Phi P n C h g s.u s.v < s.bval then s.v else s.bv),
       (if Phi P n C h g s.u s.v < s.bval then Phi P n C h g s.u s.v else s.bval)) := by
  simp only [sgEnc, sgStep, decide_eq_true_eq]

lemma m_step (P : SP) (n : ℕ) (C : ℕ → Vec d × ℝ) (h : ℝ) :
    Measurable (fun p : Vec d × SGState d => sgStep P n C h p.1 p.2) := by
  apply m_to_sg
  simp only [sgStep_enc]
  have hu : Measurable (fun p : Vec d × SGState d => p.2.u) := m_u.comp measurable_snd
  have hv : Measurable (fun p : Vec d × SGState d => p.2.v) := m_v.comp measurable_snd
  have hbu : Measurable (fun p : Vec d × SGState d => p.2.bu) := m_bu.comp measurable_snd
  have hbv : Measurable (fun p : Vec d × SGState d => p.2.bv) := m_bv.comp measurable_snd
  have hbval : Measurable (fun p : Vec d × SGState d => p.2.bval) := m_bval.comp measurable_snd
  have huv := measurable_fst.prodMk (hu.prodMk hv)
  have hφ0 := (m_Phi P n C h).comp huv
  have hφ : Measurable (fun p : Vec d × SGState d => Phi P n C h p.1 p.2.u p.2.v) := hφ0
  have hξ0 := (m_subgrad P n C h).comp huv
  have hξ : Measurable (fun p : Vec d × SGState d => subgrad P n C h p.1 p.2.u p.2.v) := hξ0
  have hw0 := (m_projB (d := d) P.rho).comp
    ((hu.sub (hξ.fst.const_smul P.step)).prodMk (hv.sub (hξ.snd.const_smul P.step)))
  have hw : Measurable (fun p : Vec d × SGState d =>
      projB P.rho (p.2.u - P.step • (subgrad P n C h p.1 p.2.u p.2.v).1)
        (p.2.v - P.step • (subgrad P n C h p.1 p.2.u p.2.v).2)) := hw0
  have hS : MeasurableSet {p : Vec d × SGState d | Phi P n C h p.1 p.2.u p.2.v < p.2.bval} :=
    measurableSet_lt hφ hbval
  have i1 : Measurable (fun p : Vec d × SGState d =>
      if Phi P n C h p.1 p.2.u p.2.v < p.2.bval then p.2.u else p.2.bu) := Measurable.ite hS hu hbu
  have i2 : Measurable (fun p : Vec d × SGState d =>
      if Phi P n C h p.1 p.2.u p.2.v < p.2.bval then p.2.v else p.2.bv) := Measurable.ite hS hv hbv
  have i3 : Measurable (fun p : Vec d × SGState d =>
      if Phi P n C h p.1 p.2.u p.2.v < p.2.bval then Phi P n C h p.1 p.2.u p.2.v else p.2.bval) :=
    Measurable.ite hS hφ hbval
  exact hw.fst.prodMk (hw.snd.prodMk (i1.prodMk (i2.prodMk i3)))

lemma iter_pair (f : Vec d → SGState d → SGState d) (K : ℕ) (g : Vec d) (s : SGState d) :
    (fun p : Vec d × SGState d => (p.1, f p.1 p.2))^[K] (g, s) = (g, (f g)^[K] s) := by
  induction K with
  | zero => rfl
  | succ K ih => rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']

noncomputable def sg0 (P : SP) (n : ℕ) (C : ℕ → Vec d × ℝ) (h Γ : ℝ) (y g : Vec d) : SGState d :=
  ⟨(slaterLift P Γ y).1, (slaterLift P Γ y).2, (slaterLift P Γ y).1, (slaterLift P Γ y).2,
    Phi P n C h g (slaterLift P Γ y).1 (slaterLift P Γ y).2⟩

noncomputable def sgK (P : SP) (n : ℕ) (C : ℕ → Vec d × ℝ) (h Γ : ℝ) (y g : Vec d) : SGState d :=
  (sgStep P n C h g)^[P.K] (sg0 P n C h Γ y g)

noncomputable def thK (P : SP) (n : ℕ) (C : ℕ → Vec d × ℝ) (h Γ : ℝ) (y g : Vec d) : ℝ :=
  viol P n C h (sgK P n C h Γ y g).bu (sgK P n C h Γ y g).bv /
    (viol P n C h (sgK P n C h Γ y g).bu (sgK P n C h Γ y g).bv + P.sig)

lemma solveSample_eq (P : SP) (n : ℕ) (C : ℕ → Vec d × ℝ) (h Γ : ℝ) (y g : Vec d) :
    solveSample P n C h Γ y g =
      ((1 - thK P n C h Γ y g) • (sgK P n C h Γ y g).bu + thK P n C h Γ y g • (slaterLift P Γ y).1) +
      ((1 - thK P n C h Γ y g) • (sgK P n C h Γ y g).bv + thK P n C h Γ y g • (slaterLift P Γ y).2) :=
  rfl

lemma m_sg0 (P : SP) (n : ℕ) (C : ℕ → Vec d × ℝ) (h Γ : ℝ) (y : Vec d) :
    Measurable (sg0 P n C h Γ y) := by
  apply m_to_sg
  have h1 := (m_Phi P n C h).comp
    (measurable_id.prodMk (measurable_const (a := ((slaterLift P Γ y).1, (slaterLift P Γ y).2))))
  exact measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk
      (measurable_const.prodMk h1)))

lemma m_sgK (P : SP) (n : ℕ) (C : ℕ → Vec d × ℝ) (h Γ : ℝ) (y : Vec d) :
    Measurable (sgK P n C h Γ y) := by
  have hF : Measurable (fun p : Vec d × SGState d => (p.1, sgStep P n C h p.1 p.2)) :=
    measurable_fst.prodMk (m_step P n C h)
  have := measurable_snd.comp ((hF.iterate P.K).comp (measurable_id.prodMk (m_sg0 P n C h Γ y)))
  have e : (Prod.snd ∘ ((fun p : Vec d × SGState d => (p.1, sgStep P n C h p.1 p.2))^[P.K] ∘
      fun g => (id g, sg0 P n C h Γ y g))) = sgK P n C h Γ y := by
    funext g
    simp only [Function.comp_apply, id]
    rw [iter_pair]
    rfl
  rw [e] at this
  exact this

lemma m_thK (P : SP) (n : ℕ) (C : ℕ → Vec d × ℝ) (h Γ : ℝ) (y : Vec d) :
    Measurable (thK P n C h Γ y) := by
  have hb := (m_bu.comp (m_sgK P n C h Γ y)).prodMk (m_bv.comp (m_sgK P n C h Γ y))
  have hV := (m_viol P n C h).comp hb
  exact hV.div (hV.add_const _)

theorem meas_solveSample {d : ℕ} (P : SP) (n : ℕ) (C : ℕ → Vec d × ℝ) (h Γ : ℝ) (y : Vec d) :
    Measurable (fun g : Vec d => solveSample P n C h Γ y g) := by
  simp only [solveSample_eq]
  have ht := m_thK P n C h Γ y
  have hbu := m_bu.comp (m_sgK P n C h Γ y)
  have hbv := m_bv.comp (m_sgK P n C h Γ y)
  exact (((measurable_const.sub ht).smul hbu).add (ht.smul measurable_const)).add
      (((measurable_const.sub ht).smul hbv).add (ht.smul measurable_const))

end NSI.PROB
end

section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
open NondualStable.Optimization

namespace NSI.PROB

variable {d : ℕ}

noncomputable def blkQ (d N : ℕ) : Measure (Fin N → Vec d) :=
  Measure.infinitePi (fun _ : Fin N => Measure.infinitePi (fun _ : Fin d => gaussianReal 0 1))

def blkPsi (d N : ℕ) (ω : Tape) : Fin N → Vec d := fun j i => ω (j * d + i)

lemma measurable_blkPsi (d N : ℕ) : Measurable (blkPsi d N) := by
  unfold blkPsi; fun_prop

lemma map_blkPsi (d N : ℕ) : tapeLaw.map (blkPsi d N) = blkQ d N := by
  have hinj : Function.Injective (fun p : Fin N × Fin d => (p.1 : ℕ) * d + p.2) := by
    rintro ⟨j, i⟩ ⟨j', i'⟩ h
    simp only at h
    have hi := i.2; have hi' := i'.2
    have h1 : (j : ℕ) = j' := by
      have hd : 0 < d := by omega
      have e : ∀ (a : ℕ) (b : Fin d), (a * d + b) / d = a := fun a b => by
        rw [add_comm, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt b.2, zero_add]
      have := congrArg (· / d) h
      simpa only [e] using this
    have h2 : (i : ℕ) = i' := by rw [h1] at h; omega
    simp [Fin.ext h1, Fin.ext h2]
  have h1 := Measure.map_infinitePi_infinitePi_of_inj
    (P := fun _ : ℕ => gaussianReal 0 1) hinj
  have h2 := Measure.infinitePi_map_curry (ι := Fin N) (κ := Fin d)
    (fun _ _ => gaussianReal 0 1)
  have : blkPsi d N = (MeasurableEquiv.curry (Fin N) (Fin d) ℝ) ∘
      (fun ω (p : Fin N × Fin d) => ω ((p.1 : ℕ) * d + p.2)) := by
    funext ω; rfl
  rw [tapeLaw, this, ← Measure.map_map (by fun_prop) (by fun_prop), h1]
  exact h2

instance (d N : ℕ) : IsProbabilityMeasure (blkQ d N) := by unfold blkQ; infer_instance

instance (d : ℕ) : IsProbabilityMeasure (gaussian d) := by unfold gaussian; infer_instance

noncomputable abbrev Lq (d : ℕ) : Vec d ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm

lemma Lq_apply (x : Vec d) : Lq d x = WithLp.toLp 2 x := rfl

lemma nrm2_eq (x : Vec d) : nrm 2 x = ‖Lq d x‖ := by
  rw [nrm_eq_lpNorm (by norm_num : (1:ℝ) ≤ 2), Lq_apply]
  rw [ENNReal.ofReal_ofNat]; rfl

lemma measurable_Lq : Measurable (Lq d) := by
  rw [show ⇑(Lq d) = WithLp.toLp 2 from rfl]; fun_prop

theorem conc_block (N : ℕ) (hN : 0 < N) (F : Vec d → Vec d) (hF : Measurable F)
    (hb : ∀ g, nrm 2 (F g) ≤ 1) (τ : ℝ) (hτ : 0 < τ) :
    tapeLaw {ω | Real.sqrt (2 * 2 ^ 2 * τ / N) + Real.sqrt (2 ^ 2 / N) + 2 * 2 * τ / (3 * N) ≤
      nrm 2 ((1 / (N : ℝ)) • ∑ j ∈ Finset.range N, F (blockOf N 0 ω j) - ∫ g, F g ∂(gaussian d))}
      ≤ ENNReal.ofReal (Real.exp (-τ)) := by
  set c : EuclideanSpace ℝ (Fin d) := Lq d (∫ g, F g ∂(gaussian d)) with hc
  have hLF : Measurable (fun v => Lq d (F v)) := measurable_Lq.comp hF
  have hLFb : ∀ v, ‖Lq d (F v)‖ ≤ 1 := fun v => (nrm2_eq (F v)).symm ▸ hb v
  have hcb : ‖c‖ ≤ 1 := by
    rw [hc, ← ContinuousLinearEquiv.integral_comp_comm]
    have := norm_integral_le_of_norm_le_const (μ := gaussian d)
      (f := fun v => Lq d (F v)) (C := 1) (Filter.Eventually.of_forall hLFb)
    simpa using this
  set ξ : Fin N → (Fin N → Vec d) → EuclideanSpace ℝ (Fin d) := fun j x => Lq d (F (x j)) - c
    with hξ
  have hmeas : ∀ j, Measurable (ξ j) := fun j => (hLF.comp (measurable_pi_apply j)).sub_const c
  have hindep : iIndepFun ξ (blkQ d N) := by
    have := iIndepFun_infinitePi (P := fun _ : Fin N =>
      Measure.infinitePi (fun _ : Fin d => gaussianReal 0 1))
      (X := fun _ v => Lq d (F v) - c) (fun _ => hLF.sub_const c)
    exact this
  have hmean : ∀ j, ∫ x, ξ j x ∂(blkQ d N) = 0 := by
    intro j
    have hmp := measurePreserving_eval_infinitePi (fun _ : Fin N =>
      Measure.infinitePi (fun _ : Fin d => gaussianReal 0 1)) j
    have h1 : ∫ x, ξ j x ∂(blkQ d N) =
        ∫ v, Lq d (F v) - c ∂(Measure.infinitePi (fun _ : Fin d => gaussianReal 0 1)) := by
      rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
        (hLF.sub_const c).aestronglyMeasurable]
      rfl
    rw [h1, Measure.infinitePi_eq_pi]
    change ∫ v, Lq d (F v) - c ∂(gaussian d) = 0
    have hint : Integrable (fun v => Lq d (F v)) (gaussian d) :=
      Integrable.of_bound hLF.aestronglyMeasurable 1 (Filter.Eventually.of_forall hLFb)
    rw [integral_sub hint (integrable_const c), ContinuousLinearEquiv.integral_comp_comm]
    simp [gaussian, hc]
  have hbound : ∀ j, ∀ᵐ x ∂(blkQ d N), ‖ξ j x‖ ≤ 2 := by
    intro j
    refine Filter.Eventually.of_forall (fun x => ?_)
    calc ‖ξ j x‖ ≤ ‖Lq d (F (x j))‖ + ‖c‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add (hLFb _) hcb
      _ = 2 := by norm_num
  have hvar : ∀ j, ∫ x, ‖ξ j x‖ ^ 2 ∂(blkQ d N) ≤ 2 ^ 2 := by
    intro j
    have := norm_integral_le_of_norm_le_const (μ := blkQ d N) (f := fun x => ‖ξ j x‖ ^ 2)
      (C := 2 ^ 2) (by
        filter_upwards [hbound j] with x hx
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact pow_le_pow_left₀ (norm_nonneg _) hx 2)
    simp only [probReal_univ, mul_one] at this
    exact le_trans (Real.le_norm_self _) this
  have hB := SupportVectorMachines.Concentration.theorem_6_14_bernstein_hilbert_space
    (blkQ d N) 2 2 (by norm_num) (by norm_num) N hN ξ hmeas hindep hmean hbound hvar τ hτ
  have hsum : Measurable (fun x => (1 / (N : ℝ)) • ∑ i, ξ i x) :=
    by
    have := (Finset.measurable_sum Finset.univ (fun i _ => hmeas i)).const_smul (1 / (N : ℝ))
    exact this
  obtain ⟨S, hS⟩ : ∃ S : Set (Fin N → Vec d), S = {x | Real.sqrt (2 * 2 ^ 2 * τ / N) +
    Real.sqrt (2 ^ 2 / N) + 2 * 2 * τ / (3 * N) ≤ ‖(1 / (N : ℝ)) • ∑ i, ξ i x‖} := ⟨_, rfl⟩
  have hSm : MeasurableSet S := hS ▸ measurableSet_le measurable_const hsum.norm
  have hset : {ω : Tape | Real.sqrt (2 * 2 ^ 2 * τ / N) + Real.sqrt (2 ^ 2 / N) +
      2 * 2 * τ / (3 * N) ≤ nrm 2 ((1 / (N : ℝ)) • ∑ j ∈ Finset.range N, F (blockOf N 0 ω j) -
        ∫ g, F g ∂(gaussian d))} = blkPsi d N ⁻¹' S := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, hS]
    have hblk : ∀ i : Fin N, blockOf N 0 ω i = blkPsi d N ω i := fun i => by
      funext k; simp [blockOf, sampleGaussian, blkPsi]
    have key : Lq d ((1 / (N : ℝ)) • ∑ j ∈ Finset.range N, F (blockOf N 0 ω j) -
        ∫ g, F g ∂(gaussian d)) = (1 / (N : ℝ)) • ∑ i, ξ i (blkPsi d N ω) := by
      have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
      rw [Finset.sum_range, hξ]
      simp only [hblk, map_sub, map_smul, map_sum, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, smul_sub, ← hc]
      rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, one_div_mul_cancel hN', one_smul]
    rw [nrm2_eq, key]
  rw [hset, ← Measure.map_apply (measurable_blkPsi d N) hSm, map_blkPsi,
    ← ofReal_measureReal (measure_ne_top _ _)]
  exact ENNReal.ofReal_le_ofReal (hS ▸ hB)

end NSI.PROB
end

section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
open NondualStable.Optimization

namespace NSI.PROB

variable {d : ℕ}

theorem Ns_pos (c : Consts) (d T : ℕ) (G R δ : ℝ) (hd : 0 < d) (hT : 2 ≤ T) :
    0 < (mkAP c d T G R δ).Ns := by
  rw [Ns_eq]; have : 0 < T := by omega
  positivity

theorem trunc_val (c : Consts) (d T : ℕ) (G R δ : ℝ) (hd : 0 < d) (hT : 2 ≤ T) (hδ : 0 < δ)
    (hδ1 : δ < 1) :
    0 ≤ (mkAP c d T G R δ).theta ∧
    (((mkAP c d T G R δ).Ns * d : ℕ) : ℝ≥0∞) *
      ENNReal.ofReal (2 * Real.exp (-(mkAP c d T G R δ).theta ^ 2 / 2)) =
      ENNReal.ofReal (δ / (2 * T)) := by
  have hN := Ns_pos c d T G R δ hd hT
  set N := (mkAP c d T G R δ).Ns
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have hTr : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have hM : (1 : ℝ) ≤ 4 * ((T : ℝ) * (N : ℝ) * d) := by
    have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have h2 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have : (1 : ℝ) ≤ (T : ℝ) * N := by nlinarith
    nlinarith
  have hl1 : 0 ≤ Real.log (4 * ((T : ℝ) * (N : ℝ) * d)) := Real.log_nonneg hM
  have hl2 : 0 < Real.log (1 / δ) := Real.log_pos (by rw [lt_div_iff₀ hδ]; linarith)
  have hθ : (mkAP c d T G R δ).theta ^ 2 =
      2 * (Real.log (4 * ((T : ℝ) * (N : ℝ) * d)) + Real.log (1 / δ)) := by
    rw [theta_eq, Real.sq_sqrt (by positivity)]
  refine ⟨by rw [theta_eq]; positivity, ?_⟩
  rw [hθ]
  have he : Real.exp (-(2 * (Real.log (4 * ((T : ℝ) * (N : ℝ) * d)) + Real.log (1 / δ))) / 2) =
      δ / (4 * ((T : ℝ) * (N : ℝ) * d)) := by
    rw [show -(2 * (Real.log (4 * ((T : ℝ) * (N : ℝ) * d)) + Real.log (1 / δ))) / 2 =
      -Real.log (4 * ((T : ℝ) * (N : ℝ) * d)) + -Real.log (1 / δ) by ring,
      Real.exp_add, Real.exp_neg, Real.exp_neg, Real.exp_log (by linarith), Real.exp_log (by positivity)]
    field_simp
  rw [he, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  push_cast
  field_simp
  ring

theorem conc_val (c : Consts) (hc : c.WF) (d T : ℕ) (G R δ : ℝ) (hd : 0 < d) (hT : 2 ≤ T)
    (hδ : 0 < δ) (hδ1 : δ < 1) :
    0 < Real.log (4 * T / δ) ∧ Real.exp (-Real.log (4 * T / δ)) = δ / (4 * T) ∧
    Real.sqrt d * (Real.sqrt (2 * 2 ^ 2 * Real.log (4 * T / δ) / (mkAP c d T G R δ).Ns) +
      Real.sqrt (2 ^ 2 / (mkAP c d T G R δ).Ns) +
      2 * 2 * Real.log (4 * T / δ) / (3 * (mkAP c d T G R δ).Ns)) ≤ (mkAP c d T G R δ).eps / 64 := by
  have hTr : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have h4 : 1 < 4 * (T : ℝ) / δ := by rw [lt_div_iff₀ hδ]; linarith
  refine ⟨Real.log_pos h4, ?_, ?_⟩
  · rw [Real.exp_neg, Real.exp_log (by linarith)]; field_simp
  have heps := eps_ge c hc d T G R δ hd hT
  set LD := ⌈Real.log (1 / δ)⌉₊
  set Λ : ℝ := (T : ℝ) + LD + 2
  have hNeq : ((mkAP c d T G R δ).Ns : ℝ) = 2 ^ 20 * d * (T : ℝ) ^ 2 * Λ := by
    rw [Ns_eq]; push_cast; simp only [Λ, LD]; norm_num
  set τ := Real.log (4 * T / δ)
  have hτ : τ ≤ Λ := by
    have e1 : τ = Real.log 4 + Real.log T + Real.log (1 / δ) := by
      simp only [τ]
      rw [← Real.log_mul (by norm_num) (by linarith), ← Real.log_mul (by positivity) (by positivity)]
      congr 1; field_simp
    have e2 : Real.log 4 < 2 := by
      have := Real.log_two_lt_d9
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith
    have e3 : Real.log T ≤ T - 1 := Real.log_le_sub_one_of_pos (by linarith)
    have e4 : Real.log (1 / δ) ≤ LD := Nat.le_ceil _
    simp only [Λ]; linarith
  have hτ0 : 0 < τ := Real.log_pos h4
  have hdr : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hΛ : (1 : ℝ) ≤ Λ := by simp only [Λ]; have : (0:ℝ) ≤ LD := by positivity
                              linarith
  have hTp : (0 : ℝ) < T := by linarith
  rw [hNeq]
  have hN0 : (0 : ℝ) < 2 ^ 20 * d * (T : ℝ) ^ 2 * Λ := by positivity
  have hsd : 0 ≤ Real.sqrt d := Real.sqrt_nonneg _

  have t1 : Real.sqrt d * Real.sqrt (2 * 2 ^ 2 * τ / (2 ^ 20 * d * (T : ℝ) ^ 2 * Λ)) ≤ 3 / (1024 * T) := by
    rw [← Real.sqrt_mul (by positivity)]
    rw [show (3 : ℝ) / (1024 * T) = Real.sqrt ((3 / (1024 * T)) ^ 2) by
      rw [Real.sqrt_sq (by positivity)]]
    apply Real.sqrt_le_sqrt
    rw [mul_div_assoc', div_le_iff₀ hN0]
    have : (3 / (1024 * (T : ℝ))) ^ 2 * (2 ^ 20 * d * (T : ℝ) ^ 2 * Λ) = 9 * d * Λ := by
      field_simp; ring
    rw [this]; nlinarith
  have t2 : Real.sqrt d * Real.sqrt (2 ^ 2 / (2 ^ 20 * d * (T : ℝ) ^ 2 * Λ)) ≤ 2 / (1024 * T) := by
    rw [← Real.sqrt_mul (by positivity)]
    rw [show (2 : ℝ) / (1024 * T) = Real.sqrt ((2 / (1024 * T)) ^ 2) by
      rw [Real.sqrt_sq (by positivity)]]
    apply Real.sqrt_le_sqrt
    rw [mul_div_assoc', div_le_iff₀ hN0]
    have : (2 / (1024 * (T : ℝ))) ^ 2 * (2 ^ 20 * d * (T : ℝ) ^ 2 * Λ) = 4 * d * Λ := by
      field_simp; ring
    rw [this]; nlinarith
  have t3 : Real.sqrt d * (2 * 2 * τ / (3 * (2 ^ 20 * d * (T : ℝ) ^ 2 * Λ))) ≤ 1 / (1024 * T) := by
    have hs : Real.sqrt d ≤ d := by
      rw [Real.sqrt_le_left (by positivity)]; nlinarith
    calc Real.sqrt d * (2 * 2 * τ / (3 * (2 ^ 20 * d * (T : ℝ) ^ 2 * Λ)))
        ≤ d * (2 * 2 * Λ / (3 * (2 ^ 20 * d * (T : ℝ) ^ 2 * Λ))) := by gcongr
      _ = 4 / (3 * 2 ^ 20 * (T : ℝ) ^ 2) := by field_simp; ring
      _ ≤ 1 / (1024 * T) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have : 1 / (T : ℝ) / 64 = 16 / (1024 * T) := by field_simp; norm_num
  calc _ = Real.sqrt d * Real.sqrt (2 * 2 ^ 2 * τ / (2 ^ 20 * d * (T : ℝ) ^ 2 * Λ)) +
        Real.sqrt d * Real.sqrt (2 ^ 2 / (2 ^ 20 * d * (T : ℝ) ^ 2 * Λ)) +
        Real.sqrt d * (2 * 2 * τ / (3 * (2 ^ 20 * d * (T : ℝ) ^ 2 * Λ))) := by ring
    _ ≤ 3 / (1024 * T) + 2 / (1024 * T) + 1 / (1024 * T) := by gcongr
    _ ≤ 16 / (1024 * T) := by
        rw [← add_div, ← add_div]; gcongr; norm_num
    _ = 1 / (T : ℝ) / 64 := this.symm
    _ ≤ _ := by gcongr

theorem good_congr (P : AP) (D : CData d) (blk blk' : ℕ → Vec d) (h : ∀ j < P.Ns, blk j = blk' j) :
    GoodCenter P D blk ↔ GoodCenter P D blk' := by
  unfold GoodCenter avgS
  have hs : ∑ j ∈ Finset.range P.Ns, solveSample P.sp D.n D.C D.h D.Γ D.y (blk j) =
      ∑ j ∈ Finset.range P.Ns, solveSample P.sp D.n D.C D.h D.Γ D.y (blk' j) :=
    Finset.sum_congr rfl (fun j hj => by rw [h j (Finset.mem_range.mp hj)])
  rw [hs]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨fun j hj => by rw [← h j hj]; exact h1 j hj, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨fun j hj => by rw [h j hj]; exact h1 j hj, h2⟩

theorem perD (c : Consts) (hc : c.WF) (d T : ℕ) (G R δ : ℝ) (hd : 0 < d) (hT : 2 ≤ T)
    (hδ : 0 < δ) (hδ1 : δ < 1) (D : CData d) :
    tapeLaw {ω | ¬ GoodCenter (mkAP c d T G R δ) D (blockOf (mkAP c d T G R δ).Ns 0 ω)} ≤
      ENNReal.ofReal (δ / (2 * T)) + ENNReal.ofReal (δ / (4 * T)) := by
  set P := mkAP c d T G R δ with hP
  have hsub : {ω | ¬ GoodCenter P D (blockOf P.Ns 0 ω)} ⊆
      {ω | ∃ j < P.Ns, P.theta < supAbs (blockOf (d := d) P.Ns 0 ω j)} ∪
      {ω | SlaterOK P.sp D.n D.C D.h D.Γ D.y ∧
        P.eps / 64 < nrm P.sp.b (avgS P D (blockOf P.Ns 0 ω) - chat P.sp D.n D.C D.h D.Γ D.y)} := by
    intro ω hω
    by_contra hc'
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_and, not_lt] at hc'
    exact hω ⟨fun j hj => hc'.1 j hj, fun hS => hc'.2 hS⟩
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add ?_ ?_))
  · obtain ⟨hθ, hval⟩ := trunc_val c d T G R δ hd hT hδ hδ1
    rw [← hval]
    exact trunc_bound P.Ns 0 P.theta hθ
  · by_cases hS : SlaterOK P.sp D.n D.C D.h D.Γ D.y
    · obtain ⟨ha1, ha2, hb1, hb2⟩ := params_ab c hc d T G R δ hd hT
      have hsig := sig_pos c hc d T G R δ hd hT
      obtain ⟨hτ, hexp, hthr⟩ := conc_val c hc d T G R δ hd hT hδ hδ1
      set F : Vec d → Vec d := fun g => solveSample P.sp D.n D.C D.h D.Γ D.y g with hF
      have hFb : ∀ g, nrm 2 (F g) ≤ 1 := by
        intro g
        have := (solve_feasible P.sp ha1 hb1 hsig D.n D.C D.h D.Γ D.y g hS).1.1
        exact (nrm_anti ha1 ha2 _).trans this
      have hN := Ns_pos c d T G R δ hd hT
      have hconc := conc_block P.Ns hN F (meas_solveSample P.sp D.n D.C D.h D.Γ D.y) hFb
        (Real.log (4 * T / δ)) hτ
      rw [hexp] at hconc
      refine le_trans (measure_mono ?_) hconc
      rintro ω ⟨-, hω⟩
      simp only [Set.mem_ofPred_eq]
      set v := avgS P D (blockOf P.Ns 0 ω) - chat P.sp D.n D.C D.h D.Γ D.y
      have hv : v = (1 / (P.Ns : ℝ)) • ∑ j ∈ Finset.range P.Ns, F (blockOf P.Ns 0 ω j) -
          ∫ g, F g ∂(gaussian d) := rfl
      rw [← hv]
      have hdr : (1 : ℝ) ≤ d := by exact_mod_cast hd
      have h1 : nrm P.sp.b v ≤ Real.sqrt d * nrm 2 v := by
        refine (nrm_le_card hb1 hb2 v).trans ?_
        gcongr
        · exact nrm_nonneg 2 v
        · rw [Real.sqrt_eq_rpow]
          apply Real.rpow_le_rpow_of_exponent_le hdr
          have : 0 ≤ 1 / P.sp.b := by positivity
          have : 1 / P.sp.b ≤ 1 := by rw [div_le_one (by linarith)]; exact hb1
          linarith
      have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by linarith)
      have := lt_of_le_of_lt hthr (hω.trans_le h1)
      exact (lt_of_mul_lt_mul_left this hsd.le).le
    · have : {ω | SlaterOK P.sp D.n D.C D.h D.Γ D.y ∧
          P.eps / 64 < nrm P.sp.b (avgS P D (blockOf P.Ns 0 ω) - chat P.sp D.n D.C D.h D.Γ D.y)} = ∅ := by
        ext ω; simp [hS]
      rw [this, measure_empty]; exact bot_le

def extT (m : ℕ) (x : Fin m → ℝ) : Tape := fun i => if h : i < m then x ⟨i, h⟩ else 0

def blkV (N : ℕ) (y : Fin (N * d) → ℝ) : ℕ → Vec d :=
  fun j i => if h : j * d + i.val < N * d then y ⟨j * d + i.val, h⟩ else 0

theorem measurable_extT (m : ℕ) : Measurable (extT m) := by
  apply measurable_pi_lambda
  intro i
  by_cases h : i < m
  · simp only [extT, h, dif_pos]; exact measurable_pi_apply _
  · simp only [extT, h, dif_neg, not_false_eq_true]; exact measurable_const

theorem measurable_blkV (N : ℕ) : Measurable (blkV (d := d) N) := by
  apply measurable_pi_lambda; intro j
  apply measurable_pi_lambda; intro i
  by_cases h : j * d + i.val < N * d
  · simp only [blkV, h, dif_pos]; exact measurable_pi_apply _
  · simp only [blkV, h, dif_neg, not_false_eq_true]; exact measurable_const

theorem blk_lt {N j : ℕ} (hj : j < N) (i : Fin d) : j * d + i.val < N * d := by
  have := i.isLt
  have : (j + 1) * d ≤ N * d := Nat.mul_le_mul_right _ hj
  nlinarith

theorem blkV_apply (N : ℕ) (y : Fin (N * d) → ℝ) {j : ℕ} (hj : j < N) (i : Fin d) :
    blkV N y j i = y ⟨j * d + i.val, blk_lt hj i⟩ := by
  simp [blkV, blk_lt hj i]

theorem measurable_CData_n : Measurable (fun D : CData d => D.n) :=
  measurable_fst.comp (comap_measurable CData.enc)

def badS (P : AP) (O : Oracle d) (u m : ℕ) : Set ((Fin m → ℝ) × (Fin (P.Ns * d) → ℝ)) :=
  {p | ∃ k < P.maxit, ∃ D, centerData P (aRun P O (extT m p.1) k) = some D ∧ D.n = u ∧
      ¬ GoodCenter P D (blkV P.Ns p.2)}

theorem exists_cd_iff (P : AP) (s : AState d) (u : ℕ) (Q : CData d → Prop) :
    (∃ D, centerData P s = some D ∧ D.n = u ∧ Q D) ↔
      ((centerData P s).isSome ∧ ((centerData P s).getD CData.dflt).n = u ∧
        Q ((centerData P s).getD CData.dflt)) := by
  cases centerData P s with
  | none => simp
  | some D => simp

theorem meas_badS (P : AP) (O : Oracle d) (hO : OracleMeasurable O) (u m : ℕ) :
    MeasurableSet (badS P O u m) := by
  have hset : badS P O u m = ⋃ k, {p : (Fin m → ℝ) × (Fin (P.Ns * d) → ℝ) | k < P.maxit ∧
      ((centerData P (aRun P O (extT m p.1) k)).isSome ∧
        ((centerData P (aRun P O (extT m p.1) k)).getD CData.dflt).n = u ∧
        ¬ GoodCenter P ((centerData P (aRun P O (extT m p.1) k)).getD CData.dflt) (blkV P.Ns p.2))} := by
    ext p
    simp only [badS, Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨k, hk, h⟩; exact ⟨k, hk, (exists_cd_iff _ _ _ _).1 h⟩
    · rintro ⟨k, hk, h⟩; exact ⟨k, hk, (exists_cd_iff _ _ _ _).2 h⟩
  rw [hset]
  refine MeasurableSet.iUnion fun k => ?_
  by_cases hk : k < P.maxit
  · simp only [hk, true_and]
    have hrun : Measurable (fun p : (Fin m → ℝ) × (Fin (P.Ns * d) → ℝ) =>
        aRun P O (extT m p.1) k) :=
      (meas_run P O hO k).comp ((measurable_extT m).comp measurable_fst)
    have hD : Measurable (fun p : (Fin m → ℝ) × (Fin (P.Ns * d) → ℝ) =>
        (centerData P (aRun P O (extT m p.1) k)).getD CData.dflt) :=
      (meas_centerData P).2.comp hrun
    refine ((meas_centerData P).1.preimage hrun).inter
      (((measurableSet_singleton u).preimage (measurable_CData_n.comp hD)).inter ?_)
    exact (meas_good P).compl.preimage (hD.prodMk ((measurable_blkV _).comp measurable_snd))
  · simp [hk]

theorem perU (c : Consts) (hc : c.WF) (d T : ℕ) (G R δ : ℝ) (hd : 0 < d) (hT : 2 ≤ T)
    (hδ : 0 < δ) (hδ1 : δ < 1) (O : Oracle d) (hO : OracleMeasurable O) (u m : ℕ) :
    tapeLaw {ω | ((fun i : Fin m => ω i.val),
        (fun k : Fin ((mkAP c d T G R δ).Ns * d) => ω (m + k.val))) ∈ badS (mkAP c d T G R δ) O u m} ≤
      ENNReal.ofReal (δ / (2 * T)) + ENNReal.ofReal (δ / (4 * T)) := by
  set P := mkAP c d T G R δ with hP
  refine split_bound m (P.Ns * d) _ (meas_badS P O hO u m) _ (fun x => ?_)
  by_cases hex : ∃ k < P.maxit, ∃ D, centerData P (aRun P O (extT m x) k) = some D ∧ D.n = u
  · obtain ⟨k0, -, D0, hD0, hn0⟩ := hex
    refine le_trans (measure_mono ?_) (perD c hc d T G R δ hd hT hδ hδ1 D0)
    rintro ω ⟨k, -, D, hD, hn, hbad⟩
    have hDD : D = D0 := center_unique P O _ k k0 D D0 hD hD0 (hn.trans hn0.symm)
    subst hDD
    simp only [Set.mem_ofPred_eq]
    rwa [← good_congr P D _ _ (fun j hj => ?_)]
    funext i
    rw [blkV_apply _ _ hj]
    simp [blockOf, sampleGaussian]
  · have : {ω : Tape | (x, fun k : Fin (P.Ns * d) => ω k.val) ∈ badS P O u m} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨k, hk, D, hD, hn, -⟩
      exact hex ⟨k, hk, D, hD, hn⟩
    rw [this, measure_empty]; exact bot_le

end NSI.PROB

namespace NSI

open NSI.PROB in
theorem prob_good (c : Consts) (hc : c.WF) (d T : ℕ) (G R δ : ℝ) (hd : 0 < d) (hT : 2 ≤ T)
    (hG : 0 < G) (hR : 0 < R) (hδ : 0 < δ) (hδ1 : δ < 1) (O : Oracle d)
    (hO : OracleMeasurable O) :
    tapeLaw {ω | ¬ GoodRun (mkAP c d T G R δ) O ω} ≤ ENNReal.ofReal δ := by
  set P := mkAP c d T G R δ with hP
  have hcover : {ω | ¬ GoodRun P O ω} ⊆ ⋃ u ∈ Finset.range T,
      {ω | ((fun i : Fin ((u - 1) * P.Ns * d) => ω i.val),
        (fun k : Fin (P.Ns * d) => ω ((u - 1) * P.Ns * d + k.val))) ∈
          badS P O u ((u - 1) * P.Ns * d)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, GoodRun, not_forall] at hω
    obtain ⟨k, hk, D, hD, hbad⟩ := hω
    obtain ⟨hdone, hn, hT'⟩ := centerData_some P _ D hD
    simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_ofPred_eq]
    refine ⟨D.n, hT', k, hk, D, ?_, rfl, ?_⟩
    · rw [run_local P O k ω _ hdone ?_]
      · exact hD
      · intro i hi
        rw [← hn] at hi
        simp [extT, hi]
    · rwa [good_congr P D _ (blockOf P.Ns (D.n - 1) ω) (fun j hj => ?_)]
      funext i
      rw [blkV_apply _ _ hj]
      simp only [blockOf, sampleGaussian]
      congr 1
      ring
  refine (measure_mono hcover).trans ((measure_biUnion_finset_le _ _).trans ?_)
  calc ∑ u ∈ Finset.range T, tapeLaw {ω | ((fun i : Fin ((u - 1) * P.Ns * d) => ω i.val),
        (fun k : Fin (P.Ns * d) => ω ((u - 1) * P.Ns * d + k.val))) ∈
          badS P O u ((u - 1) * P.Ns * d)}
      ≤ ∑ u ∈ Finset.range T, (ENNReal.ofReal (δ / (2 * T)) + ENNReal.ofReal (δ / (4 * T))) := by
        gcongr with u hu
        exact perU c hc d T G R δ hd hT hδ hδ1 O hO u _
    _ = ENNReal.ofReal (3 * δ / 4) := by
        have hTp : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp
        ring
    _ ≤ ENNReal.ofReal δ := ENNReal.ofReal_le_ofReal (by linarith)

end NSI
end



-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intake100.P33.regularManifold_product_embedding
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T04:23:50.822035+00:00
-- url     : https://prove2.me/submissions/031c1543-7631-4844-b2de-80b2bedb103e

import Definitions.hex_f9.hex_e0.Def_QAlgorithms_Papers_Independent_Intake100_P33

universe u v

open QAlgorithms.Papers.Independent.Intake100.P33
open Set Filter Topology

namespace P33Aux
set_option linter.unusedSectionVars false

section
variable {E : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
variable {G : Type*} [TopologicalSpace G] [AddCommGroup G] [Module ℝ G]
    [IsTopologicalAddGroup G] [ContinuousSMul ℝ G]

lemma le_r {r : WithTop ℕ} {a b : ℕ} (h : a ≤ b) (hb : (b : WithTop ℕ) ≤ r) :
    (a : WithTop ℕ) ≤ r := le_trans (by exact_mod_cast h) hb

lemma line_tendsto (x h : E) :
    Tendsto (fun t : ℝ => x + t • h) (𝓝[≠] (0 : ℝ)) (𝓝 x) := by
  have : Tendsto (fun t : ℝ => x + t • h) (𝓝 (0 : ℝ)) (𝓝 (x + (0:ℝ) • h)) :=
    (tendsto_const_nhds.add (tendsto_id.smul tendsto_const_nhds))
  simp only [zero_smul, add_zero] at this
  exact this.mono_left nhdsWithin_le_nhds

lemma line_ev {U : Set E} (hU : IsOpen U) {x : E} (hx : x ∈ U) (h : E) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), x + t • h ∈ U :=
  line_tendsto x h (hU.mem_nhds hx)

lemma RealCrOn.mono {r : WithTop ℕ} {U V : Set E} {f : E → G}
    (hf : RealCrOn r U f) (hVU : V ⊆ U) : RealCrOn r V f := by
  obtain ⟨d, h0, h1, h2⟩ := hf
  exact ⟨d, fun x hx => h0 x (hVU hx), fun n hn => (h1 n hn).mono
    (prod_mono hVU subset_rfl), fun n hn x hx => h2 n hn x (hVU hx)⟩

lemma RealCrOn.congr {r : WithTop ℕ} {U : Set E} {f g : E → G}
    (hf : RealCrOn r U f) (hfg : ∀ x ∈ U, f x = g x) : RealCrOn r U g := by
  obtain ⟨d, h0, h1, h2⟩ := hf
  exact ⟨d, fun x hx => (h0 x hx).trans (hfg x hx), h1, h2⟩

lemma RealCrOn.clm (r : WithTop ℕ) (U : Set E) (L : E →L[ℝ] G) :
    RealCrOn r U (fun x => L x) := by
  refine ⟨fun n x a => match n with
    | 0 => L x
    | 1 => L (a 0)
    | _ + 2 => 0, ?_, ?_, ?_⟩
  · intro x _; rfl
  · intro n _
    match n with
    | 0 => exact (L.continuous.comp continuous_fst).continuousOn
    | 1 => exact (L.continuous.comp ((continuous_apply 0).comp continuous_snd)).continuousOn
    | _ + 2 => exact continuousOn_const
  · intro n _ x _ a h
    match n with
    | 0 =>
      have : ∀ t : ℝ, t ≠ 0 → t⁻¹ • (L (x + t • h) - L x) = L h := by
        intro t ht
        rw [map_add, map_smul, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ ht, one_smul]
      refine (tendsto_const_nhds (x := L h)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [this t ht]
    | 1 =>
      simp only [sub_self, smul_zero]
      exact tendsto_const_nhds
    | _ + 2 =>
      simp only [sub_self, smul_zero]
      exact tendsto_const_nhds

lemma RealCrOn.const (r : WithTop ℕ) (U : Set E) (c : G) :
    RealCrOn r U (fun _ => c) := by
  refine ⟨fun n _ _ => match n with
    | 0 => c
    | _ + 1 => 0, ?_, ?_, ?_⟩
  · intro x _; rfl
  · intro n _
    match n with
    | 0 => exact continuousOn_const
    | _ + 1 => exact continuousOn_const
  · intro n _ x _ a h
    match n with
    | 0 => simp only [sub_self, smul_zero]; exact tendsto_const_nhds
    | _ + 1 => simp only [sub_self, smul_zero]; exact tendsto_const_nhds

lemma RealCrOn.add {r : WithTop ℕ} {U : Set E} {f g : E → G}
    (hf : RealCrOn r U f) (hg : RealCrOn r U g) : RealCrOn r U (fun x => f x + g x) := by
  obtain ⟨d, h0, h1, h2⟩ := hf
  obtain ⟨e, k0, k1, k2⟩ := hg
  refine ⟨fun n x a => d n x a + e n x a, fun x hx => by beta_reduce; rw [h0 x hx, k0 x hx],
    fun n hn => (h1 n hn).add (k1 n hn), fun n hn x hx a h => ?_⟩
  have := (h2 n hn x hx a h).add (k2 n hn x hx a h)
  refine this.congr' (Eventually.of_forall fun t => ?_)
  simp only [smul_sub, smul_add]; abel

lemma RealCrOn.sub {r : WithTop ℕ} {U : Set E} {f g : E → G}
    (hf : RealCrOn r U f) (hg : RealCrOn r U g) : RealCrOn r U (fun x => f x - g x) := by
  obtain ⟨d, h0, h1, h2⟩ := hf
  obtain ⟨e, k0, k1, k2⟩ := hg
  refine ⟨fun n x a => d n x a - e n x a, fun x hx => by beta_reduce; rw [h0 x hx, k0 x hx],
    fun n hn => (h1 n hn).sub (k1 n hn), fun n hn x hx a h => ?_⟩
  have := (h2 n hn x hx a h).sub (k2 n hn x hx a h)
  refine this.congr' (Eventually.of_forall fun t => ?_)
  simp only [smul_sub]; abel

lemma RealCrOn.comp_clm {E' : Type*} [TopologicalSpace E'] [AddCommGroup E'] [Module ℝ E']
    {r : WithTop ℕ} {U : Set E} {f : E → G} (hf : RealCrOn r U f) (π : E' →L[ℝ] E) :
    RealCrOn r (π ⁻¹' U) (fun x => f (π x)) := by
  obtain ⟨d, h0, h1, h2⟩ := hf
  refine ⟨fun n x a => d n (π x) (fun i => π (a i)), fun x hx => ?_, fun n hn => ?_,
    fun n hn x hx a h => ?_⟩
  · have : (fun i : Fin 0 => π (Fin.elim0 i : E')) = fun i => Fin.elim0 i :=
      Subsingleton.elim _ _
    simp only [this]; exact h0 _ hx
  · have hc : Continuous (fun p : E' × (Fin n → E') => (π p.1, fun i => π (p.2 i))) :=
      (π.continuous.comp continuous_fst).prodMk
        (continuous_pi fun i => π.continuous.comp ((continuous_apply i).comp continuous_snd))
    exact (h1 n hn).comp hc.continuousOn (fun p hp => ⟨hp.1, mem_univ _⟩)
  · have := h2 n hn (π x) hx (fun i => π (a i)) (π h)
    have e1 : (fun i => π ((Fin.snoc a h : Fin (n+1) → E') i)) =
        Fin.snoc (fun i => π (a i)) (π h) := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp
      · simp
    beta_reduce
    rw [e1]
    simpa only [map_add, map_smul] using this

lemma RealCrOn.prodMk {H : Type*} [TopologicalSpace H] [AddCommGroup H] [Module ℝ H]
    [IsTopologicalAddGroup H] [ContinuousSMul ℝ H]
    {r : WithTop ℕ} {U : Set E} {f : E → G} {g : E → H}
    (hf : RealCrOn r U f) (hg : RealCrOn r U g) : RealCrOn r U (fun x => (f x, g x)) := by
  obtain ⟨d, h0, h1, h2⟩ := hf
  obtain ⟨e, k0, k1, k2⟩ := hg
  refine ⟨fun n x a => (d n x a, e n x a), fun x hx => by beta_reduce; rw [h0 x hx, k0 x hx],
    fun n hn => (h1 n hn).prodMk (k1 n hn), fun n hn x hx a h => ?_⟩
  exact (h2 n hn x hx a h).prodMk_nhds (k2 n hn x hx a h)

lemma RealCrOn.pi {ι : Type*} {r : WithTop ℕ} {U : Set E} {f : ι → E → G}
    (hf : ∀ i, RealCrOn r U (f i)) : RealCrOn r U (fun x i => f i x) := by
  choose d h0 h1 h2 using hf
  refine ⟨fun n x a i => d i n x a, fun x hx => funext fun i => h0 i x hx,
    fun n hn => continuousOn_pi.2 fun i => h1 i n hn, fun n hn x hx a h => ?_⟩
  exact tendsto_pi_nhds.2 fun i => h2 i n hn x hx a h

/-- vanishing of a tower on an open set where the function vanishes -/
lemma tower_vanish [T2Space G] {r : WithTop ℕ} {U W : Set E} (hW : IsOpen W) (hWU : W ⊆ U)
    {d : (n : ℕ) → E → (Fin n → E) → G}
    (h0 : ∀ x ∈ W, d 0 x (fun i => Fin.elim0 i) = 0)
    (h2 : ∀ n : ℕ, ((n + 1 : ℕ) : WithTop ℕ) ≤ r → ∀ x ∈ U,
      ∀ (a : Fin n → E) (h : E),
        Tendsto (fun t : ℝ => t⁻¹ • (d n (x + t • h) a - d n x a))
          (𝓝[≠] (0 : ℝ)) (𝓝 (d (n + 1) x (Fin.snoc a h)))) :
    ∀ n : ℕ, (n : WithTop ℕ) ≤ r → ∀ x ∈ W, ∀ a, d n x a = 0 := by
  intro n
  induction n with
  | zero =>
    intro _ x hx a
    have : a = fun i => Fin.elim0 i := Subsingleton.elim _ _
    subst this; exact h0 x hx
  | succ n ih =>
    intro hn x hx a
    have hn' : (n : WithTop ℕ) ≤ r := le_r (Nat.le_succ n) hn
    have key := h2 n hn x (hWU hx) (Fin.init a) (a (Fin.last n))
    rw [Fin.snoc_init_self] at key
    have : Tendsto (fun t : ℝ => t⁻¹ • (d n (x + t • a (Fin.last n)) (Fin.init a)
        - d n x (Fin.init a))) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [line_ev hW hx (a (Fin.last n))] with t ht
      rw [ih hn' _ ht, ih hn' _ hx]; simp
    exact tendsto_nhds_unique key this

end

structure Tm (n : ℕ) where
  k : ℕ
  m : ℕ
  sf : Fin k → Fin n
  sg : Fin m → Fin n
  hk : k ≤ n
  hm : m ≤ n

def Tm.extF {n : ℕ} (t : Tm n) : Tm (n + 1) :=
  ⟨t.k + 1, t.m, Fin.snoc (α := fun _ => Fin (n + 1)) (fun i => Fin.castSucc (t.sf i)) (Fin.last n),
    fun i => Fin.castSucc (t.sg i), by have := t.hk; omega, by have := t.hm; omega⟩

def Tm.extG {n : ℕ} (t : Tm n) : Tm (n + 1) :=
  ⟨t.k, t.m + 1, fun i => Fin.castSucc (t.sf i),
    Fin.snoc (α := fun _ => Fin (n + 1)) (fun i => Fin.castSucc (t.sg i)) (Fin.last n),
    by have := t.hk; omega, by have := t.hm; omega⟩

def terms : (n : ℕ) → List (Tm n)
  | 0 => [⟨0, 0, Fin.elim0, Fin.elim0, le_rfl, le_rfl⟩]
  | n + 1 => (terms n).flatMap fun t => [t.extF, t.extG]

section Leib
variable {E : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
variable {G : Type*} [TopologicalSpace G] [AddCommGroup G] [Module ℝ G]
    [IsTopologicalAddGroup G] [ContinuousSMul ℝ G]

def Leib (df : (n : ℕ) → E → (Fin n → E) → ℝ) (dg : (n : ℕ) → E → (Fin n → E) → G)
    (n : ℕ) (x : E) (a : Fin n → E) : G :=
  ((terms n).map fun t => df t.k x (fun i => a (t.sf i)) • dg t.m x (fun i => a (t.sg i))).sum

lemma sum_flatMap_pair {α α' β : Type*} [AddCommMonoid β] (l : List α) (u v : α → α') (F : α' → β) :
    ((l.flatMap fun t => [u t, v t]).map F).sum = (l.map fun t => F (u t) + F (v t)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, add_assoc]

lemma list_smul_sub {α : Type*} (l : List α) (s : ℝ) (F H : α → G) :
    s⁻¹ • ((l.map F).sum - (l.map H).sum) = (l.map fun c => s⁻¹ • (F c - H c)).sum := by
  induction l with
  | nil => simp
  | cons t l ih =>
    rw [List.map_cons, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, List.sum_cons,
      ← ih]; simp only [smul_sub, smul_add]; abel

lemma Leib_succ (df : (n : ℕ) → E → (Fin n → E) → ℝ) (dg : (n : ℕ) → E → (Fin n → E) → G)
    (n : ℕ) (x : E) (a : Fin n → E) (h : E) :
    Leib df dg (n + 1) x (Fin.snoc a h) =
      ((terms n).map fun t =>
        df (t.k + 1) x (Fin.snoc (fun i => a (t.sf i)) h) • dg t.m x (fun i => a (t.sg i)) +
        df t.k x (fun i => a (t.sf i)) • dg (t.m + 1) x (Fin.snoc (fun i => a (t.sg i)) h)).sum := by
  unfold Leib
  rw [terms]
  refine (sum_flatMap_pair (terms n) Tm.extF Tm.extG _).trans ?_
  congr 1
  apply List.map_congr_left
  intro t _
  have e1 : (fun i => (Fin.snoc a h : Fin (n+1) → E) (t.extF.sf i)) =
      Fin.snoc (fun i => a (t.sf i)) h := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [Tm.extF]
    · simp [Tm.extF]
  have e2 : (fun i => (Fin.snoc a h : Fin (n+1) → E) (t.extF.sg i)) = fun i => a (t.sg i) := by
    funext i; simp [Tm.extF]
  have e3 : (fun i => (Fin.snoc a h : Fin (n+1) → E) (t.extG.sf i)) = fun i => a (t.sf i) := by
    funext i; simp [Tm.extG]
  have e4 : (fun i => (Fin.snoc a h : Fin (n+1) → E) (t.extG.sg i)) =
      Fin.snoc (fun i => a (t.sg i)) h := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [Tm.extG]
    · simp [Tm.extG]
  have k1 : t.extF.k = t.k + 1 := rfl
  have k2 : t.extF.m = t.m := rfl
  have k3 : t.extG.k = t.k := rfl
  have k4 : t.extG.m = t.m + 1 := rfl
  simp only [e1, e2, e3, e4]
  rfl

lemma Leib_zero (df : (n : ℕ) → E → (Fin n → E) → ℝ) (dg : (n : ℕ) → E → (Fin n → E) → G)
    (x : E) (a : Fin 0 → E) :
    Leib df dg 0 x a = df 0 x (fun i => Fin.elim0 i) • dg 0 x (fun i => Fin.elim0 i) := by
  simp only [Leib, terms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  congr 2 <;> exact Subsingleton.elim _ _

lemma Leib_eq_zero (df : (n : ℕ) → E → (Fin n → E) → ℝ) (dg : (n : ℕ) → E → (Fin n → E) → G)
    (n : ℕ) (x : E) (a : Fin n → E) (h : ∀ k ≤ n, ∀ b, df k x b = 0) :
    Leib df dg n x a = 0 := by
  unfold Leib
  apply List.sum_eq_zero
  intro y hy
  simp only [List.mem_map] at hy
  obtain ⟨t, _, rfl⟩ := hy
  rw [h t.k t.hk, zero_smul]

lemma Leib_cont {r : WithTop ℕ} {V : Set E}
    (df : (n : ℕ) → E → (Fin n → E) → ℝ) (dg : (n : ℕ) → E → (Fin n → E) → G)
    (hf : ∀ n : ℕ, (n : WithTop ℕ) ≤ r → ContinuousOn
      (fun p : E × (Fin n → E) => df n p.1 p.2) (V ×ˢ (Set.univ : Set (Fin n → E))))
    (hg : ∀ n : ℕ, (n : WithTop ℕ) ≤ r → ContinuousOn
      (fun p : E × (Fin n → E) => dg n p.1 p.2) (V ×ˢ (Set.univ : Set (Fin n → E))))
    (n : ℕ) (hn : (n : WithTop ℕ) ≤ r) :
    ContinuousOn (fun p : E × (Fin n → E) => Leib df dg n p.1 p.2) (V ×ˢ univ) := by
  unfold Leib
  apply continuousOn_list_sum
  intro t _
  have hsel : ∀ {k : ℕ} (s : Fin k → Fin n),
      Continuous (fun p : E × (Fin n → E) => (p.1, fun i => p.2 (s i))) := fun s =>
    continuous_fst.prodMk (continuous_pi fun i => (continuous_apply (s i)).comp continuous_snd)
  have hm : ∀ {k : ℕ} (s : Fin k → Fin n), MapsTo
      (fun p : E × (Fin n → E) => (p.1, fun i => p.2 (s i))) (V ×ˢ univ) (V ×ˢ univ) :=
    fun s p hp => ⟨hp.1, mem_univ _⟩
  exact ((hf t.k (le_r t.hk hn)).comp (hsel t.sf).continuousOn (hm t.sf)).smul
    ((hg t.m (le_r t.hm hn)).comp (hsel t.sg).continuousOn (hm t.sg))

lemma smul_deriv_tendsto {A : ℝ → ℝ} {B : ℝ → G} {a0 a' : ℝ} {b0 b' : G}
    (hA : Tendsto (fun t : ℝ => t⁻¹ • (A t - a0)) (𝓝[≠] (0:ℝ)) (𝓝 a'))
    (hB : Tendsto (fun t : ℝ => t⁻¹ • (B t - b0)) (𝓝[≠] (0:ℝ)) (𝓝 b'))
    (hBc : Tendsto B (𝓝[≠] (0:ℝ)) (𝓝 b0)) :
    Tendsto (fun t : ℝ => t⁻¹ • (A t • B t - a0 • b0)) (𝓝[≠] (0:ℝ)) (𝓝 (a' • b0 + a0 • b')) := by
  have := (hA.smul hBc).add ((tendsto_const_nhds (x := a0)).smul hB)
  refine this.congr' (Eventually.of_forall fun t => ?_)
  simp only [smul_eq_mul, smul_sub, sub_smul, mul_smul, smul_comm a0 t⁻¹]
  abel

lemma Leib_deriv {r : WithTop ℕ} {V : Set E} (hV : IsOpen V)
    (df : (n : ℕ) → E → (Fin n → E) → ℝ) (dg : (n : ℕ) → E → (Fin n → E) → G)
    (f1 : ∀ n : ℕ, (n : WithTop ℕ) ≤ r → ContinuousOn
      (fun p : E × (Fin n → E) => df n p.1 p.2) (V ×ˢ (Set.univ : Set (Fin n → E))))
    (f2 : ∀ n : ℕ, ((n + 1 : ℕ) : WithTop ℕ) ≤ r → ∀ x ∈ V,
      ∀ (a : Fin n → E) (h : E),
        Tendsto (fun t : ℝ => t⁻¹ • (df n (x + t • h) a - df n x a))
          (𝓝[≠] (0 : ℝ)) (𝓝 (df (n + 1) x (Fin.snoc a h))))
    (g1 : ∀ n : ℕ, (n : WithTop ℕ) ≤ r → ContinuousOn
      (fun p : E × (Fin n → E) => dg n p.1 p.2) (V ×ˢ (Set.univ : Set (Fin n → E))))
    (g2 : ∀ n : ℕ, ((n + 1 : ℕ) : WithTop ℕ) ≤ r → ∀ x ∈ V,
      ∀ (a : Fin n → E) (h : E),
        Tendsto (fun t : ℝ => t⁻¹ • (dg n (x + t • h) a - dg n x a))
          (𝓝[≠] (0 : ℝ)) (𝓝 (dg (n + 1) x (Fin.snoc a h))))
    (n : ℕ) (hn : ((n + 1 : ℕ) : WithTop ℕ) ≤ r) (x : E) (hx : x ∈ V) (a : Fin n → E) (h : E) :
    Tendsto (fun t : ℝ => t⁻¹ • (Leib df dg n (x + t • h) a - Leib df dg n x a))
      (𝓝[≠] (0 : ℝ)) (𝓝 (Leib df dg (n + 1) x (Fin.snoc a h))) := by
  rw [Leib_succ]
  have hsum := tendsto_list_sum (terms n) (x := 𝓝[≠] (0:ℝ))
    (f := fun t (s : ℝ) => s⁻¹ • (df t.k (x + s • h) (fun i => a (t.sf i)) •
        dg t.m (x + s • h) (fun i => a (t.sg i)) -
      df t.k x (fun i => a (t.sf i)) • dg t.m x (fun i => a (t.sg i))))
    (a := fun t => df (t.k + 1) x (Fin.snoc (fun i => a (t.sf i)) h) • dg t.m x (fun i => a (t.sg i)) +
        df t.k x (fun i => a (t.sf i)) • dg (t.m + 1) x (Fin.snoc (fun i => a (t.sg i)) h))
    (fun t _ => by
      refine smul_deriv_tendsto (f2 t.k (le_r (by have := t.hk; omega) hn) x hx _ h)
        (g2 t.m (le_r (by have := t.hm; omega) hn) x hx _ h) ?_
      have hc := (g1 t.m (le_r (by have := t.hm; omega) hn)).continuousAt
        ((hV.prod isOpen_univ).mem_nhds (show (x, fun i => a (t.sg i)) ∈ V ×ˢ univ from
          ⟨hx, mem_univ _⟩))
      exact hc.tendsto.comp ((line_tendsto x h).prodMk_nhds tendsto_const_nhds))
  refine hsum.congr' (Eventually.of_forall fun s => ?_)
  simp only [Leib]
  exact (list_smul_sub _ _ _ _).symm

open Classical in
noncomputable def cutTower (V : Set E) (df : (n : ℕ) → E → (Fin n → E) → ℝ)
    (dg : (n : ℕ) → E → (Fin n → E) → G) (n : ℕ) (x : E) (a : Fin n → E) : G :=
  if x ∈ V then Leib df dg n x a else 0

lemma cutoff_smul {r : WithTop ℕ} {U V : Set E} (hU : IsOpen U) (hV : IsOpen V) (hVU : V ⊆ U)
    {φ : E → ℝ} {g : E → G} (hφ : RealCrOn r U φ) (hg : RealCrOn r V g)
    (hZ : ∀ x ∈ U, x ∉ V → ∀ᶠ y in 𝓝 x, φ y = 0) :
    RealCrOn r U (fun x => φ x • g x) := by
  obtain ⟨df, f0, f1, f2⟩ := hφ
  obtain ⟨dg, g0, g1, g2⟩ := hg
  set Z := {x | x ∈ U ∧ ∀ᶠ y in 𝓝 x, φ y = 0} with hZdef
  have hZo : IsOpen Z := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    filter_upwards [hU.mem_nhds hx.1, hx.2.eventually_nhds] with y hy1 hy2
    exact ⟨hy1, hy2⟩
  have hvan := tower_vanish (r := r) hZo (fun x hx => hx.1) (d := df)
    (fun x hx => (f0 x hx.1).trans hx.2.self_of_nhds) f2
  have hD0 : ∀ n : ℕ, (n : WithTop ℕ) ≤ r → ∀ x ∈ Z, ∀ a,
      cutTower V df dg n x a = 0 := by
    intro n hn x hx a
    unfold cutTower
    split_ifs
    · exact Leib_eq_zero df dg n x a fun k hk b => hvan k (le_r hk hn) x hx b
    · rfl
  have hUZ : ∀ x ∈ U, x ∉ V → x ∈ Z := fun x hx hxV => ⟨hx, hZ x hx hxV⟩
  have f1' : ∀ n : ℕ, (n : WithTop ℕ) ≤ r → ContinuousOn
      (fun p : E × (Fin n → E) => df n p.1 p.2) (V ×ˢ (Set.univ : Set (Fin n → E))) :=
    fun n hn => (f1 n hn).mono (prod_mono hVU subset_rfl)
  refine ⟨cutTower V df dg, fun x hx => ?_, fun n hn => ?_, fun n hn x hx a h => ?_⟩
  · by_cases hxV : x ∈ V
    · simp only [cutTower, if_pos hxV, Leib_zero, f0 x hx, g0 x hxV]
    · simp only [cutTower, if_neg hxV, (hZ x hx hxV).self_of_nhds, zero_smul]
  · intro p hp
    apply ContinuousAt.continuousWithinAt
    by_cases hpV : p.1 ∈ V
    · have hL := (Leib_cont df dg f1' g1 n hn).continuousAt
        ((hV.prod isOpen_univ).mem_nhds (show p ∈ V ×ˢ univ from ⟨hpV, mem_univ _⟩))
      refine hL.congr ?_
      filter_upwards [(hV.prod isOpen_univ).mem_nhds (show p ∈ V ×ˢ univ from ⟨hpV, mem_univ _⟩)]
        with q hq
      simp only [cutTower, if_pos hq.1]
    · have hpZ := hUZ p.1 hp.1 hpV
      refine (continuousAt_const (y := (0 : G))).congr ?_
      filter_upwards [(hZo.prod isOpen_univ).mem_nhds (show p ∈ Z ×ˢ univ from ⟨hpZ, mem_univ _⟩)]
        with q hq
      exact (hD0 n hn q.1 hq.1 q.2).symm
  · have hn' : (n : WithTop ℕ) ≤ r := le_r (Nat.le_succ n) hn
    by_cases hxV : x ∈ V
    · have e : cutTower V df dg (n + 1) x (Fin.snoc a h) = Leib df dg (n + 1) x (Fin.snoc a h) :=
        if_pos hxV
      rw [e]
      refine (Leib_deriv hV df dg f1' (fun n hn x hx => f2 n hn x (hVU hx)) g1 g2 n hn x hxV a h).congr' ?_
      filter_upwards [line_ev hV hxV h] with t ht
      simp only [cutTower, if_pos ht, if_pos hxV]
    · have hxZ := hUZ x hx hxV
      rw [hD0 (n + 1) hn x hxZ]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [line_ev hZo hxZ h] with t ht
      rw [hD0 n hn' _ ht, hD0 n hn' x hxZ, sub_self, smul_zero]

end Leib

end P33Aux

namespace P33Aux

section Graph
variable {E : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
variable {F : Type*} [TopologicalSpace F] [AddCommGroup F] [Module ℝ F] [IsTopologicalAddGroup F]

def graphChart (π : F →L[ℝ] E) (j : E →L[ℝ] F) (Φ : E → F) (T : Set E) (hT : IsOpen T)
    (hπj : ∀ u, π (j u) = u) (hπΦ : ∀ u ∈ T, π (Φ u) = u) (hΦc : ContinuousOn Φ T) :
    OpenPartialHomeomorph F F where
  toFun v := v - Φ (π v) + j (π v)
  invFun w := w + Φ (π w) - j (π w)
  source := π ⁻¹' T
  target := π ⁻¹' T
  map_source' v hv := by
    show π _ ∈ T
    rw [map_add, map_sub, hπj, hπΦ _ hv]; simpa using hv
  map_target' v hv := by
    show π _ ∈ T
    rw [map_sub, map_add, hπj, hπΦ _ hv]; simpa using hv
  left_inv' v hv := by
    have hv' : π (v - Φ (π v) + j (π v)) = π v := by
      rw [map_add, map_sub, hπj, hπΦ _ hv]; abel
    simp only [hv']; abel
  right_inv' v hv := by
    have hv' : π (v + Φ (π v) - j (π v)) = π v := by
      rw [map_sub, map_add, hπj, hπΦ _ hv]; abel
    simp only [hv']; abel
  open_source := hT.preimage π.continuous
  open_target := hT.preimage π.continuous
  continuousOn_toFun := by
    have h1 : ContinuousOn (fun v => Φ (π v)) (π ⁻¹' T) :=
      hΦc.comp π.continuous.continuousOn (fun v hv => hv)
    exact (continuousOn_id.sub h1).add (j.continuous.comp π.continuous).continuousOn
  continuousOn_invFun := by
    have h1 : ContinuousOn (fun v => Φ (π v)) (π ⁻¹' T) :=
      hΦc.comp π.continuous.continuousOn (fun v hv => hv)
    exact (continuousOn_id.add h1).sub (j.continuous.comp π.continuous).continuousOn

end Graph

end P33Aux

open P33Aux

theorem solution
    {E : Type u} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [LocallyConvexSpace ℝ E] [T2Space E]
    {M : Type v} [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
    (r : WithTop ℕ) (hr : (1 : WithTop ℕ) ≤ r)
    (hAtlas : MaximalRealCrAtlas (E := E) (M := M) r)
    (hRegular : RealCrRegular (E := E) (M := M) r) :
    ∃ theta : M → (M → E × ℝ),
      RealCrEmbedding (E := E) (F := M → E × ℝ) r theta := by
  classical
  have hcomp : ∀ c ∈ atlas E M, CompatibleRealCrChart r c := hAtlas.1
  choose f hfCr hf01 hfsupp W hWo hzW hWsub hf1 using
    fun z : M => hRegular z (chartAt E z).source (chartAt E z).open_source (mem_chart_source E z)
  set θ : M → (M → E × ℝ) := fun y z => f z y • ((chartAt E z) y, (1:ℝ)) with hθ
  have hzero : ∀ z y, y ∉ (chartAt E z).source → ∀ᶠ w in 𝓝 y, f z w = 0 := by
    intro z y hy
    have : y ∉ closure {w | f z w ≠ 0} := fun h => hy (hfsupp z h)
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds this] with w hw
    by_contra hne
    exact hw (subset_closure hne)
  have hpos : ∀ z y, f z y ≠ 0 → y ∈ (chartAt E z).source :=
    fun z y h => hfsupp z (subset_closure h)
  have hfc : ∀ z, Continuous (f z) := fun z => (hfCr z).1
  have hθc : Continuous θ := by
    apply continuous_pi; intro z
    rw [continuous_iff_continuousAt]; intro y
    by_cases hy : y ∈ (chartAt E z).source
    · exact ((hfc z).continuousAt).smul (((chartAt E z).continuousAt hy).prodMk continuousAt_const)
    · refine (continuousAt_const (y := (0 : E × ℝ))).congr ?_
      filter_upwards [hzero z y hy] with w hw
      simp only [θ, hw, zero_smul]
  have hθCr : ∀ c ∈ atlas E M, RealCrOn r c.target (fun u => θ (c.symm u)) := by
    intro c hc
    apply RealCrOn.pi (f := fun z u => f z (c.symm u) • ((chartAt E z) (c.symm u), (1:ℝ)))
    intro z
    have hφ : RealCrOn r c.target (fun u => f z (c.symm u)) := by
      have := (hfCr z).2 c hc (OpenPartialHomeomorph.refl ℝ) (chartedSpaceSelf_atlas.2 rfl)
      exact RealCrOn.congr (RealCrOn.mono this (fun u hu => ⟨hu, by simp⟩)) (fun _ _ => rfl)
    have hg : RealCrOn r (c.symm.trans (chartAt E z)).source
        (fun u => ((chartAt E z) (c.symm u), (1:ℝ))) :=
      RealCrOn.prodMk (RealCrOn.congr ((hcomp _ (chart_mem_atlas E z)) c hc).1 (fun _ _ => rfl))
        (RealCrOn.const _ _ _)
    refine cutoff_smul c.open_target (c.symm.trans _).open_source ?_ hφ hg ?_
    · intro u hu
      rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source] at hu
      exact hu.1
    · intro u hu hnot
      have : c.symm u ∉ (chartAt E z).source := fun h => hnot (by
        rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
        exact ⟨hu, h⟩)
      exact (c.continuousAt_symm hu).tendsto.eventually (hzero z _ this)
  have hθmap : RealCrMap (E := E) (F := M → E × ℝ) r θ := by
    refine ⟨hθc, fun c hc d hd => ?_⟩
    rw [chartedSpaceSelf_atlas] at hd
    subst hd
    exact RealCrOn.congr (RealCrOn.mono (hθCr c hc) inter_subset_left) (fun _ _ => rfl)
  have hθ2 : ∀ y z, (θ y z).2 = f z y := fun y z => by simp [θ]
  have hθ1 : ∀ y z, (θ y z).1 = f z y • (chartAt E z) y := fun y z => by simp [θ]
  -- local inverse
  have hΨ : ∀ z y, (θ y z).2 ≠ 0 →
      (chartAt E z).symm ((θ y z).2⁻¹ • (θ y z).1) = y := by
    intro z y hy
    rw [hθ2] at hy
    rw [hθ1, hθ2, smul_smul, inv_mul_cancel₀ hy, one_smul]
    exact (chartAt E z).left_inv (hpos z y hy)
  refine ⟨θ, ⟨hθmap, fun z => ?_⟩, ?_⟩
  · set cz := chartAt E z with hcz
    let c := cz.restrOpen (W z) (hWo z)
    let π : (M → E × ℝ) →L[ℝ] E :=
      (ContinuousLinearMap.fst ℝ E ℝ).comp (ContinuousLinearMap.proj z)
    let j : E →L[ℝ] (M → E × ℝ) :=
      (ContinuousLinearMap.single ℝ (fun _ : M => E × ℝ) z).comp (ContinuousLinearMap.inl ℝ E ℝ)
    have hπj : ∀ u, π (j u) = u := fun u => by simp [π, j]
    have hπθ : ∀ y, π (θ y) = f z y • cz y := fun y => hθ1 y z
    let T := cz.target ∩ cz.symm ⁻¹' (W z)
    have hTo : IsOpen T := cz.isOpen_inter_preimage_symm (hWo z)
    let Φ : E → (M → E × ℝ) := fun u => θ (cz.symm u)
    have hπΦ : ∀ u ∈ T, π (Φ u) = u := by
      intro u hu
      simp only [Φ]
      rw [hπθ, hf1 z _ hu.2, one_smul, cz.right_inv hu.1]
    have hΦc : ContinuousOn Φ T :=
      (hθc.comp_continuousOn cz.continuousOn_symm).mono inter_subset_left
    let d := graphChart π j Φ T hTo hπj hπΦ hΦc
    have hΦCr : RealCrOn r T Φ :=
      RealCrOn.mono (hθCr cz (chart_mem_atlas E z)) inter_subset_left
    have hπT : ∀ y ∈ cz.source, y ∈ W z → π (θ y) ∈ T := by
      intro y hy hyW
      rw [hπθ, hf1 z _ hyW, one_smul]
      refine ⟨cz.map_source hy, ?_⟩
      show cz.symm (cz y) ∈ W z
      rw [cz.left_inv hy]; exact hyW
    refine ⟨c, d, j, π, ?_, ?_, ⟨mem_chart_source E z, hzW z⟩, hπT z (mem_chart_source E z) (hzW z),
      ?_, ?_⟩
    · intro a ha
      obtain ⟨h1, h2⟩ := hcomp cz (chart_mem_atlas E z) a ha
      constructor
      · refine RealCrOn.congr (RealCrOn.mono h1 ?_) (fun _ _ => rfl)
        intro u hu
        simp only [OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage] at hu ⊢
        exact ⟨hu.1, hu.2.1⟩
      · refine RealCrOn.congr (RealCrOn.mono h2 ?_) (fun _ _ => rfl)
        intro u hu
        simp only [OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage,
          OpenPartialHomeomorph.symm_source] at hu ⊢
        exact ⟨hu.1.1, hu.2⟩
    · intro a ha
      rw [chartedSpaceSelf_atlas] at ha
      subst ha
      rw [OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.refl_trans,
        OpenPartialHomeomorph.trans_refl]
      constructor
      · have := RealCrOn.add (RealCrOn.sub (RealCrOn.clm r (π ⁻¹' T) (ContinuousLinearMap.id ℝ _))
          (RealCrOn.comp_clm hΦCr π)) (RealCrOn.clm r (π ⁻¹' T) (j.comp π))
        exact RealCrOn.congr this (fun _ _ => rfl)
      · have := RealCrOn.sub (RealCrOn.add (RealCrOn.clm r (π ⁻¹' T) (ContinuousLinearMap.id ℝ _))
          (RealCrOn.comp_clm hΦCr π)) (RealCrOn.clm r (π ⁻¹' T) (j.comp π))
        exact RealCrOn.congr this (fun _ _ => rfl)
    · ext u; simp [π, j]
    · intro y hy
      have hy' : y ∈ cz.source ∧ y ∈ W z := hy
      refine ⟨hπT y hy'.1 hy'.2, ?_⟩
      show θ y - Φ (π (θ y)) + j (π (θ y)) = j (cz y)
      have : π (θ y) = cz y := by rw [hπθ, hf1 z _ hy'.2, one_smul]
      rw [this]
      simp only [Φ, cz.left_inv hy'.1]
      abel
  · refine ⟨Topology.isInducing_iff_nhds.2 fun x => ?_, fun x y hxy => ?_⟩
    · refine le_antisymm (hθc.tendsto x).le_comap ?_
      intro U hU
      set cx := chartAt E x
      have hx1 : (θ x x).2 = 1 := by rw [hθ2]; exact hf1 x x (hzW x)
      have hx0 : (θ x x).2 ≠ 0 := by rw [hx1]; exact one_ne_zero
      let g : (M → E × ℝ) → E := fun v => (v x).2⁻¹ • (v x).1
      have hgx : g (θ x) = cx x := by
        show (θ x x).2⁻¹ • (θ x x).1 = cx x
        rw [hx1, inv_one, one_smul, hθ1, hf1 x x (hzW x), one_smul]
      have hca : Continuous fun v : M → E × ℝ => v x := continuous_apply x
      have hc2 : Continuous fun v : M → E × ℝ => (v x).2 := hca.snd
      have hc1 : Continuous fun v : M → E × ℝ => (v x).1 := hca.fst
      have hgc : ContinuousAt g (θ x) :=
        (hc2.continuousAt.inv₀ hx0).smul hc1.continuousAt
      have hΨc : ContinuousAt (fun v => cx.symm (g v)) (θ x) := by
        apply ContinuousAt.comp _ hgc
        rw [hgx]; exact cx.continuousAt_symm (cx.map_source (mem_chart_source E x))
      have hΨx : cx.symm (g (θ x)) = x := hΨ x x hx0
      have h1 : (fun v => cx.symm (g v)) ⁻¹' U ∈ 𝓝 (θ x) := by
        apply hΨc.preimage_mem_nhds; rw [hΨx]; exact hU
      have h2 : {v : M → E × ℝ | (v x).2 ≠ 0} ∈ 𝓝 (θ x) :=
        hc2.continuousAt.eventually_ne hx0
      refine Filter.mem_comap.2 ⟨_, Filter.inter_mem h1 h2, fun y hy => ?_⟩
      have := hΨ x y hy.2
      simp only [mem_preimage, g] at hy
      rw [← this]; exact hy.1
    · have hx1 : (θ x x).2 = 1 := by rw [hθ2]; exact hf1 x x (hzW x)
      have hx0 : (θ x x).2 ≠ 0 := by rw [hx1]; exact one_ne_zero
      have hy0 : (θ y x).2 ≠ 0 := by rw [← hxy]; exact hx0
      rw [← hΨ x x hx0, ← hΨ x y hy0, hxy]

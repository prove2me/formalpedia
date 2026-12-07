-- Prove2me | solution 1 for WeakCosmicCensorship.riemann_bianchi
-- status  : ACCEPTED   (prove)
-- author  : @BishopWolf
-- created : 2026-12-06T23:34:23.346262+00:00
-- url     : https://prove2.me/submissions/01240ce9-7a59-4ee0-afec-b0131294f7c1

import Mathlib
import Definitions.hex_67.hex_01.Def_scc_coordinate_framework
import Definitions.hex_5f.hex_f3.Def_wcc_initial_data
import Definitions.hex_60.hex_18.Def_wcc_spacetime

open Set Filter Topology StrongCosmicCensorship

open WeakCosmicCensorship

/-- Partial derivatives agree when the fields agree on a neighbourhood. -/
lemma pd_congr {f g : Coords → ℝ} {x : Coords} (a : Fin 4) (h : f =ᶠ[𝓝 x] g) :
    pd a f x = pd a g x := by
  have h' : fderiv ℝ f x = fderiv ℝ g x := h.fderiv_eq
  simp only [pd, h']

/-- A Lorentzian matrix is symmetric. -/
lemma lorentzian_symm {A : Matrix (Fin 4) (Fin 4) ℝ} (h : IsLorentzianMatrix A) :
    ∀ i j, A i j = A j i := by
  obtain ⟨P, -, rfl⟩ := h
  have hM : Matrix.transpose minkowskiMatrix = minkowskiMatrix := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [minkowskiMatrix, Matrix.transpose_apply]
  have ht : Matrix.transpose (Matrix.transpose P * minkowskiMatrix * P)
      = Matrix.transpose P * minkowskiMatrix * P := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hM,
      Matrix.mul_assoc]
  intro i j
  have hij := congrFun (congrFun ht i) j
  simpa [Matrix.transpose_apply] using hij.symm

/-- The metric is symmetric on the region where it is Lorentzian. -/
lemma metric_symm {U : Set Coords} {g : MetricField} (hs : IsSpacetime U g) {y : Coords}
    (hy : y ∈ U) (a b : Fin 4) : g y a b = g y b a :=
  lorentzian_symm (hs.lorentzian y hy) a b

/-- The Christoffel symbols are symmetric in their lower pair. -/
lemma christoffel_symm_ev {U : Set Coords} {g : MetricField} (hs : IsSpacetime U g) {x : Coords}
    (hx : x ∈ U) :
    ∀ᶠ y in 𝓝 x, ∀ a b c : Fin 4, christoffel g a b c y = christoffel g a c b y := by
  have hU : U ∈ 𝓝 x := hs.isOpen.mem_nhds hx
  refine Filter.eventually_of_mem hU fun y hy => ?_
  intro a b c
  have hUy : U ∈ 𝓝 y := hs.isOpen.mem_nhds hy
  have e : ∀ p q : Fin 4, (fun z => g z p q) =ᶠ[𝓝 y] (fun z => g z q p) :=
    fun p q => Filter.eventually_of_mem hUy fun z hz => metric_symm hs hz p q
  simp only [christoffel]
  congr 1
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [pd_congr b (e d c), pd_congr c (e b d), pd_congr d (e b c)]
  ring

theorem solution (U : Set Coords) (g : MetricField) (hs : IsSpacetime U g) (a b c d : Fin 4)
    (x : Coords) (hx : x ∈ U) :
    riemann g a b c d x + riemann g a c d b x + riemann g a d b c x = 0 := by
  have hΓev := christoffel_symm_ev hs hx
  have hΓ : ∀ a b c : Fin 4, christoffel g a b c x = christoffel g a c b x :=
    mem_of_mem_nhds hΓev
  have p1 : pd c (fun y => christoffel g a d b y) x
      = pd c (fun y => christoffel g a b d y) x :=
    pd_congr c (hΓev.mono fun y hy => hy a d b)
  have p2 : pd d (fun y => christoffel g a c b y) x
      = pd d (fun y => christoffel g a b c y) x :=
    pd_congr d (hΓev.mono fun y hy => hy a c b)
  have p3 : pd b (fun y => christoffel g a d c y) x
      = pd b (fun y => christoffel g a c d y) x :=
    pd_congr b (hΓev.mono fun y hy => hy a d c)
  have e1 : (∑ e : Fin 4, christoffel g a c e x * christoffel g e d b x)
      = ∑ e : Fin 4, christoffel g a c e x * christoffel g e b d x :=
    Finset.sum_congr rfl fun e _ => by rw [hΓ e d b]
  have e2 : (∑ e : Fin 4, christoffel g a d e x * christoffel g e c b x)
      = ∑ e : Fin 4, christoffel g a d e x * christoffel g e b c x :=
    Finset.sum_congr rfl fun e _ => by rw [hΓ e c b]
  have e3 : (∑ e : Fin 4, christoffel g a b e x * christoffel g e d c x)
      = ∑ e : Fin 4, christoffel g a b e x * christoffel g e c d x :=
    Finset.sum_congr rfl fun e _ => by rw [hΓ e d c]
  simp only [riemann, p1, p2, p3, e1, e2, e3]
  ring

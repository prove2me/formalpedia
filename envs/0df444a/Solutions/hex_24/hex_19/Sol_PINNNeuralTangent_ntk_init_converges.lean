-- Prove2me | solution 1 for PINNNeuralTangent.ntk_init_converges
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T18:23:53.370153+00:00
-- url     : https://prove2.me/submissions/f537f502-386d-4055-a1e5-8636727ca149

import Mathlib
import Definitions.hex_80.hex_08.Def_PINNNeuralTangent_Basic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ContDiff

namespace PINNNeuralTangent

theorem _root_.solution (σ : ℝ → ℝ) (hσ : ContDiff ℝ ∞ σ)
    (hgrowth : ∃ (C : ℝ) (m : ℕ), ∀ k ≤ 3, ∀ z, |iteratedDeriv k σ z| ≤ C * (1 + |z| ^ m))
    {Nb Nr : ℕ} (a b : ℝ) (xb : Fin Nb → ℝ) (xr : Fin Nr → ℝ) (hdata : IsModelData a b xb xr) :
    ∀ i j, ∀ ε > 0,
      Tendsto (fun N : ℕ => initMeasure N
          {θ | ε ≤ |modelNTK σ xb xr θ i j - limitNTK σ xb xr i j|}) atTop (𝓝 0) := by
  classical
  have hs := hσ
  have ds (k : ℕ) (z : ℝ) : HasDerivAt (iteratedDeriv k σ) (iteratedDeriv (k+1) σ z) z := by
    rw [iteratedDeriv_succ]
    exact (hs.differentiable_iteratedDeriv k (ENat.natCast_lt_of_coe_top_le_withTop le_rfl k) z).hasDerivAt
  have chain (k : ℕ) (w b y : ℝ) : HasDerivAt
      (fun z => iteratedDeriv k σ (w*z+b)) (iteratedDeriv (k+1) σ (w*y+b)*w) y := by
    simpa [Function.comp_def] using (ds k (w*y+b)).comp y
      (((hasDerivAt_id y).const_mul w).add_const b)
  have xx {N : ℕ} (q : PIdx N → ℝ) (x : ℝ) : netUxx σ q x =
      (1/Real.sqrt N) * ∑ j, q (idxW1 j) * (iteratedDeriv 2 σ (q (idxW0 j)*x+q (idxB0 j))*q (idxW0 j))*q (idxW0 j) := by
    have d1 : deriv (fun y => netU σ q y) = fun y =>
        (1/Real.sqrt N) * ∑ j, q (idxW1 j) * (iteratedDeriv 1 σ (q (idxW0 j)*y+q (idxB0 j))*q (idxW0 j)) := by
      funext y
      simpa [netU] using (((HasDerivAt.fun_sum (u := Finset.univ) (fun j _ =>
        (chain 0 (q (idxW0 j)) (q (idxB0 j)) y).const_mul (q (idxW1 j)))).const_mul
          (1/Real.sqrt N)).add_const (q idxB1)).deriv
    rw [netUxx, d1]
    convert ((HasDerivAt.fun_sum (u := Finset.univ) (fun j _ =>
      (((chain 1 (q (idxW0 j)) (q (idxB0 j)) x).mul_const (q (idxW0 j))).const_mul
        (q (idxW1 j))))).const_mul (1/Real.sqrt N)).deriv using 1 <;>
      simp only [mul_assoc]
  let du (x w v b : ℝ) : Fin 3 → ℝ := ![v * deriv σ (w*x+b)*x, σ (w*x+b), v * deriv σ (w*x+b)]
  let dr (x w v b : ℝ) : Fin 3 → ℝ := ![v*(2*w*iteratedDeriv 2 σ (w*x+b)+w^2*iteratedDeriv 3 σ (w*x+b)*x),
    w^2*iteratedDeriv 2 σ (w*x+b), v*w^2*iteratedDeriv 3 σ (w*x+b)]
  have mixed (x y w v b : ℝ) : (∑ i, du x w v b i * dr y w v b i) =
      v^2*w^2*deriv σ (w*x+b)*iteratedDeriv 3 σ (w*y+b)*(x*y) +
      2*v^2*w*deriv σ (w*x+b)*iteratedDeriv 2 σ (w*y+b)*x +
      w^2*σ (w*x+b)*iteratedDeriv 2 σ (w*y+b) +
      v^2*w^2*deriv σ (w*x+b)*iteratedDeriv 3 σ (w*y+b) := by
    simp [Fin.sum_univ_succ, du, dr]
    ring
  have chebyshev_limit (X : (N : ℕ) → (PIdx N → ℝ) → ℝ) (m V ε : ℝ) (hε : 0 < ε)
      (hL : ∀ᶠ N in atTop, MemLp (X N) 2 (initMeasure N))
      (hmean : ∀ᶠ N in atTop, ∫ q, X N q ∂(initMeasure N) = m)
      (hvar : ∀ᶠ N in atTop, variance (X N) (initMeasure N) ≤ V / N) :
      Tendsto (fun N => initMeasure N {q | ε ≤ |X N q-m|}) atTop (𝓝 0) := by
    have hr : Tendsto (fun N : ℕ => V / N / ε^2) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
        Tendsto (fun N : ℕ => V / N) atTop (𝓝 0)).div_const (ε^2)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (show Tendsto (fun N : ℕ => ENNReal.ofReal (V / N / ε^2)) atTop (𝓝 0) by
        simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp hr)
      (Filter.Eventually.of_forall (fun _ => bot_le))
    filter_upwards [hL,hmean,hvar] with N hN hm hv
    letI : IsProbabilityMeasure (initMeasure N) := by unfold initMeasure; infer_instance
    rw [← hm]
    exact (meas_ge_le_variance_div_sq hN hε).trans
      (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hv (sq_nonneg _)))
  have hidden {N} (q : PIdx N → ℝ) (x : ℝ) (k : Fin N) (r : Fin 3) :
      pd (fun z => netU σ z x) q (.inl (r,k)) =
        (1/Real.sqrt N)*du x (q (idxW0 k)) (q (idxW1 k)) (q (idxB0 k)) r ∧
      pd (fun z => netUxx σ z x) q (.inl (r,k)) =
        (1/Real.sqrt N)*dr x (q (idxW0 k)) (q (idxW1 k)) (q (idxB0 k)) r := by
    have coord (p j : PIdx N) : HasDerivAt (fun s => Function.update q p s j)
        (if j = p then 1 else 0) (q p) := by
      by_cases h : j = p
      · subst j
        simpa using hasDerivAt_id' (q p)
      · simpa [Function.update_of_ne h, h] using hasDerivAt_const (q p) (q j)
    have form (p : PIdx N) := fun (j : Fin N) =>
      (coord p (idxW1 j)).mul ((ds 0 _).comp (q p)
        (((coord p (idxW0 j)).mul_const x).add (coord p (idxB0 j))))
    have form2 (p : PIdx N) := fun (j : Fin N) =>
      (((coord p (idxW1 j)).mul (((ds 2 _).comp (q p)
        (((coord p (idxW0 j)).mul_const x).add (coord p (idxB0 j)))).mul
        (coord p (idxW0 j)))).mul (coord p (idxW0 j)))
    have D (p : PIdx N) := (((HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => form p j)).const_mul
      (1/Real.sqrt N)).add (coord p idxB1)).deriv
    have E (p : PIdx N) := ((HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => form2 p j)).const_mul
      (1/Real.sqrt N)).deriv
    constructor
    · unfold pd netU
      apply (D (.inl (r,k))).trans
      rw [Finset.sum_eq_single k]
      · fin_cases r <;> simp [du,idxW0,idxW1,idxB0,idxB1] <;> ring_nf <;> simp
      · intro j _ hj
        fin_cases r <;> simp [idxW0,idxW1,idxB0,hj,Ne.symm hj]
      · simp
    · unfold pd
      simp_rw [xx]
      apply (E (.inl (r,k))).trans
      rw [Finset.sum_eq_single k]
      · fin_cases r <;> simp [dr,idxW0,idxW1,idxB0,idxB1] <;> ring_nf <;> simp
      · intro j _ hj
        fin_cases r <;> simp [idxW0,idxW1,idxB0,hj,Ne.symm hj]
      · simp
  have neurons (N : ℕ) (k : Fin N) :
      (initMeasure N).map (fun q r => q (.inl (r,k))) =
        Measure.pi (fun _ : Fin 3 => gaussianReal 0 1) := by
    let μ : PIdx N → Measure ℝ := fun _ => gaussianReal 0 1
    have hi : iIndepFun (fun p : PIdx N => fun q : PIdx N → ℝ => q p) (initMeasure N) :=
      iIndepFun_pi (μ := μ) (X := fun _ => id) (fun _ => aemeasurable_id)
    have inj : Function.Injective (fun r : Fin 3 => (Sum.inl (r,k) : PIdx N)) := by
      intro i j h
      simpa using h
    have hh := hi.precomp inj
    exact (hh.map_fun_eq_pi_map (fun r => (measurable_pi_apply _).aemeasurable)).trans
      (congrArg Measure.pi (funext fun r => (measurePreserving_eval μ (.inl (r,k))).map_eq))
  let ν := Measure.pi (fun _ : Fin 3 => gaussianReal 0 1)
  let triple {N} (k : Fin N) (q : PIdx N → ℝ) := fun r : Fin 3 => q (.inl (r,k))
  have law {N} (k : Fin N) : MeasurePreserving (triple k) (initMeasure N) ν :=
    ⟨measurable_pi_lambda _ (fun _ => measurable_pi_apply _), neurons _ _⟩
  have pairwise {N} (k l : Fin N) (hkl : k ≠ l) :
      IndepFun (triple k) (triple l) (initMeasure N) := by
    let μ : PIdx N → Measure ℝ := fun _ => gaussianReal 0 1
    have hi : iIndepFun (fun p : PIdx N => fun q : PIdx N → ℝ => q p) (initMeasure N) :=
      iIndepFun_pi (μ := μ) (X := fun _ => id) (fun _ => aemeasurable_id)
    let S (k : Fin N) := Finset.univ.image (fun r : Fin 3 => (Sum.inl (r,k) : PIdx N))
    have mem (k : Fin N) (r : Fin 3) : (Sum.inl (r,k) : PIdx N) ∈ S k :=
      Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩
    have disj : Disjoint (S k) (S l) := by
      apply Finset.disjoint_left.mpr
      intro p hp hq
      rcases Finset.mem_image.mp hp with ⟨r,_,rfl⟩
      rcases Finset.mem_image.mp hq with ⟨s,_,heq⟩
      exact hkl (congrArg Prod.snd (Sum.inl.inj heq)).symm
    let proj (j : Fin N) (v : (S j) → ℝ) : Fin 3 → ℝ := fun r => v ⟨.inl (r,j),mem j r⟩
    have hm (j) : Measurable (proj j) := measurable_pi_lambda _ fun _ => measurable_pi_apply _
    exact (hi.indepFun_finset (S k) (S l) disj (fun p => measurable_pi_apply p)).comp (hm k) (hm l)
  have weak_law (φ : (Fin 3 → ℝ) → ℝ) (hm : Measurable φ) (hφ : MemLp φ 2 ν)
      (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun N : ℕ => initMeasure N {q | ε ≤
        |(1/(N:ℝ))*∑ k : Fin N, φ (triple k q) - ∫ u, φ u ∂ν|}) atTop (𝓝 0) := by
    let X (N : ℕ) (k : Fin N) := φ ∘ triple k
    have hx (N) (k : Fin N) : MemLp (X N k) 2 (initMeasure N) := hφ.comp_measurePreserving (law k)
    have sumLp (N) : MemLp (∑ k, X N k) 2 (initMeasure N) :=
      memLp_finsetSum' _ (fun k _ => hx N k)
    apply chebyshev_limit _ _ (variance φ ν) ε hε
    · exact Filter.Eventually.of_forall fun N => by
        simpa [X, Function.comp_def,Finset.sum_apply] using (sumLp N).const_mul (1/(N:ℝ))
    · filter_upwards [eventually_gt_atTop 0] with N hN
      letI : IsProbabilityMeasure (initMeasure N) := by unfold initMeasure; infer_instance
      rw [integral_const_mul]
      change (1/(N:ℝ)) * (∫ q, ∑ k, X N k q ∂(initMeasure N)) = _
      rw [integral_finsetSum Finset.univ (fun k _ => (hx N k).integrable (by norm_num))]
      have int (k : Fin N) : ∫ q, φ (triple k q) ∂(initMeasure N) = ∫ u, φ u ∂ν :=
        by
          rw [← (law k).map_eq]
          exact (integral_map (law k).measurable.aemeasurable hm.aestronglyMeasurable).symm
      simp [X,Function.comp_def,int,hN.ne',mul_assoc]
    · filter_upwards [eventually_gt_atTop 0] with N hN
      letI : IsProbabilityMeasure (initMeasure N) := by unfold initMeasure; infer_instance
      have ind : Set.Pairwise (↑(Finset.univ : Finset (Fin N))) (fun k l => IndepFun (X N k) (X N l) (initMeasure N)) :=
        fun k _ l _ h => (pairwise k l h).comp hm hm
      have hv := IndepFun.variance_sum (fun k _ => hx N k) ind
      have vk (k : Fin N) : variance (X N k) (initMeasure N) = variance φ ν :=
        (law k).variance_fun_comp hm.aemeasurable
      rw [variance_const_mul]
      simp only [Finset.sum_apply, X, Function.comp_def] at hv
      simp only [X, Function.comp_def] at vk
      simp_rw [show (fun q => ∑ k : Fin N, φ (triple k q)) = ∑ k : Fin N, X N k by ext; simp [X, Function.comp_def], 
        IndepFun.variance_sum (fun k _ => hx N k) ind, show ∀ k, variance (X N k) (initMeasure N) = variance φ ν from vk]
      simp
      field_simp <;> rfl
  let I := Fin Nb ⊕ Fin Nr
  let Y {N} (i : I) : (PIdx N → ℝ) → ℝ := Sum.elim (modelU σ xb) (modelR σ xr) i
  let bias₁ : I → ℝ := Sum.elim (fun _ => 1) (fun _ => 0)
  let feature (i : I) (z : Fin 3 → ℝ) : Fin 3 → ℝ :=
    Sum.elim (fun a => du (xb a) (z 0) (z 1) (z 2)) (fun j => dr (xr j) (z 0) (z 1) (z 2)) i
  let product (i j : I) (z : Fin 3 → ℝ) := ∑ r, feature i z r * feature j z r
  have parts {N} (q : PIdx N → ℝ) (i : I) (r : Fin 3) (k : Fin N) :
      pd (Y i) q (.inl (r,k)) = (1/Real.sqrt N)*feature i (triple k q) r := by
    cases i with
    | inl i => exact (hidden q (xb i) k r).1
    | inr j => exact (hidden q (xr j) k r).2
  have bp {N} (q : PIdx N → ℝ) (i : I) : pd (Y i) q idxB1 = bias₁ i := by
    cases i with
    | inl i =>
      change pd (fun z => netU σ z (xb i)) q idxB1 = 1
      unfold pd netU
      simp [idxB1,idxB0,idxW0,idxW1,Function.update]
    | inr j =>
      change pd (fun z => netUxx σ z (xr j)) q idxB1 = 0
      unfold pd
      simp_rw [xx]
      simp [idxB1,idxB0,idxW0,idxW1,Function.update]
  have entry {N} (q : PIdx N → ℝ) (i j : I) : modelNTK σ xb xr q i j =
      (1/(N:ℝ))*∑ k, product i j (triple k q) + bias₁ i*bias₁ j := by
    have e : modelNTK σ xb xr q i j = ∑ p, pd (Y i) q p * pd (Y j) q p := by
      cases i <;> cases j <;> rfl
    rw [e,Fintype.sum_sum_type,Fintype.sum_prod_type]
    simp only [Fintype.sum_unique]
    change (∑ r : Fin 3, ∑ k : Fin N, pd (Y i) q (.inl (r,k)) * pd (Y j) q (.inl (r,k))) +
      pd (Y i) q idxB1 * pd (Y j) q idxB1 = _
    simp_rw [parts,bp]
    congr 1
    rw [Finset.sum_comm,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    dsimp [product]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    have scale : (1/Real.sqrt N)^2 = 1/(N:ℝ) := by rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _),one_pow]
    rw [← scale]
    ring
  intro i j ε hε
  suffices hm : MemLp (product i j) 2 ν ∧
      (∫ z, product i j z ∂ν) + bias₁ i*bias₁ j = limitNTK σ xb xr i j by
    have hd (k) := hs.continuous_iteratedDeriv k (ENat.natCast_lt_of_coe_top_le_withTop le_rfl k).le
    have c (i r) : Continuous (fun z => feature i z r) := by
      cases i <;> fin_cases r <;> simp [feature, du, dr] <;> fun_prop (disch := first | exact hd _ | simpa using hd 1)
    have cm : Continuous (product i j) := continuous_finset_sum _ (fun r _ => (c i r).mul (c j r))
    simpa only [entry, ← hm.2, add_sub_add_right_eq_sub] using weak_law _ cm.measurable hm.1 ε hε
  let AllMom (f : (Fin 3 → ℝ) → ℝ) := ∀ n : ℕ, MemLp f (n : ENNReal) ν
  have coordM (r : Fin 3) : AllMom (fun z => z r) := fun n =>
    (memLp_id_gaussianReal' _ (by simp)).comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin 3 => gaussianReal 0 1) r)
  have constM (c : ℝ) : AllMom (fun _ => c) := fun _ => memLp_const _
  have addM {f g} (hf : AllMom f) (hg : AllMom g) : AllMom (fun z => f z+g z) :=
    fun n => (hf n).add (hg n)
  have mulM {f g} (hf : AllMom f) (hg : AllMom g) : AllMom (fun z => f z*g z) := by
    intro n
    letI : ENNReal.HolderTriple ((2*n:ℕ):ENNReal) ((2*n:ℕ):ENNReal) (n:ENNReal) := by
      constructor
      rw [Nat.cast_mul, Nat.cast_ofNat, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by simp)),
        ← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
    exact (hg (2*n)).mul' (hf (2*n))
  have powM {f} (hf : AllMom f) (m : ℕ) : AllMom (fun z => f z ^ m) := by
    induction m with
    | zero => simpa using constM 1
    | succ m ih => simpa only [pow_succ] using mulM ih hf
  obtain ⟨A,m,hA⟩ := hgrowth
  have actM (k : ℕ) (hk : k ≤ 3) (x : ℝ) :
      AllMom (fun z => iteratedDeriv k σ (z 0*x+z 2)) := by
    let a := fun z : Fin 3 → ℝ => z 0*x+z 2
    have ma : AllMom a := addM (mulM (coordM 0) (constM x)) (coordM 2)
    have aa : AllMom (fun z => |a z|) := fun n => (ma n).norm
    have env := mulM (constM A) (addM (constM 1) (powM aa m))
    have hk' := hs.continuous_iteratedDeriv k (ENat.natCast_lt_of_coe_top_le_withTop le_rfl k).le
    intro n
    apply (env n).mono' (by apply Continuous.aestronglyMeasurable; fun_prop)
    exact Filter.Eventually.of_forall (fun z => hA _ hk _)
  have act0 (x : ℝ) : AllMom (fun z => σ (z 0*x+z 2)) := by simpa using actM 0 (by decide) x
  have act1 (x : ℝ) : AllMom (fun z => deriv σ (z 0*x+z 2)) := by simpa using actM 1 (by decide) x
  have featM (i : I) (r : Fin 3) : AllMom (fun z => feature i z r) := by
    cases i <;> fin_cases r <;> simp [feature, du, dr]
    all_goals repeat first
      | apply act0 | apply act1 | apply actM _ (by decide)
      | apply coordM | apply constM | apply mulM | apply addM | apply powM
  have prodM (i j : I) : AllMom (product i j) := fun n =>
    memLp_finsetSum _ (fun r _ => mulM (featM i r) (featM j r) n)
  refine ⟨prodM i j 2, ?_⟩
  let π : (Fin 3 → ℝ) → ℝ × ℝ := fun z => (z 0,z 2)
  let G := gaussianReal 0 1
  have indep : iIndepFun (fun r : Fin 3 => fun z : Fin 3 → ℝ => z r) ν :=
    iIndepFun_pi (μ := fun _ : Fin 3 => G) (X := fun _ => id) (fun _ => aemeasurable_id)
  have marg (r : Fin 3) : ν.map (fun z => z r) = G :=
    (measurePreserving_eval (fun _ : Fin 3 => G) r).map_eq
  have pairLaw : ν.map π = G.prod G := by
    have h := (indep.indepFun (show (0 : Fin 3) ≠ 2 by decide)).map_prod_eq_prod_map_map
      (measurable_pi_apply _).aemeasurable (measurable_pi_apply _).aemeasurable
    simpa only [marg] using h
  have pmeas : Measurable π := (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  have plain (h : ℝ → ℝ → ℝ) (hc : Continuous (Function.uncurry h)) :
      (∫ z : Fin 3 → ℝ, h (z 0) (z 2) ∂ν) = gaussE h := by
    unfold gaussE
    change _ = ∫ z, Function.uncurry h z ∂(G.prod G)
    rw [← pairLaw, integral_map pmeas.aemeasurable hc.aestronglyMeasurable]
    rfl
  have second : (∫ z : Fin 3 → ℝ, z 1^2 ∂ν) = 1 := by
    have hh := variance_fun_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral measurable_id'.aemeasurable] at hh
    have h : (∫ y : ℝ, y^2 ∂G) = 1 := by simpa [G, integral_id_gaussianReal] using hh
    rw [← h, ← marg 1, integral_map (measurable_pi_apply _).aemeasurable (by fun_prop)]
  have weight (h : ℝ → ℝ → ℝ) (hc : Continuous (Function.uncurry h)) :
      (∫ z : Fin 3 → ℝ, z 1^2 * h (z 0) (z 2) ∂ν) = gaussE h := by
    have H := indep.indepFun_prodMk (fun r => measurable_pi_apply r) 0 2 1 (by decide) (by decide)
    have HI := H.symm.comp (show Measurable (fun x : ℝ => x^2) by fun_prop) hc.measurable
    have hv : AEStronglyMeasurable (fun z : Fin 3 → ℝ => z 1^2) ν :=
      ((measurable_pi_apply _).pow_const _).aestronglyMeasurable
    have hw := (hc.measurable.comp pmeas).aestronglyMeasurable (μ := ν)
    have H' := HI.integral_mul_eq_mul_integral hv hw
    change (∫ z : Fin 3 → ℝ, z 1 ^ 2*h (z 0) (z 2) ∂ν) =
      (∫ z : Fin 3 → ℝ, z 1^2 ∂ν)*(∫ z : Fin 3 → ℝ, h (z 0) (z 2) ∂ν) at H'
    rw [H',second,one_mul,plain h hc]
  have hd0 : Continuous σ := hs.continuous
  have hdc (k) := hs.continuous_iteratedDeriv k (ENat.natCast_lt_of_coe_top_le_withTop le_rfl k).le
  have hd1 : Continuous (deriv σ) := by simpa using hdc 1
  have hd2 := hdc 2
  have hd3 := hdc 3
  let Moment (f : (Fin 3 → ℝ) → ℝ) (v : ℝ) := Integrable f ν ∧ (∫ z, f z ∂ν) = v
  have plus {f g a b} (hf : Moment f a) (hg : Moment g b) : Moment (fun z => f z+g z) (a+b) :=
    ⟨hf.1.add hg.1, (integral_add hf.1 hg.1).trans (congrArg₂ (·+·) hf.2 hg.2)⟩
  let integrand (e : ℕ) (k l : Fin 4) (x y w b : ℝ) :=
    w^e * iteratedDeriv k σ (w*x+b) * iteratedDeriv l σ (w*y+b)
  let atom (v : Bool) (e : ℕ) (k l : Fin 4) (x y c : ℝ) (z : Fin 3 → ℝ) :=
    (if v then z 1^2 * integrand e k l x y (z 0) (z 2) else integrand e k l x y (z 0) (z 2)) * c
  have atomM (v e k l x y c) : Moment (atom v e k l x y c) (gaussE (integrand e k l x y) * c) := by
    have aw : AllMom (fun z => integrand e k l x y (z 0) (z 2)) :=
      mulM (mulM (powM (coordM 0) e) (actM k (by omega) x)) (actM l (by omega) y)
    have cm : Continuous (Function.uncurry (integrand e k l x y)) := by dsimp [integrand,Function.uncurry]; fun_prop
    constructor
    · suffices h : AllMom (atom v e k l x y c) from (h 1).integrable (by simp)
      cases v
      · exact mulM aw (constM c)
      · exact mulM (mulM (powM (coordM 1) 2) aw) (constM c)
    · cases v <;> simp only [atom,Bool.false_eq_true,if_false,if_true,ite_false,ite_true,↓reduceIte]
      · rw [integral_mul_const,plain _ cm]
      · rw [integral_mul_const,weight _ cm]
  have meanuu (a : Fin Nb) (b : Fin Nb) :
      (∫ z, product (.inl a) (.inl b) z ∂ν) + bias₁ (.inl a)*bias₁ (.inl b) =
        limitNTK σ xb xr (.inl a) (.inl b) := by
    let x := xb a
    let y := xb b
    have calcM := (plus (plus (atomM true 0 1 1 x y (x*y)) (atomM false 0 0 0 x y (1))) (atomM true 0 1 1 x y (1)))
    have eq (z) : product (.inl a) (.inl b) z = atom true 0 1 1 x y (x*y) z + atom false 0 0 0 x y (1) z + atom true 0 1 1 x y (1) z := by
      simp [product,feature,du,dr,Fin.sum_univ_succ,atom,integrand,x,y]
      ring
    simp_rw [eq]
    rw [calcM.2]
    simp [bias₁,limitNTK,thetaUU,sigmaDot1,integrand,x,y] <;> ring
  have meanur (a : Fin Nb) (b : Fin Nr) :
      (∫ z, product (.inl a) (.inr b) z ∂ν) + bias₁ (.inl a)*bias₁ (.inr b) =
        limitNTK σ xb xr (.inl a) (.inr b) := by
    let x := xb a
    let y := xr b
    have calcM := (plus (plus (plus (atomM true 2 1 3 x y (x*y)) (atomM true 1 1 2 x y (2*x))) (atomM false 2 0 2 x y (1))) (atomM true 2 1 3 x y (1)))
    have eq (z) : product (.inl a) (.inr b) z = atom true 2 1 3 x y (x*y) z + atom true 1 1 2 x y (2*x) z + atom false 2 0 2 x y (1) z + atom true 2 1 3 x y (1) z := by
      simp [product,feature,du,dr,Fin.sum_univ_succ,atom,integrand,x,y]
      ring
    simp_rw [eq]
    rw [calcM.2]
    simp [bias₁,limitNTK,thetaUR,sigmaDot1,integrand,x,y]
    ring
  have meanrr (a : Fin Nr) (b : Fin Nr) :
      (∫ z, product (.inr a) (.inr b) z ∂ν) + bias₁ (.inr a)*bias₁ (.inr b) =
        limitNTK σ xb xr (.inr a) (.inr b) := by
    let x := xr a
    let y := xr b
    have calcM := (plus (plus (plus (plus (plus (atomM true 4 3 3 x y (x*y)) (atomM true 3 3 2 x y (2*x))) (atomM true 3 2 3 x y (2*y))) (atomM true 2 2 2 x y (4))) (atomM false 4 2 2 x y (1))) (atomM true 4 3 3 x y (1)))
    have eq (z) : product (.inr a) (.inr b) z = atom true 4 3 3 x y (x*y) z + atom true 3 3 2 x y (2*x) z + atom true 3 2 3 x y (2*y) z + atom true 2 2 2 x y (4) z + atom false 4 2 2 x y (1) z + atom true 4 3 3 x y (1) z := by
      simp [product,feature,du,dr,Fin.sum_univ_succ,atom,integrand,x,y]
      ring
    simp_rw [eq]
    rw [calcM.2]
    have swap : gaussE (fun w b₀ => w^3 * iteratedDeriv 2 σ (w*x+b₀) * iteratedDeriv 3 σ (w*y+b₀)) =
        gaussE (fun w b₀ => w^3 * iteratedDeriv 3 σ (w*y+b₀) * iteratedDeriv 2 σ (w*x+b₀)) := by
      congr 1; funext w b₀; ring
    simp [bias₁,limitNTK,thetaRR,integrand,x,y] at swap ⊢
    rw [swap]
    ring
  cases i with
  | inl a =>
    cases j with
    | inl b => exact meanuu a b
    | inr b => exact meanur a b
  | inr a =>
    cases j with
    | inr b => exact meanrr a b
    | inl b =>
      have swap (z) : product (.inr a) (.inl b) z = product (.inl b) (.inr a) z := by
        simp [product,mul_comm]
      simp_rw [swap]
      simpa [bias₁,limitNTK] using meanur b a

end PINNNeuralTangent

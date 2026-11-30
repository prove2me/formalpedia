-- Prove2me | solution 1 for GoodViewsNotEnough.pooled_ep_expectation
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-29T00:35:51.950305+00:00
-- url     : https://prove2.me/submissions/86f4aba0-e759-44f7-bb02-b1999434de26

import Mathlib
import Definitions.hex_ae.hex_66.Def_GoodViewsNotEnough_Basic

open MeasureTheory Complex

namespace GoodViewsNotEnough

namespace AetherPooled
open scoped Classical

private theorem phase (z : ℝ) : ‖Complex.exp ((z : ℂ)*I)‖ = 1 := Complex.norm_exp_ofReal_mul_I z

private theorem mass : ∑ s, hdSceneProb s = 1 := by
  as_aux_lemma =>
    have eqn (s : Fin 513) : hdSceneProb s = (1/1022 : ℝ) +
        (if s = 0 then 1/4-1/1022 else 0) + (if s = 1 then 1/4-1/1022 else 0) := by
      unfold hdSceneProb
      split_ifs <;> first | (exfalso; omega) | norm_num
    simp [eqn, Finset.sum_add_distrib] <;> norm_num

private theorem cube : (∑ _ : Fin 512 → Bool, (cubeProb : ℂ)) = 1 := by
  as_aux_lemma =>
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
    simp only [cubeProb, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_ofNat]
    exact mul_inv_cancel₀ (pow_ne_zero _ (by norm_num))

private theorem productLaw {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α]
    (p : α → ℂ) (f : ι → α → ℂ) :
    (∑ x : ι → α, (∏ i, p (x i)) * ∏ i, f i (x i)) =
      ∏ i, ∑ a, p a * f i a := by
  as_aux_lemma =>
    simp_rw [← Finset.prod_mul_distrib]
    exact (Fintype.prod_sum (fun i a => p a * f i a)).symm

private theorem pairLaw {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] (p : α → ℂ)
    (hp : ∑ a, p a = 1) (i k : ι) (f g : α → ℂ) :
    (∑ x : ι → α, (∏ j, p (x j)) * (f (x i) * g (x k))) =
      if i = k then ∑ a, p a * (f a * g a)
      else (∑ a, p a * f a) * ∑ a, p a * g a := by
  as_aux_lemma =>
    let F (j : ι) (a : α) := (if j = i then f a else 1) * (if j = k then g a else 1)
    have fac (x : ι → α) : ∏ j, F j (x j) = f (x i) * g (x k) := by
      simp only [F, Finset.prod_mul_distrib, Fintype.prod_ite_eq']
    simp_rw [← fac]
    rw [productLaw]
    by_cases e : i = k
    · subst k
      simp only [if_true]
      have term (j : ι) : (∑ a, p a * F j a) =
          if j = i then ∑ a, p a * (f a * g a) else 1 := by
        by_cases hj : j = i <;> simp [F, hj, hp]
      simp [term]
    · rw [if_neg e]
      have term (j : ι) : (∑ a, p a * F j a) =
          (if j = i then ∑ a, p a * f a else 1) *
          (if j = k then ∑ a, p a * g a else 1) := by
        by_cases hj : j = i
        · subst j
          simp [F, e]
        · by_cases hk : j = k <;> simp [F, hj, hk, hp, Ne.symm e]
      simp only [term, Finset.prod_mul_distrib, Fintype.prod_ite_eq']

private noncomputable def rowP (e : Fin 513 × (Fin 8 → Fin 512 → Bool)) : ℂ :=
  (hdSceneProb e.1 : ℂ) * (cubeProb : ℂ)^8

private theorem sceneC : (∑ s, (hdSceneProb s : ℂ)) = 1 := by exact_mod_cast mass

private theorem rowMean (F : Fin 513 → (Fin 8 → Fin 512 → Bool) → ℂ) :
    (∑ e, rowP e * F e.1 e.2) =
      ∑ s, (hdSceneProb s : ℂ) * ∑ u, (∏ _v : Fin 8, (cubeProb : ℂ)) * F s u := by
  rw [Fintype.sum_prod_type]
  simp [rowP, Finset.mul_sum, mul_assoc]

private theorem multiMass : (∑ u : Fin 8 → Fin 512 → Bool, ∏ v, (fun _ : Fin 512 → Bool => (cubeProb : ℂ)) (u v)) = 1 := by
  rw [← Fintype.prod_sum (fun (_ : Fin 8) (_ : Fin 512 → Bool) => (cubeProb : ℂ))]
  simp only [cube, Finset.prod_const_one]

private theorem rowMass : ∑ e, rowP e = 1 := by
  simpa only [mul_one, multiMass, sceneC] using rowMean (fun _ _ => 1)

private theorem rows (i k : Fin 256) (F G : (Fin 513 × (Fin 8 → Fin 512 → Bool)) → ℂ) :
    (∑ B : HDBatch, (batchProb B : ℂ) * (F (B i) * G (B k))) =
      if i = k then ∑ e, rowP e * (F e * G e)
      else (∑ e, rowP e * F e) * ∑ e, rowP e * G e := by
  simp only [batchProb, Complex.ofReal_prod, Complex.ofReal_mul, Complex.ofReal_pow]
  exact pairLaw rowP rowMass i k F G

private noncomputable def avg (f : (Fin 512 → Bool) → ℂ) := ∑ u, (cubeProb : ℂ) * f u

private noncomputable def avgS (f : Fin 513 → ℂ) := ∑ s, (hdSceneProb s : ℂ) * f s

private theorem within (v w : Fin 8) (f g : Fin 513 → (Fin 512 → Bool) → ℂ) :
    (∑ e, rowP e * (f e.1 (e.2 v) * g e.1 (e.2 w))) =
      avgS (fun s => if v = w then avg (fun u => f s u * g s u)
        else avg (f s) * avg (g s)) := by
  as_aux_lemma =>
    rw [rowMean (fun s u => f s (u v) * g s (u w))]
    apply Finset.sum_congr rfl
    intro s _
    apply congrArg (fun z : ℂ => (hdSceneProb s : ℂ) * z)
    exact pairLaw (fun _ : Fin 512 → Bool => (cubeProb : ℂ)) cube v w (f s) (g s)

private theorem single (v : Fin 8) (f : Fin 513 → (Fin 512 → Bool) → ℂ) :
    (∑ e, rowP e * f e.1 (e.2 v)) = avgS (fun s => avg (f s)) := by
  simpa only [mul_one, if_true] using within v v f (fun _ _ => 1)

private theorem batchPairs (i k : Fin 256) (v w : Fin 8) (f g : Fin 513 → (Fin 512 → Bool) → ℂ) :
    (∑ B : HDBatch, (batchProb B : ℂ) *
      (f (B i).1 ((B i).2 v) * g (B k).1 ((B k).2 w))) =
      if i = k then avgS (fun s => if v = w then avg (fun u => f s u * g s u)
        else avg (f s) * avg (g s))
      else avgS (fun s => avg (f s)) * avgS (fun s => avg (g s)) := by
  as_aux_lemma =>
    exact (rows i k (fun e => f e.1 (e.2 v)) (fun e => g e.1 (e.2 w))).trans
      (by simp only [within, single])

private noncomputable def batchAvg (F : HDBatch → ℂ) := ∑ B, (batchProb B : ℂ) * F B

private theorem sumAvg {α : Type} [Fintype α] (F : α → HDBatch → ℂ) :
    batchAvg (fun B => ∑ a, F a B) = ∑ a, batchAvg (F a) := by
  simp only [batchAvg, Finset.mul_sum]
  exact Finset.sum_comm

private noncomputable def total (f : Fin 513 → (Fin 512 → Bool) → ℂ) (B : HDBatch) :=
  ∑ i, ∑ v, f (B i).1 ((B i).2 v)

private theorem totalPair (f g : Fin 513 → (Fin 512 → Bool) → ℂ) :
    batchAvg (fun B => total f B * total g B) = 2048 *
      (avgS (fun s => avg (fun u => f s u * g s u)) +
       7 * avgS (fun s => avg (f s) * avg (g s)) +
       2040 * (avgS (fun s => avg (f s)) * avgS (fun s => avg (g s)))) := by
  as_aux_lemma =>
    let D := avgS (fun s => avg (fun u => f s u * g s u))
    let C := avgS (fun s => avg (f s) * avg (g s))
    let A := avgS (fun s => avg (f s)) * avgS (fun s => avg (g s))
    have point (i k : Fin 256) (v w : Fin 8) :
        batchAvg (fun B => f (B i).1 ((B i).2 v) * g (B k).1 ((B k).2 w)) =
          A + (if i = k then C-A else 0) +
            (if i = k then (if v = w then D-C else 0) else 0) := by
      unfold batchAvg
      rw [batchPairs]
      by_cases e : i = k <;> by_cases q : v = w <;> simp [e,q,D,C,A]
    have partners (i : Fin 256) (v : Fin 8) :
        (∑ k : Fin 256, ∑ w : Fin 8, (A + (if i = k then C-A else 0) +
          (if i = k then (if v = w then D-C else 0) else 0))) = D + 7*C + 2040*A := by
      have inner (k : Fin 256) : (∑ w : Fin 8, (A + (if i = k then C-A else 0) +
          (if i = k then (if v = w then D-C else 0) else 0))) =
            8*A + (if i = k then D+7*C-8*A else 0) := by
        by_cases e : i = k <;> simp [e, Finset.sum_add_distrib] <;> ring
      simp [inner, Finset.sum_add_distrib]
      ring
    simp only [total, Finset.sum_mul, Finset.mul_sum, sumAvg, point]
    simp_rw [@eq_comm (Fin 256), @eq_comm (Fin 8), partners]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, D, C, A]
    ring

private theorem avgOne : avg (fun _ => 1) = 1 := by simpa only [avg, mul_one] using cube

private theorem avgSOne : avgS (fun _ => 1) = 1 := by simpa only [avgS, mul_one] using sceneC

private theorem first (f : Fin 513 → (Fin 512 → Bool) → ℂ) :
    batchAvg (total f) = 2048 * avgS (fun s => avg (f s)) := by
  have marginal (i : Fin 256) (v : Fin 8) :
      batchAvg (fun B => f (B i).1 ((B i).2 v)) = avgS (fun s => avg (f s)) := by
    simpa only [mul_one, if_true, batchAvg] using batchPairs i i v v f (fun _ _ => 1)
  calc
    batchAvg (total f) = ∑ i : Fin 256, batchAvg (fun B => ∑ v : Fin 8, f (B i).1 ((B i).2 v)) :=
      sumAvg (fun (i : Fin 256) (B : HDBatch) => ∑ v : Fin 8, f (B i).1 ((B i).2 v))
    _ = ∑ i : Fin 256, ∑ v : Fin 8, batchAvg (fun B => f (B i).1 ((B i).2 v)) :=
      Finset.sum_congr rfl (fun i _ => sumAvg (fun (v : Fin 8) (B : HDBatch) => f (B i).1 ((B i).2 v)))
    _ = _ := by
      simp only [marginal, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

private theorem massB : batchAvg (fun _ => 1) = 1 := by
  simpa only [batchAvg, mul_one, if_true, avgOne, avgSOne] using
    batchPairs 0 0 0 0 (fun _ _ => 1) (fun _ _ => 1)

private theorem conjAvg {α : Type} [Fintype α] (p : α → ℝ) (f : α → ℂ) :
    (∑ a, (p a : ℂ) * starRingEnd ℂ (f a)) = starRingEnd ℂ (∑ a, (p a : ℂ) * f a) := by
  simp only [map_sum, map_mul, Complex.conj_ofReal]

private theorem pooledNodeMoment (h : Fin 513 → (Fin 512 → Bool) → Fin 512 → ℝ) : ∀ (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 512)) 1) (t c : ℝ),
      (∑ B : HDBatch, batchProb B * (2048 * ‖(1/2048 : ℂ) *
        (∑ i, ∑ v, Complex.exp ((t * dirProj θ (h (B i).1 ((B i).2 v)) : ℝ) * I)) - (c : ℂ)‖^2)) =
        2040 * ‖hdCF h θ t‖^2 + 7 * (∑ s, hdSceneProb s * ‖hdCondCF h s θ t‖^2) -
          4096 * c * (hdCF h θ t).re + 2048*c^2 + 1 := by
  classical
  intro θ t c
  let z s u := Complex.exp ((t * dirProj θ (h s u) : ℝ) * I)
  let zc s u := starRingEnd ℂ (z s u)
  have totc (B) : total zc B = starRingEnd ℂ (total z B) := by
    simp only [total, zc, map_sum]
  have ac (s) : avg (zc s) = starRingEnd ℂ (avg (z s)) := conjAvg _ _
  have az (s) : avg (z s) = hdCondCF h s θ t := rfl
  have mz : avgS (fun s => avg (z s)) = hdCF h θ t := by
    simp only [avgS, avg, hdCF, Complex.ofReal_mul, Finset.mul_sum, mul_assoc, z]
  have mc : avgS (fun s => avg (zc s)) = starRingEnd ℂ (hdCF h θ t) := by
    simp only [ac, ← mz]
    exact conjAvg _ _
  have zz (s u) : z s u * zc s u = 1 := by
    simp only [zc, Complex.mul_conj, Complex.normSq_eq_norm_sq, z, phase, one_pow, Complex.ofReal_one]
  have moment := totalPair z zc
  rw [mc, mz] at moment
  simp only [zz, avgOne, avgSOne, ac, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, az] at moment
  have lin := first z
  rw [mz] at lin
  have linc := first zc
  rw [mc] at linc
  let C := (c : ℂ)
  have algebra (x : ℂ) (c : ℝ) : ((2048 * ‖(1/2048 : ℂ)*x-(c : ℂ)‖^2 : ℝ) : ℂ) =
      (1/2048 : ℂ) * (x * starRingEnd ℂ x) - c*x - c*starRingEnd ℂ x + 2048*(c : ℂ)^2 := by
    rw [Complex.ofReal_mul, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    simp only [map_sub, map_mul, map_div₀, map_one, map_ofNat, Complex.conj_ofReal, Complex.ofReal_ofNat]
    ring
  have expand (B) : ((2048 * ‖(1/2048 : ℂ)*total z B-C‖^2 : ℝ) : ℂ) =
      (1/2048 : ℂ) * (total z B * total zc B) - C * total z B -
        C * total zc B + 2048*C^2 := by
    rw [totc]
    exact algebra _ _
  have distribute (p x y c : ℂ) : p*(1/2048*(x*y)-c*x-c*y+2048*c^2) =
      1/2048*(p*(x*y))-c*(p*x)-c*(p*y)+(2048*c^2)*(p*1) := by ring
  have combine :
      batchAvg (fun B => ((2048 * ‖(1/2048 : ℂ)*total z B-C‖^2 : ℝ) : ℂ)) =
      (1/2048 : ℂ) * batchAvg (fun B => total z B * total zc B) -
        C * batchAvg (total z) - C * batchAvg (total zc) + (2048*C^2)*batchAvg (fun _ => 1) := by
    simp only [expand, batchAvg, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro B _
    exact distribute _ _ _ _
  rw [moment, lin, linc, massB] at combine
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  trans batchAvg (fun B => ((2048 * ‖(1/2048 : ℂ)*total z B-C‖^2 : ℝ) : ℂ))
  · apply Finset.sum_congr rfl
    intro B _
    exact Complex.ofReal_mul _ _
  rw [combine]
  simp only [avgS, C, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul,
    Complex.ofReal_pow, Complex.ofReal_sum, Complex.ofReal_ofNat, Complex.ofReal_one]
  rw [Complex.re_eq_add_conj]
  ring

end AetherPooled
open AetherPooled

theorem _root_.solution (h : Fin 513 → (Fin 512 → Bool) → Fin 512 → ℝ) :
    pooledEP h = (2048 - 8) * pooledJ h + (8 - 1) * pooledJc h - 2 * 2048 * pooledX h +
      2048 * (∑ j, pooledWeight j * gaussCF (pooledNode j) ^ 2) + ∑ j, pooledWeight j := by
  classical
  have nodeMoment := pooledNodeMoment h
  let μ := (volume : Measure (EuclideanSpace ℝ (Fin 512))).toSphere
  letI : IsProbabilityMeasure sphereDir := by
    constructor
    change (μ Set.univ)⁻¹ * μ Set.univ = 1
    exact ENNReal.inv_mul_cancel (fun hz => volume.toSphere_ne_zero (Measure.measure_univ_eq_zero.mp hz))
      (measure_ne_top _ _)
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin 512)) 1
  let L (f : S → ℝ) := ∫ θ, f θ ∂sphereDir
  have integ {f : S → ℝ} (hf : Continuous f) : Integrable f sphereDir :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have sumL {α : Type} [Fintype α] (f : α → S → ℝ) (hf : ∀ a, Continuous (f a)) :
      L (fun θ => ∑ a, f a θ) = ∑ a, L (f a) := integral_finsetSum _ (fun i _ => integ (hf i))
  have mulL (c : ℝ) (f : S → ℝ) : L (fun θ => c * f θ) = c * L f := integral_const_mul _ _
  have projC (x) : Continuous (fun θ : S => dirProj θ x) := by
    apply continuous_finsetSum
    intro i _
    exact ((PiLp.continuous_apply 2 _ i).comp continuous_subtype_val).mul continuous_const
  let Y (j : Fin 17) (B : HDBatch) (θ : S) := 2048 * ‖(1/2048 : ℂ) *
      (∑ i, ∑ v, Complex.exp ((pooledNode j * dirProj θ (h (B i).1 ((B i).2 v)) : ℝ) * I)) -
      (gaussCF (pooledNode j) : ℂ)‖^2
  have yc (j B) : Continuous (Y j B) := by unfold Y; fun_prop
  have splitB (B) : dirAvgPooledStat h B = ∑ j, pooledWeight j * L (Y j B) := by
    as_aux_lemma =>
      unfold dirAvgPooledStat
      change L _ = _
      calc
        _ = L (fun θ => ∑ j, pooledWeight j * Y j B θ) := by
          apply congrArg L
          funext θ
          unfold pooledStat Y
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          exact mul_left_comm _ _ _
        _ = _ := by rw [sumL (fun j θ => pooledWeight j * Y j B θ) (fun j => continuous_const.mul (yc j B))]; simp_rw [mulL]
  have swap (j) : (∑ B, batchProb B * L (Y j B)) =
      L (fun θ => ∑ B, batchProb B * Y j B θ) := by
    rw [sumL (fun B θ => batchProb B * Y j B θ) (fun B => continuous_const.mul (yc j B))]
    simp_rw [mulL]
  let J (j : Fin 17) (θ : S) := ‖hdCF h θ (pooledNode j)‖^2
  let K (j : Fin 17) (s : Fin 513) (θ : S) := ‖hdCondCF h s θ (pooledNode j)‖^2
  let X (j : Fin 17) (θ : S) := (hdCF h θ (pooledNode j)).re
  have cfC (j) : Continuous (fun θ : S => hdCF h θ (pooledNode j)) := by unfold hdCF; fun_prop
  have cj (j) : Continuous (J j) := (cfC j).norm.pow _
  have ck (j s) : Continuous (K j s) := by unfold K hdCondCF; fun_prop
  have cx (j) : Continuous (X j) := Complex.continuous_re.comp (cfC j)
  have integrateNode (a b d e : ℝ) (f k x : S → ℝ)
      (hf : Continuous f) (hk : Continuous k) (hx : Continuous x) :
      L (fun θ => a*f θ+b*k θ-d*x θ+e+1) = a*L f+b*L k-d*L x+e+1 := by
    unfold L
    simp (disch := apply integ; fun_prop) only [integral_add, integral_sub, integral_const_mul,
      integral_const, probReal_univ, one_smul]
  have linNode (j) : (∑ B, batchProb B * L (Y j B)) =
      2040 * L (J j) + 7 * (∑ s, hdSceneProb s * L (K j s)) -
        (4096 * gaussCF (pooledNode j)) * L (X j) + 2048 * gaussCF (pooledNode j)^2 + 1 := by
    as_aux_lemma =>
      rw [swap]
      have pn (θ : S) : (∑ B, batchProb B * Y j B θ) =
          2040 * J j θ + 7 * (∑ s, hdSceneProb s * K j s θ) -
          (4096 * gaussCF (pooledNode j)) * X j θ + 2048 * gaussCF (pooledNode j)^2 + 1 :=
        nodeMoment θ _ _
      simp_rw [pn]
      let k (θ : S) := ∑ s, hdSceneProb s * K j s θ
      have hk : Continuous k := by
        apply continuous_finsetSum
        intro s _
        exact continuous_const.mul (ck j s)
      rw [integrateNode 2040 7 _ _ (J j) k (X j) (cj j) hk (cx j)]
      have ek : L k = ∑ s, hdSceneProb s * L (K j s) := by
        unfold k
        rw [sumL (fun s θ => hdSceneProb s * K j s θ) (fun s => continuous_const.mul (ck j s))]
        simp only [mulL]
      rw [ek]
  have quadrature (w a b c g : Fin 17 → ℝ) :
      (∑ j, w j * (2040*a j + 7*b j - 4096*g j*c j + 2048*g j^2 + 1)) =
        (2048-8)*(∑ j, w j*a j) + (8-1)*(∑ j, w j*b j) -
        2*2048*(∑ j, w j*g j*c j) + 2048*(∑ j, w j*g j^2) + ∑ j, w j := by
    as_aux_lemma =>
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
  have interchange {α β : Type} [Fintype α] [Fintype β] (p : α → ℝ) (w : β → ℝ) (f : β → α → ℝ) :
      (∑ b, p b * ∑ j, w j * f j b) = ∑ j, w j * ∑ b, p b * f j b := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => mul_left_comm _ _ _))
  unfold pooledEP
  calc
    _ = ∑ B, batchProb B * ∑ j, pooledWeight j * L (Y j B) :=
      Finset.sum_congr rfl (fun B _ => congrArg (fun r => batchProb B * r) (splitB B))
    _ = ∑ j, pooledWeight j * (∑ B, batchProb B * L (Y j B)) :=
      interchange batchProb pooledWeight (fun j B => L (Y j B))
    _ = ∑ j, pooledWeight j * (2040 * L (J j) + 7 * (∑ s, hdSceneProb s * L (K j s)) -
          (4096 * gaussCF (pooledNode j)) * L (X j) + 2048 * gaussCF (pooledNode j)^2 + 1) :=
      Finset.sum_congr rfl (fun j _ => congrArg (fun r => pooledWeight j * r) (linNode j))
    _ = _ := quadrature pooledWeight (fun j => L (J j))
        (fun j => ∑ s, hdSceneProb s * L (K j s)) (fun j => L (X j))
        (fun j => gaussCF (pooledNode j))

end GoodViewsNotEnough

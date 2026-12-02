-- Prove2me | solution 1 for ConstrSOSP.lemma_5_5
-- status  : ACCEPTED   (prove)
-- author  : @YhuiYin
-- created : 2026-12-01T14:31:35.041065+00:00
-- url     : https://prove2.me/submissions/747c39ac-c0fc-4bca-9d46-a02737853192

import Mathlib
import Definitions.hex_14.hex_7a.Def_ConstrSOSP_cellInterp
import Definitions.hex_e9.hex_da.Def_ConstrSOSP_fGrid
import Definitions.hex_a7.hex_e9.Def_OAILP_QF_BitStackRationals
import Definitions.hex_5c.hex_4e.Def_ConstrSOSP_gridColour
import Definitions.hex_06.hex_22.Def_ConstrSOSP_gridArrow
import Definitions.hex_57.hex_f5.Def_ConstrSOSP_cornerVal
import Definitions.hex_40.hex_5c.Def_ConstrSOSP_cornerGrad
import Definitions.hex_73.hex_76.Def_ConstrSOSP_gradVec
import Definitions.hex_cd.hex_db.Def_ConstrSOSP_hessMat
import Definitions.hex_f6.hex_d6.Def_ConstrSOSP_fsigma
import Definitions.hex_30.hex_74.Def_ConstrSOSP_Fnorm
import Definitions.hex_26.hex_72.Def_OAILP_QF_BitStackProcedures
import Theorems.hex_10.hex_71.Thm_CookPvsNP_stack_program_polytime
import Theorems.hex_87.hex_40.Thm_CookPvsNP_polynomial_absorb
import Theorems.hex_ca.hex_86.Thm_CookPvsNP_stack_program_correct
import Definitions.hex_19.hex_5a.Def_OAILP_QF_BitStackUnary
import Theorems.hex_97.hex_e6.Thm_CookPvsNP_tm_compose_poly_witness
import Definitions.hex_4d.hex_02.Def_OAILP_QF_BitStackDivision
import Definitions.hex_31.hex_f2.Def_ConstrSOSP_encCircuit
import Definitions.hex_ba.hex_60.Def_ConstrSOSP_Circuit_app
import Definitions.hex_4e.hex_d1.Def_ConstrSOSP_Circuit_WF
import Definitions.hex_ef.hex_69.Def_CardinalMatching_encRatMatrix
import Definitions.hex_7c.hex_6b.Def_CookPvsNP_defs
import Definitions.hex_72.hex_c8.Def_QAlgorithms_ClassicalRationalEncoding
import Definitions.hex_b8.hex_d0.Def_ConstrSOSP_gridN

section
namespace GridEdge
open ConstrSOSP
private abbrev E := Fin 2 → ℝ

noncomputable def patch (val : ℤ → ℤ → ℝ) (grad : ℤ → ℤ → Fin 2 → ℝ)
    (a b : ℤ) (p : Fin 2 → ℝ) : ℝ :=
  fsigma (-1 / 2) (fun i j => val (a + (i : ℕ)) (b + (j : ℕ)))
    (fun i j => grad (a + (i : ℕ)) (b + (j : ℕ)) 0)
    (fun i j => grad (a + (i : ℕ)) (b + (j : ℕ)) 1) (p 0 - a) (p 1 - b)

theorem patch_smooth (val : ℤ → ℤ → ℝ) (grad : ℤ → ℤ → Fin 2 → ℝ) (a b : ℤ) :
    ContDiff ℝ 2 (patch val grad a b) := by
  unfold patch fsigma
  simp only [Fin.sum_univ_two, if_true, Fin.isValue, one_ne_zero, if_false]
  fun_prop

private def match₂ (f g : E → ℝ) (p : E) : Prop :=
  f p = g p ∧ fderiv ℝ f p = fderiv ℝ g p ∧
    fderiv ℝ (fderiv ℝ f) p = fderiv ℝ (fderiv ℝ g) p

private theorem smooth_der {f : E → ℝ} (hf : ContDiff ℝ 2 f) :
    Differentiable ℝ (fderiv ℝ f) :=
  (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)

private theorem vanish {f n r : E → ℝ} (hf : ContDiff ℝ 2 f) (hn : ContDiff ℝ 2 n)
    (hr : ContDiff ℝ 2 r) (p : E) (hp : n p = 0) :
    match₂ (fun t => f t + n t ^ 3 * r t) f p := by
  let A := fun t => n t * n t
  let B := fun t => n t * r t
  have hA : ContDiff ℝ 2 A := hn.mul hn
  have hB : ContDiff ℝ 2 B := hn.mul hr
  have da := hA.differentiable (by norm_num)
  have db := hB.differentiable (by norm_num)
  have df := hf.differentiable (by norm_num)
  have ha : A p = 0 := by simp [A, hp]
  have hb : B p = 0 := by simp [B, hp]
  have had : fderiv ℝ A p = 0 := by
    have dn := hn.differentiable (by norm_num) p
    simp [A, fderiv_fun_mul dn dn, hp]
  have eqf : (fun t => f t + n t ^ 3 * r t) = fun t => f t + A t * B t := by
    funext t
    dsimp [A, B]
    ring
  rw [eqf]
  have eqd : fderiv ℝ (fun t => f t + A t * B t) = fun t =>
      fderiv ℝ f t + (A t • fderiv ℝ B t + B t • fderiv ℝ A t) := by
    funext t
    change fderiv ℝ (f + A * B) t = _
    rw [fderiv_add (df t) ((da t).mul (db t)), fderiv_mul (da t) (db t)]
  unfold match₂
  rw [eqd]
  refine ⟨by simp [ha], by simp [ha, hb], ?_⟩
  have dA := smooth_der hA
  have dB := smooth_der hB
  change fderiv ℝ (fderiv ℝ f + (A • fderiv ℝ B + B • fderiv ℝ A)) p = _
  rw [fderiv_add (smooth_der hf p) (((da p).smul (dB p)).add ((db p).smul (dA p))),
    fderiv_add ((da p).smul (dB p)) ((db p).smul (dA p)),
    fderiv_smul (da p) (dB p), fderiv_smul (db p) (dA p)]
  simp [ha, hb, had]

private noncomputable def tailH (u v g h s x : ℝ) : ℝ :=
  10*(v-u)-6*g-4*h-s + x*(-15*(v-u)+8*g+7*h+s/2) + x^2*(6*(v-u)-3*g-3*h)

private noncomputable def H (u v g h s x : ℝ) : ℝ :=
  u + g*x + s/2*x^2 + x^3*tailH u v g h s x

private theorem reverseH (u v g h s x : ℝ) :
    H u v g h s (x+1) = H v u (-h) (-g) s (-x) := by
  unfold H tailH
  ring

private theorem hermiteGlue (u v w g h k n : E → ℝ) (s : ℝ)
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (hw : ContDiff ℝ 2 w)
    (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h) (hk : ContDiff ℝ 2 k)
    (hn : ContDiff ℝ 2 n) (p : E) (hp : n p = 0) :
    match₂ (fun t => H (u t) (v t) (g t) (h t) s (n t+1))
      (fun t => H (v t) (w t) (h t) (k t) s (n t)) p := by
  let f := fun t => v t + h t*n t + s/2*n t^2
  have hf : ContDiff ℝ 2 f := by dsimp [f]; fun_prop
  let l := fun t => -tailH (v t) (u t) (-h t) (-g t) s (-n t)
  let r := fun t => tailH (v t) (w t) (h t) (k t) s (n t)
  have hl : ContDiff ℝ 2 l := by dsimp [l, tailH]; fun_prop
  have hr : ContDiff ℝ 2 r := by dsimp [r, tailH]; fun_prop
  have left : (fun t => H (u t) (v t) (g t) (h t) s (n t+1)) =
      fun t => f t + n t^3*l t := by
    funext t
    rw [reverseH]
    dsimp [H, f, l]
    ring
  rw [left]
  obtain ⟨a,b,c⟩ := vanish hf hn hl p hp
  obtain ⟨d,e,q⟩ := vanish hf hn hr p hp
  exact ⟨a.trans d.symm, b.trans e.symm, c.trans q.symm⟩

private noncomputable def basis (t : ℝ) := 6*t^5-15*t^4+10*t^3
private noncomputable def wl (t : ℝ) := t-6*t^3+8*t^4-3*t^5
private noncomputable def wr (t : ℝ) := -4*t^3+7*t^4-3*t^5
private noncomputable def quad (t : ℝ) := t^2*(1-t)^2

private theorem foldBasis (t : ℝ) : 6*t^5-15*t^4+10*t^3 = basis t := rfl
private theorem foldWl (t : ℝ) : t-6*t^3+8*t^4-3*t^5 = wl t := rfl
private theorem foldWr (t : ℝ) : -4*t^3+7*t^4-3*t^5 = wr t := rfl
private theorem foldQuad (t : ℝ) : t^2*(1-t)^2 = quad t := rfl

private theorem Hform (u v g h s x : ℝ) : H u v g h s x =
    u*(1-basis x)+v*basis x+g*wl x+h*wr x+s/2*quad x := by
  unfold H tailH basis wl wr quad
  ring

private theorem verticalForm (z ξ η : Fin 2 → Fin 2 → ℝ) (s x y : ℝ) :
    fsigma s z ξ η x y =
    H (H (z 0 0) (z 0 1) (η 0 0) (η 0 1) s y)
      (H (z 1 0) (z 1 1) (η 1 0) (η 1 1) s y)
      (H (ξ 0 0) (ξ 0 1) 0 0 0 y)
      (H (ξ 1 0) (ξ 1 1) 0 0 0 y) s x := by
  simp only [fsigma, Fin.sum_univ_two, Fin.isValue, if_true, one_ne_zero, if_false,
    foldBasis, foldWl, foldWr, foldQuad, Hform]
  ring

private theorem horizontalForm (z ξ η : Fin 2 → Fin 2 → ℝ) (s x y : ℝ) :
    fsigma s z ξ η x y =
    H (H (z 0 0) (z 1 0) (ξ 0 0) (ξ 1 0) s x)
      (H (z 0 1) (z 1 1) (ξ 0 1) (ξ 1 1) s x)
      (H (η 0 0) (η 1 0) 0 0 0 x)
      (H (η 0 1) (η 1 1) 0 0 0 x) s y := by
  simp only [fsigma, Fin.sum_univ_two, Fin.isValue, if_true, one_ne_zero, if_false,
    foldBasis, foldWl, foldWr, foldQuad, Hform]
  ring

private theorem Hsmooth (u v g h s : ℝ) (t : E → ℝ) (ht : ContDiff ℝ 2 t) :
    ContDiff ℝ 2 (fun p => H u v g h s (t p)) := by
  unfold H tailH
  fun_prop

theorem vertical (val : ℤ → ℤ → ℝ) (grad : ℤ → ℤ → Fin 2 → ℝ)
    (a b : ℤ) (p : Fin 2 → ℝ) (hp : p 0 = ((a+1 : ℤ) : ℝ)) :
    match₂ (patch val grad a b) (patch val grad (a+1) b) p := by
  let t := fun q : E => q 1 - (b : ℝ)
  let n := fun q : E => q 0 - ((a+1 : ℤ) : ℝ)
  let V := fun (i : ℤ) (q : E) =>
    H (val i b) (val i (b+1)) (grad i b 1) (grad i (b+1) 1) (-1/2) (t q)
  let G := fun (i : ℤ) (q : E) =>
    H (grad i b 0) (grad i (b+1) 0) 0 0 0 (t q)
  have ht : ContDiff ℝ 2 t := by dsimp [t]; fun_prop
  have hn : ContDiff ℝ 2 n := by dsimp [n]; fun_prop
  have hv (i) : ContDiff ℝ 2 (V i) := Hsmooth _ _ _ _ _ _ ht
  have hg (i) : ContDiff ℝ 2 (G i) := Hsmooth _ _ _ _ _ _ ht
  have form (i : ℤ) : patch val grad i b = fun q =>
      H (V i q) (V (i+1) q) (G i q) (G (i+1) q) (-1/2) (q 0 - i) := by
    funext q
    unfold patch
    rw [verticalForm]
    simp [V, G, t]
  rw [form, form]
  have d (q : E) : q 0 - (a : ℝ) = n q + 1 := by simp [n]; ring
  simp_rw [d]
  exact hermiteGlue _ _ _ _ _ _ n _ (hv _) (hv _) (hv _) (hg _) (hg _) (hg _) hn p
    (sub_eq_zero.mpr hp)

theorem horizontal (val : ℤ → ℤ → ℝ) (grad : ℤ → ℤ → Fin 2 → ℝ)
    (a b : ℤ) (p : Fin 2 → ℝ) (hp : p 1 = ((b+1 : ℤ) : ℝ)) :
    match₂ (patch val grad a b) (patch val grad a (b+1)) p := by
  let t := fun q : E => q 0 - (a : ℝ)
  let n := fun q : E => q 1 - ((b+1 : ℤ) : ℝ)
  let V := fun (j : ℤ) (q : E) =>
    H (val a j) (val (a+1) j) (grad a j 0) (grad (a+1) j 0) (-1/2) (t q)
  let G := fun (j : ℤ) (q : E) =>
    H (grad a j 1) (grad (a+1) j 1) 0 0 0 (t q)
  have ht : ContDiff ℝ 2 t := by dsimp [t]; fun_prop
  have hn : ContDiff ℝ 2 n := by dsimp [n]; fun_prop
  have hv (i) : ContDiff ℝ 2 (V i) := Hsmooth _ _ _ _ _ _ ht
  have hg (i) : ContDiff ℝ 2 (G i) := Hsmooth _ _ _ _ _ _ ht
  have form (j : ℤ) : patch val grad a j = fun q =>
      H (V j q) (V (j+1) q) (G j q) (G (j+1) q) (-1/2) (q 1 - j) := by
    funext q
    unfold patch
    rw [horizontalForm]
    simp [V, G, t]
  rw [form, form]
  have d (q : E) : q 1 - (b : ℝ) = n q + 1 := by simp [n]; ring
  simp_rw [d]
  exact hermiteGlue _ _ _ _ _ _ n _ (hv _) (hv _) (hv _) (hg _) (hg _) (hg _) hn p
    (sub_eq_zero.mpr hp)

end GridEdge
end

section
namespace ConstrSOSP
open Filter
open scoped Topology

section

variable {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem grid_hasFDerivAt_of_pieces (tag : E → ι) (patch : ι → E → F)
    (x : E) (I : Finset ι) (D : E →L[ℝ] F) (hloc : ∀ᶠ y in 𝓝 x, tag y ∈ I)
    (hval : ∀ i ∈ I, patch i x = patch (tag x) x)
    (hd : ∀ i ∈ I, HasFDerivAt (patch i) D x) :
    HasFDerivAt (fun y => patch (tag y) y) D x := by
  apply HasFDerivAt.of_isLittleO
  apply Asymptotics.isLittleO_iff.mpr
  intro c hc
  have hb : ∀ᶠ y in 𝓝 x, ∀ i ∈ I,
      ‖patch i y - patch i x - D (y - x)‖ ≤ c * ‖y - x‖ :=
    (eventually_all_finset I).2 fun i hi => Asymptotics.isLittleO_iff.mp (hd i hi).isLittleO hc
  filter_upwards [hloc, hb] with y hy hy'
  simpa only [hval (tag y) hy] using hy' (tag y) hy

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
private theorem grid_continuousAt_of_pieces (tag : E → ι) (patch : ι → E → F)
    (x : E) (I : Finset ι) (hloc : ∀ᶠ y in 𝓝 x, tag y ∈ I)
    (hval : ∀ i ∈ I, patch i x = patch (tag x) x)
    (hcont : ∀ i ∈ I, ContinuousAt (patch i) x) :
    ContinuousAt (fun y => patch (tag y) y) x := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hb : ∀ᶠ y in 𝓝 x, ∀ i ∈ I, dist (patch i y) (patch i x) < ε :=
    (eventually_all_finset I).2 fun i hi => Metric.tendsto_nhds.mp (hcont i hi) ε hε
  filter_upwards [hloc, hb] with y hy hy'
  simpa only [hval (tag y) hy] using hy' (tag y) hy

theorem grid_contDiff_two_of_pieces (tag : E → ι) (patch : ι → E → F)
    (hs : ∀ i, ContDiff ℝ 2 (patch i))
    (hglue : ∀ x, ∃ I : Finset ι, (∀ᶠ y in 𝓝 x, tag y ∈ I) ∧ ∀ i ∈ I,
      patch i x = patch (tag x) x ∧
      fderiv ℝ (patch i) x = fderiv ℝ (patch (tag x)) x ∧
      fderiv ℝ (fderiv ℝ (patch i)) x = fderiv ℝ (fderiv ℝ (patch (tag x))) x) :
    ContDiff ℝ 2 (fun x => patch (tag x) x) := by
  let D := fun i => fderiv ℝ (patch i)
  let H := fun i => fderiv ℝ (D i)
  have hs' (i : ι) : ContDiff ℝ 1 (D i) :=
    (contDiff_succ_iff_fderiv (n := 1)).mp (hs i) |>.2.2
  have hf (x : E) : HasFDerivAt (fun y => patch (tag y) y) (D (tag x) x) x := by
    obtain ⟨I, hloc, ha⟩ := hglue x
    refine grid_hasFDerivAt_of_pieces tag patch x I _ hloc (fun i hi => (ha i hi).1) ?_
    intro i hi
    rw [show D (tag x) x = fderiv ℝ (patch i) x from (ha i hi).2.1.symm]
    exact ((hs i).differentiable (by norm_num) x).hasFDerivAt
  have hd (x : E) : HasFDerivAt (fun y => D (tag y) y) (H (tag x) x) x := by
    obtain ⟨I, hloc, ha⟩ := hglue x
    refine grid_hasFDerivAt_of_pieces tag D x I _ hloc (fun i hi => (ha i hi).2.1) ?_
    intro i hi
    rw [show H (tag x) x = fderiv ℝ (D i) x from (ha i hi).2.2.symm]
    exact ((hs' i).differentiable (by norm_num) x).hasFDerivAt
  have hH : Continuous (fun y => H (tag y) y) := by
    apply continuous_iff_continuousAt.2
    intro x
    obtain ⟨I, hloc, ha⟩ := hglue x
    exact grid_continuousAt_of_pieces tag H x I hloc (fun i hi => (ha i hi).2.2)
      (fun i _ => ((hs' i).continuous_fderiv (by norm_num)).continuousAt)
  refine (contDiff_succ_iff_fderiv (n := 1)).2
    ⟨fun x => (hf x).differentiableAt, by simp, ?_⟩
  rw [show fderiv ℝ (fun x => patch (tag x) x) = (fun x => D (tag x) x) from
    funext fun x => (hf x).fderiv]
  refine contDiff_one_iff_fderiv.2 ⟨fun x => (hd x).differentiableAt, ?_⟩
  rwa [show fderiv ℝ (fun x => D (tag x) x) = (fun x => H (tag x) x) from
    funext fun x => (hd x).fderiv]

end
end ConstrSOSP
end

section
namespace ConstrSOSP.CookLocal

/-- A six-wide grid band can meet only these two column (or corridor) indices. -/
def candidates (u : ℤ) : List ℕ := [(u / 6).toNat, (u / 6 + 1).toNat]

theorem mem_candidates {u : ℤ} {k : ℕ} (lo : -5 ≤ u - 6 * (k : ℤ))
    (hi : u - 6 * (k : ℤ) ≤ 5) : k ∈ candidates u := by
  simp only [candidates, List.mem_cons, List.not_mem_nil, or_false]
  omega

private theorem localOne (a : ℤ) (P : ℕ → Prop)
    (h : ∀ k, P k → -5 ≤ a-6*(k : ℤ) ∧ a-6*(k : ℤ) ≤ 5) :
    (∃ k, P k) ↔ ∃ k ∈ candidates a, P k := by
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨k, mem_candidates (h k hk).1 (h k hk).2, hk⟩
  · rintro ⟨k,_,hk⟩
    exact ⟨k,hk⟩

private theorem localTwo (a b : ℤ) (P : ℕ → ℕ → Prop)
    (h : ∀ k l, P k l → (-5 ≤ a-6*(k : ℤ) ∧ a-6*(k : ℤ) ≤ 5) ∧
      (-5 ≤ b-6*(l : ℤ) ∧ b-6*(l : ℤ) ≤ 5)) :
    (∃ k l, P k l) ↔ ∃ k ∈ candidates a, ∃ l ∈ candidates b, P k l := by
  constructor
  · rintro ⟨k,l,hkl⟩
    obtain ⟨⟨ha₀,ha₁⟩,hb₀,hb₁⟩ := h k l hkl
    exact ⟨k, mem_candidates ha₀ ha₁, l, mem_candidates hb₀ hb₁, hkl⟩
  · rintro ⟨k,_,l,_,hkl⟩
    exact ⟨k,l,hkl⟩

local instance (C : Circuit) (k : ℕ) : Decidable (InColumns C k) := by
  unfold InColumns
  infer_instance
local instance (C : Circuit) (k : ℕ) : Decidable (InSolutions C k) := by
  unfold InSolutions
  infer_instance

def colour  (C : Circuit) (a b : ℤ) : Colour :=
  if (∃ k ∈ candidates a, InColumns C k ∧ (6 * k - 3 : ℤ) ≤ a ∧ a ≤ (6 * k - 1 : ℤ) ∧ 3 ≤ b ∧
        b ≤ (6 * k + 2 : ℤ)) ∨
      (∃ k ∈ candidates a, InColumns C k ∧ a = (6 * k - 2 : ℤ) ∧ b = 2) ∨
      (∃ k ∈ candidates a, 1 ≤ k ∧ k ≤ 2 ^ C.n ∧ k < C.app k ∧ InColumns C (C.app k) ∧
        (6 * k : ℤ) ≤ a ∧ a ≤ (6 * k + 2 : ℤ) ∧ (6 * k + 1 : ℤ) ≤ b ∧ b ≤ (6 * k + 2 : ℤ)) ∨
      (∃ k ∈ candidates a, ∃ l ∈ candidates b, 1 ≤ k ∧ k ≤ 2 ^ C.n ∧ InColumns C l ∧ InColumns C (C.app l) ∧
        k < C.app l ∧ l < k ∧ (6 * k + 1 : ℤ) ≤ a ∧ a ≤ (6 * k + 2 : ℤ) ∧
        (6 * l + 1 : ℤ) ≤ b ∧ b ≤ (6 * l + 2 : ℤ)) ∨
      (∃ k ∈ candidates a, ∃ l ∈ candidates b, 1 ≤ k ∧ k ≤ 2 ^ C.n ∧ ¬ InColumns C k ∧ InColumns C l ∧
        InColumns C (C.app l) ∧ k < C.app l ∧ l < k ∧ (6 * k - 3 : ℤ) ≤ a ∧
        a ≤ (6 * k + 2 : ℤ) ∧ (6 * l + 1 : ℤ) ≤ b ∧ b ≤ (6 * l + 2 : ℤ)) then
    Colour.blue
  else if (∃ k ∈ candidates a, InColumns C k ∧ (6 * k - 1 : ℤ) ≤ a ∧ a ≤ (6 * k + 1 : ℤ) ∧ b = 2) ∨
      (∃ k ∈ candidates a, 1 ≤ k ∧ k ≤ 2 ^ C.n ∧ ¬ InColumns C k ∧ (6 * k - 4 : ℤ) ≤ a ∧
        a ≤ (6 * k + 1 : ℤ) ∧ b = 2) ∨
      ((6 * 2 ^ C.n + 2 : ℤ) ≤ a ∧ a ≤ (6 * 2 ^ C.n + 4 : ℤ) ∧ b = 2) then
    Colour.black
  else if (2 ≤ a ∧ a ≤ (6 * 2 ^ C.n + 6 : ℤ) ∧ 0 ≤ b ∧ b ≤ 1) ∨
      ((6 * 2 ^ C.n + 5 : ℤ) ≤ a ∧ a ≤ (6 * 2 ^ C.n + 6 : ℤ) ∧ 2 ≤ b ∧
        b ≤ (6 * 2 ^ C.n + 4 : ℤ)) then
    Colour.green
  else if (0 ≤ a ∧ a ≤ 1 ∧ 0 ≤ b ∧ b ≤ (6 * 2 ^ C.n + 6 : ℤ)) ∨
      (2 ≤ a ∧ a ≤ (6 * 2 ^ C.n + 6 : ℤ) ∧ (6 * 2 ^ C.n + 5 : ℤ) ≤ b ∧
        b ≤ (6 * 2 ^ C.n + 6 : ℤ)) then
    Colour.orange
  else
    Colour.red

theorem colour_eq (C : Circuit) (a b : ℤ) : gridColour C a b = colour C a b := by
  have eq0 : (∃ k : ℕ, InColumns C k ∧ (6 * k - 3 : ℤ) ≤ a ∧ a ≤ (6 * k - 1 : ℤ) ∧ 3 ≤ b ∧
        b ≤ (6 * k + 2 : ℤ)) ↔ (∃ k ∈ candidates a, InColumns C k ∧ (6 * k - 3 : ℤ) ≤ a ∧ a ≤ (6 * k - 1 : ℤ) ∧ 3 ≤ b ∧
        b ≤ (6 * k + 2 : ℤ)) := by
    apply localOne a
    intro k hp
    obtain ⟨v0, v1, v2, v3, v4⟩ := hp
    omega
  have eq1 : (∃ k : ℕ, InColumns C k ∧ a = (6 * k - 2 : ℤ) ∧ b = 2) ↔ (∃ k ∈ candidates a, InColumns C k ∧ a = (6 * k - 2 : ℤ) ∧ b = 2) := by
    apply localOne a
    intro k hp
    obtain ⟨v0, v1, v2⟩ := hp
    omega
  have eq2 : (∃ k : ℕ, 1 ≤ k ∧ k ≤ 2 ^ C.n ∧ k < C.app k ∧ InColumns C (C.app k) ∧
        (6 * k : ℤ) ≤ a ∧ a ≤ (6 * k + 2 : ℤ) ∧ (6 * k + 1 : ℤ) ≤ b ∧ b ≤ (6 * k + 2 : ℤ)) ↔ (∃ k ∈ candidates a, 1 ≤ k ∧ k ≤ 2 ^ C.n ∧ k < C.app k ∧ InColumns C (C.app k) ∧
        (6 * k : ℤ) ≤ a ∧ a ≤ (6 * k + 2 : ℤ) ∧ (6 * k + 1 : ℤ) ≤ b ∧ b ≤ (6 * k + 2 : ℤ)) := by
    apply localOne a
    intro k hp
    obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7⟩ := hp
    omega
  have eq3 : (∃ k l : ℕ, 1 ≤ k ∧ k ≤ 2 ^ C.n ∧ InColumns C l ∧ InColumns C (C.app l) ∧
        k < C.app l ∧ l < k ∧ (6 * k + 1 : ℤ) ≤ a ∧ a ≤ (6 * k + 2 : ℤ) ∧
        (6 * l + 1 : ℤ) ≤ b ∧ b ≤ (6 * l + 2 : ℤ)) ↔ (∃ k ∈ candidates a, ∃ l ∈ candidates b, 1 ≤ k ∧ k ≤ 2 ^ C.n ∧ InColumns C l ∧ InColumns C (C.app l) ∧
        k < C.app l ∧ l < k ∧ (6 * k + 1 : ℤ) ≤ a ∧ a ≤ (6 * k + 2 : ℤ) ∧
        (6 * l + 1 : ℤ) ≤ b ∧ b ≤ (6 * l + 2 : ℤ)) := by
    apply localTwo a b
    intro k l hp
    obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9⟩ := hp
    omega
  have eq4 : (∃ k l : ℕ, 1 ≤ k ∧ k ≤ 2 ^ C.n ∧ ¬ InColumns C k ∧ InColumns C l ∧
        InColumns C (C.app l) ∧ k < C.app l ∧ l < k ∧ (6 * k - 3 : ℤ) ≤ a ∧
        a ≤ (6 * k + 2 : ℤ) ∧ (6 * l + 1 : ℤ) ≤ b ∧ b ≤ (6 * l + 2 : ℤ)) ↔ (∃ k ∈ candidates a, ∃ l ∈ candidates b, 1 ≤ k ∧ k ≤ 2 ^ C.n ∧ ¬ InColumns C k ∧ InColumns C l ∧
        InColumns C (C.app l) ∧ k < C.app l ∧ l < k ∧ (6 * k - 3 : ℤ) ≤ a ∧
        a ≤ (6 * k + 2 : ℤ) ∧ (6 * l + 1 : ℤ) ≤ b ∧ b ≤ (6 * l + 2 : ℤ)) := by
    apply localTwo a b
    intro k l hp
    obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10⟩ := hp
    omega
  have eq5 : (∃ k : ℕ, InColumns C k ∧ (6 * k - 1 : ℤ) ≤ a ∧ a ≤ (6 * k + 1 : ℤ) ∧ b = 2) ↔ (∃ k ∈ candidates a, InColumns C k ∧ (6 * k - 1 : ℤ) ≤ a ∧ a ≤ (6 * k + 1 : ℤ) ∧ b = 2) := by
    apply localOne a
    intro k hp
    obtain ⟨v0, v1, v2, v3⟩ := hp
    omega
  have eq6 : (∃ k : ℕ, 1 ≤ k ∧ k ≤ 2 ^ C.n ∧ ¬ InColumns C k ∧ (6 * k - 4 : ℤ) ≤ a ∧
        a ≤ (6 * k + 1 : ℤ) ∧ b = 2) ↔ (∃ k ∈ candidates a, 1 ≤ k ∧ k ≤ 2 ^ C.n ∧ ¬ InColumns C k ∧ (6 * k - 4 : ℤ) ≤ a ∧
        a ≤ (6 * k + 1 : ℤ) ∧ b = 2) := by
    apply localOne a
    intro k hp
    obtain ⟨v0, v1, v2, v3, v4, v5⟩ := hp
    omega
  simp only [gridColour, colour, eq0, eq1, eq2, eq3, eq4, eq5, eq6]

def arrow  (C : Circuit) (a b : ℤ) : Dir :=
  if (2 ≤ a ∧ a ≤ (6 * 2 ^ C.n + 6 : ℤ) ∧ 0 ≤ b ∧ b ≤ 1) ∨
      (∃ k ∈ candidates a, InColumns C k ∧ (6 * k - 2 : ℤ) ≤ a ∧ a ≤ (6 * k - 1 : ℤ) ∧ 2 ≤ b ∧
        b ≤ (6 * k + 1 : ℤ)) ∨
      (∃ k ∈ candidates a, InSolutions C k ∧ (6 * k - 2 : ℤ) ≤ a ∧ a ≤ (6 * k - 1 : ℤ) ∧
        b = (6 * k + 2 : ℤ)) ∨
      (∃ k ∈ candidates a, 1 ≤ k ∧ k ≤ 2 ^ C.n ∧ k < C.app k ∧ InColumns C (C.app k) ∧
        (6 * k : ℤ) ≤ a ∧ a ≤ (6 * k + 2 : ℤ) ∧ b = (6 * k + 1 : ℤ)) ∨
      (∃ k ∈ candidates a, ∃ l ∈ candidates b, 1 ≤ k ∧ k ≤ 2 ^ C.n ∧ InColumns C l ∧ InColumns C (C.app l) ∧
        k < C.app l ∧ l < k ∧ (6 * k + 1 : ℤ) ≤ a ∧ a ≤ (6 * k + 2 : ℤ) ∧
        b = (6 * l + 1 : ℤ)) ∨
      (∃ k ∈ candidates a, ∃ l ∈ candidates b, 1 ≤ k ∧ k ≤ 2 ^ C.n ∧ ¬ InColumns C k ∧ InColumns C l ∧
        InColumns C (C.app l) ∧ k < C.app l ∧ l < k ∧ (6 * k - 3 : ℤ) ≤ a ∧
        a ≤ (6 * k + 2 : ℤ) ∧ b = (6 * l + 1 : ℤ)) ∨
      (∃ k ∈ candidates a, ∃ l ∈ candidates b, InColumns C k ∧ 1 ≤ l ∧ l ≤ 2 ^ C.n ∧ InColumns C (C.app l) ∧
        k ≤ C.app l ∧ l < k ∧ a = (6 * k - 3 : ℤ) ∧ b = (6 * l + 1 : ℤ)) then
    Dir.up
  else if (∃ k ∈ candidates a, InColumns C k ∧ (6 * k : ℤ) ≤ a ∧ a ≤ (6 * k + 1 : ℤ) ∧ b = 2) ∨
      (∃ k ∈ candidates a, 1 ≤ k ∧ k ≤ 2 ^ C.n ∧ ¬ InColumns C k ∧ (6 * k - 4 : ℤ) ≤ a ∧
        a ≤ (6 * k + 1 : ℤ) ∧ b = 2) ∨
      ((6 * 2 ^ C.n + 2 : ℤ) ≤ a ∧ a ≤ (6 * 2 ^ C.n + 4 : ℤ) ∧ b = 2) ∨
      ((6 * 2 ^ C.n + 5 : ℤ) ≤ a ∧ a ≤ (6 * 2 ^ C.n + 6 : ℤ) ∧ 2 ≤ b ∧
        b ≤ (6 * 2 ^ C.n + 4 : ℤ)) then
    Dir.left
  else if (2 ≤ a ∧ a ≤ (6 * 2 ^ C.n + 6 : ℤ) ∧ (6 * 2 ^ C.n + 5 : ℤ) ≤ b ∧
        b ≤ (6 * 2 ^ C.n + 6 : ℤ)) ∨
      (a = (6 * 2 ^ C.n + 4 : ℤ) ∧ 3 ≤ b ∧ b ≤ (6 * 2 ^ C.n + 4 : ℤ)) ∨
      (∃ k ∈ candidates a, InSolutions C k ∧ (6 * k - 2 : ℤ) ≤ a ∧ a ≤ (6 * k - 1 : ℤ) ∧
        (6 * k + 3 : ℤ) ≤ b ∧ b ≤ (6 * 2 ^ C.n + 4 : ℤ)) ∨
      (∃ k ∈ candidates a, InColumns C k ∧ 1 < k ∧ a = (6 * k - 5 : ℤ) ∧ b = 3) then
    Dir.down
  else
    Dir.right

theorem arrow_eq (C : Circuit) (a b : ℤ) : gridArrow C a b = arrow C a b := by
  have eq0 : (∃ k : ℕ, InColumns C k ∧ (6 * k - 2 : ℤ) ≤ a ∧ a ≤ (6 * k - 1 : ℤ) ∧ 2 ≤ b ∧
        b ≤ (6 * k + 1 : ℤ)) ↔ (∃ k ∈ candidates a, InColumns C k ∧ (6 * k - 2 : ℤ) ≤ a ∧ a ≤ (6 * k - 1 : ℤ) ∧ 2 ≤ b ∧
        b ≤ (6 * k + 1 : ℤ)) := by
    apply localOne a
    intro k hp
    obtain ⟨v0, v1, v2, v3, v4⟩ := hp
    omega
  have eq1 : (∃ k : ℕ, InSolutions C k ∧ (6 * k - 2 : ℤ) ≤ a ∧ a ≤ (6 * k - 1 : ℤ) ∧
        b = (6 * k + 2 : ℤ)) ↔ (∃ k ∈ candidates a, InSolutions C k ∧ (6 * k - 2 : ℤ) ≤ a ∧ a ≤ (6 * k - 1 : ℤ) ∧
        b = (6 * k + 2 : ℤ)) := by
    apply localOne a
    intro k hp
    obtain ⟨v0, v1, v2, v3⟩ := hp
    omega
  have eq2 : (∃ k : ℕ, 1 ≤ k ∧ k ≤ 2 ^ C.n ∧ k < C.app k ∧ InColumns C (C.app k) ∧
        (6 * k : ℤ) ≤ a ∧ a ≤ (6 * k + 2 : ℤ) ∧ b = (6 * k + 1 : ℤ)) ↔ (∃ k ∈ candidates a, 1 ≤ k ∧ k ≤ 2 ^ C.n ∧ k < C.app k ∧ InColumns C (C.app k) ∧
        (6 * k : ℤ) ≤ a ∧ a ≤ (6 * k + 2 : ℤ) ∧ b = (6 * k + 1 : ℤ)) := by
    apply localOne a
    intro k hp
    obtain ⟨v0, v1, v2, v3, v4, v5, v6⟩ := hp
    omega
  have eq3 : (∃ k l : ℕ, 1 ≤ k ∧ k ≤ 2 ^ C.n ∧ InColumns C l ∧ InColumns C (C.app l) ∧
        k < C.app l ∧ l < k ∧ (6 * k + 1 : ℤ) ≤ a ∧ a ≤ (6 * k + 2 : ℤ) ∧
        b = (6 * l + 1 : ℤ)) ↔ (∃ k ∈ candidates a, ∃ l ∈ candidates b, 1 ≤ k ∧ k ≤ 2 ^ C.n ∧ InColumns C l ∧ InColumns C (C.app l) ∧
        k < C.app l ∧ l < k ∧ (6 * k + 1 : ℤ) ≤ a ∧ a ≤ (6 * k + 2 : ℤ) ∧
        b = (6 * l + 1 : ℤ)) := by
    apply localTwo a b
    intro k l hp
    obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8⟩ := hp
    omega
  have eq4 : (∃ k l : ℕ, 1 ≤ k ∧ k ≤ 2 ^ C.n ∧ ¬ InColumns C k ∧ InColumns C l ∧
        InColumns C (C.app l) ∧ k < C.app l ∧ l < k ∧ (6 * k - 3 : ℤ) ≤ a ∧
        a ≤ (6 * k + 2 : ℤ) ∧ b = (6 * l + 1 : ℤ)) ↔ (∃ k ∈ candidates a, ∃ l ∈ candidates b, 1 ≤ k ∧ k ≤ 2 ^ C.n ∧ ¬ InColumns C k ∧ InColumns C l ∧
        InColumns C (C.app l) ∧ k < C.app l ∧ l < k ∧ (6 * k - 3 : ℤ) ≤ a ∧
        a ≤ (6 * k + 2 : ℤ) ∧ b = (6 * l + 1 : ℤ)) := by
    apply localTwo a b
    intro k l hp
    obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9⟩ := hp
    omega
  have eq5 : (∃ k l : ℕ, InColumns C k ∧ 1 ≤ l ∧ l ≤ 2 ^ C.n ∧ InColumns C (C.app l) ∧
        k ≤ C.app l ∧ l < k ∧ a = (6 * k - 3 : ℤ) ∧ b = (6 * l + 1 : ℤ)) ↔ (∃ k ∈ candidates a, ∃ l ∈ candidates b, InColumns C k ∧ 1 ≤ l ∧ l ≤ 2 ^ C.n ∧ InColumns C (C.app l) ∧
        k ≤ C.app l ∧ l < k ∧ a = (6 * k - 3 : ℤ) ∧ b = (6 * l + 1 : ℤ)) := by
    apply localTwo a b
    intro k l hp
    obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7⟩ := hp
    omega
  have eq6 : (∃ k : ℕ, InColumns C k ∧ (6 * k : ℤ) ≤ a ∧ a ≤ (6 * k + 1 : ℤ) ∧ b = 2) ↔ (∃ k ∈ candidates a, InColumns C k ∧ (6 * k : ℤ) ≤ a ∧ a ≤ (6 * k + 1 : ℤ) ∧ b = 2) := by
    apply localOne a
    intro k hp
    obtain ⟨v0, v1, v2, v3⟩ := hp
    omega
  have eq7 : (∃ k : ℕ, 1 ≤ k ∧ k ≤ 2 ^ C.n ∧ ¬ InColumns C k ∧ (6 * k - 4 : ℤ) ≤ a ∧
        a ≤ (6 * k + 1 : ℤ) ∧ b = 2) ↔ (∃ k ∈ candidates a, 1 ≤ k ∧ k ≤ 2 ^ C.n ∧ ¬ InColumns C k ∧ (6 * k - 4 : ℤ) ≤ a ∧
        a ≤ (6 * k + 1 : ℤ) ∧ b = 2) := by
    apply localOne a
    intro k hp
    obtain ⟨v0, v1, v2, v3, v4, v5⟩ := hp
    omega
  have eq8 : (∃ k : ℕ, InSolutions C k ∧ (6 * k - 2 : ℤ) ≤ a ∧ a ≤ (6 * k - 1 : ℤ) ∧
        (6 * k + 3 : ℤ) ≤ b ∧ b ≤ (6 * 2 ^ C.n + 4 : ℤ)) ↔ (∃ k ∈ candidates a, InSolutions C k ∧ (6 * k - 2 : ℤ) ≤ a ∧ a ≤ (6 * k - 1 : ℤ) ∧
        (6 * k + 3 : ℤ) ≤ b ∧ b ≤ (6 * 2 ^ C.n + 4 : ℤ)) := by
    apply localOne a
    intro k hp
    obtain ⟨v0, v1, v2, v3, v4⟩ := hp
    omega
  have eq9 : (∃ k : ℕ, InColumns C k ∧ 1 < k ∧ a = (6 * k - 5 : ℤ) ∧ b = 3) ↔ (∃ k ∈ candidates a, InColumns C k ∧ 1 < k ∧ a = (6 * k - 5 : ℤ) ∧ b = 3) := by
    apply localOne a
    intro k hp
    obtain ⟨v0, v1, v2, v3⟩ := hp
    omega
  simp only [gridArrow, arrow, eq0, eq1, eq2, eq3, eq4, eq5, eq6, eq7, eq8, eq9]

def clamped (C : Circuit) (a : ℤ) := min (gridN C.n : ℤ) (max 0 a)

def value (C : Circuit) (a b : ℤ) : ℚ :=
  let n : ℚ := gridN C.n
  match colour C (clamped C a) (clamped C b) with
  | .blue => 10^4*n-a-b
  | .black => (10^6+1)*n+a-b
  | .red => 10^4*(10^4-2)*n-a+b
  | .green => 10^15*n+a-b
  | .orange => 10^16*n-a+b

def direction (C : Circuit) (a b : ℤ) : Dir :=
  arrow C (clamped C a) (clamped C b)

theorem value_cast (C : Circuit) (a b : ℤ) : (value C a b : ℝ) = cornerVal C a b := by
  unfold value cornerVal clamped
  rw [colour_eq]
  cases colour C (min (gridN C.n : ℤ) (max 0 a)) (min (gridN C.n : ℤ) (max 0 b)) <;>
    simp [colourPhi] <;> norm_num

theorem direction_eq (C : Circuit) (a b : ℤ) :
    dirGrad (direction C a b) = cornerGrad C a b := by
  unfold direction cornerGrad clamped
  rw [arrow_eq]

end ConstrSOSP.CookLocal
end

section
namespace ConstrSOSP.CookExpr

/-- A straight-line expression in the two coordinates, with rational constants. -/
inductive E where
  | const (q : ℚ)
  | var (i : Fin 2)
  | add (a b : E)
  | mul (a b : E)

namespace E
def eval {R : Type} [RatCast R] [Add R] [Mul R] : E → (Fin 2 → R) → R
  | .const q, _ => q
  | .var i, s => s i
  | .add a b, s => a.eval s + b.eval s
  | .mul a b, s => a.eval s * b.eval s

def diffExpr (i : Fin 2) : E → E
  | .const _ => .const 0
  | .var j => .const (if i=j then 1 else 0)
  | .add a b => .add (diffExpr i a) (diffExpr i b)
  | .mul a b => .add (.mul a (diffExpr i b)) (.mul b (diffExpr i a))

theorem cast_eval (e : E) (s : Fin 2 → ℚ) :
    ((e.eval s : ℚ) : ℝ) = e.eval (fun i => (s i : ℝ)) := by
  induction e <;> simp [eval, *]

theorem smooth (e : E) : ContDiff ℝ 2 (e.eval (R := ℝ)) := by
  induction e <;> dsimp only [eval] <;> fun_prop

theorem grad (e : E) (p : Fin 2 → ℝ) (i : Fin 2) :
    gradVec e.eval p i = (e.diffExpr i).eval p := by
  unfold gradVec
  induction e with
  | const q => simp [eval, diffExpr]
  | var j =>
    rw [show fderiv ℝ (E.var j).eval p = ContinuousLinearMap.proj j by exact (hasFDerivAt_apply j p).fderiv]
    by_cases h : i=j <;> simp [eval, diffExpr, Pi.single_apply, h, eq_comm]
  | add a b ia ib =>
    dsimp only [eval, diffExpr]
    rw [fderiv_fun_add (a.smooth.differentiable (by norm_num) p) (b.smooth.differentiable (by norm_num) p)]
    simp [ia, ib]
  | mul a b ia ib =>
    dsimp only [eval, diffExpr]
    rw [fderiv_fun_mul (a.smooth.differentiable (by norm_num) p) (b.smooth.differentiable (by norm_num) p)]
    simp [ia, ib]

theorem hess (e : E) (p : Fin 2 → ℝ) (i j : Fin 2) :
    hessMat e.eval p i j = ((e.diffExpr j).diffExpr i).eval p := by
  change fderiv ℝ (fun w => gradVec e.eval w j) p _ = _
  simp only [grad]
  exact (e.diffExpr j).grad p i

instance : Add E := ⟨E.add⟩
instance : Mul E := ⟨E.mul⟩
instance : Sub E := ⟨fun a b => a + .const (-1) * b⟩
instance (n : ℕ) : OfNat E n := ⟨.const n⟩
def pow : E → ℕ → E
  | _, 0 => 1
  | t, n+1 => pow t n * t
instance : Pow E ℕ := ⟨pow⟩

@[simp] theorem eval_add {R : Type} [Field R] [CharZero R] (a b : E) (s : Fin 2 → R) :
    (a+b).eval s = a.eval s + b.eval s := rfl
@[simp] theorem eval_mul {R : Type} [Field R] [CharZero R] (a b : E) (s : Fin 2 → R) :
    (a*b).eval s = a.eval s * b.eval s := rfl
@[simp] theorem eval_sub {R : Type} [Field R] [CharZero R] (a b : E) (s : Fin 2 → R) :
    (a-b).eval s = a.eval s - b.eval s := by change _ + ((-1 : ℚ) : R) * _ = _; simp [sub_eq_add_neg]
@[simp] theorem eval_const {R : Type} [Field R] [CharZero R] (q : ℚ) (s : Fin 2 → R) :
    (E.const q).eval s = (q : R) := rfl
@[simp] theorem eval_nat {R : Type} [Field R] [CharZero R] (n : ℕ) (s : Fin 2 → R) :
    (ofNat(n) : E).eval s = (n : R) := by change ((n : ℚ) : R) = n; norm_cast
@[simp] theorem eval_pow {R : Type} [Field R] [CharZero R] (a : E) (n : ℕ) (s : Fin 2 → R) :
    (a^n).eval s = (a.eval s)^n := by
  induction n with
  | zero => change ((1 : ℚ) : R) = _; simp
  | succ n ih =>
    change (a^n).eval s * a.eval s = _
    rw [ih, pow_succ]
end E

def blend (t : E) := 6*t^5 - 15*t^4 + 10*t^3
def basis (i : Fin 2) (t : E) := if i=0 then 1-blend t else blend t
def tangent (i : Fin 2) (t : E) :=
  if i=0 then t - 6*t^3 + 8*t^4 - 3*t^5 else 0 - 4*t^3 + 7*t^4 - 3*t^5

def dirQ : Dir → Fin 2 → ℚ
  | .left => ![1/2, 0]
  | .right => ![-1/2, 0]
  | .down => ![0,1/2]
  | .up => ![0,-1/2]

theorem dirQ_cast (d : Dir) (i : Fin 2) : (dirQ d i : ℝ) = dirGrad d i := by
  cases d <;> fin_cases i <;> norm_num [dirQ, dirGrad]

def interpolant (z ξ η : Fin 2 → Fin 2 → ℚ) (x y : E) : E :=
  let atCorner (i j : Fin 2) :=
    E.const (z i j)*basis i x*basis j y +
    E.const (ξ i j)*tangent i x*basis j y +
    E.const (η i j)*basis i x*tangent j y
  ((atCorner 0 0 + atCorner 0 1) + (atCorner 1 0 + atCorner 1 1)) +
    E.const (-1/4) * (x^2 * (1-x)^2 + y^2 * (1-y)^2)

theorem interpolant_eval (z ξ η : Fin 2 → Fin 2 → ℚ) (x y : E) (p : Fin 2 → ℝ) :
    (interpolant z ξ η x y).eval p =
    fsigma (-1/2) (fun i j => (z i j : ℝ)) (fun i j => (ξ i j : ℝ))
      (fun i j => (η i j : ℝ)) (x.eval p) (y.eval p) := by
  simp [interpolant, basis, tangent, blend, fsigma, Fin.sum_univ_two]
  ring_nf <;> simp

def patch (C : Circuit) (a b : ℤ) (x y : E) : E :=
  let A (i : Fin 2) : ℤ := a + (i : ℕ)
  let B (j : Fin 2) : ℤ := b + (j : ℕ)
  let arrow i j := dirQ (CookLocal.direction C (A i) (B j))
  interpolant (fun i j => CookLocal.value C (A i) (B j)) (fun i j => arrow i j 0)
    (fun i j => arrow i j 1) (x-E.const a) (y-E.const b)

theorem patch_eval (C : Circuit) (a b : ℤ) (x y : E) (p : Fin 2 → ℝ) :
    (patch C a b x y).eval p =
    fsigma (-1/2) (fun i j => cornerVal C (a+(i : ℕ)) (b+(j : ℕ)))
      (fun i j => cornerGrad C (a+(i : ℕ)) (b+(j : ℕ)) 0)
      (fun i j => cornerGrad C (a+(i : ℕ)) (b+(j : ℕ)) 1) (x.eval p-a) (y.eval p-b) := by
  simp [patch, interpolant_eval, dirQ_cast, CookLocal.value_cast, CookLocal.direction_eq]

end ConstrSOSP.CookExpr
end

section
namespace ConstrSOSP.CookActive
open Filter
open scoped Topology

noncomputable def gridCellIdx (lo hi : ℤ) (x : ℝ) : ℤ :=
  max lo (min (hi - 1) ⌊x⌋)

private theorem gridCellIdx_eventually (lo hi : ℤ) (x : ℝ) :
    ∀ᶠ y in 𝓝 x, gridCellIdx lo hi y = gridCellIdx lo hi x ∨
      (gridCellIdx lo hi y + 1 = gridCellIdx lo hi x ∧
        x = (gridCellIdx lo hi x : ℝ)) := by
  have hupper := gt_mem_nhds (Int.lt_floor_add_one x)
  rcases (Int.floor_le x).eq_or_lt with heq | hlt
  · have hbelow : (⌊x⌋ : ℝ) - 1 < x := by linarith
    filter_upwards [lt_mem_nhds hbelow, hupper] with y hy₁ hy₂
    have h₁ : ⌊x⌋ - 1 ≤ ⌊y⌋ := Int.le_floor.mpr (by simpa using hy₁.le)
    have h₂ : ⌊y⌋ ≤ ⌊x⌋ := Int.floor_le_iff.mpr hy₂
    unfold gridCellIdx
    by_cases h : max lo (min (hi - 1) ⌊y⌋) = max lo (min (hi - 1) ⌊x⌋)
    · exact Or.inl h
    · have hx : max lo (min (hi - 1) ⌊x⌋) = ⌊x⌋ := by omega
      exact Or.inr ⟨by omega, by rw [hx]; exact heq.symm⟩
  · filter_upwards [lt_mem_nhds hlt, hupper] with y hy₁ hy₂
    have h₁ : ⌊x⌋ ≤ ⌊y⌋ := Int.le_floor.mpr hy₁.le
    have h₂ : ⌊y⌋ ≤ ⌊x⌋ := Int.floor_le_iff.mpr hy₂
    exact Or.inl (by simp [gridCellIdx, h₂.antisymm h₁])

section

variable {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem grid_hasFDerivAt_of_pieces (tag : E → ι) (patch : ι → E → F)
    (x : E) (I : Finset ι) (D : E →L[ℝ] F) (hloc : ∀ᶠ y in 𝓝 x, tag y ∈ I)
    (hval : ∀ i ∈ I, patch i x = patch (tag x) x)
    (hd : ∀ i ∈ I, HasFDerivAt (patch i) D x) :
    HasFDerivAt (fun y => patch (tag y) y) D x := by
  apply HasFDerivAt.of_isLittleO
  apply Asymptotics.isLittleO_iff.mpr
  intro c hc
  have hb : ∀ᶠ y in 𝓝 x, ∀ i ∈ I,
      ‖patch i y - patch i x - D (y - x)‖ ≤ c * ‖y - x‖ :=
    (eventually_all_finset I).2 fun i hi => Asymptotics.isLittleO_iff.mp (hd i hi).isLittleO hc
  filter_upwards [hloc, hb] with y hy hy'
  simpa only [hval (tag y) hy] using hy' (tag y) hy


end

namespace GridJoin

private abbrev Plane := Fin 2 → ℝ

private noncomputable def jet (p : Plane) (f : Plane → ℝ) :=
  (f p, fderiv ℝ f p, fderiv ℝ (fderiv ℝ f) p)

private theorem jet_eq {p : Plane} {f g : Plane → ℝ} :
    jet p f = jet p g ↔ f p = g p ∧ fderiv ℝ f p = fderiv ℝ g p ∧
      fderiv ℝ (fderiv ℝ f) p = fderiv ℝ (fderiv ℝ g) p := by
  simp [jet]

private noncomputable def sides (k : ℤ) (t : ℝ) : Finset ℤ :=
  insert k (if t = (k : ℝ) then {k - 1} else ∅)

private theorem mem_sides {k n : ℤ} {t : ℝ} :
    n ∈ sides k t ↔ n = k ∨ (n + 1 = k ∧ t = (k : ℝ)) := by
  have pred_eq : n = k - 1 ↔ n + 1 = k := by omega
  by_cases ht : t = (k : ℝ) <;> simp [sides, ht, pred_eq]

private theorem local_tags
    (idx : ℝ → ℤ)
    (hi : ∀ t : ℝ, ∀ᶠ u in 𝓝 t, idx u = idx t ∨ (idx u + 1 = idx t ∧ t = (idx t : ℝ)))
    (patch : ℤ → ℤ → Plane → ℝ)
    (hvert : ∀ a b p, p 0 = ((a+1 : ℤ) : ℝ) →
      jet p (patch a b) = jet p (patch (a+1) b))
    (hhoriz : ∀ a b p, p 1 = ((b+1 : ℤ) : ℝ) →
      jet p (patch a b) = jet p (patch a (b+1)))
    (p : Plane) :
    ∃ I : Finset (ℤ × ℤ), (∀ᶠ y in 𝓝 p, (idx (y 0), idx (y 1)) ∈ I) ∧
      ∀ i ∈ I, jet p (patch i.1 i.2) = jet p (patch (idx (p 0)) (idx (p 1))) := by
  let a := idx (p 0)
  let b := idx (p 1)
  refine ⟨(sides a (p 0)).product (sides b (p 1)), ?_, ?_⟩
  · have h0 := (continuous_apply (0 : Fin 2)).continuousAt (x := p)
    have h1 := (continuous_apply (1 : Fin 2)).continuousAt (x := p)
    filter_upwards [h0 (hi (p 0)), h1 (hi (p 1))] with y hy0 hy1
    exact Finset.mem_product.mpr ⟨mem_sides.mpr hy0, mem_sides.mpr hy1⟩
  · rintro ⟨k,l⟩ h
    obtain ⟨hk, hl⟩ := Finset.mem_product.mp h
    change k ∈ sides a (p 0) at hk
    change l ∈ sides b (p 1) at hl
    change jet p (patch k l) = jet p (patch a b)
    calc
      _ = jet p (patch a l) := by
        rcases mem_sides.mp hk with e | ⟨e, hx⟩
        · rw [e]
        · change k + 1 = a at e
          change p 0 = (a : ℝ) at hx
          rw [← e] at hx ⊢
          exact hvert k l p hx
      _ = _ := by
        rcases mem_sides.mp hl with e | ⟨e, hy⟩
        · rw [e]
        · change l + 1 = b at e
          change p 1 = (b : ℝ) at hy
          rw [← e] at hy ⊢
          exact hhoriz a l p hy

end GridJoin


theorem active (V : ℤ → ℤ → ℝ) (G : ℤ → ℤ → Fin 2 → ℝ) (lo hi : ℤ) (p : Fin 2 → ℝ) :
    fderiv ℝ (cellInterp V G lo hi) p =
      fderiv ℝ (GridEdge.patch V G (gridCellIdx lo hi (p 0)) (gridCellIdx lo hi (p 1))) p := by
  let idx := gridCellIdx lo hi
  let patch := GridEdge.patch V G
  let tag := fun p : Fin 2 → ℝ => (idx (p 0), idx (p 1))
  obtain ⟨I, hI, hmatch⟩ := GridJoin.local_tags idx (gridCellIdx_eventually lo hi) patch
    (fun a b z hz => GridJoin.jet_eq.mpr (GridEdge.vertical V G a b z hz))
    (fun a b z hz => GridJoin.jet_eq.mpr (GridEdge.horizontal V G a b z hz)) p
  apply HasFDerivAt.fderiv
  apply grid_hasFDerivAt_of_pieces tag (fun i => patch i.1 i.2) p I _ hI
    (fun i hi' => (GridJoin.jet_eq.mp (hmatch i hi')).1)
  intro i hi'
  rw [← (GridJoin.jet_eq.mp (hmatch i hi')).2.1]
  exact ((GridEdge.patch_smooth V G i.1 i.2).differentiable (by norm_num) p).hasFDerivAt

theorem active2 (V : ℤ → ℤ → ℝ) (G : ℤ → ℤ → Fin 2 → ℝ) (lo hi : ℤ) (p : Fin 2 → ℝ) :
    fderiv ℝ (fderiv ℝ (cellInterp V G lo hi)) p =
      fderiv ℝ (fderiv ℝ (GridEdge.patch V G (gridCellIdx lo hi (p 0)) (gridCellIdx lo hi (p 1)))) p := by
  let idx := gridCellIdx lo hi
  let patch := GridEdge.patch V G
  let tag := fun p : Fin 2 → ℝ => (idx (p 0), idx (p 1))
  obtain ⟨I, hI, hm⟩ := GridJoin.local_tags idx (gridCellIdx_eventually lo hi) patch
    (fun a b z hz => GridJoin.jet_eq.mpr (GridEdge.vertical V G a b z hz))
    (fun a b z hz => GridJoin.jet_eq.mpr (GridEdge.horizontal V G a b z hz)) p
  rw [show fderiv ℝ (cellInterp V G lo hi) = fun z => fderiv ℝ (patch (tag z).1 (tag z).2) z by
    funext z; exact active V G lo hi z]
  apply HasFDerivAt.fderiv
  apply grid_hasFDerivAt_of_pieces tag (fun i => fderiv ℝ (patch i.1 i.2)) p I _ hI
    (fun i hi => (GridJoin.jet_eq.mp (hm i hi)).2.1)
  intro i hi
  rw [← (GridJoin.jet_eq.mp (hm i hi)).2.2]
  have hs := (GridEdge.patch_smooth V G i.1 i.2).fderiv_right (m := 1) (by norm_num)
  exact (hs.differentiable (by norm_num) p).hasFDerivAt

theorem hess_of_second {F : (Fin 2 → ℝ) → ℝ} (p : Fin 2 → ℝ) (i j : Fin 2)
    (hd : DifferentiableAt ℝ (fderiv ℝ F) p) :
    hessMat F p i j = fderiv ℝ (fderiv ℝ F) p (Pi.single i 1) (Pi.single j 1) := by
  unfold hessMat
  rw [fderiv_clm_apply hd (differentiableAt_const (Pi.single j (1 : ℝ)))]
  simp

theorem jet (V : ℤ → ℤ → ℝ) (G : ℤ → ℤ → Fin 2 → ℝ) (lo hi : ℤ) (p : Fin 2 → ℝ) :
    let P := GridEdge.patch V G (gridCellIdx lo hi (p 0)) (gridCellIdx lo hi (p 1))
    (cellInterp V G lo hi p = P p) ∧ (gradVec (cellInterp V G lo hi) p = gradVec P p) ∧
    hessMat (cellInterp V G lo hi) p = hessMat P p := by
  intro P
  refine ⟨rfl, ?_, ?_⟩
  · funext i
    unfold gradVec
    rw [active]
  · have hs : ContDiff ℝ 2 (cellInterp V G lo hi) := by
      let idx := gridCellIdx lo hi
      let patch := GridEdge.patch V G
      let tag := fun q : Fin 2 → ℝ => (idx (q 0), idx (q 1))
      change ContDiff ℝ 2 (fun q => patch (tag q).1 (tag q).2 q)
      apply grid_contDiff_two_of_pieces tag (fun i => patch i.1 i.2)
      · exact fun i => GridEdge.patch_smooth V G i.1 i.2
      · intro q
        obtain ⟨I, hI, hm⟩ := GridJoin.local_tags idx (gridCellIdx_eventually lo hi) patch
          (fun a b z hz => GridJoin.jet_eq.mpr (GridEdge.vertical V G a b z hz))
          (fun a b z hz => GridJoin.jet_eq.mpr (GridEdge.horizontal V G a b z hz)) q
        exact ⟨I, hI, fun i hi => GridJoin.jet_eq.mp (hm i hi)⟩
    have hP := GridEdge.patch_smooth V G (gridCellIdx lo hi (p 0)) (gridCellIdx lo hi (p 1))
    ext i j
    rw [hess_of_second _ _ _ ((hs.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) p),
      hess_of_second _ _ _ ((hP.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) p),
      active2]

end ConstrSOSP.CookActive
end

section
namespace ConstrSOSP.CookEval
open CookExpr QAlgorithms.LocalHamiltonian CardinalMatching

structure DataQ where
  value : ℚ
  grad : Fin 2 → ℚ
  hess : Fin 2 → Fin 2 → ℚ

def atPoint (e : E) (q : Fin 2 → ℚ) : DataQ where
  value := e.eval q
  grad i := (e.diffExpr i).eval q
  hess i j := ((e.diffExpr j).diffExpr i).eval q

def idxQ (lo hi : ℤ) (r : ℚ) : ℤ := max lo (min (hi-1) ⌊r⌋)

def runGrid (C : Circuit) (lo hi : ℤ) (q : Fin 2 → ℚ) : DataQ :=
  let e := patch C (idxQ lo hi (q 0)) (idxQ lo hi (q 1)) (.var 0) (.var 1)
  atPoint e q

def Correct (d : DataQ) (f : (Fin 2 → ℝ) → ℝ) (p : Fin 2 → ℝ) :=
  (d.value : ℝ) = f p ∧ (∀ i, (d.grad i : ℝ) = gradVec f p i) ∧
  ∀ i j, (d.hess i j : ℝ) = hessMat f p i j

theorem runGrid_correct (C : Circuit) (lo hi : ℤ) (q : Fin 2 → ℚ) :
    Correct (runGrid C lo hi q) (cellInterp (cornerVal C) (cornerGrad C) lo hi)
      (fun i => (q i : ℝ)) := by
  let a := idxQ lo hi (q 0)
  let b := idxQ lo hi (q 1)
  let p := fun i => (q i : ℝ)
  let e := patch C a b (.var 0) (.var 1)
  have he : (e.eval (R := ℝ)) = GridEdge.patch (cornerVal C) (cornerGrad C) a b := by
    funext z
    exact patch_eval _ _ _ _ _ _
  have h := CookActive.jet (cornerVal C) (cornerGrad C) lo hi p
  dsimp only at h
  have hx (i : Fin 2) : CookActive.gridCellIdx lo hi (p i) = idxQ lo hi (q i) := by
    simp [p, CookActive.gridCellIdx, idxQ, Rat.floor_cast]
  rw [hx, hx] at h
  change _ = GridEdge.patch _ _ a b p ∧ _ = gradVec (GridEdge.patch _ _ a b) p ∧
    _ = hessMat (GridEdge.patch _ _ a b) p at h
  rw [← he] at h
  change ((e.eval q : ℚ) : ℝ) = _ ∧ (∀ i, (((e.diffExpr i).eval q : ℚ) : ℝ) = _) ∧
    ∀ i j, ((((e.diffExpr j).diffExpr i).eval q : ℚ) : ℝ) = _
  refine ⟨(E.cast_eval e q).trans h.1.symm, ?_, ?_⟩
  · intro i
    exact (E.cast_eval _ q).trans ((e.grad p i).symm.trans (congrFun h.2.1 i).symm)
  · intro i j
    exact (E.cast_eval _ q).trans ((e.hess p i j).symm.trans (congrFun (congrFun h.2.2 i) j).symm)

def base (C : Circuit) (x y : ℚ) := runGrid C 0 (gridN C.n) ![x,y]

theorem base_correct (C : Circuit) (x y : ℚ) :
    Correct (base C x y) (fGrid C) ![(x : ℝ),(y : ℝ)] := by
  have hz : (fun i => ((![x,y] i : ℚ) : ℝ)) = ![(x : ℝ),(y : ℝ)] := by
    funext i
    fin_cases i <;> rfl
  simpa only [base, fGrid, hz] using runGrid_correct C 0 (gridN C.n) ![x,y]

def normalized (C : Circuit) (x y : ℚ) : DataQ :=
  let S : ℚ := frameS C.n
  let m : ℚ := frameM C.n
  let K := (c0*(gridN C.n : ℚ)^4)⁻¹
  let v := runGrid C (-(frameM C.n : ℤ)) (gridN C.n + frameM C.n)
    (fun i => S * ![x,y] i - m)
  ⟨K*v.value, (fun i => (K*S)*v.grad i), (fun i j => (K*S*S)*v.hess i j)⟩

private theorem grad_scale (f : (Fin 2 → ℝ) → ℝ) (S t : ℝ) (m z : Fin 2 → ℝ) (i : Fin 2) :
    gradVec (fun w => t * f (S • w - m)) z i = (t*S) * gradVec f (S • z - m) i := by
  let h := fun w : Fin 2 → ℝ => f (w - m)
  let g := fun w : Fin 2 → ℝ => h (S • w)
  change gradVec (t • g) z i = _
  unfold gradVec
  rw [fderiv_const_smul_field]
  change t * (fderiv ℝ (fun x : Fin 2 → ℝ => h (S • x)) z (Pi.single i 1)) = _
  rw [fderiv_comp_smul]
  change t * (S * (fderiv ℝ (fun x : Fin 2 → ℝ => f (x-m)) (S • z) (Pi.single i 1))) = _
  rw [fderiv_comp_sub]
  ring

private theorem hess_scale (f : (Fin 2 → ℝ) → ℝ) (S t : ℝ) (m z : Fin 2 → ℝ) (i j : Fin 2) :
    hessMat (fun w => t * f (S • w - m)) z i j = (t*S*S) * hessMat f (S • z - m) i j := by
  change gradVec (fun w => gradVec (fun v => t * f (S • v - m)) w j) z i = _
  simp only [grad_scale]
  exact grad_scale (fun v => gradVec f v j) S (t*S) m z i

theorem normalized_correct (C : Circuit) (x y : ℚ) :
    Correct (normalized C x y) (Fnorm C) ![(x : ℝ),(y : ℝ)] := by
  let S : ℚ := frameS C.n
  let m : ℚ := frameM C.n
  let K := (c0*(gridN C.n : ℚ)^4)⁻¹
  let M : Fin 2 → ℝ := fun _ => (m : ℝ)
  let z : Fin 2 → ℝ := ![(x : ℝ),(y : ℝ)]
  let q := fun i : Fin 2 => S * ![x,y] i - m
  let p := (S : ℝ) • z - M
  let d := runGrid C (-(frameM C.n : ℤ)) (gridN C.n + frameM C.n) q
  have hp : (fun i => (q i : ℝ)) = p := by
    funext i
    change ((S * ![x,y] i - m : ℚ) : ℝ) = (S : ℝ) * ![(x : ℝ),(y : ℝ)] i - (m : ℝ)
    rw [Rat.cast_sub, Rat.cast_mul]
    fin_cases i <;> rfl
  have hf : Fnorm C = fun w => (K : ℝ) * fFrame C ((S : ℝ) • w - M) := by
    funext w
    simp [Fnorm,S,M,m,K,div_eq_inv_mul, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    exact Or.inl rfl
  have h : Correct d (fFrame C) p := by
    simpa only [hp, fFrame, d] using runGrid_correct C (-(frameM C.n : ℤ)) (gridN C.n + frameM C.n) q
  rw [hf]
  change (((K*d.value : ℚ) : ℝ)) = _ ∧ (∀ i, (((K*S)*d.grad i : ℚ) : ℝ) = _) ∧
    ∀ i j, (((K*S*S)*d.hess i j : ℚ) : ℝ) = _
  refine ⟨by rw [Rat.cast_mul,h.1], ?_, ?_⟩
  · intro i
    rw [grad_scale, Rat.cast_mul, Rat.cast_mul, h.2.1]
  · intro i j
    rw [hess_scale, Rat.cast_mul, Rat.cast_mul, Rat.cast_mul, h.2.2]

end ConstrSOSP.CookEval
end

section
namespace ConstrSOSP.CookStack
open OAI.ExactQuantumFactoring.BitStackProgram CookPvsNP

variable {K : Type} [DecidableEq K]

def keep : StackProg K Bool := .act (fun _ _ => .keep)
def push (k : K) (b : Bool) : StackProg K Bool := .act (fun _ j => if j=k then .push b else .keep)
def pop (k : K) : StackProg K Bool := .act (fun _ j => if j=k then .pop else .keep)
def nonempty (k : K) (top : K → Option Bool) := (top k).isSome
def bit (k : K) (top : K → Option Bool) := (top k).getD false

def consume (k : K) (f t : StackProg K Bool) : StackProg K Bool :=
  .branch (bit k) (.seq (pop k) t) (.seq (pop k) f)

def compile : Program K → StackProg K Bool
  | .skip => keep
  | .push k b => push k b
  | .seq p q => .seq (compile p) (compile q)
  | .cases k n f t => .branch (nonempty k) (consume k (compile f) (compile t)) (compile n)
  | .loop k f t => .loop (nonempty k) (consume k (compile f) (compile t))

theorem run_keep (s : Store K) : keep.Exec s s 1 := by
  exact StackProg.Exec.act _ _

theorem act_of (g : (K → Option Bool) → K → StackAct Bool) (s t : Store K)
    (h : StackProg.applyAct g s = t) : (StackProg.act g).Exec s t 1 := by
  cases h
  exact .act _ _

theorem run_push (s : Store K) (k : K) (b : Bool) :
    (push k b).Exec s (Function.update s k (b :: s k)) 1 := by
  apply act_of
  funext j
  by_cases e : j=k <;> simp [StackProg.applyAct, e, StackAct.apply, Function.update]

theorem run_pop (s : Store K) (k : K) :
    (pop k).Exec s (Function.update s k (s k).tail) 1 := by
  apply act_of
  funext j
  by_cases e : j=k <;> simp [StackProg.applyAct, e, StackAct.apply, Function.update]

private theorem consumed {s t : Store K} {k : K} {f tr : StackProg K Bool} {b : Bool}
    {xs : List Bool} {n : ℕ} (head : s k=b::xs)
    (hb : (if b then tr else f).Exec (Function.update s k xs) t n) :
    (consume k f tr).Exec s t (1+(1+1+n)) := by
  have hp : (pop k).Exec s (Function.update s k xs) 1 := by simpa [head] using run_pop s k
  cases b
  · apply StackProg.Exec.branchFalse (by simp [bit,head])
    exact .seq hp hb
  · apply StackProg.Exec.branchTrue (by simp [bit,head])
    exact .seq hp hb

theorem compile_runs {p : Program K} {s t : Store K} {n : ℕ} (hr : Runs p s t n) :
    ∃ m, m+1 ≤ 6*n ∧ (compile p).Exec s t m := by
  induction hr with
  | skip s => exact ⟨1,by decide,run_keep s⟩
  | push s a b => exact ⟨1,by decide,run_push s a b⟩
  | seq hp hq ip iq =>
    obtain ⟨u,hu,hp'⟩ := ip
    obtain ⟨v,hv,hq'⟩ := iq
    exact ⟨u+1+v,by omega,.seq hp' hq'⟩
  | cases_nil head _ ih =>
    obtain ⟨u,hu,h⟩ := ih
    exact ⟨1+u,by omega,.branchFalse (by simp [nonempty,head]) h⟩
  | cases_false head _ ih =>
    obtain ⟨u,hu,h⟩ := ih
    exact ⟨1+(1+(1+1+u)),by omega,.branchTrue (by simp [nonempty,head]) (consumed head h)⟩
  | cases_true head _ ih =>
    obtain ⟨u,hu,h⟩ := ih
    exact ⟨1+(1+(1+1+u)),by omega,.branchTrue (by simp [nonempty,head]) (consumed head h)⟩
  | loop_nil head => exact ⟨1,by decide,.loopFalse (by simp [nonempty,head])⟩
  | loop_false head _ _ ip iq =>
    obtain ⟨u,hu,hp'⟩ := ip
    obtain ⟨v,hv,hq'⟩ := iq
    exact ⟨1+(1+(1+1+u))+1+v,by omega,.loopTrue (by simp [nonempty,head]) (consumed head hp') hq'⟩
  | loop_true head _ _ ip iq =>
    obtain ⟨u,hu,hp'⟩ := ip
    obtain ⟨v,hv,hq'⟩ := iq
    exact ⟨1+(1+(1+1+u))+1+v,by omega,.loopTrue (by simp [nonempty,head]) (consumed head hp') hq'⟩

theorem boundPoly (p : Polynomial ℕ) : ∃ A d : ℕ, ∀ n, p.eval n ≤ A*(n+1)^d := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a,i,ha⟩ := hp
    obtain ⟨b,j,hb⟩ := hq
    refine ⟨a+b,max i j,fun n => ?_⟩
    rw [Polynomial.eval_add, add_mul]
    exact add_le_add ((ha n).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_left _ _))))
      ((hb n).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_right _ _))))
  | monomial m c =>
    exact ⟨c,m,fun n => by simp only [Polynomial.eval_monomial]; gcongr; omega⟩

theorem poly_of_total {f : List Bool → List Bool} (p : Procedure id id f) :
    PolyTimeComputable f := by
  obtain ⟨A,d,hb⟩ := boundPoly p.bound
  obtain ⟨k,hk⟩ := polynomial_absorb (6*A) d 0
  apply stack_program_polytime (compile p.program) p.input p.output f k
  intro w
  obtain ⟨c,hc,h⟩ := p.runs w
  obtain ⟨m,hm,he⟩ := compile_runs h
  refine ⟨singletonStore p.output (f w),m,?_,?_,by simp [singletonStore]⟩
  · have hcp : c ≤ A*(w.length+1)^d := hc.trans (hb w.length)
    have := Nat.mul_le_mul_left 6 hcp
    have ht := hk w.length
    rw [Nat.mul_assoc] at ht
    omega
  · convert he using 1 <;> first | rfl | (funext j; by_cases hj : j=p.input <;> simp [singletonStore, Function.update, hj])

end ConstrSOSP.CookStack
end

section
namespace ConstrSOSP.CookClock
open CookPvsNP
open OAI.ExactQuantumFactoring.BitStackProgram

variable {K Q : Type} [DecidableEq K] [DecidableEq Q]

abbrev Register (K Q : Type) := K ⊕ (Q ⊕ Unit)

def fuel : Register K Q := .inr (.inr ())
def marker (q : Q) : Register K Q := .inr (.inl q)

def initial (ki : K) (xs : List Bool) (n : ℕ) : Register K Q → List Bool
  | .inl j => if j=ki then xs else []
  | .inr (.inl _) => []
  | .inr (.inr _) => List.replicate n true

def packed (c : StackCfg K Bool Q) (n : ℕ) : Register K Q → List Bool
  | .inl j => c.store j
  | .inr (.inl q) => if q=c.state then [true] else []
  | .inr (.inr _) => List.replicate n true

noncomputable def stateOf (M : StackMachine K Bool Q) (top : Register K Q → Option Bool) : Q :=
  open Classical in if h : ∃ q, top (marker q) = some true then Classical.choose h else M.initial

private theorem stateOf_packed (M : StackMachine K Bool Q) (c : StackCfg K Bool Q) (n : ℕ) :
    stateOf M (fun j => (packed c n j).head?) = c.state := by
  classical
  have h : ∃ q, ((packed c n (marker q)).head?) = some true :=
    ⟨c.state, by simp [packed,marker]⟩
  simp only [stateOf, dif_pos h]
  have recover (q : Q) (hq : (packed c n (marker q)).head? = some true) : q = c.state := by
    by_contra hn
    simp [packed,marker,hn] at hq
  exact recover _ (Classical.choose_spec h)

def splitInput : List Bool → ℕ × List Bool
  | [] => (0,[])
  | false :: xs => (0,xs)
  | true :: xs => let (n,r) := splitInput xs; (n+1,r)

theorem split_encoded (n : ℕ) (xs : List Bool) :
    splitInput (List.replicate n true ++ false::xs) = (n,xs) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,splitInput,ih]

theorem split_length (w : List Bool) : (splitInput w).1 ≤ w.length := by
  induction w with
  | nil => simp [splitInput]
  | cons b xs ih => cases b <;> simp [splitInput] <;> omega

def move (ki : K) : StackProg (Register K Q) Bool :=
  .act (fun _ j => if j=.inl ki then .pop else if j=fuel then .push true else .keep)

private theorem move_true (ki : K) (xs : List Bool) (n : ℕ) :
    (move (Q := Q) ki).Exec (initial ki (true::xs) n) (initial ki xs (n+1)) 1 := by
  apply CookStack.act_of
  funext j
  rcases j with j | q | u
  · by_cases h : j=ki <;> simp [StackProg.applyAct,initial,h,fuel,StackAct.apply]
  · simp [StackProg.applyAct,initial,fuel,StackAct.apply]
  · cases u; simp [StackProg.applyAct,initial,fuel,StackAct.apply,List.replicate_succ]

def scan (ki : K) : StackProg (Register K Q) Bool :=
  .loop (fun top => top (.inl ki) == some true) (move ki)

def afterTrue : List Bool → List Bool
  | true::xs => afterTrue xs
  | xs => xs

private theorem scan_exec (ki : K) (w : List Bool) (n : ℕ) :
    (scan (Q := Q) ki).Exec (initial ki w n)
      (initial ki (afterTrue w) (n+(splitInput w).1)) (3*(splitInput w).1+1) := by
  induction w generalizing n with
  | nil => exact .loopFalse (by simp [initial])
  | cons b w ih =>
    cases b
    · exact .loopFalse (by simp [initial])
    · have he := StackProg.Exec.loopTrue (test := fun top => top (.inl ki) == some true)
        (by simp [initial]) (move_true (Q := Q) ki w n) (ih (n+1))
      change (scan ki).Exec (initial ki (true::w) n)
        (initial ki (afterTrue w) (n+((splitInput w).1+1))) (3*((splitInput w).1+1)+1)
      rw [show n+((splitInput w).1+1) = (n+1)+(splitInput w).1 by omega,
        show 3*((splitInput w).1+1)+1 = 1+1+1+(3*(splitInput w).1+1) by omega]
      exact he

def beginSim (M : StackMachine K Bool Q) (ki : K) : StackProg (Register K Q) Bool :=
  .act (fun _ j => if j=.inl ki then .pop else if j=marker M.initial then .push true else .keep)

theorem after_tail (w : List Bool) : (afterTrue w).tail = (splitInput w).2 := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [afterTrue,splitInput,ih]

private theorem begin_exec (M : StackMachine K Bool Q) (ki : K) (xs : List Bool) (n : ℕ) :
    (beginSim M ki).Exec (initial ki xs n)
      (packed (M.init ki xs.tail) n) 1 := by
  apply CookStack.act_of
  funext j
  rcases j with j | q | u
  · by_cases h : j=ki <;> simp [StackProg.applyAct,initial,packed,marker,h,StackAct.apply,StackMachine.init]
  · by_cases h : q=M.initial <;> simp [StackProg.applyAct,initial,packed,marker,h,StackAct.apply,StackMachine.init]
  · cases u; simp [StackProg.applyAct,initial,packed,marker,StackAct.apply,StackMachine.init]

noncomputable def tickAct (M : StackMachine K Bool Q) (top : Register K Q → Option Bool)
    (j : Register K Q) : StackAct Bool :=
  let q := stateOf M top
  let δ := M.next q (fun k => top (.inl k))
  match j with
  | .inl k => if M.done q then .keep else δ.2 k
  | .inr (.inl r) =>
    let next := if M.done q then q else δ.1
    if r=next then (if r=q then .keep else .push true) else .pop
  | .inr (.inr _) => .pop

private theorem tick_exec (M : StackMachine K Bool Q) (c : StackCfg K Bool Q) (n : ℕ) :
    (StackProg.act (tickAct M)).Exec (packed c (n+1)) (packed (M.step c) n) 1 := by
  apply CookStack.act_of
  funext j
  change (tickAct M (fun j => (packed c (n+1) j).head?) j).apply _ = _
  unfold tickAct
  rw [stateOf_packed]
  rcases j with j | r | u
  · by_cases h : M.done c.state <;> simp [StackMachine.step,packed,h,StackAct.apply]
  · let next := if M.done c.state then c.state else (M.next c.state (fun k => (c.store k).head?)).1
    have hn : (M.step c).state = next := by
      by_cases h : M.done c.state <;> simp [next,StackMachine.step,h]
    change (if r=next then (if r=c.state then StackAct.keep else .push true) else .pop).apply
      (if r=c.state then [true] else []) = (if r=(M.step c).state then [true] else [])
    rw [hn]
    split_ifs <;> rfl
  · cases u
    simp [packed, StackAct.apply, List.replicate_succ]

noncomputable def run (M : StackMachine K Bool Q) : StackProg (Register K Q) Bool :=
  .loop (fun top => (top fuel).isSome) (.act (tickAct M))

private theorem run_exec (M : StackMachine K Bool Q) (n : ℕ) (c : StackCfg K Bool Q) :
    (run M).Exec (packed c n) (packed (M.step^[n] c) 0) (3*n+1) := by
  induction n generalizing c with
  | zero => exact .loopFalse (by simp [fuel,packed])
  | succ n ih =>
    have hh := StackProg.Exec.loopTrue (test := fun top => (top fuel).isSome)
      (by simp [packed,fuel,List.replicate_succ]) (tick_exec M c n) (ih (M.step c))
    rw [Function.iterate_succ_apply, show 3*(n+1)+1 = 1+1+1+(3*n+1) by omega]
    exact hh

noncomputable def execute (M : StackMachine K Bool Q) (ki : K) :
    StackProg (Register K Q) Bool := .seq (scan ki) (.seq (beginSim M ki) (run M))

def timedValue (M : StackMachine K Bool Q) (ki ko : K) (w : List Bool) : List Bool :=
  let (n,x) := splitInput w
  (M.step^[n] (M.init ki x)).store ko

theorem timed_poly [Fintype K] [Fintype Q] (M : StackMachine K Bool Q) (ki ko : K) :
    PolyTimeComputable (timedValue M ki ko) := by
  classical
  obtain ⟨k,hk⟩ := polynomial_absorb 6 1 5
  apply stack_program_polytime (execute M ki) (.inl ki) (.inl ko) _ k
  intro w
  let n := (splitInput w).1
  let x := (splitInput w).2
  have h₁ := scan_exec (Q := Q) ki w 0
  have h₂ := begin_exec M ki (afterTrue w) n
  rw [after_tail] at h₂
  have h₃ := run_exec M n (M.init ki x)
  have hstart : initial (Q := Q) ki w 0 = fun j => if j=.inl ki then w else [] := by
    funext j
    rcases j with j | q | u <;> simp [initial]
  rw [hstart, Nat.zero_add] at h₁
  refine ⟨_,_,?_,StackProg.Exec.seq h₁ (.seq h₂ h₃),?_⟩
  · have hl := split_length w
    have := hk w.length
    simp only [pow_one] at this
    dsimp [n]
    omega
  · rfl

end ConstrSOSP.CookClock
end

section
namespace ConstrSOSP.CookProcedure
open CookPvsNP OAI.ExactQuantumFactoring.BitStackProgram

abbrev Word := List Bool

private noncomputable def powClock : (d : ℕ) →
    Procedure (id : Word → Word) unaryCode (fun w => (w.length+1)^d)
  | 0 => (Procedure.constant id unaryCode 1).congrFun (by simp)
  | d+1 =>
    let base := Procedure.unarySuccessor.comp Procedure.length
    (Procedure.unaryMul.comp ((powClock d).pair base)).congrFun (by intro w; simp [pow_succ])

noncomputable def prep (A d : ℕ) : Procedure (id : Word → Word) id
    (fun w => List.replicate (A*(w.length+1)^d) true ++ false::w) :=
  let timed := Procedure.unaryMul.comp ((Procedure.constant id unaryCode A).pair (powClock d))
  let left : Procedure (id : Word → Word) id (fun w => List.replicate (A*(w.length+1)^d) true) :=
    timed.result (by intro w; rfl)
  let right : Procedure (id : Word → Word) id (fun w => false::w) :=
    (Procedure.prepend id [false]).result (by intro w; rfl)
  (Procedure.append.comp (left.pair right)).congrFun (by intro w; rfl)

private theorem compose {f g : Word → Word} (hf : PolyTimeComputable f) (hg : PolyTimeComputable g) :
    PolyTimeComputable (g ∘ f) := by
  obtain ⟨Γ₁,h₁,i₁,o₁,M₁,k₁,hr₁⟩ := hf
  obtain ⟨Γ₂,h₂,i₂,o₂,M₂,k₂,hr₂⟩ := hg
  letI := h₁
  letI := h₂
  exact tm_compose_poly_witness i₁ o₁ M₁ k₁ i₂ o₂ M₂ k₂ f g hr₁ hr₂

private theorem stopped_after {K Q : Type} (M : StackMachine K Bool Q)
    (s : StackCfg K Bool Q) (h : M.done s.state = true) (t : ℕ) :
    M.step^[t] s = s := by
  apply Function.iterate_fixed
  simp [StackMachine.step,h]

/-- Extend a partial-on-encodings procedure to a total Cook polynomial-time function.
The cutoff concerns only arbitrary malformed bit strings. -/
theorem extend {α β : Type} {ea : α → Word} {eb : β → Word} {f : α → β} (P : Procedure ea eb f) :
    ∃ F : Word → Word, PolyTimeComputable F ∧ ∀ a, F (ea a) = eb (f a) := by
  classical
  let prog := CookStack.compile P.program
  let M := prog.machine
  obtain ⟨A,d,hb⟩ := CookStack.boundPoly P.bound
  let time := fun w : Word => (6*A)*(w.length+1)^d
  let init := fun w : Word => List.replicate (time w) true ++ false::w
  let val := CookClock.timedValue M P.input P.output
  refine ⟨val ∘ init,
    compose (CookStack.poly_of_total (prep (6*A) d)) (CookClock.timed_poly M P.input P.output),?_⟩
  intro a
  obtain ⟨c,hc,h⟩ := P.runs a
  obtain ⟨m,hm,hh⟩ := CookStack.compile_runs h
  obtain ⟨l,hl,hr⟩ := stack_program_correct hh
  have hin : M.init P.input (ea a) = ⟨prog.entry,singletonStore P.input (ea a)⟩ := by
    unfold StackMachine.init
    congr 1
    funext j
    by_cases e : j=P.input <;> simp [StackMachine.init, singletonStore, Function.update, e]
  have htime : m ≤ time (ea a) := by
    have := Nat.mul_le_mul_left 6 (hc.trans (hb (ea a).length))
    dsimp [time]; rw [Nat.mul_assoc]; omega
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le htime
  change CookClock.timedValue M P.input P.output (List.replicate (time (ea a)) true ++ false::ea a) = _
  unfold CookClock.timedValue
  rw [CookClock.split_encoded]
  change (M.step^[time (ea a)] (M.init P.input (ea a))).store P.output = _
  rw [ht, add_comm, Function.iterate_add_apply, hin, hr, stopped_after M ⟨l,singletonStore P.output (eb (f a))⟩ hl t]
  simp [singletonStore]

end ConstrSOSP.CookProcedure
end

section
open OAI.ExactQuantumFactoring.BitStackProgram
open OAI.ExactQuantumFactoring.BitStackProgram.Procedure
open QAlgorithms.LocalHamiltonian
namespace ConstrSOSP.CircuitEngine
abbrev Word := List Bool
abbrev W := (id : Word → Word)
abbrev NW := prodCode Nat.bits W
abbrev WW := prodCode W W

def scanStep (s : Word × Word) : Word × Word :=
  if s.1.headD false then (s.1.tail.tail,s.1.tail.headD false :: s.2) else s

noncomputable def scanP : Procedure WW WW scanStep := by
  let raw := first W W
  let rev := second W W
  let rem := tail.comp raw
  let body := (tail.comp rem).pair (cons.comp ((head.comp rem).pair rev))
  exact conditional (head.comp raw) body (identity WW)

theorem scan_growth (s : Word × Word) : (WW (scanStep s)).length ≤ (WW s).length+1 := by
  unfold scanStep
  split
  · simp only [prodCode, pairBits_length, id_eq, List.length_tail, List.length_cons]
    omega
  · omega

def readNat (w : Word) : ℕ × Word :=
  let st := scanStep^[w.length] (w,[])
  (binaryValue st.2.reverse,st.1.tail.tail)

noncomputable def readNatP : Procedure W NW readNat := by
  let start := length.pair ((identity W).pair (constant W W []))
  let run := (scanP.iterateLinear 1 scan_growth).comp start
  exact ((normalize.comp (reverse.comp (second W W))).pair
    (tail.comp (tail.comp (first W W)))).comp run

private theorem scan_complete (w suffix acc : Word) (k : ℕ) (hk : w.length ≤ k) :
    scanStep^[k] (w.flatMap (fun b => [true,b]) ++ [false,false] ++ suffix,acc) =
      (false::false::suffix,w.reverse++acc) := by
  induction w generalizing k acc with
  | nil =>
    simp only [List.flatMap_nil, List.nil_append, List.cons_append, List.reverse_nil]
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply]; exact ih (by simp)
  | cons b w ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      rw [Function.iterate_succ_apply]
      change scanStep^[k] (w.flatMap (fun b => [true,b]) ++ [false,false] ++ suffix,b::acc) = _
      rw [ih (b::acc) k (by simpa using hk)]
      simp

@[simp] theorem readNat_enc (n : ℕ) (t : Word) : readNat (encBin n ++ t) = (n,t) := by
  unfold readNat encBin
  rw [scan_complete n.bits t [] _ (by
    have hb : n.bits.length ≤ (n.bits.flatMap (fun b => [true,b])).length := by
      generalize n.bits = w
      induction w with
      | nil => simp
      | cons b w ih => simp at *; omega
    simp; omega)]
  simp [binaryValue_bits]

def downStep (s : ℕ × Word) : ℕ × Word :=
  if s.1=0 then s else (s.1-1,true::s.2)

noncomputable def downP : Procedure NW NW downStep := by
  let k := first Nat.bits W
  let w := second Nat.bits W
  let dec := binarySub.comp (k.pair (constant NW Nat.bits 1))
  let nxt := dec.pair (((prepend W [true]).result (ec:=W) (h:=fun a : Word => true::a) (by intro a;rfl)).comp w)
  exact (conditional (binaryZero.comp k) (identity NW) nxt).congrFun (by
    intro p; by_cases h : p.1=0 <;> simp [h,downStep])

theorem down_growth (s : ℕ × Word) : (NW (downStep s)).length ≤ (NW s).length + 1 := by
  unfold downStep
  split
  · omega
  · simp only [prodCode,pairBits_length,id_eq,List.length_cons,Nat.size_eq_bits_len]
    have h := Nat.size_le_size (Nat.sub_le s.1 1)
    omega

theorem down_iter (k n : ℕ) (s : Word) :
    downStep^[k] (n,s) = (n-k,List.replicate (min k n) true ++ s) := by
  induction k generalizing n s with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    cases n with
    | zero => simpa [downStep] using ih 0 s
    | succ n =>
      simp only [downStep, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [ih]
      congr 1 <;> simp [List.replicate_succ',List.append_assoc]

noncomputable def truncatedUnary : Procedure NW unaryCode (fun s => min s.2.length s.1) := by
  let k := first Nat.bits W
  let clock := length.comp (second Nat.bits W)
  let init := k.pair (constant NW W [])
  let run := ((downP.iterateLinear 1 down_growth).comp (clock.pair init))
  exact ((second Nat.bits W).comp run).result (by intro s; simp [down_iter,unaryCode,Function.comp_def])

theorem iterate_tails (k : ℕ) (w : Word) : List.tail^[k] w = w.drop k := by
  induction k generalizing w with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply,ih]
    cases w <;> simp

noncomputable def wire : Procedure NW boolCode (fun s => s.2.getD s.1 false) := by
  let w := second Nat.bits W
  let dropper := tail.iterateLinear 0 (by intro a; simp)
  let run := dropper.comp (truncatedUnary.pair w)
  exact (head.comp run).congrFun (by
    intro s
    change (List.tail^[min s.2.length s.1] s.2).headD false = _
    rw [iterate_tails]
    by_cases h : s.2.length ≤ s.1
    · rw [min_eq_left h,List.drop_length]
      simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none h]
    · rw [min_eq_right (by omega)]
      rw [List.headD_eq_head?_getD, List.head?_drop, List.getD_eq_getElem?_getD])

end ConstrSOSP.CircuitEngine





open OAI.ExactQuantumFactoring.BitStackProgram
open OAI.ExactQuantumFactoring.BitStackProgram.Procedure
open QAlgorithms.LocalHamiltonian
namespace ConstrSOSP.CircuitEngine

private def padStep (s : Word × Word) : Word × Word := (s.1.tail,s.1.headD false :: s.2)
private noncomputable def padStepP : Procedure WW WW padStep :=
  (tail.comp (first W W)).pair (cons.comp ((head.comp (first W W)).pair (second W W)))

private def padded (n : ℕ) (w : Word) : Word := List.ofFn (fun i : Fin n => w.getD i false)

private theorem padded_succ (n : ℕ) (w : Word) :
    padded (n+1) w = w.headD false :: padded n w.tail := by
  rw [padded,List.ofFn_succ]
  congr 1
  · cases w <;> rfl
  · congr 1
    funext i
    cases w <;> simp [List.getD_eq_getElem?_getD]

private theorem pad_iter (n : ℕ) (w acc : Word) :
    padStep^[n] (w,acc) = (w.drop n,(padded n w).reverse ++ acc) := by
  induction n generalizing w acc with
  | zero => simp [padded]
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    change padStep^[n] (w.tail,w.headD false :: acc) = _
    rw [ih,padded_succ]
    cases w <;> simp

noncomputable def pads : Procedure (prodCode unaryCode W) W (fun s => padded s.1 s.2) := by
  let n := first unaryCode W
  let w := second unaryCode W
  let s := n.pair (w.pair (constant _ W []))
  let run := (padStepP.iterateLinear 1 (by intro x; simp [padStep,prodCode,pairBits_length]; omega)).comp s
  exact ((reverse.comp (second W W)).comp run).congrFun (by
    intro x; change (((padStep^[x.1]) (x.2,[])).2).reverse = _
    simp [pad_iter])

theorem padded_bits (n v : ℕ) : padded n (v-1).bits = nodeBits n v := by
  unfold padded nodeBits
  congr 1
  funext i
  rw [Nat.testBit_eq_inth]
  exact List.getD_default_eq_getI (l := (v-1).bits) (n:=i.val)

private theorem readNat_short (w : Word) : (readNat w).2.length ≤ w.length := by
  have inv (k : ℕ) (s : Word × Word) : ((scanStep^[k]) s).1.length ≤ s.1.length := by
    induction k generalizing s with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply]
      refine (ih _).trans ?_
      unfold scanStep; split <;> simp <;> omega
  have h : ((scanStep^[w.length]) (w,[])).1.length ≤ w.length := inv w.length (w,[])
  simp only [readNat,List.length_tail]
  omega

def gateEffect (g : Gate) (w : Word) : Bool :=
  match g with
  | .andG i j => w.getD i false && w.getD j false
  | .orG i j => w.getD i false || w.getD j false
  | .notG i => !(w.getD i false)

def gateStep (s : Word × Word) : Word × Word :=
  let h := s.1.headD false
  let k := s.1.tail.headD false
  let f := readNat s.1.tail.tail
  let g := readNat f.2
  let x := s.2.getD f.1 false
  let y := s.2.getD g.1 false
  (if h then f.2 else g.2, s.2 ++ [if h then !x else if k then x || y else x && y])

private noncomputable def singletonP : Procedure boolCode W (fun b => [b]) :=
  (identity boolCode).result (by intro b;rfl)

noncomputable def gateP : Procedure WW WW gateStep := by
  let raw := first W W
  let wires := second W W
  let tl := tail.comp raw
  let isNot := head.comp raw
  let isOr := head.comp tl
  let f := readNatP.comp (tail.comp tl)
  let top := first Nat.bits W
  let rest := second Nat.bits W
  let fRest := rest.comp f
  let g := readNatP.comp fRest
  let l := wire.comp ((top.comp f).pair wires)
  let r := wire.comp ((top.comp g).pair wires)
  let both := l.pair r
  let op := conditional isNot (boolNot.comp l)
    (conditional isOr (boolOr.comp both) (boolAnd.comp both))
  let rem := conditional isNot fRest (rest.comp g)
  exact rem.pair (append.comp (wires.pair (singletonP.comp op)))

@[simp] theorem gateStep_ok (g : Gate) (t w : Word) :
    gateStep (encGate g ++ t,w) = (t,w++[gateEffect g w]) := by
  cases g <;> simp [gateStep,gateEffect,encGate,List.append_assoc]

theorem gateGrowth (s : Word × Word) : (WW (gateStep s)).length ≤ (WW s).length+1 := by
  have h0 := readNat_short s.1.tail.tail
  have h1 := readNat_short (readNat s.1.tail.tail).2
  simp only [gateStep,prodCode,pairBits_length,id_eq,List.length_append,List.length_cons,List.length_nil]
  split <;> simp only [List.length_tail] at * <;> omega

theorem gates_iter (gs : List Gate) (t w : Word) :
    gateStep^[gs.length] (gs.flatMap encGate ++ t,w) =
      (t,gs.foldl (fun u k => u++[gateEffect k u]) w) := by
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih =>
    simp only [List.length_cons, Function.iterate_succ_apply, List.flatMap_cons, List.append_assoc,
      gateStep_ok, List.foldl_cons,ih]

abbrev OW := prodCode W WW

def outStep (s : Word × Word × Word) : Word × Word × Word :=
  let q := readNat s.1
  (q.2,s.2.1,s.2.1.getD q.1 false :: s.2.2)

noncomputable def outP : Procedure OW OW outStep := by
  let q := readNatP.comp (first W WW)
  let wr := second W WW
  let ws := (first W W).comp wr
  let out := (second W W).comp wr
  let val := wire.comp (((first Nat.bits W).comp q).pair ws)
  exact ((second Nat.bits W).comp q).pair (ws.pair (cons.comp (val.pair out)))

theorem outGrowth (s : Word × Word × Word) : (OW (outStep s)).length ≤ (OW s).length+1 := by
  have h := readNat_short s.1
  simp only [outStep,prodCode,pairBits_length,id_eq,List.length_cons]
  omega

theorem outs_iter (os : List ℕ) (t w a : Word) :
    outStep^[os.length] (os.flatMap encBin ++ t,w,a) =
      (t,w,(os.map (fun i => w.getD i false)).reverse++a) := by
  induction os generalizing a with
  | nil => simp
  | cons o os ih =>
    simp only [List.length_cons, Function.iterate_succ_apply, List.flatMap_cons,List.append_assoc]
    change outStep^[os.length] ((readNat (encBin o ++ (os.flatMap encBin ++ t))).2,w,
      w.getD (readNat (encBin o ++ (os.flatMap encBin ++ t))).1 false :: a) = _
    rw [readNat_enc,ih]
    simp

end ConstrSOSP.CircuitEngine


open OAI.ExactQuantumFactoring.BitStackProgram
open OAI.ExactQuantumFactoring.BitStackProgram.Procedure
open QAlgorithms.LocalHamiltonian
namespace ConstrSOSP.CircuitEngine
abbrev CN := prodCode W Nat.bits
abbrev Good := { C : Circuit // C.WF }
abbrev circuitCode (c : Good) := encCircuit c.val

def driver (s : Word × ℕ) : Word × ℕ :=
  let k := readNat s.1
  let g := readNat k.2
  let w := padded (min s.1.length k.1) (s.2-1).bits
  let mid := gateStep^[min s.1.length g.1] (g.2,w)
  let o := readNat mid.1
  let res := outStep^[min s.1.length o.1] (o.2,mid.2,[])
  (res.1,(binaryValue res.2.2.reverse).succ)

noncomputable def driverP : Procedure CN CN driver := by
  let w := first W Nat.bits
  let v := second W Nat.bits
  let topN := first Nat.bits W
  let rest := second Nat.bits W
  let n := readNatP.comp w
  let g := readNatP.comp (rest.comp n)
  let sn := truncatedUnary.comp ((topN.comp n).pair w)
  let sg := truncatedUnary.comp ((topN.comp g).pair w)
  let predv := binarySub.comp (v.pair (constant CN Nat.bits 1))
  let predBits : Procedure CN W (fun p => (p.2-1).bits) := predv.result (by intro p;rfl)
  let wires := pads.comp (sn.pair predBits)
  let mid := (gateP.iterateLinear 1 gateGrowth).comp (sg.pair ((rest.comp g).pair wires))
  let o := readNatP.comp ((first W W).comp mid)
  let so := truncatedUnary.comp ((topN.comp o).pair w)
  let init := (rest.comp o).pair (((second W W).comp mid).pair (constant CN W []))
  let res := (outP.iterateLinear 1 outGrowth).comp (so.pair init)
  let out := (second W W).comp ((second W WW).comp res)
  exact ((first W WW).comp res).pair (successor.comp (normalize.comp (reverse.comp out)))

private theorem length_flat {α : Type} (f : α → Word) (hf : ∀ a, 1 ≤ (f a).length) (xs : List α) :
    xs.length ≤ (xs.flatMap f).length := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp only [List.length_cons,List.flatMap_cons,List.length_append]; have := hf a; omega

theorem wire_limits (C : Good) (t : Word) :
    C.val.n ≤ (encCircuit C.val++t).length ∧
    C.val.gates.length ≤ (encCircuit C.val++t).length ∧
    C.val.outs.length ≤ (encCircuit C.val++t).length := by
  have hn := C.property.2.1
  have ho := length_flat encBin (fun n => by simp [encBin]) C.val.outs
  have hg := length_flat encGate (fun g => by cases g <;> simp [encGate]) C.val.gates
  simp only [encCircuit, List.length_append]; omega

private theorem val_node (w : Word) : (binaryValue w).succ = nodeOf w := by
  unfold nodeOf
  suffices h : binaryValue w = w.foldr (fun b acc => (if b then 1 else 0)+2*acc) 0 by omega
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [binaryValue,ih]

theorem driver_correct (C : Good) (t : Word) (v : ℕ) :
    driver (encCircuit C.val ++ t,v) = (t,C.val.app v) := by
  let T := (encCircuit C.val++t).length
  obtain ⟨hn,hg,ho⟩ := wire_limits C t
  change C.val.n ≤ T at hn
  change C.val.gates.length ≤ T at hg
  change C.val.outs.length ≤ T at ho
  unfold driver
  change (let k := readNat (encCircuit C.val++t); let g := readNat k.2
          let w := padded (min T k.1) (v-1).bits
          let m := gateStep^[min T g.1] (g.2,w)
          let o := readNat m.1
          let r := outStep^[min T o.1] (o.2,m.2,[])
          (r.1,(binaryValue r.2.2.reverse).succ)) = _
  simp only [encCircuit,List.append_assoc,readNat_enc,min_eq_right hn,min_eq_right hg,
    min_eq_right ho,gates_iter,outs_iter,List.append_nil,List.reverse_reverse,padded_bits,val_node]
  rfl

noncomputable def appP : Procedure (prodCode circuitCode Nat.bits) Nat.bits
    (fun x => x.1.val.app x.2) := by
  let p := ((second W Nat.bits).comp driverP).precompose (fun x : Good × ℕ => (encCircuit x.1.val,x.2))
  apply p.congrFun
  intro x
  exact congrArg Prod.snd (by simpa using driver_correct x.1 [] x.2)

private theorem iterDouble (k : ℕ) : (fun x : ℕ => 2*x)^[k] 1 = 2^k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',ih,pow_succ]; omega

private theorem pow_sem (c : Good) :
    (fun x : ℕ => 2*x)^[min (encCircuit c.val).length (readNat (encCircuit c.val)).1] 1 = 2^c.val.n := by
  have hn := (wire_limits c []).1
  simp only [List.append_nil] at hn
  have hr : (readNat (encCircuit c.val)).1 = c.val.n := by
    simp only [encCircuit,List.append_assoc,readNat_enc]
  rw [hr,min_eq_right hn,iterDouble]

attribute [local irreducible] readNat encCircuit driver in
noncomputable def powP : Procedure circuitCode Nat.bits (fun c => 2^c.val.n) := by
  let w := (identity W).precompose circuitCode
  let n := (first Nat.bits W).comp (readNatP.comp w)
  let clock := truncatedUnary.comp (n.pair w)
  let run := (double.iterateLinear 1 double_bits_length).comp (clock.pair (constant circuitCode Nat.bits 1))
  apply run.congrFun
  intro c
  dsimp only [Function.comp_apply,id_eq]
  exact pow_sem c

abbrev front (s : Good × Word) := encCircuit s.1.val ++ s.2

private theorem prefix_sem (p : Good × Word) :
    prodCode W W ((List.tail^[(driver (front p,1)).1.length] (front p).reverse).reverse,
      (driver (front p,1)).1) = prodCode circuitCode W p := by
  change prodCode W W ((List.tail^[(driver (encCircuit p.1.val++p.2,1)).1.length]
    (encCircuit p.1.val++p.2).reverse).reverse, (driver (encCircuit p.1.val++p.2,1)).1) = _
  simp only [driver_correct,iterate_tails,List.reverse_append]
  simp [prodCode,circuitCode]

attribute [local irreducible] readNat encCircuit driver in
noncomputable def splitP : Procedure front (prodCode circuitCode W) id := by
  let source := (identity W).precompose front
  let run := driverP.comp (source.pair (constant front Nat.bits 1))
  let suffix := (first W Nat.bits).comp run
  let dropper := tail.iterateLinear 0 (by intro a; simp)
  let prefix' := reverse.comp (dropper.comp ((length.comp suffix).pair (reverse.comp source)))
  apply (prefix'.pair suffix).result
  intro c
  dsimp only [Function.comp_apply,id_eq]
  exact prefix_sem c

end ConstrSOSP.CircuitEngine
end

section
open OAI.ExactQuantumFactoring.BitStackProgram
namespace ConstrSOSP.CookHermite
open CookExpr

variable {α : Type} {enc : α → List Bool}
abbrev QP (enc : α → List Bool) (f : α → ℚ) := Nonempty (Procedure enc ratCode f)

/-- Expressions whose syntax is fixed while their rational coefficients vary with input. -/
inductive Family (enc : α → List Bool) : (α → E) → Prop where
  | coeff (f : α → ℚ) (h : QP enc f) : Family enc (fun a => E.const (f a))
  | var (i : Fin 2) : Family enc (fun _ => E.var i)
  | add {a b : α → E} (ha : Family enc a) (hb : Family enc b) : Family enc (fun u => E.add (a u) (b u))
  | mul {a b : α → E} (ha : Family enc a) (hb : Family enc b) : Family enc (fun u => E.mul (a u) (b u))

namespace Family
theorem lit (q : ℚ) : Family enc (fun _ => E.const q) :=
  .coeff _ ⟨Procedure.constant _ _ q⟩

theorem sub {a b : α → E} (ha : Family enc a) (hb : Family enc b) :
    Family enc (fun u => a u - b u) := ha.add ((lit (-1)).mul hb)

theorem pow {a : α → E} (ha : Family enc a) (n : ℕ) : Family enc (fun u => a u ^ n) := by
  induction n with
  | zero => exact lit 1
  | succ n ih => exact ih.mul ha

theorem derivative {f : α → E} (hf : Family enc f) (i : Fin 2) :
    Family enc (fun a => (f a).diffExpr i) := by
  induction hf with
  | coeff f hf => exact lit 0
  | var j => exact lit (if i=j then 1 else 0)
  | add ha hb ia ib => exact ia.add ib
  | mul ha hb ia ib => exact (ha.mul ib).add (hb.mul ia)

theorem evaluate {f : α → E} (hf : Family enc f) (s : α → Fin 2 → ℚ)
    (hs : ∀ i, QP enc (fun a => s a i)) : QP enc (fun a => (f a).eval (s a)) := by
  induction hf with
  | coeff f h => exact h
  | var i => exact hs i
  | add ha hb ia ib =>
    obtain ⟨p⟩ := ia; obtain ⟨q⟩ := ib
    exact ⟨Procedure.ratAdd.comp (p.pair q)⟩
  | mul ha hb ia ib =>
    obtain ⟨p⟩ := ia; obtain ⟨q⟩ := ib
    exact ⟨Procedure.ratMul.comp (p.pair q)⟩

theorem blendF {x : α → E} (hx : Family enc x) : Family enc (fun a => blend (x a)) :=
  (((lit 6).mul (hx.pow 5)).sub ((lit 15).mul (hx.pow 4))).add ((lit 10).mul (hx.pow 3))

theorem basisF {x : α → E} (hx : Family enc x) (i : Fin 2) : Family enc (fun a => basis i (x a)) := by
  by_cases h : i=0
  · simp only [basis,if_pos h]; exact (lit 1).sub hx.blendF
  · simp only [basis,if_neg h]; exact hx.blendF

theorem tangentF {x : α → E} (hx : Family enc x) (i : Fin 2) : Family enc (fun a => tangent i (x a)) := by
  by_cases h : i=0
  · simp only [tangent,if_pos h]
    exact ((hx.sub ((lit 6).mul (hx.pow 3))).add ((lit 8).mul (hx.pow 4))).sub ((lit 3).mul (hx.pow 5))
  · simp only [tangent,if_neg h]
    exact (((lit 0).sub ((lit 4).mul (hx.pow 3))).add ((lit 7).mul (hx.pow 4))).sub ((lit 3).mul (hx.pow 5))

theorem interpolantF (z v w : α → Fin 2 → Fin 2 → ℚ) {x y : α → E}
    (hz : ∀ i j, QP enc (fun a => z a i j)) (hv : ∀ i j, QP enc (fun a => v a i j))
    (hw : ∀ i j, QP enc (fun a => w a i j)) (hx : Family enc x) (hy : Family enc y) :
    Family enc (fun a => interpolant (z a) (v a) (w a) (x a) (y a)) := by
  let c (i j : Fin 2) := fun a => E.const (z a i j)*basis i (x a)*basis j (y a) +
    E.const (v a i j)*tangent i (x a)*basis j (y a) +
    E.const (w a i j)*basis i (x a)*tangent j (y a)
  have hc (i j : Fin 2) : Family enc (c i j) :=
    ((((coeff _ (hz i j)).mul (hx.basisF i)).mul (hy.basisF j)).add
      (((coeff _ (hv i j)).mul (hx.tangentF i)).mul (hy.basisF j))).add
      (((coeff _ (hw i j)).mul (hx.basisF i)).mul (hy.tangentF j))
  exact (((hc 0 0).add (hc 0 1)).add ((hc 1 0).add (hc 1 1))).add
    ((lit (-1/4)).mul (((hx.pow 2).mul (((lit 1).sub hx).pow 2)).add
      ((hy.pow 2).mul (((lit 1).sub hy).pow 2))))

theorem patchF (C : α → Circuit) (a b : α → ℤ)
    (ha : QP enc (fun u => (a u:ℚ))) (hb : QP enc (fun u => (b u:ℚ)))
    (hv : ∀ i j : Fin 2, QP enc (fun u => CookLocal.value (C u) (a u+(i:ℕ)) (b u+(j:ℕ))))
    (hg : ∀ i j k : Fin 2, QP enc (fun u => dirQ (CookLocal.direction (C u) (a u+(i:ℕ)) (b u+(j:ℕ))) k)) :
    Family enc (fun u => patch (C u) (a u) (b u) (.var 0) (.var 1)) :=
  interpolantF _ _ _ hv (fun i j => hg i j 0) (fun i j => hg i j 1)
    ((var 0).sub (coeff _ ha)) ((var 1).sub (coeff _ hb))
end Family
end ConstrSOSP.CookHermite
end

section
open OAI.ExactQuantumFactoring.BitStackProgram
open Procedure QAlgorithms.LocalHamiltonian CardinalMatching
namespace ConstrSOSP.CookCodec
abbrev Word := List Bool
abbrev W := (id : Word → Word)
abbrev RPair := prodCode ratCode ratCode
abbrev Args := CircuitEngine.Good × (ℚ × ℚ)
abbrev packing := prodCode CircuitEngine.circuitCode RPair
def raw (a : Args) := encCircuit a.1.1 ++ encRat a.2.1 ++ encRat a.2.2

noncomputable def putNat : Procedure Nat.bits W encBin := by
  let firstWord : Procedure Nat.bits W (fun n => quoteBits (Nat.bits n)) :=
    (quote Nat.bits).result (by intro n; rfl)
  apply (append.comp (firstWord.pair (constant Nat.bits W [false]))).congrFun
  intro n
  simp [Function.comp_apply,quoteBits,encBin]

noncomputable def putInt : Procedure intCode W encInt := by
  let sign : Procedure intCode W (fun n => [decide (n<0)]) := intSign.result (by intro n; rfl)
  apply (append.comp (sign.pair (putNat.comp intAbs))).congrFun
  intro n
  by_cases h : n<0 <;> simp [encInt,h,Function.comp_apply]

noncomputable def putRat : Procedure ratCode W encRat :=
  append.comp ((putInt.comp ratNum).pair (putNat.comp ratDen))

def readRat (w : Word) : ℚ × Word :=
  let a := CircuitEngine.readNat w.tail
  let d := CircuitEngine.readNat a.2
  (mkRat (intOfSign (w.headD false,a.1)) d.1,d.2)

noncomputable def readRatP : Procedure W (prodCode ratCode W) readRat := by
  let a := CircuitEngine.readNatP.comp tail
  let d := CircuitEngine.readNatP.comp ((second Nat.bits W).comp a)
  let z := signedInt.comp (head.pair ((first Nat.bits W).comp a))
  let q := makeRat.comp (z.pair ((first Nat.bits W).comp d))
  exact q.pair ((second Nat.bits W).comp d)

@[simp] theorem readRat_enc (q : ℚ) (w : Word) : readRat (encRat q ++ w) = (q,w) := by
  have h : encRat q ++ w = decide (q.num<0) :: (encBin q.num.natAbs ++ (encBin q.den ++ w)) := by
    by_cases h : q.num<0 <;> simp [encRat,encInt,h,List.append_assoc]
  rw [h]
  simp only [readRat,List.tail_cons,CircuitEngine.readNat_enc,List.headD_cons]
  change (mkRat (intOfSign (intData q.num)) q.den,w) = _
  simp [intOfSign_data]

noncomputable def unpack : Procedure raw packing id := by
  let as := fun a : Args => (a.1,encRat a.2.1 ++ encRat a.2.2)
  let parts := (CircuitEngine.splitP.precompose as).congrEncoding (ec:=raw)
    (by intro a; simp [as,raw,CircuitEngine.front,List.append_assoc]) (by intro b; rfl)
  let c := (first CircuitEngine.circuitCode W).comp parts
  let w := (second CircuitEngine.circuitCode W).comp parts
  let x := readRatP.comp w
  let y := readRatP.comp ((second ratCode W).comp x)
  apply (c.pair (((first ratCode W).comp x).pair ((first ratCode W).comp y))).congrFun
  intro a
  change (a.1, (readRat (encRat a.2.1 ++ encRat a.2.2)).1,
    (readRat (readRat (encRat a.2.1 ++ encRat a.2.2)).2).1) = _
  simp only [readRat_enc]
  rw [← List.append_nil (encRat a.2.2),readRat_enc]
  rfl

variable {α : Type} {ea : α → Word}


private theorem finlist : List.finRange 2 = [0,1] := rfl

theorem putVector {v : α → Fin 2 → ℚ} (p : ∀ i, Nonempty (Procedure ea ratCode (fun a => v a i))) :
    Nonempty (Procedure ea W (fun a => encRatVec 2 (v a))) := by
  obtain ⟨x⟩ := p 0
  obtain ⟨y⟩ := p 1
  let xy := append.comp ((putRat.comp x).pair (putRat.comp y))
  refine ⟨(append.comp ((constant ea W (encBin 2)).pair xy)).congrFun ?_⟩
  intro a
  simp [encRatVec,finlist,Function.comp_apply]

theorem putMatrix {v : α → Fin 2 → Fin 2 → ℚ}
    (p : ∀ i j, Nonempty (Procedure ea ratCode (fun a => v a i j))) :
    Nonempty (Procedure ea W (fun a => encRatMatrix 2 (v a))) := by
  have rows (i : Fin 2) : Nonempty (Procedure ea W (fun a => encRat (v a i 0) ++ encRat (v a i 1))) := by
    obtain ⟨x⟩ := p i 0
    obtain ⟨y⟩ := p i 1
    exact ⟨append.comp ((putRat.comp x).pair (putRat.comp y))⟩
  obtain ⟨x⟩ := rows 0
  obtain ⟨y⟩ := rows 1
  let xy := append.comp (x.pair y)
  refine ⟨(append.comp ((constant ea W (encBin 2)).pair xy)).congrFun ?_⟩
  intro a
  simp [encRatMatrix,finlist,Function.comp_apply]
end ConstrSOSP.CookCodec
end

section
open OAI.ExactQuantumFactoring.BitStackProgram
open Procedure
namespace ConstrSOSP.CookCoords
set_option autoImplicit false
variable {α β : Type} {ea : α → List Bool}
abbrev EncodedMapExists {Input Output : Type} (inputCode : Input → List Bool)
    (outputCode : Output → List Bool) (value : Input → Output) : Prop :=
  Nonempty (OAI.ExactQuantumFactoring.BitStackProgram.Procedure inputCode outputCode value)

noncomputable def floorP : Procedure ratCode intCode Int.floor := by
  let n := ratNum
  let d := ratDen
  let a := intAbs.comp n
  let one := constant ratCode Nat.bits 1
  let q := binaryDiv.comp (a.pair d)
  let p := binaryDiv.comp ((binarySub.comp (a.pair one)).pair d)
  let negative := intNeg.comp (natToInt.comp (binaryAdd.comp (p.pair one)))
  apply (conditional (intSign.comp n) negative (natToInt.comp q)).congrFun
  intro r
  change (if decide (r.num<0) then -(((((r.num.natAbs-1)/r.den)+1:ℕ):ℤ)) else ((r.num.natAbs/r.den:ℕ):ℤ)) = _
  rw [Rat.floor_def']
  have hd := r.den_nz
  generalize r.num = z
  generalize h : r.den = d at *
  cases d with
  | zero => contradiction
  | succ d =>
    cases z with
    | ofNat z => rfl
    | negSucc z =>
      rw [Int.negSucc_ediv_ofNat_succ]
      have hn : Int.negSucc z < 0 := Int.negSucc_lt_zero z
      simp only [hn,decide_true,ite_true,Int.natAbs_negSucc,Nat.succ_sub_one]
      change -((↑(z/(d+1)+1 : ℕ)):ℤ) = Int.negSucc (z/(d+1))
      generalize z/(d+1) = t
      omega

noncomputable def minZ : Procedure (prodCode intCode intCode) intCode (fun x => min x.1 x.2) := by
  let a := first intCode intCode
  let b := second intCode intCode
  apply (conditional (intSign.comp (intSub.comp (a.pair b))) a b).congrFun
  intro x
  change (if decide (x.1-x.2<0) then x.1 else x.2) = _
  by_cases h : x.1<x.2 <;> simp_all [min_def] <;> omega

noncomputable def maxZ : Procedure (prodCode intCode intCode) intCode (fun x => max x.1 x.2) := by
  let a := first intCode intCode
  let b := second intCode intCode
  apply (conditional (intSign.comp (intSub.comp (a.pair b))) b a).congrFun
  intro x
  change (if decide (x.1-x.2<0) then x.2 else x.1) = _
  by_cases h : x.1<x.2 <;> simp_all [max_def] <;> omega

theorem idxP {lo hi : α → ℤ} {q : α → ℚ} (pl : EncodedMapExists ea intCode lo) (ph : EncodedMapExists ea intCode hi)
    (pq : EncodedMapExists ea ratCode q) : EncodedMapExists ea intCode (fun u => CookEval.idxQ (lo u) (hi u) (q u)) := by
  obtain ⟨l⟩ := pl; obtain ⟨h⟩ := ph; obtain ⟨r⟩ := pq
  let cap := intSub.comp (h.pair (constant ea intCode 1))
  exact ⟨maxZ.comp (l.pair (minZ.comp (cap.pair (floorP.comp r))))⟩

noncomputable def reciprocal : Procedure ratCode ratCode Inv.inv := by
  let n := ratNum
  let d := ratDen
  let num := signedInt.comp ((intSign.comp n).pair d)
  apply (makeRat.comp (num.pair (intAbs.comp n))).congrFun
  intro r
  change mkRat (intOfSign (decide (r.num < 0),r.den)) r.num.natAbs = r⁻¹
  rw [Rat.mkRat_eq_div]
  conv_rhs => rw [← Rat.num_div_den r,inv_div]
  by_cases h : r.num<0
  · have hz : (r.num : ℚ) = -((r.num.natAbs : ℕ) : ℚ) := by
      exact_mod_cast Int.eq_neg_natAbs_of_nonpos h.le
    simp only [intOfSign,h,decide_true,ite_true,Int.cast_neg,Int.cast_natCast]
    rw [hz,div_neg,neg_div]
  · have hz : ((r.num.natAbs : ℕ) : ℚ) = (r.num : ℚ) := by
      have hz : (r.num.natAbs : ℤ) = r.num := Int.natAbs_of_nonneg (le_of_not_gt h)
      exact (Int.cast_natCast (R:=ℚ) _).symm.trans (congrArg (fun z : ℤ => (z : ℚ)) hz)
    simp only [intOfSign,h,decide_false,Bool.false_eq_true,ite_false,Int.cast_natCast,hz]

theorem constP (eb : β → List Bool) (b : β) : EncodedMapExists ea eb (fun _ => b) := ⟨constant ea eb b⟩
theorem addZ {f g : α → ℤ} (p : EncodedMapExists ea intCode f) (q : EncodedMapExists ea intCode g) : EncodedMapExists ea intCode (fun a => f a + g a) := by
  obtain ⟨p⟩ := p; obtain ⟨q⟩ := q; exact ⟨intAdd.comp (p.pair q)⟩
theorem qZ {f : α → ℤ} (p : EncodedMapExists ea intCode f) : EncodedMapExists ea ratCode (fun a => (f a:ℚ)) := by
  obtain ⟨p⟩ := p; exact ⟨intToRat.comp p⟩
theorem subQ {f g : α → ℚ} (p : EncodedMapExists ea ratCode f) (q : EncodedMapExists ea ratCode g) : EncodedMapExists ea ratCode (fun a => f a - g a) := by
  obtain ⟨p⟩ := p; obtain ⟨q⟩ := q; exact ⟨ratSub.comp (p.pair q)⟩
theorem mulQ {f g : α → ℚ} (p : EncodedMapExists ea ratCode f) (q : EncodedMapExists ea ratCode g) : EncodedMapExists ea ratCode (fun a => f a * g a) := by
  obtain ⟨p⟩ := p; obtain ⟨q⟩ := q; exact ⟨ratMul.comp (p.pair q)⟩
theorem powQ {f : α → ℚ} (p : EncodedMapExists ea ratCode f) (n : ℕ) : EncodedMapExists ea ratCode (fun a => (f a)^n) := by
  induction n with
  | zero => simpa only [pow_zero] using constP (ea:=ea) ratCode 1
  | succ n ih => simpa only [pow_succ] using mulQ ih p
theorem invQ {f : α → ℚ} (p : EncodedMapExists ea ratCode f) : EncodedMapExists ea ratCode (fun a => (f a)⁻¹) := by
  obtain ⟨p⟩ := p; exact ⟨reciprocal.comp p⟩
end ConstrSOSP.CookCoords
end

section
open OAI.ExactQuantumFactoring.BitStackProgram Procedure
namespace ConstrSOSP.CookGridProc
open CookCoords CookCodec CookHermite CookEval
set_option autoImplicit false

abbrev CE := CircuitEngine.circuitCode
abbrev ArgC := CircuitEngine.Good × (ℤ × ℤ)
abbrev encC := prodCode CE (prodCode intCode intCode)
def circ (a : Args) := a.1.1
abbrev GridIntegerMap (f : Args → ℤ) : Prop :=
  Nonempty (Procedure packing intCode f)
abbrev GridRationalMap (f : Args → ℚ) : Prop :=
  Nonempty (Procedure packing ratCode f)

structure CornerOps : Prop where
  value : CookCoords.EncodedMapExists encC ratCode (fun a : ArgC => CookLocal.value a.1.1 a.2.1 a.2.2)
  slope : ∀ k : Fin 2, CookCoords.EncodedMapExists encC ratCode (fun a : ArgC => CookExpr.dirQ (CookLocal.direction a.1.1 a.2.1 a.2.2) k)

def Jets (f : Args → DataQ) : Prop :=
  GridRationalMap (fun a => (f a).value) ∧ (∀ i, GridRationalMap (fun a => (f a).grad i)) ∧ ∀ i j, GridRationalMap (fun a => (f a).hess i j)

noncomputable def circuitP : Procedure packing CE (fun a : Args => a.1) := first CE RPair

theorem grid (co : CornerOps) (lo hi : Args → ℤ) (s : Args → Fin 2 → ℚ)
    (hl : GridIntegerMap lo) (hh : GridIntegerMap hi) (hs : ∀ i, GridRationalMap (fun a => s a i)) :
    Jets (fun a => runGrid (circ a) (lo a) (hi a) (s a)) := by
  let a := fun u => idxQ (lo u) (hi u) (s u 0)
  let b := fun u => idxQ (lo u) (hi u) (s u 1)
  have ax : GridIntegerMap a := idxP hl hh (hs 0)
  have by' : GridIntegerMap b := idxP hl hh (hs 1)
  let corner := fun (i j : Fin 2) (u : Args) => (u.1, a u+(i:ℕ), b u+(j:ℕ))
  have cp (i j : Fin 2) : CookCoords.EncodedMapExists packing encC (corner i j) := by
    obtain ⟨x⟩ := addZ ax (constP intCode ((i:ℕ):ℤ))
    obtain ⟨y⟩ := addZ by' (constP intCode ((j:ℕ):ℤ))
    exact ⟨circuitP.pair (x.pair y)⟩
  have uv (i j : Fin 2) := (co.value.some.comp (cp i j).some)
  have ug (i j k : Fin 2) := ((co.slope k).some.comp (cp i j).some)
  have e := Family.patchF circ a b (qZ ax) (qZ by') (fun i j => ⟨uv i j⟩) (fun i j k => ⟨ug i j k⟩)
  exact ⟨e.evaluate s hs,fun i => (e.derivative i).evaluate s hs,
    fun i j => ((e.derivative j).derivative i).evaluate s hs⟩

def point (a : Args) := ![a.2.1,a.2.2]
theorem pointP (i : Fin 2) : GridRationalMap (fun a => point a i) := by
  let z := second CE RPair
  fin_cases i
  · exact ⟨(first ratCode ratCode).comp z⟩
  · exact ⟨(second ratCode ratCode).comp z⟩

noncomputable def gridNat : Procedure packing Nat.bits (fun a => gridN (circ a).n) := by
  let p := CircuitEngine.powP.comp circuitP
  let m := binaryMul.comp ((constant packing Nat.bits 6).pair p)
  exact binaryAdd.comp (m.pair (constant packing Nat.bits 6))

noncomputable def marginNat : Procedure packing Nat.bits (fun a => frameM (circ a).n) :=
  binaryDiv.comp (gridNat.pair (constant packing Nat.bits 8))
noncomputable def scaleNat : Procedure packing Nat.bits (fun a => frameS (circ a).n) :=
  binaryAdd.comp (gridNat.pair (binaryMul.comp ((constant packing Nat.bits 2).pair marginNat)))

theorem baseP (co : CornerOps) : Jets (fun a => base (circ a) a.2.1 a.2.2) :=
  grid co _ _ point (constP intCode 0) ⟨natToInt.comp gridNat⟩ pointP

theorem normalizedP (co : CornerOps) : Jets (fun a => normalized (circ a) a.2.1 a.2.2) := by
  let S := fun a => (frameS (circ a).n : ℚ)
  let m := fun a => (frameM (circ a).n : ℚ)
  let K := fun a => (c0*(gridN (circ a).n : ℚ)^4)⁻¹
  have sp : GridRationalMap S := ⟨natToRat.comp scaleNat⟩
  have mp : GridRationalMap m := ⟨natToRat.comp marginNat⟩
  have kp : GridRationalMap K := invQ (mulQ (constP ratCode c0) (powQ ⟨natToRat.comp gridNat⟩ 4))
  let z := fun a i => S a * point a i - m a
  have zs (i : Fin 2) : GridRationalMap (fun a => z a i) := subQ (mulQ sp (pointP i)) mp
  let lo := fun a => -(frameM (circ a).n : ℤ)
  let hi := fun a => (gridN (circ a).n : ℤ) + (frameM (circ a).n : ℤ)
  have lp : GridIntegerMap lo := ⟨intNeg.comp (natToInt.comp marginNat)⟩
  have hp : GridIntegerMap hi := addZ ⟨natToInt.comp gridNat⟩ ⟨natToInt.comp marginNat⟩
  obtain ⟨v,g,h⟩ := grid co lo hi z lp hp zs
  exact ⟨mulQ kp v,fun i => mulQ (mulQ kp sp) (g i),fun i j => mulQ (mulQ (mulQ kp sp) sp) (h i j)⟩
end ConstrSOSP.CookGridProc
end

section
open QAlgorithms.LocalHamiltonian CardinalMatching
namespace ConstrSOSP.CookWitness
open CookGridProc CookCodec CookEval

def Computes (f : Circuit → (Fin 2 → ℝ) → ℝ) :=
  ∃ F G H : List Bool → List Bool,
    CookPvsNP.PolyTimeComputable F ∧ CookPvsNP.PolyTimeComputable G ∧ CookPvsNP.PolyTimeComputable H ∧
    ∀ C : Circuit, C.WF → ∀ x y : ℚ,
      (∃ r : ℚ, F (encCircuit C ++ encRat x ++ encRat y) = encRat r ∧
        (r : ℝ) = f C ![(x : ℝ),(y : ℝ)]) ∧
      (∃ g : Fin 2 → ℚ, G (encCircuit C ++ encRat x ++ encRat y) = encRatVec 2 g ∧
        ∀ i, (g i : ℝ) = gradVec (f C) ![(x : ℝ),(y : ℝ)] i) ∧
      (∃ h : Fin 2 → Fin 2 → ℚ, H (encCircuit C ++ encRat x ++ encRat y) = encRatMatrix 2 h ∧
        ∀ i j, (h i j : ℝ) = hessMat (f C) ![(x : ℝ),(y : ℝ)] i j)

theorem witnesses (eval : Circuit → ℚ → ℚ → DataQ) (f : Circuit → (Fin 2 → ℝ) → ℝ)
    (hj : Jets (fun a => eval (circ a) a.2.1 a.2.2))
    (he : ∀ C x y, Correct (eval C x y) (f C) ![(x : ℝ),(y : ℝ)]) : Computes f := by
  obtain ⟨⟨v⟩,g,h⟩ := hj
  obtain ⟨gp⟩ := putVector g
  obtain ⟨hp⟩ := putMatrix h
  obtain ⟨F,Fp,Fs⟩ := CookProcedure.extend ((putRat.comp v).comp unpack)
  obtain ⟨G,Gp,Gs⟩ := CookProcedure.extend (gp.comp unpack)
  obtain ⟨H,Hp,Hs⟩ := CookProcedure.extend (hp.comp unpack)
  refine ⟨F,G,H,Fp,Gp,Hp,?_⟩
  intro C wf x y
  let a : Args := (⟨C,wf⟩,x,y)
  exact ⟨⟨(eval C x y).value, Fs a, (he C x y).1⟩,
    ⟨(eval C x y).grad, Gs a, (he C x y).2.1⟩,
    ⟨(eval C x y).hess, Hs a, (he C x y).2.2⟩⟩

theorem grid (co : CornerOps) : Computes fGrid := witnesses base fGrid (baseP co) base_correct
theorem frame (co : CornerOps) : Computes Fnorm := witnesses normalized Fnorm (normalizedP co) normalized_correct
end ConstrSOSP.CookWitness
end

section
open OAI.ExactQuantumFactoring.BitStackProgram
open Procedure
namespace ConstrSOSP.CornerProc

abbrev W := {c : Circuit // c.WF}
abbrev Arg := W × (ℤ × ℤ)
def cw : W → List Bool := fun c => encCircuit c.1
def enc := prodCode cw (prodCode intCode intCode)
def pC (v : Arg) := v.1.1
def px (v : Arg) := v.2.1
def py (v : Arg) := v.2.2
abbrev P {β : Type} (eb : β → List Bool) (f : Arg → β) := Nonempty (Procedure enc eb f)
abbrev ZP := P intCode
abbrev NP := P Nat.bits
noncomputable def truth (p : Prop) : Bool := @decide p (Classical.propDecidable p)
abbrev BP (p : Arg → Prop) := P boolCode (fun x => truth (p x))

theorem constantP {β : Type} (eb : β → List Bool) (b : β) : P eb (fun _ => b) := ⟨constant enc eb b⟩
theorem pxP : ZP px := ⟨(first intCode intCode).comp (second cw (prodCode intCode intCode))⟩
theorem pyP : ZP py := ⟨(second intCode intCode).comp (second cw (prodCode intCode intCode))⟩
theorem addP {a b : Arg → ℤ} (ha : ZP a) (hb : ZP b) : ZP (fun v => a v+b v) := by
  obtain ⟨a'⟩ := ha; obtain ⟨b'⟩ := hb; exact ⟨intAdd.comp (a'.pair b')⟩
theorem subP {a b : Arg → ℤ} (ha : ZP a) (hb : ZP b) : ZP (fun v => a v-b v) := by
  obtain ⟨a'⟩ := ha; obtain ⟨b'⟩ := hb; exact ⟨intSub.comp (a'.pair b')⟩
theorem mulP {a b : Arg → ℤ} (ha : ZP a) (hb : ZP b) : ZP (fun v => a v*b v) := by
  obtain ⟨a'⟩ := ha; obtain ⟨b'⟩ := hb; exact ⟨intMul.comp (a'.pair b')⟩
theorem castP {a : Arg → ℕ} (ha : NP a) : ZP (fun v => (a v:ℤ)) := by
  obtain ⟨a'⟩ := ha; exact ⟨natToInt.comp a'⟩
theorem natP {a : Arg → ℤ} (ha : ZP a) : NP (fun v => (a v).toNat) := by
  obtain ⟨p⟩ := ha
  apply Nonempty.intro
  apply (conditional (intSign.comp p) (constant enc Nat.bits 0) (intAbs.comp p)).congrFun
  intro v; change (if decide (a v < 0) then 0 else (a v).natAbs) = _
  split <;> simp_all <;> omega

theorem divSixP {a : Arg → ℤ} (ha : ZP a) : ZP (fun v => a v/6) := by
  obtain ⟨p⟩ := ha
  let ab := intAbs.comp p
  let div := fun {f : Arg → ℕ} (b : Procedure enc Nat.bits f) =>
    natToInt.comp (binaryDiv.comp (b.pair (constant enc Nat.bits 6)))
  apply Nonempty.intro
  apply (conditional (intSign.comp p) (intNeg.comp (div (binaryAdd.comp (ab.pair (constant enc Nat.bits 5))))) (div ab)).congrFun
  intro w; change (if decide (a w < 0) then -((((a w).natAbs+5)/6:ℕ):ℤ) else (((a w).natAbs/6:ℕ):ℤ)) = _
  by_cases neg : a w < 0
  · simp [neg, abs_of_neg neg] <;> omega
  · simp [neg, abs_of_nonneg (le_of_not_gt neg)] <;> omega

theorem ltP {a b : Arg → ℤ} (ha : ZP a) (hb : ZP b) : BP (fun v => a v < b v) := by
  obtain ⟨p⟩ := subP ha hb
  exact ⟨(intSign.comp p).congrFun (by intro v; simp [truth,Function.comp_apply,sub_neg])⟩
theorem notP {a : Arg → Prop} (h : BP a) : BP (fun v => ¬a v) := by
  obtain ⟨p⟩ := h; exact ⟨(boolNot.comp p).congrFun (by intro v; simp [truth,Function.comp_apply])⟩
theorem andP {a b : Arg → Prop} (ha : BP a) (hb : BP b) : BP (fun v => a v ∧ b v) := by
  obtain ⟨p⟩ := ha; obtain ⟨q⟩ := hb
  exact ⟨(boolAnd.comp (p.pair q)).congrFun (by intro v; by_cases h : a v <;> by_cases j : b v <;> simp [truth,Function.comp_apply,h,j])⟩
theorem orP {a b : Arg → Prop} (ha : BP a) (hb : BP b) : BP (fun v => a v ∨ b v) := by
  obtain ⟨p⟩ := ha; obtain ⟨q⟩ := hb
  exact ⟨(boolOr.comp (p.pair q)).congrFun (by intro v; by_cases h : a v <;> by_cases j : b v <;> simp [truth,Function.comp_apply,h,j])⟩
theorem leP {a b : Arg → ℤ} (ha : ZP a) (hb : ZP b) : BP (fun v => a v ≤ b v) := by
  simpa only [not_lt] using notP (ltP hb ha)
theorem eqP {a b : Arg → ℤ} (ha : ZP a) (hb : ZP b) : BP (fun v => a v = b v) := by
  simpa only [le_antisymm_iff] using andP (leP ha hb) (leP hb ha)
theorem selP {β : Type} {eb : β → List Bool} {a b : Arg → β} {p : Arg → Prop} [DecidablePred p]
    (hp : BP p) (ha : P eb a) (hb : P eb b) : P eb (fun v => if p v then a v else b v) := by
  obtain ⟨t⟩ := hp; obtain ⟨x⟩ := ha; obtain ⟨y⟩ := hb
  exact ⟨(conditional t x y).congrFun (by intro v; simp [truth])⟩
theorem minP {a b : Arg → ℤ} (ha : ZP a) (hb : ZP b) : ZP (fun v => min (a v) (b v)) := by
  simpa only [min_def] using selP (leP ha hb) ha hb
theorem maxP {a b : Arg → ℤ} (ha : ZP a) (hb : ZP b) : ZP (fun v => max (a v) (b v)) := by
  simpa only [max_def] using selP (leP ha hb) hb ha

abbrev AppProc := Nonempty (Procedure (prodCode cw Nat.bits) Nat.bits (fun x : W × ℕ => x.1.1.app x.2))
abbrev PowProc := Nonempty (Procedure cw Nat.bits (fun x : W => 2^x.1.n))
theorem appP (mach : AppProc) {a : Arg → ℕ} (h : NP a) : NP (fun v => (pC v).app (a v)) := by
  obtain ⟨m⟩ := mach; obtain ⟨p⟩ := h; exact ⟨m.comp ((first cw (prodCode intCode intCode)).pair p)⟩
theorem powP (mach : PowProc) : NP (fun v => 2^(pC v).n) := by
  obtain ⟨m⟩ := mach; exact ⟨m.comp (first cw (prodCode intCode intCode))⟩
end ConstrSOSP.CornerProc
end

section
open OAI.ExactQuantumFactoring.BitStackProgram
open Procedure
namespace ConstrSOSP.CornerProc
noncomputable section
open Classical

private theorem leNat {a b : Arg → ℕ} (ha : NP a) (hb : NP b) : BP (fun v => a v ≤ b v) := by
  simpa using leP (castP ha) (castP hb)
private theorem ltNat {a b : Arg → ℕ} (ha : NP a) (hb : NP b) : BP (fun v => a v < b v) := by
  simpa using ltP (castP ha) (castP hb)
private theorem eqNat {a b : Arg → ℕ} (ha : NP a) (hb : NP b) : BP (fun v => a v = b v) := by
  simpa using eqP (castP ha) (castP hb)

private theorem powerZ (pw : PowProc) : ZP (fun v => (2:ℤ)^(pC v).n) := by
  simpa using castP (powP pw)
private theorem nP (pw : PowProc) : ZP (fun v => (gridN (pC v).n:ℤ)) := by
  simpa [gridN] using addP (mulP (constantP intCode 6) (castP (powP pw))) (constantP intCode 6)
private theorem clampedP (pw : PowProc) {q : Arg → ℤ} (hq : ZP q) : ZP (fun v => CookLocal.clamped (pC v) (q v)) :=
  minP (nP pw) (maxP (constantP intCode 0) hq)
private theorem columnP (m : AppProc) (pw : PowProc) {q : Arg → ℕ} (hq : NP q) :
    BP (fun v => InColumns (pC v) (q v)) :=
  andP (leNat (constantP Nat.bits 1) hq) (andP (leNat hq (powP pw)) (notP (eqNat (appP m hq) hq)))
private theorem solutionP (m : AppProc) (pw : PowProc) {q : Arg → ℕ} (hq : NP q) :
    BP (fun v => InSolutions (pC v) (q v)) :=
  andP (leNat (constantP Nat.bits 1) hq) (andP (leNat hq (powP pw))
    (orP (ltNat (appP m hq) hq) (andP (ltNat hq (appP m hq)) (eqNat (appP m (appP m hq)) (appP m hq)))))

private theorem boundedP {a : Arg → ℤ} (ha : ZP a) (p : Arg → ℕ → Prop)
    (h : ∀ q : Arg → ℕ, NP q → BP (fun w => p w (q w))) :
    BP (fun w => ∃ k ∈ CookLocal.candidates (a w), p w k) := by
  have f := divSixP ha
  have t := orP (h _ (natP f)) (h _ (natP (addP f (constantP intCode 1))))
  simpa [CookLocal.candidates] using t

private abbrev ax (w : Arg) := CookLocal.clamped (pC w) (px w)
private abbrev ay (w : Arg) := CookLocal.clamped (pC w) (py w)

open CookLocal (candidates)

private theorem clcolour0b0 (m : AppProc) (pw : PowProc) :
    BP (fun w => (∃ k ∈ candidates (ax w), InColumns (pC w) k ∧ (6 * k - 3 : ℤ) ≤ (ax w) ∧ (ax w) ≤ (6 * k - 1 : ℤ) ∧ 3 ≤ (ay w) ∧ (ay w) ≤ (6 * k + 2 : ℤ))) := by
  apply boundedP (clampedP pw pxP) (fun w k => InColumns (pC w) k ∧ (6 * k - 3 : ℤ) ≤ (ax w) ∧ (ax w) ≤ (6 * k - 1 : ℤ) ∧ 3 ≤ (ay w) ∧ (ay w) ≤ (6 * k + 2 : ℤ))
  intro k hk
  exact (andP (columnP m pw hk) (andP (leP (subP (mulP (constantP intCode 6) (castP hk)) (constantP intCode 3)) (clampedP pw pxP)) (andP (leP (clampedP pw pxP) (subP (mulP (constantP intCode 6) (castP hk)) (constantP intCode 1))) (andP (leP (constantP intCode 3) (clampedP pw pyP)) (leP (clampedP pw pyP) (addP (mulP (constantP intCode 6) (castP hk)) (constantP intCode 2)))))))

private theorem clcolour0b1 (m : AppProc) (pw : PowProc) :
    BP (fun w => (∃ k ∈ candidates (ax w), InColumns (pC w) k ∧ (ax w) = (6 * k - 2 : ℤ) ∧ (ay w) = 2)) := by
  apply boundedP (clampedP pw pxP) (fun w k => InColumns (pC w) k ∧ (ax w) = (6 * k - 2 : ℤ) ∧ (ay w) = 2)
  intro k hk
  exact (andP (columnP m pw hk) (andP (eqP (clampedP pw pxP) (subP (mulP (constantP intCode 6) (castP hk)) (constantP intCode 2))) (eqP (clampedP pw pyP) (constantP intCode 2))))

private theorem clcolour0b2 (m : AppProc) (pw : PowProc) :
    BP (fun w => (∃ k ∈ candidates (ax w), 1 ≤ k ∧ k ≤ 2 ^ (pC w).n ∧ k < (pC w).app k ∧ InColumns (pC w) ((pC w).app k) ∧ (6 * k : ℤ) ≤ (ax w) ∧ (ax w) ≤ (6 * k + 2 : ℤ) ∧ (6 * k + 1 : ℤ) ≤ (ay w) ∧ (ay w) ≤ (6 * k + 2 : ℤ))) := by
  apply boundedP (clampedP pw pxP) (fun w k => 1 ≤ k ∧ k ≤ 2 ^ (pC w).n ∧ k < (pC w).app k ∧ InColumns (pC w) ((pC w).app k) ∧ (6 * k : ℤ) ≤ (ax w) ∧ (ax w) ≤ (6 * k + 2 : ℤ) ∧ (6 * k + 1 : ℤ) ≤ (ay w) ∧ (ay w) ≤ (6 * k + 2 : ℤ))
  intro k hk
  exact (andP (leNat (constantP Nat.bits 1) hk) (andP (leNat hk (powP pw)) (andP (ltNat hk (appP m hk)) (andP (columnP m pw (appP m hk)) (andP (leP (mulP (constantP intCode 6) (castP hk)) (clampedP pw pxP)) (andP (leP (clampedP pw pxP) (addP (mulP (constantP intCode 6) (castP hk)) (constantP intCode 2))) (andP (leP (addP (mulP (constantP intCode 6) (castP hk)) (constantP intCode 1)) (clampedP pw pyP)) (leP (clampedP pw pyP) (addP (mulP (constantP intCode 6) (castP hk)) (constantP intCode 2))))))))))

private theorem clcolour0b3 (m : AppProc) (pw : PowProc) :
    BP (fun w => (∃ k ∈ candidates (ax w), ∃ l ∈ candidates (ay w), 1 ≤ k ∧ k ≤ 2 ^ (pC w).n ∧ InColumns (pC w) l ∧ InColumns (pC w) ((pC w).app l) ∧ k < (pC w).app l ∧ l < k ∧ (6 * k + 1 : ℤ) ≤ (ax w) ∧ (ax w) ≤ (6 * k + 2 : ℤ) ∧ (6 * l + 1 : ℤ) ≤ (ay w) ∧ (ay w) ≤ (6 * l + 2 : ℤ))) := by
  apply boundedP (clampedP pw pxP) (fun w k => ∃ l ∈ candidates (ay w), 1 ≤ k ∧ k ≤ 2 ^ (pC w).n ∧ InColumns (pC w) l ∧ InColumns (pC w) ((pC w).app l) ∧ k < (pC w).app l ∧ l < k ∧ (6 * k + 1 : ℤ) ≤ (ax w) ∧ (ax w) ≤ (6 * k + 2 : ℤ) ∧ (6 * l + 1 : ℤ) ≤ (ay w) ∧ (ay w) ≤ (6 * l + 2 : ℤ))
  intro k hk
  apply boundedP (clampedP pw pyP) (fun w l => 1 ≤ (k w) ∧ (k w) ≤ 2 ^ (pC w).n ∧ InColumns (pC w) l ∧ InColumns (pC w) ((pC w).app l) ∧ (k w) < (pC w).app l ∧ l < (k w) ∧ (6 * (k w) + 1 : ℤ) ≤ (ax w) ∧ (ax w) ≤ (6 * (k w) + 2 : ℤ) ∧ (6 * l + 1 : ℤ) ≤ (ay w) ∧ (ay w) ≤ (6 * l + 2 : ℤ))
  intro l hl
  exact (andP (leNat (constantP Nat.bits 1) hk) (andP (leNat hk (powP pw)) (andP (columnP m pw hl) (andP (columnP m pw (appP m hl)) (andP (ltNat hk (appP m hl)) (andP (ltNat hl hk) (andP (leP (addP (mulP (constantP intCode 6) (castP hk)) (constantP intCode 1)) (clampedP pw pxP)) (andP (leP (clampedP pw pxP) (addP (mulP (constantP intCode 6) (castP hk)) (constantP intCode 2))) (andP (leP (addP (mulP (constantP intCode 6) (castP hl)) (constantP intCode 1)) (clampedP pw pyP)) (leP (clampedP pw pyP) (addP (mulP (constantP intCode 6) (castP hl)) (constantP intCode 2))))))))))))

private theorem clcolour0b4 (m : AppProc) (pw : PowProc) :
    BP (fun w => (∃ k ∈ candidates (ax w), ∃ l ∈ candidates (ay w), 1 ≤ k ∧ k ≤ 2 ^ (pC w).n ∧ ¬ InColumns (pC w) k ∧ InColumns (pC w) l ∧ InColumns (pC w) ((pC w).app l) ∧ k < (pC w).app l ∧ l < k ∧ (6 * k - 3 : ℤ) ≤ (ax w) ∧ (ax w) ≤ (6 * k + 2 : ℤ) ∧ (6 * l + 1 : ℤ) ≤ (ay w) ∧ (ay w) ≤ (6 * l + 2 : ℤ))) := by
  apply boundedP (clampedP pw pxP) (fun w k => ∃ l ∈ candidates (ay w), 1 ≤ k ∧ k ≤ 2 ^ (pC w).n ∧ ¬ InColumns (pC w) k ∧ InColumns (pC w) l ∧ InColumns (pC w) ((pC w).app l) ∧ k < (pC w).app l ∧ l < k ∧ (6 * k - 3 : ℤ) ≤ (ax w) ∧ (ax w) ≤ (6 * k + 2 : ℤ) ∧ (6 * l + 1 : ℤ) ≤ (ay w) ∧ (ay w) ≤ (6 * l + 2 : ℤ))
  intro k hk
  apply boundedP (clampedP pw pyP) (fun w l => 1 ≤ (k w) ∧ (k w) ≤ 2 ^ (pC w).n ∧ ¬ InColumns (pC w) (k w) ∧ InColumns (pC w) l ∧ InColumns (pC w) ((pC w).app l) ∧ (k w) < (pC w).app l ∧ l < (k w) ∧ (6 * (k w) - 3 : ℤ) ≤ (ax w) ∧ (ax w) ≤ (6 * (k w) + 2 : ℤ) ∧ (6 * l + 1 : ℤ) ≤ (ay w) ∧ (ay w) ≤ (6 * l + 2 : ℤ))
  intro l hl
  exact (andP (leNat (constantP Nat.bits 1) hk) (andP (leNat hk (powP pw)) (andP (notP (columnP m pw hk)) (andP (columnP m pw hl) (andP (columnP m pw (appP m hl)) (andP (ltNat hk (appP m hl)) (andP (ltNat hl hk) (andP (leP (subP (mulP (constantP intCode 6) (castP hk)) (constantP intCode 3)) (clampedP pw pxP)) (andP (leP (clampedP pw pxP) (addP (mulP (constantP intCode 6) (castP hk)) (constantP intCode 2))) (andP (leP (addP (mulP (constantP intCode 6) (castP hl)) (constantP intCode 1)) (clampedP pw pyP)) (leP (clampedP pw pyP) (addP (mulP (constantP intCode 6) (castP hl)) (constantP intCode 2)))))))))))))

private theorem clcolour0 (m : AppProc) (pw : PowProc) : BP (fun w => (∃ k ∈ candidates (ax w), InColumns (pC w) k ∧ (6 * k - 3 : ℤ) ≤ (ax w) ∧ (ax w) ≤ (6 * k - 1 : ℤ) ∧ 3 ≤ (ay w) ∧ (ay w) ≤ (6 * k + 2 : ℤ)) ∨ (∃ k ∈ candidates (ax w), InColumns (pC w) k ∧ (ax w) = (6 * k - 2 : ℤ) ∧ (ay w) = 2) ∨ (∃ k ∈ candidates (ax w), 1 ≤ k ∧ k ≤ 2 ^ (pC w).n ∧ k < (pC w).app k ∧ InColumns (pC w) ((pC w).app k) ∧ (6 * k : ℤ) ≤ (ax w) ∧ (ax w) ≤ (6 * k + 2 : ℤ) ∧ (6 * k + 1 : ℤ) ≤ (ay w) ∧ (ay w) ≤ (6 * k + 2 : ℤ)) ∨ (∃ k ∈ candidates (ax w), ∃ l ∈ candidates (ay w), 1 ≤ k ∧ k ≤ 2 ^ (pC w).n ∧ InColumns (pC w) l ∧ InColumns (pC w) ((pC w).app l) ∧ k < (pC w).app l ∧ l < k ∧ (6 * k + 1 : ℤ) ≤ (ax w) ∧ (ax w) ≤ (6 * k + 2 : ℤ) ∧ (6 * l + 1 : ℤ) ≤ (ay w) ∧ (ay w) ≤ (6 * l + 2 : ℤ)) ∨ (∃ k ∈ candidates (ax w), ∃ l ∈ candidates (ay w), 1 ≤ k ∧ k ≤ 2 ^ (pC w).n ∧ ¬ InColumns (pC w) k ∧ InColumns (pC w) l ∧ InColumns (pC w) ((pC w).app l) ∧ k < (pC w).app l ∧ l < k ∧ (6 * k - 3 : ℤ) ≤ (ax w) ∧ (ax w) ≤ (6 * k + 2 : ℤ) ∧ (6 * l + 1 : ℤ) ≤ (ay w) ∧ (ay w) ≤ (6 * l + 2 : ℤ))) :=
  (orP (clcolour0b0 m pw) (orP (clcolour0b1 m pw) (orP (clcolour0b2 m pw) (orP (clcolour0b3 m pw) (clcolour0b4 m pw)))))

private theorem clcolour1b0 (m : AppProc) (pw : PowProc) :
    BP (fun w => (∃ k ∈ candidates (ax w), InColumns (pC w) k ∧ (6 * k - 1 : ℤ) ≤ (ax w) ∧ (ax w) ≤ (6 * k + 1 : ℤ) ∧ (ay w) = 2)) := by
  apply boundedP (clampedP pw pxP) (fun w k => InColumns (pC w) k ∧ (6 * k - 1 : ℤ) ≤ (ax w) ∧ (ax w) ≤ (6 * k + 1 : ℤ) ∧ (ay w) = 2)
  intro k hk
  exact (andP (columnP m pw hk) (andP (leP (subP (mulP (constantP intCode 6) (castP hk)) (constantP intCode 1)) (clampedP pw pxP)) (andP (leP (clampedP pw pxP) (addP (mulP (constantP intCode 6) (castP hk)) (constantP intCode 1))) (eqP (clampedP pw pyP) (constantP intCode 2)))))

private theorem clcolour1b1 (m : AppProc) (pw : PowProc) :
    BP (fun w => (∃ k ∈ candidates (ax w), 1 ≤ k ∧ k ≤ 2 ^ (pC w).n ∧ ¬ InColumns (pC w) k ∧ (6 * k - 4 : ℤ) ≤ (ax w) ∧ (ax w) ≤ (6 * k + 1 : ℤ) ∧ (ay w) = 2)) := by
  apply boundedP (clampedP pw pxP) (fun w k => 1 ≤ k ∧ k ≤ 2 ^ (pC w).n ∧ ¬ InColumns (pC w) k ∧ (6 * k - 4 : ℤ) ≤ (ax w) ∧ (ax w) ≤ (6 * k + 1 : ℤ) ∧ (ay w) = 2)
  intro k hk
  exact (andP (leNat (constantP Nat.bits 1) hk) (andP (leNat hk (powP pw)) (andP (notP (columnP m pw hk)) (andP (leP (subP (mulP (constantP intCode 6) (castP hk)) (constantP intCode 4)) (clampedP pw pxP)) (andP (leP (clampedP pw pxP) (addP (mulP (constantP intCode 6) (castP hk)) (constantP intCode 1))) (eqP (clampedP pw pyP) (constantP intCode 2)))))))

private theorem clcolour1b2 (m : AppProc) (pw : PowProc) :
    BP (fun w => ((6 * 2 ^ (pC w).n + 2 : ℤ) ≤ (ax w) ∧ (ax w) ≤ (6 * 2 ^ (pC w).n + 4 : ℤ) ∧ (ay w) = 2)) := by
  exact (andP (leP (addP (mulP (constantP intCode 6) (powerZ pw)) (constantP intCode 2)) (clampedP pw pxP)) (andP (leP (clampedP pw pxP) (addP (mulP (constantP intCode 6) (powerZ pw)) (constantP intCode 4))) (eqP (clampedP pw pyP) (constantP intCode 2))))

private theorem clcolour1 (m : AppProc) (pw : PowProc) : BP (fun w => (∃ k ∈ candidates (ax w), InColumns (pC w) k ∧ (6 * k - 1 : ℤ) ≤ (ax w) ∧ (ax w) ≤ (6 * k + 1 : ℤ) ∧ (ay w) = 2) ∨ (∃ k ∈ candidates (ax w), 1 ≤ k ∧ k ≤ 2 ^ (pC w).n ∧ ¬ InColumns (pC w) k ∧ (6 * k - 4 : ℤ) ≤ (ax w) ∧ (ax w) ≤ (6 * k + 1 : ℤ) ∧ (ay w) = 2) ∨ ((6 * 2 ^ (pC w).n + 2 : ℤ) ≤ (ax w) ∧ (ax w) ≤ (6 * 2 ^ (pC w).n + 4 : ℤ) ∧ (ay w) = 2)) :=
  (orP (clcolour1b0 m pw) (orP (clcolour1b1 m pw) (clcolour1b2 m pw)))

private theorem clcolour2b0 (m : AppProc) (pw : PowProc) :
    BP (fun w => (2 ≤ (ax w) ∧ (ax w) ≤ (6 * 2 ^ (pC w).n + 6 : ℤ) ∧ 0 ≤ (ay w) ∧ (ay w) ≤ 1)) := by
  exact (andP (leP (constantP intCode 2) (clampedP pw pxP)) (andP (leP (clampedP pw pxP) (addP (mulP (constantP intCode 6) (powerZ pw)) (constantP intCode 6))) (andP (leP (constantP intCode 0) (clampedP pw pyP)) (leP (clampedP pw pyP) (constantP intCode 1)))))

private theorem clcolour2b1 (m : AppProc) (pw : PowProc) :
    BP (fun w => ((6 * 2 ^ (pC w).n + 5 : ℤ) ≤ (ax w) ∧ (ax w) ≤ (6 * 2 ^ (pC w).n + 6 : ℤ) ∧ 2 ≤ (ay w) ∧ (ay w) ≤ (6 * 2 ^ (pC w).n + 4 : ℤ))) := by
  exact (andP (leP (addP (mulP (constantP intCode 6) (powerZ pw)) (constantP intCode 5)) (clampedP pw pxP)) (andP (leP (clampedP pw pxP) (addP (mulP (constantP intCode 6) (powerZ pw)) (constantP intCode 6))) (andP (leP (constantP intCode 2) (clampedP pw pyP)) (leP (clampedP pw pyP) (addP (mulP (constantP intCode 6) (powerZ pw)) (constantP intCode 4))))))

private theorem clcolour2 (m : AppProc) (pw : PowProc) : BP (fun w => (2 ≤ (ax w) ∧ (ax w) ≤ (6 * 2 ^ (pC w).n + 6 : ℤ) ∧ 0 ≤ (ay w) ∧ (ay w) ≤ 1) ∨ ((6 * 2 ^ (pC w).n + 5 : ℤ) ≤ (ax w) ∧ (ax w) ≤ (6 * 2 ^ (pC w).n + 6 : ℤ) ∧ 2 ≤ (ay w) ∧ (ay w) ≤ (6 * 2 ^ (pC w).n + 4 : ℤ))) :=
  (orP (clcolour2b0 m pw) (clcolour2b1 m pw))

private theorem clcolour3b0 (m : AppProc) (pw : PowProc) :
    BP (fun w => (0 ≤ (ax w) ∧ (ax w) ≤ 1 ∧ 0 ≤ (ay w) ∧ (ay w) ≤ (6 * 2 ^ (pC w).n + 6 : ℤ))) := by
  exact (andP (leP (constantP intCode 0) (clampedP pw pxP)) (andP (leP (clampedP pw pxP) (constantP intCode 1)) (andP (leP (constantP intCode 0) (clampedP pw pyP)) (leP (clampedP pw pyP) (addP (mulP (constantP intCode 6) (powerZ pw)) (constantP intCode 6))))))

private theorem clcolour3b1 (m : AppProc) (pw : PowProc) :
    BP (fun w => (2 ≤ (ax w) ∧ (ax w) ≤ (6 * 2 ^ (pC w).n + 6 : ℤ) ∧ (6 * 2 ^ (pC w).n + 5 : ℤ) ≤ (ay w) ∧ (ay w) ≤ (6 * 2 ^ (pC w).n + 6 : ℤ))) := by
  exact (andP (leP (constantP intCode 2) (clampedP pw pxP)) (andP (leP (clampedP pw pxP) (addP (mulP (constantP intCode 6) (powerZ pw)) (constantP intCode 6))) (andP (leP (addP (mulP (constantP intCode 6) (powerZ pw)) (constantP intCode 5)) (clampedP pw pyP)) (leP (clampedP pw pyP) (addP (mulP (constantP intCode 6) (powerZ pw)) (constantP intCode 6))))))

private theorem clcolour3 (m : AppProc) (pw : PowProc) : BP (fun w => (0 ≤ (ax w) ∧ (ax w) ≤ 1 ∧ 0 ≤ (ay w) ∧ (ay w) ≤ (6 * 2 ^ (pC w).n + 6 : ℤ)) ∨ (2 ≤ (ax w) ∧ (ax w) ≤ (6 * 2 ^ (pC w).n + 6 : ℤ) ∧ (6 * 2 ^ (pC w).n + 5 : ℤ) ≤ (ay w) ∧ (ay w) ≤ (6 * 2 ^ (pC w).n + 6 : ℤ))) :=
  (orP (clcolour3b0 m pw) (clcolour3b1 m pw))

private theorem clarrow0b0 (m : AppProc) (pw : PowProc) :
    BP (fun w => (2 ≤ (ax w) ∧ (ax w) ≤ (6 * 2 ^ (pC w).n + 6 : ℤ) ∧ 0 ≤ (ay w) ∧ (ay w) ≤ 1)) := by
  exact (andP (leP (constantP intCode 2) (clampedP pw pxP)) (andP (leP (clampedP pw pxP) (addP (mulP (constantP intCode 6) (powerZ pw)) (constantP intCode 6))) (andP (leP (constantP intCode 0) (clampedP pw pyP)) (leP (clampedP pw pyP) (constantP intCode 1)))))

private theorem clarrow0b1 (m : AppProc) (pw : PowProc) :
    BP (fun w => (∃ k ∈ candidates (ax w), InColumns (pC w) k ∧ (6 * k - 2 : ℤ) ≤ (ax w) ∧ (ax w) ≤ (6 * k - 1 : ℤ) ∧ 2 ≤ (ay w) ∧ (ay w) ≤ (6 * k + 1 : ℤ))) := by
  apply boundedP (clampedP pw pxP) (fun w k => InColumns (pC w) k ∧ (6 * k - 2 : ℤ) ≤ (ax w) ∧ (ax w) ≤ (6 * k - 1 : ℤ) ∧ 2 ≤ (ay w) ∧ (ay w) ≤ (6 * k + 1 : ℤ))
  intro k hk
  exact (andP (columnP m pw hk) (andP (leP (subP (mulP (constantP intCode 6) (castP hk)) (constantP intCode 2)) (clampedP pw pxP)) (andP (leP (clampedP pw pxP) (subP (mulP (constantP intCode 6) (castP hk)) (constantP intCode 1))) (andP (leP (constantP intCode 2) (clampedP pw pyP)) (leP (clampedP pw pyP) (addP (mulP (constantP intCode 6) (castP hk)) (constantP intCode 1)))))))

private theorem clarrow0b2 (m : AppProc) (pw : PowProc) :
    BP (fun w => (∃ k ∈ candidates (ax w), InSolutions (pC w) k ∧ (6 * k - 2 : ℤ) ≤ (ax w) ∧ (ax w) ≤ (6 * k - 1 : ℤ) ∧ (ay w) = (6 * k + 2 : ℤ))) := by
  apply boundedP (clampedP pw pxP) (fun w k => InSolutions (pC w) k ∧ (6 * k - 2 : ℤ) ≤ (ax w) ∧ (ax w) ≤ (6 * k - 1 : ℤ) ∧ (ay w) = (6 * k + 2 : ℤ))
  intro k hk
  exact (andP (solutionP m pw hk) (andP (leP (subP (mulP (constantP intCode 6) (castP hk)) (constantP intCode 2)) (clampedP pw pxP)) (andP (leP (clampedP pw pxP) (subP (mulP (constantP intCode 6) (castP hk)) (constantP intCode 1))) (eqP (clampedP pw pyP) (addP (mulP (constantP intCode 6) (castP hk)) (constantP intCode 2))))))

private theorem clarrow0b3 (m : AppProc) (pw : PowProc) :
    BP (fun w => (∃ k ∈ candidates (ax w), 1 ≤ k ∧ k ≤ 2 ^ (pC w).n ∧ k < (pC w).app k ∧ InColumns (pC w) ((pC w).app k) ∧ (6 * k : ℤ) ≤ (ax w) ∧ (ax w) ≤ (6 * k + 2 : ℤ) ∧ (ay w) = (6 * k + 1 : ℤ))) := by
  apply boundedP (clampedP pw pxP) (fun w k => 1 ≤ k ∧ k ≤ 2 ^ (pC w).n ∧ k < (pC w).app k ∧ InColumns (pC w) ((pC w).app k) ∧ (6 * k : ℤ) ≤ (ax w) ∧ (ax w) ≤ (6 * k + 2 : ℤ) ∧ (ay w) = (6 * k + 1 : ℤ))
  intro k hk
  exact (andP (leNat (constantP Nat.bits 1) hk) (andP (leNat hk (powP pw)) (andP (ltNat hk (appP m hk)) (andP (columnP m pw (appP m hk)) (andP (leP (mulP (constantP intCode 6) (castP hk)) (clampedP pw pxP)) (andP (leP (clampedP pw pxP) (addP (mulP (constantP intCode 6) (castP hk)) (constantP intCode 2))) (eqP (clampedP pw pyP) (addP (mulP (constantP intCode 6) (castP hk)) (constantP intCode 1)))))))))

private theorem clarrow0b4 (m : AppProc) (pw : PowProc) :
    BP (fun w => (∃ k ∈ candidates (ax w), ∃ l ∈ candidates (ay w), 1 ≤ k ∧ k ≤ 2 ^ (pC w).n ∧ InColumns (pC w) l ∧ InColumns (pC w) ((pC w).app l) ∧ k < (pC w).app l ∧ l < k ∧ (6 * k + 1 : ℤ) ≤ (ax w) ∧ (ax w) ≤ (6 * k + 2 : ℤ) ∧ (ay w) = (6 * l + 1 : ℤ))) := by
  apply boundedP (clampedP pw pxP) (fun w k => ∃ l ∈ candidates (ay w), 1 ≤ k ∧ k ≤ 2 ^ (pC w).n ∧ InColumns (pC w) l ∧ InColumns (pC w) ((pC w).app l) ∧ k < (pC w).app l ∧ l < k ∧ (6 * k + 1 : ℤ) ≤ (ax w) ∧ (ax w) ≤ (6 * k + 2 : ℤ) ∧ (ay w) = (6 * l + 1 : ℤ))
  intro k hk
  apply boundedP (clampedP pw pyP) (fun w l => 1 ≤ (k w) ∧ (k w) ≤ 2 ^ (pC w).n ∧ InColumns (pC w) l ∧ InColumns (pC w) ((pC w).app l) ∧ (k w) < (pC w).app l ∧ l < (k w) ∧ (6 * (k w) + 1 : ℤ) ≤ (ax w) ∧ (ax w) ≤ (6 * (k w) + 2 : ℤ) ∧ (ay w) = (6 * l + 1 : ℤ))
  intro l hl
  exact (andP (leNat (constantP Nat.bits 1) hk) (andP (leNat hk (powP pw)) (andP (columnP m pw hl) (andP (columnP m pw (appP m hl)) (andP (ltNat hk (appP m hl)) (andP (ltNat hl hk) (andP (leP (addP (mulP (constantP intCode 6) (castP hk)) (constantP intCode 1)) (clampedP pw pxP)) (andP (leP (clampedP pw pxP) (addP (mulP (constantP intCode 6) (castP hk)) (constantP intCode 2))) (eqP (clampedP pw pyP) (addP (mulP (constantP intCode 6) (castP hl)) (constantP intCode 1)))))))))))

private theorem clarrow0b5 (m : AppProc) (pw : PowProc) :
    BP (fun w => (∃ k ∈ candidates (ax w), ∃ l ∈ candidates (ay w), 1 ≤ k ∧ k ≤ 2 ^ (pC w).n ∧ ¬ InColumns (pC w) k ∧ InColumns (pC w) l ∧ InColumns (pC w) ((pC w).app l) ∧ k < (pC w).app l ∧ l < k ∧ (6 * k - 3 : ℤ) ≤ (ax w) ∧ (ax w) ≤ (6 * k + 2 : ℤ) ∧ (ay w) = (6 * l + 1 : ℤ))) := by
  apply boundedP (clampedP pw pxP) (fun w k => ∃ l ∈ candidates (ay w), 1 ≤ k ∧ k ≤ 2 ^ (pC w).n ∧ ¬ InColumns (pC w) k ∧ InColumns (pC w) l ∧ InColumns (pC w) ((pC w).app l) ∧ k < (pC w).app l ∧ l < k ∧ (6 * k - 3 : ℤ) ≤ (ax w) ∧ (ax w) ≤ (6 * k + 2 : ℤ) ∧ (ay w) = (6 * l + 1 : ℤ))
  intro k hk
  apply boundedP (clampedP pw pyP) (fun w l => 1 ≤ (k w) ∧ (k w) ≤ 2 ^ (pC w).n ∧ ¬ InColumns (pC w) (k w) ∧ InColumns (pC w) l ∧ InColumns (pC w) ((pC w).app l) ∧ (k w) < (pC w).app l ∧ l < (k w) ∧ (6 * (k w) - 3 : ℤ) ≤ (ax w) ∧ (ax w) ≤ (6 * (k w) + 2 : ℤ) ∧ (ay w) = (6 * l + 1 : ℤ))
  intro l hl
  exact (andP (leNat (constantP Nat.bits 1) hk) (andP (leNat hk (powP pw)) (andP (notP (columnP m pw hk)) (andP (columnP m pw hl) (andP (columnP m pw (appP m hl)) (andP (ltNat hk (appP m hl)) (andP (ltNat hl hk) (andP (leP (subP (mulP (constantP intCode 6) (castP hk)) (constantP intCode 3)) (clampedP pw pxP)) (andP (leP (clampedP pw pxP) (addP (mulP (constantP intCode 6) (castP hk)) (constantP intCode 2))) (eqP (clampedP pw pyP) (addP (mulP (constantP intCode 6) (castP hl)) (constantP intCode 1))))))))))))

private theorem clarrow0b6 (m : AppProc) (pw : PowProc) :
    BP (fun w => (∃ k ∈ candidates (ax w), ∃ l ∈ candidates (ay w), InColumns (pC w) k ∧ 1 ≤ l ∧ l ≤ 2 ^ (pC w).n ∧ InColumns (pC w) ((pC w).app l) ∧ k ≤ (pC w).app l ∧ l < k ∧ (ax w) = (6 * k - 3 : ℤ) ∧ (ay w) = (6 * l + 1 : ℤ))) := by
  apply boundedP (clampedP pw pxP) (fun w k => ∃ l ∈ candidates (ay w), InColumns (pC w) k ∧ 1 ≤ l ∧ l ≤ 2 ^ (pC w).n ∧ InColumns (pC w) ((pC w).app l) ∧ k ≤ (pC w).app l ∧ l < k ∧ (ax w) = (6 * k - 3 : ℤ) ∧ (ay w) = (6 * l + 1 : ℤ))
  intro k hk
  apply boundedP (clampedP pw pyP) (fun w l => InColumns (pC w) (k w) ∧ 1 ≤ l ∧ l ≤ 2 ^ (pC w).n ∧ InColumns (pC w) ((pC w).app l) ∧ (k w) ≤ (pC w).app l ∧ l < (k w) ∧ (ax w) = (6 * (k w) - 3 : ℤ) ∧ (ay w) = (6 * l + 1 : ℤ))
  intro l hl
  exact (andP (columnP m pw hk) (andP (leNat (constantP Nat.bits 1) hl) (andP (leNat hl (powP pw)) (andP (columnP m pw (appP m hl)) (andP (leNat hk (appP m hl)) (andP (ltNat hl hk) (andP (eqP (clampedP pw pxP) (subP (mulP (constantP intCode 6) (castP hk)) (constantP intCode 3))) (eqP (clampedP pw pyP) (addP (mulP (constantP intCode 6) (castP hl)) (constantP intCode 1))))))))))

private theorem clarrow0 (m : AppProc) (pw : PowProc) : BP (fun w => (2 ≤ (ax w) ∧ (ax w) ≤ (6 * 2 ^ (pC w).n + 6 : ℤ) ∧ 0 ≤ (ay w) ∧ (ay w) ≤ 1) ∨ (∃ k ∈ candidates (ax w), InColumns (pC w) k ∧ (6 * k - 2 : ℤ) ≤ (ax w) ∧ (ax w) ≤ (6 * k - 1 : ℤ) ∧ 2 ≤ (ay w) ∧ (ay w) ≤ (6 * k + 1 : ℤ)) ∨ (∃ k ∈ candidates (ax w), InSolutions (pC w) k ∧ (6 * k - 2 : ℤ) ≤ (ax w) ∧ (ax w) ≤ (6 * k - 1 : ℤ) ∧ (ay w) = (6 * k + 2 : ℤ)) ∨ (∃ k ∈ candidates (ax w), 1 ≤ k ∧ k ≤ 2 ^ (pC w).n ∧ k < (pC w).app k ∧ InColumns (pC w) ((pC w).app k) ∧ (6 * k : ℤ) ≤ (ax w) ∧ (ax w) ≤ (6 * k + 2 : ℤ) ∧ (ay w) = (6 * k + 1 : ℤ)) ∨ (∃ k ∈ candidates (ax w), ∃ l ∈ candidates (ay w), 1 ≤ k ∧ k ≤ 2 ^ (pC w).n ∧ InColumns (pC w) l ∧ InColumns (pC w) ((pC w).app l) ∧ k < (pC w).app l ∧ l < k ∧ (6 * k + 1 : ℤ) ≤ (ax w) ∧ (ax w) ≤ (6 * k + 2 : ℤ) ∧ (ay w) = (6 * l + 1 : ℤ)) ∨ (∃ k ∈ candidates (ax w), ∃ l ∈ candidates (ay w), 1 ≤ k ∧ k ≤ 2 ^ (pC w).n ∧ ¬ InColumns (pC w) k ∧ InColumns (pC w) l ∧ InColumns (pC w) ((pC w).app l) ∧ k < (pC w).app l ∧ l < k ∧ (6 * k - 3 : ℤ) ≤ (ax w) ∧ (ax w) ≤ (6 * k + 2 : ℤ) ∧ (ay w) = (6 * l + 1 : ℤ)) ∨ (∃ k ∈ candidates (ax w), ∃ l ∈ candidates (ay w), InColumns (pC w) k ∧ 1 ≤ l ∧ l ≤ 2 ^ (pC w).n ∧ InColumns (pC w) ((pC w).app l) ∧ k ≤ (pC w).app l ∧ l < k ∧ (ax w) = (6 * k - 3 : ℤ) ∧ (ay w) = (6 * l + 1 : ℤ))) :=
  (orP (clarrow0b0 m pw) (orP (clarrow0b1 m pw) (orP (clarrow0b2 m pw) (orP (clarrow0b3 m pw) (orP (clarrow0b4 m pw) (orP (clarrow0b5 m pw) (clarrow0b6 m pw)))))))

private theorem clarrow1b0 (m : AppProc) (pw : PowProc) :
    BP (fun w => (∃ k ∈ candidates (ax w), InColumns (pC w) k ∧ (6 * k : ℤ) ≤ (ax w) ∧ (ax w) ≤ (6 * k + 1 : ℤ) ∧ (ay w) = 2)) := by
  apply boundedP (clampedP pw pxP) (fun w k => InColumns (pC w) k ∧ (6 * k : ℤ) ≤ (ax w) ∧ (ax w) ≤ (6 * k + 1 : ℤ) ∧ (ay w) = 2)
  intro k hk
  exact (andP (columnP m pw hk) (andP (leP (mulP (constantP intCode 6) (castP hk)) (clampedP pw pxP)) (andP (leP (clampedP pw pxP) (addP (mulP (constantP intCode 6) (castP hk)) (constantP intCode 1))) (eqP (clampedP pw pyP) (constantP intCode 2)))))

private theorem clarrow1b1 (m : AppProc) (pw : PowProc) :
    BP (fun w => (∃ k ∈ candidates (ax w), 1 ≤ k ∧ k ≤ 2 ^ (pC w).n ∧ ¬ InColumns (pC w) k ∧ (6 * k - 4 : ℤ) ≤ (ax w) ∧ (ax w) ≤ (6 * k + 1 : ℤ) ∧ (ay w) = 2)) := by
  apply boundedP (clampedP pw pxP) (fun w k => 1 ≤ k ∧ k ≤ 2 ^ (pC w).n ∧ ¬ InColumns (pC w) k ∧ (6 * k - 4 : ℤ) ≤ (ax w) ∧ (ax w) ≤ (6 * k + 1 : ℤ) ∧ (ay w) = 2)
  intro k hk
  exact (andP (leNat (constantP Nat.bits 1) hk) (andP (leNat hk (powP pw)) (andP (notP (columnP m pw hk)) (andP (leP (subP (mulP (constantP intCode 6) (castP hk)) (constantP intCode 4)) (clampedP pw pxP)) (andP (leP (clampedP pw pxP) (addP (mulP (constantP intCode 6) (castP hk)) (constantP intCode 1))) (eqP (clampedP pw pyP) (constantP intCode 2)))))))

private theorem clarrow1b2 (m : AppProc) (pw : PowProc) :
    BP (fun w => ((6 * 2 ^ (pC w).n + 2 : ℤ) ≤ (ax w) ∧ (ax w) ≤ (6 * 2 ^ (pC w).n + 4 : ℤ) ∧ (ay w) = 2)) := by
  exact (andP (leP (addP (mulP (constantP intCode 6) (powerZ pw)) (constantP intCode 2)) (clampedP pw pxP)) (andP (leP (clampedP pw pxP) (addP (mulP (constantP intCode 6) (powerZ pw)) (constantP intCode 4))) (eqP (clampedP pw pyP) (constantP intCode 2))))

private theorem clarrow1b3 (m : AppProc) (pw : PowProc) :
    BP (fun w => ((6 * 2 ^ (pC w).n + 5 : ℤ) ≤ (ax w) ∧ (ax w) ≤ (6 * 2 ^ (pC w).n + 6 : ℤ) ∧ 2 ≤ (ay w) ∧ (ay w) ≤ (6 * 2 ^ (pC w).n + 4 : ℤ))) := by
  exact (andP (leP (addP (mulP (constantP intCode 6) (powerZ pw)) (constantP intCode 5)) (clampedP pw pxP)) (andP (leP (clampedP pw pxP) (addP (mulP (constantP intCode 6) (powerZ pw)) (constantP intCode 6))) (andP (leP (constantP intCode 2) (clampedP pw pyP)) (leP (clampedP pw pyP) (addP (mulP (constantP intCode 6) (powerZ pw)) (constantP intCode 4))))))

private theorem clarrow1 (m : AppProc) (pw : PowProc) : BP (fun w => (∃ k ∈ candidates (ax w), InColumns (pC w) k ∧ (6 * k : ℤ) ≤ (ax w) ∧ (ax w) ≤ (6 * k + 1 : ℤ) ∧ (ay w) = 2) ∨ (∃ k ∈ candidates (ax w), 1 ≤ k ∧ k ≤ 2 ^ (pC w).n ∧ ¬ InColumns (pC w) k ∧ (6 * k - 4 : ℤ) ≤ (ax w) ∧ (ax w) ≤ (6 * k + 1 : ℤ) ∧ (ay w) = 2) ∨ ((6 * 2 ^ (pC w).n + 2 : ℤ) ≤ (ax w) ∧ (ax w) ≤ (6 * 2 ^ (pC w).n + 4 : ℤ) ∧ (ay w) = 2) ∨ ((6 * 2 ^ (pC w).n + 5 : ℤ) ≤ (ax w) ∧ (ax w) ≤ (6 * 2 ^ (pC w).n + 6 : ℤ) ∧ 2 ≤ (ay w) ∧ (ay w) ≤ (6 * 2 ^ (pC w).n + 4 : ℤ))) :=
  (orP (clarrow1b0 m pw) (orP (clarrow1b1 m pw) (orP (clarrow1b2 m pw) (clarrow1b3 m pw))))

private theorem clarrow2b0 (m : AppProc) (pw : PowProc) :
    BP (fun w => (2 ≤ (ax w) ∧ (ax w) ≤ (6 * 2 ^ (pC w).n + 6 : ℤ) ∧ (6 * 2 ^ (pC w).n + 5 : ℤ) ≤ (ay w) ∧ (ay w) ≤ (6 * 2 ^ (pC w).n + 6 : ℤ))) := by
  exact (andP (leP (constantP intCode 2) (clampedP pw pxP)) (andP (leP (clampedP pw pxP) (addP (mulP (constantP intCode 6) (powerZ pw)) (constantP intCode 6))) (andP (leP (addP (mulP (constantP intCode 6) (powerZ pw)) (constantP intCode 5)) (clampedP pw pyP)) (leP (clampedP pw pyP) (addP (mulP (constantP intCode 6) (powerZ pw)) (constantP intCode 6))))))

private theorem clarrow2b1 (m : AppProc) (pw : PowProc) :
    BP (fun w => ((ax w) = (6 * 2 ^ (pC w).n + 4 : ℤ) ∧ 3 ≤ (ay w) ∧ (ay w) ≤ (6 * 2 ^ (pC w).n + 4 : ℤ))) := by
  exact (andP (eqP (clampedP pw pxP) (addP (mulP (constantP intCode 6) (powerZ pw)) (constantP intCode 4))) (andP (leP (constantP intCode 3) (clampedP pw pyP)) (leP (clampedP pw pyP) (addP (mulP (constantP intCode 6) (powerZ pw)) (constantP intCode 4)))))

private theorem clarrow2b2 (m : AppProc) (pw : PowProc) :
    BP (fun w => (∃ k ∈ candidates (ax w), InSolutions (pC w) k ∧ (6 * k - 2 : ℤ) ≤ (ax w) ∧ (ax w) ≤ (6 * k - 1 : ℤ) ∧ (6 * k + 3 : ℤ) ≤ (ay w) ∧ (ay w) ≤ (6 * 2 ^ (pC w).n + 4 : ℤ))) := by
  apply boundedP (clampedP pw pxP) (fun w k => InSolutions (pC w) k ∧ (6 * k - 2 : ℤ) ≤ (ax w) ∧ (ax w) ≤ (6 * k - 1 : ℤ) ∧ (6 * k + 3 : ℤ) ≤ (ay w) ∧ (ay w) ≤ (6 * 2 ^ (pC w).n + 4 : ℤ))
  intro k hk
  exact (andP (solutionP m pw hk) (andP (leP (subP (mulP (constantP intCode 6) (castP hk)) (constantP intCode 2)) (clampedP pw pxP)) (andP (leP (clampedP pw pxP) (subP (mulP (constantP intCode 6) (castP hk)) (constantP intCode 1))) (andP (leP (addP (mulP (constantP intCode 6) (castP hk)) (constantP intCode 3)) (clampedP pw pyP)) (leP (clampedP pw pyP) (addP (mulP (constantP intCode 6) (powerZ pw)) (constantP intCode 4)))))))

private theorem clarrow2b3 (m : AppProc) (pw : PowProc) :
    BP (fun w => (∃ k ∈ candidates (ax w), InColumns (pC w) k ∧ 1 < k ∧ (ax w) = (6 * k - 5 : ℤ) ∧ (ay w) = 3)) := by
  apply boundedP (clampedP pw pxP) (fun w k => InColumns (pC w) k ∧ 1 < k ∧ (ax w) = (6 * k - 5 : ℤ) ∧ (ay w) = 3)
  intro k hk
  exact (andP (columnP m pw hk) (andP (ltNat (constantP Nat.bits 1) hk) (andP (eqP (clampedP pw pxP) (subP (mulP (constantP intCode 6) (castP hk)) (constantP intCode 5))) (eqP (clampedP pw pyP) (constantP intCode 3)))))

private theorem clarrow2 (m : AppProc) (pw : PowProc) : BP (fun w => (2 ≤ (ax w) ∧ (ax w) ≤ (6 * 2 ^ (pC w).n + 6 : ℤ) ∧ (6 * 2 ^ (pC w).n + 5 : ℤ) ≤ (ay w) ∧ (ay w) ≤ (6 * 2 ^ (pC w).n + 6 : ℤ)) ∨ ((ax w) = (6 * 2 ^ (pC w).n + 4 : ℤ) ∧ 3 ≤ (ay w) ∧ (ay w) ≤ (6 * 2 ^ (pC w).n + 4 : ℤ)) ∨ (∃ k ∈ candidates (ax w), InSolutions (pC w) k ∧ (6 * k - 2 : ℤ) ≤ (ax w) ∧ (ax w) ≤ (6 * k - 1 : ℤ) ∧ (6 * k + 3 : ℤ) ≤ (ay w) ∧ (ay w) ≤ (6 * 2 ^ (pC w).n + 4 : ℤ)) ∨ (∃ k ∈ candidates (ax w), InColumns (pC w) k ∧ 1 < k ∧ (ax w) = (6 * k - 5 : ℤ) ∧ (ay w) = 3)) :=
  (orP (clarrow2b0 m pw) (orP (clarrow2b1 m pw) (orP (clarrow2b2 m pw) (clarrow2b3 m pw))))

theorem colourCase {β : Type} (eb : β → List Bool) (m : AppProc) (pw : PowProc)
    (f : Arg → Colour → β) (hf : ∀ c, P eb (fun w => f w c)) :
    P eb (fun w => f w (CookLocal.colour (pC w) (ax w) (ay w))) := by
  have h := (selP (clcolour0 m pw) (hf .blue) (selP (clcolour1 m pw) (hf .black) (selP (clcolour2 m pw) (hf .green) (selP (clcolour3 m pw) (hf .orange) (hf .red)))))
  obtain ⟨pr⟩ := h
  refine ⟨pr.congrFun ?_⟩
  intro w
  unfold CookLocal.colour
  split_ifs <;> rfl

theorem arrowCase {β : Type} (eb : β → List Bool) (m : AppProc) (pw : PowProc)
    (f : Dir → β) :
    P eb (fun w => f (CookLocal.direction (pC w) (px w) (py w))) := by
  have h := (selP (clarrow0 m pw) (constantP eb (f .up)) (selP (clarrow1 m pw) (constantP eb (f .left)) (selP (clarrow2 m pw) (constantP eb (f .down)) (constantP eb (f .right)))))
  obtain ⟨pr⟩ := h
  refine ⟨pr.congrFun ?_⟩
  intro w
  unfold CookLocal.direction CookLocal.arrow
  dsimp only [ax,ay]
  split_ifs <;> rfl
end
end ConstrSOSP.CornerProc
end

section
open OAI.ExactQuantumFactoring.BitStackProgram
open Procedure
namespace ConstrSOSP.CornerProc

private def phi (c : Colour) (n x y : ℤ) :=
  match c with
  | .blue => 10^4*n-x-y
  | .black => (10^6+1)*n+x-y
  | .red => 10^4*(10^4-2)*n-x+y
  | .green => 10^15*n+x-y
  | .orange => 10^16*n-x+y

theorem valueP (m : AppProc) (pw : PowProc) :
    P ratCode (fun w => CookLocal.value (pC w) (px w) (py w)) := by
  have np : ZP (fun v => (gridN (pC v).n:ℤ)) := by
    simpa [gridN] using addP (mulP (constantP intCode 6) (castP (powP pw))) (constantP intCode 6)
  let ff := fun (w : Arg) (c : Colour) => phi c (gridN (pC w).n) (px w) (py w)
  have h (c : Colour) : ZP (fun w => ff w c) := by
    cases c with
    | blue => exact subP (subP (mulP (constantP intCode (10^4)) np) pxP) pyP
    | black => exact subP (addP (mulP (constantP intCode (10^6+1)) np) pxP) pyP
    | red => exact addP (subP (mulP (constantP intCode (10^4*(10^4-2))) np) pxP) pyP
    | green => exact subP (addP (mulP (constantP intCode (10^15)) np) pxP) pyP
    | orange => exact addP (subP (mulP (constantP intCode (10^16)) np) pxP) pyP
  obtain ⟨p⟩ := colourCase intCode m pw ff h
  refine ⟨(intToRat.comp p).congrFun ?_⟩
  intro v
  change (phi (CookLocal.colour (pC v) (CookLocal.clamped (pC v) (px v)) (CookLocal.clamped (pC v) (py v)))
    (gridN (pC v).n) (px v) (py v):ℚ) = _
  unfold CookLocal.value
  cases CookLocal.colour (pC v) _ _ <;> simp [phi] <;> norm_num

theorem slopeP (m : AppProc) (pw : PowProc) (i : Fin 2) :
    P ratCode (fun w => CookExpr.dirQ (CookLocal.direction (pC w) (px w) (py w)) i) :=
  arrowCase ratCode m pw (fun d => CookExpr.dirQ d i)
end ConstrSOSP.CornerProc
end


namespace ConstrSOSP.CookWitness
theorem corners : CookGridProc.CornerOps :=
  ⟨CornerProc.valueP ⟨CircuitEngine.appP⟩ ⟨CircuitEngine.powP⟩,
    CornerProc.slopeP ⟨CircuitEngine.appP⟩ ⟨CircuitEngine.powP⟩⟩
end ConstrSOSP.CookWitness

open ConstrSOSP QAlgorithms.LocalHamiltonian CardinalMatching

/-- **Lemma 5.5** (arXiv:2604.02285, 2 Nov 2026, p.52): "There exist polynomial-time Turing
machines C_f, C_∇f, C_∇²f such that given two numbers x, y ∈ [0, N] with bit complexity len(x)
and len(y) respectively we can compute the value, the gradient of f and the hessian of f at any
point in time that is polynomial in len(x), len(y) and in the size of the Boolean circuit C of
Iter."

There are three polynomial-time computable maps (Cook's Turing machines) that, on the input
`encCircuit C ++ encRat x ++ encRat y` for a well-formed circuit `C` and rationals
`x, y ∈ [0, N]`, output the binary codes of the rational value `f(x, y)`, gradient `∇f(x, y)`
and Hessian `∇²f(x, y)` of the constructed function `f = fGrid C`. -/
theorem solution :
    ∃ Φf Φg ΦH : List Bool → List Bool,
      CookPvsNP.PolyTimeComputable Φf ∧ CookPvsNP.PolyTimeComputable Φg ∧
      CookPvsNP.PolyTimeComputable ΦH ∧
      ∀ C : Circuit, C.WF → ∀ x y : ℚ, 0 ≤ x → x ≤ (gridN C.n : ℚ) → 0 ≤ y →
        y ≤ (gridN C.n : ℚ) →
        (∃ r : ℚ, Φf (encCircuit C ++ encRat x ++ encRat y) = encRat r ∧
          (r : ℝ) = fGrid C ![(x : ℝ), (y : ℝ)]) ∧
        (∃ g : Fin 2 → ℚ, Φg (encCircuit C ++ encRat x ++ encRat y) = encRatVec 2 g ∧
          ∀ i, (g i : ℝ) = gradVec (fGrid C) ![(x : ℝ), (y : ℝ)] i) ∧
        (∃ H : Fin 2 → Fin 2 → ℚ, ΦH (encCircuit C ++ encRat x ++ encRat y) = encRatMatrix 2 H ∧
          ∀ i j, (H i j : ℝ) = hessMat (fGrid C) ![(x : ℝ), (y : ℝ)] i j) := by
  obtain ⟨F,G,H,hF,hG,hH,h⟩ := CookWitness.grid CookWitness.corners
  exact ⟨F,G,H,hF,hG,hH,fun C wf x y _ _ _ _ => h C wf x y⟩

#print axioms solution

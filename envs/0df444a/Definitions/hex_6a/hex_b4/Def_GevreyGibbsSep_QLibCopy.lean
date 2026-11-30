-- Prove2me | Definitions.hex_6a.hex_b4.Def_GevreyGibbsSep_QLibCopy
-- name    : GevreyGibbsSep_QLibCopy
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T13:24:36.479054+00:00
-- url     : https://prove2.me/theorems/6ab4dec1-e2e9-5d69-8dd1-37235d372a60
-- title:
--   One copy of the Grover-amplified rejection sampler
-- statement:
--   One copy of the quantum rejection sampler on a grid of $G^d$ cells with $M$ gradient queries per evaluation.
--
--   The register stores a grid index $i$, an array of $M$ gradient values, and a flag. The coherent evaluation $C_E$ is a block of $M$ oracle calls: shift $x$ by the query point $q_t(i)$, call the oracle, shift back, and swap the result into slot $t$. It maps $|0,0,i,0,0\rangle$ to $|0,0,i,(\nabla E(q_t(i)))_t,0\rangle$.
--
--   A rotation with amplitude $a(i,\mathrm{arr})\in[0,1]$ then sets the flag. Starting from the uniform superposition $s$ over cells, with $A=\mathrm{Rot}\circ C_E$ and $\varphi=G^jAs$, the probability of a good (flag $=1$) outcome is $\sin^2((2j+1)\arcsin\sqrt p)$, where $p=G^{-d}\sum_i a(i,\mathrm{arr}_E(i))$. Conditioned on success, the cell is $i$ with probability proportional to $a(i,\mathrm{arr}_E(i))$. The copy unitary is realized with $M+2jM$ queries.
-- source:
--   arXiv:2608.24527, Provable Quantum-Classical Separation for Continuous Gibbs Sampling (STOC 2027 paper 68), Theorem 2 / Eq. (8): quantum upper bound via Grover-amplified rejection sampling; supporting library for the child theorem GevreyGibbsSep.quantum_upper_bound

import Definitions.hex_f6.hex_4b.Def_GevreyGibbsSep_QLibInfra
import Definitions.hex_d4.hex_85.Def_GevreyGibbsSep_QLibGrover
import Definitions.hex_86.hex_5b.Def_GevreyGibbsSep_Torus

section
open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace GevreyGibbsSep.QC

open GevreyGibbsSep.QI GevreyGibbsSep.QG

abbrev W1 (d G M : ℕ) : Type := (Fin d → Fin G) × (Fin M → (Fin d → ℝ)) × Bool

abbrev Reg (d G M : ℕ) : Type := QReg d (W1 d G M)

section Unif

open Classical in
noncomputable def unifFun {ι X : Type} (emb : ι → X) (c : ℂ) : X → ℂ :=
  fun z => if z ∈ Set.range emb then c else 0

theorem unif_mem {ι X : Type} [Fintype ι] (emb : ι → X) (c : ℂ) : Memℓp (unifFun emb c) 2 := by
  classical
  apply memℓp_of_summable
  apply summable_of_ne_finset_zero (s := Finset.univ.image emb)
  intro z hz
  have h : z ∉ Set.range emb := by
    rintro ⟨i, rfl⟩; exact hz (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  simp [unifFun, h]

noncomputable def unif {ι X : Type} [Fintype ι] (emb : ι → X) (c : ℂ) : L2 X :=
  ⟨unifFun emb c, unif_mem emb c⟩

theorem unif_apply {ι X : Type} [Fintype ι] (emb : ι → X) (c : ℂ) (z : X) :
    (unif emb c : X → ℂ) z = unifFun emb c z := rfl

theorem unif_apply_mem {ι X : Type} [Fintype ι] (emb : ι → X) (c : ℂ) (z : X)
    (hz : z ∈ Set.range emb) : (unif emb c : X → ℂ) z = c := by
  rw [unif_apply, unifFun, if_pos hz]

theorem unif_apply_not_mem {ι X : Type} [Fintype ι] (emb : ι → X) (c : ℂ) (z : X)
    (hz : z ∉ Set.range emb) : (unif emb c : X → ℂ) z = 0 := by
  rw [unif_apply, unifFun, if_neg hz]

theorem relabel_unif {ι X Y : Type} [Fintype ι] (emb : ι → X) (c : ℂ) (e : X ≃ Y) :
    relabel e (unif emb c) = unif (e ∘ emb) c := by
  ext y
  rw [relabel_apply]
  have key : (e.symm y ∈ Set.range emb) ↔ (y ∈ Set.range (e ∘ emb)) := by
    simp only [Set.mem_range, Function.comp_apply]
    constructor
    · rintro ⟨i, hi⟩; exact ⟨i, by rw [hi]; simp⟩
    · rintro ⟨i, hi⟩; exact ⟨i, by rw [← hi]; simp⟩
  by_cases h : e.symm y ∈ Set.range emb
  · rw [unif_apply_mem _ _ _ h, unif_apply_mem _ _ _ (key.1 h)]
  · rw [unif_apply_not_mem _ _ _ h, unif_apply_not_mem _ _ _ (fun h' => h (key.2 h'))]

theorem norm_sq_unif {ι X : Type} [Fintype ι] (emb : ι → X) (hinj : Function.Injective emb)
    (c : ℂ) : ‖unif emb c‖ ^ 2 = (Fintype.card ι : ℝ) * ‖c‖ ^ 2 := by
  rw [norm_sq_eq_tsum]
  have hsupp : Function.support (fun z => ‖(unif emb c : X → ℂ) z‖ ^ 2) ⊆ Set.range emb := by
    intro z hz
    by_contra h
    apply hz
    simp [unif_apply_not_mem _ _ _ h]
  rw [← hinj.tsum_eq hsupp, tsum_fintype]
  simp only [unif_apply_mem _ _ _ (Set.mem_range_self _)]
  simp

end Unif

theorem foldl_trans_apply {X ι : Type} (B : ι → X ≃ X) (l : List ι) (e : X ≃ X) (z : X) :
    (l.foldl (fun e t => e.trans (B t)) e) z = l.foldl (fun z t => B t z) (e z) := by
  induction l generalizing e with
  | nil => rfl
  | cons t l ih => simp only [List.foldl_cons]; rw [ih]; rfl

section Circuit

variable {d G M : ℕ}

def shiftEquiv (q : Fin M → (Fin d → Fin G) → (Fin d → ℝ)) (t : Fin M) :
    Reg d G M ≃ Reg d G M where
  toFun z := (z.1 + q t z.2.2.1, z.2.1, z.2.2)
  invFun z := (z.1 - q t z.2.2.1, z.2.1, z.2.2)
  left_inv z := by simp
  right_inv z := by simp

def swapFun (t : Fin M) (z : Reg d G M) : Reg d G M :=
  (z.1, z.2.2.2.1 t, (z.2.2.1, Function.update z.2.2.2.1 t z.2.1, z.2.2.2.2))

theorem swapFun_swapFun (t : Fin M) (z : Reg d G M) : swapFun t (swapFun t z) = z := by
  rcases z with ⟨x, b, i, arr, f⟩
  simp [swapFun]

def swapEquiv (t : Fin M) : Reg d G M ≃ Reg d G M where
  toFun := swapFun t
  invFun := swapFun t
  left_inv := swapFun_swapFun t
  right_inv := swapFun_swapFun t

noncomputable def blockEquiv (q : Fin M → (Fin d → Fin G) → (Fin d → ℝ)) (t : Fin M)
    (E : (Fin d → ℝ) → ℝ) : Reg d G M ≃ Reg d G M :=
  (shiftEquiv q t).trans ((oracleEquiv (W1 d G M) E).trans ((shiftEquiv q t).symm.trans (swapEquiv t)))

noncomputable def blockU (q : Fin M → (Fin d → Fin G) → (Fin d → ℝ)) (t : Fin M)
    (E : (Fin d → ℝ) → ℝ) : QH d (W1 d G M) ≃ₗᵢ[ℂ] QH d (W1 d G M) :=
  (relabel (shiftEquiv q t)).trans ((gradOracle E).trans
    ((relabel (shiftEquiv q t)).symm.trans (relabel (swapEquiv t))))

theorem blockU_eq (q : Fin M → (Fin d → Fin G) → (Fin d → ℝ)) (t : Fin M) (E : (Fin d → ℝ) → ℝ) :
    blockU q t E = relabel (blockEquiv q t E) := by
  ext ψ z; rfl

noncomputable def CE (q : Fin M → (Fin d → Fin G) → (Fin d → ℝ)) (E : (Fin d → ℝ) → ℝ) :
    QH d (W1 d G M) ≃ₗᵢ[ℂ] QH d (W1 d G M) :=
  (List.finRange M).foldl (fun U t => U.trans (blockU q t E)) (LinearIsometryEquiv.refl ℂ _)

noncomputable def ceEquiv (q : Fin M → (Fin d → Fin G) → (Fin d → ℝ)) (E : (Fin d → ℝ) → ℝ) :
    Reg d G M ≃ Reg d G M :=
  (List.finRange M).foldl (fun e t => e.trans (blockEquiv q t E)) (Equiv.refl _)

theorem foldl_relabel (q : Fin M → (Fin d → Fin G) → (Fin d → ℝ)) (E : (Fin d → ℝ) → ℝ)
    (l : List (Fin M)) (e : Reg d G M ≃ Reg d G M) :
    l.foldl (fun U t => U.trans (blockU q t E)) (relabel e) =
      relabel (l.foldl (fun e t => e.trans (blockEquiv q t E)) e) := by
  induction l generalizing e with
  | nil => rfl
  | cons t l ih =>
    simp only [List.foldl_cons]
    rw [blockU_eq, ← relabel_trans, ih]

theorem CE_eq (q : Fin M → (Fin d → Fin G) → (Fin d → ℝ)) (E : (Fin d → ℝ) → ℝ) :
    CE q E = relabel (ceEquiv q E) := by
  unfold CE ceEquiv
  rw [← relabel_refl, foldl_relabel]

noncomputable def arrE (q : Fin M → (Fin d → Fin G) → (Fin d → ℝ)) (E : (Fin d → ℝ) → ℝ)
    (i : Fin d → Fin G) : Fin M → (Fin d → ℝ) := fun t => grad E (q t i)

theorem blockEquiv_apply (q : Fin M → (Fin d → Fin G) → (Fin d → ℝ)) (t : Fin M)
    (E : (Fin d → ℝ) → ℝ) (i : Fin d → Fin G) (arr : Fin M → (Fin d → ℝ)) (f : Bool) :
    blockEquiv q t E ((0 : Fin d → ℝ), (0 : Fin d → ℝ), (i, arr, f)) =
      (0, arr t, (i, Function.update arr t (grad E (q t i)), f)) := by
  simp [blockEquiv, shiftEquiv, oracleEquiv, swapEquiv, swapFun]

theorem ce_run (q : Fin M → (Fin d → Fin G) → (Fin d → ℝ)) (E : (Fin d → ℝ) → ℝ)
    (i : Fin d → Fin G) (f : Bool) :
    ∀ (l : List (Fin M)), l.Nodup → ∀ (arr : Fin M → (Fin d → ℝ)), (∀ t ∈ l, arr t = 0) →
    l.foldl (fun z t => blockEquiv q t E z) ((0 : Fin d → ℝ), (0 : Fin d → ℝ), (i, arr, f)) =
      (0, 0, (i, fun t => if t ∈ l then grad E (q t i) else arr t, f))
  | [], _, arr, _ => by simp
  | t :: l, hl, arr, harr => by
    simp only [List.foldl_cons]
    rw [blockEquiv_apply, harr t List.mem_cons_self]
    have hnd := List.nodup_cons.1 hl
    rw [ce_run q E i f l hnd.2 (Function.update arr t (grad E (q t i))) (by
      intro t' ht'
      have hne : t' ≠ t := fun h => hnd.1 (h ▸ ht')
      rw [Function.update_of_ne hne]; exact harr t' (List.mem_cons_of_mem _ ht'))]
    congr 3
    congr 1
    funext t'
    by_cases h1 : t' = t
    · subst h1; simp
    · rw [Function.update_of_ne h1]
      simp [h1]

def e0 (d G M : ℕ) (i : Fin d → Fin G) : Reg d G M :=
  ((0 : Fin d → ℝ), (0 : Fin d → ℝ), (i, (0 : Fin M → (Fin d → ℝ)), false))

noncomputable def e1 (q : Fin M → (Fin d → Fin G) → (Fin d → ℝ)) (E : (Fin d → ℝ) → ℝ)
    (i : Fin d → Fin G) : Reg d G M :=
  ((0 : Fin d → ℝ), (0 : Fin d → ℝ), (i, arrE q E i, false))

noncomputable def e2 (q : Fin M → (Fin d → Fin G) → (Fin d → ℝ)) (E : (Fin d → ℝ) → ℝ)
    (i : Fin d → Fin G) : Reg d G M :=
  ((0 : Fin d → ℝ), (0 : Fin d → ℝ), (i, arrE q E i, true))

theorem ceEquiv_e0 (q : Fin M → (Fin d → Fin G) → (Fin d → ℝ)) (E : (Fin d → ℝ) → ℝ)
    (i : Fin d → Fin G) : ceEquiv q E (e0 d G M i) = e1 q E i := by
  rw [ceEquiv, foldl_trans_apply, Equiv.refl_apply, e0,
    ce_run q E i false _ (List.nodup_finRange M) 0 (by simp)]
  simp only [e1, List.mem_finRange, if_true]
  rfl

noncomputable def cG (d G : ℕ) : ℝ := (Real.sqrt ((G : ℝ) ^ d))⁻¹

theorem cG_sq (d G : ℕ) (hG : 1 ≤ G) : cG d G ^ 2 = 1 / (G : ℝ) ^ d := by
  have : (0 : ℝ) ≤ (G : ℝ) ^ d := by positivity
  rw [cG, inv_pow, Real.sq_sqrt this, one_div]

theorem cG_nonneg (d G : ℕ) : 0 ≤ cG d G := by unfold cG; positivity

noncomputable def startS (d G M : ℕ) : QH d (W1 d G M) := unif (e0 d G M) (cG d G : ℂ)

theorem e0_injective : Function.Injective (e0 d G M) := by
  intro i j h; exact congrArg (fun z : Reg d G M => z.2.2.1) h

theorem e2_injective (q : Fin M → (Fin d → Fin G) → (Fin d → ℝ)) (E : (Fin d → ℝ) → ℝ) :
    Function.Injective (e2 q E) := by
  intro i j h; exact congrArg (fun z : Reg d G M => z.2.2.1) h

theorem norm_startS (hG : 1 ≤ G) : ‖startS d G M‖ = 1 := by
  have h := norm_sq_unif (e0 d G M) e0_injective (cG d G : ℂ)
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, cG_sq d G hG, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin] at h
  have hG' : (0 : ℝ) < (G : ℝ) ^ d := by
    have : (0 : ℝ) < G := by exact_mod_cast hG
    positivity
  push_cast at h
  rw [mul_one_div_cancel hG'.ne'] at h
  have h2 : ‖startS d G M‖ ^ 2 = 1 := h
  nlinarith [norm_nonneg (startS d G M)]

theorem CE_startS (q : Fin M → (Fin d → Fin G) → (Fin d → ℝ)) (E : (Fin d → ℝ) → ℝ) :
    CE q E (startS d G M) = unif (e1 q E) (cG d G : ℂ) := by
  rw [CE_eq, startS, relabel_unif]
  congr 1
  funext i
  exact ceEquiv_e0 q E i

def regEquiv (d G M : ℕ) :
    Reg d G M ≃ ((Fin d → ℝ) × (Fin d → ℝ) × (Fin d → Fin G) × (Fin M → (Fin d → ℝ))) × Bool where
  toFun z := ((z.1, z.2.1, z.2.2.1, z.2.2.2.1), z.2.2.2.2)
  invFun p := (p.1.1, p.1.2.1, (p.1.2.2.1, p.1.2.2.2, p.2))
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable def rotU (amp : (Fin d → Fin G) → (Fin M → (Fin d → ℝ)) → ℝ)
    (hamp : ∀ i a, 0 ≤ amp i a ∧ amp i a ≤ 1) : QH d (W1 d G M) ≃ₗᵢ[ℂ] QH d (W1 d G M) :=
  (relabel (regEquiv d G M)).trans
    ((fiberRot (fun p => amp p.2.2.1 p.2.2.2) (fun p => hamp _ _)).trans
      (relabel (regEquiv d G M)).symm)

noncomputable def AE (q : Fin M → (Fin d → Fin G) → (Fin d → ℝ))
    (amp : (Fin d → Fin G) → (Fin M → (Fin d → ℝ)) → ℝ)
    (hamp : ∀ i a, 0 ≤ amp i a ∧ amp i a ≤ 1) (E : (Fin d → ℝ) → ℝ) :
    QH d (W1 d G M) ≃ₗᵢ[ℂ] QH d (W1 d G M) :=
  (CE q E).trans (rotU amp hamp)

abbrev goodP : Reg d G M → Prop := fun z => z.2.2.2.2 = true

theorem mem_range_e1 (q : Fin M → (Fin d → Fin G) → (Fin d → ℝ)) (E : (Fin d → ℝ) → ℝ)
    (x b : Fin d → ℝ) (i : Fin d → Fin G) (arr : Fin M → (Fin d → ℝ)) (f : Bool) :
    ((x, b, (i, arr, f)) : Reg d G M) ∈ Set.range (e1 q E) ↔
      x = 0 ∧ b = 0 ∧ arr = arrE q E i ∧ f = false := by
  simp only [Set.mem_range, e1, Prod.mk.injEq]
  constructor
  · rintro ⟨j, h1, h2, h3, h4, h5⟩; subst h3; exact ⟨h1.symm, h2.symm, h4.symm, h5.symm⟩
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨i, h1.symm, h2.symm, rfl, h3.symm, h4.symm⟩

theorem mem_range_e2 (q : Fin M → (Fin d → Fin G) → (Fin d → ℝ)) (E : (Fin d → ℝ) → ℝ)
    (x b : Fin d → ℝ) (i : Fin d → Fin G) (arr : Fin M → (Fin d → ℝ)) (f : Bool) :
    ((x, b, (i, arr, f)) : Reg d G M) ∈ Set.range (e2 q E) ↔
      x = 0 ∧ b = 0 ∧ arr = arrE q E i ∧ f = true := by
  simp only [Set.mem_range, e2, Prod.mk.injEq]
  constructor
  · rintro ⟨j, h1, h2, h3, h4, h5⟩; subst h3; exact ⟨h1.symm, h2.symm, h4.symm, h5.symm⟩
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨i, h1.symm, h2.symm, rfl, h3.symm, h4.symm⟩

open scoped Classical in

theorem AE_start_good (q : Fin M → (Fin d → Fin G) → (Fin d → ℝ))
    (amp : (Fin d → Fin G) → (Fin M → (Fin d → ℝ)) → ℝ)
    (hamp : ∀ i a, 0 ≤ amp i a ∧ amp i a ≤ 1) (E : (Fin d → ℝ) → ℝ) (z : Reg d G M)
    (hz : goodP z) :
    (AE q amp hamp E (startS d G M) : Reg d G M → ℂ) z =
      if z ∈ Set.range (e2 q E) then ((cG d G * Real.sqrt (amp z.2.2.1 z.2.2.2.1) : ℝ) : ℂ)
      else 0 := by
  rcases z with ⟨x, b, i, arr, f⟩
  simp only [goodP] at hz
  subst hz
  simp only [AE, rotU, LinearIsometryEquiv.trans_apply, CE_startS]
  rw [relabel_symm_apply]
  change (fiberRot (fun p => amp p.2.2.1 p.2.2.2) (fun p => hamp _ _)
      (relabel (regEquiv d G M) (unif (e1 q E) (cG d G : ℂ))) : _ → ℂ) ((x, b, i, arr), true) = _
  rw [fiberRot_apply_true, relabel_apply, relabel_apply]
  change (Real.sqrt (amp i arr) : ℂ) * (unif (e1 q E) (cG d G : ℂ) : Reg d G M → ℂ) (x, b, (i, arr, false))
      + (Real.sqrt (1 - amp i arr) : ℂ) * (unif (e1 q E) (cG d G : ℂ) : Reg d G M → ℂ) (x, b, (i, arr, true))
      = _
  have hnt : ((x, b, (i, arr, true)) : Reg d G M) ∉ Set.range (e1 q E) := by
    rw [mem_range_e1]; simp
  rw [unif_apply_not_mem _ _ _ hnt]
  by_cases h : x = 0 ∧ b = 0 ∧ arr = arrE q E i
  · have h1 : ((x, b, (i, arr, false)) : Reg d G M) ∈ Set.range (e1 q E) := by
      rw [mem_range_e1]; exact ⟨h.1, h.2.1, h.2.2, rfl⟩
    have h2 : ((x, b, (i, arr, true)) : Reg d G M) ∈ Set.range (e2 q E) := by
      rw [mem_range_e2]; exact ⟨h.1, h.2.1, h.2.2, rfl⟩
    rw [unif_apply_mem _ _ _ h1, if_pos h2]
    push_cast; ring
  · have h1 : ((x, b, (i, arr, false)) : Reg d G M) ∉ Set.range (e1 q E) := by
      rw [mem_range_e1]; tauto
    have h2 : ((x, b, (i, arr, true)) : Reg d G M) ∉ Set.range (e2 q E) := by
      rw [mem_range_e2]; tauto
    rw [unif_apply_not_mem _ _ _ h1, if_neg h2]
    ring

open scoped Classical in

theorem PAs_apply (q : Fin M → (Fin d → Fin G) → (Fin d → ℝ))
    (amp : (Fin d → Fin G) → (Fin M → (Fin d → ℝ)) → ℝ)
    (hamp : ∀ i a, 0 ≤ amp i a ∧ amp i a ≤ 1) (E : (Fin d → ℝ) → ℝ) (z : Reg d G M) :
    ((suppSub (goodP (d := d) (G := G) (M := M))).starProjection
        (AE q amp hamp E (startS d G M)) : Reg d G M → ℂ) z =
      if z ∈ Set.range (e2 q E) then ((cG d G * Real.sqrt (amp z.2.2.1 z.2.2.2.1) : ℝ) : ℂ)
      else 0 := by
  rw [starProjection_suppSub_apply]
  by_cases hz : goodP z
  · rw [if_pos hz, AE_start_good q amp hamp E z hz]
  · rw [if_neg hz]
    have : z ∉ Set.range (e2 q E) := by
      rintro ⟨i, rfl⟩; exact hz rfl
    rw [if_neg this]

noncomputable def pSucc (q : Fin M → (Fin d → Fin G) → (Fin d → ℝ))
    (amp : (Fin d → Fin G) → (Fin M → (Fin d → ℝ)) → ℝ) (E : (Fin d → ℝ) → ℝ) : ℝ :=
  (∑ i, amp i (arrE q E i)) / (G : ℝ) ^ d

theorem e2_fst (q : Fin M → (Fin d → Fin G) → (Fin d → ℝ)) (E : (Fin d → ℝ) → ℝ)
    (i : Fin d → Fin G) : (e2 q E i : Reg d G M).2.2.1 = i := rfl

theorem e2_arr (q : Fin M → (Fin d → Fin G) → (Fin d → ℝ)) (E : (Fin d → ℝ) → ℝ)
    (i : Fin d → Fin G) : (e2 q E i : Reg d G M).2.2.2.1 = arrE q E i := rfl

theorem normsq_PAs (hG : 1 ≤ G) (q : Fin M → (Fin d → Fin G) → (Fin d → ℝ))
    (amp : (Fin d → Fin G) → (Fin M → (Fin d → ℝ)) → ℝ)
    (hamp : ∀ i a, 0 ≤ amp i a ∧ amp i a ≤ 1) (E : (Fin d → ℝ) → ℝ) :
    ‖(suppSub (goodP (d := d) (G := G) (M := M))).starProjection
        (AE q amp hamp E (startS d G M))‖ ^ 2 = pSucc q amp E := by
  rw [norm_sq_eq_tsum]
  have hsupp : Function.support (fun z => ‖((suppSub (goodP (d := d) (G := G) (M := M))).starProjection
        (AE q amp hamp E (startS d G M)) : Reg d G M → ℂ) z‖ ^ 2) ⊆ Set.range (e2 q E) := by
    intro z hz
    by_contra h
    apply hz
    simp only [PAs_apply, if_neg h]
    norm_num
  rw [← (e2_injective q E).tsum_eq hsupp, tsum_fintype]
  simp only [PAs_apply, if_pos (Set.mem_range_self _), e2_fst, e2_arr, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (hamp _ _).1, cG_sq d G hG, pSucc]
  rw [← Finset.mul_sum]; ring

noncomputable def copyState (q : Fin M → (Fin d → Fin G) → (Fin d → ℝ))
    (amp : (Fin d → Fin G) → (Fin M → (Fin d → ℝ)) → ℝ)
    (hamp : ∀ i a, 0 ≤ amp i a ∧ amp i a ≤ 1) (j : ℕ) (E : (Fin d → ℝ) → ℝ) :
    QH d (W1 d G M) :=
  (groverIter (AE q amp hamp E) (startS d G M) (suppSub (goodP (d := d) (G := G) (M := M))))^[j]
    (AE q amp hamp E (startS d G M))

theorem norm_iterate_isometry {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : H ≃ₗᵢ[ℂ] H) (v : H) : ∀ j : ℕ, ‖U^[j] v‖ = ‖v‖
  | 0 => rfl
  | j + 1 => by rw [Function.iterate_succ_apply', LinearIsometryEquiv.norm_map,
      norm_iterate_isometry U v j]

theorem norm_copyState (hG : 1 ≤ G) (q : Fin M → (Fin d → Fin G) → (Fin d → ℝ))
    (amp : (Fin d → Fin G) → (Fin M → (Fin d → ℝ)) → ℝ)
    (hamp : ∀ i a, 0 ≤ amp i a ∧ amp i a ≤ 1) (j : ℕ) (E : (Fin d → ℝ) → ℝ) :
    ‖copyState q amp hamp j E‖ = 1 := by
  rw [copyState, norm_iterate_isometry, LinearIsometryEquiv.norm_map, norm_startS hG]

theorem pSucc_nonneg (q : Fin M → (Fin d → Fin G) → (Fin d → ℝ))
    (amp : (Fin d → Fin G) → (Fin M → (Fin d → ℝ)) → ℝ)
    (hamp : ∀ i a, 0 ≤ amp i a ∧ amp i a ≤ 1) (E : (Fin d → ℝ) → ℝ) : 0 ≤ pSucc q amp E := by
  unfold pSucc
  exact div_nonneg (Finset.sum_nonneg (fun i _ => (hamp _ _).1)) (by positivity)

theorem copy_grover (hG : 1 ≤ G) (q : Fin M → (Fin d → Fin G) → (Fin d → ℝ))
    (amp : (Fin d → Fin G) → (Fin M → (Fin d → ℝ)) → ℝ)
    (hamp : ∀ i a, 0 ≤ amp i a ∧ amp i a ≤ 1) (j : ℕ) (E : (Fin d → ℝ) → ℝ) :
    ∃ u : ℝ, (∀ z : Reg d G M, goodP z →
        (copyState q amp hamp j E : Reg d G M → ℂ) z =
          (u : ℂ) * (AE q amp hamp E (startS d G M) : Reg d G M → ℂ) z) ∧
      ‖(suppSub (goodP (d := d) (G := G) (M := M))).starProjection (copyState q amp hamp j E)‖ ^ 2
        = Real.sin ((2 * j + 1) * Real.arcsin (Real.sqrt (pSucc q amp E))) ^ 2 ∧
      ‖(suppSub (goodP (d := d) (G := G) (M := M))).starProjection (copyState q amp hamp j E)‖ ^ 2
        = u ^ 2 * pSucc q amp E := by
  obtain ⟨u, hu1, hu2⟩ := grover (AE q amp hamp E) (startS d G M) (norm_startS hG)
    (suppSub (goodP (d := d) (G := G) (M := M))) j
  have hn : ‖(suppSub (goodP (d := d) (G := G) (M := M))).starProjection
        (AE q amp hamp E (startS d G M))‖ = Real.sqrt (pSucc q amp E) := by
    rw [← normsq_PAs hG q amp hamp E, Real.sqrt_sq (norm_nonneg _)]
  refine ⟨u, ?_, ?_, ?_⟩
  · intro z hz
    have := congrArg (fun ψ : QH d (W1 d G M) => (ψ : Reg d G M → ℂ) z) hu1
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at this
    rw [starProjection_suppSub_apply, starProjection_suppSub_apply, if_pos hz, if_pos hz] at this
    exact this
  · rw [copyState, hu2, hn]
  · rw [copyState, hu1, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      normsq_PAs hG q amp hamp E]

theorem copy_good_mass (hG : 1 ≤ G) (q : Fin M → (Fin d → Fin G) → (Fin d → ℝ))
    (amp : (Fin d → Fin G) → (Fin M → (Fin d → ℝ)) → ℝ)
    (hamp : ∀ i a, 0 ≤ amp i a ∧ amp i a ≤ 1) (j : ℕ) (E : (Fin d → ℝ) → ℝ) :
    ∑' z : Reg d G M, (if goodP z then
        ENNReal.ofReal (‖(copyState q amp hamp j E : Reg d G M → ℂ) z‖ ^ 2) else 0)
      = ENNReal.ofReal (Real.sin ((2 * j + 1) * Real.arcsin (Real.sqrt (pSucc q amp E))) ^ 2) := by
  obtain ⟨u, -, h2, -⟩ := copy_grover hG q amp hamp j E
  rw [← h2, ← ennsum_eq]
  congr 1; funext z
  rw [starProjection_suppSub_apply]
  by_cases hz : goodP z
  · rw [if_pos hz, if_pos hz]
  · rw [if_neg hz, if_neg hz]; simp

theorem copy_good_law (hG : 1 ≤ G) (q : Fin M → (Fin d → Fin G) → (Fin d → ℝ))
    (amp : (Fin d → Fin G) → (Fin M → (Fin d → ℝ)) → ℝ)
    (hamp : ∀ i a, 0 ≤ amp i a ∧ amp i a ≤ 1) (j : ℕ) (E : (Fin d → ℝ) → ℝ)
    (g : (Fin d → Fin G) → ℝ≥0∞) (hpos : 0 < ∑ i, amp i (arrE q E i)) :
    ∑' z : Reg d G M, (if goodP z then
        ENNReal.ofReal (‖(copyState q amp hamp j E : Reg d G M → ℂ) z‖ ^ 2) * g z.2.2.1 else 0)
      = ENNReal.ofReal (Real.sin ((2 * j + 1) * Real.arcsin (Real.sqrt (pSucc q amp E))) ^ 2) *
          ∑ i, ENNReal.ofReal (amp i (arrE q E i) / ∑ i', amp i' (arrE q E i')) * g i := by
  obtain ⟨u, h1, h2, h3⟩ := copy_grover hG q amp hamp j E
  set S := ∑ i, amp i (arrE q E i) with hS
  have hsupp : Function.support (fun z : Reg d G M => if goodP z then
        ENNReal.ofReal (‖(copyState q amp hamp j E : Reg d G M → ℂ) z‖ ^ 2) * g z.2.2.1 else 0)
      ⊆ Set.range (e2 q E) := by
    intro z hz
    by_contra h
    apply hz
    by_cases hg : goodP z
    · simp only [if_pos hg]
      rw [h1 z hg, AE_start_good q amp hamp E z hg, if_neg h]
      simp
    · simp only [if_neg hg]
  rw [← (e2_injective q E).tsum_eq hsupp, tsum_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have hgood : goodP (e2 q E i : Reg d G M) := rfl
  rw [if_pos hgood, h1 _ hgood, AE_start_good q amp hamp E _ hgood, if_pos (Set.mem_range_self _),
    e2_fst, e2_arr, ← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg _)]
  congr 2
  rw [← h2, h3]
  have hGd : (0 : ℝ) < (G : ℝ) ^ d := by
    have : (0 : ℝ) < G := by exact_mod_cast hG
    positivity
  rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    mul_pow, sq_abs, sq_abs, mul_pow, Real.sq_sqrt (hamp _ _).1, cG_sq d G hG, pSucc, ← hS]
  field_simp

theorem copy_good_law_measure (hG : 1 ≤ G) (q : Fin M → (Fin d → Fin G) → (Fin d → ℝ))
    (amp : (Fin d → Fin G) → (Fin M → (Fin d → ℝ)) → ℝ)
    (hamp : ∀ i a, 0 ≤ amp i a ∧ amp i a ≤ 1) (j : ℕ) (E : (Fin d → ℝ) → ℝ)
    (out : (Fin d → Fin G) → ProbabilityMeasure (Torus d)) (S : Set (Torus d))
    (hpos : 0 < ∑ i, amp i (arrE q E i)) :
    ∑' z : Reg d G M, (if goodP z then
        ENNReal.ofReal (‖(copyState q amp hamp j E : Reg d G M → ℂ) z‖ ^ 2) *
          (out z.2.2.1 : Measure (Torus d)) S else 0)
      = ENNReal.ofReal (Real.sin ((2 * j + 1) * Real.arcsin (Real.sqrt (pSucc q amp E))) ^ 2) *
          ∑ i, ENNReal.ofReal (amp i (arrE q E i) / ∑ i', amp i' (arrE q E i')) *
            (out i : Measure (Torus d)) S :=
  copy_good_law hG q amp hamp j E (fun i => (out i : Measure (Torus d)) S) hpos

theorem blockU_realizes (q : Fin M → (Fin d → Fin G) → (Fin d → ℝ)) (t : Fin M) :
    Realizes 1 (fun E => blockU q t E) :=
  (Realizes.comp (Realizes.const (relabel (shiftEquiv q t)))
    (Realizes.comp Realizes.oracle
      (Realizes.const ((relabel (shiftEquiv q t)).symm.trans (relabel (swapEquiv t)))))).congr
    rfl (fun E => rfl)

theorem foldl_blocks_realizes (q : Fin M → (Fin d → Fin G) → (Fin d → ℝ)) :
    ∀ (l : List (Fin M)) (n : ℕ) (F : ((Fin d → ℝ) → ℝ) → (QH d (W1 d G M) ≃ₗᵢ[ℂ] QH d (W1 d G M))),
      Realizes n F →
      Realizes (n + l.length) (fun E => l.foldl (fun U t => U.trans (blockU q t E)) (F E))
  | [], n, F, h => h.congr (by simp) (fun E => rfl)
  | t :: l, n, F, h => by
    have h1 := Realizes.comp h (blockU_realizes q t)
    exact (foldl_blocks_realizes q l (n + 1) _ h1).congr (by simp; omega)
      (fun E => by simp only [List.foldl_cons])

theorem CE_realizes (q : Fin M → (Fin d → Fin G) → (Fin d → ℝ)) :
    Realizes M (fun E => CE q E) :=
  (foldl_blocks_realizes q (List.finRange M) 0 _
    (Realizes.const (LinearIsometryEquiv.refl ℂ (QH d (W1 d G M))))).congr
    (by simp) (fun E => rfl)

theorem AE_realizes (q : Fin M → (Fin d → Fin G) → (Fin d → ℝ))
    (amp : (Fin d → Fin G) → (Fin M → (Fin d → ℝ)) → ℝ)
    (hamp : ∀ i a, 0 ≤ amp i a ∧ amp i a ≤ 1) :
    Realizes M (fun E => AE q amp hamp E) :=
  (Realizes.comp (CE_realizes q) (Realizes.const (rotU amp hamp))).congr (by simp)
    (fun E => rfl)

theorem groverIter_realizes (q : Fin M → (Fin d → Fin G) → (Fin d → ℝ))
    (amp : (Fin d → Fin G) → (Fin M → (Fin d → ℝ)) → ℝ)
    (hamp : ∀ i a, 0 ≤ amp i a ∧ amp i a ≤ 1) :
    Realizes (2 * M) (fun E => groverIter (AE q amp hamp E) (startS d G M)
      (suppSub (goodP (d := d) (G := G) (M := M)))) :=
  (Realizes.comp (Realizes.const (reflOff (suppSub (goodP (d := d) (G := G) (M := M)))))
    (Realizes.comp (AE_realizes q amp hamp).symm
      (Realizes.comp (Realizes.const (reflOff (ℂ ∙ startS d G M))) (AE_realizes q amp hamp)))).congr
    (by omega) (fun E => rfl)

theorem copyF_realizes (q : Fin M → (Fin d → Fin G) → (Fin d → ℝ))
    (amp : (Fin d → Fin G) → (Fin M → (Fin d → ℝ)) → ℝ)
    (hamp : ∀ i a, 0 ≤ amp i a ∧ amp i a ≤ 1) (j : ℕ) :
    Realizes (M + j * (2 * M)) (fun E => (AE q amp hamp E).trans
      (ltpow (groverIter (AE q amp hamp E) (startS d G M)
        (suppSub (goodP (d := d) (G := G) (M := M)))) j)) :=
  Realizes.comp (AE_realizes q amp hamp) ((groverIter_realizes q amp hamp).iterate j)

theorem ltpow_apply {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : H ≃ₗᵢ[ℂ] H) (v : H) : ∀ j : ℕ, ltpow U j v = U^[j] v
  | 0 => rfl
  | j + 1 => by
    rw [Function.iterate_succ_apply', ← ltpow_apply U v j]; rfl

theorem copyF_start (q : Fin M → (Fin d → Fin G) → (Fin d → ℝ))
    (amp : (Fin d → Fin G) → (Fin M → (Fin d → ℝ)) → ℝ)
    (hamp : ∀ i a, 0 ≤ amp i a ∧ amp i a ≤ 1) (j : ℕ) (E : (Fin d → ℝ) → ℝ) :
    ((AE q amp hamp E).trans (ltpow (groverIter (AE q amp hamp E) (startS d G M)
        (suppSub (goodP (d := d) (G := G) (M := M)))) j)) (startS d G M)
      = copyState q amp hamp j E := by
  rw [LinearIsometryEquiv.trans_apply, ltpow_apply]; rfl

end Circuit

end GevreyGibbsSep.QC
end



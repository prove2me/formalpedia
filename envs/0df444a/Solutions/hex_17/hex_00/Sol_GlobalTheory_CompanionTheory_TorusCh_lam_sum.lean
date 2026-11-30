-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TorusCh.lam_sum
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T08:59:29.644129+00:00
-- url     : https://prove2.me/submissions/7f171342-e421-4071-9ce4-8d076364608c

import Definitions.hex_33.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LogAbsBasicFacts
import Definitions.hex_46.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MulEqOfRangeLe
import Definitions.hex_0a.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_NonEllFlag
import Mathlib
import Mathlib.Tactic
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
set_option maxHeartbeats 1000000

section
open NumberField IsDedekindDomain Matrix Polynomial
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TorusCh

section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem aux_fin (u : Ad E) (hu : IsUnit u) :
    (Function.support fun w : HeightOneSpectrum (𝓞 E) => Real.log ‖cW w u‖).Finite := by
  obtain ⟨v, rfl⟩ := hu
  have h1 : ∀ᶠ w : HeightOneSpectrum (𝓞 E) in Filter.cofinite, cW w (v : Ad E) ∈ w.adicCompletionIntegers E :=
    (v : Ad E).2.2
  have h2 : ∀ᶠ w : HeightOneSpectrum (𝓞 E) in Filter.cofinite, cW w ((v⁻¹ : (Ad E)ˣ) : Ad E) ∈ w.adicCompletionIntegers E :=
    ((v⁻¹ : (Ad E)ˣ) : Ad E).2.2
  refine (Filter.eventually_cofinite.mp (h1.and h2)).subset fun w hw => ?_
  intro ⟨a, b⟩
  apply hw
  have na : ‖cW w (v : Ad E)‖ ≤ 1 := Valued.toNormedField.norm_le_one_iff.mpr a
  have nb : ‖cW w ((v⁻¹ : (Ad E)ˣ) : Ad E)‖ ≤ 1 := Valued.toNormedField.norm_le_one_iff.mpr b
  have m : ‖cW w (v : Ad E)‖ * ‖cW w ((v⁻¹ : (Ad E)ˣ) : Ad E)‖ = 1 := by
    rw [← norm_mul, ← map_mul, Units.mul_inv, map_one, norm_one]
  have : ‖cW w (v : Ad E)‖ = 1 := by
    refine le_antisymm na ?_
    calc (1:ℝ) = _ := m.symm
      _ ≤ ‖cW w (v : Ad E)‖ * 1 := mul_le_mul_of_nonneg_left nb (norm_nonneg _)
      _ = _ := mul_one _
  show Real.log ‖cW w (v : Ad E)‖ = 0
  rw [this, Real.log_one]

theorem aux_logmul (u u' : Ad E) (hu : IsUnit u) (hu' : IsUnit u') : logAbs (u * u') = logAbs u + logAbs u' := by
  unfold PositivityTheory.Rg.BcB.logAbs
  have nv : ∀ (x : Ad E), IsUnit x → ∀ v : InfinitePlace E, ‖cV v x‖ ≠ 0 := fun x hx v =>
    norm_ne_zero_iff.mpr (hx.map (cV v)).ne_zero
  have nw : ∀ (x : Ad E), IsUnit x → ∀ w : HeightOneSpectrum (𝓞 E), ‖cW w x‖ ≠ 0 := fun x hx w =>
    norm_ne_zero_iff.mpr (hx.map (cW w)).ne_zero
  have e1 : ∀ v : InfinitePlace E, Real.log (‖cV v (u * u')‖ ^ 2) = Real.log (‖cV v u‖ ^ 2) + Real.log (‖cV v u'‖ ^ 2) := by
    intro v
    rw [map_mul, norm_mul, mul_pow, Real.log_mul (pow_ne_zero _ (nv u hu v)) (pow_ne_zero _ (nv u' hu' v))]
  have e2 : ∀ w : HeightOneSpectrum (𝓞 E), Real.log ‖cW w (u * u')‖ = Real.log ‖cW w u‖ + Real.log ‖cW w u'‖ := by
    intro w
    rw [map_mul, norm_mul, Real.log_mul (nw u hu w) (nw u' hu' w)]
  rw [Finset.sum_congr rfl (fun v _ => e1 v), finsum_congr e2, Finset.sum_add_distrib,
    finsum_add_distrib (aux_fin u hu) (aux_fin u' hu')]
  ring

theorem aux_logone : logAbs (1 : Ad E) = 0 := by
  have h := aux_logmul (E := E) 1 1 isUnit_one isUnit_one
  rw [mul_one] at h
  linarith

theorem aux_idem (e : Matrix (Fin n) (Fin n) E) (he : e * e = e) : rm e * rm e = rm e := by
  unfold GlobalTheory.CompanionTheory.TorusCh.rm
  rw [← Matrix.map_mul, he]

theorem aux_prod (P : Matrix (Fin n) (Fin n) (Ad E)) (hP : P * P = P) (A B : Matrix (Fin n) (Fin n) (Ad E))
    (hA : A * P = P * A) : (1 + P * (A - 1)) * (1 + P * (B - 1)) = 1 + P * (A * B - 1) := by
  have h1 : P * (A - 1) * (P * (B - 1)) = P * (A - 1) * (B - 1) := by
    have c : (A - 1) * P = P * (A - 1) := by rw [sub_mul, mul_sub, one_mul, mul_one, hA]
    rw [mul_assoc, ← mul_assoc (A - 1), c, mul_assoc P (A-1), ← mul_assoc P, ← mul_assoc P, hP, mul_assoc]
  rw [add_mul, one_mul, mul_add, mul_one, h1]
  noncomm_ring

theorem aux_chimul (e : Matrix (Fin n) (Fin n) E) (he : e * e = e) (t t' : GA E n)
    (ht : t.val * rm e = rm e * t.val) : chi e (t * t') = chi e t * chi e t' := by
  unfold GlobalTheory.CompanionTheory.TorusCh.chi
  rw [← Matrix.det_mul, aux_prod _ (aux_idem e he) _ _ ht, Units.val_mul]

theorem aux_chione (e : Matrix (Fin n) (Fin n) E) : chi e (1 : GA E n) = 1 := by
  unfold GlobalTheory.CompanionTheory.TorusCh.chi
  rw [Units.val_one, sub_self, mul_zero, add_zero, Matrix.det_one]

theorem aux_comm_inv (e : Matrix (Fin n) (Fin n) E) (t : GA E n) (ht : t.val * rm e = rm e * t.val) :
    (t⁻¹ : GA E n).val * rm e = rm e * (t⁻¹ : GA E n).val := by
  have h : Commute (t.val) (rm e) := ht
  exact h.units_inv_left

theorem aux_chiunit (e : Matrix (Fin n) (Fin n) E) (he : e * e = e) (t : GA E n)
    (ht : t.val * rm e = rm e * t.val) : IsUnit (chi e t) := by
  have h := aux_chimul e he t t⁻¹ ht
  rw [mul_inv_cancel, aux_chione] at h
  exact IsUnit.of_mul_eq_one _ h.symm

theorem aux_lammul (e : Matrix (Fin n) (Fin n) E) (he : e * e = e) (t t' : GA E n) (ht : t.val * rm e = rm e * t.val)
    (ht' : t'.val * rm e = rm e * t'.val) : lam e (t * t') = lam e t + lam e t' := by
  unfold GlobalTheory.CompanionTheory.TorusCh.lam
  rw [aux_chimul e he t t' ht, aux_logmul _ _ (aux_chiunit e he t ht) (aux_chiunit e he t' ht')]

theorem aux_lamone (e : Matrix (Fin n) (Fin n) E) : lam e (1 : GA E n) = 0 := by
  unfold GlobalTheory.CompanionTheory.TorusCh.lam
  rw [aux_chione, aux_logone]
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TorusCh
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
theorem _root_.solution {ι : Type} (s : Finset ι) (f : ι → Matrix (Fin n) (Fin n) E) (hf : ∀ i ∈ s, f i * f i = f i)
    (ho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → f i * f j = 0) (t : GA E n) (ht : ∀ i ∈ s, t.val * rm (f i) = rm (f i) * t.val) :
    lam (∑ i ∈ s, f i) t = ∑ i ∈ s, lam (f i) t  := by
  have key : ∀ s : Finset ι, (∀ i ∈ s, f i * f i = f i) → (∀ i ∈ s, ∀ j ∈ s, i ≠ j → f i * f j = 0) →
      (∀ i ∈ s, t.val * rm (f i) = rm (f i) * t.val) →
      (rm (∑ i ∈ s, f i) = ∑ i ∈ s, rm (f i)) ∧ chi (∑ i ∈ s, f i) t = ∏ i ∈ s, chi (f i) t := by
    intro s
    have hsum : ∀ s : Finset ι, rm (∑ i ∈ s, f i) = ∑ i ∈ s, rm (f i) := by
      intro s
      exact map_sum ((algebraMap E (Ad E)).mapMatrix) f s
    classical
    induction s using Finset.induction_on with
    | empty =>
      intro _ _ _
      refine ⟨hsum _, ?_⟩
      unfold GlobalTheory.CompanionTheory.TorusCh.chi
      rw [Finset.prod_empty, hsum, Finset.sum_empty, zero_mul, add_zero, Matrix.det_one]
    | insert a s ha ih =>
      intro h1 h2 h3
      refine ⟨hsum _, ?_⟩
      have ih' := ih (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
        (fun i hi j hj => h2 i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj))
        (fun i hi => h3 i (Finset.mem_insert_of_mem hi))
      rw [Finset.prod_insert ha, ← ih'.2]
      unfold GlobalTheory.CompanionTheory.TorusCh.chi
      rw [← Matrix.det_mul]
      congr 1
      rw [Finset.sum_insert ha]
      set P := rm (f a) with hP
      set Q := rm (∑ i ∈ s, f i) with hQ
      have hPQ : P * Q = 0 := by
        rw [hQ, hsum, Finset.mul_sum]
        refine Finset.sum_eq_zero fun i hi => ?_
        have : f a * f i = 0 := h2 a (Finset.mem_insert_self _ _) i (Finset.mem_insert_of_mem hi)
          (fun h => ha (h ▸ hi))
        rw [hP]
        unfold GlobalTheory.CompanionTheory.TorusCh.rm
        rw [← Matrix.map_mul, this, Matrix.map_zero _ (map_zero _)]
      have hadd : rm (f a + ∑ i ∈ s, f i) = P + Q :=
        map_add ((algebraMap E (Ad E)).mapMatrix) _ _
      have hPc : t.val * P = P * t.val := h3 a (Finset.mem_insert_self _ _)
      have c : (t.val - 1) * Q = Q * (t.val - 1) := by
        have : t.val * Q = Q * t.val := by
          rw [hQ, hsum, Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i hi => h3 i (Finset.mem_insert_of_mem hi)
        rw [sub_mul, mul_sub, one_mul, mul_one, this]
      have z : P * (t.val - 1) * (Q * (t.val - 1)) = 0 := by
        rw [mul_assoc, ← mul_assoc (t.val - 1), c, mul_assoc Q, ← mul_assoc P, hPQ, zero_mul]
      rw [hadd, add_mul P Q, add_mul 1, one_mul, mul_add (P * (t.val - 1)), mul_one, z, add_zero]
      abel
  have unit : ∀ i ∈ s, IsUnit (chi (f i) t) := fun i hi => aux_chiunit (f i) (hf i hi) t (ht i hi)
  have logprod : ∀ s' : Finset ι, (∀ i ∈ s', IsUnit (chi (f i) t)) →
      logAbs (∏ i ∈ s', chi (f i) t) = ∑ i ∈ s', logAbs (chi (f i) t) := by
    intro s'
    classical
    induction s' using Finset.induction_on with
    | empty => intro _; rw [Finset.prod_empty, Finset.sum_empty, aux_logone]
    | insert a s' ha ih =>
      intro h
      have h' : ∀ i ∈ s', IsUnit (chi (f i) t) := fun i hi => h i (Finset.mem_insert_of_mem hi)
      rw [Finset.prod_insert ha, Finset.sum_insert ha, aux_logmul _ _ (h a (Finset.mem_insert_self _ _))
        (Finset.prod_induction _ IsUnit (fun _ _ => IsUnit.mul) isUnit_one h'), ih h']
  unfold GlobalTheory.CompanionTheory.TorusCh.lam
  rw [(key s hf ho ht).2]
  exact logprod s unit


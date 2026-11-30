-- Prove2me | solution 1 for Kyprianou.Ch06.weightedConsecutiveIncrementBlocks
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T10:36:36.618875+00:00
-- url     : https://prove2.me/submissions/df6d32d9-283f-405e-a025-a360c67c60b1

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.Logic.Equiv.Fin.Basic
open MeasureTheory Set
open scoped ENNReal BigOperators
set_option autoImplicit false

/-- Extend weighted increment rectangles to arbitrary tests of two
consecutive blocks of increments, including empty blocks. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (I : Nat → Omega → Real) (hI : ∀ i, Measurable (I i))
    (mu : Measure Real) [IsProbabilityMeasure mu]
    (A : Set Omega) (k l : Nat)
    (h : ∀ B : Fin (k+l) → Set Real, (∀ i, MeasurableSet (B i)) →
      P (A ∩ {w | ∀ i : Fin (k+l), I i.val w ∈ B i}) =
        P A * ∏ i : Fin (k+l), mu (B i))
    (U : Set (Fin k → Real)) (V : Set (Fin l → Real))
    (hU : MeasurableSet U) (hV : MeasurableSet V) :
    P (A ∩ {w | (fun i : Fin k => I i.val w) ∈ U ∧
      (fun j : Fin l => I (k+j.val) w) ∈ V}) =
      P A * ((Measure.pi fun _ : Fin k => mu) U) *
        ((Measure.pi fun _ : Fin l => mu) V) := by
  let W : Omega → Fin (k+l) → Real := fun w i => I i.val w
  have hW : Measurable W := measurable_pi_lambda _ fun i => hI _
  have hmap : (P.restrict A).map W = P A • Measure.pi (fun _ : Fin (k+l) => mu) := by
    apply ext_of_generate_finite
      (Set.pi univ '' Set.pi univ (fun _ : Fin (k+l) => {s : Set Real | MeasurableSet s}))
      generateFrom_pi.symm isPiSystem_pi
    · rintro _ ⟨B,hB,rfl⟩
      have hm (i : Fin (k+l)) : MeasurableSet (B i) := hB i (mem_univ i)
      have hb : MeasurableSet (Set.pi univ B) := MeasurableSet.pi (to_countable univ) fun i _ => hm i
      rw [Measure.map_apply hW hb,Measure.restrict_apply (hW hb),Measure.smul_apply,Measure.pi_pi]
      simpa [W,Set.inter_comm,Set.preimage,Set.mem_univ_pi,smul_eq_mul] using h B hm
    · rw [Measure.map_apply hW MeasurableSet.univ,Set.preimage_univ,Measure.restrict_apply MeasurableSet.univ,
        Measure.smul_apply,Measure.pi_univ]
      simp
  let e : (Fin (k+l) → Real) ≃ᵐ ((Fin k → Real) × (Fin l → Real)) :=
    (MeasurableEquiv.piCongrLeft (fun _ : Fin k ⊕ Fin l => Real) finSumFinEquiv.symm).trans
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin k ⊕ Fin l => Real))
  have h1 := measurePreserving_piCongrLeft (α := fun _ : Fin k ⊕ Fin l => Real) (fun _ => mu) finSumFinEquiv.symm
  have h2 := (measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin k ⊕ Fin l => mu)).symm
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin k ⊕ Fin l => Real)).symm
  have hE : MeasurePreserving e (Measure.pi fun _ : Fin (k+l) => mu)
      ((Measure.pi fun _ : Fin k => mu).prod (Measure.pi fun _ : Fin l => mu)) :=
    h2.comp h1
  have he (x : Fin (k+l) → Real) :
      e x = (fun i : Fin k => x (Fin.castAdd l i),fun j : Fin l => x (Fin.natAdd k j)) := by
    apply Prod.ext
    · funext i
      change (MeasurableEquiv.piCongrLeft (fun _ : Fin k ⊕ Fin l => Real) finSumFinEquiv.symm x) (Sum.inl i) = _
      simpa only [finSumFinEquiv_symm_apply_castAdd] using (MeasurableEquiv.piCongrLeft_apply_apply finSumFinEquiv.symm (β := fun _ : Fin k ⊕ Fin l => Real) x (Fin.castAdd l i))
    · funext j
      change (MeasurableEquiv.piCongrLeft (fun _ : Fin k ⊕ Fin l => Real) finSumFinEquiv.symm x) (Sum.inr j) = _
      simpa only [finSumFinEquiv_symm_apply_natAdd] using (MeasurableEquiv.piCongrLeft_apply_apply finSumFinEquiv.symm (β := fun _ : Fin k ⊕ Fin l => Real) x (Fin.natAdd k j))
  have htest : MeasurableSet (e ⁻¹' (U ×ˢ V)) := e.measurable (hU.prod hV)
  have hleft : A ∩ {w | (fun i : Fin k => I i.val w) ∈ U ∧
      (fun j : Fin l => I (k+j.val) w) ∈ V} = A ∩ W ⁻¹' (e ⁻¹' (U ×ˢ V)) := by
    ext w
    simp [he,W]
  rw [hleft,Set.inter_comm,← Measure.restrict_apply (hW htest),
    ← Measure.map_apply hW htest,hmap,Measure.smul_apply,smul_eq_mul,
    ← Measure.map_apply e.measurable (hU.prod hV),hE.map_eq,Measure.prod_prod,mul_assoc]

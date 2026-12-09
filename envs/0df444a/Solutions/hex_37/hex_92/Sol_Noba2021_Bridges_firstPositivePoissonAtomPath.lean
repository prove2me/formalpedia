-- Prove2me | solution 1 for Noba2021.Bridges.firstPositivePoissonAtomPath
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T18:27:33.595372+00:00
-- url     : https://prove2.me/submissions/0a65125b-1a4e-4f78-8598-245f16c7c88b

import Theorems.hex_a5.hex_0b.Thm_Noba2021_Bridges_locallyFiniteFirstMarkedAtom
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution (A : Set (ℝ≥0 × ℝ))
    (hpos : ∀ a∈A, 0<a.1 ∧ 0<a.2) (hs : Set.InjOn Prod.fst A)
    (hLocal : ∀ t : ℝ≥0, Set.Finite {p : ℝ≥0 × ℝ | p∈A ∧ p.1≤t}) :
    let N := Measure.sum (fun a : A => Measure.dirac a.val)
    let C (t : ℝ≥0) (B : Set ℝ) := ⌊(N (Ioc 0 t ×ˢ B)).toReal⌋₊
    let J (t : ℝ≥0) := ∫ p in Ioc (0:ℝ≥0) t ×ˢ (univ : Set ℝ), p.2 ∂N
    let τ := sInf ((fun t : ℝ≥0 => (t : WithTop ℝ≥0)) '' {t | 0<t ∧ 0<C t univ})
    τ=sInf ((fun t : ℝ≥0 => (t : WithTop ℝ≥0)) '' {t | 0<t ∧ 0<J t}) ∧
    (τ ≠ ⊤ → ∃ z : ℝ, 0<z ∧ J (τ.untopD 0)=z ∧ 0<C (τ.untopD 0) {z}) ∧
    (∀ t : ℝ≥0, (t:WithTop ℝ≥0)<τ → J t=0) := by
  classical
  dsimp only
  let N := Measure.sum (fun a : A => Measure.dirac a.val)
  let C (t : ℝ≥0) (B : Set ℝ) := ⌊(N (Ioc 0 t ×ˢ B)).toReal⌋₊
  let J (t : ℝ≥0) := ∫ p in Ioc (0:ℝ≥0) t ×ˢ (univ : Set ℝ), p.2 ∂N
  let f (t : ℝ≥0) : WithTop ℝ≥0 := t
  let Tc : Set ℝ≥0 := {t | 0<t ∧ 0<C t univ}
  let Tj : Set ℝ≥0 := {t | 0<t ∧ 0<J t}
  change sInf (f '' Tc)=sInf (f '' Tj) ∧
    (sInf (f '' Tc) ≠ ⊤ → ∃ z : ℝ, 0<z ∧ J ((sInf (f '' Tc)).untopD 0)=z ∧
      0<C ((sInf (f '' Tc)).untopD 0) {z}) ∧
    (∀ t : ℝ≥0, (t:WithTop ℝ≥0)<sInf (f '' Tc) → J t=0)
  by_cases h : A.Nonempty
  · obtain ⟨a,ha,hpre,hAt⟩ := Noba2021.Bridges.locallyFiniteFirstMarkedAtom A h
      (fun p hp => (hpos p hp).1) hs hLocal
    have hC0 (t : ℝ≥0) (ht : t<a.val.1) : C t univ=0 := by
      unfold C
      rw [← Measure.restrict_apply_univ,show N.restrict (Ioc 0 t ×ˢ (univ : Set ℝ))=0 from hpre t ht]
      simp
    have hJ0 (t : ℝ≥0) (ht : t<a.val.1) : J t=0 := by
      unfold J
      rw [show N.restrict (Ioc 0 t ×ˢ (univ : Set ℝ))=0 from hpre t ht,integral_zero_measure]
    have hCa (B : Set ℝ) (hB : MeasurableSet B) (hm : a.val.2∈B) : C a.val.1 B=1 := by
      unfold C
      have hE : N (Ioc 0 a.val.1 ×ˢ B)=Measure.dirac a.val (univ ×ˢ B) := by
        rw [← show N.restrict (Ioc 0 a.val.1 ×ˢ (univ : Set ℝ))=Measure.dirac a.val from hAt,
          Measure.restrict_apply (MeasurableSet.univ.prod hB)]
        congr 1
        ext p
        simp [and_comm]
      rw [hE,Measure.dirac_apply_of_mem (show a.val∈(univ : Set ℝ≥0) ×ˢ B from ⟨mem_univ _,hm⟩)]
      simp
    have hJa : J a.val.1=a.val.2 := by
      unfold J
      rw [show N.restrict (Ioc 0 a.val.1 ×ˢ (univ : Set ℝ))=Measure.dirac a.val from hAt,
        integral_dirac]
    have hsmall := hpos _ a.2
    have hτc : sInf (f '' Tc)=f a.val.1 := by
      have hm : f a.val.1 ∈ f '' Tc := ⟨a.val.1,⟨hsmall.1,by simp [hCa univ MeasurableSet.univ (mem_univ _)]⟩,rfl⟩
      apply le_antisymm (sInf_le hm)
      apply le_sInf
      rintro _ ⟨t,ht,rfl⟩
      exact WithTop.coe_le_coe.mpr (le_of_not_gt (fun hl => ht.2.ne' (hC0 t hl)))
    have hτj : sInf (f '' Tj)=f a.val.1 := by
      have hm : f a.val.1 ∈ f '' Tj := ⟨a.val.1,⟨hsmall.1,by simpa only [hJa] using hsmall.2⟩,rfl⟩
      apply le_antisymm (sInf_le hm)
      apply le_sInf
      rintro _ ⟨t,ht,rfl⟩
      exact WithTop.coe_le_coe.mpr (le_of_not_gt (fun hl => ht.2.ne' (hJ0 t hl)))
    rw [hτc,hτj]
    refine ⟨rfl,fun _ => ⟨a.val.2,hsmall.2,?_,?_⟩,?_⟩
    · simpa only [f,WithTop.untopD_coe] using hJa
    · change 0<C a.val.1 {a.val.2}
      rw [hCa {a.val.2} (measurableSet_singleton _) (mem_singleton _)]
      decide
    · intro t ht
      exact hJ0 t (WithTop.coe_lt_coe.mp ht)
  · have he : A=∅ := Set.not_nonempty_iff_eq_empty.mp h
    have hN : N=0 := by simp [N,he]
    have hc : Tc=∅ := by ext t; simp [Tc,C,hN]
    have hj : Tj=∅ := by ext t; simp [Tj,J,hN]
    simp [hc,hj,J,hN]

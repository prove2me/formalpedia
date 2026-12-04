-- Prove2me | solution 1 for pushforwardKillingGeometryForEveryChosenSimpleRepresentationV9
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T12:20:28.034167+00:00
-- url     : https://prove2.me/submissions/4bc40032-2464-4229-99dc-a4a4422d9050

import Theorems.hex_57.hex_38.Thm_measurableFirstLethalAtomGraphFromRationalRacesV9
import Theorems.hex_05.hex_63.Thm_markedKillingGraphIdentifiesFirstInfiniteExcursionV9
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Measure.Prod
open MeasureTheory Set Filter Function Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

private theorem atomicMeasureMeasurableCountEncardV10
    {E : Type} [MeasurableSpace E] (A S : Set E) (hS : MeasurableSet S)
    :
    (Measure.sum (fun a : A => Measure.dirac a.val)) S = ((A ∩ S).encard : ENNReal) := by
  classical
  rw [Measure.sum_apply _ hS]
  have hD (a : A) : Measure.dirac a.val S =
      {a : A | a.val ∈ S}.indicator (fun _ => (1 : ENNReal)) a := by
    rw [Measure.dirac_apply' _ hS]
    by_cases hk : a.val ∈ S <;> simp [hk]
  simp_rw [hD]
  rw [← tsum_subtype]
  let e : {a : A // a.val ∈ S} ≃ ↑(A ∩ S) := {
    toFun a := ⟨a.val.val,a.val.property,a.property⟩
    invFun a := ⟨⟨a.val,a.property.1⟩,a.property.2⟩
    left_inv a := rfl
    right_inv a := rfl }
  calc
    (∑' (_ : {a : A // a.val ∈ S}), (1 : ENNReal)) =
        ∑' (_ : ↑(A ∩ S)), (1 : ENNReal) := e.tsum_eq (fun _ : ↑(A ∩ S) => (1 : ENNReal))
    _ = _ := ENNReal.tsum_set_one _

theorem solution
    {W : Type} [MeasurableSpace W] (R : Measure W) [IsProbabilityMeasure R]
    (N K : W → Measure (NNReal × ExcursionMarkV2)) (L : W → WithTop NNReal)
    (J : W → Option ExcursionMarkV2) (C : W → Measure (NNReal × ExcursionMarkV2))
    (hN : Measurable N) (hL : Measurable L) (hJ : Measurable J) (hC : Measurable C)
    (I : Set ExcursionMarkV2) (hI : MeasurableSet I)
    (hK : ∀ w, K w = (N w).restrict (Prod.snd ⁻¹' I))
    (hFinite : ∀ n : Nat, ∀ᵐ w ∂ R, K w (Ioc 0 (n:NNReal) ×ˢ I) ≠ ⊤)
    (D : Nat → Set ExcursionMarkV2) (hD : ∀ j, MeasurableSet (D j))
    (hSep : ∀ a b : ExcursionMarkV2, (∀ j, a ∈ D j ↔ b ∈ D j) → a = b)
    (v : Nat → NNReal) (hv : ∀ t : NNReal, ∀ l : WithTop NNReal, (t : WithTop NNReal) < l →
      ∃ k, t ≤ v k ∧ (v k : WithTop NNReal) < l)
    (hRace : ∀ᵐ w ∂ R, (∀ t : NNReal, (t : WithTop NNReal) < L w ↔ K w (Ioc 0 t ×ˢ I) = 0) ∧
      (J w = none ↔ L w = ⊤) ∧
      (∀ B : Set ExcursionMarkV2, MeasurableSet B → (J w ∈ Option.some '' B ↔ ∃ k,
        K w (Ioc 0 (v k) ×ˢ (I ∩ B)) ≠ 0 ∧ K w (Ioc 0 (v k) ×ˢ (I ∩ Bᶜ)) = 0))) :
    let Q := Measure.map (fun w => (N w,L w,J w,C w)) R
    ∀ᵐ z ∂Q, ∀ A : Set (NNReal × ExcursionMarkV2), (∀ a ∈ A, 0 < a.1) →
      (∀ a ∈ A, ∀ b ∈ A, a.1 = b.1 → a = b) → z.1 = Measure.sum (fun a : A => Measure.dirac a.val) →
      if z.2.1 = ⊤ then z.2.2.1 = none ∧ ∀ a ∈ A, a.2 ∉ I
      else ∃ m : ExcursionMarkV2, z.2.2.1 = some m ∧ (z.2.1.untopD 0,m) ∈ A ∧ m ∈ I ∧
        ∀ a ∈ A, a.2 ∈ I → z.2.1 ≤ (a.1 : WithTop NNReal) := by
  classical
  let X := NNReal × ExcursionMarkV2
  let St := Measure X × WithTop NNReal × Option ExcursionMarkV2 × Measure X
  let F (w : W) : St := (N w,L w,J w,C w)
  let Q := Measure.map F R
  have hF : Measurable F := hN.prodMk (hL.prodMk (hJ.prodMk hC))
  have eqv (w : W) (t : NNReal) (B : Set ExcursionMarkV2) (mb : MeasurableSet B) (sub : B ⊆ I) :
      K w (Ioc 0 t ×ˢ B) = N w (Ioc 0 t ×ˢ B) := by
    rw [hK w,Measure.restrict_apply (measurableSet_Ioc.prod mb),inter_eq_left.mpr]
    exact fun a ha => sub ha.2
  let Good (n : Measure X) (l : WithTop NNReal) (j : Option ExcursionMarkV2) :=
      (∀ k, (v k : WithTop NNReal) < l ↔ n (Ioc 0 (v k) ×ˢ I) = 0) ∧ (j = none ↔ l = ⊤) ∧
      (∀ u, j ∈ Option.some '' D u ↔ ∃ k, n (Ioc 0 (v k) ×ˢ (I ∩ D u)) ≠ 0 ∧
          n (Ioc 0 (v k) ×ˢ (I ∩ (D u)ᶜ)) = 0)
  have hMeas : MeasurableSet {z : St | Good z.1 z.2.1 z.2.2.1} := by
    have m : Measurable (fun z : St => (z.1,z.2.1,z.2.2.1)) :=
      measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
        (measurable_fst.comp (measurable_snd.comp measurable_snd)))
    exact m (measurableFirstLethalAtomGraphFromRationalRacesV9 I hI D hD hSep v hv).1
  have hQ : ∀ᵐ z ∂Q, Good z.1 z.2.1 z.2.2.1 := by
    apply (ae_map_iff hF.aemeasurable hMeas).2
    filter_upwards [hRace] with w hw
    refine ⟨fun k => ?_,hw.2.1,fun u => ?_⟩
    · simpa only [F,eqv w _ I hI Subset.rfl] using hw.1 (v k)
    · simpa only [F,eqv w _ _ (hI.inter (hD u)) inter_subset_left,
        eqv w _ _ (hI.inter (hD u).compl) inter_subset_left] using hw.2.2 (D u) (hD u)
  have fQ (n : Nat) : ∀ᵐ z ∂Q, z.1 (Ioc 0 (n:NNReal) ×ˢ I) ≠ ⊤ := by
    have m : MeasurableSet {z : St | z.1 (Ioc 0 (n:NNReal) ×ˢ I) = ⊤} :=
      ((Measure.measurable_coe (measurableSet_Ioc.prod hI)).comp measurable_fst) (measurableSet_singleton _)
    apply (ae_map_iff hF.aemeasurable m.compl).2
    filter_upwards [hFinite n] with w hw
    simpa only [F,eqv w _ I hI Subset.rfl] using hw
  filter_upwards [hQ,ae_all_iff.mpr fQ] with z hg hfin
  intro A hp hi he
  have fA (t : NNReal) : {a ∈ A | a.2 ∈ I ∧ a.1 ≤ t}.Finite := by
    obtain ⟨n,hn⟩ := exists_nat_ge t
    let U := Ioc 0 (n:NNReal) ×ˢ I
    have hU : MeasurableSet U := measurableSet_Ioc.prod hI
    have ff : (A ∩ U).Finite := by
      by_contra hf
      have e := atomicMeasureMeasurableCountEncardV10 A U hU
      rw [←he,Set.encard_eq_top hf,ENat.toENNReal_top] at e
      exact hfin n e
    exact ff.subset fun a ha => ⟨ha.1,⟨hp a ha.1,ha.2.2.trans hn⟩,ha.2.1⟩
  exact markedKillingGraphIdentifiesFirstInfiniteExcursionV9 I hI D hD hSep v hv z.1 A hp hi fA he
    z.2.1 z.2.2.1 hg.1 hg.2.1 hg.2.2

-- Prove2me | solution 1 for AgnGaussTomo.robust_iterative_seed_calibration
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-08T22:01:11.101941+00:00
-- url     : https://prove2.me/submissions/12e5bce1-e82d-441a-8b80-5397c6051187

import Mathlib
import Theorems.hex_e5.hex_de.Thm_BosonicResources_gaussian_overlap
import Definitions.hex_fa.hex_94.Def_AgnGaussTomo_IsGaussianPOVM
import Definitions.hex_93.hex_6a.Def_AgnGaussTomo_Succeeds
import Definitions.hex_86.hex_64.Def_BosonicLearn_sequentialLaw
import Definitions.hex_55.hex_1b.Def_BosonicResources_IsGaussianMeasurement
import Definitions.hex_bb.hex_51.Def_BosonicResources_IsPure
import Definitions.hex_78.hex_dd.Def_BosonicLearn_traceDist
import Definitions.hex_8e.hex_cb.Def_AgnGaussTomo_LL
import Definitions.hex_a1.hex_37.Def_AgnGaussTomo_opNorm
import Definitions.hex_14.hex_bc.Def_AgnGaussTomo_grouped
import Theorems.hex_4a.hex_3b.Thm_AgnGaussTomo_robust_seed_calibration_step
import Theorems.hex_be.hex_c0.Thm_AgnGaussTomo_gaussian_seed_uniform_realization

/-! The frozen-readout block law is reused from the published adaptive calibration proof.
Our index recursion below uses a general measurable update of a countable measurement table. -/

section
open MeasureTheory ProbabilityTheory BosonicLearn
open scoped ENNReal

namespace AgnGaussTomo.AdaptiveRounds

abbrev Hist (O : Type) (N : ℕ) := Fin N → O

def takeHist {O : Type} {L t : ℕ} (h : L ≤ t) (x : Hist O t) : Hist O L :=
  fun i => x (Fin.castLE h i)

def lastHist {O : Type} (L M : ℕ) (x : Hist O (L+M)) : Hist O M :=
  fun i => x (Fin.natAdd L i)

lemma measurable_take {O : Type} [MeasurableSpace O] {L t : ℕ} (h : L ≤ t) :
    Measurable (takeHist (O := O) h) :=
  measurable_pi_lambda _ fun _ => measurable_pi_apply _

lemma measurable_last {O : Type} [MeasurableSpace O] (L M : ℕ) :
    Measurable (lastHist (O := O) L M) :=
  measurable_pi_lambda _ fun _ => measurable_pi_apply _

def snocHist {O : Type} {t : ℕ} (p : Hist O t × O) : Hist O (t+1) :=
  Fin.snoc (α := fun _ => O) p.1 p.2

lemma measurable_snoc {O : Type} [MeasurableSpace O] (t : ℕ) : Measurable (snocHist (O := O) (t := t)) := by
  apply measurable_pi_lambda
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa [snocHist] using (measurable_snd : Measurable (Prod.snd : Hist O t × O → O))
  · simp only [snocHist,Fin.snoc_castSucc]
    exact ((measurable_pi_apply (X := fun _ : Fin t => O) j).comp measurable_fst)

private lemma take_snoc {O : Type} (L k : ℕ) (b : Hist O (L+k)) (o : O) :
    takeHist (Nat.le_add_right L (k+1)) (snocHist (b,o)) = takeHist (Nat.le_add_right L k) b := by
  funext i
  change Fin.snoc (α := fun _ => O) b o (Fin.castSucc (Fin.castLE (Nat.le_add_right L k) i)) = _
  exact Fin.snoc_castSucc (α := fun _ => O) o _ _

private lemma last_snoc {O : Type} (L k : ℕ) (b : Hist O (L+k)) (o : O) :
    lastHist L (k+1) (snocHist (b,o)) = snocHist (lastHist L k b, o) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change Fin.snoc (α := fun _ => O) b o (Fin.last (L+k)) = Fin.snoc (α := fun _ => O) _ _ (Fin.last k)
    simp
  · change Fin.snoc (α := fun _ => O) b o (Fin.castSucc (Fin.natAdd L j)) = Fin.snoc (α := fun _ => O) _ _ (Fin.castSucc j)
    simp only [Fin.snoc_castSucc]
    rfl

lemma seq_probability {O : Type} [MeasurableSpace O] {N : ℕ}
    (κ : (t : Fin N) → Kernel (Hist O t) O) (hκ : ∀ t, IsMarkovKernel (κ t))
    (t : ℕ) (ht : t ≤ N) : IsProbabilityMeasure (sequentialLaw κ t ht) := by
  induction t with
  | zero => dsimp [sequentialLaw]; infer_instance
  | succ t ih =>
    have := ih (Nat.le_of_succ_le ht)
    have := hκ ⟨t,ht⟩
    exact Measure.isProbabilityMeasure_map (measurable_snoc t).aemeasurable

private lemma snoc_pi {O : Type} [MeasurableSpace O] (P : Measure O) [IsProbabilityMeasure P]
    (k : ℕ) (f : Hist O (k+1) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ b, ∫⁻ o, f (snocHist (b,o)) ∂P ∂Measure.pi (fun _ : Fin k => P)) =
    ∫⁻ x, f x ∂Measure.pi (fun _ : Fin (k+1) => P) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => O) (Fin.last k)
  have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (k+1) => P) (Fin.last k)).symm
  have hm : ((P.prod (Measure.pi (fun _ : Fin k => P))).map e.symm) = _ := h.map_eq
  rw [← hm,lintegral_map hf e.symm.measurable]
  calc
    _ = ∫⁻ p, f (snocHist (p.2,p.1)) ∂(P.prod (Measure.pi fun _ : Fin k => P)) :=
      (lintegral_prod_symm' _ ((hf.comp (measurable_snoc k)).comp measurable_swap)).symm
    _ = _ := by
      apply lintegral_congr
      intro u
      simp [e,snocHist,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv]

/-- The law of a repeated final measurement is an iid statistical experiment conditional on its prefix. -/
theorem integral_repeated {O : Type} [MeasurableSpace O] {N : ℕ}
    (κ : (t : Fin N) → Kernel (Hist O t) O) (hκ : ∀ t, IsMarkovKernel (κ t))
    (L : ℕ) (hL : L ≤ N) (K : Kernel (Hist O L) O) [IsMarkovKernel K]
    (hpost : ∀ (t : Fin N) (h : L ≤ t) (x : Hist O t), κ t x = K (takeHist h x))
    (k : ℕ) (hk : L+k ≤ N) (f : Hist O L × Hist O k → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f (takeHist (Nat.le_add_right L k) x,lastHist L k x) ∂sequentialLaw κ (L+k) hk) =
    ∫⁻ h, (∫⁻ y, f (h,y) ∂Measure.pi (fun _ : Fin k => K h)) ∂sequentialLaw κ L hL := by
  induction k with
  | zero =>
    apply lintegral_congr
    intro h
    rw [Measure.pi_of_empty (fun _ : Fin 0 => K h) (lastHist L 0 h), lintegral_dirac']
    · rfl
    · exact hf.comp measurable_prodMk_left
  | succ k ih =>
    let g (p : Hist O L × Hist O k) := ∫⁻ o, f (p.1,snocHist (p.2,o)) ∂K p.1
    have hinner : Measurable (fun p : (Hist O L × Hist O k) × O => f (p.1.1, snocHist (p.1.2,p.2))) :=
      hf.comp ((measurable_fst.comp measurable_fst).prodMk ((measurable_snoc k).comp
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
    have hg : Measurable g := hinner.lintegral_kernel_prod_right' (κ := K.comap Prod.fst measurable_fst)
    have := seq_probability κ hκ (L+k) (by omega)
    have := hκ ⟨L+k,hk⟩
    have hb : Measurable (fun x : Hist O (L+(k+1)) => f (takeHist (Nat.le_add_right L (k+1)) x,lastHist L (k+1) x)) :=
      hf.comp ((measurable_take _).prodMk (measurable_last _ _))
    change (∫⁻ x, f _ ∂((sequentialLaw κ (L+k) _ ⊗ₘ κ ⟨L+k,hk⟩).map snocHist)) = _
    refine (lintegral_map hb (measurable_snoc (L+k))).trans ?_
    refine (Measure.lintegral_compProd (hb.comp (measurable_snoc (L+k)))).trans ?_
    simp only [Function.comp_apply, hpost ⟨L+k,hk⟩ (Nat.le_add_right L k)]
    refine Eq.trans (b := ∫⁻ x, g (takeHist (Nat.le_add_right L k) x,lastHist L k x) ∂sequentialLaw κ (L+k) (by omega)) ?_ ?_
    · apply lintegral_congr
      intro x
      apply lintegral_congr
      intro o
      rw [take_snoc L k x o,last_snoc L k x o]
    rw [ih (by omega) g hg]
    apply lintegral_congr
    intro h
    exact snoc_pi (K h) k (fun y => f (h,y)) (hf.comp measurable_prodMk_left)
end AgnGaussTomo.AdaptiveRounds
end

section
open MeasureTheory ProbabilityTheory BosonicLearn BosonicResources
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open scoped ENNReal

namespace AgnGaussTomo.AdaptiveRounds

/-- Retain the prefix of a scheme and repeat its last measurement using that prefix. -/
noncomputable def repeatReadout {O : Type} [MeasurableSpace O] {n L : ℕ}
    (R : AdaptiveScheme n (L+1) O) (M : ℕ) : AdaptiveScheme n (L+M) O where
  povm t x := if h : (t:ℕ) < L then R.povm ⟨t,Nat.lt_succ_of_lt h⟩ x
    else R.povm (Fin.last L) (takeHist (le_of_not_gt h) x)
  round ρ t := if h : (t:ℕ) < L then R.round ρ ⟨t,Nat.lt_succ_of_lt h⟩
    else (R.round ρ (Fin.last L)).comap (takeHist (le_of_not_gt h)) (measurable_take _)
  round_markov ρ t := by
    split
    · exact R.round_markov ρ _
    · have := R.round_markov ρ (Fin.last L)
      infer_instance
  round_born ρ hρ t x := by
    split
    · exact R.round_born ρ hρ _ _
    · simp only [Kernel.comap_apply]
      exact R.round_born ρ hρ _ _

private lemma prefix_eq {O : Type} [MeasurableSpace O] {n L : ℕ}
    (R : AdaptiveScheme n (L+1) O) (M : ℕ) (ρ : Matrix (Occupation (Fin n)) (Occupation (Fin n)) ℂ)
    (t : ℕ) (ht : t ≤ L) :
    sequentialLaw ((repeatReadout R M).round ρ) t (ht.trans (Nat.le_add_right L M)) =
    sequentialLaw (R.round ρ) t (ht.trans (Nat.le_succ L)) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    dsimp only [sequentialLaw]
    rw [ih (Nat.le_of_succ_le ht)]
    simp only [repeatReadout, dif_pos (show t<L by omega)]

theorem repeated_integral {O : Type} [MeasurableSpace O] {n L : ℕ}
    (R : AdaptiveScheme n (L+1) O) (M : ℕ) (ρ : Matrix (Occupation (Fin n)) (Occupation (Fin n)) ℂ)
    (f : Hist O L × Hist O M → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f (takeHist (Nat.le_add_right L M) x,lastHist L M x) ∂transcriptLaw (repeatReadout R M) ρ) =
    ∫⁻ h, (∫⁻ y, f (h,y) ∂Measure.pi (fun _ : Fin M => R.round ρ (Fin.last L) h))
      ∂sequentialLaw (R.round ρ) L (Nat.le_succ L) := by
  have := R.round_markov ρ (Fin.last L)
  rw [← prefix_eq R M ρ L le_rfl]
  apply integral_repeated ((repeatReadout R M).round ρ) ((repeatReadout R M).round_markov ρ)
    L (Nat.le_add_right L M) (R.round ρ (Fin.last L)) _ M le_rfl f hf
  intro t ht x
  simp only [repeatReadout,dif_neg (not_lt.mpr ht),Kernel.comap_apply]

end AgnGaussTomo.AdaptiveRounds
end

section
open MeasureTheory ProbabilityTheory BosonicLearn
open QAlgorithms.Papers.Independent.Dependency50.P33 (State IsDensity)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open scoped ENNReal
namespace AgnGaussTomo.AdaptiveRounds
noncomputable section

variable {O : Type} [MeasurableSpace O] [Inhabited O] {n : ℕ}
private abbrev Probe (n : ℕ) (O : Type) [MeasurableSpace O] := FockPOVM (Occupation (Fin n)) O
private abbrev FMat (n : ℕ) := Matrix (Occupation (Fin n)) (Occupation (Fin n)) ℂ

/-- A calibration prefix and its pending readout, selected from a fixed countable table. -/
private structure Stage (device : ℕ → Probe n O) (L : ℕ) where
  scheme : AdaptiveScheme n (L+1) O
  idx : Hist O L → ℕ
  meas : Measurable idx
  range_povm : ∀ t x, ∃ k, scheme.povm t x = device k
  last : ∀ x, scheme.povm (Fin.last L) x = device (idx x)

open Classical in
private def readKernel (device : ℕ → Probe n O) (ρ : FMat n) : Kernel ℕ O :=
  if IsDensity ρ then ⟨fun k => (device k).law ρ, measurable_of_countable _⟩
  else Kernel.const _ (Measure.dirac default)

private lemma read_markov (device : ℕ → Probe n O) (ρ : FMat n) : IsMarkovKernel (readKernel device ρ) := by
  classical
  by_cases hd : IsDensity ρ
  · refine ⟨fun k => ?_⟩; simpa [readKernel,hd] using (device k).law_prob ρ hd
  · simp only [readKernel,if_neg hd]; infer_instance

private def start (device : ℕ → Probe n O) : Stage device 0 where
  scheme := {
    povm := fun _ _ => device 0
    round := fun ρ _ => Kernel.const _ (readKernel device ρ 0)
    round_markov := fun ρ _ => by have := read_markov device ρ; infer_instance
    round_born := fun ρ hd _ _ => by simp [readKernel,hd] }
  idx := fun _ => 0
  meas := measurable_const
  range_povm := fun _ _ => ⟨0,rfl⟩
  last := fun _ => rfl

private def append {L : ℕ} (R : AdaptiveScheme n L O) (device : ℕ → Probe n O)
    (idx : Hist O L → ℕ) (hm : Measurable idx) : AdaptiveScheme n (L+1) O where
  povm t x := if h : (t:ℕ)<L then R.povm ⟨t,h⟩ x else device (idx (takeHist (le_of_not_gt h) x))
  round ρ t := if h : (t:ℕ)<L then R.round ρ ⟨t,h⟩
    else (readKernel device ρ).comap (idx ∘ takeHist (le_of_not_gt h)) (hm.comp (measurable_take _))
  round_markov ρ t := by split; exact R.round_markov _ _; have := read_markov device ρ; infer_instance
  round_born ρ hd t x := by
    split
    · exact R.round_born _ hd _ _
    · simp [readKernel,hd]

private lemma prefix_append {L : ℕ} (R : AdaptiveScheme n L O) (device : ℕ → Probe n O)
    (idx : Hist O L → ℕ) (hm : Measurable idx) (ρ : FMat n) (t : ℕ) (ht : t ≤ L) :
    sequentialLaw ((append R device idx hm).round ρ) t (ht.trans (Nat.le_succ L)) =
      sequentialLaw (R.round ρ) t ht := by
  induction t with
  | zero => rfl
  | succ t ih =>
    dsimp only [sequentialLaw]; rw [ih (Nat.le_of_succ_le ht)]; simp only [append,dif_pos (show t<L by omega)]

private def cut (L B : ℕ) (x : Hist O (L+B)) := (takeHist (Nat.le_add_right L B) x,lastHist L B x)
private lemma mcut (L B : ℕ) : Measurable (cut (O:=O) L B) := (measurable_take _).prodMk (measurable_last _ _)

private def updated {L B : ℕ} {device : ℕ → Probe n O} (s : Stage device L)
    (next : ℕ × Hist O B → ℕ) (p : Hist O L × Hist O B) := next (s.idx p.1,p.2)
private lemma mupdated {L B : ℕ} {device : ℕ → Probe n O} (s : Stage device L)
    (next : ℕ × Hist O B → ℕ) (hm : Measurable next) : Measurable (updated s next) :=
  hm.comp ((s.meas.comp measurable_fst).prodMk measurable_snd)

private def step {L B : ℕ} {device : ℕ → Probe n O} (s : Stage device L) (next : ℕ × Hist O B → ℕ)
    (hm : Measurable next) : Stage device (L+B) where
  scheme := append (repeatReadout s.scheme B) device (updated s next ∘ cut L B)
    ((mupdated s next hm).comp (mcut L B))
  idx := updated s next ∘ cut L B
  meas := (mupdated s next hm).comp (mcut L B)
  range_povm := by
    intro t x; dsimp [append]; split
    · dsimp [repeatReadout]; split <;> exact s.range_povm _ _
    · exact ⟨_,rfl⟩
  last := by
    intro x; dsimp [append]; simp only [Fin.val_last,lt_self_iff_false,dif_neg,not_false_eq_true]; rfl

private def stages {B : ℕ} (device : ℕ → Probe n O) (next : ℕ × Hist O B → ℕ) (hm : Measurable next) :
    (j : ℕ) → Stage device (B*j)
  | 0 => start device
  | j+1 => step (stages device next hm j) next hm

private theorem step_probability {L B : ℕ} {device : ℕ → Probe n O} (s : Stage device L)
    (next : ℕ × Hist O B → ℕ) (hm : Measurable next) (ρ : State (Occupation (Fin n)))
    (a b : Set ℕ) (p q : ℝ≥0∞)
    (hprev : p ≤ (sequentialLaw (s.scheme.round ρ.coefficients) L (Nat.le_succ _)) (s.idx ⁻¹' a))
    (hstep : ∀ k ∈ a, q ≤ (Measure.pi fun _ : Fin B => (device k).law ρ.coefficients) {x | next (k,x) ∈ b}) :
    q*p ≤ (sequentialLaw ((step s next hm).scheme.round ρ.coefficients) (L+B) (Nat.le_succ _))
      ((step s next hm).idx ⁻¹' b) := by
  let π := sequentialLaw (s.scheme.round ρ.coefficients) L (Nat.le_succ L)
  let A := updated s next ⁻¹' b
  have mA : MeasurableSet A := mupdated s next hm (Set.to_countable b).measurableSet
  let f := A.indicator (fun _ => (1:ℝ≥0∞))
  have mf : Measurable f := measurable_const.indicator mA
  have prob (h : Hist O L) (hh : h ∈ s.idx ⁻¹' a) :
      q ≤ ∫⁻ y, f (h,y) ∂Measure.pi (fun _ : Fin B => s.scheme.round ρ.coefficients (Fin.last L) h) := by
    have hl := s.scheme.round_born ρ.coefficients ρ.density (Fin.last L) h
    rw [s.last] at hl
    have hi (y : Hist O B) : f (h,y) = (Prod.mk h ⁻¹' A).indicator (fun _ => (1:ℝ≥0∞)) y := by
      by_cases hy : (h,y) ∈ A <;> simp [f,Set.indicator,hy]
    simp_rw [hi]; rw [lintegral_indicator_const (measurable_prodMk_left mA),one_mul,hl]
    exact hstep (s.idx h) hh
  have heqLaw : sequentialLaw ((step s next hm).scheme.round ρ.coefficients) (L+B) (Nat.le_succ _) =
      transcriptLaw (repeatReadout s.scheme B) ρ.coefficients :=
    prefix_append (repeatReadout s.scheme B) device (updated s next ∘ cut L B) ((mupdated s next hm).comp (mcut L B)) ρ.coefficients (L+B) le_rfl
  have he : (step s next hm).idx ⁻¹' b = cut L B ⁻¹' A := rfl
  rw [heqLaw,he,← lintegral_indicator_one (mcut L B mA)]
  have he' : (cut L B ⁻¹' A).indicator (1 : Hist O (L+B) → ℝ≥0∞) = fun x => f (cut L B x) := by
    funext x; by_cases hx : cut L B x ∈ A <;> simp [f,Set.indicator,hx]
  rw [he']
  change q*p ≤ ∫⁻ x, f (takeHist _ x,lastHist L B x) ∂transcriptLaw (repeatReadout s.scheme B) ρ.coefficients
  rw [repeated_integral s.scheme B ρ.coefficients f mf]
  have ma := s.meas (Set.to_countable a).measurableSet
  calc q*p ≤ q*π (s.idx ⁻¹' a) := mul_le_mul_right hprev _
       _ = ∫⁻ h, (s.idx ⁻¹' a).indicator (fun _ => q) h ∂π := (lintegral_indicator_const ma _).symm
       _ ≤ _ := lintegral_mono fun h => by
         by_cases hh : h ∈ s.idx ⁻¹' a
         · simpa [hh] using prob h hh
         · simp [Set.indicator_of_notMem hh]

private theorem iterate_probability {B : ℕ} (device : ℕ → Probe n O) (next : ℕ × Hist O B → ℕ)
    (hm : Measurable next) (ρ : State (Occupation (Fin n))) (good : ℕ → Set ℕ) (q : ℝ≥0∞)
    (h0 : 0 ∈ good 0)
    (hstep : ∀ j k, k ∈ good j → q ≤ (Measure.pi fun _ : Fin B => (device k).law ρ.coefficients)
       {x | next (k,x) ∈ good (j+1)}) (j : ℕ) :
    let s := stages device next hm j
    q^j ≤ (sequentialLaw (s.scheme.round ρ.coefficients) (B*j) (Nat.le_succ _)) (s.idx ⁻¹' good j) := by
  induction j with
  | zero =>
    let s := stages device next hm 0
    change q^0 ≤ (sequentialLaw (s.scheme.round ρ.coefficients) 0 (Nat.le_succ _)) (s.idx ⁻¹' good 0)
    have h : s.idx ⁻¹' good 0 = Set.univ := Set.eq_univ_of_forall (fun _ => h0)
    have := seq_probability (s.scheme.round ρ.coefficients) (s.scheme.round_markov _) 0 (Nat.le_succ _)
    rw [h,measure_univ,pow_zero]
  | succ j ih =>
    change q^(j+1) ≤ (sequentialLaw ((step (stages device next hm j) next hm).scheme.round ρ.coefficients) (B*j+B) (Nat.le_succ _)) ((step (stages device next hm j) next hm).idx ⁻¹' good (j+1))
    rw [pow_succ']
    exact step_probability (stages device next hm j) next hm ρ
      (good j) (good (j+1)) (q^j) q ih (hstep j)

end
end AgnGaussTomo.AdaptiveRounds
end

section
open Real
namespace AgnGaussTomo.AdaptiveRounds
private noncomputable def ratio (κ : ℝ) (j : ℕ) : ℝ := max 2 (exp (exp (LL κ)/(2:ℝ)^j))
private noncomputable def rounds (κ : ℝ) : ℕ := ⌈2*(LL κ+1)⌉₊

private lemma ratio_initial {κ : ℝ} (hκ : 1 ≤ κ) : κ ≤ ratio κ 0 := by
  have hκ' : 0 < κ := by linarith
  have hlog : log κ ≤ exp (LL κ) := by
    by_cases h : log κ = 0
    · rw [h]; exact (exp_pos _).le
    · rw [← exp_log (lt_of_le_of_ne (log_nonneg hκ) (Ne.symm h))]
      exact exp_le_exp.mpr (le_max_right _ _)
  exact (show κ ≤ exp (exp (LL κ)) by calc κ = exp (log κ) := (exp_log hκ').symm
                                          _ ≤ _ := exp_le_exp.mpr hlog).trans (by simp [ratio])

private lemma ratio_step (κ : ℝ) (j : ℕ) : sqrt (ratio κ j) ≤ ratio κ (j+1) := by
  let a := exp (exp (LL κ) / (2:ℝ)^j)
  let b := exp (exp (LL κ) / (2:ℝ)^(j+1))
  have hb : 0 < b := exp_pos _
  have hsq : b^2=a := by dsimp [a,b]; rw [pow_two,← exp_add]; congr 1; rw [pow_succ]; field_simp; ring
  change sqrt (max 2 a) ≤ max 2 b
  apply (sqrt_le_left (by positivity)).mpr
  apply max_le
  · have h := le_max_left (2:ℝ) b; nlinarith [sq_nonneg (max 2 b-2)]
  · rw [← hsq]; exact (sq_le_sq₀ hb.le (by positivity)).mpr (le_max_right _ _)

private lemma ratio_final (κ : ℝ) : ratio κ (rounds κ) = 2 ∧ (rounds κ : ℝ) ≤ 5*LL κ := by
  let K := rounds κ
  let L := LL κ
  have hL : 1 ≤ L := le_max_left _ _
  have hK : 2*(L+1) ≤ K := Nat.le_ceil _
  have hK' : (K:ℝ) < 2*(L+1)+1 := Nat.ceil_lt_add_one (by dsimp [L]; linarith : 0≤2*(L+1))
  have lelog : (1/2:ℝ) ≤ log 2 := by linarith [log_two_gt_d9]
  have H : L+log 2 ≤ (K:ℝ)*log 2 := by
    nlinarith only [mul_le_mul_of_nonneg_left lelog (show 0 ≤ (K:ℝ) by positivity),hK,log_two_lt_d9]
  have h2k := exp_le_exp.mpr H
  rw [exp_add, exp_log (by norm_num : (0:ℝ)<2), ← Real.log_pow, exp_log (by positivity)] at h2k
  constructor
  · dsimp only [ratio]; apply max_eq_left
    rw [← exp_log (by norm_num : (0:ℝ)<2)]
    apply exp_le_exp.mpr
    change exp L / (Real.exp (log 2))^K ≤ log 2
    rw [exp_log (by norm_num : (0:ℝ)<2)]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [h2k, mul_le_mul_of_nonneg_right lelog (show 0≤(2:ℝ)^K by positivity)]
  · change (K:ℝ) ≤ 5*L; linarith

private lemma power_confidence (K : ℕ) (δ : ℝ) (hδ : 0 < δ) (hδ' : δ < 1) :
    let d := δ / ((K:ℝ)+1)
    ENNReal.ofReal (1-δ) ≤ (ENNReal.ofReal (1-d))^K := by
  intro d
  have hd : 0 ≤ d := div_nonneg hδ.le (by positivity)
  have hd' : d ≤ 1 := by apply (div_le_iff₀ (by positivity : 0 < (K:ℝ)+1)).mpr; linarith
  rw [← ENNReal.ofReal_pow (sub_nonneg.mpr hd')]
  apply ENNReal.ofReal_le_ofReal
  have Hb : ∀ k : ℕ, 1-(k:ℝ)*d ≤ (1-d)^k := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      have h := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hd')
      rw [pow_succ,Nat.cast_succ]; nlinarith [mul_nonneg (show 0 ≤ (k:ℝ) by positivity) (sq_nonneg d)]
  refine le_trans ?_ (Hb K)
  have h : d*((K:ℝ)+1) = δ := div_mul_cancel₀ δ (by positivity)
  linarith only [h,hd,show d*((K:ℝ)+1)=(K:ℝ)*d+d by ring]

end AgnGaussTomo.AdaptiveRounds
end

section
open Matrix MeasureTheory ProbabilityTheory BosonicLearn BosonicResources
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open scoped ENNReal Matrix MatrixOrder
namespace AgnGaussTomo.AdaptiveRounds
noncomputable section

/-- Confidence-controlled robust iterative unsqueezing. The pending final probe has
covariance at most twice the reference covariance, and its record selects a countable physical readout. -/
theorem _root_.solution
    (n : ℕ) (hn : 1 ≤ n) (κ δ : ℝ) (hκ : 1 ≤ κ) (hδ : 0 < δ) (hδ' : δ < 1) :
    ∃ (K B : ℕ) (Sch : AdaptiveScheme n (B*K+1) ((Fin n ⊕ Fin n → ℝ) × ℝ))
      (idx : (Fin (B*K) → (Fin n ⊕ Fin n → ℝ) × ℝ) → ℕ)
      (seed : ℕ → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
      (P : ℕ → FockPOVM (Occupation (Fin n)) (EuclideanSpace ℝ (Fin n ⊕ Fin n))),
      (K:ℝ) ≤ 5*LL κ ∧
      (B:ℝ) ≤ 32768*((n+n:ℕ):ℝ)^2*Real.log (Real.exp 1+(n+n:ℕ)+((K:ℝ)+1)/δ+20000)*20000^2 ∧
      AgnGaussTomo.IsGaussianScheme Sch ∧ Measurable idx ∧
      (∀ k, IsGaussianMeasurement (P k) (seed k)) ∧
      (∀ (σ : State (Occupation (Fin n))) x, ((Sch.povm (Fin.last (B*K)) x).law σ.coefficients).map
        (fun y => WithLp.toLp 2 y.1) = (P (idx x)).law σ.coefficients) ∧
      ∀ (ρ π : State (Occupation (Fin n))) (m : Fin n ⊕ Fin n → ℝ)
        (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ), IsGaussianState π m S →
        (κ • S - (1/2:ℝ) • 1).PosSemidef → traceDist ρ.coefficients π.coefficients ≤ ENNReal.ofReal (1/20000) →
        ENNReal.ofReal (1-δ) ≤ (sequentialLaw (Sch.round ρ.coefficients) (B*K) (Nat.le_succ _))
          {x | ((2:ℝ) • S - seed (idx x)).PosSemidef} := by
  classical
  let K := rounds κ
  let d := δ / ((K:ℝ)+1)
  have hd : 0 < d := div_pos hδ (by positivity)
  have hd1 : d < 1 := by apply (div_lt_iff₀ (by positivity : 0 < (K:ℝ)+1)).mpr; linarith
  obtain ⟨B,w,next,cost,mnext,w0,hw,hs⟩ := robust_seed_calibration_step n hn d hd hd1
  have sensors (k : ℕ) : ∃ (P : FockPOVM (Occupation (Fin n)) (EuclideanSpace ℝ (Fin n ⊕ Fin n)))
        (Q : FockPOVM (Occupation (Fin n)) ((Fin n ⊕ Fin n → ℝ) × ℝ)),
        IsGaussianMeasurement P (w k) ∧ AgnGaussTomo.IsGaussianPOVM Q ∧ ∀ σ : State (Occupation (Fin n)),
           (Q.law σ.coefficients).map (fun y => WithLp.toLp 2 y.1) = P.law σ.coefficients := by
    obtain ⟨τ,hg,hp⟩ := hw k; exact AgnGaussTomo.gaussian_seed_uniform_realization τ _ hg hp
  choose P Q hP hQ qlaw using sensors
  let read (p : (Fin n ⊕ Fin n → ℝ) × ℝ) : EuclideanSpace ℝ (Fin n ⊕ Fin n) := WithLp.toLp 2 p.1
  have mread : Measurable read := (PiLp.continuous_toLp 2 _).measurable.comp measurable_fst
  let batch (x : Fin B → (Fin n ⊕ Fin n → ℝ) × ℝ) := fun j => read (x j)
  have mbatch : Measurable batch := measurable_pi_lambda _ fun j => mread.comp (measurable_pi_apply j)
  let chooseIdx (p : ℕ × (Fin B → (Fin n ⊕ Fin n → ℝ) × ℝ)) := next (w p.1,batch p.2)
  let wf : ℕ → (Fin n ⊕ Fin n → Fin n ⊕ Fin n → ℝ) := w
  have mw : Measurable wf := measurable_of_countable wf
  have mIdx : Measurable chooseIdx := mnext.comp ((mw.comp measurable_fst).prodMk (mbatch.comp measurable_snd))
  let s := stages Q chooseIdx mIdx K
  refine ⟨K,B,s.scheme,s.idx,w,P,(ratio_final κ).2,?_,?_,s.meas,hP,?_,?_⟩
  · have he : 1/d = ((K:ℝ)+1)/δ := by dsimp only [d]; field_simp
    simpa only [he] using cost
  · intro t x; obtain ⟨k,h⟩ := s.range_povm t x; rw [h]; exact hQ k
  · intro σ x; rw [s.last]; exact qlaw _ _
  intro ρ π m S hπ hinit hcl
  have hS := (gaussian_overlap _ _ _ _ _ _ hπ hπ).1.posSemidef
  let good (j : ℕ) : Set ℕ := {k | (ratio κ j • S - w k).PosSemidef}
  have h0 : 0 ∈ good 0 := by
    change (ratio κ 0 • S - w 0).PosSemidef
    rw [w0]
    convert hinit.add (hS.smul (sub_nonneg.mpr (ratio_initial hκ))) using 1
    module
  have good_step (j k : ℕ) (hk : k ∈ good j) :
      ENNReal.ofReal (1-d) ≤ (Measure.pi fun _ : Fin B => (Q k).law ρ.coefficients) {x | chooseIdx (k,x) ∈ good (j+1)} := by
    let r := ratio κ j
    let sb : Set (Fin B → EuclideanSpace ℝ (Fin n ⊕ Fin n)) := {y | (Real.sqrt r • S-w (next (w k,y))).PosSemidef}
    have msb : MeasurableSet sb := by
      let ids := {t : ℕ | (Real.sqrt r • S-w t).PosSemidef}
      exact (mnext.comp (measurable_const.prodMk measurable_id)) (Set.to_countable ids).measurableSet
    have hh := hs (w k) (P k) ρ π m S r (hP k) hπ hcl (le_max_left _ _) hk
    change ENNReal.ofReal (1-d) ≤ (Measure.pi fun _ : Fin B => (P k).law ρ.coefficients) sb at hh
    let _ : IsProbabilityMeasure ((Q k).law ρ.coefficients) := (Q k).law_prob _ ρ.density
    have push : (Measure.pi fun _ : Fin B => (Q k).law ρ.coefficients).map batch =
        Measure.pi (fun _ : Fin B => (P k).law ρ.coefficients) := by
      rw [Measure.pi_map_pi (f:=fun _ : Fin B => read) (fun _ => mread.aemeasurable)]
      simp only [read,qlaw]
    rw [← push,Measure.map_apply mbatch msb] at hh
    apply hh.trans (measure_mono ?_)
    intro x hx
    change (Real.sqrt r • S-w (chooseIdx (k,x))).PosSemidef at hx
    change (ratio κ (j+1) • S-w (chooseIdx (k,x))).PosSemidef
    convert hx.add (hS.smul (sub_nonneg.mpr (ratio_step κ j))) using 1
    dsimp only [r]; module
  have done := iterate_probability Q chooseIdx mIdx ρ good (ENNReal.ofReal (1-d)) h0 good_step K
  have prob := (power_confidence K δ hδ hδ').trans done
  change ENNReal.ofReal (1-δ) ≤ (sequentialLaw (s.scheme.round ρ.coefficients) (B*K) (Nat.le_succ _))
    {x | (ratio κ K • S-w (s.idx x)).PosSemidef} at prob
  have last_ratio : ratio κ K = 2 := (ratio_final κ).1
  simpa only [last_ratio] using prob

end
end AgnGaussTomo.AdaptiveRounds
end

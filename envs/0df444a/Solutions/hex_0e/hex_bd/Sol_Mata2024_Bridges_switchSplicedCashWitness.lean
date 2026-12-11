-- Prove2me | solution 1 for Mata2024.Bridges.switchSplicedCashWitness
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T21:41:29.514021+00:00
-- url     : https://prove2.me/submissions/3ea8502b-a14e-46d3-bf0f-1a09a967d187

import Theorems.hex_26.hex_91.Thm_Mata2024_Bridges_finiteStateIntegralPartition
import Theorems.hex_60.hex_1a.Thm_Mata2024_Bridges_switchPrepareFirstLegForSplice
import Theorems.hex_44.hex_e5.Thm_Mata2024_Bridges_switchPrepareTailForSplice
import Theorems.hex_a4.hex_82.Thm_Mata2024_Bridges_switchSpliceFamilies
import Theorems.hex_ce.hex_4a.Thm_Mata2024_Bridges_switchRestartMeasures
import Theorems.hex_4a.hex_15.Thm_Mata2024_Bridges_switchBranchSplicedCashMean
import Theorems.hex_86.hex_23.Thm_Mata2024_Bridges_switchFirstLegCashTransfer
import Theorems.hex_db.hex_93.Thm_Mata2024_Bridges_measurableCountablePolicyCash
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4500000

theorem solution {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : IsMAP S)
    (i : E) (x : ℝ) (ρ : Policy Ω) (hρ : Admissible (S.single i) (S.q i+exitRate S i) x ρ)
    (z : E→ℕ→ℝ) (η : E→ℕ→Policy Ω) (hη : ∀ j n,switchAdmissible S j (z j n) (η j n))
    (K : E→ℝ→ℕ) (hmK : ∀ j, Measurable (K j)) (hK : ∀ j y,y ≤ z j (K j y)) :
    let Tlaw := (expMeasure (exitRate S i)).map Real.toNNReal
    let Dlaw := (S.Psingle i).map (fun ω t => (S.single i).X t ω)
    let μ (j : E) := (ENNReal.ofReal (S.rate i j / exitRate S i) • Tlaw).prod (Dlaw.prod (S.jumpLaw i j))
    let J := Finset.univ.filter (fun j => j ≠ i)
    let w (a : ℝ≥0×(ℝ≥0→ℝ)×ℝ) := ENNReal.ofReal (Real.exp (-S.q i*(a.1:ℝ)))
    ∃ (π : Policy Ω) (B R : ℝ≥0×(ℝ≥0→ℝ)→ℝ), Measurable B ∧ Measurable R ∧
      IsPolicy (P:=S.Pmap i) (F:=S.Fmap i) π ∧ (∀ᵐ ω ∂S.Pmap i, ∀ t,0 ≤ switchReserve S x π t ω) ∧
      (∀ᵐ ω ∂S.Psingle i, ∀ t, R (t,fun s => (S.single i).X s ω) = ρ.R t ω) ∧
      (∀ᵐ ω ∂S.Psingle i, ∀ T > (0:ℝ≥0),
       B (T,fun t => (S.single i).X t ω) =
         x+(S.single i).X T ω-leftLim (fun s : ℝ => ρ.L s.toNNReal ω) (T:ℝ)+
         leftLim (fun s : ℝ => ρ.R s.toNNReal ω) (T:ℝ)) ∧
      let y (a : ℝ≥0×(ℝ≥0→ℝ)×ℝ) := B (a.1,a.2.1)+a.2.2
      let F (j : E) (a : ℝ≥0×(ℝ≥0→ℝ)×ℝ) : Policy Ω :=
        ⟨(η j (K j (y a))).L,fun t ω => (η j (K j (y a))).R t ω+(z j (K j (y a))-y a)⟩
      switchNPV S i π.L = dividendNPV (S.Psingle i) (S.q i+exitRate S i) ρ +
        ∑ j ∈ J,∫⁻ a,w a*switchNPV S j (F j a).L ∂μ j ∧
      switchNPV S i π.R = injectionNPV (S.Psingle i) (S.q i+exitRate S i) ρ +
        ∑ j ∈ J,∫⁻ a,w a*switchNPV S j (F j a).R ∂μ j := by
  dsimp only
  let C := ℝ≥0×(ℝ≥0→ℝ)×ℝ
  let A := {a : ℕ×E×E // a.2.1 ≠ a.2.2}
  let U := (ℕ→E×ℝ≥0)×(((ℕ×E)→(ℝ≥0→ℝ))×(A→ℝ))
  let Ξ (n : ℕ) (ω : Ω) : U :=
    (fun k => (S.state (n+k+1) ω,S.hold (n+k) ω),
      fun a => S.driver (a.1+n,a.2) ω,fun a => S.mark (a.val.1+n,a.val.2.1,a.val.2.2) ω)
  let Tlaw := (expMeasure (exitRate S i)).map Real.toNNReal
  let Dlaw := (S.Psingle i).map (fun ω t => (S.single i).X t ω)
  let μ (j : E) := (ENNReal.ofReal (S.rate i j / exitRate S i) • Tlaw).prod (Dlaw.prod (S.jumpLaw i j))
  let H (j : E) (ω : Ω) : C := (S.hold 0 ω,S.driver (0,i) ω,S.mark (0,i,j) ω)
  let J := Finset.univ.filter (fun j => j ≠ i)
  let w (a : C) := ENNReal.ofReal (Real.exp (-S.q i*(a.1:ℝ)))
  have hmW : Measurable w := ENNReal.measurable_ofReal.comp
    (Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_coe_nnreal_real.comp measurable_fst)))
  obtain ⟨L,R,B,O,P,hmL,hmR,hmB,hmO,hmP,hOP,hRead,hB,hFirst,hHead,hY⟩ :=
    Mata2024.Bridges.switchPrepareFirstLegForSplice S hS i x ρ hρ
  obtain ⟨V,g,h,L',R',hmV,hmG,hmH,hmL',hmR',hL',hR',hVis,hShift,hRead',hTail⟩ :=
    Mata2024.Bridges.switchPrepareTailForSplice S hS i z η hη
  obtain ⟨hmΞ,hmH',hLaw⟩ := Mata2024.Bridges.switchRestartMeasures S hS i
  obtain ⟨π,hπ,hRes,hBefore,hAfter⟩ :=
    Mata2024.Bridges.switchSpliceFamilies S hS i x V hmV (Ξ 1) (hmΞ 1) hShift L R O P hmO hmP hOP hFirst
      g h hmG hmH L' R' K hmK z (fun _ => measurable_of_countable _) hK hTail hL' hR' hHead
  refine ⟨π,B,R,hmB,hmR,hπ,hRes,hRead.mono (fun _ hw t => (hw t).2),hB,?_⟩
  let y (a : C) := B (a.1,a.2.1)+a.2.2
  let F (j : E) (a : C) : Policy Ω :=
    ⟨(η j (K j (y a))).L,fun t ω => (η j (K j (y a))).R t ω+(z j (K j (y a))-y a)⟩
  have hmY : Measurable y := (hmB.comp (measurable_fst.prodMk
    (measurable_fst.comp measurable_snd))).add (measurable_snd.comp measurable_snd)
  let C_L (j : E) (a : ℝ≥0×(C×U)) := L' j (K j (y a.2.1)) (a.1,a.2.2)
  let C_R (j : E) (a : ℝ≥0×(C×U)) := R' j (K j (y a.2.1)) (a.1,a.2.2)+
    (z j (K j (y a.2.1))-y a.2.1)
  have hc (j : E) : Measurable (fun a : ℝ≥0×(C×U) => K j (y a.2.1)) :=
    (hmK j).comp (hmY.comp (measurable_fst.comp measurable_snd))
  have hmCL (j : E) : Measurable (C_L j) := by
    have H : Measurable (fun u : ℕ×(ℝ≥0×U) => L' j u.1 u.2) :=
      measurable_from_prod_countable_right (hmL' j)
    exact H.comp ((hc j).prodMk (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  have hmCR (j : E) : Measurable (C_R j) := by
    have H : Measurable (fun u : ℕ×(ℝ≥0×U) => R' j u.1 u.2) :=
      measurable_from_prod_countable_right (hmR' j)
    exact (H.comp ((hc j).prodMk (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))).add
      (((measurable_of_countable (z j)).comp (hc j)).sub (hmY.comp (measurable_fst.comp measurable_snd)))
  let PM := S.Pmap i
  let T (j : E) : Set Ω := {ω | S.state 1 ω = j}
  let cash (A : ℝ≥0→Ω→ℝ) (ω : Ω) := ∫⁻ t, ENNReal.ofReal (discount S t.toNNReal ω)
    ∂pathMeasure (fun u => A u ω)
  let pre (A : ℝ≥0→Ω→ℝ) (ω : Ω) := ∫⁻ t in Ico (0:ℝ) (S.hold 0 ω:ℝ),
    ENNReal.ofReal (Real.exp (-S.q i*t)) ∂pathMeasure (fun u => A u ω)
  have hSets (j : E) : MeasurableSet (T j) :=
    (hS.2.1 {j}).preimage (hS.2.2.2.1 1).1
  have hZero : PM (T i) = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hS.2.2.2.2.2.2.1 i] with ω ho h
    exact (ho.2.1 0).2 (h.trans ho.1.symm)
  have hPart (f : Ω→ℝ≥0∞) : (∫⁻ ω,f ω ∂PM) = ∑ j ∈ J,∫⁻ ω in T j,f ω ∂PM := by
    rw [Mata2024.Bridges.finiteStateIntegralPartition PM (S.state 1) hSets f]
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro j _ hj
    have H : j = i := by
      by_contra hn
      exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩)
    subst j
    rw [Measure.restrict_eq_zero.mpr hZero,lintegral_zero_measure]
  have hBranch (j : E) (hj : i ≠ j) (A : ℝ≥0→Ω→ℝ) (G : ℝ≥0×(C×U)→ℝ) (hmC : Measurable G)
      (hA : ∀ᵐ ω ∂PM, Monotone (fun t => A t ω) ∧ 0 ≤ A 0 ω ∧
        ∀ t, ContinuousWithinAt (fun s => A s ω) (Ici t) t)
      (hC : ∀ᵐ ω ∂PM, S.state 1 ω = j → ∀ t,
        G (t,H j ω,Ξ 1 ω) = A (S.hold 0 ω+t) ω-leftLim (fun a : ℝ => A a.toNNReal ω) (S.hold 0 ω:ℝ))
      (D : C→ℝ≥0→Ω→ℝ)
      (hD : ∀ a, ∀ᵐ ω ∂S.Pmap j, (∀ t, G (t,a,Ξ 0 ω) = D a t ω) ∧
        (Monotone (fun t => D a t ω) ∧ 0 ≤ D a 0 ω ∧
          ∀ t, ContinuousWithinAt (fun s => D a s ω) (Ici t) t)) :
      (∫⁻ ω in T j,cash A ω ∂PM) =
        (∫⁻ ω in T j,pre A ω ∂PM)+∫⁻ a,w a*switchNPV S j (D a) ∂μ j := by
    letI : IsProbabilityMeasure (S.Psingle i) := (hS.2.2.1 i).1
    letI : IsProbabilityMeasure (S.jumpLaw i j) := ((hS.2.2.1 i).2.2.2.2 j hj).2
    letI : IsProbabilityMeasure (expMeasure (exitRate S i)) := isProbabilityMeasure_expMeasure
      (hS.2.2.1 i).2.2.2.1
    letI : IsProbabilityMeasure Tlaw := Measure.isProbabilityMeasure_map measurable_real_toNNReal.aemeasurable
    have hX : Measurable (fun ω t => (S.single i).X t ω) := measurable_pi_lambda _ (fun t =>
      ((S.single i).adapted t).mono ((S.Fsingle i).le t) le_rfl)
    letI : IsProbabilityMeasure Dlaw := Measure.isProbabilityMeasure_map hX.aemeasurable
    letI : IsFiniteMeasure (ENNReal.ofReal (S.rate i j/exitRate S i) • Tlaw) :=
      Measure.smul_finite Tlaw ENNReal.ofReal_ne_top
    letI : IsFiniteMeasure (μ j) := MeasureTheory.Measure.prod.instIsFiniteMeasure _ _
    exact (Mata2024.Bridges.switchBranchSplicedCashMean S hS i j
      (fun ω => (H j ω,Ξ 1 ω)) ((hmH' j).prodMk (hmΞ 1)) (Ξ 0) (hmΞ 0) (μ j)
      (hLaw j hj) (fun u => (V j u).2) (measurable_snd.comp (hmV j))
      ((hShift j).mono (fun ω hw h t => congrArg Prod.snd (hw h t)))
      ((hVis j).mono (fun _ hw t => congrArg Prod.snd (hw t))) A G hmC hA hC D hD w hmW
      (ae_of_all _ (fun _ _ => rfl))).2
  have hCl (j : E) (hj : i ≠ j) := hBranch j hj π.L (C_L j) (hmCL j)
    (hπ.2.2.mono (fun _ ho => ⟨ho.1,ho.2.2.1,ho.2.2.2.2.1⟩))
    (by filter_upwards [hY,hAfter] with ω hy ha e t; simpa [C_L,y,H,← e,← hy] using (ha t).1)
    (fun a => (F j a).L) (fun a => by
      filter_upwards [hRead' j,(hη j (K j (y a))).1.2.2] with ω ho hp
      exact ⟨fun t => (ho _ t).1,⟨hp.1,hp.2.2.1,hp.2.2.2.2.1⟩⟩)
  have hCr (j : E) (hj : i ≠ j) := hBranch j hj π.R (C_R j) (hmCR j)
    (hπ.2.2.mono (fun _ ho => ⟨ho.2.1,ho.2.2.2.1,ho.2.2.2.2.2⟩))
    (by filter_upwards [hY,hAfter] with ω hy ha e t; simpa [C_R,y,H,← e,← hy] using (ha t).2)
    (fun a => (F j a).R) (fun a => by
      have hf := (Mata2024.Bridges.measurableCountablePolicyCash S hS j (z j) (η j) (hη j) y hmY
        (fun a => K j (y a)) ((hmK j).comp hmY) (fun _ => hK j _)).1 a
      filter_upwards [hRead' j,hf.1.2.2] with ω ho hp
      exact ⟨fun t => congrArg (·+(z j (K j (y a))-y a)) (ho _ t).2,⟨hp.2.1,hp.2.2.2.1,hp.2.2.2.2.2⟩⟩)
  have eL := Mata2024.Bridges.switchFirstLegCashTransfer S hS i π.L ρ.L L hmL
    (by filter_upwards [hπ.2.2,hBefore] with ω ho hp; exact ⟨ho.1,ho.2.2.1,ho.2.2.2.2.1,fun t ht => (hp t ht).1⟩)
    (by filter_upwards [hρ.1.2.2,hRead] with ω ho hp; exact ⟨ho.1,ho.2.2.1,ho.2.2.2.2.1,fun t => (hp t).1.symm⟩)
  have eR := Mata2024.Bridges.switchFirstLegCashTransfer S hS i π.R ρ.R R hmR
    (by filter_upwards [hπ.2.2,hBefore] with ω ho hp; exact ⟨ho.2.1,ho.2.2.2.1,ho.2.2.2.2.2,fun t ht => (hp t ht).2⟩)
    (by filter_upwards [hρ.1.2.2,hRead] with ω ho hp; exact ⟨ho.2.1,ho.2.2.2.1,ho.2.2.2.2.2,fun t => (hp t).2.symm⟩)
  constructor
  · change (∫⁻ ω,cash π.L ω ∂PM) = _ + _
    rw [hPart,Finset.sum_congr rfl (fun j hj => hCl j (Finset.mem_filter.mp hj).2.symm),
      Finset.sum_add_distrib,← hPart]
    exact congrArg (·+_) eL
  · change (∫⁻ ω,cash π.R ω ∂PM) = _ + _
    rw [hPart,Finset.sum_congr rfl (fun j hj => hCr j (Finset.mem_filter.mp hj).2.symm),
      Finset.sum_add_distrib,← hPart]
    exact congrArg (·+_) eR

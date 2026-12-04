-- Prove2me | solution 1 for portableMarkedFiniteLadderJointIncrementsV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T22:35:11.040379+00:00
-- url     : https://prove2.me/submissions/0f049b5b-5485-439c-8ad4-4f414fca6f2e

import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_c3.hex_a8.Def_Kyprianou_Ch06_BivariateSubordinator
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Mathlib.Topology.Instances.NNReal.Lemmas
import Theorems.hex_e8.hex_82.Thm_Kyprianou_Ch06_WorkerC_completeRegenerativeFiltration
import Theorems.hex_53.hex_ee.Thm_Kyprianou_Ch06_markedKilledLadderRegenerationNatural
import Theorems.hex_26.hex_04.Thm_Kyprianou_Ch06_WorkerC_inverseClockSurvivalAndMonotonicity
import Mathlib.MeasureTheory.Group.Arithmetic
open Set Filter MeasureTheory ProbabilityTheory Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution
    {Omega : Type} [m : MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P] [P.IsComplete]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real)
    (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hLocal : IsAdmissibleLocalTimeAtMaximum P F X L) :
    let ladder : NNReal → Omega → NNReal × NNReal := fun t omega =>
      ((inverseLocalTime L t omega).untopD 0,
        (runningMaximum X
          ((inverseLocalTime L t omega).untopD 0) omega).toNNReal)
    IsIndependentlyMarkedMaximumClock P X L →
    (∀ᵐ omega ∂P, ∀ t : NNReal, inverseLocalTime L t omega ≠ ⊤) →
      (∀ s t : NNReal,
        Measure.map (fun omega => ladder (s + t) omega - ladder s omega) P =
          Measure.map (ladder t) P) ∧
      (∀ (k : Nat) (times : Fin (k + 1) → NNReal),
        StrictMono times →
          ∀ A : Fin k → Set (NNReal × NNReal),
            (∀ i, MeasurableSet (A i)) →
            P {omega | ∀ i : Fin k,
              ladder (times i.succ) omega -
                ladder (times i.castSucc) omega ∈ A i} =
              ∏ i : Fin k,
                P {omega | ladder (times i.succ) omega -
                  ladder (times i.castSucc) omega ∈ A i}) := by
  classical
  dsimp only
  intro hm hf
  let Y (r : NNReal) (w : Omega) := ((inverseLocalTime L r w).untopD 0,
    (runningMaximum X ((inverseLocalTime L r w).untopD 0) w).toNNReal)
  let S (r : NNReal) := {w | inverseLocalTime L r w ≠ ⊤}
  obtain ⟨G,Z,R,hG,hGm,hZ,hR,hZY,hRS,hReg⟩ :=
    Kyprianou.Ch06.markedKilledLadderRegenerationNatural P F X L hX hLocal hm
  obtain ⟨H,hH,hHm,hY,hS,hReg⟩ :=
    Kyprianou.Ch06.WorkerC.completeRegenerativeFiltration P G hG hGm Z Y R S hZ hR hZY hRS hReg
  have he (r : NNReal) : S r =ᵐ[P] (univ : Set Omega) := by
    filter_upwards [hf] with w hw
    change (inverseLocalTime L r w ≠ ⊤) = True
    simp [hw r]
  have hReg0 (s t : NNReal) (D : Set Omega) (hD : MeasurableSet[H s] D)
      (B : Set (NNReal × NNReal)) (hB : MeasurableSet B) :
      P (D ∩ {w | Y (s+t) w-Y s w ∈ B}) = P D * P {w | Y t w ∈ B} := by
    have h := hReg s t D hD B hB
    have ha := measure_congr (((ae_eq_refl D).inter (he (s+t))).inter (ae_eq_refl {w | Y (s+t) w-Y s w ∈ B}))
    have hb := measure_congr ((ae_eq_refl D).inter (he s))
    have hc := measure_congr ((he t).inter (ae_eq_refl (Y t ⁻¹' B)))
    rw [ha,hb,hc] at h
    rw [inter_univ,univ_inter] at h
    exact h
  have hLaw (s t : NNReal) (B : Set (NNReal × NNReal)) (hB : MeasurableSet B) :
      P {w | Y (s+t) w-Y s w ∈ B} = P {w | Y t w ∈ B} := by
    simpa using hReg0 s t univ (@MeasurableSet.univ Omega (H s)) B hB
  have hMeas (r : NNReal) : Measurable (Y r) := (hY r).mono (hHm r) le_rfl
  constructor
  · intro s t
    ext B hB
    have hDiff : Measurable (fun w => Y (s+t) w-Y s w) :=
      ((hMeas (s+t)).fst.sub (hMeas s).fst).prodMk
        ((hMeas (s+t)).snd.sub (hMeas s).snd)
    rw [Measure.map_apply hDiff hB,Measure.map_apply (hMeas t) hB]
    exact hLaw s t B hB
  · have hOne (s t : NNReal) (hst : s ≤ t) (D : Set Omega) (hD : MeasurableSet[H s] D)
        (B : Set (NNReal × NNReal)) (hB : MeasurableSet B) :
        P (D ∩ {w | Y t w-Y s w ∈ B}) = P D * P {w | Y t w-Y s w ∈ B} := by
      have h := hReg0 s (t-s) D hD B hB
      have hl := hLaw s (t-s) B hB
      rw [add_tsub_cancel_of_le hst] at h hl
      rw [← hl] at h
      exact h
    intro k times ht A hA
    let g : Nat → NNReal := fun i => times ⟨min i k, Nat.lt_succ_of_le (min_le_right _ _)⟩
    have hg : Monotone g := by
      intro i j hij
      apply ht.monotone
      exact min_le_min_right k hij
    let B : Nat → Set (NNReal × NNReal) := fun i => if h : i < k then A ⟨i,h⟩ else univ
    have hB (i : Nat) : MeasurableSet (B i) := by
      dsimp [B]
      split_ifs with h
      · exact hA ⟨i,h⟩
      · exact MeasurableSet.univ
    let D : Nat → Set Omega := fun i => {w | Y (g (i+1)) w - Y (g i) w ∈ B i}
    let S : Nat → Set Omega := fun n => ⋂ i : Fin n, D i.val
    have hS (n : Nat) : @MeasurableSet Omega (H (g n)) (S n) := by
      apply MeasurableSet.iInter
      intro i
      have h1 := (hY (g (i.val+1))).mono
        (hH (hg (Nat.succ_le_of_lt i.isLt))) le_rfl
      have h2 := (hY (g i.val)).mono (hH (hg i.isLt.le)) le_rfl
      exact ((h1.fst.sub h2.fst).prodMk (h1.snd.sub h2.snd)) (hB i.val)
    have hstep (n : Nat) : S (n+1) = S n ∩ D n := by
      ext w
      simp only [S, Set.mem_iInter, Set.mem_inter_iff]
      constructor
      · intro h
        exact ⟨fun i => h ⟨i.val, by omega⟩,h ⟨n,by omega⟩⟩
      · rintro ⟨h,hn⟩ i
        by_cases hi : i.val < n
        · exact h ⟨i.val,hi⟩
        · have he : i.val = n := by omega
          simpa only [he] using hn
    have hp (n : Nat) : P (S n) = ∏ i ∈ Finset.range n, P (D i) := by
      induction n with
      | zero => simp [S]
      | succ n ih =>
        rw [hstep,hOne (g n) (g (n+1)) (hg (Nat.le_succ n)) (S n) (hS n)
          (B n) (hB n),ih,Finset.prod_range_succ]
    have he (i : Fin k) : D i.val =
        {w | Y (times i.succ) w - Y (times i.castSucc) w ∈ A i} := by
      have h1 : min (i.val+1) k = i.val+1 := min_eq_left (Nat.succ_le_of_lt i.isLt)
      have h2 : min i.val k = i.val := min_eq_left i.isLt.le
      have hs : g (i.val+1) = times i.succ := by
        unfold g
        apply congrArg times
        apply Fin.ext
        exact h1
      have hc : g i.val = times i.castSucc := by
        unfold g
        apply congrArg times
        apply Fin.ext
        exact h2
      simp [D,hs,hc,B,i.isLt]
    have hs : {w | ∀ i : Fin k, Y (times i.succ) w - Y (times i.castSucc) w ∈ A i} = S k := by
      ext w
      simp only [S,Set.mem_iInter,he,Set.mem_ofPred_eq]
    rw [hs,hp,← Fin.prod_univ_eq_prod_range]
    exact Finset.prod_congr rfl (fun i _ => congrArg (fun U => P U) (he i))

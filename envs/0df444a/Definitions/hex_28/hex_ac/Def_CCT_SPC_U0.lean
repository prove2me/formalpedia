-- Prove2me | Definitions.hex_28.hex_ac.Def_CCT_SPC_U0
-- name    : CCT_SPC_U0
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T10:50:55.366811+00:00
-- url     : https://prove2.me/theorems/28ac6e88-eeb1-4f8c-9d6c-8944fd4f91ac
-- title:
--   Schedule-and-packing word program, support unit 0
-- statement:
--   Support unit 0 of the verified realisation of the rooted schedule of Section 4 (with the packed joint oracle calls of Section 4.1) as a word program, used to prove `schedule_and_packing_realization`. It bundles the Lean modules `SPM4`, `SPM5`, `SPM6`, `SPM7`, `SPM`, `SPM8`.
--
--   **Formalization Note** Each module is wrapped in its own `section`; the unit only re-exports verified Lean code.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 4 (the schedule: scales, probes, conditioning tests, batches) and Section 4.1 (packing joint oracle calls); verified word-program implementation.

import Definitions.hex_48.hex_cc.Def_CCT_SPB_U0

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SP.SPM

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.SP ChenCapacityTerminals.Exact.SPI
  ChenCapacityTerminals.Exact.HV

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

noncomputable def soOf (O : IntegerQuery → IntegerAnswer) (PT : List TrulySubcubicAPSP.Instr) (W : ℕ)
    (G : IntegerInput) (r i : ℕ) : SOut :=
  scaleOut O (tfOf PT W (prepG G r) r (2 ^ i)) (prepG G r) r (2 ^ i)

noncomputable def scS (O : IntegerQuery → IntegerAnswer) (PT : List TrulySubcubicAPSP.Instr) (W : ℕ)
    (G : IntegerInput) (r : ℕ) (T : ℕ → ℕ) (i : ℕ) : ℕ :=
  scaleCost (soOf O PT W G r i) T (msz (prepG G r))

def ScaleAt (PT : List TrulySubcubicAPSP.Instr) (sc : HS) (c wB : ℕ) : Prop :=
  ∀ (W : ℕ) (O : IntegerQuery → IntegerAnswer) (G : IntegerInput) (r i : ℕ)
    (T : ℕ → ℕ) (c0 : ℕ × List ℕ) (A : ISt),
    G.Valid → r < G.n → LawfulWordOracle O → reachSet G r = Finset.range G.n →
    GpAt A G r → Fresh A → DZ A → IncAt A c0 → c0.1 ≤ tcap G → A.v gL = 2 ^ i → i ≤ nScales (prepG G r) →
    Monotone T → wB ≤ W →
    (∀ d, 1 ≤ d → d ≤ G.n → ∃ ticks m, ticks ≤ T d ∧ BBRun PT W (prepG G r) r (2 ^ i) d ticks m) →
    (∀ d, 1 ≤ d → d ≤ G.n → r ∉ tfOf PT W (prepG G r) r (2 ^ i) d) →
    (wB * (fpOf A + c * scS O PT W G r T i + G.n + G.arcs.length + T G.n + 2)) ^ 4 < 2 ^ (W - 4) →
    ValB W G (fpOf A + c * scS O PT W G r T i) →
    XR W O sc A (c * scS O PT W G r T i) (fun tr A' =>
      tr = (soOf O PT W G r i).trace ∧ ChenCapacityTerminals.Exact.SPI.Keep A A' ∧ Fresh A' ∧
      fpOf A' ≤ fpOf A + c * scS O PT W G r T i ∧
      (∀ j < fpOf A, A'.e j = A.e j) ∧
      IncAt A' (bestOf c0 (soOf O PT W G r i).cands))

theorem spm_scaleAt {PT : List TrulySubcubicAPSP.Instr} {sc : HS} (h : ScaleSpec PT sc) :
    ∃ c wB, ScaleAt PT sc c wB := h

def lpCC : HS := seqs [.setc mC 3, .aget mLim aG mC, .setc mOne 1, .sub mI gD mLim, .sub mI mI mOne]
def lpBody (sc : HS) : HS := seqs [sc, .add gL gL gL, .setc mOne 1, .add gD gD mOne, lpCC]
def loopProg (sc : HS) : HS := seqs [.setc gL 1, .setc gD 0, lpCC, .loop mI (lpBody sc)]

noncomputable def soPre (O : IntegerQuery → IntegerAnswer) (PT : List TrulySubcubicAPSP.Instr) (W : ℕ)
    (G : IntegerInput) (r k : ℕ) : List SOut :=
  (List.range k).map (soOf O PT W G r)

def LoopInv (O : IntegerQuery → IntegerAnswer) (PT : List TrulySubcubicAPSP.Instr) (W : ℕ)
    (G : IntegerInput) (r : ℕ) (T : ℕ → ℕ) (c : ℕ) (A : ISt) (k : ℕ) (tr : List IntegerQuery)
    (B : ISt) : Prop :=
  tr = ((soPre O PT W G r k).map SOut.trace).flatten ∧ GpAt B G r ∧ Fresh B ∧ DZ B ∧ OutZero B G ∧
    IncAt B (bestOf (initCand (prepG G r) r) ((soPre O PT W G r k).map SOut.cands).flatten) ∧
    B.v gL = 2 ^ k ∧ B.v gD = k ∧ B.v mI = (k : ℤ) - (nScales (prepG G r) + 1 : ℕ) ∧
    fpOf A ≤ fpOf B ∧ fpOf B ≤ fpOf A + c * ∑ i ∈ Finset.range k, scS O PT W G r T i

theorem spm_lpCC (hW : 1 ≤ W) (G : IntegerInput) (r : ℕ) (B : ISt) (hgp : GpAt B G r)
    (hW3 : Win W 3) :
    XR W O lpCC B (wcostI lpCC) (fun tr B' => tr = [] ∧
      B'.v mI = B.v gD - (nScales (prepG G r) + 1 : ℕ) ∧
      (∀ z, z ≠ mI → z ≠ mC → z ≠ mLim → z ≠ mOne → B'.v z = B.v z) ∧ B'.a = B.a ∧ B'.e = B.e) := by
  have hns : B.a aG 3 = (nScales (prepG G r) : ℤ) := hgp.hns
  refine spi_wp_ok hW lpCC _ B ?_
  simp only [lpCC, seqs, wpI]
  refine ⟨by simp [mC], by simpa [mC] using hW3, ?_⟩
  refine ⟨?_, fun z h1 h2 h3 h4 => ?_, by simp [ISt.setv], by simp [ISt.setv]⟩
  · simp only [ISt.setv, Function.update_apply, mC, mLim, mOne, mI, gD]
    simp [hns]; ring
  · simp only [ISt.setv, Function.update_apply]
    rw [if_neg h1, if_neg h1, if_neg h4, if_neg h3, if_neg h2]

theorem spm_inc_tr {B B' : ISt} {c0 : ℕ × List ℕ} (h : IncAt B c0) (h1 : B'.v gBV = B.v gBV)
    (h2 : B'.v gBL = B.v gBL) (h3 : B'.v gBP = B.v gBP) (h4 : B'.v gFP = B.v gFP) (h5 : B'.e = B.e) :
    IncAt B' c0 := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := h
  refine ⟨by rw [h1, a1], by rw [h2, a2], by rw [h3]; exact a3, ?_, fun j hj => ?_⟩
  · unfold fpOf at a4 ⊢; rw [h3, h4]; exact a4
  · rw [h5, h3]; exact a5 j hj

theorem spm_fresh_tr {B B' : ISt} (h : Fresh B) (h4 : B'.v gFP = B.v gFP) (h5 : B'.e = B.e) :
    Fresh B' := by
  obtain ⟨a1, a2⟩ := h
  refine ⟨by rw [h4]; exact a1, fun j hj => ?_⟩
  unfold fpOf at hj; rw [h4] at hj; rw [h5]; exact a2 j hj

theorem spm_outzero_tr {B B' : ISt} {G : IntegerInput} (h : OutZero B G) (hfp : fpOf B ≤ fpOf B')
    (he : ∀ j < fpOf B, B'.e j = B.e j) : OutZero B' G := by
  obtain ⟨a1, a2⟩ := h
  exact ⟨le_trans a1 hfp, fun v hv => by rw [he _ (by omega)]; exact a2 v hv⟩

theorem spm_valB_mono {G : IntegerInput} {FP FP' : ℕ} (h : ValB W G FP) (hle : FP' ≤ FP) :
    ValB W G FP' := by
  unfold ValB at h ⊢
  refine lt_of_le_of_lt ?_ h
  apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_left; omega

def Kb : ℕ := 1 + (cC 1 + (1 + (wcostI lpCC + 0)))

theorem spm_Kb : Kb ≤ 90 := by unfold Kb; simp [lpCC, seqs, wcostI]; decide

theorem spm_loop_step (hW : 1 ≤ W) {PT : List TrulySubcubicAPSP.Instr} {sc : HS} {c wS : ℕ}
    (hS : ScaleAt PT sc c wS) (G : IntegerInput) (r : ℕ) (T : ℕ → ℕ) (hG : G.Valid) (hrn : r < G.n)
    (hO : LawfulWordOracle O) (hreach : reachSet G r = Finset.range G.n) (hT : Monotone T)
    (hwS : wS ≤ W)
    (hbb : ∀ i ≤ nScales (prepG G r), ∀ d, 1 ≤ d → d ≤ G.n →
      ∃ ticks m, ticks ≤ T d ∧ BBRun PT W (prepG G r) r (2 ^ i) d ticks m)
    (hnr : ∀ i ≤ nScales (prepG G r), ∀ d, 1 ≤ d → d ≤ G.n → r ∉ tfOf PT W (prepG G r) r (2 ^ i) d)
    (A : ISt) (hInit : (initCand (prepG G r) r).1 ≤ tcap G) (hW3 : Win W 3)
    (hb4 : (wS * (fpOf A + c * ∑ i ∈ Finset.range (nScales (prepG G r) + 1), scS O PT W G r T i +
      G.n + G.arcs.length + T G.n + 2)) ^ 4 < 2 ^ (W - 4))
    (hbV : ValB W G (fpOf A + c * ∑ i ∈ Finset.range (nScales (prepG G r) + 1), scS O PT W G r T i))
    (k : ℕ) (hk : k < nScales (prepG G r) + 1) (tr : List IntegerQuery) (B : ISt)
    (hI : LoopInv O PT W G r T c A k tr B) :
    XR W O (lpBody sc) B (c * scS O PT W G r T k + Kb)
      (fun tr' B' => LoopInv O PT W G r T c A (k + 1) (tr ++ tr') B') := by
  obtain ⟨htr, hgp, hF, hDZ, hOZ, hInc, hL, hD, hI0, hfa, hfb⟩ := hI
  have hsub : ∑ i ∈ Finset.range (k + 1), scS O PT W G r T i ≤
      ∑ i ∈ Finset.range (nScales (prepG G r) + 1), scS O PT W G r T i :=
    Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr (by omega))
  have hstepfp : fpOf B + c * scS O PT W G r T k ≤
      fpOf A + c * ∑ i ∈ Finset.range (nScales (prepG G r) + 1), scS O PT W G r T i := by
    rw [Finset.sum_range_succ] at hsub
    have := Nat.mul_le_mul_left c hsub
    rw [Nat.mul_add] at this; omega
  have hc0 : (bestOf (initCand (prepG G r) r) ((soPre O PT W G r k).map SOut.cands).flatten).1 ≤
      tcap G := le_trans (spm_bestOf_le _ _) hInit
  unfold lpBody
  refine XR.seqs_cons (hS W O G r k T _ B hG hrn hO hreach hgp hF hDZ hInc hc0 (by rw [hL])
    (by omega) hT hwS (hbb k (by omega)) (hnr k (by omega))
    (lt_of_le_of_lt (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (by omega)) _) hb4)
    (spm_valB_mono hbV hstepfp)) (fun tr1 B1 hB1 => ?_)
  obtain ⟨htr1, hK, hF1, hfp1, he1, hInc1⟩ := hB1
  have hgp1 := spm_gpat_keep hgp hK
  refine XR.seqs_cons0 (spi_add gL gL gL B1) (fun B2 hB2 => ?_)
  subst hB2
  refine XR.seqs_cons0 (spi_setc mOne 1 _) (fun B3 hB3 => ?_)
  subst hB3
  refine XR.seqs_cons0 (spi_add gD gD mOne _) (fun B4 hB4 => ?_)
  subst hB4
  have hgp4 : GpAt ((B1.setv gL (B1.v gL + B1.v gL)).setv mOne 1 |>.setv gD
      ((((B1.setv gL (B1.v gL + B1.v gL)).setv mOne 1).v gD) +
        (((B1.setv gL (B1.v gL + B1.v gL)).setv mOne 1).v mOne))) G r :=
    spm_gpat_of hgp1 (fun _ _ => rfl) (fun _ _ => rfl) (by simp [gN, gL, mOne, gD])
      (by simp [gR, gL, mOne, gD])
  refine XR.seqs_cons0 (spm_lpCC hW G r _ hgp4 hW3) (fun B5 hB5 => XR.skip' ?_)
  obtain ⟨b5I, b5o, b5a, b5e⟩ := hB5
  have hv5 : ∀ z, z ≠ mI → z ≠ mC → z ≠ mLim → z ≠ mOne → z ≠ gL → z ≠ gD → B5.v z = B1.v z := by
    intro z h1 h2 h3 h4 h5 h6
    rw [b5o z h1 h2 h3 h4]; simp [h4, h5, h6]
  have hL1 : B1.v gL = B.v gL := hK.2.2.2.2.2.1
  have hD1 : B1.v gD = B.v gD := hK.2.2.2.2.2.2.1
  have hfp5 : B5.v gFP = B1.v gFP := hv5 gFP (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  have hfpq : fpOf B5 = fpOf B1 := by unfold fpOf; rw [hfp5]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [htr, htr1, List.append_nil]
    simp [soPre, List.range_succ]
  · exact spm_gpat_of hgp1 (fun t _ => by rw [b5a]; rfl) (fun s _ => by rw [b5a]; rfl)
      (hv5 gN (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (hv5 gR (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact spm_fresh_tr hF1 hfp5 (by rw [b5e]; rfl)
  · have h2 : B5.a 2 = B.a 2 := by rw [b5a]; exact hK.2.2.2.2.2.2.2.1
    have h10 : B5.a 10 = B.a 10 := by rw [b5a]; exact hK.2.2.2.2.2.2.2.2
    exact ⟨fun i => by rw [h2]; exact hDZ.1 i, fun i => by rw [h10]; exact hDZ.2 i⟩
  · refine spm_outzero_tr hOZ (by rw [hfpq]; exact hK.1) (fun j hj => ?_)
    rw [b5e]; exact he1 j hj
  · have : bestOf (initCand (prepG G r) r) ((soPre O PT W G r (k + 1)).map SOut.cands).flatten =
        bestOf (bestOf (initCand (prepG G r) r) ((soPre O PT W G r k).map SOut.cands).flatten)
          (soOf O PT W G r k).cands := by
      rw [← spm_bestOf_append]; simp [soPre, List.range_succ]
    rw [this]
    exact spm_inc_tr hInc1
      (hv5 gBV (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (hv5 gBL (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (hv5 gBP (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      hfp5 (by rw [b5e]; rfl)
  · rw [b5o gL (by decide) (by decide) (by decide) (by decide)]
    simp [show ¬ gL = gD by decide, show ¬ gL = mOne by decide, hL1, hL, pow_succ]; ring
  · rw [b5o gD (by decide) (by decide) (by decide) (by decide)]
    simp [show ¬ gD = mOne by decide, show ¬ mOne = gL by decide, show ¬ gD = gL by decide, hD1, hD]
  · rw [b5I]
    simp [show ¬ gD = mOne by decide, show ¬ mOne = gL by decide, show ¬ gD = gL by decide, hD1, hD]
  · rw [hfpq]; exact le_trans hfa hK.1
  · rw [hfpq, Finset.sum_range_succ, Nat.mul_add]; omega

theorem spm_loop (hW : 1 ≤ W) {PT : List TrulySubcubicAPSP.Instr} {sc : HS} {c wS : ℕ}
    (hS : ScaleAt PT sc c wS) (G : IntegerInput) (r : ℕ) (T : ℕ → ℕ) (hG : G.Valid) (hrn : r < G.n)
    (hO : LawfulWordOracle O) (hreach : reachSet G r = Finset.range G.n) (hT : Monotone T)
    (hwS : wS ≤ W)
    (hbb : ∀ i ≤ nScales (prepG G r), ∀ d, 1 ≤ d → d ≤ G.n →
      ∃ ticks m, ticks ≤ T d ∧ BBRun PT W (prepG G r) r (2 ^ i) d ticks m)
    (hnr : ∀ i ≤ nScales (prepG G r), ∀ d, 1 ≤ d → d ≤ G.n → r ∉ tfOf PT W (prepG G r) r (2 ^ i) d)
    (A : ISt) (hgp : GpAt A G r) (hF : Fresh A) (hDZ : DZ A) (hOZ : OutZero A G)
    (hInc : IncAt A (initCand (prepG G r) r))
    (hInit : (initCand (prepG G r) r).1 ≤ tcap G) (hW3 : Win W 3)
    (hNle : ((nScales (prepG G r) + 1 : ℕ) : ℤ) ≤ 2 ^ (W - 1))
    (hb4 : (wS * (fpOf A + c * ∑ i ∈ Finset.range (nScales (prepG G r) + 1), scS O PT W G r T i +
      G.n + G.arcs.length + T G.n + 2)) ^ 4 < 2 ^ (W - 4))
    (hbV : ValB W G (fpOf A + c * ∑ i ∈ Finset.range (nScales (prepG G r) + 1), scS O PT W G r T i)) :
    XR W O (loopProg sc) A
      (c * ∑ i ∈ Finset.range (nScales (prepG G r) + 1), scS O PT W G r T i +
        100 * (nScales (prepG G r) + 1) + 100)
      (fun tr A' => LoopInv O PT W G r T c A (nScales (prepG G r) + 1) tr A') := by
  set N := nScales (prepG G r) + 1 with hN
  have hstep := spm_loop_step (O := O) hW hS G r T hG hrn hO hreach hT hwS hbb hnr A hInit hW3 hb4 hbV
  have hloop := spi_loop_count (O := O) hW mI (lpBody sc) N hNle
    (fun k => c * scS O PT W G r T k + Kb) (LoopInv O PT W G r T c A)
    (fun k tr B _ hB => hB.2.2.2.2.2.2.2.2.1) (fun k hk tr B hB => hstep k hk tr B hB)
  refine XR.mono (c := cC 1 + (cC 0 + (wcostI lpCC +
    (((∑ k ∈ Finset.range N, (c * scS O PT W G r T k + Kb + 5)) + 5) + 0)))) ?_ ?_ (fun _ _ h => h)
  rotate_left
  · have h1 : wcostI lpCC ≤ 80 := by simp [lpCC, seqs, wcostI]; decide
    have h2 := spm_Kb
    have h3 : ∑ k ∈ Finset.range N, (c * scS O PT W G r T k + Kb + 5) ≤
        c * ∑ i ∈ Finset.range N, scS O PT W G r T i + 100 * N := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum]
      simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
      nlinarith
    rw [cC_0, cC_1]; omega
  unfold loopProg
  refine XR.seqs_cons0 (spi_setc gL 1 A) (fun A1 hA1 => ?_)
  subst hA1
  refine XR.seqs_cons0 (spi_setc gD 0 _) (fun A2 hA2 => ?_)
  subst hA2
  have hgp2 : GpAt ((A.setv gL 1).setv gD 0) G r :=
    spm_gpat_of hgp (fun _ _ => rfl) (fun _ _ => rfl) (by simp [gN, gL, gD]) (by simp [gR, gL, gD])
  refine XR.seqs_cons0 (spm_lpCC hW G r _ hgp2 hW3) (fun A3 hA3 => ?_)
  obtain ⟨a3I, a3o, a3a, a3e⟩ := hA3
  have hv3 : ∀ z, z ≠ mI → z ≠ mC → z ≠ mLim → z ≠ mOne → z ≠ gL → z ≠ gD → A3.v z = A.v z := by
    intro z h1 h2 h3 h4 h5 h6
    rw [a3o z h1 h2 h3 h4]; simp [h5, h6]
  have hfp3 : A3.v gFP = A.v gFP := hv3 gFP (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  have hfpq : fpOf A3 = fpOf A := by unfold fpOf; rw [hfp3]
  have h0 : LoopInv O PT W G r T c A 0 [] A3 := by
    refine ⟨by simp [soPre], ?_, spm_fresh_tr hF hfp3 (by rw [a3e]; rfl),
      ⟨fun i => by rw [a3a]; exact hDZ.1 i, fun i => by rw [a3a]; exact hDZ.2 i⟩, spm_outzero_tr hOZ (by rw [hfpq]) (fun j _ => by rw [a3e]; rfl), ?_, ?_, ?_, ?_,
      by rw [hfpq], by rw [hfpq]; simp⟩
    · exact spm_gpat_of hgp (fun t _ => by rw [a3a]; rfl) (fun s _ => by rw [a3a]; rfl)
        (hv3 gN (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (hv3 gR (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    · have : bestOf (initCand (prepG G r) r) ((soPre O PT W G r 0).map SOut.cands).flatten =
          initCand (prepG G r) r := by simp [soPre, bestOf]
      rw [this]
      exact spm_inc_tr hInc
        (hv3 gBV (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (hv3 gBL (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (hv3 gBP (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        hfp3 (by rw [a3e]; rfl)
    · rw [a3o gL (by decide) (by decide) (by decide) (by decide)]; simp [show ¬ gL = gD by decide]
    · rw [a3o gD (by decide) (by decide) (by decide) (by decide)]; simp
    · rw [a3I]; simp [hN]
  refine XR.seqs_cons (hloop [] A3 h0) (fun tr4 A4 h4 => XR.skip' ?_)
  simpa using h4

end ChenCapacityTerminals.Exact.SP.SPM


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SP.SPM

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.SP ChenCapacityTerminals.Exact.SPI

def schedCost (S : SOut) (T : ℕ → ℕ) (Mz nS : ℕ) : ℕ :=
  flowVolume S.trace + S.trace.length + (Mz + 1) * S.stg +
    (S.bb.map fun p => bbCost (T p.2) Mz).sum + (nS + 1)

theorem spm_log4 (x : ℝ) (hx : 1 ≤ x) : Real.log x ^ 4 ≤ 256 * x := by
  have h0 : 0 ≤ Real.log x := Real.log_nonneg hx
  have h1 := Real.log_le_rpow_div (x := x) (ε := ((4 : ℕ) : ℝ)⁻¹) (by linarith) (by norm_num)
  have h2 : (x ^ ((4 : ℕ) : ℝ)⁻¹) ^ 4 = x := Real.rpow_inv_natCast_pow (by linarith) (by norm_num)
  have h3 : Real.log x ≤ 4 * x ^ ((4 : ℕ) : ℝ)⁻¹ := by
    rw [div_eq_mul_inv, inv_inv] at h1; push_cast at h1; linarith
  calc Real.log x ^ 4 ≤ (4 * x ^ ((4 : ℕ) : ℝ)⁻¹) ^ 4 := pow_le_pow_left₀ h0 h3 4
    _ = 256 * (x ^ ((4 : ℕ) : ℝ)⁻¹) ^ 4 := by ring
    _ = 256 * x := by rw [h2]

theorem spm_bbCost_le (T S Y : ℕ) (h : T + S + 2 ≤ Y) : bbCost T S ≤ 1000 * Y ^ 3 := by
  unfold bbCost
  have hs : Nat.size (T + S + 8) ≤ T + S + 8 := by
    rw [Nat.size_le]; exact Nat.lt_two_pow_self
  have h1 : T + S + 8 ≤ 10 * Y := by omega
  have h2 : Nat.size (T + S + 8) + 2 ≤ 10 * Y := by omega
  calc (T + S + 8) * (Nat.size (T + S + 8) + 2) ^ 2 ≤ (10 * Y) * (10 * Y) ^ 2 :=
        Nat.mul_le_mul h1 (Nat.pow_le_pow_left h2 2)
    _ = 1000 * Y ^ 3 := by ring

theorem spm_bbCost_mono {T T' : ℕ} (S : ℕ) (h : T ≤ T') : bbCost T S ≤ bbCost T' S := by
  unfold bbCost
  have hs := Nat.size_le_size (show T + S + 8 ≤ T' + S + 8 by omega)
  exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 2)

theorem spm_flowVolume_le (tr : List IntegerQuery) (B : ℕ)
    (h : ∀ Q ∈ tr, Q.graph.n + Q.graph.arcs.length ≤ B) : flowVolume tr ≤ tr.length * B := by
  unfold flowVolume
  induction tr with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := h a (by simp)
    have h2 := ih (fun Q hQ => h Q (List.mem_cons_of_mem _ hQ))
    nlinarith

theorem spm_bbsum_le (bb : List (ℕ × ℕ)) (f : ℕ × ℕ → ℕ) (B : ℕ) (h : ∀ p ∈ bb, f p ≤ B) :
    (bb.map f).sum ≤ bb.length * B := by
  induction bb with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := h a (by simp)
    have h2 := ih (fun p hp => h p (List.mem_cons_of_mem _ hp))
    nlinarith

theorem spm_poly (hs : SchedCount) (hpc : PrepCorrect) (hv : SchedValid) (C : ℝ) (hC : 0 < C) :
    ∃ Kn : ℕ, ∀ (O : IntegerQuery → IntegerAnswer) (G : IntegerInput) (r : ℕ)
      (Tf : ℕ → ℕ → Finset ℕ) (T : ℕ → ℕ), LawfulWordOracle O → G.Valid → r < G.n →
      reachSet G r = Finset.range G.n → TfOK (prepG G r) r C Tf → Monotone T →
      schedCost (schedAll O Tf (prepG G r) r) T (msz (prepG G r)) (nScales (prepG G r)) ≤
        Kn * (G.n + G.arcs.length + tcap G + T G.n + 2) ^ 5 := by
  obtain ⟨K, hK, hKs⟩ := hs C hC
  refine ⟨⌈2800 * K + 1⌉₊, fun O G r Tf T hO hG hr hreach hTf hT => ?_⟩
  have hP := hpc G r hG hr hreach
  obtain ⟨hlen, hstg, hbbl, hbbp, -⟩ := hKs O G r (prepG G r) Tf hO hG hr hP hTf
  obtain ⟨hvq, -⟩ := hv O G r (prepG G r) C Tf hO hG hr hP hTf
  set S := schedAll O Tf (prepG G r) r with hS
  set Y := G.n + G.arcs.length + tcap G + T G.n + 2 with hY
  set Mz := msz (prepG G r) with hMz
  set nS := nScales (prepG G r) with hnS
  have hm' := spm_prep_len G r
  have hMzdef : Mz = G.n + (prepG G r).arcs.length := rfl
  have hnSdef : nS = Nat.clog 2 (tcap (prepG G r)) := rfl
  have hMzY : Mz + 2 ≤ Y := by
    omega
  have htc : tcap (prepG G r) ≤ tcap G := hP.2.2.2.2
  have hnSY : nS + 1 ≤ Y := by
    have := spm_clog_le (tcap (prepG G r)); omega
  have hTn : T G.n ≤ Y := by omega
  clear_value S Y Mz nS
  have hY1 : (1 : ℝ) ≤ Y := by exact_mod_cast (show 1 ≤ Y by omega)
  have hY0 : (0 : ℝ) ≤ Y := by linarith

  have hMz0 : (0 : ℝ) ≤ Mz := Nat.cast_nonneg _
  have hlog0 : 0 ≤ Real.log (2 + (Mz : ℝ)) := Real.log_nonneg (by linarith)
  have hlogY : Real.log (2 + (Mz : ℝ)) ≤ Y := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 + Mz by positivity)
    have h2 : ((Mz + 2 : ℕ) : ℝ) ≤ Y := by exact_mod_cast hMzY
    push_cast at h2; linarith
  have hlog4 : Real.log (2 + (Mz : ℝ)) ^ 4 ≤ 256 * Y := by
    have := spm_log4 (2 + (Mz : ℝ)) (by linarith)
    have h2 : ((Mz + 2 : ℕ) : ℝ) ≤ Y := by exact_mod_cast hMzY
    push_cast at h2; linarith
  have hsq : Real.sqrt G.n ≤ Y := by
    have hn1 : (1 : ℝ) ≤ G.n := by exact_mod_cast (show 1 ≤ G.n by have := hG.1; omega)
    have : Real.sqrt G.n ≤ G.n := by
      rw [Real.sqrt_le_left (by linarith)]; nlinarith
    have h2 : (G.n : ℝ) ≤ Y := by exact_mod_cast (show G.n ≤ Y by omega)
    linarith
  have hnSr : ((nS : ℝ) + 1) ≤ Y := by exact_mod_cast hnSY
  have hnS0 : (0 : ℝ) ≤ (nS : ℝ) + 1 := by positivity
  have hsq0 : 0 ≤ Real.sqrt G.n := Real.sqrt_nonneg _
  have hlenR : (S.trace.length : ℝ) ≤ 256 * K * (Y : ℝ) ^ 3 := by
    refine le_trans hlen ?_
    calc K * (nS + 1) * Real.sqrt G.n * Real.log (2 + (Mz : ℝ)) ^ 4
        ≤ K * Y * Y * (256 * Y) := by
          gcongr
      _ = 256 * K * (Y : ℝ) ^ 3 := by ring
  have hstgR : (S.stg : ℝ) ≤ K * (Y : ℝ) ^ 2 := by
    refine le_trans hstg ?_
    calc K * (nS + 1) * Real.log (2 + (Mz : ℝ)) ≤ K * Y * Y := by gcongr
      _ = K * (Y : ℝ) ^ 2 := by ring
  have hbbR : (S.bb.length : ℝ) ≤ K * (Y : ℝ) ^ 2 := by
    refine le_trans hbbl ?_
    calc K * (nS + 1) * Real.log (2 + (Mz : ℝ)) ≤ K * Y * Y := by gcongr
      _ = K * (Y : ℝ) ^ 2 := by ring

  have hF : flowVolume S.trace ≤ S.trace.length * (6 * Y) := by
    refine spm_flowVolume_le _ _ (fun Q hQ => ?_)
    obtain ⟨-, h1, h2, -⟩ := hvq Q hQ
    omega
  have hB : (S.bb.map fun p => bbCost (T p.2) Mz).sum ≤ S.bb.length * (1000 * Y ^ 3) := by
    refine spm_bbsum_le _ _ _ (fun p hp => ?_)
    have hp2 := (hbbp p hp).2.2
    refine le_trans (spm_bbCost_mono Mz (hT hp2)) (spm_bbCost_le _ _ _ ?_)
    omega
  have hMz1 : Mz + 1 ≤ Y := by omega
  unfold schedCost
  have hFR : (flowVolume S.trace : ℝ) ≤ S.trace.length * (6 * Y) := by exact_mod_cast hF
  have hBR : ((S.bb.map fun p => bbCost (T p.2) Mz).sum : ℝ) ≤ S.bb.length * (1000 * Y ^ 3) := by
    exact_mod_cast hB
  have hMzR : ((Mz : ℝ) + 1) ≤ Y := by exact_mod_cast hMz1
  have hp3 : (Y : ℝ) ^ 3 ≤ Y ^ 5 := pow_le_pow_right₀ hY1 (by norm_num)
  have hp4 : (Y : ℝ) ^ 4 ≤ Y ^ 5 := pow_le_pow_right₀ hY1 (by norm_num)
  have hp1 : (Y : ℝ) ≤ Y ^ 5 := by
    calc (Y : ℝ) = Y ^ 1 := (pow_one _).symm
      _ ≤ Y ^ 5 := pow_le_pow_right₀ hY1 (by norm_num)
  have hlen0 : (0 : ℝ) ≤ S.trace.length := by positivity
  have hstg0 : (0 : ℝ) ≤ S.stg := by positivity
  have hbb0 : (0 : ℝ) ≤ S.bb.length := by positivity
  have e1 : (S.trace.length : ℝ) * (6 * Y) ≤ 1536 * K * Y ^ 5 := by
    calc (S.trace.length : ℝ) * (6 * Y) ≤ (256 * K * Y ^ 3) * (6 * Y) :=
          mul_le_mul_of_nonneg_right hlenR (by positivity)
      _ = 1536 * K * Y ^ 4 := by ring
      _ ≤ 1536 * K * Y ^ 5 := mul_le_mul_of_nonneg_left hp4 (by positivity)
  have e2 : ((Mz : ℝ) + 1) * S.stg ≤ K * Y ^ 5 := by
    calc ((Mz : ℝ) + 1) * S.stg ≤ Y * (K * Y ^ 2) := mul_le_mul hMzR hstgR hstg0 hY0
      _ = K * Y ^ 3 := by ring
      _ ≤ K * Y ^ 5 := mul_le_mul_of_nonneg_left hp3 (by positivity)
  have e3 : (S.bb.length : ℝ) * (1000 * Y ^ 3) ≤ 1000 * K * Y ^ 5 := by
    calc (S.bb.length : ℝ) * (1000 * Y ^ 3) ≤ (K * Y ^ 2) * (1000 * Y ^ 3) :=
          mul_le_mul_of_nonneg_right hbbR (by positivity)
      _ = 1000 * K * Y ^ 5 := by ring
  have e4 : (S.trace.length : ℝ) ≤ 256 * K * Y ^ 5 :=
    le_trans hlenR (mul_le_mul_of_nonneg_left hp3 (by positivity))
  have hceil : (2800 * K + 1 : ℝ) ≤ (⌈2800 * K + 1⌉₊ : ℝ) := Nat.le_ceil _
  have hY5 : (0 : ℝ) ≤ Y ^ 5 := by positivity
  have hfin : ((flowVolume S.trace + S.trace.length + (Mz + 1) * S.stg +
      (S.bb.map fun p => bbCost (T p.2) Mz).sum + (nS + 1) : ℕ) : ℝ) ≤
      ((⌈2800 * K + 1⌉₊ * Y ^ 5 : ℕ) : ℝ) := by
    have hm := mul_le_mul_of_nonneg_right hceil hY5
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one]
    have hK0 : 0 ≤ K * Y ^ 5 := by positivity
    linarith
  exact_mod_cast hfin

end ChenCapacityTerminals.Exact.SP.SPM


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SP.SPM

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.SP ChenCapacityTerminals.Exact.SPI
  ChenCapacityTerminals.Exact.HV

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

def mainProg (pre sc fin : HS) : HS :=
  seqs [pre, .setc mOne 1, .sub mI gL mOne, .ite mI (seqs [initProg, loopProg sc, fin]) .skip]

noncomputable def schedOf (O : IntegerQuery → IntegerAnswer) (PT : List TrulySubcubicAPSP.Instr)
    (W : ℕ) (G : IntegerInput) (r : ℕ) : SOut :=
  schedAll O (tfOf PT W (prepG G r) r) (prepG G r) r

noncomputable def bestS (O : IntegerQuery → IntegerAnswer) (PT : List TrulySubcubicAPSP.Instr)
    (W : ℕ) (G : IntegerInput) (r : ℕ) : ℕ × List ℕ :=
  bestOf (initCand (prepG G r) r) (schedOf O PT W G r).cands

theorem spm_soPre_trace (O : IntegerQuery → IntegerAnswer) (PT : List TrulySubcubicAPSP.Instr)
    (W : ℕ) (G : IntegerInput) (r : ℕ) :
    ((soPre O PT W G r (nScales (prepG G r) + 1)).map SOut.trace).flatten =
      (schedOf O PT W G r).trace := by
  rw [schedOf, spm_schedAll_eq, spm_foldr_trace]; rfl

theorem spm_soPre_cands (O : IntegerQuery → IntegerAnswer) (PT : List TrulySubcubicAPSP.Instr)
    (W : ℕ) (G : IntegerInput) (r : ℕ) :
    ((soPre O PT W G r (nScales (prepG G r) + 1)).map SOut.cands).flatten =
      (schedOf O PT W G r).cands := by
  rw [schedOf, spm_schedAll_eq, spm_foldr_cands]; rfl

theorem spm_Stot (O : IntegerQuery → IntegerAnswer) (PT : List TrulySubcubicAPSP.Instr)
    (W : ℕ) (G : IntegerInput) (r : ℕ) (T : ℕ → ℕ) :
    ∑ i ∈ Finset.range (nScales (prepG G r) + 1), scS O PT W G r T i =
      schedCost (schedOf O PT W G r) T (msz (prepG G r)) (nScales (prepG G r)) := by
  have h1 : ∑ i ∈ Finset.range (nScales (prepG G r) + 1), scS O PT W G r T i =
      (((List.range (nScales (prepG G r) + 1)).map (soOf O PT W G r)).map
        fun so => scaleCost so T (msz (prepG G r))).sum := by
    rw [List.map_map]; rfl
  rw [h1, spm_cost_sum, List.length_map, List.length_range, schedOf, spm_schedAll_eq]
  rfl

def PrepAt (pre : HS) (c : ℕ) : Prop :=
  ∀ (W : ℕ) (O : IntegerQuery → IntegerAnswer) (G : IntegerInput) (r : ℕ),
    G.Valid → r < G.n → ValB W G (c * (G.n + G.arcs.length + 1)) →
    XR W O pre ⟨fun _ => 0, fun _ _ => 0, fun j => (inputWords G (some r)).getD j 0⟩
      (c * (G.n + G.arcs.length + 1) * (Nat.size (G.n + G.arcs.length + tcap G) + 2))
      (fun tr A => tr = [] ∧ fpOf A ≤ c * (G.n + G.arcs.length + 1) ∧
        if reachSet G r = Finset.range G.n then
          A.v gL = 0 ∧ GpAt A G r ∧ Fresh A ∧ OutZero A G ∧ DZ A
        else
          A.v gL = 1 ∧ ∀ v < G.n, A.e (inLen G + v) = if v ∈ reachSet G r then 0 else 1)

theorem spm_prepAt {pre : HS} (h : PrepSpec pre) : ∃ c, PrepAt pre c := h

def FinAt (fin : HS) (c : ℕ) : Prop :=
  ∀ (W : ℕ) (O : IntegerQuery → IntegerAnswer) (G : IntegerInput) (r : ℕ)
    (c0 : ℕ × List ℕ) (A : ISt),
    G.Valid → r < G.n → GpAt A G r → Fresh A → OutZero A G → IncAt A c0 →
    (∀ v ∈ c0.2, v < G.n) → ValB W G (fpOf A) →
    XR W O fin A (c * (G.n + c0.2.length + 1)) (fun tr A' =>
      tr = [] ∧ ∀ j, A'.e j = if inLen G ≤ j ∧ j < inLen G + G.n then
        (if j - inLen G ∈ c0.2.toFinset then 1 else 0) else A.e j)

theorem spm_finAt {fin : HS} (h : FinalSpec fin) : ∃ c, FinAt fin c := h

def MainPost (O : IntegerQuery → IntegerAnswer) (PT : List TrulySubcubicAPSP.Instr) (W : ℕ)
    (G : IntegerInput) (r : ℕ) (tr : List IntegerQuery) (A : ISt) : Prop :=
  if reachSet G r = Finset.range G.n then
    tr = (schedOf O PT W G r).trace ∧
      ∀ v < G.n, A.e (inLen G + v) = if v ∈ (bestS O PT W G r).2.toFinset then 1 else 0
  else tr = [] ∧ ∀ v < G.n, A.e (inLen G + v) = if v ∈ reachSet G r then 0 else 1

noncomputable def mainCost (O : IntegerQuery → IntegerAnswer) (PT : List TrulySubcubicAPSP.Instr)
    (W : ℕ) (G : IntegerInput) (r : ℕ) (T : ℕ → ℕ) (cS cF : ℕ) : ℕ :=
  400 * ((prepG G r).arcs.length + 1) +
    ((cS * schedCost (schedOf O PT W G r) T (msz (prepG G r)) (nScales (prepG G r)) +
      100 * (nScales (prepG G r) + 1) + 100) +
     (cF * (G.n + (bestS O PT W G r).2.length + 1) + 0))

theorem spm_main_run (hW : 1 ≤ W) {PT : List TrulySubcubicAPSP.Instr} {pre sc fin : HS}
    {cP cS wS cF : ℕ} (hP : PrepAt pre cP) (hS : ScaleAt PT sc cS wS) (hFn : FinAt fin cF)
    (G : IntegerInput) (r : ℕ) (T : ℕ → ℕ) (hG : G.Valid) (hrn : r < G.n)
    (hO : LawfulWordOracle O) (hT : Monotone T) (hwS : wS ≤ W)
    (hbb : reachSet G r = Finset.range G.n → ∀ i ≤ nScales (prepG G r), ∀ d, 1 ≤ d → d ≤ G.n →
      ∃ ticks m, ticks ≤ T d ∧ BBRun PT W (prepG G r) r (2 ^ i) d ticks m)
    (hnr : reachSet G r = Finset.range G.n → ∀ i ≤ nScales (prepG G r), ∀ d, 1 ≤ d → d ≤ G.n →
      r ∉ tfOf PT W (prepG G r) r (2 ^ i) d)
    (hB0 : ValB W G (cP * (G.n + G.arcs.length + 1)))
    (hB1 : reachSet G r = Finset.range G.n → ((cP * (G.n + G.arcs.length + 1) + G.n + (prepG G r).arcs.length +
      tcap (prepG G r) + 2 : ℕ) : ℤ) * 200 < 2 ^ (W - 1))
    (hB2 : reachSet G r = Finset.range G.n → (wS * (cP * (G.n + G.arcs.length + 1) + 1 +
      cS * schedCost (schedOf O PT W G r) T (msz (prepG G r)) (nScales (prepG G r)) +
      G.n + G.arcs.length + T G.n + 2)) ^ 4 < 2 ^ (W - 4))
    (hB3 : reachSet G r = Finset.range G.n → ValB W G (cP * (G.n + G.arcs.length + 1) + 1 +
      cS * schedCost (schedOf O PT W G r) T (msz (prepG G r)) (nScales (prepG G r))))
    (hW3 : Win W 3) (hNle : reachSet G r = Finset.range G.n → ((nScales (prepG G r) + 1 : ℕ) : ℤ) ≤ 2 ^ (W - 1))
    (htc : reachSet G r = Finset.range G.n → tcap (prepG G r) ≤ tcap G)
    (hcand : reachSet G r = Finset.range G.n → ∀ v ∈ (bestS O PT W G r).2, v < G.n) :
    XR W O (mainProg pre sc fin) (initI (inputWords G (some r)))
      (cP * (G.n + G.arcs.length + 1) * (Nat.size (G.n + G.arcs.length + tcap G) + 2) +
        (cC 1 + (1 + (max (if reachSet G r = Finset.range G.n then mainCost O PT W G r T cS cF
          else 0) 0 + 5 + 0))))
      (MainPost O PT W G r) := by
  unfold mainProg
  refine XR.seqs_cons (hP W O G r hG hrn hB0) (fun tr0 A0 hA0 => ?_)
  obtain ⟨rfl, hfp0, hA0⟩ := hA0
  simp only [List.nil_append]
  refine XR.seqs_cons0 (spi_setc mOne 1 A0) (fun A1 hA1 => ?_)
  subst hA1
  refine XR.seqs_cons0 (spi_sub mI gL mOne _) (fun A2 hA2 => ?_)
  subst hA2
  set A2 := (A0.setv mOne 1).setv mI ((A0.setv mOne 1).v gL - (A0.setv mOne 1).v mOne) with hA2def
  have hv2 : ∀ z, z ≠ mI → z ≠ mOne → A2.v z = A0.v z := by
    intro z h1 h2; simp [hA2def, h1, h2]
  have hI2 : A2.v mI = A0.v gL - 1 := by
    simp [hA2def, show ¬ gL = mOne by decide]
  have ha2 : A2.a = A0.a := rfl
  have he2 : A2.e = A0.e := rfl
  have hfp2 : A2.v gFP = A0.v gFP := hv2 gFP (by decide) (by decide)
  have hfpq2 : fpOf A2 = fpOf A0 := by unfold fpOf; rw [hfp2]
  clear_value A2
  by_cases hre : reachSet G r = Finset.range G.n
  · rw [if_pos hre] at hA0
    simp only [if_pos hre]
    obtain ⟨hL0, hgp0, hF0, hOZ0, hDZ0⟩ := hA0
    have hB1 := hB1 hre
    have hB2 := hB2 hre
    have hB3 := hB3 hre
    have hNle := hNle hre
    have hbb := hbb hre
    have hnr := hnr hre
    have hneg : A2.v mI < 0 := by rw [hI2, hL0]; norm_num
    refine XR.seqs_cons (XR.ite hW (by rw [hI2, hL0]; exact spi_InR_neg_one) (fun _ => ?_)
      (fun h => absurd hneg h)) (fun tr3 A3 h3 => XR.skip' (by simpa using h3))

    have hgp2 : GpAt A2 G r := spm_gpat_of hgp0 (fun _ _ => by rw [ha2]) (fun _ _ => by rw [ha2])
      (hv2 gN (by decide) (by decide)) (hv2 gR (by decide) (by decide))
    have hF2 : Fresh A2 := spm_fresh_tr hF0 hfp2 he2
    have hOZ2 : OutZero A2 G := spm_outzero_tr hOZ0 (by rw [hfpq2]) (fun j _ => by rw [he2])
    have hDZ2 : DZ A2 := by rw [DZ, ha2]; exact hDZ0
    unfold mainCost
    have hb : ((fpOf A2 + G.n + (prepG G r).arcs.length + tcap (prepG G r) + 2 : ℕ) : ℤ) * 200 <
        2 ^ (W - 1) := by
      refine lt_of_le_of_lt ?_ hB1
      have : fpOf A2 ≤ cP * (G.n + G.arcs.length + 1) := by rw [hfpq2]; exact hfp0
      have h2 : (fpOf A2 + G.n + (prepG G r).arcs.length + tcap (prepG G r) + 2 : ℕ) ≤
          cP * (G.n + G.arcs.length + 1) + G.n + (prepG G r).arcs.length + tcap (prepG G r) + 2 := by
        omega
      have h3 : ((fpOf A2 + G.n + (prepG G r).arcs.length + tcap (prepG G r) + 2 : ℕ) : ℤ) ≤
          ((cP * (G.n + G.arcs.length + 1) + G.n + (prepG G r).arcs.length +
            tcap (prepG G r) + 2 : ℕ) : ℤ) := by exact_mod_cast h2
      linarith
    refine XR.seqs_cons0 (spm_init hW G r hG hrn A2 hgp2 hF2.1 hb) (fun A3 hA3 => ?_)
    obtain ⟨ha3, he3, hfp3, hbv3, hbp3, hbl3, hv3⟩ := hA3
    have hv3' : ∀ x : Fin NV, x = gN ∨ x = gR → A3.v x = A2.v x := by
      rintro x (rfl | rfl) <;> exact hv3 _ (by decide) (by decide) (by decide) (by decide) (by decide)
    have hfpq3 : fpOf A3 = fpOf A2 + 1 := by
      unfold fpOf; rw [hfp3]; have := hF2.1; omega
    have hgp3 : GpAt A3 G r := spm_gpat_of hgp2 (fun _ _ => by rw [ha3]) (fun _ _ => by rw [ha3])
      (hv3' gN (Or.inl rfl)) (hv3' gR (Or.inr rfl))
    have hF3 : Fresh A3 := by
      refine ⟨by rw [hfp3]; have := hF2.1; omega, fun j hj => ?_⟩
      rw [hfpq3] at hj
      rw [he3, Function.update_apply, if_neg (by omega)]; exact hF2.2 j (by omega)
    have hOZ3 : OutZero A3 G := spm_outzero_tr hOZ2 (by rw [hfpq3]; omega)
      (fun j hj => by rw [he3, Function.update_apply, if_neg (by omega)])
    have hDZ3 : DZ A3 := by rw [DZ, ha3]; exact hDZ2
    have hInc3 : IncAt A3 (initCand (prepG G r) r) := by
      refine ⟨by rw [hbv3]; rfl, by rw [hbl3]; rfl, by rw [hbp3]; exact hF2.1, ?_, fun j hj => ?_⟩
      · simp only [initCand, List.length_singleton]; rw [hbp3, hfpq3]; unfold fpOf; omega
      · simp only [initCand, List.length_singleton] at hj
        have hj0 : j = 0 := by omega
        subst hj0
        rw [he3, hbp3]; simp [fpOf]; rfl
    have hInit : (initCand (prepG G r) r).1 ≤ tcap G :=
      le_trans (spm_icut_le _ _) (htc hre)
    have hfpA3 : fpOf A3 ≤ cP * (G.n + G.arcs.length + 1) + 1 := by rw [hfpq3, hfpq2]; omega
    rw [← spm_Stot] at hB2 hB3
    refine XR.seqs_cons (XR.mono (spm_loop (O := O) hW hS G r T hG hrn hO hre hT hwS hbb hnr A3 hgp3 hF3
      hDZ3 hOZ3 hInc3 hInit hW3 hNle
      (lt_of_le_of_lt (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (by omega)) _) hB2)
      (spm_valB_mono hB3 (by omega))) (le_of_eq (by rw [spm_Stot])) (fun _ _ h => h))
      (fun tr4 A4 hA4 => ?_)
    obtain ⟨htr4, hgp4, hF4, hDZ4, hOZ4, hInc4, -, -, -, hfa4, hfb4⟩ := hA4
    rw [spm_soPre_cands] at hInc4
    rw [spm_soPre_trace] at htr4
    refine XR.seqs_cons (hFn W O G r (bestS O PT W G r) A4 hG hrn hgp4 hF4 hOZ4 hInc4 (hcand hre)
      (spm_valB_mono hB3 (by omega))) (fun tr5 A5 hA5 => XR.skip' ?_)
    obtain ⟨rfl, he5⟩ := hA5
    rw [MainPost, if_pos hre]
    refine ⟨by simp [htr4], fun v hv => ?_⟩
    rw [he5, if_pos ⟨by omega, by omega⟩]
    simp
  · rw [if_neg hre] at hA0
    simp only [if_neg hre]
    obtain ⟨hL0, he0⟩ := hA0
    have hpos : ¬ A2.v mI < 0 := by rw [hI2, hL0]; norm_num
    refine XR.seqs_cons (XR.ite hW (by rw [hI2, hL0]; exact spi_InR_zero) (fun h => absurd h hpos)
      (fun _ => XR.skip' (P := fun tr A => MainPost O PT W G r tr A) ?_))
      (fun tr3 A3 h3 => XR.skip' (by simpa using h3))
    rw [MainPost, if_neg hre]
    exact ⟨rfl, fun v hv => by rw [he2]; exact he0 v hv⟩

end ChenCapacityTerminals.Exact.SP.SPM


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SP.SPM

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.SP ChenCapacityTerminals.Exact.SPI
  ChenCapacityTerminals.Exact.HV

def TfHypM (PT : List TrulySubcubicAPSP.Instr) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ wT : ℕ, ∀ (G : IntegerInput) (r W : ℕ) (T : ℕ → ℕ),
    G.Valid → r < G.n → reachSet G r = Finset.range G.n → Monotone T → wT ≤ W →
    (wT * (G.n + G.arcs.length + tcap G + T G.n + 2)) ^ 20 < 2 ^ (W - 4) →
    (∀ i ≤ nScales (prepG G r), ∀ d, 1 ≤ d → d ≤ G.n →
      ∃ ticks m, ticks ≤ T d ∧ BBRun PT W (prepG G r) r (2 ^ i) d ticks m) →
    TfOK (prepG G r) r C (tfOf PT W (prepG G r) r)

theorem spm_inputWords_length (G : IntegerInput) (r : ℕ) :
    (inputWords G (some r)).length = inLen G := by
  simp only [inputWords, arcWords, List.length_append, List.length_flatMap, inLen]
  simp only [List.length_cons, List.length_nil, List.map_const', List.sum_replicate, smul_eq_mul]
  ring

theorem spm_valB_of {W : ℕ} {G : IntegerInput} {FP K1 Y wB : ℕ} (hFP : FP ≤ K1 * Y ^ 5)
    (hY : G.n + G.arcs.length + tcap G + 2 ≤ Y) (hw : 2 ^ 20 * (K1 + 1) ≤ wB) (hY1 : 1 ≤ Y)
    (hW : (wB * Y) ^ 20 < 2 ^ (W - 4)) : ValB W G FP := by
  unfold ValB
  have hY5 : 1 ≤ Y ^ 5 := Nat.one_le_pow _ _ hY1
  have hw0 : 0 < 2 ^ 20 * (K1 + 1) := by positivity
  have hw1 : 1 ≤ wB := by omega
  have h1 : FP + 1 ≤ (K1 + 1) * Y ^ 5 := by nlinarith
  have h2 : (G.n + G.arcs.length + tcap G + 2) ^ 6 ≤ Y ^ 6 := Nat.pow_le_pow_left hY 6
  have h3 : wB ≤ wB ^ 20 := by
    calc wB = wB ^ 1 := (pow_one _).symm
      _ ≤ wB ^ 20 := Nat.pow_le_pow_right hw1 (by norm_num)
  have h4 : Y ^ 11 ≤ Y ^ 20 := Nat.pow_le_pow_right hY1 (by norm_num)
  have h5 : (2 : ℕ) ^ (W - 4) ≤ 2 ^ (W - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  calc 2 ^ 20 * (FP + 1) * (G.n + G.arcs.length + tcap G + 2) ^ 6
      ≤ 2 ^ 20 * ((K1 + 1) * Y ^ 5) * Y ^ 6 := by gcongr
    _ = (2 ^ 20 * (K1 + 1)) * Y ^ 11 := by ring
    _ ≤ wB * Y ^ 11 := by gcongr
    _ ≤ wB ^ 20 * Y ^ 20 := Nat.mul_le_mul h3 h4
    _ = (wB * Y) ^ 20 := by ring
    _ < 2 ^ (W - 1) := lt_of_lt_of_le hW h5

theorem spm_stg_sched (O : IntegerQuery → IntegerAnswer) (PT : List TrulySubcubicAPSP.Instr)
    (W : ℕ) (G : IntegerInput) (r : ℕ) : nScales (prepG G r) + 1 ≤ (schedOf O PT W G r).stg := by
  rw [schedOf, spm_schedAll_eq]
  have := spm_stg_ge ((List.range (nScales (prepG G r) + 1)).map fun i =>
      scaleOut O (tfOf PT W (prepG G r) r (2 ^ i)) (prepG G r) r (2 ^ i))
    (fun so hso => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hso
      exact spm_scale_stg _ _ _ _ _)
  simpa using this

theorem spm_v0_lt (G : IntegerInput) (r : ℕ) (hG : G.Valid) : v0 r < G.n := by
  have := hG.1; unfold v0; split_ifs <;> omega

theorem spm_best (hv : SchedValid) (hpc : PrepCorrect) (O : IntegerQuery → IntegerAnswer)
    (PT : List TrulySubcubicAPSP.Instr) (W : ℕ) (G : IntegerInput) (r : ℕ) (C : ℝ)
    (hO : LawfulWordOracle O) (hG : G.Valid) (hr : r < G.n) (hre : reachSet G r = Finset.range G.n)
    (hTf : TfOK (prepG G r) r C (tfOf PT W (prepG G r) r)) :
    (bestS O PT W G r).2.length ≤ G.n ∧ ∀ v ∈ (bestS O PT W G r).2, v < G.n := by
  obtain ⟨-, hc⟩ := hv O G r (prepG G r) C _ hO hG hr (hpc G r hG hr hre) hTf
  rcases spm_bestOf_mem (schedOf O PT W G r).cands (initCand (prepG G r) r) with h | h
  · rw [bestS, h]
    have := spm_v0_lt G r hG
    refine ⟨by simp [initCand]; have := hG.1; omega, fun v hv => ?_⟩
    simp [initCand] at hv; omega
  · obtain ⟨_, h1, h2⟩ := hc _ h
    exact ⟨h1, h2⟩

end ChenCapacityTerminals.Exact.SP.SPM


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SP.SPM

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.SP ChenCapacityTerminals.Exact.SPI
  ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.HL

theorem spm_final (PT : List TrulySubcubicAPSP.Instr) (pre sc fin : HS) (h1 : PrepSpec pre)
    (h2 : ScaleSpec PT sc) (h3 : FinalSpec fin) (hs : SchedCount) (hv : SchedValid)
    (hpc : PrepCorrect) (hTf : TfHypM PT) : ImplOK PT := by
  obtain ⟨cP, hP⟩ := spm_prepAt h1
  obtain ⟨cS, wS, hS⟩ := spm_scaleAt h2
  obtain ⟨cF, hFn⟩ := spm_finAt h3
  obtain ⟨C, hC, wT, hTfa⟩ := hTf
  obtain ⟨Kn, hKn⟩ := spm_poly hs hpc hv C hC
  refine ⟨Stmt.prog hcfg (mainProg pre sc fin).compile, cP + 2 * cF + 2 * cS + 1000,
    wS + wT + 1048576 * (cP + 1 + cS * Kn + 1) * (wS + 1) * 200, ?_⟩
  intro G r W T O hG hr hO hT hwB hW20 hbb
  obtain ⟨K1, hK1⟩ : ∃ K1, K1 = cP + 1 + cS * Kn := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = 1048576 * (K1 + 1) := ⟨_, rfl⟩
  rw [← hK1, ← hE] at hwB hW20
  have hE20 : 2 ^ 20 * (K1 + 1) ≤ E :=
    le_of_le_of_eq (Nat.mul_le_mul_right _ (by norm_num : 2 ^ 20 ≤ 1048576)) hE.symm
  have h600 : 600 * (K1 + 1) ≤ E :=
    le_of_le_of_eq (Nat.mul_le_mul_right _ (by norm_num : 600 ≤ 1048576)) hE.symm
  set wB := wS + wT + E * (wS + 1) * 200 with hwBdef
  set Y := G.n + G.arcs.length + tcap G + T G.n + 2 with hYdef
  have hEwB : E * (wS + 1) * 200 ≤ wB := by rw [hwBdef]; exact Nat.le_add_left _ _
  have hEE : E ≤ E * (wS + 1) * 200 := by
    rw [mul_assoc]; exact Nat.le_mul_of_pos_right _ (by positivity)
  have hw20 : 2 ^ 20 * (K1 + 1) ≤ wB := le_trans hE20 (le_trans hEE hEwB)
  have hw600 : 600 * (K1 + 1) ≤ wB := le_trans h600 (le_trans hEE hEwB)
  have hwS' : wS * (K1 + 1) ≤ wB := by
    have h1 : wS * (K1 + 1) ≤ (wS + 1) * (K1 + 1) := Nat.mul_le_mul_right _ (by omega)
    have h2 : (wS + 1) * (K1 + 1) ≤ (wS + 1) * E :=
      Nat.mul_le_mul_left _ (le_trans (by omega) h600)
    have h3 : (wS + 1) * E ≤ E * (wS + 1) * 200 := by
      rw [mul_comm (wS + 1) E]; exact Nat.le_mul_of_pos_right _ (by positivity)
    omega
  have hwT : wT ≤ wB := by rw [hwBdef]; omega
  have hwS : wS ≤ W := le_trans (by rw [hwBdef]; omega) hwB
  have hwB1 : 1 ≤ wB := le_trans (by omega) hw600
  clear_value wB
  have hn2 := hG.1
  have hY2 : 2 ≤ Y := by omega
  have hY1 : 1 ≤ Y := by omega
  have hY5 : 1 ≤ Y ^ 5 := Nat.one_le_pow _ _ hY1
  have hYY : Y ≤ wB * Y := Nat.le_mul_of_pos_left _ hwB1
  have hW25 : 25 ≤ W := by
    have h1 : 2 ^ 20 ≤ (wB * Y) ^ 20 := Nat.pow_le_pow_left (by omega) 20
    have h2 : 2 ^ 20 < 2 ^ (W - 4) := lt_of_le_of_lt h1 hW20
    have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h2
    omega
  have hW1 : 1 ≤ W := by omega
  have hWle : (2 : ℕ) ^ (W - 4) ≤ 2 ^ (W - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hYlt : Y < 2 ^ (W - 4) := by
    have : Y ≤ (wB * Y) ^ 20 := by
      calc Y = Y ^ 1 := (pow_one _).symm
        _ ≤ Y ^ 20 := Nat.pow_le_pow_right hY1 (by norm_num)
        _ ≤ (wB * Y) ^ 20 := Nat.pow_le_pow_left hYY 20
    omega
  have hYle5 : Y ≤ Y ^ 5 := Nat.le_self_pow (by norm_num) Y
  have hwBp : wB ≤ wB ^ 20 := by
    calc wB = wB ^ 1 := (pow_one _).symm
      _ ≤ wB ^ 20 := Nat.pow_le_pow_right hwB1 (by norm_num)
  have hY520 : Y ^ 5 ≤ Y ^ 20 := Nat.pow_le_pow_right hY1 (by norm_num)
  clear_value Y

  have hFP0 : cP * (G.n + G.arcs.length + 1) ≤ K1 * Y ^ 5 := by
    have : cP * (G.n + G.arcs.length + 1) ≤ cP * Y ^ 5 :=
      Nat.mul_le_mul_left _ (le_trans (by omega) hYle5)
    have : cP * Y ^ 5 ≤ K1 * Y ^ 5 := Nat.mul_le_mul_right _ (by omega)
    omega
  have hB0 : ValB W G (cP * (G.n + G.arcs.length + 1)) :=
    spm_valB_of hFP0 (by omega) hw20 hY1 hW20

  have hR : reachSet G r = Finset.range G.n →
      TfOK (prepG G r) r C (tfOf PT W (prepG G r) r) ∧
      schedCost (schedOf O PT W G r) T (msz (prepG G r)) (nScales (prepG G r)) ≤ Kn * Y ^ 5 ∧
      PrepOK G r (prepG G r) := by
    intro hre
    have hT20 : (wT * (G.n + G.arcs.length + tcap G + T G.n + 2)) ^ 20 < 2 ^ (W - 4) := by
      rw [← hYdef]
      exact lt_of_le_of_lt (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hwT) 20) hW20
    have hTfOK := hTfa G r W T hG hr hre hT (le_trans hwT hwB) hT20 hbb
    have hK := hKn O G r _ T hO hG hr hre hTfOK hT
    rw [← hYdef] at hK
    exact ⟨hTfOK, hK, hpc G r hG hr hre⟩
  have hFPm : reachSet G r = Finset.range G.n →
      cP * (G.n + G.arcs.length + 1) + 1 +
        cS * schedCost (schedOf O PT W G r) T (msz (prepG G r)) (nScales (prepG G r)) ≤
        K1 * Y ^ 5 := by
    intro hre
    have h := (hR hre).2.1
    have : cS * schedCost (schedOf O PT W G r) T (msz (prepG G r)) (nScales (prepG G r)) ≤
        cS * (Kn * Y ^ 5) := Nat.mul_le_mul_left _ h
    have e : K1 * Y ^ 5 = cP * Y ^ 5 + Y ^ 5 + cS * (Kn * Y ^ 5) := by rw [hK1]; ring
    have : cP * (G.n + G.arcs.length + 1) ≤ cP * Y ^ 5 :=
      Nat.mul_le_mul_left _ (le_trans (by omega) hYle5)
    omega
  have hm'm := spm_prep_len G r
  have hrun := spm_main_run (O := O) hW1 hP hS hFn G r T hG hr hO hT hwS (fun _ => hbb)
    (fun hre i hi d hd1 hd2 hmem => by
      have := ((hR hre).1 i hi d hd1 hd2).1 hmem
      simp at this) hB0
    (fun hre => by
      have htc := (hR hre).2.2.2.2.2.2
      have h := hFPm hre
      have hb : cP * (G.n + G.arcs.length + 1) + G.n + (prepG G r).arcs.length +
          tcap (prepG G r) + 2 ≤ (K1 + 3) * Y ^ 5 := by
        have : (prepG G r).arcs.length ≤ G.arcs.length := hm'm
        have e : (K1 + 3) * Y ^ 5 = K1 * Y ^ 5 + 3 * Y ^ 5 := by ring
        omega
      have hb2 : (K1 + 3) * Y ^ 5 * 200 < 2 ^ (W - 1) := by
        have hw : (K1 + 3) * 200 ≤ wB := le_trans (by omega) hw600
        calc (K1 + 3) * Y ^ 5 * 200 = ((K1 + 3) * 200) * Y ^ 5 := by ring
          _ ≤ wB ^ 20 * Y ^ 20 := Nat.mul_le_mul (le_trans hw hwBp) hY520
          _ = (wB * Y) ^ 20 := by ring
          _ < 2 ^ (W - 1) := lt_of_lt_of_le hW20 hWle
      have h3 : (cP * (G.n + G.arcs.length + 1) + G.n + (prepG G r).arcs.length +
          tcap (prepG G r) + 2) * 200 < 2 ^ (W - 1) :=
        lt_of_le_of_lt (Nat.mul_le_mul_right _ hb) hb2
      exact_mod_cast h3)
    (fun hre => by
      have h := hFPm hre
      have h1 : cP * (G.n + G.arcs.length + 1) + 1 +
          cS * schedCost (schedOf O PT W G r) T (msz (prepG G r)) (nScales (prepG G r)) +
          G.n + G.arcs.length + T G.n + 2 ≤ (K1 + 1) * Y ^ 5 := by
        have e : (K1 + 1) * Y ^ 5 = K1 * Y ^ 5 + Y ^ 5 := by ring
        omega
      have hw := hwS'
      refine lt_of_le_of_lt ?_ hW20
      calc (wS * (cP * (G.n + G.arcs.length + 1) + 1 +
            cS * schedCost (schedOf O PT W G r) T (msz (prepG G r)) (nScales (prepG G r)) +
            G.n + G.arcs.length + T G.n + 2)) ^ 4
          ≤ (wS * ((K1 + 1) * Y ^ 5)) ^ 4 := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ h1) 4
        _ = (wS * (K1 + 1)) ^ 4 * Y ^ 20 := by ring
        _ ≤ wB ^ 20 * Y ^ 20 := Nat.mul_le_mul
            (le_trans (Nat.pow_le_pow_left hw 4) (Nat.pow_le_pow_right hwB1 (by norm_num))) le_rfl
        _ = (wB * Y) ^ 20 := by ring)
    (fun hre => spm_valB_of (hFPm hre) (by omega) hw20 hY1 hW20)
    (by
      unfold Win
      have : (2 : ℕ) ^ 8 ≤ 2 ^ (W - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h8 : (2 : ℕ) ^ 8 = 256 := by norm_num
      omega)
    (fun hre => by
      have h1 : nScales (prepG G r) + 1 ≤ Y := by
        have := spm_clog_le (tcap (prepG G r))
        have htc := (hR hre).2.2.2.2.2.2
        simp only [nScales]; omega
      have : nScales (prepG G r) + 1 ≤ 2 ^ (W - 1) := by omega
      exact_mod_cast this)
    (fun hre => (hR hre).2.2.2.2.2.2)
    (fun hre => (spm_best hv hpc O PT W G r C hO hG hr hre (hR hre).1).2)
  obtain ⟨t, tr, A', out, hwr, ht, hpost, hout⟩ := spi_wordrun_XR hW1 hrun
  have hbit : ∀ z : ℤ, (z = 0 ∨ z = 1) → (BitVec.ofInt W z).toNat = z.toNat := by
    intro z hz
    have : (2 : ℤ) ≤ 2 ^ W := by
      have : (2 : ℤ) ^ 1 ≤ 2 ^ W := pow_le_pow_right₀ (by norm_num) hW1
      simpa using this
    exact spi_toNat_nn (by omega) (by omega)
  have hlen := spm_inputWords_length G r
  have hP0 : (G.n + G.arcs.length + 1) * 2 ≤
      (G.n + G.arcs.length + 1) * (Nat.size (G.n + G.arcs.length + tcap G) + 2) :=
    Nat.mul_le_mul_left _ (by omega)
  rw [cC_1] at ht
  by_cases hre : reachSet G r = Finset.range G.n
  · rw [MainPost, if_pos hre] at hpost
    obtain ⟨htr, hbits⟩ := hpost
    obtain ⟨hbl, hbv⟩ := spm_best hv hpc O PT W G r C hO hG hr hre (hR hre).1
    refine ⟨t, out, ?_, fun v hv => ?_, ?_, ?_⟩
    · rw [finalTrace, if_pos hre]; rw [htr] at hwr; exact hwr
    · rw [hlen, hout, hbits v hv, hbit _ (by split_ifs <;> simp)]; split_ifs <;> simp
    · rw [finalShore, if_pos hre]
      ext v
      simp only [wordShore, Finset.mem_filter, Finset.mem_range, hlen]
      constructor
      · rintro ⟨hv, h⟩
        rw [hout, hbits v hv, hbit _ (by split_ifs <;> simp)] at h
        split_ifs at h with hm
        · exact hm
        · simp at h
      · intro hm
        have hv : v < G.n := hbv v (List.mem_toFinset.mp hm)
        refine ⟨hv, ?_⟩
        rw [hout, hbits v hv, if_pos (show v ∈ (bestS O PT W G r).2.toFinset from hm)]
        rw [hbit 1 (by simp)]; rfl
    · rw [finalTrace, if_pos hre, if_pos hre]
      change t ≤ (cP + 2 * cF + 2 * cS + 1000) *
        ((G.n + G.arcs.length + 1) * (Nat.size (G.n + G.arcs.length + tcap G) + 2) +
          flowVolume (schedOf O PT W G r).trace + (schedOf O PT W G r).trace.length +
          ((msz (prepG G r) + 1) * (schedOf O PT W G r).stg +
            ((schedOf O PT W G r).bb.map fun p => bbCost (T p.2) (msz (prepG G r))).sum))
      simp only [if_pos hre, mainCost, max_eq_left (Nat.zero_le _)] at ht
      unfold schedCost at ht
      have hst := spm_stg_sched O PT W G r
      have hm' := spm_prep_len G r
      have hMz : msz (prepG G r) = G.n + (prepG G r).arcs.length := rfl
      have hX1 : (schedOf O PT W G r).stg ≤ (msz (prepG G r) + 1) * (schedOf O PT W G r).stg :=
        Nat.le_mul_of_pos_left _ (by omega)
      have hX2 : msz (prepG G r) + 1 ≤ (msz (prepG G r) + 1) * (schedOf O PT W G r).stg :=
        Nat.le_mul_of_pos_right _ (by omega)
      generalize (msz (prepG G r) + 1) * (schedOf O PT W G r).stg = X at ht hX1 hX2 ⊢
      generalize flowVolume (schedOf O PT W G r).trace = F at ht ⊢
      generalize (schedOf O PT W G r).trace.length = Ln at ht ⊢
      generalize ((schedOf O PT W G r).bb.map
        fun p => bbCost (T p.2) (msz (prepG G r))).sum = Bs at ht ⊢
      rw [Nat.mul_assoc cP] at ht
      generalize (G.n + G.arcs.length + 1) * (Nat.size (G.n + G.arcs.length + tcap G) + 2) = P0
        at ht hP0 ⊢
      have hcF : cF * (G.n + (bestS O PT W G r).2.length + 1) ≤ cF * P0 :=
        Nat.mul_le_mul_left _ (by omega)
      have hcS : cS * (F + Ln + X + Bs + (nScales (prepG G r) + 1)) ≤ cS * (2 * (P0 + F + Ln + (X + Bs))) :=
        Nat.mul_le_mul_left _ (by omega)
      have a1 : cP * P0 ≤ cP * (P0 + F + Ln + (X + Bs)) := Nat.mul_le_mul_left _ (by omega)
      have a2 : cF * P0 ≤ cF * (P0 + F + Ln + (X + Bs)) := Nat.mul_le_mul_left _ (by omega)
      have e : (cP + 2 * cF + 2 * cS + 1000) * (P0 + F + Ln + (X + Bs)) =
          cP * (P0 + F + Ln + (X + Bs)) + 2 * (cF * (P0 + F + Ln + (X + Bs))) +
          cS * (2 * (P0 + F + Ln + (X + Bs))) + 1000 * (P0 + F + Ln + (X + Bs)) := by ring
      rw [e]
      omega
  · rw [MainPost, if_neg hre] at hpost
    obtain ⟨htr, hbits⟩ := hpost
    refine ⟨t, out, ?_, fun v hv => ?_, ?_, ?_⟩
    · rw [finalTrace, if_neg hre]; rw [htr] at hwr; exact hwr
    · rw [hlen, hout, hbits v hv, hbit _ (by split_ifs <;> simp)]; split_ifs <;> simp
    · rw [finalShore, if_neg hre]
      ext v
      simp only [wordShore, Finset.mem_filter, Finset.mem_range, Finset.mem_sdiff, hlen]
      constructor
      · rintro ⟨hv, h⟩
        rw [hout, hbits v hv, hbit _ (by split_ifs <;> simp)] at h
        split_ifs at h with hm
        · simp at h
        · exact ⟨hv, hm⟩
      · rintro ⟨hv, hm⟩
        refine ⟨hv, ?_⟩
        rw [hout, hbits v hv, if_neg hm]
        rw [hbit 1 (by simp)]; rfl
    · rw [finalTrace, if_neg hre, if_neg hre]
      simp only [if_neg hre, max_self] at ht
      simp only [flowVolume, List.map_nil, List.sum_nil, List.length_nil, add_zero]
      rw [Nat.mul_assoc cP] at ht
      generalize (G.n + G.arcs.length + 1) * (Nat.size (G.n + G.arcs.length + tcap G) + 2) = P0
        at ht hP0 ⊢
      have a1 : cP * P0 ≤ cP * P0 := le_rfl
      have e : (cP + 2 * cF + 2 * cS + 1000) * P0 = cP * P0 + (2 * cF + 2 * cS) * P0 + 1000 * P0 := by
        ring
      rw [e]
      omega

end ChenCapacityTerminals.Exact.SP.SPM


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SP.SPM

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.SP ChenCapacityTerminals.Exact.SPI
  ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.HL
  ChenCapacityTerminals.Exact.SP

theorem spm_final2 (PT : List TrulySubcubicAPSP.Instr) (pre sc fin : HS) (h1 : PrepSpec pre)
    (h2 : ScaleSpec PT sc) (h3 : FinalSpec fin) (hs : SchedCount) (hv : SchedValid)
    (hpc : PrepCorrect) (C : ℝ) (hC : 0 < C) : SPG.ImplOK2 PT C := by
  obtain ⟨cP, hP⟩ := spm_prepAt h1
  obtain ⟨cS, wS, hS⟩ := spm_scaleAt h2
  obtain ⟨cF, hFn⟩ := spm_finAt h3
  obtain ⟨wT, hwT0⟩ : ∃ wT : ℕ, wT = 0 := ⟨0, rfl⟩
  obtain ⟨Kn, hKn⟩ := spm_poly hs hpc hv C hC
  refine ⟨Stmt.prog hcfg (mainProg pre sc fin).compile, cP + 2 * cF + 2 * cS + 1000,
    wS + wT + 1048576 * (cP + 1 + cS * Kn + 1) * (wS + 1) * 200, ?_⟩
  intro G r W T O hG hr hO hT hwB hW20 hbb hTfg
  obtain ⟨K1, hK1⟩ : ∃ K1, K1 = cP + 1 + cS * Kn := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = 1048576 * (K1 + 1) := ⟨_, rfl⟩
  rw [← hK1, ← hE] at hwB hW20
  have hE20 : 2 ^ 20 * (K1 + 1) ≤ E :=
    le_of_le_of_eq (Nat.mul_le_mul_right _ (by norm_num : 2 ^ 20 ≤ 1048576)) hE.symm
  have h600 : 600 * (K1 + 1) ≤ E :=
    le_of_le_of_eq (Nat.mul_le_mul_right _ (by norm_num : 600 ≤ 1048576)) hE.symm
  set wB := wS + wT + E * (wS + 1) * 200 with hwBdef
  set Y := G.n + G.arcs.length + tcap G + T G.n + 2 with hYdef
  have hEwB : E * (wS + 1) * 200 ≤ wB := by rw [hwBdef]; exact Nat.le_add_left _ _
  have hEE : E ≤ E * (wS + 1) * 200 := by
    rw [mul_assoc]; exact Nat.le_mul_of_pos_right _ (by positivity)
  have hw20 : 2 ^ 20 * (K1 + 1) ≤ wB := le_trans hE20 (le_trans hEE hEwB)
  have hw600 : 600 * (K1 + 1) ≤ wB := le_trans h600 (le_trans hEE hEwB)
  have hwS' : wS * (K1 + 1) ≤ wB := by
    have h1 : wS * (K1 + 1) ≤ (wS + 1) * (K1 + 1) := Nat.mul_le_mul_right _ (by omega)
    have h2 : (wS + 1) * (K1 + 1) ≤ (wS + 1) * E :=
      Nat.mul_le_mul_left _ (le_trans (by omega) h600)
    have h3 : (wS + 1) * E ≤ E * (wS + 1) * 200 := by
      rw [mul_comm (wS + 1) E]; exact Nat.le_mul_of_pos_right _ (by positivity)
    omega
  have hwT : wT ≤ wB := by rw [hwBdef]; omega
  have hwS : wS ≤ W := le_trans (by rw [hwBdef]; omega) hwB
  have hwB1 : 1 ≤ wB := le_trans (by omega) hw600
  clear_value wB
  have hn2 := hG.1
  have hY2 : 2 ≤ Y := by omega
  have hY1 : 1 ≤ Y := by omega
  have hY5 : 1 ≤ Y ^ 5 := Nat.one_le_pow _ _ hY1
  have hYY : Y ≤ wB * Y := Nat.le_mul_of_pos_left _ hwB1
  have hW25 : 25 ≤ W := by
    have h1 : 2 ^ 20 ≤ (wB * Y) ^ 20 := Nat.pow_le_pow_left (by omega) 20
    have h2 : 2 ^ 20 < 2 ^ (W - 4) := lt_of_le_of_lt h1 hW20
    have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h2
    omega
  have hW1 : 1 ≤ W := by omega
  have hWle : (2 : ℕ) ^ (W - 4) ≤ 2 ^ (W - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hYlt : Y < 2 ^ (W - 4) := by
    have : Y ≤ (wB * Y) ^ 20 := by
      calc Y = Y ^ 1 := (pow_one _).symm
        _ ≤ Y ^ 20 := Nat.pow_le_pow_right hY1 (by norm_num)
        _ ≤ (wB * Y) ^ 20 := Nat.pow_le_pow_left hYY 20
    omega
  have hYle5 : Y ≤ Y ^ 5 := Nat.le_self_pow (by norm_num) Y
  have hwBp : wB ≤ wB ^ 20 := by
    calc wB = wB ^ 1 := (pow_one _).symm
      _ ≤ wB ^ 20 := Nat.pow_le_pow_right hwB1 (by norm_num)
  have hY520 : Y ^ 5 ≤ Y ^ 20 := Nat.pow_le_pow_right hY1 (by norm_num)
  clear_value Y

  have hFP0 : cP * (G.n + G.arcs.length + 1) ≤ K1 * Y ^ 5 := by
    have : cP * (G.n + G.arcs.length + 1) ≤ cP * Y ^ 5 :=
      Nat.mul_le_mul_left _ (le_trans (by omega) hYle5)
    have : cP * Y ^ 5 ≤ K1 * Y ^ 5 := Nat.mul_le_mul_right _ (by omega)
    omega
  have hB0 : ValB W G (cP * (G.n + G.arcs.length + 1)) :=
    spm_valB_of hFP0 (by omega) hw20 hY1 hW20

  have hR : reachSet G r = Finset.range G.n →
      TfOK (prepG G r) r C (tfOf PT W (prepG G r) r) ∧
      schedCost (schedOf O PT W G r) T (msz (prepG G r)) (nScales (prepG G r)) ≤ Kn * Y ^ 5 ∧
      PrepOK G r (prepG G r) := by
    intro hre
    have hTfOK := hTfg hre
    have hK := hKn O G r _ T hO hG hr hre hTfOK hT
    rw [← hYdef] at hK
    exact ⟨hTfOK, hK, hpc G r hG hr hre⟩
  have hFPm : reachSet G r = Finset.range G.n →
      cP * (G.n + G.arcs.length + 1) + 1 +
        cS * schedCost (schedOf O PT W G r) T (msz (prepG G r)) (nScales (prepG G r)) ≤
        K1 * Y ^ 5 := by
    intro hre
    have h := (hR hre).2.1
    have : cS * schedCost (schedOf O PT W G r) T (msz (prepG G r)) (nScales (prepG G r)) ≤
        cS * (Kn * Y ^ 5) := Nat.mul_le_mul_left _ h
    have e : K1 * Y ^ 5 = cP * Y ^ 5 + Y ^ 5 + cS * (Kn * Y ^ 5) := by rw [hK1]; ring
    have : cP * (G.n + G.arcs.length + 1) ≤ cP * Y ^ 5 :=
      Nat.mul_le_mul_left _ (le_trans (by omega) hYle5)
    omega
  have hm'm := spm_prep_len G r
  have hrun := spm_main_run (O := O) hW1 hP hS hFn G r T hG hr hO hT hwS hbb
    (fun hre i hi d hd1 hd2 hmem => by
      have := ((hR hre).1 i hi d hd1 hd2).1 hmem
      simp at this) hB0
    (fun hre => by
      have htc := (hR hre).2.2.2.2.2.2
      have h := hFPm hre
      have hb : cP * (G.n + G.arcs.length + 1) + G.n + (prepG G r).arcs.length +
          tcap (prepG G r) + 2 ≤ (K1 + 3) * Y ^ 5 := by
        have : (prepG G r).arcs.length ≤ G.arcs.length := hm'm
        have e : (K1 + 3) * Y ^ 5 = K1 * Y ^ 5 + 3 * Y ^ 5 := by ring
        omega
      have hb2 : (K1 + 3) * Y ^ 5 * 200 < 2 ^ (W - 1) := by
        have hw : (K1 + 3) * 200 ≤ wB := le_trans (by omega) hw600
        calc (K1 + 3) * Y ^ 5 * 200 = ((K1 + 3) * 200) * Y ^ 5 := by ring
          _ ≤ wB ^ 20 * Y ^ 20 := Nat.mul_le_mul (le_trans hw hwBp) hY520
          _ = (wB * Y) ^ 20 := by ring
          _ < 2 ^ (W - 1) := lt_of_lt_of_le hW20 hWle
      have h3 : (cP * (G.n + G.arcs.length + 1) + G.n + (prepG G r).arcs.length +
          tcap (prepG G r) + 2) * 200 < 2 ^ (W - 1) :=
        lt_of_le_of_lt (Nat.mul_le_mul_right _ hb) hb2
      exact_mod_cast h3)
    (fun hre => by
      have h := hFPm hre
      have h1 : cP * (G.n + G.arcs.length + 1) + 1 +
          cS * schedCost (schedOf O PT W G r) T (msz (prepG G r)) (nScales (prepG G r)) +
          G.n + G.arcs.length + T G.n + 2 ≤ (K1 + 1) * Y ^ 5 := by
        have e : (K1 + 1) * Y ^ 5 = K1 * Y ^ 5 + Y ^ 5 := by ring
        omega
      have hw := hwS'
      refine lt_of_le_of_lt ?_ hW20
      calc (wS * (cP * (G.n + G.arcs.length + 1) + 1 +
            cS * schedCost (schedOf O PT W G r) T (msz (prepG G r)) (nScales (prepG G r)) +
            G.n + G.arcs.length + T G.n + 2)) ^ 4
          ≤ (wS * ((K1 + 1) * Y ^ 5)) ^ 4 := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ h1) 4
        _ = (wS * (K1 + 1)) ^ 4 * Y ^ 20 := by ring
        _ ≤ wB ^ 20 * Y ^ 20 := Nat.mul_le_mul
            (le_trans (Nat.pow_le_pow_left hw 4) (Nat.pow_le_pow_right hwB1 (by norm_num))) le_rfl
        _ = (wB * Y) ^ 20 := by ring)
    (fun hre => spm_valB_of (hFPm hre) (by omega) hw20 hY1 hW20)
    (by
      unfold Win
      have : (2 : ℕ) ^ 8 ≤ 2 ^ (W - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h8 : (2 : ℕ) ^ 8 = 256 := by norm_num
      omega)
    (fun hre => by
      have h1 : nScales (prepG G r) + 1 ≤ Y := by
        have := spm_clog_le (tcap (prepG G r))
        have htc := (hR hre).2.2.2.2.2.2
        simp only [nScales]; omega
      have : nScales (prepG G r) + 1 ≤ 2 ^ (W - 1) := by omega
      exact_mod_cast this)
    (fun hre => (hR hre).2.2.2.2.2.2)
    (fun hre => (spm_best hv hpc O PT W G r C hO hG hr hre (hR hre).1).2)
  obtain ⟨t, tr, A', out, hwr, ht, hpost, hout⟩ := spi_wordrun_XR hW1 hrun
  have hbit : ∀ z : ℤ, (z = 0 ∨ z = 1) → (BitVec.ofInt W z).toNat = z.toNat := by
    intro z hz
    have : (2 : ℤ) ≤ 2 ^ W := by
      have : (2 : ℤ) ^ 1 ≤ 2 ^ W := pow_le_pow_right₀ (by norm_num) hW1
      simpa using this
    exact spi_toNat_nn (by omega) (by omega)
  have hlen := spm_inputWords_length G r
  have hP0 : (G.n + G.arcs.length + 1) * 2 ≤
      (G.n + G.arcs.length + 1) * (Nat.size (G.n + G.arcs.length + tcap G) + 2) :=
    Nat.mul_le_mul_left _ (by omega)
  rw [cC_1] at ht
  by_cases hre : reachSet G r = Finset.range G.n
  · rw [MainPost, if_pos hre] at hpost
    obtain ⟨htr, hbits⟩ := hpost
    obtain ⟨hbl, hbv⟩ := spm_best hv hpc O PT W G r C hO hG hr hre (hR hre).1
    refine ⟨t, out, ?_, fun v hv => ?_, ?_, ?_⟩
    · rw [finalTrace, if_pos hre]; rw [htr] at hwr; exact hwr
    · rw [hlen, hout, hbits v hv, hbit _ (by split_ifs <;> simp)]; split_ifs <;> simp
    · rw [finalShore, if_pos hre]
      ext v
      simp only [wordShore, Finset.mem_filter, Finset.mem_range, hlen]
      constructor
      · rintro ⟨hv, h⟩
        rw [hout, hbits v hv, hbit _ (by split_ifs <;> simp)] at h
        split_ifs at h with hm
        · exact hm
        · simp at h
      · intro hm
        have hv : v < G.n := hbv v (List.mem_toFinset.mp hm)
        refine ⟨hv, ?_⟩
        rw [hout, hbits v hv, if_pos (show v ∈ (bestS O PT W G r).2.toFinset from hm)]
        rw [hbit 1 (by simp)]; rfl
    · rw [finalTrace, if_pos hre, if_pos hre]
      change t ≤ (cP + 2 * cF + 2 * cS + 1000) *
        ((G.n + G.arcs.length + 1) * (Nat.size (G.n + G.arcs.length + tcap G) + 2) +
          flowVolume (schedOf O PT W G r).trace + (schedOf O PT W G r).trace.length +
          ((msz (prepG G r) + 1) * (schedOf O PT W G r).stg +
            ((schedOf O PT W G r).bb.map fun p => bbCost (T p.2) (msz (prepG G r))).sum))
      simp only [if_pos hre, mainCost, max_eq_left (Nat.zero_le _)] at ht
      unfold schedCost at ht
      have hst := spm_stg_sched O PT W G r
      have hm' := spm_prep_len G r
      have hMz : msz (prepG G r) = G.n + (prepG G r).arcs.length := rfl
      have hX1 : (schedOf O PT W G r).stg ≤ (msz (prepG G r) + 1) * (schedOf O PT W G r).stg :=
        Nat.le_mul_of_pos_left _ (by omega)
      have hX2 : msz (prepG G r) + 1 ≤ (msz (prepG G r) + 1) * (schedOf O PT W G r).stg :=
        Nat.le_mul_of_pos_right _ (by omega)
      generalize (msz (prepG G r) + 1) * (schedOf O PT W G r).stg = X at ht hX1 hX2 ⊢
      generalize flowVolume (schedOf O PT W G r).trace = F at ht ⊢
      generalize (schedOf O PT W G r).trace.length = Ln at ht ⊢
      generalize ((schedOf O PT W G r).bb.map
        fun p => bbCost (T p.2) (msz (prepG G r))).sum = Bs at ht ⊢
      rw [Nat.mul_assoc cP] at ht
      generalize (G.n + G.arcs.length + 1) * (Nat.size (G.n + G.arcs.length + tcap G) + 2) = P0
        at ht hP0 ⊢
      have hcF : cF * (G.n + (bestS O PT W G r).2.length + 1) ≤ cF * P0 :=
        Nat.mul_le_mul_left _ (by omega)
      have hcS : cS * (F + Ln + X + Bs + (nScales (prepG G r) + 1)) ≤ cS * (2 * (P0 + F + Ln + (X + Bs))) :=
        Nat.mul_le_mul_left _ (by omega)
      have a1 : cP * P0 ≤ cP * (P0 + F + Ln + (X + Bs)) := Nat.mul_le_mul_left _ (by omega)
      have a2 : cF * P0 ≤ cF * (P0 + F + Ln + (X + Bs)) := Nat.mul_le_mul_left _ (by omega)
      have e : (cP + 2 * cF + 2 * cS + 1000) * (P0 + F + Ln + (X + Bs)) =
          cP * (P0 + F + Ln + (X + Bs)) + 2 * (cF * (P0 + F + Ln + (X + Bs))) +
          cS * (2 * (P0 + F + Ln + (X + Bs))) + 1000 * (P0 + F + Ln + (X + Bs)) := by ring
      rw [e]
      omega
  · rw [MainPost, if_neg hre] at hpost
    obtain ⟨htr, hbits⟩ := hpost
    refine ⟨t, out, ?_, fun v hv => ?_, ?_, ?_⟩
    · rw [finalTrace, if_neg hre]; rw [htr] at hwr; exact hwr
    · rw [hlen, hout, hbits v hv, hbit _ (by split_ifs <;> simp)]; split_ifs <;> simp
    · rw [finalShore, if_neg hre]
      ext v
      simp only [wordShore, Finset.mem_filter, Finset.mem_range, Finset.mem_sdiff, hlen]
      constructor
      · rintro ⟨hv, h⟩
        rw [hout, hbits v hv, hbit _ (by split_ifs <;> simp)] at h
        split_ifs at h with hm
        · simp at h
        · exact ⟨hv, hm⟩
      · rintro ⟨hv, hm⟩
        refine ⟨hv, ?_⟩
        rw [hout, hbits v hv, if_neg hm]
        rw [hbit 1 (by simp)]; rfl
    · rw [finalTrace, if_neg hre, if_neg hre]
      simp only [if_neg hre, max_self] at ht
      simp only [flowVolume, List.map_nil, List.sum_nil, List.length_nil, add_zero]
      rw [Nat.mul_assoc cP] at ht
      generalize (G.n + G.arcs.length + 1) * (Nat.size (G.n + G.arcs.length + tcap G) + 2) = P0
        at ht hP0 ⊢
      have a1 : cP * P0 ≤ cP * P0 := le_rfl
      have e : (cP + 2 * cF + 2 * cS + 1000) * P0 = cP * P0 + (2 * cF + 2 * cS) * P0 + 1000 * P0 := by
        ring
      rw [e]
      omega

end ChenCapacityTerminals.Exact.SP.SPM


end



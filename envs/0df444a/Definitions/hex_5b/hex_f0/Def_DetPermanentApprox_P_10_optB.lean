-- Prove2me | Definitions.hex_5b.hex_f0.Def_DetPermanentApprox_P_10_optB
-- name    : DetPermanentApprox_P_10_optB
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T21:06:51.928781+00:00
-- url     : https://prove2.me/theorems/5bf00cbf-d7bf-4a65-bed8-a969421b63fe
-- title:
--   Phase B on the real RAM, part 3: rounds, loop and initialisation
-- statement:
--   The specification of one full round of phase B and of the whole iteration (the state after $k$ rounds represents the $k$-th iterate of `optStep`), the final output $=\,$`optValue`, and dyadic/box bounds on the iterates.
--
--   **Formalization Note** This file is part of a verified library (proofs included) for the real-RAM implementation of the algorithm behind Theorem 1.1.
-- source:
--   Infrastructure for Dong–Jain, STOC 2027 #704, Theorem 1.1

import Definitions.hex_6f.hex_86.Def_DetPermanentApprox_P_05_ramoptB
import Definitions.hex_88.hex_ff.Def_DetPermanentApprox_P_06_algeval
import Definitions.hex_ea.hex_85.Def_DetPermanentApprox_P_04_ramoptA

-- ===== Sol_BGLUE_opt_branch =====
section

/-!
RAMOPT: the gradient/record stage of a round, `ifle 219 (none-branch) (correction branch)`.
The surrogate evaluation (`evalSub`) and the exponential (`expSub`) are abstract subprograms with
assumed specifications `EvalSpec` / `ExpSpec`.
-/

namespace DetPermanentApprox.RAM
open SmaleNinth Stmt Function DetPermanentApprox.Main

noncomputable section

variable {n : ℕ}

/-- Frame of an abstract subprogram: registers `< 300` other than `out` and pointers `< 300`
unchanged; arrays `k < 6` other than those in `wa` unchanged. -/
def SubFr (σ1 σ : St) (out : ℕ) (wa : ℕ → Prop) : Prop :=
  (∀ r, r < 300 → r ≠ out → σ.regs r = σ1.regs r) ∧ (∀ q, q < 300 → σ.ptrs q = σ1.ptrs q) ∧
  ∀ k i, k < 6 → ¬ wa k → σ.mem (addr k i) = σ1.mem (addr k i)

/-- Assumed specification of the surrogate evaluation: value in register 250, vertex
derivatives in array 4. -/
def EvalSpec (okR : ℝ → Prop) (okP : ℤ → Prop) (evalSub : Stmt) (C : Matrix (Fin n) (Fin n) ℚ)
    (s : ℕ) (Xok : (Vertex n → ℚ) → Prop) (Teval : ℕ) : Prop :=
  ∀ x, Xok x → ∀ σ1, RegBound okR okP σ1 → CRep n 0 1 C σ1.mem → XRep n 2 x σ1.mem →
    σ1.ptrs 200 = n → σ1.ptrs 201 = 2 * n →
    Triple (RegBound okR okP) evalSub (· = σ1)
      (fun σ => RegBound okR okP σ ∧ SubFr σ1 σ 250 (· = 4) ∧
        σ.regs 250 = (Alg.surrogateValue C s (Alg.edgeW C x) : ℝ) ∧
        ∀ k (hk : k < 2 * n),
          σ.mem (addr 4 k) = (Alg.surrogateDerivValue C s (Alg.edgeW C x) (vtx n k hk) : ℝ))
      Teval

/-- Assumed specification of the exponential: `expUpper n s u` from register 250 into 251
(BGLUE variant: the pointer register 200 holds `n`). -/
def ExpSpec (okR : ℝ → Prop) (okP : ℤ → Prop) (expSub : Stmt) (C : Matrix (Fin n) (Fin n) ℚ)
    (s : ℕ) (Xok : (Vertex n → ℚ) → Prop) (Texp : ℕ) : Prop :=
  ∀ x, Xok x → ∀ σ1, RegBound okR okP σ1 → σ1.ptrs 200 = n →
    σ1.regs 250 = (Alg.surrogateValue C s (Alg.edgeW C x) : ℝ) →
    Triple (RegBound okR okP) expSub (· = σ1)
      (fun σ => RegBound okR okP σ ∧ SubFr σ1 σ 251 (fun _ => False) ∧
        σ.regs 251 = (Alg.expUpper n s (Alg.surrogateValue C s (Alg.edgeW C x)) : ℝ))
      Texp

theorem SubFr.roundFr {σ1 σ : St} {out : ℕ} {wa : ℕ → Prop} (h : SubFr σ1 σ out wa)
    (hout : RoundRegs out) : RoundFr σ1 σ :=
  ⟨fun r hr => h.1 r (by simp only [RoundRegs] at hr; omega) (fun e => hr (e ▸ hout)),
    fun q hq => h.2.1 q (by simp only [RoundPtrs] at hq; omega)⟩

theorem optStep_best_some (C : Matrix (Fin n) (Fin n) ℚ) (p s : ℕ) (st : Alg.OptState n)
    {w : Vertex n} (h : Alg.correction C s st.x = some w) :
    (Alg.optStep C p s st).best = st.best := by
  unfold Alg.optStep; rw [h]

theorem optStep_best_none (C : Matrix (Fin n) (Fin n) ℚ) (p s : ℕ) (st : Alg.OptState n)
    (h : Alg.correction C s st.x = none) :
    (Alg.optStep C p s st).best = some (match st.best with
      | none => Alg.expUpper n s (Alg.evalQ (matrixSurrogate C s) (Alg.fieldWeightsQ C st.x)) /
          ∏ z, st.x z
      | some b => min b (Alg.expUpper n s (Alg.evalQ (matrixSurrogate C s)
          (Alg.fieldWeightsQ C st.x)) / ∏ z, st.x z)) := by
  unfold Alg.optStep; rw [h]; rfl

theorem correction_deg {C : Matrix (Fin n) (Fin n) ℚ} {s : ℕ} {x : Vertex n → ℚ} {w : Vertex n}
    (h : Alg.correction C s x = some w) : 3 * degreeCutoff s / 8 < Alg.degreeQ C x w := by
  unfold Alg.correction at h
  have := List.find?_some h
  simpa using this

theorem degreeCutoff_nonneg (s : ℕ) : 0 ≤ degreeCutoff s := by
  unfold degreeCutoff; positivity

theorem gradientQ_none {C : Matrix (Fin n) (Fin n) ℚ} {s : ℕ} {x : Vertex n → ℚ}
    (h : Alg.correction C s x = none) (z : Vertex n) :
    Alg.gradientQ C s x z = Alg.surrogateDerivValue C s (Alg.edgeW C x) z - targetMarginal s := by
  unfold Alg.gradientQ; rw [h]; simp only
  rw [AlgEval.evalQ_vD_matrixSurrogate_fieldWeightsQ]

theorem prod_xrep {aX : ℕ} {x : Vertex n → ℚ} {m : ℤ → ℝ} (hX : XRep n aX x m) :
    ∏ k ∈ Finset.range (2 * n), m (addr aX k) = ((∏ z, x z : ℚ) : ℝ) := by
  rw [show 2 * n = n + n by ring, Finset.prod_range_add, Fintype.prod_sum_type]
  push_cast
  congr 1
  · rw [← Fin.prod_univ_eq_prod_range]
    exact Finset.prod_congr rfl fun i _ => hX.row i
  · rw [← Fin.prod_univ_eq_prod_range (fun j => m (addr aX (n + j)))]
    exact Finset.prod_congr rfl fun j _ => hX.col j

/-- Correction branch: `corrProg` gives the gradient `gradientQ` in array 4. -/
theorem corrBranch_spec {okR : ℝ → Prop} {okP : ℤ → Prop} (C : Matrix (Fin n) (Fin n) ℚ)
    (p s : ℕ) (st : Alg.OptState n) {PB : ℕ}
    (hPB : 64 * (n * n + 4 * n) + 70 ≤ PB) (hP : ∀ z : ℤ, -(PB : ℤ) ≤ z → z ≤ PB → okP z)
    (σ0 : St) (hσ0 : RegBound okR okP σ0) (hrep : OptRep C p s st σ0)
    (v : ℕ) (hv : v < 2 * n) (hcorr : Alg.correction C s st.x = some (vtx n v hv))
    (h225 : σ0.ptrs 225 = v) (h221 : σ0.regs 221 = (Alg.degreeQ C st.x (vtx n v hv) : ℝ))
    (hRb : ∀ k < 2 * n, okR (σ0.mem (addr 2 k)) ∧
      okR (σ0.mem (addr 2 k) / (Alg.degreeQ C st.x (vtx n v hv) : ℝ)))
    (hR1 : ∀ i < n, ∀ j < n,
      okR (σ0.mem (addr 0 (i * n + j)) * σ0.mem (addr 2 (0 + i))) ∧
      okR (σ0.mem (addr 0 (i * n + j)) * σ0.mem (addr 2 (0 + i)) *
        bVal σ0.mem 2 v (Alg.degreeQ C st.x (vtx n v hv) : ℝ) (n + j)) ∧
      okR (rowPart (fun i j => σ0.mem (addr 0 (i * n + j))) (fun i => σ0.mem (addr 2 (0 + i)))
        (fun j => bVal σ0.mem 2 v (Alg.degreeQ C st.x (vtx n v hv) : ℝ) (n + j)) i (j + 1)))
    (hR2 : ∀ i < n, ∀ j < n,
      okR (σ0.mem (addr 1 (i * n + j)) * σ0.mem (addr 2 (n + i))) ∧
      okR (σ0.mem (addr 1 (i * n + j)) * σ0.mem (addr 2 (n + i)) *
        bVal σ0.mem 2 v (Alg.degreeQ C st.x (vtx n v hv) : ℝ) (0 + j)) ∧
      okR (rowPart (fun i j => σ0.mem (addr 1 (i * n + j))) (fun i => σ0.mem (addr 2 (n + i)))
        (fun j => bVal σ0.mem 2 v (Alg.degreeQ C st.x (vtx n v hv) : ℝ) (0 + j)) i (j + 1)))
    (hR0 : okR 0) (hR1' : okR 1) :
    Triple (RegBound okR okP) (corrProg 0 1 2 5 4) (· = σ0)
      (fun σ => RegBound okR okP σ ∧ RoundFr σ0 σ ∧ MidRep C p s st σ) (corrCost n) := by
  obtain ⟨hC, hX, hB, hK⟩ := hrep
  have hK' := hK
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8⟩ := hK'
  have hdpos : (0 : ℝ) < (Alg.degreeQ C st.x (vtx n v hv) : ℝ) := by
    have h1 := correction_deg hcorr
    have h2 := degreeCutoff_nonneg s
    exact_mod_cast (show (0 : ℚ) < _ by linarith)
  refine (corrProg_spec (aC := 0) (aCT := 1) (aX := 2) (aB := 5) (aG := 4) (n := n) (PB := PB)
    (V := v) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) σ0 hσ0 k7 k8 h225 h221 hdpos.ne'
    hPB hP hRb hR1 hR2 hR0 hR1').conseq (fun _ h => h) (fun σ hσ => ?_) le_rfl
  obtain ⟨hb, hr, hp, hm, hg⟩ := hσ
  have hfr : RoundFr σ0 σ := ⟨fun r hr' => hr r (by
      simp only [CorrRegs, RowFoldRegs]; simp only [RoundRegs] at hr'; omega),
    fun q hq => hp q (by simp only [RowFoldPtrs]; simp only [RoundPtrs] at hq; omega)⟩
  have hmo : ∀ k i, k ≠ 4 → k ≠ 5 → k < 64 → σ.mem (addr k i) = σ0.mem (addr k i) :=
    fun k i h4 h5 hk => hm _ (fun i' => addr_ne_of_ne_k hk (by omega) h5)
      (fun i' => addr_ne_of_ne_k hk (by omega) h4)
  refine ⟨hb, hfr, fun i j => ?_, fun k hk => ?_, ?_, hK.of_fr hfr, fun k hk => ?_⟩
  · rw [hmo 0 _ (by omega) (by omega) (by omega), hmo 1 _ (by omega) (by omega) (by omega)]
    exact hC i j
  · rw [hmo 2 _ (by omega) (by omega) (by omega)]; exact hX k hk
  · rw [optStep_best_some C p s st hcorr]
    exact BestRep.of_fr hB (hr 217 (by simp [CorrRegs, RowFoldRegs]))
      (hr 218 (by simp [CorrRegs, RowFoldRegs]))
  · rw [hg k hk]; exact gradCorr_eq hC hX v hv hcorr k hk

def noneProg (evalSub expSub : Stmt) : Stmt := seqs [evalSub, tmPass 4, expSub, recProg 2]

def noneCost (n Teval Texp : ℕ) : ℕ :=
  Teval + (1 + (2 * n * (2 + 64 * 1 + 4) + 2) + 0) + Texp + recCost (2 * n)

/-- The recorded value of `optStep` in the non-correction branch, as a real. -/
theorem optStep_best_none_cast (C : Matrix (Fin n) (Fin n) ℚ) (p s : ℕ) (st : Alg.OptState n)
    (h : Alg.correction C s st.x = none) :
    (Alg.optStep C p s st).best.map (fun b => (b : ℝ)) =
      some (newBest (st.best.map (fun b => (b : ℝ)))
        ((Alg.expUpper n s (Alg.surrogateValue C s (Alg.edgeW C st.x)) : ℝ) /
          ((∏ z, st.x z : ℚ) : ℝ))) := by
  rw [optStep_best_none C p s st h, AlgEval.evalQ_matrixSurrogate_fieldWeightsQ]
  cases st.best with
  | none => simp [newBest]
  | some b => simp [newBest]

theorem noneBranch_spec {okR : ℝ → Prop} {okP : ℤ → Prop} (C : Matrix (Fin n) (Fin n) ℚ)
    (p s : ℕ) (st : Alg.OptState n) {PB : ℕ} {evalSub expSub : Stmt}
    {Xok : (Vertex n → ℚ) → Prop} {Teval Texp : ℕ}
    (hEval : EvalSpec okR okP evalSub C s Xok Teval) (hExp : ExpSpec okR okP expSub C s Xok Texp)
    (hXok : Xok st.x)
    (hPB : 64 * (2 * n) + 70 ≤ PB) (hP : ∀ z : ℤ, -(PB : ℤ) ≤ z → z ≤ PB → okP z)
    (σ0 : St) (hσ0 : RegBound okR okP σ0) (hrep : OptRep C p s st σ0)
    (hcorr : Alg.correction C s st.x = none)
    (hprod : ∏ z, st.x z ≠ 0)
    (hRg : ∀ z, okR (Alg.gradientQ C s st.x z : ℝ))
    (hRp : ∀ z ≤ 2 * n, okR (∏ k ∈ Finset.range z, σ0.mem (addr 2 k)))
    (hRV : ∀ v ∈ [0, 1, (Alg.expUpper n s (Alg.surrogateValue C s (Alg.edgeW C st.x)) : ℝ) /
        ((∏ z, st.x z : ℚ) : ℝ),
      (st.best.map (fun b => (b : ℝ))).getD 0 -
        (Alg.expUpper n s (Alg.surrogateValue C s (Alg.edgeW C st.x)) : ℝ) /
          ((∏ z, st.x z : ℚ) : ℝ)], okR v) :
    Triple (RegBound okR okP) (noneProg evalSub expSub) (· = σ0)
      (fun σ => RegBound okR okP σ ∧ RoundFr σ0 σ ∧ MidRep C p s st σ) (noneCost n Teval Texp) := by
  obtain ⟨hC, hX, hB, hK⟩ := hrep
  have hK' := hK
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8⟩ := hK'
  set U := Alg.surrogateValue C s (Alg.edgeW C st.x) with hU
  set tm : ℝ := ((targetMarginal s : ℚ) : ℝ) with htm
  -- after evalSub
  let Q1 : St → Prop := fun σ => RegBound okR okP σ ∧ SubFr σ0 σ 250 (· = 4) ∧ σ.regs 250 = (U : ℝ) ∧
    ∀ k (hk : k < 2 * n),
      σ.mem (addr 4 k) = (Alg.surrogateDerivValue C s (Alg.edgeW C st.x) (vtx n k hk) : ℝ)
  have t1 : Triple (RegBound okR okP) evalSub (· = σ0) Q1 Teval :=
    hEval st.x hXok σ0 hσ0 hC hX k7 k8
  -- after tmPass
  let Q2 : St → Prop := fun σ => RegBound okR okP σ ∧ RoundFr σ0 σ ∧ σ.regs 250 = (U : ℝ) ∧
    (∀ k i, k < 6 → k ≠ 4 → σ.mem (addr k i) = σ0.mem (addr k i)) ∧
    (σ.regs 217 = σ0.regs 217 ∧ σ.regs 218 = σ0.regs 218) ∧
    ∀ k (hk : k < 2 * n), σ.mem (addr 4 k) = (Alg.gradientQ C s st.x (vtx n k hk) : ℝ)
  have t2 : Triple (RegBound okR okP) (tmPass 4) Q1 Q2 (1 + (2 * n * (2 + 64 * 1 + 4) + 2) + 0) := by
    refine Triple.ghost (fun σ1 ⟨hb, hf, h250, hg⟩ => ?_) (fun _ _ _ h => h)
    have h201 : σ1.ptrs 201 = (2 * n : ℕ) := by rw [hf.2.1 201 (by omega)]; exact_mod_cast k8
    have h225 : σ1.regs 225 = tm := by rw [hf.1 225 (by omega) (by omega)]; exact k6
    refine (tmPass_spec (aG := 4) (N := 2 * n) (PB := PB) (by omega) σ1 hb h201 h225 hPB hP
      (fun k hk => by
        rw [hg k hk, htm, ← Rat.cast_sub, ← gradientQ_none hcorr]; exact hRg _)).conseq
      (fun _ h => h) (fun σ hσ => ?_) le_rfl
    obtain ⟨hb2, hr2, hp2, hm2⟩ := hσ
    refine ⟨hb2, (hf.roundFr (by simp [RoundRegs])).trans ⟨fun r hr => hr2 r (by
        simp only [RoundRegs] at hr; omega), fun q hq => hp2 q (by simp only [RoundPtrs] at hq; omega)
        (by simp only [RoundPtrs] at hq; omega)⟩, by rw [hr2 250 (by omega), h250], fun k i hk h4 => ?_,
      ⟨by rw [hr2 217 (by omega), hf.1 217 (by omega) (by omega)],
        by rw [hr2 218 (by omega), hf.1 218 (by omega) (by omega)]⟩, fun k hk => ?_⟩
    · rw [hm2, updMany_other_array (by omega) (by omega) h4, hf.2.2 k i hk h4]
    · rw [hm2]
      have := updMany_addr (m := σ1.mem) (k := 4) (o := 0)
        (f := fun k => σ1.mem (addr 4 k) - tm) hk
      rw [zero_add] at this
      rw [this]
      rw [hg k hk, gradientQ_none hcorr, htm]; push_cast; ring
  set E : ℝ := (Alg.expUpper n s U : ℝ) with hE
  let Q3 : St → Prop := fun σ => RegBound okR okP σ ∧ RoundFr σ0 σ ∧ σ.regs 251 = E ∧
    (∀ k i, k < 6 → k ≠ 4 → σ.mem (addr k i) = σ0.mem (addr k i)) ∧
    (σ.regs 217 = σ0.regs 217 ∧ σ.regs 218 = σ0.regs 218) ∧
    ∀ k (hk : k < 2 * n), σ.mem (addr 4 k) = (Alg.gradientQ C s st.x (vtx n k hk) : ℝ)
  have t3 : Triple (RegBound okR okP) expSub Q2 Q3 Texp := by
    refine Triple.ghost (fun σ2 ⟨hb, hf, h250, harr, hbest, hg⟩ => hExp st.x hXok σ2 hb (by rw [hf.2 200 (by simp [RoundPtrs])]; exact_mod_cast k7) h250)
      (fun σ2 σ ⟨hb, hf, h250, harr, hbest, hg⟩ ⟨hb3, hf3, h251⟩ => ?_)
    refine ⟨hb3, hf.trans (hf3.roundFr (by simp [RoundRegs])), h251, fun k i hk h4 => ?_,
      ⟨by rw [hf3.1 217 (by omega) (by omega), hbest.1],
        by rw [hf3.1 218 (by omega) (by omega), hbest.2]⟩, fun k hk => ?_⟩
    · rw [hf3.2.2 k i hk (fun h => h), harr k i hk h4]
    · rw [hf3.2.2 4 k (by omega) (fun h => h), hg k hk]
  have t4 : Triple (RegBound okR okP) (recProg 2) Q3
      (fun σ => RegBound okR okP σ ∧ RoundFr σ0 σ ∧ MidRep C p s st σ) (recCost (2 * n)) := by
    refine Triple.ghost (fun σ3 hQ => ?_) (fun _ _ _ h => h)
    obtain ⟨hb, hf, h251, harr, hbest, hg⟩ := hQ
    have hX3 : XRep n 2 st.x σ3.mem := fun k hk => by rw [harr 2 k (by omega) (by omega)]; exact hX k hk
    have hpr : ∏ k ∈ Finset.range (2 * n), σ3.mem (addr 2 k) = ((∏ z, st.x z : ℚ) : ℝ) :=
      prod_xrep hX3
    have hB3 : BestRep (st.best.map (fun b => (b : ℝ))) σ3 := BestRep.of_fr hB hbest.1 hbest.2
    have h201 : σ3.ptrs 201 = (2 * n : ℕ) := by rw [hf.2 201 (by simp [RoundPtrs])]; exact_mod_cast k8
    refine (recProg_spec (aX := 2) (N := 2 * n) (PB := PB) (E := E) (by omega) σ3 hb h201 h251 hB3
      (by rw [hpr]; exact_mod_cast hprod) hPB hP (fun z hz => ?_) (by rw [hpr]; exact hRV)).conseq
      (fun _ h => h) (fun σ hσ => ?_) le_rfl
    · rw [Finset.prod_congr rfl fun k _ => harr 2 k (by omega) (by omega)]; exact hRp z hz
    · obtain ⟨hb4, hr4, hp4, hm4, hbest4⟩ := hσ
      have hf4 : RoundFr σ3 σ := ⟨fun r hr => hr4 r (by
          simp only [RecRegs]; simp only [RoundRegs] at hr; omega),
        fun q hq => hp4 q (by simp only [RoundPtrs] at hq; omega) (by simp only [RoundPtrs] at hq; omega)⟩
      refine ⟨hb4, hf.trans hf4, fun i j => ?_, fun k hk => ?_, ?_, hK.of_fr (hf.trans hf4),
        fun k hk => ?_⟩
      · rw [hm4, harr 0 _ (by omega) (by omega), harr 1 _ (by omega) (by omega)]; exact hC i j
      · rw [hm4]; exact hX3 k hk
      · rw [optStep_best_none_cast C p s st hcorr, ← hpr]; exact hbest4
      · rw [hm4]; exact hg k hk
  have tt := t1.seqs_cons (t2.seqs_cons (t3.seqs_cons (t4.seqs_cons (Triple.seqs_nil fun x h => h.1))))
  exact tt.conseq (fun _ h => h) (fun _ h => h) (by unfold noneCost; omega)

/-- One round of `optimize`. -/
def roundProg (evalSub expSub : Stmt) : Stmt :=
  seqs [stageABC, ifle 219 (noneProg evalSub expSub) (corrProg 0 1 2 5 4), stageE]

def roundCost (n Teval Texp : ℕ) (GB : ℝ) : ℕ :=
  stageABCCost n + (noneCost n Teval Texp + corrCost n + 2) + stageECost n GB

/-- Value conditions (`okR`) of the degree stage, for any memory representing `C`, `x`. -/
def DegOK (okR : ℝ → Prop) (n : ℕ) (m : ℤ → ℝ) : Prop :=
  (∀ i < n, ∀ j < n,
    okR (m (addr 0 (i * n + j)) * m (addr 2 (0 + i))) ∧
    okR (m (addr 0 (i * n + j)) * m (addr 2 (0 + i)) * m (addr 2 (n + j))) ∧
    okR (rowPart (fun i j => m (addr 0 (i * n + j))) (fun i => m (addr 2 (0 + i)))
      (fun j => m (addr 2 (n + j))) i (j + 1))) ∧
  (∀ i < n, ∀ j < n,
    okR (m (addr 1 (i * n + j)) * m (addr 2 (n + i))) ∧
    okR (m (addr 1 (i * n + j)) * m (addr 2 (n + i)) * m (addr 2 (0 + j))) ∧
    okR (rowPart (fun i j => m (addr 1 (i * n + j))) (fun i => m (addr 2 (n + i)))
      (fun j => m (addr 2 (0 + j))) i (j + 1)))

/-- Value conditions of the correction branch (mask `bVal` with vertex `v`, degree `dv`). -/
def CorrOK (okR : ℝ → Prop) (n : ℕ) (m : ℤ → ℝ) (v : ℕ) (dv : ℝ) : Prop :=
  (∀ k < 2 * n, okR (m (addr 2 k)) ∧ okR (m (addr 2 k) / dv)) ∧
  (∀ i < n, ∀ j < n,
    okR (m (addr 0 (i * n + j)) * m (addr 2 (0 + i))) ∧
    okR (m (addr 0 (i * n + j)) * m (addr 2 (0 + i)) * bVal m 2 v dv (n + j)) ∧
    okR (rowPart (fun i j => m (addr 0 (i * n + j))) (fun i => m (addr 2 (0 + i)))
      (fun j => bVal m 2 v dv (n + j)) i (j + 1))) ∧
  (∀ i < n, ∀ j < n,
    okR (m (addr 1 (i * n + j)) * m (addr 2 (n + i))) ∧
    okR (m (addr 1 (i * n + j)) * m (addr 2 (n + i)) * bVal m 2 v dv (0 + j)) ∧
    okR (rowPart (fun i j => m (addr 1 (i * n + j))) (fun i => m (addr 2 (n + i)))
      (fun j => bVal m 2 v dv (0 + j)) i (j + 1)))

/-- All value conditions of one round from state `st`. -/
def RoundOK (okR : ℝ → Prop) (C : Matrix (Fin n) (Fin n) ℚ) (p s : ℕ) (st : Alg.OptState n)
    (GB : ℝ) : Prop :=
  okR 0 ∧ okR 1 ∧
  (∀ m, CRep n 0 1 C m → XRep n 2 st.x m → DegOK okR n m) ∧
  (∀ z, okR (Alg.degreeQ C st.x z) ∧
    okR ((Alg.degreeQ C st.x z : ℝ) - ((3 * degreeCutoff s / 8 : ℚ) : ℝ))) ∧
  (∀ m, CRep n 0 1 C m → XRep n 2 st.x m → ∀ v (hv : v < 2 * n),
    Alg.correction C s st.x = some (vtx n v hv) →
    CorrOK okR n m v (Alg.degreeQ C st.x (vtx n v hv) : ℝ)) ∧
  (∀ z, okR (Alg.gradientQ C s st.x z : ℝ)) ∧
  (∀ m, XRep n 2 st.x m → ∀ z ≤ 2 * n, okR (∏ k ∈ Finset.range z, m (addr 2 k))) ∧
  (Alg.correction C s st.x = none →
    ∀ v ∈ [0, 1, (Alg.expUpper n s (Alg.surrogateValue C s (Alg.edgeW C st.x)) : ℝ) /
        ((∏ z, st.x z : ℚ) : ℝ),
      (st.best.map (fun b => (b : ℝ))).getD 0 -
        (Alg.expUpper n s (Alg.surrogateValue C s (Alg.edgeW C st.x)) : ℝ) /
          ((∏ z, st.x z : ℚ) : ℝ)], okR v) ∧
  (∀ z, |(Alg.gradientQ C s st.x z : ℝ) * 2 ^ Alg.gradPrec n p s| ≤ GB) ∧
  (∀ z, ∀ v ∈ UpdVals (2 ^ Alg.gradPrec n p s) (1 / 2 ^ Alg.stepExp n p s)
      (2 ^ (2 * Alg.boxInt n p s)) (1 / 2 ^ (2 * Alg.boxInt n p s)) (st.x z : ℝ)
      (Alg.gradientQ C s st.x z : ℝ), okR v)

/-- **One round**: from a state representing `st`, `roundProg` reaches a state representing
`optStep C p s st`. -/
theorem round_spec {okR : ℝ → Prop} {okP : ℤ → Prop} (C : Matrix (Fin n) (Fin n) ℚ) (p s : ℕ)
    (st : Alg.OptState n) {PB : ℕ} {evalSub expSub : Stmt}
    {Xok : (Vertex n → ℚ) → Prop} {Teval Texp : ℕ} {GB : ℝ}
    (hEval : EvalSpec okR okP evalSub C s Xok Teval) (hExp : ExpSpec okR okP expSub C s Xok Texp)
    (hXok : Xok st.x) (hprod : ∏ z, st.x z ≠ 0)
    (hPB : 64 * (n * n + 4 * n) + 70 ≤ PB) (hP : ∀ z : ℤ, -(PB : ℤ) ≤ z → z ≤ PB → okP z)
    (hOK : RoundOK okR C p s st GB)
    (σ0 : St) (hσ0 : RegBound okR okP σ0) (hrep : OptRep C p s st σ0) :
    Triple (RegBound okR okP) (roundProg evalSub expSub) (· = σ0)
      (fun σ => RegBound okR okP σ ∧ RoundFr σ0 σ ∧ OptRep C p s (Alg.optStep C p s st) σ)
      (roundCost n Teval Texp GB) := by
  obtain ⟨hR0, hR1, hRdeg, hRd, hRcor, hRg, hRp, hRV, hgb, hRu⟩ := hOK
  have tA := stageABC_spec C p s st hPB hP σ0 hσ0 hrep (hRdeg _ hrep.1 hrep.2.1).1
    (hRdeg _ hrep.1 hrep.2.1).2 hRd hR0 hR1
  have tD : Triple (RegBound okR okP) (ifle 219 (noneProg evalSub expSub) (corrProg 0 1 2 5 4))
      (fun σ => RegBound okR okP σ ∧ RoundFr σ0 σ ∧ OptRep C p s st σ ∧ ScanOut C s st.x σ)
      (fun σ => RegBound okR okP σ ∧ RoundFr σ0 σ ∧ MidRep C p s st σ)
      (noneCost n Teval Texp + corrCost n + 2) := by
    refine Triple.ifle ?_ ?_
    · refine Triple.ghost (fun σ1 ⟨⟨hb, hf, hr, hsc⟩, h219⟩ => ?_) (fun _ _ _ h => h)
      rcases hsc with ⟨hcorr, _⟩ | ⟨v, hv, _, h1, _⟩
      · refine (noneBranch_spec C p s st hEval hExp hXok (by omega) hP σ1 hb hr hcorr hprod hRg
          (hRp _ hr.2.1) (hRV hcorr)).conseq (fun _ h => h)
          (fun σ ⟨hb2, hf2, hm2⟩ => ⟨hb2, hf.trans hf2, hm2⟩) (by omega)
      · rw [h1] at h219; norm_num at h219
    · refine Triple.ghost (fun σ1 ⟨⟨hb, hf, hr, hsc⟩, h219⟩ => ?_) (fun _ _ _ h => h)
      rcases hsc with ⟨_, h0⟩ | ⟨v, hv, hcorr, _, h225, h221⟩
      · rw [h0] at h219; norm_num at h219
      · obtain ⟨c1, c2, c3⟩ := hRcor _ hr.1 hr.2.1 v hv hcorr
        refine (corrBranch_spec C p s st hPB hP σ1 hb hr v hv hcorr h225 h221 c1 c2 c3 hR0 hR1
          ).conseq (fun _ h => h) (fun σ ⟨hb2, hf2, hm2⟩ => ⟨hb2, hf.trans hf2, hm2⟩) (by omega)
  have tE : Triple (RegBound okR okP) stageE
      (fun σ => RegBound okR okP σ ∧ RoundFr σ0 σ ∧ MidRep C p s st σ)
      (fun σ => RegBound okR okP σ ∧ RoundFr σ0 σ ∧ OptRep C p s (Alg.optStep C p s st) σ)
      (stageECost n GB) :=
    Triple.ghost (fun σ1 ⟨hb, _, hm⟩ => stageE_spec C p s st (by nlinarith) hP hgb hRu σ1 hb hm)
      (fun σ1 σ ⟨_, hf, _⟩ ⟨hb2, hf2, hr2⟩ => ⟨hb2, hf.trans hf2, hr2⟩)
  have tt := tA.seqs_cons (tD.seqs_cons (tE.seqs_cons (Triple.seqs_nil fun x h => h.1)))
  exact tt.conseq (fun _ h => h) (fun _ h => h) (by unfold roundCost; omega)

end

end DetPermanentApprox.RAM

end

-- ===== Sol_BGLUE_opt_loop =====
section

/-!
RAMOPT: the round loop (`rounds` iterations, counter register 215) and the final output
(register 223 = `optValue C p s`).
-/

namespace DetPermanentApprox.RAM
open SmaleNinth Stmt Function DetPermanentApprox.Main

noncomputable section

variable {n : ℕ}

/-- `while regs 215 > 0 do (round; regs 215 -= 1)`. -/
def loopProg (evalSub expSub : Stmt) : Stmt :=
  whileGt 215 (seqs [roundProg evalSub expSub, ops [.const 216 1, .sub 215 215 216]])

/-- `regs 223 := if flag ≤ 0 then 0 else best`. -/
def finalProg : Stmt :=
  ifle 217 (ops [.const 223 0, .const 226 0]) (ops [.const 226 0, .add 223 226 218])

/-- State after `k` rounds. -/
def trajectory (C : Matrix (Fin n) (Fin n) ℚ) (p s k : ℕ) : Alg.OptState n :=
  (Alg.optStep C p s)^[k] ⟨fun _ => 1, none⟩

theorem trajectory_rounds (C : Matrix (Fin n) (Fin n) ℚ) (p s : ℕ) :
    trajectory C p s (Alg.rounds n p s) = Alg.optimize C p s := rfl

theorem trajectory_succ (C : Matrix (Fin n) (Fin n) ℚ) (p s k : ℕ) :
    trajectory C p s (k + 1) = Alg.optStep C p s (trajectory C p s k) := by
  unfold trajectory; rw [Function.iterate_succ_apply']

/-- Loop invariant: after `k` rounds. -/
def LoopInv (okR : ℝ → Prop) (okP : ℤ → Prop) (C : Matrix (Fin n) (Fin n) ℚ) (p s N : ℕ)
    (k : ℕ) (σ : St) : Prop :=
  RegBound okR okP σ ∧ OptRep C p s (trajectory C p s k) σ ∧ σ.regs 215 = ((N - k : ℕ) : ℝ)

theorem loop_spec {okR : ℝ → Prop} {okP : ℤ → Prop} (C : Matrix (Fin n) (Fin n) ℚ) (p s : ℕ)
    {PB : ℕ} {evalSub expSub : Stmt} {Xok : (Vertex n → ℚ) → Prop} {Teval Texp N : ℕ} {GB : ℝ}
    (hEval : EvalSpec okR okP evalSub C s Xok Teval) (hExp : ExpSpec okR okP expSub C s Xok Texp)
    (hPB : 64 * (n * n + 4 * n) + 70 ≤ PB) (hP : ∀ z : ℤ, -(PB : ℤ) ≤ z → z ≤ PB → okP z)
    (hXok : ∀ k < N, Xok (trajectory C p s k).x)
    (hprod : ∀ k < N, ∏ z, (trajectory C p s k).x z ≠ 0)
    (hOK : ∀ k < N, RoundOK okR C p s (trajectory C p s k) GB)
    (hRc : ∀ k ≤ N, okR ((N - k : ℕ) : ℝ)) (hR1 : okR 1) :
    Triple (RegBound okR okP) (loopProg evalSub expSub) (LoopInv okR okP C p s N 0)
      (LoopInv okR okP C p s N N) (N * (roundCost n Teval Texp GB + 2 + 2) + 1) := by
  refine Triple.whileGt N _ (LoopInv okR okP C p s N) (fun k hk => ?_)
    (fun k hk σ ⟨_, _, h⟩ => by
      rw [h]; have : (0 : ℝ) < ((N - k : ℕ) : ℝ) := by exact_mod_cast (show 0 < N - k by omega)
      linarith) (fun σ ⟨hb, _, h⟩ => ⟨by rw [h]; simp, hb⟩)
  refine Triple.ghost (fun σ0 ⟨⟨hb, hrep, h215⟩, _⟩ => ?_) (fun _ _ _ h => h)
  have tR := round_spec C p s (trajectory C p s k) hEval hExp (hXok k hk) (hprod k hk) hPB hP
    (hOK k hk) σ0 hb hrep
  have tC : Triple (RegBound okR okP) (ops [.const 216 1, .sub 215 215 216])
      (fun σ => RegBound okR okP σ ∧ RoundFr σ0 σ ∧
        OptRep C p s (Alg.optStep C p s (trajectory C p s k)) σ)
      (LoopInv okR okP C p s N (k + 1)) 2 := by
    refine Triple.ops fun σ ⟨hb1, hf, hr⟩ => ?_
    have h215' : σ.regs 215 = ((N - k : ℕ) : ℝ) := by
      rw [hf.1 215 (by simp only [RoundRegs]; omega), h215]
    have hval : ((N - k : ℕ) : ℝ) - 1 = ((N - (k + 1) : ℕ) : ℝ) := by
      rw [show N - k = (N - (k + 1)) + 1 by omega]; push_cast; ring
    have hok : OpsOK okR okP [.const 216 1, .sub 215 215 216] σ := by
      simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, h215']; exact ⟨hR1, by rw [hval]; exact hRc _ (by omega)⟩
    refine ⟨hb1, hok, RegBound.run_ops _ hb1 hok, ?_, by simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, h215']; exact hval⟩
    rw [trajectory_succ]
    obtain ⟨hC, hX, hB, hK⟩ := hr
    refine ⟨hC, hX, BestRep.of_fr hB (by simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self]) (by simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self]), ?_⟩
    obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8⟩ := hK
    exact ⟨by simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, k1], by simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, k2], by simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, k3], by simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, k4], by simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, k5], by simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, k6], by simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, k7],
      by simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, k8]⟩
  exact (tR.seqs_cons (tC.seqs_cons (Triple.seqs_nil fun x h => h.1))).conseq (fun _ h => h)
    (fun _ h => h) (by simp)

theorem final_spec {okR : ℝ → Prop} {okP : ℤ → Prop} {b : Option ℝ} (hR0 : okR 0)
    (hRb : ∀ v, b = some v → okR (0 + v)) (σ0 : St) (hσ0 : RegBound okR okP σ0)
    (hB : BestRep b σ0) :
    Triple (RegBound okR okP) finalProg (· = σ0)
      (fun σ => RegBound okR okP σ ∧ (∀ r, r ≠ 223 → r ≠ 226 → σ.regs r = σ0.regs r) ∧
        σ.ptrs = σ0.ptrs ∧ σ.mem = σ0.mem ∧ σ.regs 223 = b.getD 0) 4 := by
  refine Triple.ifle (c := 2) ?_ ?_
  · refine Triple.ops fun σ ⟨hσ, h217⟩ => ?_
    subst hσ
    have hok : OpsOK okR okP [.const 223 0, .const 226 0] σ := by simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self]; exact hR0
    refine ⟨hσ0, hok, RegBound.run_ops _ hσ0 hok, fun r h1 h2 => by simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self], by simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self], by simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self], ?_⟩
    cases b with
    | none => simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self]; rfl
    | some v => simp only [BestRep] at hB; rw [hB.1] at h217; norm_num at h217
  · refine Triple.ops fun σ ⟨hσ, h217⟩ => ?_
    subst hσ
    cases b with
    | none => simp only [BestRep] at hB; rw [hB] at h217; norm_num at h217
    | some v =>
      simp only [BestRep] at hB
      have hok : OpsOK okR okP [.const 226 0, .add 223 226 218] σ := by
        simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, hB.2]; exact ⟨hR0, hRb v rfl⟩
      refine ⟨hσ0, hok, RegBound.run_ops _ hσ0 hok, fun r h1 h2 => by simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self], by simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self], by simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self], ?_⟩
      simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, hB.2]; simp

/-- **Phase B on the RAM**: from a state representing the initial optimisation state
(`x = 1`, no best value) with `regs 215 = rounds`, the loop followed by `finalProg` leaves
`optValue C p s` in register 223. -/
theorem optimize_spec {okR : ℝ → Prop} {okP : ℤ → Prop} (C : Matrix (Fin n) (Fin n) ℚ) (p s : ℕ)
    {PB : ℕ} {evalSub expSub : Stmt} {Xok : (Vertex n → ℚ) → Prop} {Teval Texp : ℕ} {GB : ℝ}
    (hEval : EvalSpec okR okP evalSub C s Xok Teval) (hExp : ExpSpec okR okP expSub C s Xok Texp)
    (hPB : 64 * (n * n + 4 * n) + 70 ≤ PB) (hP : ∀ z : ℤ, -(PB : ℤ) ≤ z → z ≤ PB → okP z)
    (hXok : ∀ k < Alg.rounds n p s, Xok (trajectory C p s k).x)
    (hprod : ∀ k < Alg.rounds n p s, ∏ z, (trajectory C p s k).x z ≠ 0)
    (hOK : ∀ k < Alg.rounds n p s, RoundOK okR C p s (trajectory C p s k) GB)
    (hRc : ∀ k ≤ Alg.rounds n p s, okR ((Alg.rounds n p s - k : ℕ) : ℝ)) (hR0 : okR 0)
    (hR1 : okR 1) (hRv : okR (Alg.optValue C p s : ℝ))
    (σ0 : St) (hσ0 : RegBound okR okP σ0)
    (hrep : OptRep C p s ⟨fun _ => 1, none⟩ σ0)
    (h215 : σ0.regs 215 = (Alg.rounds n p s : ℝ)) :
    Triple (RegBound okR okP) (seqs [loopProg evalSub expSub, finalProg]) (· = σ0)
      (fun σ => RegBound okR okP σ ∧ σ.regs 223 = (Alg.optValue C p s : ℝ))
      (Alg.rounds n p s * (roundCost n Teval Texp GB + 2 + 2) + 1 + 4) := by
  have tL := loop_spec C p s hEval hExp hPB hP hXok hprod hOK hRc hR1
  have tF : Triple (RegBound okR okP) finalProg (LoopInv okR okP C p s (Alg.rounds n p s)
      (Alg.rounds n p s)) (fun σ => RegBound okR okP σ ∧ σ.regs 223 = (Alg.optValue C p s : ℝ)) 4 := by
    refine Triple.ghost (fun σ1 ⟨hb, hr, _⟩ => final_spec hR0 (b := (trajectory C p s
      (Alg.rounds n p s)).best.map (fun b => (b : ℝ))) ?_ σ1 hb hr.2.2.1)
      (fun σ1 σ _ ⟨hb, _, _, _, h⟩ => ⟨hb, ?_⟩)
    · intro v hv
      rw [zero_add]
      rw [trajectory_rounds] at hv
      have : Alg.optValue C p s = (Alg.optimize C p s).best.getD 0 := rfl
      cases hb' : (Alg.optimize C p s).best with
      | none => rw [hb'] at hv; simp at hv
      | some w =>
        rw [hb'] at hv; simp at hv; rw [← hv]
        rw [this, hb'] at hRv; simpa using hRv
    · rw [h, trajectory_rounds]
      unfold Alg.optValue
      cases (Alg.optimize C p s).best <;> simp
  refine (tL.seqs_cons (tF.seqs_cons (Triple.seqs_nil fun x h => h.1))).conseq
    (fun σ hσ => ?_) (fun _ h => h) (by omega)
  subst hσ
  exact ⟨hσ0, hrep, by rw [h215]; simp⟩

end

end DetPermanentApprox.RAM

end

-- ===== Sol_BGLUE_opt_bounds =====
section

/-!
RAMOPT: bounds on the iterates of `optimize`: every coordinate of `x` after `k` rounds lies in
`[2^{-2R}, 2^{2R}]` (`R = boxInt`) and is a dyadic rational with denominator dividing
`2^{k (stepExp + gradPrec) + 2R}`.
-/

namespace DetPermanentApprox.RAM
open SmaleNinth Stmt Function DetPermanentApprox.Main

noncomputable section

variable {n : ℕ}

theorem clipX_ge (R : ℕ) (q : ℚ) : 1 / (2 : ℚ) ^ (2 * R) ≤ Alg.clipX R q := by
  unfold Alg.clipX
  have h1 : 1 / (2 : ℚ) ^ (2 * R) ≤ 2 ^ (2 * R) := by
    have : (1 : ℚ) ≤ 2 ^ (2 * R) := one_le_pow₀ (by norm_num)
    calc 1 / (2 : ℚ) ^ (2 * R) ≤ 1 := by
          rw [div_le_one (by positivity)]; exact this
      _ ≤ _ := this
  exact le_min h1 (le_max_left _ _)

theorem clipX_le (R : ℕ) (q : ℚ) : Alg.clipX R q ≤ 2 ^ (2 * R) := min_le_left _ _

theorem clipX_pos (R : ℕ) (q : ℚ) : 0 < Alg.clipX R q :=
  lt_of_lt_of_le (by positivity) (clipX_ge R q)

theorem trajectory_x_pos (C : Matrix (Fin n) (Fin n) ℚ) (p s k : ℕ) (z : Vertex n) :
    0 < (trajectory C p s k).x z := by
  cases k with
  | zero => simp [trajectory]
  | succ k => rw [trajectory_succ, optStep_x]; exact clipX_pos _ _

theorem trajectory_prod_ne_zero (C : Matrix (Fin n) (Fin n) ℚ) (p s k : ℕ) :
    ∏ z, (trajectory C p s k).x z ≠ 0 :=
  (Finset.prod_pos fun z _ => trajectory_x_pos C p s k z).ne'

/-- Box bounds for the iterates. -/
theorem trajectory_x_box (C : Matrix (Fin n) (Fin n) ℚ) (p s k : ℕ) (z : Vertex n) :
    1 / (2 : ℚ) ^ (2 * Alg.boxInt n p s) ≤ (trajectory C p s k).x z ∧
      (trajectory C p s k).x z ≤ 2 ^ (2 * Alg.boxInt n p s) := by
  cases k with
  | zero =>
    simp only [trajectory, Function.iterate_zero, id]
    constructor
    · rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
    · exact one_le_pow₀ (by norm_num)
  | succ k =>
    rw [trajectory_succ, optStep_x]
    exact ⟨clipX_ge _ _, clipX_le _ _⟩

/-- A dyadic rational with denominator `2^D`. -/
def Dyadic (D : ℕ) (q : ℚ) : Prop := ∃ N : ℤ, q = N / 2 ^ D

theorem Dyadic.mono {D D' : ℕ} {q : ℚ} (h : Dyadic D q) (hD : D ≤ D') : Dyadic D' q := by
  obtain ⟨N, rfl⟩ := h
  refine ⟨N * 2 ^ (D' - D), ?_⟩
  push_cast
  rw [show (2 : ℚ) ^ D' = 2 ^ D * 2 ^ (D' - D) by rw [← pow_add]; congr 1; omega]
  field_simp

theorem dyadic_pow (R D : ℕ) (hD : 2 * R ≤ D) : Dyadic D ((2 : ℚ) ^ (2 * R)) :=
  ⟨2 ^ (2 * R) * 2 ^ D, by push_cast; field_simp⟩

theorem dyadic_inv_pow (R D : ℕ) (hD : 2 * R ≤ D) : Dyadic D (1 / (2 : ℚ) ^ (2 * R)) := by
  refine ⟨2 ^ (D - 2 * R), ?_⟩
  push_cast
  rw [show (2 : ℚ) ^ D = 2 ^ (2 * R) * 2 ^ (D - 2 * R) by rw [← pow_add]; congr 1; omega]
  field_simp

theorem dyadic_clipX {R D : ℕ} {q : ℚ} (hD : 2 * R ≤ D) (hq : Dyadic D q) :
    Dyadic D (Alg.clipX R q) := by
  unfold Alg.clipX
  rcases min_choice ((2 : ℚ) ^ (2 * R)) (max (1 / (2 : ℚ) ^ (2 * R)) q) with h | h <;> rw [h]
  · exact dyadic_pow R D hD
  · rcases max_choice (1 / (2 : ℚ) ^ (2 * R)) q with h' | h' <;> rw [h']
    · exact dyadic_inv_pow R D hD
    · exact hq

theorem dyadic_step {D E P : ℕ} {x g : ℚ} (hx : Dyadic D x) :
    Dyadic (D + E + P) (x * (1 - 1 / 2 ^ E * Alg.roundDown g P)) := by
  obtain ⟨N, rfl⟩ := hx
  unfold Alg.roundDown
  refine ⟨N * (2 ^ (E + P) - ⌊g * 2 ^ P⌋), ?_⟩
  push_cast
  rw [pow_add, pow_add, pow_add]
  field_simp

/-- Dyadic structure of the iterates: after `k` rounds every coordinate is an integer over
`2^{k (stepExp + gradPrec) + 2 boxInt}`. -/
theorem trajectory_x_dyadic (C : Matrix (Fin n) (Fin n) ℚ) (p s k : ℕ) (z : Vertex n) :
    Dyadic (k * (Alg.stepExp n p s + Alg.gradPrec n p s) + 2 * Alg.boxInt n p s)
      ((trajectory C p s k).x z) := by
  induction k generalizing z with
  | zero =>
    simp only [trajectory, Function.iterate_zero, id, zero_mul, zero_add]
    exact ⟨2 ^ (2 * Alg.boxInt n p s), by push_cast; field_simp⟩
  | succ k ih =>
    rw [trajectory_succ, optStep_x]
    refine dyadic_clipX (by nlinarith) ?_
    have := dyadic_step (E := Alg.stepExp n p s) (P := Alg.gradPrec n p s)
      (g := Alg.gradientQ C s (trajectory C p s k).x z) (ih z)
    rw [show (k + 1) * (Alg.stepExp n p s + Alg.gradPrec n p s) + 2 * Alg.boxInt n p s =
      k * (Alg.stepExp n p s + Alg.gradPrec n p s) + 2 * Alg.boxInt n p s + Alg.stepExp n p s +
        Alg.gradPrec n p s by ring]
    exact this

/-- `optimize_spec` without the product hypothesis (iterates are positive). -/
theorem optimize_spec' {okR : ℝ → Prop} {okP : ℤ → Prop} (C : Matrix (Fin n) (Fin n) ℚ) (p s : ℕ)
    {PB : ℕ} {evalSub expSub : Stmt} {Xok : (Vertex n → ℚ) → Prop} {Teval Texp : ℕ} {GB : ℝ}
    (hEval : EvalSpec okR okP evalSub C s Xok Teval) (hExp : ExpSpec okR okP expSub C s Xok Texp)
    (hPB : 64 * (n * n + 4 * n) + 70 ≤ PB) (hP : ∀ z : ℤ, -(PB : ℤ) ≤ z → z ≤ PB → okP z)
    (hXok : ∀ k < Alg.rounds n p s, Xok (trajectory C p s k).x)
    (hOK : ∀ k < Alg.rounds n p s, RoundOK okR C p s (trajectory C p s k) GB)
    (hRc : ∀ k ≤ Alg.rounds n p s, okR ((Alg.rounds n p s - k : ℕ) : ℝ)) (hR0 : okR 0)
    (hR1 : okR 1) (hRv : okR (Alg.optValue C p s : ℝ))
    (σ0 : St) (hσ0 : RegBound okR okP σ0)
    (hrep : OptRep C p s ⟨fun _ => 1, none⟩ σ0)
    (h215 : σ0.regs 215 = (Alg.rounds n p s : ℝ)) :
    Triple (RegBound okR okP) (seqs [loopProg evalSub expSub, finalProg]) (· = σ0)
      (fun σ => RegBound okR okP σ ∧ σ.regs 223 = (Alg.optValue C p s : ℝ))
      (Alg.rounds n p s * (roundCost n Teval Texp GB + 2 + 2) + 1 + 4) :=
  optimize_spec C p s hEval hExp hPB hP hXok (fun k _ => trajectory_prod_ne_zero C p s k) hOK hRc
    hR0 hR1 hRv σ0 hσ0 hrep h215

end

end DetPermanentApprox.RAM

end

-- ===== Sol_BGLUE_opt_init =====
section

/-!
RAMOPT: initialisation of phase B and the complete phase-B statement. From `C` row-major in
array 0, pointers 200 = `n`, 201 = `2n`, and the parameter registers of `paramProg`
(208 = rounds, 209–212), `initProg` builds `Cᵀ` (array 1), `x = 1` (array 2), clears the best
flag and loads the constants `3K/8` (224) and `targetMarginal s` (225), and sets the round
counter 215 := rounds.
-/

namespace DetPermanentApprox.RAM
open SmaleNinth Stmt Function DetPermanentApprox.Main

noncomputable section

variable {n : ℕ}

def initProg (s : ℕ) : Stmt :=
  seqs [ops [.pset 217 (addr 0 0), .pset 218 (addr 1 0)], transProg,
    ops [.pset 226 (addr 2 0)], mapLoop 222 201 [226] 226 256 (ops [.const 256 1]),
    ops [.const 217 0, .const 224 ((3 * degreeCutoff s / 8 : ℚ) : ℝ),
      .const 225 ((targetMarginal s : ℚ) : ℝ), .const 216 0, .add 215 216 208]]

def initCost (n : ℕ) : ℕ :=
  2 + (n * (n * ((2 + (n * 67 + 2)) + 64 + 3) + 2 + 1 + 64 + 3) + 2) + 1 +
    (2 * n * (1 + 64 * 1 + 4) + 2) + 5

theorem initProg_spec {okR : ℝ → Prop} {okP : ℤ → Prop} (C : Matrix (Fin n) (Fin n) ℚ) (p s : ℕ)
    {PB : ℕ} (hPB : 64 * (n * n + 4 * n) + 70 ≤ PB)
    (hP : ∀ z : ℤ, -(PB : ℤ) ≤ z → z ≤ PB → okP z)
    (hR0 : okR 0) (hR1 : okR 1) (hRc : okR ((3 * degreeCutoff s / 8 : ℚ) : ℝ))
    (hRt : okR ((targetMarginal s : ℚ) : ℝ)) (hRr : okR (Alg.rounds n p s : ℝ))
    (σ0 : St) (hσ0 : RegBound okR okP σ0)
    (hC0 : ∀ i j : Fin n, σ0.mem (addr 0 (i * n + j)) = (C i j : ℝ))
    (hp200 : σ0.ptrs 200 = n) (hp201 : σ0.ptrs 201 = 2 * n)
    (h208 : σ0.regs 208 = (Alg.rounds n p s : ℝ))
    (h209 : σ0.regs 209 = 2 ^ Alg.gradPrec n p s) (h210 : σ0.regs 210 = 1 / 2 ^ Alg.stepExp n p s)
    (h211 : σ0.regs 211 = 2 ^ (2 * Alg.boxInt n p s))
    (h212 : σ0.regs 212 = 1 / 2 ^ (2 * Alg.boxInt n p s)) :
    Triple (RegBound okR okP) (initProg s) (· = σ0)
      (fun σ => RegBound okR okP σ ∧ OptRep C p s ⟨fun _ => 1, none⟩ σ ∧
        σ.regs 215 = (Alg.rounds n p s : ℝ))
      (initCost n) := by
  have hPa : ∀ k : ℕ, k < 64 → okP (addr k 0) := fun k hk => hP _ (by unfold addr; omega)
    (by unfold addr; omega)
  -- stage 1: pointers for the transposition
  set y1 : St := ⟨σ0.regs, update (update σ0.ptrs 217 (addr 0 0)) 218 (addr 1 0), σ0.mem⟩ with hy1
  have t1 : Triple (RegBound okR okP) (ops [.pset 217 (addr 0 0), .pset 218 (addr 1 0)])
      (· = σ0) (· = y1) 2 := by
    refine Triple.ops fun σ hσ => ?_
    rw [hσ]
    have hok : OpsOK okR okP [.pset 217 (addr 0 0), .pset 218 (addr 1 0)] σ0 := by
      simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self]; exact ⟨hPa 0 (by omega), hPa 1 (by omega)⟩
    exact ⟨hσ0, hok, by simp [hy1, runOps]⟩
  have hy1b : RegBound okR okP y1 := (hσ0.setPtr (hPa 0 (by omega))).setPtr (hPa 1 (by omega))
  have t2 := trans_spec (okR := okR) (okP := okP) (aM := 0) (aT := 1) (n := n) (PB := PB)
    (by omega) (by omega) (by omega) y1 hy1b (by simp [hy1, hp200]) (by simp [hy1]) (by simp [hy1])
    (by omega) hP
  set m2 := updMany σ0.mem 1 0 (transVal σ0.mem 0 n) (n * n) with hm2
  -- stage 3: x := 1
  let Q2 : St → Prop := fun σ => RegBound okR okP σ ∧ (∀ r, r ≠ 235 → σ.regs r = σ0.regs r) ∧
    (∀ q, ¬ TransPtrs q → q ≠ 217 → q ≠ 218 → σ.ptrs q = σ0.ptrs q) ∧ σ.mem = m2
  have t2' : Triple (RegBound okR okP) transProg (· = y1) Q2 _ := t2.conseq (fun _ h => h)
    (fun σ ⟨hb, hr, hp, hm⟩ => ⟨hb, hr, fun q h1 h2 h3 => by
      rw [hp q h1]; simp [hy1, h2, h3], hm⟩) le_rfl
  let Q3 : St → Prop := fun σ => RegBound okR okP σ ∧ (∀ r, r ≠ 235 → σ.regs r = σ0.regs r) ∧
    (∀ q, ¬ TransPtrs q → q ≠ 217 → q ≠ 218 → q ≠ 226 → σ.ptrs q = σ0.ptrs q) ∧ σ.mem = m2 ∧
    σ.ptrs 226 = addr 2 0
  have t3 : Triple (RegBound okR okP) (ops [.pset 226 (addr 2 0)]) Q2 Q3 1 := by
    refine Triple.ops fun σ ⟨hb, hr, hp, hm⟩ => ?_
    have hok : OpsOK okR okP [.pset 226 (addr 2 0)] σ := by simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self]; exact hPa 2 (by omega)
    refine ⟨hb, hok, RegBound.run_ops _ hb hok, fun r h => by simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, hr r h],
      fun q h1 h2 h3 h4 => by simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, hp q h1 h2 h3], by simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, hm], by simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self]⟩
  set m4 := updMany m2 2 0 (fun _ => (1 : ℝ)) (2 * n) with hm4
  let Q4 : St → Prop := fun σ => RegBound okR okP σ ∧
    (∀ r, r ≠ 235 → r ≠ 256 → σ.regs r = σ0.regs r) ∧
    (∀ q, ¬ TransPtrs q → q ≠ 217 → q ≠ 218 → q ≠ 226 → q ≠ 222 → σ.ptrs q = σ0.ptrs q) ∧
    σ.mem = m4
  have t4 : Triple (RegBound okR okP) (mapLoop 222 201 [226] 226 256 (ops [.const 256 1])) Q3 Q4
      (2 * n * (1 + 64 * 1 + 4) + 2) := by
    refine Triple.ghost (fun σ3 ⟨hb, hr, hp, hm, h226⟩ => ?_) (fun _ _ _ h => h)
    have h201 : σ3.ptrs 201 = (2 * n : ℕ) := by
      rw [hp 201 (by simp [TransPtrs]) (by omega) (by omega) (by omega)]; exact_mod_cast hp201
    refine (mapLoop_spec (okR := okR) (okP := okP) (cnt := 222) (hi := 201) (pout := 226) (rv := 256)
      (ps := [226]) (N := 2 * n) (cb := 1) (WB := fun r => r = 256) (body := ops [.const 256 1])
      (kout := 2) (o := 0) (f := fun _ => (1 : ℝ)) σ3 (by simp) (by simp) (by simp) (by simp)
      (by omega) rfl hb h201 h226 (fun j hj => hP j (by omega) (by omega))
      (fun q hq j hj => by
        simp at hq; subst hq; rw [h226]; apply hP <;> unfold addr <;> omega)
      (fun z hz σ1 hσ1 => ?_)).conseq (fun _ h => h) (fun σ hσ => ?_) le_rfl
    · refine Triple.ops fun σ hσ => ?_
      rw [hσ]
      have hok : OpsOK okR okP [.const 256 1] σ1 := by simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self]; exact hR1
      exact ⟨hσ1.1, hok, RegBound.run_ops _ hσ1.1 hok, Fr.run_ops _ (by simp [RegWrite])
        (Fr.refl σ1 _), by simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self]⟩
    · obtain ⟨hb4, hr4, _, _, ho4, hm4'⟩ := hσ
      refine ⟨hb4, fun r h1 h2 => by rw [hr4 r h2, hr r h1], fun q h1 h2 h3 h4 h5 => ?_, ?_⟩
      · rw [ho4 q (by simp; exact h4) h5, hp q h1 h2 h3 h4]
      · rw [hm4', hm]
  -- stage 5: registers
  have t5 : Triple (RegBound okR okP) (ops [.const 217 0, .const 224 ((3 * degreeCutoff s / 8 : ℚ) : ℝ),
      .const 225 ((targetMarginal s : ℚ) : ℝ), .const 216 0, .add 215 216 208]) Q4
      (fun σ => RegBound okR okP σ ∧ OptRep C p s ⟨fun _ => 1, none⟩ σ ∧
        σ.regs 215 = (Alg.rounds n p s : ℝ)) 5 := by
    refine Triple.ops fun σ ⟨hb, hr, hp, hm⟩ => ?_
    have e : ∀ r, 208 ≤ r → r ≤ 212 → σ.regs r = σ0.regs r := fun r h1 h2 =>
      hr r (by omega) (by omega)
    have hok : OpsOK okR okP [.const 217 0, .const 224 ((3 * degreeCutoff s / 8 : ℚ) : ℝ),
        .const 225 ((targetMarginal s : ℚ) : ℝ), .const 216 0, .add 215 216 208] σ := by
      simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, e 208 (by omega) (by omega), h208, zero_add]; exact ⟨hR0, hRc, hRt, hR0, hRr⟩
    have hmo : ∀ k i, k ≠ 1 → k ≠ 2 → k < 64 → σ.mem (addr k i) = σ0.mem (addr k i) :=
      fun k i h1 h2 hk => by
        rw [hm, hm4, updMany_other_array (by omega) hk h2, hm2, updMany_other_array (by omega) hk h1]
    refine ⟨hb, hok, RegBound.run_ops _ hb hok, ⟨fun i j => ⟨?_, ?_⟩, fun k hk => ?_, by show (runOps _ σ).regs 217 = 0; simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self], ?_⟩,
      by simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, e 208 (by omega) (by omega), h208, zero_add]⟩
    · simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self]; rw [hmo 0 _ (by omega) (by omega) (by omega)]; exact hC0 i j
    · simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self]; rw [hm, hm4, updMany_other_array (by omega) (by omega) (by omega), hm2]
      have := updMany_addr (m := σ0.mem) (k := 1) (o := 0) (f := transVal σ0.mem 0 n)
        (z := n * n) (z' := j * n + i) (by nlinarith [i.2, j.2])
      rw [zero_add] at this
      rw [this, transVal_eq σ0.mem 0 n i j i.2]; exact hC0 i j
    · simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self]; rw [hm, hm4]
      have := updMany_addr (m := m2) (k := 2) (o := 0) (f := fun _ => (1 : ℝ)) hk
      rw [zero_add] at this
      rw [this]; simp
    · refine ⟨by simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, e 209 (by omega) (by omega), h209], by simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, e 210 (by omega) (by omega), h210],
        by simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, e 211 (by omega) (by omega), h211], by simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, e 212 (by omega) (by omega), h212],
        by simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self], by simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self], by simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, hp 200 (by simp [TransPtrs]) (by omega) (by omega) (by omega) (by omega),
          hp200], by simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, hp 201 (by simp [TransPtrs]) (by omega) (by omega) (by omega) (by omega),
          hp201]⟩
  have tt := t1.seqs_cons (t2'.seqs_cons (t3.seqs_cons (t4.seqs_cons (t5.seqs_cons
    (Triple.seqs_nil fun x h => h.1)))))
  exact tt.conseq (fun _ h => h) (fun _ h => h) (by unfold initCost; omega)

/-- The phase-B program: initialisation, `rounds` rounds, output. -/
def phaseBProg (s : ℕ) (evalSub expSub : Stmt) : Stmt :=
  seqs [initProg s, seqs [loopProg evalSub expSub, finalProg]]

def phaseBCost (n p s Teval Texp : ℕ) (GB : ℝ) : ℕ :=
  initCost n + (Alg.rounds n p s * (roundCost n Teval Texp GB + 2 + 2) + 1 + 4)

/-- **Phase B on the real RAM.** Starting from `C` (row-major, array 0), pointers `n`, `2n`, and
the parameter registers 208–212 (as produced by `paramProg`), `phaseBProg` ends with
`optValue C p s` in register 223, within `phaseBCost` steps, every intermediate state
satisfying `RegBound okR okP` — provided the abstract subprograms meet `EvalSpec`/`ExpSpec`
along the trajectory and all written values satisfy `okR` (`RoundOK`). -/
theorem phaseB_spec {okR : ℝ → Prop} {okP : ℤ → Prop} (C : Matrix (Fin n) (Fin n) ℚ) (p s : ℕ)
    {PB : ℕ} {evalSub expSub : Stmt} {Xok : (Vertex n → ℚ) → Prop} {Teval Texp : ℕ} {GB : ℝ}
    (hEval : EvalSpec okR okP evalSub C s Xok Teval) (hExp : ExpSpec okR okP expSub C s Xok Texp)
    (hPB : 64 * (n * n + 4 * n) + 70 ≤ PB) (hP : ∀ z : ℤ, -(PB : ℤ) ≤ z → z ≤ PB → okP z)
    (hXok : ∀ k < Alg.rounds n p s, Xok (trajectory C p s k).x)
    (hOK : ∀ k < Alg.rounds n p s, RoundOK okR C p s (trajectory C p s k) GB)
    (hRc : ∀ k ≤ Alg.rounds n p s, okR ((Alg.rounds n p s - k : ℕ) : ℝ)) (hR0 : okR 0)
    (hR1 : okR 1) (hRv : okR (Alg.optValue C p s : ℝ))
    (hRk : okR ((3 * degreeCutoff s / 8 : ℚ) : ℝ)) (hRt : okR ((targetMarginal s : ℚ) : ℝ))
    (σ0 : St) (hσ0 : RegBound okR okP σ0)
    (hC0 : ∀ i j : Fin n, σ0.mem (addr 0 (i * n + j)) = (C i j : ℝ))
    (hp200 : σ0.ptrs 200 = n) (hp201 : σ0.ptrs 201 = 2 * n)
    (h208 : σ0.regs 208 = (Alg.rounds n p s : ℝ))
    (h209 : σ0.regs 209 = 2 ^ Alg.gradPrec n p s) (h210 : σ0.regs 210 = 1 / 2 ^ Alg.stepExp n p s)
    (h211 : σ0.regs 211 = 2 ^ (2 * Alg.boxInt n p s))
    (h212 : σ0.regs 212 = 1 / 2 ^ (2 * Alg.boxInt n p s)) :
    Triple (RegBound okR okP) (phaseBProg s evalSub expSub) (· = σ0)
      (fun σ => RegBound okR okP σ ∧ σ.regs 223 = (Alg.optValue C p s : ℝ))
      (phaseBCost n p s Teval Texp GB) := by
  have tI := initProg_spec C p s hPB hP hR0 hR1 hRk hRt (by simpa using hRc 0 (Nat.zero_le _)) σ0
    hσ0 hC0 hp200 hp201 h208 h209 h210 h211 h212
  have tL : Triple (RegBound okR okP) (seqs [loopProg evalSub expSub, finalProg])
      (fun σ => RegBound okR okP σ ∧ OptRep C p s ⟨fun _ => 1, none⟩ σ ∧
        σ.regs 215 = (Alg.rounds n p s : ℝ))
      (fun σ => RegBound okR okP σ ∧ σ.regs 223 = (Alg.optValue C p s : ℝ))
      (Alg.rounds n p s * (roundCost n Teval Texp GB + 2 + 2) + 1 + 4) :=
    Triple.ghost (fun σ1 ⟨hb, hr, h215⟩ => optimize_spec' C p s hEval hExp hPB hP hXok hOK hRc
      hR0 hR1 hRv σ1 hb hr h215) (fun _ _ _ h => h)
  exact (tI.seqs_cons (tL.seqs_cons (Triple.seqs_nil fun x h => h.1))).conseq (fun _ h => h)
    (fun _ h => h) (by unfold phaseBCost; omega)

end

end DetPermanentApprox.RAM

end



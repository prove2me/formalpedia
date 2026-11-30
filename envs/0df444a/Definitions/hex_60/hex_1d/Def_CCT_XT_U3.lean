-- Prove2me | Definitions.hex_60.hex_1d.Def_CCT_XT_U3
-- name    : CCT_XT_U3
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T04:44:14.337988+00:00
-- url     : https://prove2.me/theorems/601d1c2e-b7dc-4632-9923-b7fd81fece0a
-- title:
--   Batching program: main loop, invariant and final assembly
-- statement:
--   The main loop of the verified bisection recursion: an explicit stack of node blocks, the dispatch between leaf calls and the two enclosure halves, and the loop invariant. The invariant says every terminal is either pending in exactly one stack node or resolved with its exact pair value (or certified to be at least $U$), the best recorded shore is a root side of minimum value below $U$, and time and volume are charged to the recursion weights. Also included is the assembly into `BatchAlgorithm`: choice of word size, transfer to `ExactRun`, and the bounds volume $\le C\cdot\mathrm{budget}$ and time $\le C\cdot\mathrm{budget}$ with $\mathrm{budget}=M_D+k(1+U/\eta)(1+\log k)$.
--
--   **Formalization Note** Support unit for the verified batching program (`conditioned_batching`).
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 3, Theorem 3.2 (conditioned terminal batching) and its proof; verified exact-program implementation.

import Definitions.hex_4c.hex_e2.Def_CCT_XT_U2
import Definitions.hex_80.hex_d5.Def_CCT_XT_U0

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.XV

open ChenCapacityTerminals.Exact

def getNJ : XS :=
  seqs [.add 56 vP vONE, .eget 57 56, .setc 58 3, .mul 58 58 57, .add 58 58 vP, .setc 59 4,
    .add 58 58 59, .eget 60 58]

def popNJ : XS := seqs [.sub vSP vSP vONE, .aget vP aStk vSP, getNJ, .setc 61 2, .sub 61 60 61]

def setGO : XS := seqs [.setc 56 0, .sub vGO 56 vSP]

def halveBody : XS :=
  seqs [.setc 63 1, .sub 63 59 63, .ite 63 (.setc 59 1) (seqs [.setc 59 0, .add 62 62 vONE])]

def halve : XS := seqs [.setc 59 0, .setc 62 0, xfor 56 57 60 vONE halveBody]

def preEnc : XS := .mov vQ vFP

def midFlow : XS :=
  seqs [.mov vRB vFP, .eget 56 vP, .add 57 vP vONE, .eget 57 57, .add 58 56 57, .add 58 58 vONE,
    .sub 59 vHI vLO, .add 58 58 59, .add vFP vFP 58]

def pushC : XS :=
  seqs [.setc 56 0, .sub 56 56 vCJ, .ite 56 (seqs [.aset aStk vSP vCP, .add vSP vSP vONE]) .skip]

def halfStep (enc child : XS) : XS := seqs [preEnc, enc, midFlow, .flow vQ vRB, child, pushC]

def setH1 : XS := seqs [halve, .setc vLO 0, .mov vHI 62]
def setH2 : XS := seqs [.mov vLO vHI, getNJ, .mov vHI 60]

def internal (enc child : XS) : XS := seqs [setH1, halfStep enc child, setH2, halfStep enc child]

def mainBody (enc child leaf : XS) : XS := seqs [popNJ, .ite 61 leaf (internal enc child), setGO]

def mainLoop (enc child leaf : XS) : XS := seqs [setGO, .loop vGO (mainBody enc child leaf)]

def batchProg (init enc child leaf fin : XS) : XS := seqs [init, mainLoop enc child leaf, fin]

variable {K : ℕ} {O : ExactQuery → ExactAnswer}

theorem xloop_ghost {γ : Type} (c : Fin NV) (body : XS) (Inv : γ → XSt → Prop) (μ ν : γ → ℕ)
    (hstep : ∀ g A, Inv g A → A.v c < 0 →
      ∃ k w, XRuns K O body A k w (fun A' => ∃ g', Inv g' A' ∧ μ g' + k + 5 ≤ μ g ∧ ν g' + w ≤ ν g)) :
    ∀ g A, Inv g A → XRuns K O (.loop c body) A (μ g + 5) (ν g)
      (fun A' => ∃ g', Inv g' A' ∧ ¬ A'.v c < 0) := by
  intro g
  induction hm : μ g using Nat.strong_induction_on generalizing g with
  | _ n ih =>
    intro A h
    by_cases hc : A.v c < 0
    · obtain ⟨k, w, t1, tr1, A1, E1, ⟨g1, p1, hμ, hν⟩, ht1, hv1⟩ := hstep g A h hc
      obtain ⟨t2, tr2, A2, E2, p2, ht2, hv2⟩ := ih (μ g1) (by omega) g1 rfl A1 p1
      exact ⟨t1 + 5 + t2, tr1 ++ tr2, A2, XExec.loopT c body A A1 A2 t1 t2 tr1 tr2 hc E1 E2, p2,
        by omega, by rw [exactVolume_append]; omega⟩
    · exact ⟨5, [], A, XExec.loopF _ _ _ hc, ⟨g, h, hc⟩, by omega, by simp⟩


theorem abs_le_of_nat {K : ℕ} (x : ℤ) (n : ℕ) (h0 : 0 ≤ x) (h : x ≤ n) (hn : n ≤ K) :
    |x| ≤ (K : ℤ) := by
  rw [abs_of_nonneg h0]; omega

theorem getNJ_runs (A : XSt) (p : ℕ) (nd : Node) (hA : NodeAt A p nd) (hp : A.v vP = p)
    (hone : A.v vONE = 1) (hK : p + nodeSize nd + 10 ≤ K) :
    XRuns K O getNJ A (wcost getNJ) 0 (fun B => B.a = A.a ∧ B.e = A.e ∧ B.f = A.f ∧ B.c = A.c ∧
      (∀ z : Fin NV, z ∉ [56, 57, 58, 59, 60] → B.v z = A.v z) ∧ B.v 60 = nd.J.length ∧
      B.v 57 = nd.arcs.length) := by
  apply wp_ok
  have hp' : A.v 4 = p := hp
  have hone' : A.v 0 = 1 := hone
  have e1 : ((p : ℤ) + 1).toNat = p + 1 := by omega
  have e2 : (3 * (nd.arcs.length : ℤ) + p + 4).toNat = p + 4 + 3 * nd.arcs.length := by omega
  have hm := hA.hm
  have hnj := hA.hnj
  have hs : nodeSize nd = 5 + 3 * nd.arcs.length + nd.J.length + nd.k := rfl
  simp (config := {decide := true}) only [getNJ, seqs, wp, XSt.setv_v, XSt.setv_a, XSt.setv_e,
    XSt.setv_f, XSt.setv_c, vP, vONE, if_true, if_false, hp', hone', e1, hm, e2, hnj]
  repeat' (apply And.intro)
  all_goals first
    | trivial
    | rfl
    | (rw [abs_le]; constructor <;> omega)
    | omega
    | (intro z hz
       simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hz
       simp [hz])

theorem setGO_runs (A : XSt) (s : ℕ) (hs : A.v vSP = s) (hK : s ≤ K) :
    XRuns K O setGO A (wcost setGO) 0 (fun B => B.a = A.a ∧ B.e = A.e ∧ B.f = A.f ∧ B.c = A.c ∧
      (∀ z : Fin NV, z ∉ [56, vGO] → B.v z = A.v z) ∧ B.v vGO = -(s : ℤ)) := by
  apply wp_ok
  have hs' : A.v 3 = s := hs
  simp (config := {decide := true}) only [setGO, seqs, wp, XSt.setv_v, XSt.setv_a, XSt.setv_e,
    XSt.setv_f, XSt.setv_c, vSP, vGO, if_true, if_false, hs']
  repeat' (apply And.intro)
  all_goals first
    | trivial
    | rfl
    | (rw [abs_le]; constructor <;> omega)
    | omega
    | (intro z hz
       simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hz
       simp [hz])

theorem popNJ_runs (A : XSt) (s p : ℕ) (nd : Node) (hA : NodeAt A p nd) (hs : A.v vSP = (s + 1 : ℕ))
    (hst : A.a aStk s = p) (hone : A.v vONE = 1) (hK : p + nodeSize nd + 10 ≤ K)
    (hKs : 100 + 32 * s + 32 ≤ K) :
    XRuns K O popNJ A (wcost popNJ) 0 (fun B => B.a = A.a ∧ B.e = A.e ∧ B.f = A.f ∧ B.c = A.c ∧
      (∀ z : Fin NV, z ∉ [vSP, vP, 56, 57, 58, 59, 60, 61] → B.v z = A.v z) ∧
      B.v vSP = s ∧ B.v vP = p ∧ B.v 60 = nd.J.length ∧ B.v 61 = (nd.J.length : ℤ) - 2) := by
  apply wp_ok
  have hs' : A.v 3 = ((s + 1 : ℕ) : ℤ) := hs
  have hst' : A.a 0 s = p := hst
  have hone' : A.v 0 = 1 := hone
  have e0 : ((((s + 1 : ℕ) : ℤ) - 1)).toNat = s := by omega
  have e1 : ((p : ℤ) + 1).toNat = p + 1 := by omega
  have e2 : (3 * (nd.arcs.length : ℤ) + p + 4).toNat = p + 4 + 3 * nd.arcs.length := by omega
  have hm := hA.hm
  have hnj := hA.hnj
  have hsz : nodeSize nd = 5 + 3 * nd.arcs.length + nd.J.length + nd.k := rfl
  simp (config := {decide := true}) only [popNJ, getNJ, seqs, wp, XSt.setv_v, XSt.setv_a,
    XSt.setv_e, XSt.setv_f, XSt.setv_c, vP, vONE, vSP, aStk, if_true, if_false, hs', hone', e0,
    hst', e1, hm, e2, hnj, IWin]
  repeat' (apply And.intro)
  all_goals first
    | trivial
    | rfl
    | (rw [abs_le]; constructor <;> omega)
    | omega
    | (intro z hz
       simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hz
       simp [hz])

def HalveInv (A : XSt) (k : ℕ) (B : XSt) : Prop :=
  B.a = A.a ∧ B.e = A.e ∧ B.f = A.f ∧ B.c = A.c ∧
    (∀ z : Fin NV, z ∉ [56, 57, 59, 62, 63] → B.v z = A.v z) ∧
    B.v 59 = ((k % 2 : ℕ) : ℤ) ∧ B.v 62 = ((k / 2 : ℕ) : ℤ)

theorem halveBody_runs (A B : XSt) (k : ℕ) (hB : HalveInv A k B) (hone : B.v vONE = 1)
    (hK : k + 10 ≤ K) :
    XRuns K O halveBody B (wcost halveBody) 0 (fun B' => HalveInv A (k + 1) B' ∧
      (∀ z : Fin NV, z ∉ [59, 62, 63] → B'.v z = B.v z)) := by
  apply wp_ok
  obtain ⟨ha, he, hf, hc, hv, h59, h62⟩ := hB
  have hone' : B.v 0 = 1 := hone
  have hA62 : ∀ z : Fin NV, z ∉ [59, 62, 63] → z ∉ [56, 57, 59, 62, 63] → B.v z = A.v z :=
    fun z _ hz => hv z hz
  rcases Nat.mod_two_eq_zero_or_one k with hk | hk
  · have e1 : (((k + 1) % 2 : ℕ) : ℤ) = 1 := by omega
    have e2 : (((k + 1) / 2 : ℕ) : ℤ) = ((k / 2 : ℕ) : ℤ) := by omega
    have h59' : B.v 59 = 0 := by rw [h59, hk]; rfl
    simp (config := {decide := true}) only [halveBody, seqs, wp, XSt.setv_v, XSt.setv_a,
      XSt.setv_e, XSt.setv_f, XSt.setv_c, vONE, if_true, if_false, h59', h62, hone', HalveInv,
      ha, he, hf, hc, e1, e2]
    refine ⟨by rw [abs_le]; constructor <;> omega, by rw [abs_le]; constructor <;> omega,
      fun _ => ?_, fun h => absurd h (by norm_num)⟩
    repeat' (apply And.intro)
    all_goals first
      | trivial
      | (rw [abs_le]; constructor <;> omega)
      | (intro z hz
         simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hz
         simp only [hz, if_false]; exact hv z (by simp [hz]))
      | (intro z hz
         simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hz
         simp [hz])
  · have e1 : (((k + 1) % 2 : ℕ) : ℤ) = 0 := by omega
    have e2 : (((k + 1) / 2 : ℕ) : ℤ) = ((k / 2 : ℕ) : ℤ) + 1 := by omega
    have h59' : B.v 59 = 1 := by rw [h59, hk]; rfl
    simp (config := {decide := true}) only [halveBody, seqs, wp, XSt.setv_v, XSt.setv_a,
      XSt.setv_e, XSt.setv_f, XSt.setv_c, vONE, if_true, if_false, h59', h62, hone', HalveInv,
      ha, he, hf, hc, e1, e2]
    refine ⟨by rw [abs_le]; constructor <;> omega, by rw [abs_le]; constructor <;> omega,
      fun h => absurd h (by norm_num), fun _ => ?_⟩
    repeat' (apply And.intro)
    all_goals first
      | trivial
      | (rw [abs_le]; constructor <;> omega)
      | (intro z hz
         simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hz
         simp only [hz, if_false]; exact hv z (by simp [hz]))
      | (intro z hz
         simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hz
         simp [hz])

theorem halve_runs (A : XSt) (nJ : ℕ) (h60 : A.v 60 = nJ) (hone : A.v vONE = 1)
    (hK : nJ + 10 ≤ K) :
    XRuns K O halve A (cC 0 + (cC 0 + ((nJ * (wcost halveBody + 7) + 10) + 0))) 0
      (HalveInv A nJ) := by
  have hK0 : |(0 : ℤ)| ≤ (K : ℤ) := by simp
  refine (XRuns.seqs_cons (V1 := 0) (V2 := 0) (XRuns.setc 59 0 A hK0) ?_)
  intro B1 e1; subst e1
  refine (XRuns.seqs_cons (V1 := 0) (V2 := 0) (XRuns.setc 62 0 _ hK0) ?_)
  intro B2 e2; subst e2
  have hfor := xfor_runs_le (K := K) (O := O) 56 57 60 vONE (by decide) (by decide) (by decide)
    halveBody nJ (wcost halveBody) 0 (HalveInv A) ((A.setv 59 0).setv 62 0)
    (by simp [h60]) (by simp [vONE]; exact hone) (by decide) (by decide) (by omega) ?_ ?_ ?_
  · refine (XRuns.seqs_cons (V1 := 0) (V2 := 0) (by simpa using hfor) ?_)
    intro B3 h3
    exact (XRuns.seqs_nil _).mono le_rfl le_rfl (fun B4 e4 => e4 ▸ h3)
  · intro k B w ⟨ha, he, hf, hc, hv, h59, h62⟩
    refine ⟨⟨ha, he, hf, hc, fun z hz => ?_, by simpa using h59, by simpa using h62⟩,
      ⟨ha, he, hf, hc, fun z hz => ?_, by simpa using h59, by simpa using h62⟩⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hz
      simp only [XSt.setv_v, hz.1, if_false]; exact hv z (by simp [hz])
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hz
      simp only [XSt.setv_v, hz.2.1, if_false]; exact hv z (by simp [hz])
  · refine ⟨rfl, rfl, rfl, rfl, fun z hz => ?_, by simp, by simp⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hz
    simp [hz]
  · intro k hk B hB hi hc ho
    refine (halveBody_runs A B k hB ho (by omega)).mono le_rfl le_rfl ?_
    rintro B' ⟨h1, h2⟩
    refine ⟨h1, ?_, ?_, ?_⟩
    · rw [h2 56 (by decide)]; exact hi
    · rw [h2 57 (by decide)]; exact hc
    · rw [h2 vONE (by decide)]; exact ho

theorem midFlow_runs (A : XSt) (p : ℕ) (nd : Node) (rb lo hi : ℕ) (hA : NodeAt A p nd)
    (hp : A.v vP = p) (hfp : A.v vFP = rb) (hlo : A.v vLO = lo) (hhi : A.v vHI = hi) (hlh : lo ≤ hi)
    (hone : A.v vONE = 1) (hK : rb + p + nodeSize nd + hi + 10 ≤ K) :
    XRuns K O midFlow A (wcost midFlow) 0 (fun B => B.a = A.a ∧ B.e = A.e ∧ B.f = A.f ∧ B.c = A.c ∧
      (∀ z : Fin NV, z ∉ [vRB, vFP, 56, 57, 58, 59] → B.v z = A.v z) ∧ B.v vRB = rb ∧
      B.v vFP = ((rb + (nd.k + 1) + (nd.arcs.length + (hi - lo)) : ℕ) : ℤ)) := by
  apply wp_ok
  have hp' : A.v 4 = p := hp
  have hfp' : A.v 2 = rb := hfp
  have hlo' : A.v 10 = lo := hlo
  have hhi' : A.v 11 = hi := hhi
  have hone' : A.v 0 = 1 := hone
  have e0 : ((p : ℤ)).toNat = p := by omega
  have e1 : ((p : ℤ) + 1).toNat = p + 1 := by omega
  have hk := hA.hk
  have hm := hA.hm
  have hsz : nodeSize nd = 5 + 3 * nd.arcs.length + nd.J.length + nd.k := rfl
  simp (config := {decide := true}) only [midFlow, seqs, wp, XSt.setv_v, XSt.setv_a,
    XSt.setv_e, XSt.setv_f, XSt.setv_c, vP, vONE, vFP, vRB, vLO, vHI, if_true, if_false, hp', hfp',
    hlo', hhi', hone', e0, e1, hk, hm]
  repeat' (apply And.intro)
  all_goals first
    | trivial
    | rfl
    | (rw [abs_le]; constructor <;> omega)
    | omega
    | (intro z hz
       simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hz
       simp [hz])

theorem pushC_runs (A : XSt) (cj s : ℕ) (hcj : A.v vCJ = cj) (hs : A.v vSP = s)
    (hone : A.v vONE = 1) (hK : 100 + 32 * s + 32 + cj ≤ K) :
    XRuns K O pushC A (wcost pushC) 0 (fun B => B.e = A.e ∧ B.f = A.f ∧ B.c = A.c ∧
      (∀ z : Fin NV, z ∉ [vSP, 56] → B.v z = A.v z) ∧
      B.v vSP = ((s + (if cj = 0 then 0 else 1) : ℕ) : ℤ) ∧
      (∀ t i, (t ≠ aStk ∨ i ≠ s) → B.a t i = A.a t i) ∧ (cj ≠ 0 → B.a aStk s = A.v vCP)) := by
  apply wp_ok
  have hcj' : A.v 14 = cj := hcj
  have hs' : A.v 3 = s := hs
  have hone' : A.v 0 = 1 := hone
  have e0 : ((s : ℤ)).toNat = s := by omega
  rcases Nat.eq_zero_or_pos cj with h0 | h0
  · subst h0
    simp (config := {decide := true}) only [pushC, seqs, wp, XSt.setv_v, XSt.setv_a,
      XSt.setv_e, XSt.setv_f, XSt.setv_c, XSt.seta_v, XSt.seta_e, XSt.seta_f, XSt.seta_c,
      XSt.seta_a, vCJ, vSP, vONE, aStk, if_true, if_false, hcj', hs', hone', e0, IWin]
    refine ⟨by simp, by simp, fun h => absurd h (by simp), fun _ => ?_⟩
    refine ⟨trivial, trivial, trivial, fun z hz => ?_, by simp, fun _ _ _ => trivial, fun h => h.elim⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hz
    simp [hz]
  · simp (config := {decide := true}) only [pushC, seqs, wp, XSt.setv_v, XSt.setv_a,
      XSt.setv_e, XSt.setv_f, XSt.setv_c, XSt.seta_v, XSt.seta_e, XSt.seta_f, XSt.seta_c,
      XSt.seta_a, vCJ, vSP, vONE, vCP, aStk, if_true, if_false, hcj', hs', hone', e0, IWin]
    have hneg : (0 : ℤ) - cj < 0 := by omega
    refine ⟨by simp, by rw [abs_le]; constructor <;> omega, fun _ => ?_, fun h => absurd hneg h⟩
    refine ⟨⟨by omega, by omega⟩, by rw [abs_le]; constructor <;> omega, trivial, trivial, trivial,
      fun z hz => ?_, by rw [if_neg (by omega)]; push_cast; ring, fun t i hti => ?_, fun _ => ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hz
      simp [hz]
    · rw [if_neg]; rintro ⟨rfl, h2⟩
      rcases hti with h | h
      · exact h rfl
      · exact h (by omega)
    · simp

theorem setH2_runs (A : XSt) (p : ℕ) (nd : Node) (hA : NodeAt A p nd) (hp : A.v vP = p)
    (hone : A.v vONE = 1) (hK : p + nodeSize nd + 10 ≤ K) :
    XRuns K O setH2 A (wcost setH2) 0 (fun B => B.a = A.a ∧ B.e = A.e ∧ B.f = A.f ∧ B.c = A.c ∧
      (∀ z : Fin NV, z ∉ [vLO, vHI, 56, 57, 58, 59, 60] → B.v z = A.v z) ∧
      B.v vLO = A.v vHI ∧ B.v vHI = nd.J.length) := by
  apply wp_ok
  have hp' : A.v 4 = p := hp
  have hone' : A.v 0 = 1 := hone
  have e1 : ((p : ℤ) + 1).toNat = p + 1 := by omega
  have e2 : (3 * (nd.arcs.length : ℤ) + p + 4).toNat = p + 4 + 3 * nd.arcs.length := by omega
  have hm := hA.hm
  have hnj := hA.hnj
  have hsz : nodeSize nd = 5 + 3 * nd.arcs.length + nd.J.length + nd.k := rfl
  simp (config := {decide := true}) only [setH2, getNJ, seqs, wp, XSt.setv_v, XSt.setv_a,
    XSt.setv_e, XSt.setv_f, XSt.setv_c, vP, vONE, vLO, vHI, if_true, if_false, hp', hone', e1,
    hm, e2, hnj]
  repeat' (apply And.intro)
  all_goals first
    | trivial
    | rfl
    | (rw [abs_le]; constructor <;> omega)
    | omega
    | (intro z hz
       simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hz
       simp [hz])

theorem setH1_runs (A : XSt) (nJ : ℕ) (h60 : A.v 60 = nJ) (hone : A.v vONE = 1)
    (hK : nJ + 10 ≤ K) :
    XRuns K O setH1 A (cC 0 + (cC 0 + ((nJ * (wcost halveBody + 7) + 10) + 0)) + (cC 0 + 2)) 0
      (fun B => B.a = A.a ∧ B.e = A.e ∧ B.f = A.f ∧ B.c = A.c ∧
      (∀ z : Fin NV, z ∉ [vLO, vHI, 56, 57, 59, 62, 63] → B.v z = A.v z) ∧
      B.v vLO = 0 ∧ B.v vHI = ((nJ / 2 : ℕ) : ℤ)) := by
  refine XRuns.seqs_cons (V1 := 0) (V2 := 0) (halve_runs A nJ h60 hone hK) ?_
  intro B ⟨ha, he, hf, hc, hv, _, h62⟩
  refine (wp_ok (seqs [.setc vLO 0, .mov vHI 62]) _ B ?_).mono (by decide) le_rfl (fun _ h => h)
  have h62' : B.v 62 = ((nJ / 2 : ℕ) : ℤ) := h62
  simp (config := {decide := true}) only [seqs, wp, XSt.setv_v, XSt.setv_a,
    XSt.setv_e, XSt.setv_f, XSt.setv_c, vLO, vHI, if_true, if_false, h62', ha, he, hf, hc]
  repeat' (apply And.intro)
  all_goals try (first | trivial | (simp; done))
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hz
  simp only [hz, if_false]; exact hv z (by simp [hz])

end ChenCapacityTerminals.Exact.XV


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.XV

open ChenCapacityTerminals.Exact

noncomputable def chOf (O : ExactQuery → ExactAnswer) (U : ℝ) (nd : Node) (H : List ℕ) : Node :=
  nd.child H (O (encQ nd H U)).shore

theorem xmn_subL_length (l : List ℕ) (lo hi : ℕ) (h : hi ≤ l.length) :
    (subL l lo hi).length = hi - lo := by
  simp only [subL, List.length_take, List.length_drop]; omega

theorem child_k_le (nd : Node) (H : List ℕ) (S : Finset ℕ) : (nd.child H S).k ≤ nd.k + 1 := by
  simp only [Node.child]
  have := List.length_filter_le (· ∈ S) (List.range nd.k)
  simp only [List.length_range] at this; omega

theorem child_m_le (nd : Node) (H : List ℕ) (S : Finset ℕ) :
    (nd.child H S).arcs.length ≤ nd.arcs.length := by
  simp only [Node.child, List.length_map]; exact List.length_filter_le _ _

theorem child_size_le (nd : Node) (H : List ℕ) (S : Finset ℕ) :
    nodeSize (nd.child H S) ≤ 5 + 3 * nd.arcs.length + H.length + nd.k + 1 := by
  have := child_k_le nd H S; have := child_m_le nd H S; have := child_J_length_le nd H S
  unfold nodeSize; omega

theorem writeX_e_lt (A : XSt) (rb : ℕ) (Q : ExactQuery) (a : ExactAnswer) (n : ℕ) (h : n < rb) :
    (writeX A rb Q a).e n = A.e n := by
  simp only [writeX]; rw [if_neg (by omega)]

theorem writeX_f_lt (A : XSt) (rb : ℕ) (Q : ExactQuery) (a : ExactAnswer) (n : ℕ) (h : n < rb) :
    (writeX A rb Q a).f n = A.f n := by
  simp only [writeX]; rw [if_neg (by omega)]

theorem writeX_ind (A : XSt) (rb : ℕ) (Q : ExactQuery) (a : ExactAnswer) (x : ℕ)
    (h : x < Q.graph.vertices.card) :
    (writeX A rb Q a).e (rb + x) = if x ∈ a.shore then 1 else 0 := by
  simp only [writeX]; rw [if_pos (by omega)]; simp

theorem rt_not_mem_shore {O : ExactQuery → ExactAnswer} (hO : LawfulExactOracle O)
    (Q : ExactQuery) (hQ : Q.Valid) : Q.source ∉ (O Q).shore :=
  (hO Q hQ).2.2.2.2.2.1.1.2.2

def halfCost (nd : Node) (len : ℕ) : ℕ := 700 * (nd.k + nd.arcs.length + len + 2)

theorem halfCost_key (a b c : ℕ) : 2 + (200 * (a + b + c + 1) + (10 + (4 + 4 * (b + c) + 2 * (a + 1) +
    (400 * (a + b + c + 1) + (35 + 0))))) ≤ 700 * (a + b + c + 2) := by omega

theorem room_le {K S F : ℕ} (h : Room K S F) : 64 * (F + 8 * S + 100) ≤ K := h

theorem room_mono {K S F F' : ℕ} (h : Room K S F) (h' : F' ≤ F) : Room K S F' := by
  unfold Room at *; omega

variable {K : ℕ} {O : ExactQuery → ExactAnswer}

set_option maxHeartbeats 1000000 in
theorem halfStep_runs {enc child : XS} (hE : EncSpec enc) (hC : ChildSpec child)
    (hO : LawfulExactOracle O) (A : XSt) (p : ℕ) (nd : Node)
    (N M NJ lo hi q s Fm : ℕ) (U : ℝ)
    (hA : NodeAt A p nd) (hwf : NodeWF N M NJ nd)
    (hp : A.v vP = p) (hlo : A.v vLO = lo) (hhi : A.v vHI = hi) (hlh : lo ≤ hi)
    (hhiJ : hi ≤ nd.J.length) (hfp : A.v vFP = q) (hq : p + nodeSize nd ≤ q)
    (hone : A.v vONE = 1) (hU : A.c cU = U) (hs : A.v vSP = s)
    (hvalid : (encQ nd (subL nd.J lo hi) U).Valid)
    (hFm : q + 8 * ((encQ nd (subL nd.J lo hi) U).graph.size + 1) ≤ Fm)
    (hroom : Room K (N + M + NJ + 1) Fm) (hsF : s ≤ Fm) :
    XRuns K O (halfStep enc child) A (halfCost nd (hi - lo))
      (encQ nd (subL nd.J lo hi) U).graph.size
      (fun B => ∃ c : ℕ, q ≤ c ∧
        c + nodeSize (chOf O U nd (subL nd.J lo hi)) ≤
          q + 8 * ((encQ nd (subL nd.J lo hi) U).graph.size + 1) ∧
        B.v vFP = ((c + nodeSize (chOf O U nd (subL nd.J lo hi)) : ℕ) : ℤ) ∧
        NodeAt B c (chOf O U nd (subL nd.J lo hi)) ∧
        (∀ n, n < q → B.e n = A.e n) ∧ (∀ n, n < q → B.f n = A.f n) ∧
        (∀ i, i < s → B.a aStk i = A.a aStk i) ∧
        B.v vSP = ((s + (if (chOf O U nd (subL nd.J lo hi)).J = [] then 0 else 1) : ℕ) : ℤ) ∧
        ((chOf O U nd (subL nd.J lo hi)).J ≠ [] → B.a aStk s = c) ∧
        GKeep [vFP, vSP, vQ, vRB, vCJ, vCP] A B ∧ B.c cU = A.c cU ∧ B.c cBest = A.c cBest) := by
  set H := subL nd.J lo hi with hHdef
  set Q := encQ nd H U with hQdef
  have hHlen : H.length = hi - lo := xmn_subL_length _ _ _ hhiJ
  have hQsz : Q.graph.size = nd.k + 1 + nd.arcs.length + (hi - lo) := by
    rw [hQdef, xm_encQ_size, hHlen]
  have hRm := room_le hroom
  have hsz : nodeSize nd = 5 + 3 * nd.arcs.length + nd.J.length + nd.k := rfl

  unfold halfStep
  have h1 : Q.graph.arcs.length = nd.arcs.length + (hi - lo) := by
    simp [hQdef, encQ, hHlen]
  have h2 : Q.graph.vertices.card = nd.k + 1 := by simp [hQdef, encQ]
  refine XRuns.mono (c := wcost preEnc + (200 * (nd.k + nd.arcs.length + (hi - lo) + 1) +
      (wcost midFlow + ((4 + 4 * Q.graph.arcs.length + 2 * Q.graph.vertices.card) +
        (400 * (nd.k + nd.arcs.length + (hi - lo) + 1) + (wcost pushC + 0))))))
    (V := 0 + (0 + (Q.graph.size + (0 + (0 + 0))))) ?_ ?_ (by simp) (fun _ h => h)
  rotate_left
  · have h3 : wcost preEnc = 2 := by decide
    have h4 : wcost midFlow = 10 := by decide
    have h5 : wcost pushC = 35 := by decide
    rw [h1, h2, h3, h4, h5]; unfold halfCost
    exact halfCost_key _ _ _
  refine wp_seq_runs preEnc _ A _ _ _ ?_
  simp only [preEnc, wp]
  set A1 := A.setv vQ (A.v vFP) with hA1
  have hA1v : ∀ z, A1.v z = if z = vQ then (q : ℤ) else A.v z := by
    intro z; simp [hA1, hfp]
  have hA1e : A1.e = A.e := rfl
  have hA1f : A1.f = A.f := rfl

  have hEnc := hE K O A1 p nd N M NJ lo hi q U (hA.frame (fun _ _ _ _ => rfl) (fun _ _ _ => rfl)) hwf (by rw [hA1v]; simpa [vQ, vP] using hp)
    (by rw [hA1v]; simpa [vQ, vLO] using hlo) (by rw [hA1v]; simpa [vQ, vHI] using hhi) hlh hhiJ
    (by rw [hA1v]; simpa [vQ, vFP] using hfp) hq (by rw [hA1v]; simpa [vQ, vONE] using hone)
    (by simpa [hA1] using hU) (room_mono hroom (by omega))
  refine XRuns.seqs_cons (V1 := 0) hEnc ?_
  rintro B ⟨hBQ, hBfp, hBe, hBf, hBa, hBk, hBu, hBb⟩
  have hBv : ∀ x : Fin NV, x.val < 16 → x ≠ vFP → B.v x = A1.v x :=
    fun x hx hne => hBk x hx (by simp [hne])
  have hBnd : NodeAt B p nd := hA.frame (fun n _ hn _ => hBe n (by omega)) (fun n _ hn => hBf n (by omega))

  set rb := q + 4 + 3 * (nd.arcs.length + (hi - lo)) with hrb
  have hMid := midFlow_runs (K := K) (O := O) B p nd rb lo hi hBnd
    (by rw [hBv vP (by decide) (by decide), hA1v]; simpa [vQ, vP] using hp)
    (by rw [hBfp, hrb]; push_cast [Nat.cast_sub hlh]; ring)
    (by rw [hBv vLO (by decide) (by decide), hA1v]; simpa [vQ, vLO] using hlo)
    (by rw [hBv vHI (by decide) (by decide), hA1v]; simpa [vQ, vHI] using hhi) hlh
    (by rw [hBv vONE (by decide) (by decide), hA1v]; simpa [vQ, vONE] using hone) (by omega)
  refine XRuns.seqs_cons (V1 := 0) hMid ?_
  rintro B2 ⟨h2a, h2e, h2f, h2c, h2v, h2rb, h2fp⟩

  have hB2q : B2.v vQ = q := by
    rw [h2v vQ (by decide), hBv vQ (by decide) (by decide), hA1v]; simp
  have hB2rb : B2.v vRB = rb := h2rb
  have hread : readX B2 (B2.v vQ).toNat = Q := by
    rw [hB2q, Int.toNat_natCast]
    rw [show readX B2 q = readX B q by unfold readX; rw [h2e, h2f]]; exact hBQ
  have hfl := XRuns.flow (K := K) (O := O) vQ vRB B2 (by rw [hB2q]; positivity)
    (by rw [hB2rb]; positivity) (by rw [hread]; exact hvalid)
  rw [hread, hB2rb, Int.toNat_natCast] at hfl
  refine XRuns.seqs_cons hfl ?_
  rintro B3 rfl
  set S := (O Q).shore with hSdef
  set c := rb + (nd.k + 1) + (nd.arcs.length + (hi - lo)) with hcdef
  have hB2v : ∀ x : Fin NV, x.val < 16 → x ∉ [vQ, vRB, vFP] → B2.v x = A.v x := by
    intro x hx hxn
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hxn
    have : x ∉ [vRB, vFP, 56, 57, 58, 59] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      refine ⟨hxn.2.1, hxn.2.2, ?_, ?_, ?_, ?_⟩ <;> (rintro rfl; revert hx; decide)
    rw [h2v x this, hBv x hx hxn.2.2, hA1v, if_neg hxn.1]
  have hB3nd : NodeAt (writeX B2 rb Q (O Q)) p nd := hBnd.frame
    (fun n _ hn _ => by rw [writeX_e_lt _ _ _ _ _ (by omega), h2e])
    (fun n _ hn => by rw [writeX_f_lt _ _ _ _ _ (by omega), h2f])
  have hChild := hC K O (writeX B2 rb Q (O Q)) p nd N M NJ lo hi rb c S hB3nd hwf
    (by show B2.v vP = p; rw [hB2v vP (by decide) (by decide)]; exact hp)
    (by show B2.v vLO = lo; rw [hB2v vLO (by decide) (by decide)]; exact hlo)
    (by show B2.v vHI = hi; rw [hB2v vHI (by decide) (by decide)]; exact hhi) hlh hhiJ
    (by show B2.v vRB = rb; exact h2rb) (by omega)
    (fun x hx => writeX_ind _ _ _ _ _ (by rw [h2]; exact hx))
    (rt_not_mem_shore hO Q hvalid)
    (by show B2.v vFP = c; rw [h2fp]) (by omega)
    (by show B2.v vONE = 1; rw [hB2v vONE (by decide) (by decide)]; exact hone)
    (room_mono hroom (by omega))
  rw [← hHdef] at hChild
  refine XRuns.seqs_cons (V1 := 0) hChild ?_
  rintro B4 ⟨h4nd, h4cp, h4cj, h4fp, h4e, h4f, h4a, h4k, h4u, h4b⟩
  have hB4v : ∀ x : Fin NV, x.val < 16 → x ∉ [vQ, vRB, vFP, vCJ, vCP] → B4.v x = A.v x := by
    intro x hx hxn
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hxn
    rw [h4k x hx (by simp [hxn.2.2.1, hxn.2.2.2.1, hxn.2.2.2.2])]
    exact hB2v x hx (by simp [hxn.1, hxn.2.1, hxn.2.2.1])
  have hchJ := child_J_length_le nd H S
  have hPush := pushC_runs (K := K) (O := O) B4 _ s h4cj
    (by rw [hB4v vSP (by decide) (by decide)]; exact hs)
    (by rw [hB4v vONE (by decide) (by decide)]; exact hone) (by omega)
  refine XRuns.seqs_cons (V1 := 0) hPush ?_
  rintro B5 ⟨h5e, h5f, h5c, h5v, h5sp, h5a, h5top⟩
  refine (XRuns.seqs_nil _).mono le_rfl le_rfl ?_
  rintro B6 rfl
  have hchsz := child_size_le nd H S
  have hchS : chOf O U nd H = nd.child H S := rfl
  rw [hchS]
  refine ⟨c, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h5v vFP (by decide), h4fp]; push_cast; ring
  · exact h4nd.frame (fun n _ _ _ => by rw [h5e]) (fun n _ _ => by rw [h5f])
  · intro n hn
    rw [h5e, h4e n (by omega), writeX_e_lt _ _ _ _ _ (by omega), h2e, hBe n hn]; rfl
  · intro n hn
    rw [h5f, h4f n (by omega), writeX_f_lt _ _ _ _ _ (by omega), h2f, hBf n hn]; rfl
  · intro i hi
    rw [h5a aStk i (Or.inr (by omega)), h4a aStk (by decide)]
    show B2.a aStk i = A.a aStk i
    rw [h2a, hBa]; rfl
  · rw [h5sp]; simp only [List.length_eq_zero_iff]
  · intro hne
    rw [h5top (by simpa [List.length_eq_zero_iff] using hne)]
    rw [h4cp]
  · intro x hx hxn
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hxn
    have : x ∉ [vSP, 56] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨hxn.2.1, by rintro rfl; revert hx; decide⟩
    rw [h5v x this]
    exact hB4v x hx (by simp [hxn.1, hxn.2.2.1, hxn.2.2.2.1, hxn.2.2.2.2.1, hxn.2.2.2.2.2])
  · rw [h5c, h4u]; show B2.c cU = A.c cU; rw [h2c, hBu]; rfl
  · rw [h5c, h4b]; show B2.c cBest = A.c cBest; rw [h2c, hBb]; rfl

end ChenCapacityTerminals.Exact.XV


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.XV

open ChenCapacityTerminals.Exact

def pend (stk : List (ℕ × Node)) : List ℕ := stk.flatMap (fun pn => pn.2.J.map pn.2.ph)

theorem pend_append (a c : List (ℕ × Node)) : pend (a ++ c) = pend a ++ pend c := by
  simp [pend, List.flatMap_append]

theorem pend_single (p : ℕ) (nd : Node) : pend [(p, nd)] = nd.J.map nd.ph := by
  simp [pend]

theorem mem_pend {stk : List (ℕ × Node)} {t : ℕ} :
    t ∈ pend stk ↔ ∃ pn ∈ stk, ∃ x ∈ pn.2.J, pn.2.ph x = t := by
  simp [pend]

def Resolved (G : Network) (r : ℕ) (U : ℝ) (A : XSt) (t : ℕ) : Prop :=
  (A.e t = 1 ∧ ∃ X, OptimalPair G r t X ∧ cut G X = A.f t ∧ cut G X < U) ∨
  (A.e t = 0 ∧ ∀ X, PairSide G r t X → U ≤ cut G X)

theorem Resolved.congr {G : Network} {r : ℕ} {U : ℝ} {A B : XSt} {t : ℕ}
    (h : Resolved G r U A t) (he : B.e t = A.e t) (hf : B.f t = A.f t) : Resolved G r U B t := by
  unfold Resolved at *; rw [he, hf]; exact h

def bestSet (e : ℕ → ℤ) (brb bk bph : ℕ) : Finset ℕ :=
  ((Finset.range bk).filter (fun x => e (brb + x) = 1)).image (fun x => (e (bph + x)).toNat)

theorem bestSet_congr {e e' : ℕ → ℤ} {brb bk bph : ℕ}
    (h1 : ∀ x, x < bk → e' (brb + x) = e (brb + x)) (h2 : ∀ x, x < bk → e' (bph + x) = e (bph + x)) :
    bestSet e' brb bk bph = bestSet e brb bk bph := by
  unfold bestSet
  rw [Finset.filter_congr (fun x hx => by rw [h1 x (Finset.mem_range.1 hx)])]
  apply Finset.image_congr
  intro x hx
  simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hx
  simp only [h2 x hx.1]

def Disj (a la c lc : ℕ) : Prop := a + la ≤ c ∨ c + lc ≤ a

structure BestOK (G : Network) (r : ℕ) (J : Finset ℕ) (U : ℝ) (A : XSt) (stk : List (ℕ × Node))
    (fp : ℕ) : Prop where
  bf : A.v vBF = 0 ∨ A.v vBF = 1
  zero : A.v vBF = 0 → ∀ t ∈ J, A.e t ≠ 1
  one : A.v vBF = 1 → ∃ brb bk bph : ℕ, A.v vBRB = brb ∧ A.v vBK = bk ∧ A.v vBPH = bph ∧
    2 * G.vertices.card ≤ brb ∧ 2 * G.vertices.card ≤ bph ∧ bk ≤ G.vertices.card ∧
    brb + bk ≤ fp ∧ bph + bk ≤ fp ∧
    (∀ x, x < bk → 0 ≤ A.e (bph + x) ∧ A.e (bph + x) < G.vertices.card) ∧
    (∀ pn ∈ stk, Disj pn.1 (nodeSize pn.2) brb bk ∧ Disj pn.1 (nodeSize pn.2) bph bk) ∧
    RootSide G r (bestSet A.e brb bk bph) ∧ cut G (bestSet A.e brb bk bph) = A.c cBest ∧
    A.c cBest < U ∧ (∃ t ∈ J, t ∈ bestSet A.e brb bk bph) ∧
    ∀ t ∈ J, A.e t = 1 → A.c cBest ≤ A.f t

noncomputable def stkW (O : ExactQuery → ExactAnswer) (U : ℝ) (w : ℕ) (stk : List (ℕ × Node)) : ℕ :=
  (stk.map (fun pn => treeC O U w pn.2)).sum

theorem stkW_append (O : ExactQuery → ExactAnswer) (U : ℝ) (w : ℕ) (a c : List (ℕ × Node)) :
    stkW O U w (a ++ c) = stkW O U w a + stkW O U w c := by
  simp [stkW, List.map_append, List.sum_append]

theorem stkW_single (O : ExactQuery → ExactAnswer) (U : ℝ) (w : ℕ) (p : ℕ) (nd : Node) :
    stkW O U w [(p, nd)] = treeC O U w nd := by simp [stkW]

structure MInv (G : Network) (r : ℕ) (b : ℕ → ℕ) (J : Finset ℕ) (U η : ℝ)
    (O : ExactQuery → ExactAnswer) (Fm : ℕ) (A : XSt) (stk : List (ℕ × Node)) (fp : ℕ) : Prop where
  one : A.v vONE = 1
  vn : A.v vN = G.vertices.card
  cu : A.c cU = U
  vfp : A.v vFP = fp
  sp : A.v vSP = stk.length
  astk : ∀ i, i < stk.length → A.a aStk i = ((stk.map Prod.fst).getD i 0 : ℕ)
  nodes : ∀ pn ∈ stk, NodeAt A pn.1 pn.2 ∧ NodeOK G r b J U η pn.2 ∧ pn.2.J ≠ [] ∧
    p0Of G J ≤ pn.1 ∧ pn.1 + nodeSize pn.2 ≤ fp
  sorted : stk.Pairwise (fun a c => a.1 + nodeSize a.2 ≤ c.1)
  pnodup : (pend stk).Nodup
  pzero : ∀ t ∈ pend stk, A.e t = 0
  res : ∀ t ∈ J, t ∉ pend stk → Resolved G r U A t
  outz : ∀ v, v < G.vertices.card → A.e (G.vertices.card + v) = 0
  best : BestOK G r J U A stk fp
  p0 : p0Of G J ≤ fp
  room : fp + 8 * stkW O U 1 stk ≤ Fm

variable {G : Network} {r : ℕ} {b : ℕ → ℕ} {J : Finset ℕ} {U η : ℝ}

theorem J_lt (hP : BatchParameters G r b J U η) {t : ℕ} (ht : t ∈ J) : t < G.vertices.card := by
  have h1 := hP.2.2.2.2.2.2.1 ht
  have h2 := hP.2.1
  rw [Finset.mem_sdiff] at h1
  have := h1.1; rw [h2] at this; simpa using this

theorem p0_ge (G : Network) (J : Finset ℕ) : 2 * G.vertices.card ≤ p0Of G J := by
  unfold p0Of; omega

theorem pend_J (hP : BatchParameters G r b J U η) {stk : List (ℕ × Node)}
    (h : ∀ pn ∈ stk, NodeOK G r b J U η pn.2) {t : ℕ} (ht : t ∈ pend stk) : t ∈ J := by
  obtain ⟨pn, hpn, x, hx, rfl⟩ := mem_pend.1 ht
  exact xm_terms hP (h pn hpn) x hx

theorem getD_map_append_left (a c : List (ℕ × Node)) (i : ℕ) (h : i < a.length) :
    ((a ++ c).map Prod.fst).getD i 0 = (a.map Prod.fst).getD i 0 := by
  rw [List.map_append, List.getD_append _ _ _ _ (by simpa using h)]

theorem getD_map_append_right (a c : List (ℕ × Node)) (i : ℕ) :
    ((a ++ c).map Prod.fst).getD (a.length + i) 0 = (c.map Prod.fst).getD i 0 := by
  rw [List.map_append, List.getD_append_right _ _ _ _ (by simp)]
  simp

theorem minv_after_internal {O : ExactQuery → ExactAnswer} {Fm : ℕ}
    (hP : BatchParameters G r b J U η) {A0 B : XSt} {rest L : List (ℕ × Node)} {p fp fp' : ℕ}
    {nd : Node} (hI : MInv G r b J U η O Fm A0 (rest ++ [(p, nd)]) fp)
    (hv : ∀ x ∈ [vONE, vN, vBF, vBRB, vBK, vBPH], B.v x = A0.v x)
    (hcu : B.c cU = A0.c cU) (hcb : B.c cBest = A0.c cBest)
    (he : ∀ n, n < fp → B.e n = A0.e n) (hf : ∀ n, n < fp → B.f n = A0.f n)
    (ha : ∀ i, i < rest.length → B.a aStk i = A0.a aStk i)
    (hsp : B.v vSP = (rest ++ L).length)
    (haL : ∀ i, i < L.length → B.a aStk (rest.length + i) = ((L.map Prod.fst).getD i 0 : ℕ))
    (hLn : ∀ pn ∈ L, NodeAt B pn.1 pn.2 ∧ NodeOK G r b J U η pn.2 ∧ pn.2.J ≠ [] ∧ fp ≤ pn.1 ∧
      pn.1 + nodeSize pn.2 ≤ fp')
    (hLs : L.Pairwise (fun a c => a.1 + nodeSize a.2 ≤ c.1))
    (hpend : (pend L).Sublist (nd.J.map nd.ph))
    (hres : ∀ x ∈ nd.J, nd.ph x ∉ pend L → ∀ Y, PairSide G r (nd.ph x) Y → U ≤ cut G Y)
    (hfp : B.v vFP = fp') (hfple : fp ≤ fp')
    (hroom : fp' + 8 * stkW O U 1 L ≤ fp + 8 * treeC O U 1 nd) :
    MInv G r b J U η O Fm B (rest ++ L) fp' := by
  have hN : ∀ t ∈ J, t < fp := fun t ht => by
    have := J_lt hP ht; have := p0_ge G J; have := hI.p0; omega
  have hnodes_old := hI.nodes
  have hOKold : ∀ pn ∈ rest ++ [(p, nd)], NodeOK G r b J U η pn.2 := fun pn h => (hnodes_old pn h).2.1
  have hpold : pend (rest ++ [(p, nd)]) = pend rest ++ nd.J.map nd.ph := by
    rw [pend_append, pend_single]
  have hsub : (pend (rest ++ L)).Sublist (pend (rest ++ [(p, nd)])) := by
    rw [pend_append, hpold]; exact hpend.append_left _
  have hv' : ∀ x ∈ [vONE, vN, vBF, vBRB, vBK, vBPH], B.v x = A0.v x := hv
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hv'
  obtain ⟨hv1, hv2, hv3, hv4, hv5, hv6⟩ := hv'
  refine ⟨?_, ?_, ?_, hfp, hsp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hv1]; exact hI.one
  · rw [hv2]; exact hI.vn
  · rw [hcu]; exact hI.cu
  · intro i hi
    by_cases hir : i < rest.length
    · rw [ha i hir, hI.astk i (by simp; omega), getD_map_append_left _ _ _ hir,
        getD_map_append_left _ _ _ hir]
    · obtain ⟨j, rfl⟩ : ∃ j, i = rest.length + j := ⟨i - rest.length, by omega⟩
      rw [haL j (by simp at hi; omega), getD_map_append_right]
  · intro pn hpn
    rcases List.mem_append.1 hpn with h | h
    · obtain ⟨h1, h2, h3, h4, h5⟩ := hnodes_old pn (List.mem_append_left _ h)
      exact ⟨h1.frame (fun n _ hn _ => he n (by omega)) (fun n _ hn => hf n (by omega)), h2, h3, h4,
        by omega⟩
    · obtain ⟨h1, h2, h3, h4, h5⟩ := hLn pn h
      exact ⟨h1, h2, h3, by have := hI.p0; omega, h5⟩
  · have hs := hI.sorted
    rw [List.pairwise_append] at hs ⊢
    refine ⟨hs.1, hLs, fun a ha c hc => ?_⟩
    have := (hnodes_old a (List.mem_append_left _ ha)).2.2.2.2
    have := (hLn c hc).2.2.2.1
    omega
  · exact hI.pnodup.sublist hsub
  · intro t ht
    have ht' := hsub.subset ht
    have hJ := pend_J hP hOKold ht'
    rw [he t (hN t hJ)]; exact hI.pzero t ht'
  · intro t ht hnp
    by_cases ho : t ∈ pend (rest ++ [(p, nd)])
    · rw [hpold] at ho
      rcases List.mem_append.1 ho with h | h
      · exact absurd (by rw [pend_append]; exact List.mem_append_left _ h) hnp
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
        have hz := hI.pzero _ (by rw [hpold]; exact List.mem_append_right _ h)
        refine Or.inr ⟨by rw [he _ (hN _ ht)]; exact hz, ?_⟩
        refine hres x hx (fun h' => hnp ?_)
        rw [pend_append]; exact List.mem_append_right _ h'
    · exact (hI.res t ht ho).congr (he t (hN t ht)) (hf t (hN t ht))
  · intro v hv
    rw [he _ (by have := p0_ge G J; have := hI.p0; omega)]; exact hI.outz v hv
  · have hb := hI.best
    refine ⟨by rw [hv3]; exact hb.bf, fun h0 t ht => ?_, fun h1 => ?_⟩
    · rw [he t (hN t ht)]; exact hb.zero (by rw [← hv3]; exact h0) t ht
    · obtain ⟨brb, bk, bph, e1, e2, e3, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩ :=
        hb.one (by rw [← hv3]; exact h1)
      have hbs : bestSet B.e brb bk bph = bestSet A0.e brb bk bph :=
        bestSet_congr (fun x hx => he _ (by omega)) (fun x hx => he _ (by omega))
      refine ⟨brb, bk, bph, by rw [hv4]; exact e1, by rw [hv5]; exact e2, by rw [hv6]; exact e3,
        b1, b2, b3, by omega, by omega, fun x hx => by rw [he _ (by omega)]; exact b6 x hx,
        fun pn hpn => ?_, by rw [hbs]; exact b8, by rw [hbs, hcb]; exact b9, by rw [hcb]; exact b10,
        by rw [hbs]; exact b11, fun t ht h => ?_⟩
      · rcases List.mem_append.1 hpn with h | h
        · exact b7 pn (List.mem_append_left _ h)
        · have := (hLn pn h).2.2.2.1
          exact ⟨Or.inr (by omega), Or.inr (by omega)⟩
      · rw [hcb, hf t (hN t ht)]; rw [he t (hN t ht)] at h; exact b12 t ht h
  · have := hI.p0; omega
  · have := hI.room
    rw [stkW_append, stkW_single] at this
    rw [stkW_append]; omega

end ChenCapacityTerminals.Exact.XV


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.XV

open ChenCapacityTerminals.Exact

variable {G : Network} {r : ℕ} {b : ℕ → ℕ} {J : Finset ℕ} {U η : ℝ}

theorem ph_lt {N M NJ : ℕ} {nd : Node} (h : NodeWF N M NJ nd) {x : ℕ} (hx : x < nd.k) :
    nd.ph x < N := by
  obtain ⟨_, _, _, _, hl, hphi, _⟩ := h
  unfold Node.ph
  rw [List.getD_eq_getElem _ _ (by omega)]
  exact hphi _ (List.getElem_mem _)

set_option maxHeartbeats 1000000 in
theorem minv_after_leaf {O : ExactQuery → ExactAnswer} {Fm : ℕ} (hO : LawfulExactOracle O)
    (hP : BatchParameters G r b J U η) {A0 B : XSt} {rest : List (ℕ × Node)} {p fp t : ℕ}
    {nd : Node} (hI : MInv G r b J U η O Fm A0 (rest ++ [(p, nd)]) fp) (ht : nd.J = [t])
    (hv1 : B.v vONE = A0.v vONE) (hv2 : B.v vN = A0.v vN)
    (hcu : B.c cU = A0.c cU) (ha : ∀ i, i < rest.length → B.a aStk i = A0.a aStk i)
    (hsp : B.v vSP = rest.length)
    (hfp : B.v vFP = ((fp + nd.k + nd.arcs.length + 1 : ℕ) : ℤ))
    (hind : ∀ x, x < nd.k → B.e (fp + x) = if x ∈ (O (leafQ nd t)).shore then 1 else 0)
    (he : ∀ n, n < fp → n ≠ p + 3 → n ≠ nd.ph t → B.e n = A0.e n)
    (hf : ∀ n, n < fp → n ≠ nd.ph t → B.f n = A0.f n)
    (hout : if leafCut nd (O (leafQ nd t)).shore < A0.c cU then
          B.e (nd.ph t) = 1 ∧ B.f (nd.ph t) = leafCut nd (O (leafQ nd t)).shore
        else B.e (nd.ph t) = A0.e (nd.ph t) ∧ B.f (nd.ph t) = A0.f (nd.ph t))
    (hbest : if leafCut nd (O (leafQ nd t)).shore < A0.c cU ∧
          (A0.v vBF = 0 ∨ leafCut nd (O (leafQ nd t)).shore < A0.c cBest) then
          B.v vBF = 1 ∧ B.c cBest = leafCut nd (O (leafQ nd t)).shore ∧ B.v vBRB = fp ∧
          B.v vBK = nd.k ∧ B.v vBPH = phBase p nd
        else B.v vBF = A0.v vBF ∧ B.c cBest = A0.c cBest ∧ B.v vBRB = A0.v vBRB ∧
          B.v vBK = A0.v vBK ∧ B.v vBPH = A0.v vBPH) :
    MInv G r b J U η O Fm B rest (fp + nd.k + nd.arcs.length + 1) := by
  set N := G.vertices.card with hNdef
  set Sh := (O (leafQ nd t)).shore with hSh
  set lc := leafCut nd Sh with hlc
  set T := nd.ph t with hT
  have hmem : (p, nd) ∈ rest ++ [(p, nd)] := List.mem_append_right _ (List.mem_singleton_self _)
  obtain ⟨hnd, hok, hJne, hp0, hpend⟩ := hI.nodes _ hmem
  dsimp only at hnd hok hJne hp0 hpend
  have hwf := xm_wf hP hok
  have hTJ : T ∈ J := xm_terms hP hok t (by rw [ht]; exact List.mem_singleton_self _)
  have hTN : T < N := J_lt hP hTJ
  have h2N := p0_ge G J
  have hsz : nodeSize nd = 5 + 3 * nd.arcs.length + nd.J.length + nd.k := rfl
  have hpold : pend (rest ++ [(p, nd)]) = pend rest ++ [T] := by
    rw [pend_append, pend_single, ht]; rfl
  have hnd' := hI.pnodup
  rw [hpold] at hnd'
  have hTrest : T ∉ pend rest := by
    intro h; exact (List.nodup_append.1 hnd').2.2 _ h _ (List.mem_singleton_self _) rfl
  have hsorted := hI.sorted
  rw [List.pairwise_append] at hsorted
  have hrestend : ∀ pn ∈ rest, pn.1 + nodeSize pn.2 ≤ p :=
    fun pn h => hsorted.2.2 pn h _ (List.mem_singleton_self _)
  have hOKrest : ∀ pn ∈ rest, NodeOK G r b J U η pn.2 :=
    fun pn h => (hI.nodes pn (List.mem_append_left _ h)).2.1
  have hNfp : N < fp := by have := hI.p0; omega
  have hJfp : ∀ t' ∈ J, t' < N := fun t' h => J_lt hP h
  obtain ⟨hshk, hrt, htS, hopt, hcut⟩ := xm_leaf hP hO hok ht
  rw [← hSh] at hshk hrt htS hopt hcut
  have hU := hI.cu

  have heq : ∀ n, n < fp → n ≠ p + 3 → n ≠ T → B.e n = A0.e n := he
  have hpendT : ∀ t' ∈ J, t' ≠ T → B.e t' = A0.e t' ∧ B.f t' = A0.f t' := fun t' h hne =>
    ⟨heq t' (by have := hJfp t' h; omega) (by have := hJfp t' h; omega) hne,
     hf t' (by have := hJfp t' h; omega) hne⟩
  have hT0 : A0.e T = 0 := hI.pzero T (by rw [hpold]; simp)
  have hk : nd.k ≤ N := hwf.2.2.2.2.2.2.1
  refine ⟨by rw [hv1]; exact hI.one, by rw [hv2]; exact hI.vn, by rw [hcu]; exact hI.cu, hfp, hsp,
    ?_, ?_, hsorted.1, ?_, ?_, ?_, ?_, ?_, by have := hI.p0; omega, ?_⟩
  · intro i hi
    rw [ha i hi, hI.astk i (by simp; omega), getD_map_append_left _ _ _ hi]
  · intro pn hpn
    obtain ⟨h1, h2, h3, h4, h5⟩ := hI.nodes pn (List.mem_append_left _ hpn)
    have := hrestend pn hpn
    exact ⟨h1.frame (fun n hn1 hn _ => heq n (by omega) (by omega) (by omega))
      (fun n hn1 hn => hf n (by omega) (by omega)), h2, h3, h4, by omega⟩
  · exact (List.nodup_append.1 hnd').1
  · intro t' ht'
    have hJ := pend_J hP hOKrest ht'
    rw [(hpendT t' hJ (fun h => hTrest (h ▸ ht'))).1]
    exact hI.pzero t' (by rw [hpold]; exact List.mem_append_left _ ht')
  · intro t' ht' hnp
    by_cases hte : t' = T
    · subst hte
      by_cases hl : lc < U
      · rw [hU, if_pos hl] at hout
        exact Or.inl ⟨hout.1, _, hopt, by rw [hout.2, hcut], by rw [hcut]; exact hl⟩
      · rw [hU, if_neg hl] at hout
        refine Or.inr ⟨by rw [hout.1, hT0], fun X hX => ?_⟩
        have := hopt.2 X hX
        rw [hcut] at this; linarith [not_lt.1 hl]
    · have hno : t' ∉ pend (rest ++ [(p, nd)]) := by
        rw [hpold]; simp [hnp, hte]
      obtain ⟨e1, f1⟩ := hpendT t' ht' hte
      exact (hI.res t' ht' hno).congr e1 f1
  · intro v hv
    rw [heq _ (by omega) (by omega) (by omega)]; exact hI.outz v hv
  · have hb := hI.best
    have hphB : ∀ x, x < nd.k → B.e (phBase p nd + x) = nd.ph x := by
      intro x hx
      rw [heq _ (by unfold phBase jBase; omega) (by unfold phBase jBase; omega)
        (by unfold phBase jBase; omega), hnd.hph x hx]
    by_cases hcond : lc < A0.c cU ∧ (A0.v vBF = 0 ∨ lc < A0.c cBest)
    · rw [if_pos hcond] at hbest
      obtain ⟨b1, b2, b3, b4, b5⟩ := hbest
      have hl : lc < U := hU ▸ hcond.1
      rw [if_pos hcond.1] at hout
      have hbs : bestSet B.e fp nd.k (phBase p nd) = Sh.image nd.ph := by
        unfold bestSet
        have hf1 : (Finset.range nd.k).filter (fun x => B.e (fp + x) = 1) = Sh := by
          ext x; simp only [Finset.mem_filter, Finset.mem_range]
          constructor
          · rintro ⟨hx, h⟩
            rw [hind x hx] at h
            by_contra hh; rw [if_neg hh] at h; exact absurd h (by norm_num)
          · intro hx
            have := Finset.mem_range.1 (hshk hx)
            exact ⟨this, by rw [hind x this, if_pos hx]⟩
        rw [hf1]
        apply Finset.image_congr
        intro x hx
        have hxk := Finset.mem_range.1 (hshk hx)
        simp only [hphB x hxk, Int.toNat_natCast]
      refine ⟨Or.inr b1, fun h0 => by rw [b1] at h0; norm_num at h0, fun _ => ?_⟩
      refine ⟨fp, nd.k, phBase p nd, b3, b4, b5, by have := hI.p0; omega,
        by unfold phBase jBase; omega, hk, by omega,
        by unfold phBase jBase; omega,
        fun x hx => ?_, fun pn hpn => ?_, by rw [hbs]; exact hopt.1.1,
        by rw [hbs, hcut, b2], by rw [b2]; exact hl,
        ⟨T, hTJ, by rw [hbs]; exact Finset.mem_image_of_mem _ htS⟩, fun t' ht' h => ?_⟩
      · rw [hphB x hx]; have := ph_lt hwf hx; constructor <;> omega
      · have := hrestend pn hpn
        exact ⟨Or.inl (by omega), Or.inl (by unfold phBase jBase; omega)⟩
      · by_cases hte : t' = T
        · subst hte; rw [hout.2, b2]
        · obtain ⟨e1, f1⟩ := hpendT t' ht' hte
          rw [e1] at h; rw [f1, b2]
          rcases hb.bf with h0 | h1
          · exact absurd h (hb.zero h0 t' ht')
          · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, c12⟩ := hb.one h1
            have := c12 t' ht' h
            rcases hcond.2 with h0 | hlt
            · rw [h0] at h1; norm_num at h1
            · linarith
    · rw [if_neg hcond] at hbest
      obtain ⟨b1, b2, b3, b4, b5⟩ := hbest
      refine ⟨by rw [b1]; exact hb.bf, fun h0 t' ht' => ?_, fun h1 => ?_⟩
      · by_cases hte : t' = T
        · subst hte
          have hnl : ¬ lc < A0.c cU := fun hl => hcond ⟨hl, Or.inl (b1 ▸ h0)⟩
          rw [if_neg hnl] at hout
          rw [hout.1, hT0]; norm_num
        · rw [(hpendT t' ht' hte).1]; exact hb.zero (b1 ▸ h0) t' ht'
      · obtain ⟨brb, bk, bph, e1, e2, e3, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12⟩ :=
          hb.one (b1 ▸ h1)
        obtain ⟨d1, d2⟩ := c7 _ hmem
        simp only at d1 d2
        have hr1 : ∀ x, x < bk → B.e (brb + x) = A0.e (brb + x) := fun x hx =>
          heq _ (by omega) (by unfold Disj at d1; omega) (by omega)
        have hr2 : ∀ x, x < bk → B.e (bph + x) = A0.e (bph + x) := fun x hx =>
          heq _ (by omega) (by unfold Disj at d2; omega) (by omega)
        have hbs : bestSet B.e brb bk bph = bestSet A0.e brb bk bph := bestSet_congr hr1 hr2
        refine ⟨brb, bk, bph, by rw [b3]; exact e1, by rw [b4]; exact e2, by rw [b5]; exact e3,
          c1, c2, c3, by omega, by omega, fun x hx => by rw [hr2 x hx]; exact c6 x hx,
          fun pn hpn => c7 pn (List.mem_append_left _ hpn), by rw [hbs]; exact c8,
          by rw [hbs, b2]; exact c9, by rw [b2]; exact c10, by rw [hbs]; exact c11,
          fun t' ht' h => ?_⟩
        by_cases hte : t' = T
        · subst hte
          by_cases hl : lc < A0.c cU
          · rw [if_pos hl] at hout
            rw [hout.2, b2]
            have : ¬ (A0.v vBF = 0 ∨ lc < A0.c cBest) := fun h' => hcond ⟨hl, h'⟩
            push Not at this; exact this.2
          · rw [if_neg hl] at hout
            rw [hout.1, hT0] at h; norm_num at h
        · obtain ⟨e1', f1'⟩ := hpendT t' ht' hte
          rw [e1'] at h; rw [f1', b2]; exact c12 t' ht' h
  · have hroom := hI.room
    rw [stkW_append, stkW_single, xm_treeC_leaf O U 1 nd (by rw [ht]; simp)] at hroom
    omega

end ChenCapacityTerminals.Exact.XV


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.XV

open ChenCapacityTerminals.Exact

variable {G : Network} {r : ℕ} {b : ℕ → ℕ} {J : Finset ℕ} {U η : ℝ}
variable {K : ℕ} {O : ExactQuery → ExactAnswer}

structure Popped (A0 A1 : XSt) (s p : ℕ) : Prop where
  a : A1.a = A0.a
  e : A1.e = A0.e
  f : A1.f = A0.f
  c : A1.c = A0.c
  v : ∀ z : Fin NV, z ∉ [vSP, vP, 56, 57, 58, 59, 60, 61] → A1.v z = A0.v z
  sp : A1.v vSP = s
  p : A1.v vP = p

set_option maxHeartbeats 1000000 in
theorem leaf_branch {leaf : XS} (hL : LeafSpec leaf) (hO : LawfulExactOracle O)
    (hP : BatchParameters G r b J U η) {Fm : ℕ}
    (hK : 64 * (Fm + 8 * (G.vertices.card + G.arcs.length + J.card + 1) + 100) ≤ K)
    {A0 A1 : XSt} {rest : List (ℕ × Node)} {p fp : ℕ} {nd : Node}
    (hI : MInv G r b J U η O Fm A0 (rest ++ [(p, nd)]) fp) (hJ1 : nd.J.length = 1)
    (hA1 : Popped A0 A1 rest.length p) :
    XRuns K O leaf A1 (600 * (nd.k + nd.arcs.length + 1)) (nd.k + nd.arcs.length)
      (fun B => MInv G r b J U η O Fm B rest (fp + nd.k + nd.arcs.length + 1)) := by
  obtain ⟨t, ht⟩ := List.length_eq_one_iff.1 hJ1
  have hmem : (p, nd) ∈ rest ++ [(p, nd)] := List.mem_append_right _ (List.mem_singleton_self _)
  obtain ⟨hnd, hok, hJne, hp0, hpend⟩ := hI.nodes _ hmem
  dsimp only at hnd hok hJne hp0 hpend
  have hwf := xm_wf hP hok
  have hnd1 : NodeAt A1 p nd := hnd.frame (fun n _ _ _ => by rw [hA1.e]) (fun n _ _ => by rw [hA1.f])
  have hv : ∀ z : Fin NV, z.val < 16 → z ∉ [vSP, vP] → A1.v z = A0.v z := by
    intro z hz hzn
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hzn
    apply hA1.v
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    refine ⟨hzn.1, hzn.2, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (rintro rfl; revert hz; decide)
  have hroom := hI.room
  have h2N := p0_ge G J
  have hbf : A1.v vBF = 0 ∨ A1.v vBF = 1 := by
    rw [hv vBF (by decide) (by decide)]; exact hI.best.bf
  have hrun := hL K O A1 p nd G.vertices.card G.arcs.length J.card t fp hnd1 hwf ht
    (xm_leaf_valid hP hok ht) hA1.p (by rw [hv vFP (by decide) (by decide)]; exact hI.vfp)
    hpend (by rw [hv vONE (by decide) (by decide)]; exact hI.one)
    (by rw [hv vN (by decide) (by decide)]; exact hI.vn) (by omega) hbf
    (by unfold Room; omega)
  refine hrun.mono le_rfl le_rfl ?_
  rintro B ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩
  rw [hA1.e] at b3 b5
  rw [hA1.f] at b4 b5
  rw [hA1.c] at b5 b6 b9
  rw [hv vBF (by decide) (by decide)] at b6
  rw [hv vBRB (by decide) (by decide), hv vBK (by decide) (by decide),
    hv vBPH (by decide) (by decide)] at b6
  refine minv_after_leaf hO hP hI ht ?_ ?_ b9 ?_ ?_ ?_ b2 b3 b4 b5 b6
  · rw [b8 vONE (by decide) (by decide), hv vONE (by decide) (by decide)]
  · rw [b8 vN (by decide) (by decide), hv vN (by decide) (by decide)]
  · intro i _; rw [b7, hA1.a]
  · rw [b8 vSP (by decide) (by decide), hA1.sp]
  · rw [b1]; push_cast; ring

end ChenCapacityTerminals.Exact.XV


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.XV

open ChenCapacityTerminals.Exact

variable {G : Network} {r : ℕ} {b : ℕ → ℕ} {J : Finset ℕ} {U η : ℝ}
variable {K : ℕ} {O : ExactQuery → ExactAnswer}

def pushL (c : ℕ) (ch : Node) : List (ℕ × Node) := if ch.J = [] then [] else [(c, ch)]

theorem pend_pushL (c : ℕ) (ch : Node) : pend (pushL c ch) = ch.J.map ch.ph := by
  unfold pushL; split_ifs with h <;> simp [pend, h]

theorem stkW_pushL (O : ExactQuery → ExactAnswer) (U : ℝ) (w c : ℕ) (ch : Node) :
    stkW O U w (pushL c ch) = if ch.J = [] then 0 else treeC O U w ch := by
  unfold pushL; split_ifs with h <;> simp [stkW]

theorem pushL_length (c : ℕ) (ch : Node) :
    (pushL c ch).length = if ch.J = [] then 0 else 1 := by
  unfold pushL; split_ifs <;> simp

theorem subL_sublist (l : List ℕ) (lo hi : ℕ) : (subL l lo hi).Sublist l :=
  (List.take_sublist _ _).trans (List.drop_sublist _ _)

theorem halves_append (nd : Node) : nd.half1 ++ nd.half2 = nd.J := by
  unfold Node.half1 Node.half2 subL
  simp only [List.drop_zero, Nat.sub_zero]
  rw [List.take_of_length_le (l := List.drop _ _) (by simp)]
  exact List.take_append_drop _ _

theorem treeC_ge_one (O : ExactQuery → ExactAnswer) (U : ℝ) (nd : Node) : 1 ≤ treeC O U 1 nd := by
  rcases Nat.lt_or_ge nd.J.length 2 with h | h
  · rw [xm_treeC_leaf O U 1 nd (by omega)]; omega
  · rw [xm_treeC_node O U 1 nd h]; omega

theorem stkW_ge_length (O : ExactQuery → ExactAnswer) (U : ℝ) (stk : List (ℕ × Node)) :
    stk.length ≤ stkW O U 1 stk := by
  induction stk with
  | nil => simp [stkW]
  | cons x xs ih =>
    have := treeC_ge_one O U x.2
    simp only [stkW, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢; omega

def intCost (nd : Node) : ℕ :=
  21 * nd.J.length + 40 + halfCost nd (nd.J.length / 2) +
    halfCost nd (nd.J.length - nd.J.length / 2)

theorem intCost_key (nd : Node) : (2 + (2 + ((nd.J.length * (14 + 7) + 10) + 0)) + (2 + 2)) +
    (halfCost nd (nd.J.length / 2) + (22 + (halfCost nd (nd.J.length - nd.J.length / 2) + 0))) ≤
    intCost nd := by
  unfold intCost; omega

set_option maxHeartbeats 2000000 in
theorem internal_branch {enc child : XS} (hE : EncSpec enc) (hC : ChildSpec child)
    (hO : LawfulExactOracle O) (hP : BatchParameters G r b J U η) {Fm : ℕ}
    (hK : 64 * (Fm + 8 * (G.vertices.card + G.arcs.length + J.card + 1) + 100) ≤ K)
    {A0 A1 : XSt} {rest : List (ℕ × Node)} {p fp : ℕ} {nd : Node}
    (hI : MInv G r b J U η O Fm A0 (rest ++ [(p, nd)]) fp) (hJ2 : 2 ≤ nd.J.length)
    (hA1 : Popped A0 A1 rest.length p) (h60 : A1.v 60 = nd.J.length) :
    XRuns K O (internal enc child) A1 (intCost nd)
      ((encQ nd nd.half1 U).graph.size + (encQ nd nd.half2 U).graph.size)
      (fun B => ∃ L fp', MInv G r b J U η O Fm B (rest ++ L) fp' ∧
        stkW O U 1 L + ((encQ nd nd.half1 U).graph.size + 1) + ((encQ nd nd.half2 U).graph.size + 1)
          = treeC O U 1 nd ∧
        stkW O U 0 L + (encQ nd nd.half1 U).graph.size + (encQ nd nd.half2 U).graph.size
          = treeC O U 0 nd) := by
  set N := G.vertices.card
  set nJ := nd.J.length with hnJ
  have hmem : (p, nd) ∈ rest ++ [(p, nd)] := List.mem_append_right _ (List.mem_singleton_self _)
  obtain ⟨hnd, hok, hJne, hp0, hpend⟩ := hI.nodes _ hmem
  dsimp only at hnd hok hJne hp0 hpend
  have hwf := xm_wf hP hok
  have hroom := hI.room
  rw [stkW_append, stkW_single] at hroom
  have hlenle := stkW_ge_length O U rest
  have hT1 := xm_treeC_node O U 1 nd hJ2
  have hT0 := xm_treeC_node O U 0 nd hJ2
  have hh1 : nd.half1 = subL nd.J 0 (nJ / 2) := rfl
  have hh2 : nd.half2 = subL nd.J (nJ / 2) nJ := rfl
  have hRoom : Room K (N + G.arcs.length + J.card + 1) Fm := hK
  have hsz : nodeSize nd = 5 + 3 * nd.arcs.length + nd.J.length + nd.k := rfl
  have hv : ∀ z : Fin NV, z.val < 16 → z ∉ [vSP, vP] → A1.v z = A0.v z := by
    intro z hz hzn
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hzn
    apply hA1.v
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    refine ⟨hzn.1, hzn.2, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (rintro rfl; revert hz; decide)
  have hone1 : A1.v vONE = 1 := by rw [hv vONE (by decide) (by decide)]; exact hI.one
  unfold internal
  rw [hh1, hh2] at hT1 hT0 ⊢
  set H1 := subL nd.J 0 (nJ / 2) with hH1
  set H2 := subL nd.J (nJ / 2) nJ with hH2
  set Q1 := encQ nd H1 U with hQ1
  set Q2 := encQ nd H2 U with hQ2
  have hQ1s : Q1.graph.size = nd.k + 1 + nd.arcs.length + nJ / 2 := by
    rw [hQ1, xm_encQ_size, xmn_subL_length _ _ _ (by omega)]; omega
  have hQ2s : Q2.graph.size = nd.k + 1 + nd.arcs.length + (nJ - nJ / 2) := by
    rw [hQ2, xm_encQ_size, xmn_subL_length _ _ _ le_rfl]
  have hwc : wcost setH2 = 22 := by decide
  have hwh : wcost halveBody = 14 := by decide
  have hc0 : cC 0 = 2 := by decide
  refine XRuns.mono (c := (cC 0 + (cC 0 + ((nJ * (wcost halveBody + 7) + 10) + 0)) + (cC 0 + 2)) +
      (halfCost nd (nJ / 2 - 0) + (wcost setH2 + (halfCost nd (nJ - nJ / 2) + 0))))
    (V := 0 + (Q1.graph.size + (0 + (Q2.graph.size + 0)))) ?_ ?_ (by omega) (fun _ h => h)
  rotate_left
  · rw [hwc, hwh, hc0, Nat.sub_zero]; exact intCost_key nd
  have hfpF : fp ≤ Fm := by omega

  refine XRuns.seqs_cons (setH1_runs (K := K) (O := O) A1 nJ h60 hone1 (by omega)) ?_
  rintro A2 ⟨a2a, a2e, a2f, a2c, a2v, a2lo, a2hi⟩
  have hA2v : ∀ z : Fin NV, z.val < 16 → z ∉ [vSP, vP, vLO, vHI] → A2.v z = A0.v z := by
    intro z hz hzn
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hzn
    rw [a2v z (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      refine ⟨hzn.2.2.1, hzn.2.2.2, ?_, ?_, ?_, ?_, ?_⟩ <;> (rintro rfl; revert hz; decide))]
    exact hv z hz (by simp [hzn.1, hzn.2.1])
  have hnd2 : NodeAt A2 p nd := hnd.frame (fun n _ _ _ => by rw [a2e, hA1.e])
    (fun n _ _ => by rw [a2f, hA1.f])
  have hp2 : A2.v vP = p := by rw [a2v vP (by decide), hA1.p]
  have hsp2 : A2.v vSP = rest.length := by rw [a2v vSP (by decide), hA1.sp]
  have hF1 : fp + 8 * (Q1.graph.size + 1) ≤ Fm := by omega
  have hval1 : Q1.Valid := xm_enc_valid hP hok (fun t ht => (subL_sublist _ _ _).subset ht)
  have hrun1 := halfStep_runs (K := K) (O := O) hE hC hO A2 p nd N G.arcs.length J.card 0 (nJ / 2)
    fp rest.length Fm U hnd2 hwf hp2 (by rw [a2lo]; simp) a2hi (by omega) (by omega)
    (by rw [hA2v vFP (by decide) (by decide)]; exact hI.vfp) hpend
    (by rw [hA2v vONE (by decide) (by decide)]; exact hI.one)
    (by rw [a2c, hA1.c]; exact hI.cu) hsp2 hval1 hF1 hRoom (by omega)
  refine XRuns.seqs_cons hrun1 ?_
  rintro A3 ⟨c1, hc1, hc1e, a3fp, a3nd, a3e, a3f, a3a, a3sp, a3top, a3k, a3u, a3b⟩
  have hch1 : chOf O U nd H1 = nd.child H1 (O Q1).shore := rfl
  have hq1 : (encQ nd (subL nd.J 0 (nJ / 2)) U).graph.size = Q1.graph.size := rfl
  rw [hq1] at hc1e
  rw [hch1] at hc1e a3fp a3nd a3sp a3top
  set ch1 := nd.child H1 (O Q1).shore with hch1def
  have hchs1 := child_size_le nd H1 (O Q1).shore
  rw [← hch1def] at hchs1
  have hA3v : ∀ z : Fin NV, z.val < 16 → z ∉ [vSP, vP, vLO, vHI, vFP, vQ, vRB, vCJ, vCP] →
      A3.v z = A0.v z := by
    intro z hz hzn
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hzn
    rw [a3k z hz (by simp [hzn])]
    exact hA2v z hz (by simp [hzn])
  have hnd3 : NodeAt A3 p nd := hnd.frame (fun n _ _ _ => by rw [a3e n (by omega), a2e, hA1.e])
    (fun n _ _ => by rw [a3f n (by omega), a2f, hA1.f])
  have hp3 : A3.v vP = p := by rw [a3k vP (by decide) (by decide)]; exact hp2
  have hone3 : A3.v vONE = 1 := by rw [hA3v vONE (by decide) (by decide)]; exact hI.one

  refine XRuns.seqs_cons (setH2_runs (K := K) (O := O) A3 p nd hnd3 hp3 hone3 (by omega)) ?_
  rintro A4 ⟨a4a, a4e, a4f, a4c, a4v, a4lo, a4hi⟩
  have hA4v : ∀ z : Fin NV, z.val < 16 → z ∉ [vSP, vP, vLO, vHI, vFP, vQ, vRB, vCJ, vCP] →
      A4.v z = A0.v z := by
    intro z hz hzn
    have hzn' := hzn
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hzn
    rw [a4v z (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      refine ⟨hzn.2.2.1, hzn.2.2.2.1, ?_, ?_, ?_, ?_, ?_⟩ <;> (rintro rfl; revert hz; decide))]
    exact hA3v z hz hzn'
  have hnd4 : NodeAt A4 p nd := hnd3.frame (fun n _ _ _ => by rw [a4e]) (fun n _ _ => by rw [a4f])
  have hp4 : A4.v vP = p := by rw [a4v vP (by decide)]; exact hp3
  have hlo4 : A4.v vLO = (nJ / 2 : ℕ) := by
    rw [a4lo, a3k vHI (by decide) (by decide)]; exact a2hi
  have hfp4 : A4.v vFP = (c1 + nodeSize ch1 : ℕ) := by rw [a4v vFP (by decide)]; exact a3fp
  have hu4 : A4.c cU = U := by rw [a4c, a3u, a2c, hA1.c]; exact hI.cu
  have hsp4 : A4.v vSP = (rest.length + (if ch1.J = [] then 0 else 1) : ℕ) := by
    rw [a4v vSP (by decide)]; exact a3sp
  have hval2 : Q2.Valid := xm_enc_valid hP hok (fun t ht => (subL_sublist _ _ _).subset ht)
  have hF2 : c1 + nodeSize ch1 + 8 * (Q2.graph.size + 1) ≤ Fm := by omega
  have hrun2 := halfStep_runs (K := K) (O := O) hE hC hO A4 p nd N G.arcs.length J.card (nJ / 2) nJ
    (c1 + nodeSize ch1) (rest.length + (if ch1.J = [] then 0 else 1)) Fm U hnd4 hwf hp4 hlo4 a4hi
    (by omega) le_rfl hfp4 (by omega)
    (by rw [hA4v vONE (by decide) (by decide)]; exact hI.one) hu4 hsp4 hval2 hF2 hRoom
    (by split_ifs <;> omega)
  refine XRuns.seqs_cons hrun2 ?_
  rintro A5 ⟨c2, hc2, hc2e, a5fp, a5nd, a5e, a5f, a5a, a5sp, a5top, a5k, a5u, a5b⟩
  have hch2 : chOf O U nd H2 = nd.child H2 (O Q2).shore := rfl
  have hq2 : (encQ nd (subL nd.J (nJ / 2) nJ) U).graph.size = Q2.graph.size := rfl
  rw [hq2] at hc2e
  rw [hch2] at hc2e a5fp a5nd a5sp a5top
  set ch2 := nd.child H2 (O Q2).shore with hch2def
  refine (XRuns.seqs_nil _).mono le_rfl le_rfl ?_
  intro A6 hA6; rw [hA6]
  have hchs2 := child_size_le nd H2 (O Q2).shore
  rw [← hch2def] at hchs2
  obtain ⟨xc1, xr1, xp1⟩ := xm_child hP hO hok hJ2 (H := H1) (Or.inl rfl)
  obtain ⟨xc2, xr2, xp2⟩ := xm_child hP hO hok hJ2 (H := H2) (Or.inr rfl)
  rw [← hQ1, ← hch1def] at xc1 xp1
  rw [← hQ1] at xr1
  rw [← hQ2, ← hch2def] at xc2 xp2
  rw [← hQ2] at xr2
  have hA5v : ∀ z : Fin NV, z.val < 16 → z ∉ [vSP, vP, vLO, vHI, vFP, vQ, vRB, vCJ, vCP] →
      A5.v z = A0.v z := by
    intro z hz hzn
    have hzn' := hzn
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hzn
    rw [a5k z hz (by simp [hzn])]
    exact hA4v z hz hzn'
  have hfp1 : fp ≤ c1 + nodeSize ch1 := by omega
  have he5 : ∀ n, n < fp → A5.e n = A0.e n := fun n hn => by
    rw [a5e n (by omega), a4e, a3e n hn, a2e, hA1.e]
  have hf5 : ∀ n, n < fp → A5.f n = A0.f n := fun n hn => by
    rw [a5f n (by omega), a4f, a3f n hn, a2f, hA1.f]
  have hH12 : H1 ++ H2 = nd.J := halves_append nd
  refine ⟨pushL c1 ch1 ++ pushL c2 ch2, c2 + nodeSize ch2, ?_, ?_, ?_⟩
  rotate_left
  · rw [stkW_append, stkW_pushL, stkW_pushL, hT1]; ring
  · rw [stkW_append, stkW_pushL, stkW_pushL, hT0]; ring
  refine minv_after_internal hP hI ?_ ?_ ?_ he5 hf5 ?_ ?_ ?_ ?_ ?_ ?_ ?_ a5fp (by omega) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> (refine hA5v _ ?_ ?_ <;> decide)
  · rw [a5u, a4c, a3u, a2c, hA1.c]
  · rw [a5b, a4c, a3b, a2c, hA1.c]
  · intro i hi
    rw [a5a i (by split_ifs <;> omega), a4a, a3a i hi, a2a, hA1.a]
  · rw [a5sp]; simp only [List.length_append, pushL_length]; push_cast; ring
  · intro i hi
    simp only [List.length_append, pushL_length] at hi
    by_cases e1 : ch1.J = [] <;> by_cases e2 : ch2.J = [] <;>
      simp only [e1, e2, if_true, if_false] at hi a5sp a5top hi ⊢
    · omega
    · have : i = 0 := by omega
      subst this
      simp only [pushL, e1, e2, if_true, if_false, List.nil_append, List.map_cons, List.map_nil]
      rw [a5top (by simpa using e2)]; simp
    · have : i = 0 := by omega
      subst this
      simp only [pushL, e1, e2, if_true, if_false, List.append_nil, List.map_cons, List.map_nil,
        Nat.add_zero]
      rw [a5a _ (by rw [if_neg e1]; omega), a4a, a3top e1]; simp
    · simp only [pushL, e1, e2, if_true, if_false, List.cons_append, List.nil_append,
        List.map_cons, List.map_nil]
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      · simp only [Nat.add_zero]
        rw [a5a _ (by rw [if_neg e1]; omega), a4a, a3top e1]; simp
      · rw [a5top e2]; simp
  · intro pn hpn
    rcases List.mem_append.1 hpn with h | h
    · unfold pushL at h
      split_ifs at h with e1
      · simp at h
      · rw [List.mem_singleton] at h; subst h
        exact ⟨a3nd.frame (fun n _ hn _ => by rw [a5e n (by omega), a4e])
          (fun n _ hn => by rw [a5f n (by omega), a4f]), xc1, e1, hc1,
          show c1 + nodeSize ch1 ≤ c2 + nodeSize ch2 by omega⟩
    · unfold pushL at h
      split_ifs at h with e2
      · simp at h
      · rw [List.mem_singleton] at h; subst h
        exact ⟨a5nd, xc2, e2, by omega, le_rfl⟩
  · rw [List.pairwise_append]
    refine ⟨by unfold pushL; split_ifs <;> simp, by unfold pushL; split_ifs <;> simp,
      fun a ha c hc => ?_⟩
    unfold pushL at ha hc
    split_ifs at ha hc <;> simp at ha hc
    subst ha; subst hc; simp; omega
  · rw [pend_append, pend_pushL, pend_pushL, xp1, xp2, ← hH12, List.map_append]
    exact (List.filter_sublist.map _).append (List.filter_sublist.map _)
  · intro x hx hnp
    rw [pend_append, pend_pushL, pend_pushL, xp1, xp2] at hnp
    rw [← hH12] at hx
    rcases List.mem_append.1 hx with h | h
    · by_cases hS : x ∈ (O Q1).shore
      · exact absurd (List.mem_append_left _ (List.mem_map_of_mem (List.mem_filter.2 ⟨h, by simpa using hS⟩))) hnp
      · exact xr1 x h hS
    · by_cases hS : x ∈ (O Q2).shore
      · exact absurd (List.mem_append_right _ (List.mem_map_of_mem (List.mem_filter.2 ⟨h, by simpa using hS⟩))) hnp
      · exact xr2 x h hS
  · rw [stkW_append, stkW_pushL, stkW_pushL, hT1]; omega

end ChenCapacityTerminals.Exact.XV


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.XV

open ChenCapacityTerminals.Exact

variable {G : Network} {r : ℕ} {b : ℕ → ℕ} {J : Finset ℕ} {U η : ℝ}
variable {K : ℕ} {O : ExactQuery → ExactAnswer}

theorem MInv.frameV {Fm : ℕ} {A B : XSt} {stk : List (ℕ × Node)} {fp : ℕ}
    (hI : MInv G r b J U η O Fm A stk fp) (ha : B.a = A.a) (he : B.e = A.e) (hf : B.f = A.f)
    (hc : B.c = A.c) (hv : ∀ x ∈ [vONE, vN, vFP, vSP, vBF, vBRB, vBK, vBPH], B.v x = A.v x) :
    MInv G r b J U η O Fm B stk fp := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hv
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8⟩ := hv
  have hb := hI.best
  refine ⟨by rw [v1]; exact hI.one, by rw [v2]; exact hI.vn, by rw [hc]; exact hI.cu,
    by rw [v3]; exact hI.vfp, by rw [v4]; exact hI.sp, fun i hi => by rw [ha]; exact hI.astk i hi,
    fun pn hpn => ?_, hI.sorted, hI.pnodup, fun t ht => by rw [he]; exact hI.pzero t ht,
    fun t ht hn => (hI.res t ht hn).congr (by rw [he]) (by rw [hf]),
    fun v hv => by rw [he]; exact hI.outz v hv, ⟨by rw [v5]; exact hb.bf,
      fun h0 => by rw [he]; exact hb.zero (by rw [← v5]; exact h0), fun h1 => ?_⟩, hI.p0, hI.room⟩
  · obtain ⟨h1, h2⟩ := hI.nodes pn hpn
    exact ⟨h1.frame (fun n _ _ _ => by rw [he]) (fun n _ _ => by rw [hf]), h2⟩
  · rw [v5] at h1
    obtain ⟨brb, bk, bph, e1, e2, e3, rest⟩ := hb.one h1
    rw [← v6, ← v7, ← v8, ← he, ← hc] at *
    rw [← hf] at rest
    exact ⟨brb, bk, bph, e1, e2, e3, rest⟩

def LInv (G : Network) (r : ℕ) (b : ℕ → ℕ) (J : Finset ℕ) (U η : ℝ)
    (O : ExactQuery → ExactAnswer) (Fm : ℕ) (g : List (ℕ × Node) × ℕ) (A : XSt) : Prop :=
  MInv G r b J U η O Fm A g.1 g.2 ∧ A.v vGO = -(g.1.length : ℤ)

theorem setGO_minv {Fm : ℕ} {A : XSt} {stk : List (ℕ × Node)} {fp : ℕ}
    (hI : MInv G r b J U η O Fm A stk fp) (hK : stk.length ≤ K) :
    XRuns K O setGO A (wcost setGO) 0 (LInv G r b J U η O Fm (stk, fp)) := by
  refine (setGO_runs A stk.length hI.sp hK).mono le_rfl le_rfl ?_
  rintro B ⟨ha, he, hf, hc, hv, hgo⟩
  refine ⟨hI.frameV ha he hf hc ?_, hgo⟩
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (refine hv _ ?_; decide)

theorem leaf_pot (X a c : ℕ) :
    1000 * X + (51 + (600 * (a + c + 1) + 5 + (3 + 0))) + 5 ≤ 1000 * (X + (a + c + 1)) := by
  omega

theorem leaf_vol (X a c : ℕ) : X + (0 + (a + c + (0 + 0))) ≤ X + (a + c + 0) := by omega

theorem body_cost_int (nd : Node) (q1 q2 : ℕ)
    (h1 : q1 = nd.k + 1 + nd.arcs.length + nd.J.length / 2)
    (h2 : q2 = nd.k + 1 + nd.arcs.length + (nd.J.length - nd.J.length / 2)) :
    51 + (intCost nd + 5) + 3 + 5 ≤ 1000 * ((q1 + 1) + (q2 + 1)) := by
  unfold intCost halfCost; subst h1; subst h2; omega

theorem int_pot (X Y C q1 q2 : ℕ) (h : 51 + (C + 5) + 3 + 5 ≤ 1000 * ((q1 + 1) + (q2 + 1))) :
    1000 * (X + Y) + (51 + (C + 5 + (3 + 0))) + 5 ≤ 1000 * (X + (Y + (q1 + 1) + (q2 + 1))) := by
  omega

theorem int_vol (X Y q1 q2 : ℕ) : X + Y + (0 + (q1 + q2 + (0 + 0))) ≤ X + (Y + q1 + q2) := by omega

set_option maxHeartbeats 2000000 in
theorem body_step {enc child leaf : XS} (hE : EncSpec enc) (hC : ChildSpec child)
    (hL : LeafSpec leaf) (hO : LawfulExactOracle O) (hP : BatchParameters G r b J U η) {Fm : ℕ}
    (hK : 64 * (Fm + 8 * (G.vertices.card + G.arcs.length + J.card + 1) + 100) ≤ K)
    (g : List (ℕ × Node) × ℕ) (A : XSt) (hg : LInv G r b J U η O Fm g A) (hgo : A.v vGO < 0) :
    ∃ k w, XRuns K O (mainBody enc child leaf) A k w (fun A' => ∃ g',
      LInv G r b J U η O Fm g' A' ∧ 1000 * stkW O U 1 g'.1 + k + 5 ≤ 1000 * stkW O U 1 g.1 ∧
        stkW O U 0 g'.1 + w ≤ stkW O U 0 g.1) := by
  obtain ⟨hI, hgv⟩ := hg
  obtain ⟨stk, fp⟩ := g
  dsimp only at hI hgv ⊢
  rcases List.eq_nil_or_concat' stk with h | ⟨rest, ⟨p, nd⟩, rfl⟩
  · subst h; simp at hgv; rw [hgv] at hgo; exact absurd hgo (lt_irrefl 0)
  have hmem : (p, nd) ∈ rest ++ [(p, nd)] := List.mem_append_right _ (List.mem_singleton_self _)
  obtain ⟨hnd, hok, hJne, hp0, hpend⟩ := hI.nodes _ hmem
  dsimp only at hnd hok hJne hp0 hpend
  have hroom := hI.room
  rw [stkW_append, stkW_single] at hroom
  have hlenle := stkW_ge_length O U rest
  have hsz : nodeSize nd = 5 + 3 * nd.arcs.length + nd.J.length + nd.k := rfl
  have hJpos : 1 ≤ nd.J.length := List.length_pos_iff.2 hJne
  have hsp : A.v vSP = ((rest.length + 1 : ℕ) : ℤ) := by rw [hI.sp]; simp
  have hst : A.a aStk rest.length = p := by
    rw [hI.astk _ (by simp)]
    rw [List.map_append, List.getD_append_right _ _ _ _ (by simp)]; simp
  have hpop := popNJ_runs (K := K) (O := O) A rest.length p nd hnd hsp hst hI.one (by omega)
    (by omega)
  by_cases hleaf : nd.J.length < 2
  · have hJ1 : nd.J.length = 1 := by omega
    refine ⟨wcost popNJ + ((600 * (nd.k + nd.arcs.length + 1) + 5) + (wcost setGO + 0)),
      0 + ((nd.k + nd.arcs.length) + (0 + 0)), ?_⟩
    unfold mainBody
    refine XRuns.seqs_cons hpop ?_
    rintro A1 ⟨a1a, a1e, a1f, a1c, a1v, a1sp, a1p, a160, a161⟩
    have hP1 : Popped A A1 rest.length p := ⟨a1a, a1e, a1f, a1c, a1v, a1sp, a1p⟩
    have hc61 : A1.v 61 < 0 := by rw [a161]; omega
    have hite := XRuns.ite (K := K) (O := O) (c := 61) (a := leaf) (b := internal enc child)
      (ca := 600 * (nd.k + nd.arcs.length + 1)) (cb := 600 * (nd.k + nd.arcs.length + 1))
      (fun _ => leaf_branch hL hO hP hK hI hJ1 hP1) (fun h => absurd hc61 h)
    rw [Nat.max_self] at hite
    refine XRuns.seqs_cons hite ?_
    intro B hB
    refine XRuns.seqs_cons (V1 := 0) (setGO_minv hB (by omega)) ?_
    intro B2 hB2
    refine (XRuns.seqs_nil _).mono le_rfl le_rfl ?_
    intro B3 e3; rw [e3]
    refine ⟨(rest, fp + nd.k + nd.arcs.length + 1), hB2, ?_, ?_⟩
    · dsimp only
      rw [stkW_append, stkW_single, xm_treeC_leaf O U 1 nd (by omega)]
      have h1 : wcost popNJ = 51 := by decide
      have h2 : wcost setGO = 3 := by decide
      rw [h1, h2]; exact leaf_pot _ _ _
    · dsimp only
      rw [stkW_append, stkW_single, xm_treeC_leaf O U 0 nd (by omega)]
      exact leaf_vol _ _ _
  · have hJ2 : 2 ≤ nd.J.length := by omega
    refine ⟨wcost popNJ + ((intCost nd + 5) + (wcost setGO + 0)),
      0 + (((encQ nd nd.half1 U).graph.size + (encQ nd nd.half2 U).graph.size) + (0 + 0)), ?_⟩
    unfold mainBody
    refine XRuns.seqs_cons hpop ?_
    rintro A1 ⟨a1a, a1e, a1f, a1c, a1v, a1sp, a1p, a160, a161⟩
    have hP1 : Popped A A1 rest.length p := ⟨a1a, a1e, a1f, a1c, a1v, a1sp, a1p⟩
    have hc61 : ¬ A1.v 61 < 0 := by rw [a161]; omega
    have hite := XRuns.ite (K := K) (O := O) (c := 61) (a := leaf) (b := internal enc child)
      (ca := intCost nd) (cb := intCost nd)
      (fun h => absurd h hc61) (fun _ => internal_branch hE hC hO hP hK hI hJ2 hP1 a160)
    rw [Nat.max_self] at hite
    refine XRuns.seqs_cons hite ?_
    rintro B ⟨L, fp', hB, hw1, hw0⟩
    have hLK : (rest ++ L).length ≤ K := by
      have := hB.room; have := stkW_ge_length O U (rest ++ L); omega
    refine XRuns.seqs_cons (V1 := 0) (setGO_minv hB hLK) ?_
    intro B2 hB2
    refine (XRuns.seqs_nil _).mono le_rfl le_rfl ?_
    intro B3 e3; rw [e3]
    refine ⟨(rest ++ L, fp'), hB2, ?_, ?_⟩
    · dsimp only
      rw [stkW_append, stkW_append, stkW_single, ← hw1]
      have h1 : wcost popNJ = 51 := by decide
      have h2 : wcost setGO = 3 := by decide
      rw [h1, h2]
      exact int_pot _ _ _ _ _ (body_cost_int nd _ _ (by rw [xm_encQ_size, xm_half1_length])
        (by rw [xm_encQ_size, xm_half2_length]))
    · dsimp only
      rw [stkW_append, stkW_append, stkW_single, ← hw0]
      exact int_vol _ _ _ _

end ChenCapacityTerminals.Exact.XV


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.XV

open ChenCapacityTerminals.Exact

variable {G : Network} {r : ℕ} {b : ℕ → ℕ} {J : Finset ℕ} {U η : ℝ}
variable {K : ℕ} {O : ExactQuery → ExactAnswer}

noncomputable def FmOf (G : Network) (r : ℕ) (J : Finset ℕ) (O : ExactQuery → ExactAnswer) (U : ℝ) : ℕ :=
  p0Of G J + nodeSize (rootNode G r J) + 8 * treeC O U 1 (rootNode G r J)

theorem root_pend (hP : BatchParameters G r b J U η) (p0 : ℕ) :
    pend [(p0, rootNode G r J)] = J.toList := by
  rw [pend_single]
  conv_rhs => rw [← List.map_id J.toList]
  apply List.map_congr_left
  intro x hx
  have hx' := J_lt hP (Finset.mem_toList.1 hx)
  simp only [rootNode, Node.ph, id]
  rw [List.getD_eq_getElem _ _ (by simpa using hx')]
  simp

theorem minv_root (hP : BatchParameters G r b J U η) (B : XSt)
    (hB : NodeAt B (p0Of G J) (rootNode G r J) ∧ B.a aStk 0 = p0Of G J ∧ B.v vSP = 1 ∧
        B.v vFP = p0Of G J + nodeSize (rootNode G r J) ∧
        (∀ v, v < 2 * G.vertices.card → B.e v = 0) ∧ B.v vBF = 0 ∧ B.v vONE = 1 ∧
        B.v vN = G.vertices.card ∧ B.c cU = U) :
    MInv G r b J U η O (FmOf G r J O U) B [(p0Of G J, rootNode G r J)]
      (p0Of G J + nodeSize (rootNode G r J)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hB
  have hJ : ∀ t ∈ J, t < G.vertices.card := fun t ht => J_lt hP ht
  have hpend := root_pend hP (p0Of G J)
  refine ⟨h7, h8, h9, h4, by rw [h3]; rfl, fun i hi => ?_, fun pn hpn => ?_, List.pairwise_singleton _ _,
    by rw [hpend]; exact J.nodup_toList, fun t ht => ?_, fun t ht hn => ?_, fun v hv => h5 _ (by omega),
    ⟨Or.inl h6, fun _ t ht => by rw [h5 t (by have := hJ t ht; omega)]; norm_num,
      fun h => by rw [h6] at h; norm_num at h⟩, by omega, ?_⟩
  · simp at hi; subst hi; simpa using h2
  · simp only [List.mem_singleton] at hpn; subst hpn
    refine ⟨h1, xm_root hP, ?_, le_rfl, le_rfl⟩
    simp only [rootNode]
    intro h; rw [List.eq_nil_iff_forall_not_mem] at h
    obtain ⟨t, ht⟩ := hP.2.2.2.2.2.1
    exact h t (Finset.mem_toList.2 ht)
  · rw [hpend] at ht; exact h5 t (by have := hJ t (Finset.mem_toList.1 ht); omega)
  · rw [hpend] at hn; exact absurd (Finset.mem_toList.2 ht) hn
  · rw [stkW_single]; unfold FmOf; omega

theorem mainLoop_runs {enc child leaf : XS} (hE : EncSpec enc) (hC : ChildSpec child)
    (hL : LeafSpec leaf) (hO : LawfulExactOracle O) (hP : BatchParameters G r b J U η)
    (hK : 64 * (FmOf G r J O U + 8 * (G.vertices.card + G.arcs.length + J.card + 1) + 100) ≤ K)
    (A : XSt) (stk : List (ℕ × Node)) (fp : ℕ)
    (hI : MInv G r b J U η O (FmOf G r J O U) A stk fp) :
    XRuns K O (mainLoop enc child leaf) A (wcost setGO + ((1000 * stkW O U 1 stk + 5) + 0))
      (0 + (stkW O U 0 stk + 0))
      (fun A' => ∃ fp', MInv G r b J U η O (FmOf G r J O U) A' [] fp') := by
  have hlen : stk.length ≤ K := by
    have := hI.room; have := stkW_ge_length O U stk; omega
  refine XRuns.seqs_cons (setGO_minv hI hlen) ?_
  intro A1 hA1
  have hloop := xloop_ghost (K := K) (O := O) vGO (mainBody enc child leaf)
    (LInv G r b J U η O (FmOf G r J O U)) (fun g => 1000 * stkW O U 1 g.1) (fun g => stkW O U 0 g.1)
    (fun g A hg hgo => body_step hE hC hL hO hP hK g A hg hgo) (stk, fp) A1 hA1
  refine XRuns.seqs_cons hloop ?_
  rintro A2 ⟨⟨stk', fp'⟩, ⟨hI2, hgo⟩, hn⟩
  refine (XRuns.seqs_nil _).mono le_rfl le_rfl ?_
  intro A3 e3; rw [e3]
  dsimp only at hI2 hgo
  have : stk' = [] := by
    rcases stk' with _ | ⟨x, l⟩
    · rfl
    · exfalso; apply hn; rw [hgo]; simp; omega
  subst this
  exact ⟨fp', hI2⟩

end ChenCapacityTerminals.Exact.XV


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.XV

open ChenCapacityTerminals.Exact

variable {G : Network} {r : ℕ} {b : ℕ → ℕ} {J : Finset ℕ} {U η : ℝ}
variable {K : ℕ} {O : ExactQuery → ExactAnswer}

theorem output_ok (hP : BatchParameters G r b J U η) {Fm fp : ℕ} {A B : XSt}
    (hI : MInv G r b J U η O Fm A [] fp)
    (h1 : ∀ v, v < G.vertices.card → B.e (G.vertices.card + v) =
        if A.v vBF = 1 ∧ ∃ x, x < (A.v vBK).toNat ∧ A.e ((A.v vBRB).toNat + x) = 1 ∧
          A.e ((A.v vBPH).toNat + x) = v then 1 else A.e (G.vertices.card + v))
    (h2 : ∀ n, (n < G.vertices.card ∨ 2 * G.vertices.card ≤ n) → B.e n = A.e n) (h3 : B.f = A.f) :
    batchingOutput G r J U (memOf B) := by
  set N := G.vertices.card with hN
  have hJ : ∀ t ∈ J, t < N := fun t ht => J_lt hP ht
  have hres : ∀ t ∈ J, Resolved G r U B t := fun t ht =>
    (hI.res t ht (by simp [pend])).congr (h2 t (Or.inl (hJ t ht))) (by rw [h3])
  have hmem : ∀ n : ℕ, (memOf B).integer (n : ℤ) = B.e n := fun n => by simp [memOf]
  have hmemf : ∀ n : ℕ, (memOf B).capacity (n : ℤ) = B.f n := fun n => by simp [memOf]
  refine ⟨fun t ht => ?_, fun ⟨t0, ht0, X0, hX0, hc0⟩ => ?_⟩
  · rw [hmem, hmemf]; exact hres t ht
  · have hb := hI.best
    have hres0 : Resolved G r U A t0 := hI.res t0 ht0 (by simp [pend])
    have he1 : A.e t0 = 1 := by
      rcases hres0 with h | h
      · exact h.1
      · exact absurd (h.2 X0 hX0) (not_le.2 hc0)
    have hbf1 : A.v vBF = 1 := by
      rcases hb.bf with h | h
      · exact absurd he1 (hb.zero h t0 ht0)
      · exact h
    obtain ⟨brb, bk, bph, e1, e2, e3, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12⟩ := hb.one hbf1
    have hX : ((Finset.range N).filter fun v => (memOf B).integer ((N + v : ℕ) : ℤ) = 1) =
        bestSet A.e brb bk bph := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_range, hmem, bestSet, Finset.mem_image]
      constructor
      · rintro ⟨hv, h⟩
        rw [h1 v hv, e1, e2, e3] at h
        simp only [Int.toNat_natCast] at h
        split_ifs at h with hc
        · obtain ⟨x, hx, hx1, hx2⟩ := hc.2
          exact ⟨x, by simp [hx, hx1], by rw [hx2]; simp⟩
        · rw [hI.outz v hv] at h; norm_num at h
      · rintro ⟨x, hx, rfl⟩
        have hb6 := c6 x hx.1
        refine ⟨by omega, ?_⟩
        rw [h1 _ (by omega), e1, e2, e3, if_pos]
        simp only [Int.toNat_natCast]
        refine ⟨hbf1, x, hx.1, hx.2, by omega⟩
    simp only
    rw [hX]
    refine ⟨c8, by rw [c9]; exact c10, c11, fun t ht Y hY => ?_⟩
    rw [c9]
    rcases hI.res t ht (by simp [pend]) with ⟨h, X, hX, hcX, _⟩ | ⟨_, h⟩
    · have := c12 t ht h
      have := hX.2 Y hY
      linarith
    · have := h Y hY; linarith

theorem cost_final (T S : ℕ) (hS : 1 ≤ S) :
    300 * S + (3 + ((1000 * T + 5) + 0) + (100 * (S + 1) + 0)) ≤ 2000 * T + 1000 * S := by omega

theorem batch_run {init enc child leaf fin : XS} (hI : InitSpec init) (hE : EncSpec enc)
    (hC : ChildSpec child) (hL : LeafSpec leaf) (hF : FinalSpec fin) :
    BatchRunOK (batchProg init enc child leaf fin) := by
  intro G r b J U η hP O hO K hK
  set N := G.vertices.card with hN
  set S := sizeS G J with hS
  have hSdef : S = N + G.arcs.length + J.card + 1 := rfl
  have hKm : 64 * (FmOf G r J O U + 8 * (N + G.arcs.length + J.card + 1) + 100) ≤ K := by
    unfold Kreq at hK; unfold FmOf; rw [← hSdef]; omega
  have hverts := hP.2.1
  have hr : r < N := by have := hP.2.2.1; rw [hverts] at this; simpa using this
  have harcs : ∀ e ∈ G.arcs, e.tail < N ∧ e.head < N := by
    intro e he
    obtain ⟨h1, h2, _⟩ := hP.1 e he
    rw [hverts] at h1 h2; exact ⟨by simpa using h1, by simpa using h2⟩
  have hinit := hI K O G r J U hverts harcs hr (fun t ht => J_lt hP ht)
    (by unfold Room; unfold FmOf at hKm; omega)
  unfold batchProg
  have hrun : XRuns K O (seqs [init, mainLoop enc child leaf, fin]) (X0 (batchingInput G r J U))
      (300 * (N + G.arcs.length + J.card + 1) +
        ((wcost setGO + ((1000 * stkW O U 1 [(p0Of G J, rootNode G r J)] + 5) + 0)) +
          (100 * (S + 1) + 0)))
      (0 + ((0 + (stkW O U 0 [(p0Of G J, rootNode G r J)] + 0)) + (0 + 0)))
      (fun B => batchingOutput G r J U (memOf B)) := by
    refine XRuns.seqs_cons hinit ?_
    intro A1 hA1
    have hM := minv_root (O := O) hP A1 hA1
    refine XRuns.seqs_cons (mainLoop_runs hE hC hL hO hP hKm A1 _ _ hM) ?_
    rintro A2 ⟨fp', hI2⟩
    have hb := hI2.best
    have hfin := hF K O A2 N S (FmOf G r J O U) hI2.vn hI2.one hb.bf (by omega)
      (by unfold Room; omega) (by
        intro h1
        obtain ⟨brb, bk, bph, e1, e2, e3, c1, c2, c3, c4, c5, c6, _⟩ := hb.one h1
        have hroom := hI2.room
        simp only [stkW, List.map_nil, List.sum_nil] at hroom
        rw [e1, e2, e3]
        simp only [Int.toNat_natCast]
        refine ⟨by positivity, by positivity, by positivity, c1, c2, by omega, by omega, by omega,
          fun x hx => ?_⟩
        exact ⟨(c6 x hx).1, (c6 x hx).2⟩)
    refine XRuns.seqs_cons hfin ?_
    rintro A3 ⟨h1, h2, h3⟩
    refine (XRuns.seqs_nil _).mono le_rfl le_rfl ?_
    intro A4 e4; rw [e4]
    exact output_ok hP hI2 h1 h2 h3
  obtain ⟨t, tr, A', E, hout, ht, hv⟩ := hrun
  refine ⟨t, tr, A', E, hout, ?_, ?_⟩
  · rw [stkW_single] at ht
    have h1 : wcost setGO = 3 := by decide
    rw [h1, ← hSdef] at ht
    exact le_trans ht (cost_final _ _ (by omega))
  · rw [stkW_single] at hv; simpa using hv

end ChenCapacityTerminals.Exact.XV


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.XV

open ChenCapacityTerminals.Exact

theorem xa_output_transfer {G : Network} {r : ℕ} {J : Finset ℕ} {U : ℝ} {m1 m2 : ExactMemory}
    (hI : ∀ n : ℕ, m1.integer n = m2.integer n) (hC : ∀ n : ℕ, m1.capacity n = m2.capacity n)
    (h : batchingOutput G r J U m1) : batchingOutput G r J U m2 := by
  unfold batchingOutput at h ⊢
  simp only [← hI, ← hC]
  exact h

theorem xa_input_neg (G : Network) (r : ℕ) (J : Finset ℕ) (U : ℝ) :
    ∀ a : ℤ, a < 0 → (batchingInput G r J U).integer a = 0 ∧
      (batchingInput G r J U).capacity a = 0 := by
  intro a ha
  unfold batchingInput
  dsimp only
  refine ⟨if_pos ha, ?_⟩
  rw [if_neg (by omega), if_neg (by omega)]

theorem xa_getD_bound (l : List ℤ) (B : ℤ) (hB : 0 ≤ B) (h : ∀ w ∈ l, |w| ≤ B) (i : ℕ) :
    |l.getD i 0| ≤ B := by
  rw [List.getD_eq_getElem?_getD]
  cases hi : l[i]? with
  | none => simpa using hB
  | some w => simpa using h w (List.mem_of_getElem? hi)

theorem xa_input_bound {G : Network} {r : ℕ} {J : Finset ℕ} (U : ℝ) (hG : G.Valid)
    (hV : G.vertices = Finset.range G.vertices.card) (hr : r ∈ G.vertices)
    (hJ : J ⊆ G.vertices \ {r}) :
    ∀ a, |(batchingInput G r J U).integer a| ≤ ((G.vertices.card + G.arcs.length : ℕ) : ℤ) := by
  have hmem : ∀ x, x ∈ G.vertices → x < G.vertices.card := fun x hx => by
    rw [hV] at hx; exact Finset.mem_range.1 hx
  have hJc : J.card ≤ G.vertices.card :=
    Finset.card_le_card (hJ.trans Finset.sdiff_subset)
  have hrN := hmem r hr
  intro a
  unfold batchingInput
  dsimp only
  split_ifs with ha
  · rw [abs_le]; constructor <;> omega
  · apply xa_getD_bound _ _ (by omega)
    intro w hw
    simp only [List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_map,
      List.not_mem_nil, or_false] at hw
    rw [abs_le]
    rcases hw with (((rfl | rfl | rfl | rfl) | ⟨e, he, rfl | rfl | rfl⟩) | ⟨v, hv, rfl⟩)
    · constructor <;> omega
    · constructor <;> omega
    · constructor <;> omega
    · constructor <;> omega
    · have := hmem _ (hG e he).1
      constructor <;> omega
    · have := hmem _ (hG e he).2.1
      constructor <;> omega
    · constructor <;> omega
    · simp only [List.bind_eq_flatMap, List.mem_flatMap, List.pure_def, List.mem_singleton] at hv
      obtain ⟨u, hu, rfl⟩ := hv
      have hv' := (Finset.mem_sdiff.1 (hJ (Finset.mem_toList.1 hu))).1
      have := hmem _ hv'
      constructor <;> omega

theorem xa_clog_log (c : ℕ) (hc : 1 ≤ c) :
    (Nat.clog 2 c : ℝ) ≤ 2 * (1 + Real.log c) := by
  rcases Nat.lt_or_ge c 2 with h | h
  · have : c = 1 := by omega
    subst this; simp [Nat.clog_one_right]
  · have h1 := Nat.pow_pred_clog_lt_self (by norm_num : 1 < 2) (by omega : 1 < c)
    have h2 : ((2 : ℕ) ^ (Nat.clog 2 c - 1) : ℝ) < (c : ℝ) := by exact_mod_cast h1
    have hpos := Nat.clog_pos (by norm_num : 1 < 2) (by omega : 1 < c)
    have h3 := Real.log_lt_log (by positivity) h2
    rw [Real.log_pow] at h3
    have hl2 := Real.log_two_gt_d9
    have hk : ((Nat.clog 2 c - 1 : ℕ) : ℝ) = (Nat.clog 2 c : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    rw [hk] at h3
    push_cast at h3
    have hlc : 0 ≤ Real.log c := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ c))
    nlinarith

theorem xa_pow (x W : ℕ) (hx : 2 ≤ x) (hW : 20 * (Nat.log2 x + 1) ≤ W) :
    2 ^ 17 * (x * x) < 2 ^ W := by
  have hy : x < 2 ^ (x.log2 + 1) := Nat.lt_log2_self
  set y := 2 ^ (x.log2 + 1) with hydef
  have h20 : y ^ 20 ≤ 2 ^ W := by
    rw [hydef, ← pow_mul]; exact Nat.pow_le_pow_right two_pos (by linarith)
  have h18 : 3 ^ 18 ≤ y ^ 18 := Nat.pow_le_pow_left (by omega) 18
  have he : y ^ 20 = y * y * y ^ 18 := by ring
  have hxy : x * x < y * y := Nat.mul_self_lt_mul_self hy
  have : 2 ^ 17 * (x * x) < y * y * y ^ 18 := by
    calc 2 ^ 17 * (x * x) < 3 ^ 18 * (y * y) := by
          have : 0 < y * y := by positivity
          nlinarith
      _ ≤ y ^ 18 * (y * y) := Nat.mul_le_mul_right _ h18
      _ = y * y * y ^ 18 := by ring
  omega

end ChenCapacityTerminals.Exact.XV


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.XV

open ChenCapacityTerminals.Exact

variable {G : Network} {r : ℕ} {b : ℕ → ℕ} {J : Finset ℕ} {U η : ℝ}

theorem xa_root_J_length (G : Network) (r : ℕ) (J : Finset ℕ) :
    (rootNode G r J).J.length = J.card := Finset.length_toList J

theorem xa_root_ne (hP : BatchParameters G r b J U η) : (rootNode G r J).J ≠ [] := by
  intro h
  have := xa_root_J_length G r J
  rw [h] at this
  have h2 := Finset.card_pos.2 hP.2.2.2.2.2.1
  simp only [List.length_nil] at this
  omega

theorem xa_card_le (hP : BatchParameters G r b J U η) : J.card ≤ G.vertices.card :=
  Finset.card_le_card (hP.2.2.2.2.2.2.1.trans Finset.sdiff_subset)

theorem xa_N_pos (hP : BatchParameters G r b J U η) : 1 ≤ G.vertices.card :=
  Finset.card_pos.2 ⟨r, hP.2.2.1⟩

theorem xa_K_bound (hP : BatchParameters G r b J U η) {O : ExactQuery → ExactAnswer}
    (hO : LawfulExactOracle O) :
    Kreq G r J O U ≤ 2 ^ 17 * ((2 + G.size) * (2 + G.size)) := by
  have hp := xm_poly hP hO (xm_root hP) (xa_root_ne hP) 1
  have hNJ := xa_card_le hP
  rw [xa_root_J_length] at hp
  have hk : (rootNode G r J).k = G.vertices.card := rfl
  have ha : (rootNode G r J).arcs.length = G.arcs.length := rfl
  rw [hk, ha] at hp
  have hns : nodeSize (rootNode G r J) = 5 + 3 * G.arcs.length + J.card + G.vertices.card := by
    unfold nodeSize; rw [xa_root_J_length]; rfl
  unfold Kreq p0Of sizeS
  rw [hns]
  unfold Network.size
  set N := G.vertices.card
  set M := G.arcs.length
  set NJ := J.card
  set T := treeC O U 1 (rootNode G r J)
  have h1 : NJ ≤ 2 + (N + M) := by omega
  have h2 : N + M + NJ + 1 + 1 ≤ 2 * (2 + (N + M)) := by omega
  have h3 : 3 * NJ * (N + M + NJ + 1 + 1) ≤ 3 * (2 + (N + M)) * (2 * (2 + (N + M))) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
  set x := 2 + (N + M) with hx
  have hx2 : 2 ≤ x := by omega
  have hxx : 2 * x ≤ x * x := Nat.mul_le_mul_right _ hx2
  have hxe : 3 * x * (2 * x) = 6 * (x * x) := by ring
  rw [hxe] at h3
  omega

theorem xa_tree_bound (hP : BatchParameters G r b J U η) {O : ExactQuery → ExactAnswer}
    (hO : LawfulExactOracle O) (w : ℕ) :
    (treeC O U w (rootNode G r J) : ℝ) ≤ (2 + 2 * (w : ℝ)) * (2 * (G.size : ℝ)) +
      (18 + 18 * (w : ℝ)) * ((J.card : ℝ) * (1 + U / η) * (1 + Real.log (J.card : ℝ))) := by
  have hv := xm_vol hP hO (xm_root hP) (xa_root_ne hP) w
  rw [xa_root_J_length] at hv
  have hk : (rootNode G r J).k + (rootNode G r J).arcs.length = G.size := rfl
  rw [hk] at hv
  have hc1 : 1 ≤ J.card := Finset.card_pos.2 hP.2.2.2.2.2.1
  have hcl := xa_clog_log J.card hc1
  have hN := xa_N_pos hP
  have hs1 : (1 : ℝ) ≤ G.size := by
    have : 1 ≤ G.size := by unfold Network.size; omega
    exact_mod_cast this
  have hL : 0 ≤ Real.log (J.card : ℝ) := Real.log_nonneg (by exact_mod_cast hc1)
  have hK : 0 ≤ U / η := (div_pos hP.2.2.2.2.2.2.2.1 hP.2.2.2.2.2.2.2.2).le
  have hw : (0 : ℝ) ≤ w := Nat.cast_nonneg w
  set c : ℝ := (J.card : ℝ)
  set L := Real.log c
  set K := U / η
  set s : ℝ := (G.size : ℝ)
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  have e1 : (6 + 6 * (w : ℝ)) * (1 + K) * c * ((Nat.clog 2 J.card : ℝ) + 1) ≤
      (6 + 6 * (w : ℝ)) * (1 + K) * c * (3 * (1 + L)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have e2 : (2 + 2 * (w : ℝ)) * (s + 1) ≤ (2 + 2 * (w : ℝ)) * (2 * s) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have e3 : (6 + 6 * (w : ℝ)) * (1 + K) * c * (3 * (1 + L)) =
      (18 + 18 * (w : ℝ)) * (c * (1 + K) * (1 + L)) := by ring
  linarith

theorem batch_algorithm_of_run (P : XS) (h : BatchRunOK P) :
    ∃ (C : ℝ) (B : ℕ), 0 < C ∧ 0 < B ∧ BatchAlgorithm (P.compile.prog xcfg) C 0 B := by
  refine ⟨100000, 20, by norm_num, by norm_num, ?_⟩
  intro G r b J U η hP W hW O hO
  obtain ⟨hG, hV, hr, -, -, -, hJ, hU, hη⟩ := id hP
  have hKb := xa_K_bound hP hO
  have hKW : Kreq G r J O U < 2 ^ W :=
    lt_of_le_of_lt hKb (xa_pow _ W (by omega) hW)
  have hK1 : 1 ≤ Kreq G r J O U := by unfold Kreq; omega
  obtain ⟨t, tr, A', hX, hout, ht, hvol⟩ := h G r b J U η hP O hO _ le_rfl
  have hb0 : ∀ a, |(batchingInput G r J U).integer a| ≤ (Kreq G r J O U : ℤ) := by
    intro a
    refine (xa_input_bound U hG hV hr hJ a).trans ?_
    have : G.vertices.card + G.arcs.length ≤ Kreq G r J O U := by unfold Kreq sizeS; omega
    exact_mod_cast this
  obtain ⟨out, t', ht', hrun, hag⟩ :=
    xrun_of_xexec hKW hK1 O P _ (xa_input_neg G r J U) hb0 hX
  refine ⟨t', tr, out, hrun, ?_, ?_, ?_⟩
  · refine xa_output_transfer (fun n => ?_) (fun n => ?_) hout
    · show A'.e (n : ℤ).toNat = out.integer n
      rw [Int.toNat_natCast, (hag n).1]
    · show A'.f (n : ℤ).toNat = out.capacity n
      rw [Int.toNat_natCast, (hag n).2]

  · have hT0 := xa_tree_bound hP hO 0
    have hc1 : 1 ≤ J.card := Finset.card_pos.2 hP.2.2.2.2.2.1
    have hL : 0 ≤ Real.log (J.card : ℝ) := Real.log_nonneg (by exact_mod_cast hc1)
    have hK : 0 ≤ U / η := (div_pos hU hη).le
    have hQ : 0 ≤ (J.card : ℝ) * (1 + U / η) * (1 + Real.log (J.card : ℝ)) :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) (by linarith)
    have hs : (0 : ℝ) ≤ G.size := Nat.cast_nonneg _
    have hv : (exactVolume tr : ℝ) ≤ (treeC O U 0 (rootNode G r J) : ℝ) := by exact_mod_cast hvol
    unfold batchBudget
    push_cast at hT0
    linarith
  · have hT1 := xa_tree_bound hP hO 1
    have hc1 : 1 ≤ J.card := Finset.card_pos.2 hP.2.2.2.2.2.1
    have hL : 0 ≤ Real.log (J.card : ℝ) := Real.log_nonneg (by exact_mod_cast hc1)
    have hK : 0 ≤ U / η := (div_pos hU hη).le
    have hQ : 0 ≤ (J.card : ℝ) * (1 + U / η) * (1 + Real.log (J.card : ℝ)) :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) (by linarith)
    have hN := xa_N_pos hP
    have hNJ := xa_card_le hP
    have hnat : t' + 4 + 3 * G.arcs.length + 3 * J.card + G.vertices.card ≤
        2000 * treeC O U 1 (rootNode G r J) + 10000 * G.size := by
      unfold sizeS at ht; unfold Network.size; omega
    have hreal : ((t' + 4 + 3 * G.arcs.length + 3 * J.card + G.vertices.card : ℕ) : ℝ) ≤
        2000 * (treeC O U 1 (rootNode G r J) : ℝ) + 10000 * (G.size : ℝ) := by
      exact_mod_cast hnat
    rw [pow_zero, mul_one]
    unfold batchBudget
    have hs : (0 : ℝ) ≤ G.size := Nat.cast_nonneg _
    push_cast at hT1
    linarith

end ChenCapacityTerminals.Exact.XV


end



-- Prove2me | Definitions.hex_38.hex_5c.Def_PNPMission_SDP_MissionSdpCuts
-- name    : PNPMission_SDP_MissionSdpCuts
-- status  : Definition
-- author  : @Frank Vega
-- created : 2026-12-03T13:19:37.023012+00:00
-- url     : https://prove2.me/theorems/385cc36b-e813-51a2-9096-e658deb805f9
-- title:
--   SDP solver work: Mission Sdp Cuts
-- statement:
--   Part of the formalization toward `PNPMission.bhpz_sdp_solver` (solving the basic semidefinite relaxation of MAX NAE-3SAT): a module of definitions together with their proved supporting lemmas, uploaded unchanged from the mission's Lean code (`Theorems/Lemmas/MissionSdpCuts.lean`).
--
--   Explicit rational affine cuts for the mission's weak SDP and objective.
--   The module constructs the actual input to the verified separation routine;
--   it does not claim existence of an optimizer or its TM2 time bound.
-- source:
--   https://github.com/frankvegadelgado/pnp/blob/p-versus-np/prove2me/mission_goal/Theorems/Lemmas/MissionSdpCuts.lean; repository https://github.com/frankvegadelgado/pnp, branch p-versus-np

/- Explicit rational affine cuts for the mission's weak SDP and objective.
The module constructs the actual input to the verified separation routine;
it does not claim existence of an optimizer or its TM2 time bound. -/
import Definitions.hex_06.hex_b2.Def_PNPMission_SDP_SdpOracleIntegration
import Mathlib.LinearAlgebra.Matrix.Notation

open PNP.Gadget PNP.Semantics
namespace PNPMission.RationalPsd.AffineCut

def constant {n : ℕ} (b : ℚ) : AffineCut n := ⟨0,b⟩
def plus {n : ℕ} (H K : AffineCut n) : AffineCut n := ⟨H.coeff+K.coeff,H.bias+K.bias⟩
def scale {n : ℕ} (c : ℚ) (H : AffineCut n) : AffineCut n := ⟨c • H.coeff,c*H.bias⟩
def minus {n : ℕ} (H K : AffineCut n) : AffineCut n := plus H (scale (-1) K)
def entry {n : ℕ} (i j : Fin n) : AffineCut n := ⟨(fun p q => if p=i ∧ q=j then 1 else 0),0⟩

@[simp] theorem eval_constant {n : ℕ} (b : ℚ) (G : Matrix (Fin n) (Fin n) ℚ) :
    (constant b).eval G = b := by simp [constant,eval]

@[simp] theorem eval_plus {n : ℕ} (H K : AffineCut n) (G : Matrix (Fin n) (Fin n) ℚ) :
    (plus H K).eval G = H.eval G+K.eval G := by
  simp only [plus,eval,Matrix.add_apply,add_mul,Finset.sum_add_distrib]
  ring

@[simp] theorem eval_scale {n : ℕ} (c : ℚ) (H : AffineCut n) (G : Matrix (Fin n) (Fin n) ℚ) :
    (scale c H).eval G = c*H.eval G := by
  have h : (∑ i, ∑ j, (c*H.coeff i j)*G i j) = c*(∑ i, ∑ j, H.coeff i j*G i j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp [scale,eval,h,mul_add]

@[simp] theorem eval_minus {n : ℕ} (H K : AffineCut n) (G : Matrix (Fin n) (Fin n) ℚ) :
    (minus H K).eval G = H.eval G-K.eval G := by simp [minus]; ring

@[simp] theorem eval_entry {n : ℕ} (i j : Fin n) (G : Matrix (Fin n) (Fin n) ℚ) :
    (entry i j).eval G = G i j := by
  simp [entry,eval,ite_mul,ite_and]

def total {n : ℕ} : List (AffineCut n) → AffineCut n
  | [] => constant 0
  | H::L => plus H (total L)

@[simp] theorem eval_total {n : ℕ} (L : List (AffineCut n)) (G : Matrix (Fin n) (Fin n) ℚ) :
    (total L).eval G = (L.map (fun H => H.eval G)).sum := by
  induction L with
  | nil => simp [total]
  | cons H L ih => simp [total,ih]

end PNPMission.RationalPsd.AffineCut

namespace PNPMission.BHPZLink.SdpRepair
open RationalPsd RationalPsd.AffineCut

/-- A mission occurrence entry pulled back to the canonical variable matrix.
The out-of-range behavior exactly matches the existing `ext` definition. -/
def liftedEntryCut {m : ℕ} (Ψ : Fin m → Clause ℕ) (p q : ℕ) : AffineCut (3*m) :=
  if h : p<3*m ∧ q<3*m then
    entry (canonicalIndex Ψ ⟨p,h.1⟩) (canonicalIndex Ψ ⟨q,h.2⟩)
  else constant 0

@[simp] theorem eval_liftedEntryCut {m : ℕ} (Ψ : Fin m → Clause ℕ) (p q : ℕ)
    (G : Matrix (Fin (3*m)) (Fin (3*m)) ℚ) :
    (liftedEntryCut Ψ p q).eval G =
      PNPMission.BHPZLink.ext (G.submatrix (canonicalIndex Ψ) (canonicalIndex Ψ)) p q := by
  unfold liftedEntryCut PNPMission.BHPZLink.ext
  split <;> simp_all

def corrACut {m : ℕ} (Ψ : Fin m → Clause ℕ) (i : ℕ) (c : Clause ℕ) : AffineCut (3*m) :=
  scale (if c.1.2=c.2.1.2 then 1 else -1) (liftedEntryCut Ψ (3*i) (3*i+1))
def corrBCut {m : ℕ} (Ψ : Fin m → Clause ℕ) (i : ℕ) (c : Clause ℕ) : AffineCut (3*m) :=
  scale (if c.2.1.2=c.2.2.2 then 1 else -1) (liftedEntryCut Ψ (3*i+1) (3*i+2))
def corrDCut {m : ℕ} (Ψ : Fin m → Clause ℕ) (i : ℕ) (c : Clause ℕ) : AffineCut (3*m) :=
  scale (if c.2.2.2=c.1.2 then 1 else -1) (liftedEntryCut Ψ (3*i+2) (3*i))

@[simp] theorem eval_corrACut {m : ℕ} (Ψ : Fin m → Clause ℕ) (i : ℕ) (c : Clause ℕ)
    (G : Matrix (Fin (3*m)) (Fin (3*m)) ℚ) :
    (corrACut Ψ i c).eval G = corrA (G.submatrix (canonicalIndex Ψ) (canonicalIndex Ψ)) i c := by
  simp [corrACut,corrA,occCorr]
@[simp] theorem eval_corrBCut {m : ℕ} (Ψ : Fin m → Clause ℕ) (i : ℕ) (c : Clause ℕ)
    (G : Matrix (Fin (3*m)) (Fin (3*m)) ℚ) :
    (corrBCut Ψ i c).eval G = corrB (G.submatrix (canonicalIndex Ψ) (canonicalIndex Ψ)) i c := by
  simp [corrBCut,corrB,occCorr]
@[simp] theorem eval_corrDCut {m : ℕ} (Ψ : Fin m → Clause ℕ) (i : ℕ) (c : Clause ℕ)
    (G : Matrix (Fin (3*m)) (Fin (3*m)) ℚ) :
    (corrDCut Ψ i c).eval G = corrD (G.submatrix (canonicalIndex Ψ) (canonicalIndex Ψ)) i c := by
  simp [corrDCut,corrD,occCorr]

/-- The four local-distribution inequalities as explicit affine cuts. -/
def localCut {m : ℕ} (Ψ : Fin m → Clause ℕ) (δ : ℚ) (i : Fin m) (k : Fin 4) : AffineCut (3*m) :=
  let A := corrACut Ψ i.val (Ψ i)
  let B := corrBCut Ψ i.val (Ψ i)
  let D := corrDCut Ψ i.val (Ψ i)
  plus (constant (1+δ))
    (![plus (plus A B) D,minus (minus A B) D,
       minus (minus B A) D,minus (minus D A) B] k)

theorem localCut_nonneg_iff {m : ℕ} (Ψ : Fin m → Clause ℕ) (δ : ℚ) (i : Fin m)
    (G : Matrix (Fin (3*m)) (Fin (3*m)) ℚ) :
    (∀ k : Fin 4, 0 ≤ (localCut Ψ δ i k).eval G) ↔
      SlackLocal δ (G.submatrix (canonicalIndex Ψ) (canonicalIndex Ψ)) i.val (Ψ i) := by
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    simp [localCut] at h0 h1 h2 h3
    unfold SlackLocal
    constructor
    · linarith
    constructor
    · linarith
    constructor <;> linarith
  · rintro ⟨h0,h1,h2,h3⟩ k
    fin_cases k <;> simp [localCut] <;> linarith

/-- One clause's objective contribution, represented by rational coefficients. -/
def scoreCut {m : ℕ} (Ψ : Fin m → Clause ℕ) (i : Fin m) : AffineCut (3*m) :=
  scale (1/4) (minus (minus (minus (constant 3)
    (corrACut Ψ i.val (Ψ i))) (corrBCut Ψ i.val (Ψ i))) (corrDCut Ψ i.val (Ψ i)))

@[simp] theorem eval_scoreCut {m : ℕ} (Ψ : Fin m → Clause ℕ) (i : Fin m)
    (G : Matrix (Fin (3*m)) (Fin (3*m)) ℚ) :
    (scoreCut Ψ i).eval G = clauseSdp (G.submatrix (canonicalIndex Ψ) (canonicalIndex Ψ)) i.val (Ψ i) := by
  simp [scoreCut,clauseSdp]
  ring

def objectiveCut {m : ℕ} (Ψ : Fin m → Clause ℕ) (t : ℚ) : AffineCut (3*m) :=
  plus (constant (-t)) (total ((List.finRange m).map (scoreCut Ψ)))

@[simp] theorem eval_objectiveCut {m : ℕ} (Ψ : Fin m → Clause ℕ) (t : ℚ)
    (G : Matrix (Fin (3*m)) (Fin (3*m)) ℚ) :
    (objectiveCut Ψ t).eval G = sdpVal (G.submatrix (canonicalIndex Ψ) (canonicalIndex Ψ)) Ψ-t := by
  simp only [objectiveCut,eval_plus,eval_constant,eval_total,List.map_map]
  rw [← List.ofFn_eq_map,List.sum_ofFn]
  simp only [Function.comp_apply,eval_scoreCut]
  unfold sdpVal
  ring

/-- Two diagonal inequalities per variable slot and four inequalities per
clause: exactly 10m rational affine constraints. -/
def missionCuts {m : ℕ} (Ψ : Fin m → Clause ℕ) (δ : ℚ) (j : Fin (10*m)) : AffineCut (3*m) :=
  if h0 : j.val<3*m then minus (entry ⟨j.val,h0⟩ ⟨j.val,h0⟩) (constant 1)
  else if h1 : j.val<6*m then minus (constant 1)
    (entry ⟨j.val-3*m,by omega⟩ ⟨j.val-3*m,by omega⟩)
  else localCut Ψ δ ⟨(j.val-6*m)/4,by omega⟩ ⟨(j.val-6*m)%4,by omega⟩

theorem missionCuts_low {m : ℕ} (Ψ : Fin m → Clause ℕ) (δ : ℚ) (p : Fin (3*m)) :
    missionCuts Ψ δ ⟨p.val,by have h:=p.isLt; omega⟩ =
      minus (entry p p) (constant 1) := by
  simp [missionCuts,p.isLt]

theorem missionCuts_high {m : ℕ} (Ψ : Fin m → Clause ℕ) (δ : ℚ) (p : Fin (3*m)) :
    missionCuts Ψ δ ⟨3*m+p.val,by have h:=p.isLt; omega⟩ =
      minus (constant 1) (entry p p) := by
  have hp := p.isLt
  have h0 : ¬3*m+p.val<3*m := by omega
  have h1 : 3*m+p.val<6*m := by omega
  simp [missionCuts,h0,h1]

theorem missionCuts_local {m : ℕ} (Ψ : Fin m → Clause ℕ) (δ : ℚ) (i : Fin m) (k : Fin 4) :
    missionCuts Ψ δ ⟨6*m+4*i.val+k.val,by have hi:=i.isLt; have hk:=k.isLt; omega⟩ =
      localCut Ψ δ i k := by
  have hi := i.isLt
  have hk := k.isLt
  have h0 : ¬6*m+4*i.val+k.val<3*m := by omega
  have h1 : ¬6*m+4*i.val+k.val<6*m := by omega
  have hdiv : (6*m+4*i.val+k.val-6*m)/4=i.val := by omega
  have hmod : (6*m+4*i.val+k.val-6*m)%4=k.val := by omega
  simp [missionCuts,h0,h1,hdiv,hmod]

theorem missionCuts_nonneg_iff {m : ℕ} (Ψ : Fin m → Clause ℕ) (δ : ℚ)
    (G : Matrix (Fin (3*m)) (Fin (3*m)) ℚ) :
    (∀ j, 0 ≤ (missionCuts Ψ δ j).eval G) ↔
      (∀ p, G p p=1) ∧ ∀ i : Fin m, SlackLocal δ
        (G.submatrix (canonicalIndex Ψ) (canonicalIndex Ψ)) i.val (Ψ i) := by
  constructor
  · intro h
    constructor
    · intro p
      have hp := p.isLt
      have hlo := h ⟨p.val,by omega⟩
      have hhi := h ⟨3*m+p.val,by omega⟩
      rw [missionCuts_low] at hlo
      rw [missionCuts_high] at hhi
      simp only [eval_minus,eval_entry,eval_constant] at hlo hhi
      linarith
    · intro i
      apply (localCut_nonneg_iff Ψ δ i G).mp
      intro k
      have hi:=i.isLt
      have hk:=k.isLt
      have hcut := h ⟨6*m+4*i.val+k.val,by omega⟩
      simpa only [missionCuts_local] using hcut
  · rintro ⟨hdiag,hloc⟩ j
    unfold missionCuts
    split
    · simp [hdiag]
    · split
      · simp [hdiag]
      · exact (localCut_nonneg_iff Ψ δ _ G).mpr (hloc _) _

theorem missionFeasible_iff {m : ℕ} (Ψ : Fin m → Clause ℕ)
    (G : Matrix (Fin (3*m)) (Fin (3*m)) ℚ) (hs : ∀ i j, G i j=G j i) :
    FeasibleSet (1/100000) (missionCuts Ψ (1/100000)) G ↔ weakCheck Ψ G hs=true := by
  rw [weakCheck_iff]
  unfold FeasibleSet
  rw [missionCuts_nonneg_iff]
  norm_num
  tauto

/-- Add the exact objective threshold as one additional rational halfspace. -/
def levelCuts {m : ℕ} (Ψ : Fin m → Clause ℕ) (δ t : ℚ) : Fin (10*m+1) → AffineCut (3*m) :=
  Fin.cons (objectiveCut Ψ t) (missionCuts Ψ δ)

theorem levelFeasible_iff {m : ℕ} (Ψ : Fin m → Clause ℕ) (δ eps t : ℚ)
    (G : Matrix (Fin (3*m)) (Fin (3*m)) ℚ) :
    FeasibleSet eps (levelCuts Ψ δ t) G ↔
      FeasibleSet eps (missionCuts Ψ δ) G ∧
        t ≤ sdpVal (G.submatrix (canonicalIndex Ψ) (canonicalIndex Ψ)) Ψ := by
  unfold FeasibleSet
  rw [Fin.forall_fin_succ]
  simp only [levelCuts,Fin.cons_zero,Fin.cons_succ,eval_objectiveCut,sub_nonneg]
  tauto

def separateLevel {m : ℕ} (Ψ : Fin m → Clause ℕ) (t : ℚ)
    (G : Matrix (Fin (3*m)) (Fin (3*m)) ℚ) (hs : ∀ i j, G i j=G j i) :
    SeparationAnswer (1/100000) (levelCuts Ψ (1/100000) t) G :=
  separate (1/100000) (levelCuts Ψ (1/100000) t) G hs

def checkLevel {m : ℕ} (Ψ : Fin m → Clause ℕ) (t : ℚ)
    (G : Matrix (Fin (3*m)) (Fin (3*m)) ℚ) (hs : ∀ i j, G i j=G j i) : Bool :=
  checkFeasible (1/100000) (levelCuts Ψ (1/100000) t) G hs

/-- The level-query oracle is exactly weak feasibility plus the exact
rational mission objective threshold, with no surrogate objective. -/
theorem checkLevel_iff {m : ℕ} (Ψ : Fin m → Clause ℕ) (t : ℚ)
    (G : Matrix (Fin (3*m)) (Fin (3*m)) ℚ) (hs : ∀ i j, G i j=G j i) :
    checkLevel Ψ t G hs=true ↔ weakCheck Ψ G hs=true ∧
      t ≤ sdpVal (G.submatrix (canonicalIndex Ψ) (canonicalIndex Ψ)) Ψ := by
  simp only [checkLevel,checkFeasible_iff,levelFeasible_iff,missionFeasible_iff Ψ G hs]

end PNPMission.BHPZLink.SdpRepair



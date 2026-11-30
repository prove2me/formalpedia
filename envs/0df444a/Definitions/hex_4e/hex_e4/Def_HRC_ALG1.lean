-- Prove2me | Definitions.hex_4e.hex_e4.Def_HRC_ALG1
-- name    : HRC_ALG1
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T15:51:24.791772+00:00
-- url     : https://prove2.me/theorems/4ee42e5a-f6e0-5fa2-86b2-af5be585cb7f
-- title:
--   Hypergraph recovery library, part ALG1 (Algorithm 1, capped-cut verifier)
-- statement:
--   Part `HRC_ALG1` of the Lean library behind the formalization of the main theorem (Theorem 1.1) of *Hypergraph Recovery from Anonymous Projection Streams* (Zhang, Chen, Shen; STOC 2027). The library implements the paper's linear sketches and decoders as explicit, computable algorithms on lists, bits and naturals, and proves their correctness, resource bounds and success probabilities. This file contains only definitions and fully proved lemmas (no axioms, no `sorry`).
--
--   **Component ALG (Algorithm 1).** This part contains modules of a component that, as a whole (possibly spread over several parts), provides the following. Algorithm 1 (the discovery main loop of Theorem 6.4): the shared cache interface, the completion step with its soundness and completeness (via Cauchy points and rational reconstruction), the separator scan, the merge steps, and the discovery guarantees with an ideal capped-cut oracle.
--
--   **Component VER (capped-cut verifier).** This part contains modules of a component that, as a whole (possibly spread over several parts), provides the following. The certified capped-cut verifier of Lemma E.1: polynomial fingerprints, the cancellation identity, the verifier check, a nonzero crossing moment (Lemma 3.2), a block Schwartz–Zippel lemma for near-uniform coins, the probability bounds, explicit prime-range parameters, and the Boolean degree of the measured polynomials.
--
--   Modules contained in this part, in dependency order (each in its own `section`):
--
--   - `Solutions.ALG.Iface`: Shared interface of the discovery algorithm (Algorithm 1, Theorem 6.4) — owned by the coordinator
--
--   - `Solutions.VER.Poly`: VER/Poly — the certified capped-cut verifier of Lemma E.1: definitions
--
--   - `Solutions.VER.Cancel`: VER/Cancel — cancellation identity (8), completeness, subtraction of known edges
--
--   - `Solutions.VER.Check`: VER/Check — the verifier check: well-formedness, completeness, deterministic soundness
--
--   - `Solutions.VER.Moment`: VER/Moment — a nonzero crossing moment (Lemma 3.2) and the witness specialization
--
--   - `Solutions.ALG.MDefs`: Algorithm 1 (discovery main loop) — computable definitions (fork ALGM)
--
--   - `Solutions.ALG.MBasic`: ALGM basics: canonical lists, components `rc`, correctness of `reachL`
--
--   - `Solutions.ALG.MGraph`: ALGM: the computed graphs, layers and merges agree with the platform notions
--
--   - `Solutions.ALG.MSep`: ALGM: separator scan and query candidates
--
--   - `Solutions.ALG.MStep`: ALGM: the run is a `ProcStep` chain (invariant and its preservation)
--
--   - `Solutions.ALG.MMain`: ALGM: Theorem 6.4's discovery guarantee for `alg1Gen` (generic completion step)
-- source:
--   Zhang–Chen–Shen, Hypergraph Recovery from Anonymous Projection Streams, STOC 2027 #167, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/167.pdf; Section 6, Algorithm 1 and Theorem 6.4; Appendix E, Lemma E.1

import Mathlib
import Definitions.hex_90.hex_7a.Def_HypRecov_IsCompOf
import Definitions.hex_f2.hex_50.Def_HypRecov_ProcStep
import Definitions.hex_ba.hex_f1.Def_HypRecov_Safe
import Definitions.hex_fb.hex_c4.Def_HypRecov_crisp
import Definitions.hex_65.hex_cd.Def_HypRecov_envelope
import Definitions.hex_d5.hex_71.Def_HypRecov_inclusionMatrix
import Theorems.hex_1a.hex_22.Thm_HypRecov_lemma_3_2
import Theorems.hex_69.hex_27.Thm_HypRecov_lemma_6_3_close
import Theorems.hex_61.hex_24.Thm_HypRecov_theorem_5_3
import Theorems.hex_ee.hex_aa.Thm_HypRecov_theorem_6_2

section
namespace HypRecov.ALG
def toFS (n : ℕ) (l : List ℕ) : Finset (Fin n) := Finset.univ.filter (fun v => v.val ∈ l)
def canon {n : ℕ} (e : Finset (Fin n)) : List ℕ :=
  (List.range n).filter (fun i => decide (∃ h : i < n, (⟨i, h⟩ : Fin n) ∈ e))
def toFam (n : ℕ) (D : List (List ℕ)) : Finset (Finset (Fin n)) := (D.map (toFS n)).toFinset
def lab (P : List ℕ) (v : ℕ) : ℕ := P.getD v 0
def toPF (n : ℕ) (P : List ℕ) (v : Fin n) : Fin n :=
  if h : lab P v.val < n then ⟨lab P v.val, h⟩ else v
def WFPart (n : ℕ) (P : List ℕ) : Prop := P.length = n ∧ ∀ v, v < n → lab P v < n
structure Iface (F : Type) where
  P0 : List ℕ
  cnt : List (List ℕ) → ℕ → ℕ → ℕ
  link : List (List ℕ) → ℕ → ℕ → List (F × F × F)
  pole : ℕ → F
  pt : ℕ → ℕ → ℕ → F
  tag : List ℕ → F
variable {F : Type} [Field F] [DecidableEq F]
def beta (I : Iface F) (u v ℓ : ℕ) {n : ℕ} (e : Finset (Fin n)) : F :=
  ∑ w ∈ e, (I.pt (min u v) (max u v) ℓ - I.pole w.val)⁻¹
def TK {n : ℕ} (E : Finset (Finset (Fin n))) (K : ℕ) : Finset (Finset (Fin n)) :=
  E.filter (fun e => ∃ u ∈ e, ∃ v ∈ e, u ≠ v ∧ 1 ≤ codeg E u v ∧ codeg E u v ≤ K)
def Genuine (n k : ℕ) (E : Finset (Finset (Fin n))) (D : List (List ℕ)) : Prop :=
  (∀ e ∈ D, toFS n e ∈ E ∧ e = canon (toFS n e)) ∧ D.Nodup ∧ D.length ≤ k * (n - 1)
structure Good (n r k : ℕ) (E : Finset (Finset (Fin n))) (I : Iface F) : Prop where
  wf : WFPart n I.P0
  safe : Safe E k (toPF n I.P0)
  cnt_eq : ∀ D, Genuine n k E D → ∀ u v : Fin n, toPF n I.P0 u ≠ toPF n I.P0 v →
    I.cnt D u v = codeg (E \ toFam n D) u v
  link_eq : ∀ D, Genuine n k E D → ∀ u v : Fin n, toPF n I.P0 u ≠ toPF n I.P0 v →
    1 ≤ codeg (E \ toFam n D) u v → codeg (E \ toFam n D) u v < Mpow k →
    (I.link D u v).Nodup ∧ ∀ x, x ∈ I.link D u v ↔ ∃ e ∈ E \ toFam n D, u ∈ e ∧ v ∈ e ∧
      x = (I.tag (canon e), beta I u v 0 e, beta I u v 1 e)
  tag_inj : ∀ e ∈ TK E (k - 1), ∀ e' ∈ TK E (k - 1), I.tag (canon e) = I.tag (canon e') → e = e'
  pole_inj : ∀ u v, u < n → v < n → I.pole u = I.pole v → u = v
  pt_inj : ∀ u v ℓ u' v' ℓ', u < v → v < n → u' < v' → v' < n → ℓ < 2 → ℓ' < 2 →
    I.pt u v ℓ = I.pt u' v' ℓ' → u = u' ∧ v = v' ∧ ℓ = ℓ'
  pt_ne_pole : ∀ u v ℓ w, u < v → v < n → ℓ < 2 → w < n → I.pt u v ℓ ≠ I.pole w
  cross_low : ∀ u v : Fin n, toPF n I.P0 u ≠ toPF n I.P0 v → codeg E u v ≤ k - 1
noncomputable def idealOrc (n K : ℕ) (E : Finset (Finset (Fin n))) (D : List (List ℕ)) (S : List ℕ) :
    Option (List (List ℕ)) :=
  if (bdry (E \ toFam n D) (toFS n S)).card ≤ K then
    some (((bdry (E \ toFam n D) (toFS n S)).image canon).sort (· ≤ ·))
  else none
end HypRecov.ALG

end
section
namespace HypRecov.VER
open HypRecov.ALG
section Alg
variable {F : Type} [CommRing F]
def sL (th : ℕ → ℕ → F) (t : ℕ) (e : List ℕ) : F := (e.map (th t)).sum
def affL (th : ℕ → ℕ → F) (n i : ℕ) (e : List ℕ) : F := th (i + 2) n + sL th (i + 2) e
def prodAffL (th : ℕ → ℕ → F) (n q : ℕ) (e : List ℕ) : F :=
  ((List.range (q - 2)).map (fun i => affL th n i e)).prod
def PvL (th : ℕ → ℕ → F) (n q v : ℕ) (e : List ℕ) : F :=
  if v ∈ e then (th 0 v * sL th 1 e - th 1 v * sL th 0 e) * prodAffL th n q e else 0
def QL (th : ℕ → ℕ → F) (n q : ℕ) (S e : List ℕ) : F := (S.map (fun v => PvL th n q v e)).sum
def regsL (th : ℕ → ℕ → F) (n q : ℕ) (E : List (List ℕ)) : List F :=
  (List.range n).map (fun v => (E.map (PvL th n q v)).sum)
def subEdgeL (th : ℕ → ℕ → F) (n q : ℕ) (regs : List F) (e : List ℕ) : List F :=
  (List.range n).map (fun v => regs.getD v 0 - PvL th n q v e)
def subEdgesL (th : ℕ → ℕ → F) (n q : ℕ) (regs : List F) (D : List (List ℕ)) : List F :=
  D.foldl (subEdgeL th n q) regs
def canonB (n : ℕ) (e : List ℕ) : Bool := decide (e.Pairwise (· < ·)) && e.all (· < n)
def crossB (S e : List ℕ) : Bool := e.any (fun v => decide (v ∈ S)) && e.any (fun v => decide (v ∉ S))
def wfEdge (n r : ℕ) (S e : List ℕ) : Bool := canonB n e && e.length == r && crossB S e
def wfS (n : ℕ) (S : List ℕ) : Bool := decide S.Nodup && S.all (· < n)
def wfProp (n r K : ℕ) (S : List ℕ) (D : List (List ℕ)) : Bool :=
  D.all (wfEdge n r S) && decide D.Nodup && decide (D.length ≤ K)
variable [DecidableEq F]
def verifyL (th : ℕ → ℕ → F) (n q r K : ℕ) (regs : List F) (S : List ℕ) (D : List (List ℕ)) : Bool :=
  wfS n S && wfProp n r K S D &&
    decide ((S.map (fun v => regs.getD v 0)).sum = (D.map (QL th n q S)).sum)
end Alg
def qOf (r K : ℕ) : ℕ := min r (1 + Nat.clog 2 (K + 1))
section Math
variable {F : Type} [CommRing F] {n : ℕ}
def sF (th : ℕ → ℕ → F) (t : ℕ) (X : Finset (Fin n)) : F := ∑ w ∈ X, th t w.val
def affF (th : ℕ → ℕ → F) (n i : ℕ) (X : Finset (Fin n)) : F := th (i + 2) n + sF th (i + 2) X
def prodAffF (th : ℕ → ℕ → F) (n q : ℕ) (X : Finset (Fin n)) : F :=
  ∏ i ∈ Finset.range (q - 2), affF th n i X
def PvF (th : ℕ → ℕ → F) (q : ℕ) (v : Fin n) (e : Finset (Fin n)) : F :=
  if v ∈ e then (th 0 v * sF th 1 e - th 1 v * sF th 0 e) * prodAffF th n q e else 0
def QF (th : ℕ → ℕ → F) (q : ℕ) (S e : Finset (Fin n)) : F := ∑ v ∈ S, PvF th q v e
def regF (th : ℕ → ℕ → F) (q : ℕ) (E : Finset (Finset (Fin n))) (v : Fin n) : F :=
  ∑ e ∈ E, PvF th q v e
def regZ (th : ℕ → ℕ → F) (q : ℕ) (z : Finset (Fin n) → ℤ) (v : Fin n) : F :=
  ∑ e : Finset (Fin n), z e • PvF th q v e
end Math
def Rep (n : ℕ) (l : List ℕ) (e : Finset (Fin n)) : Prop :=
  l.Nodup ∧ ∀ i, i ∈ l ↔ ∃ h : i < n, (⟨i, h⟩ : Fin n) ∈ e
theorem Rep.toFinset_eq {n : ℕ} {l : List ℕ} {e : Finset (Fin n)} (h : Rep n l e) :
    l.toFinset = e.map Fin.valEmbedding := by
  ext i
  simp only [List.mem_toFinset, h.2, Finset.mem_map, Fin.valEmbedding_apply]
  constructor
  · rintro ⟨hi, he⟩; exact ⟨_, he, rfl⟩
  · rintro ⟨w, hw, rfl⟩; exact ⟨w.2, hw⟩
theorem Rep.sum_eq {M : Type*} [AddCommMonoid M] {n : ℕ} {l : List ℕ} {e : Finset (Fin n)}
    (h : Rep n l e) (g : ℕ → M) : (l.map g).sum = ∑ w ∈ e, g w.val := by
  rw [← List.sum_toFinset g h.1, h.toFinset_eq, Finset.sum_map]
  rfl
theorem Rep.mem_iff {n : ℕ} {l : List ℕ} {e : Finset (Fin n)} (h : Rep n l e) (v : Fin n) :
    v.val ∈ l ↔ v ∈ e := by
  rw [h.2]; exact ⟨fun ⟨_, hv⟩ => hv, fun hv => ⟨v.2, hv⟩⟩
theorem Rep.length_eq {n : ℕ} {l : List ℕ} {e : Finset (Fin n)} (h : Rep n l e) :
    l.length = e.card := by
  rw [← List.toFinset_card_of_nodup h.1, h.toFinset_eq, Finset.card_map]
theorem Rep.lt {n : ℕ} {l : List ℕ} {e : Finset (Fin n)} (h : Rep n l e) {i : ℕ} (hi : i ∈ l) :
    i < n := ((h.2 i).1 hi).1
theorem rep_canon {n : ℕ} (e : Finset (Fin n)) : Rep n (canon e) e := by
  refine ⟨(List.nodup_range).filter _, fun i => ?_⟩
  simp only [canon, List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨_, h⟩; exact h
  · rintro ⟨hi, he⟩; exact ⟨hi, hi, he⟩
theorem canon_pairwise {n : ℕ} (e : Finset (Fin n)) : (canon e).Pairwise (· < ·) :=
  List.pairwise_lt_range.filter _
theorem rep_toFS {n : ℕ} {l : List ℕ} (hl : l.Nodup) (hlt : ∀ i ∈ l, i < n) : Rep n l (toFS n l) := by
  refine ⟨hl, fun i => ?_⟩
  simp only [toFS, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun hi => ⟨hlt i hi, hi⟩, fun ⟨_, hi⟩ => hi⟩
theorem Rep.unique {n : ℕ} {l : List ℕ} {e e' : Finset (Fin n)} (h : Rep n l e) (h' : Rep n l e') :
    e = e' := by
  ext v; rw [← h.mem_iff, h'.mem_iff]
theorem eq_of_pairwise_lt {l l' : List ℕ} (hl : l.Pairwise (· < ·)) (hl' : l'.Pairwise (· < ·))
    (hm : ∀ i, i ∈ l ↔ i ∈ l') : l = l' := by
  exact List.Subset.antisymm_of_pairwise hl hl' (fun i hi => (hm i).1 hi) (fun i hi => (hm i).2 hi)
section Bridge
variable {F : Type} [CommRing F] {n : ℕ}
theorem sL_eq (th : ℕ → ℕ → F) (t : ℕ) {l : List ℕ} {e : Finset (Fin n)} (h : Rep n l e) :
    sL th t l = sF th t e := h.sum_eq _
theorem prodAffL_eq (th : ℕ → ℕ → F) (q : ℕ) {l : List ℕ} {e : Finset (Fin n)} (h : Rep n l e) :
    prodAffL th n q l = prodAffF th n q e := by
  unfold prodAffL prodAffF affL affF
  rw [Finset.prod_range, ← List.prod_ofFn]
  simp only [sL_eq th _ h]
  congr 1
  apply List.ext_getElem <;> simp
theorem PvL_eq (th : ℕ → ℕ → F) (q : ℕ) (v : Fin n) {l : List ℕ} {e : Finset (Fin n)}
    (h : Rep n l e) : PvL th n q v.val l = PvF th q v e := by
  unfold PvL PvF
  simp only [h.mem_iff, sL_eq th _ h, prodAffL_eq th q h]
theorem QL_eq (th : ℕ → ℕ → F) (q : ℕ) {lS l : List ℕ} {S e : Finset (Fin n)} (hS : Rep n lS S)
    (h : Rep n l e) : QL th n q lS l = QF th q S e := by
  unfold QL QF
  rw [hS.sum_eq (fun v => PvL th n q v l)]
  exact Finset.sum_congr rfl (fun v _ => PvL_eq th q v h)
end Bridge
end HypRecov.VER

end
section
namespace HypRecov.VER
open HypRecov.ALG
variable {F : Type} [CommRing F] {n : ℕ}
theorem sF_inter_add_sdiff (th : ℕ → ℕ → F) (t : ℕ) (e S : Finset (Fin n)) :
    sF th t (e ∩ S) + sF th t (e \ S) = sF th t e :=
  Finset.sum_inter_add_sum_sdiff e S _
@[simp] theorem sF_empty (th : ℕ → ℕ → F) (t : ℕ) : sF th t (∅ : Finset (Fin n)) = 0 := by
  simp [sF]
theorem QF_eq (th : ℕ → ℕ → F) (q : ℕ) (S e : Finset (Fin n)) :
    QF th q S e = (sF th 0 (e ∩ S) * sF th 1 (e \ S) - sF th 1 (e ∩ S) * sF th 0 (e \ S))
      * prodAffF th n q e := by
  have h1 := sF_inter_add_sdiff th 1 e S
  have h0 := sF_inter_add_sdiff th 0 e S
  have hf : S.filter (· ∈ e) = e ∩ S := by ext; simp [and_comm]
  have key : QF th q S e = (sF th 0 (e ∩ S) * sF th 1 e - sF th 1 (e ∩ S) * sF th 0 e)
      * prodAffF th n q e := by
    unfold QF PvF
    rw [← Finset.sum_filter, hf, ← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.sum_mul]
    rfl
  rw [key, ← h1, ← h0]; ring
theorem QF_eq_double (th : ℕ → ℕ → F) (q : ℕ) (S e : Finset (Fin n)) :
    QF th q S e = (∑ u ∈ e ∩ S, ∑ v ∈ e \ S, (th 0 u * th 1 v - th 1 u * th 0 v))
      * prodAffF th n q e := by
  rw [QF_eq]; congr 1
  simp only [sF, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
theorem QF_eq_zero_of_not_crossing (th : ℕ → ℕ → F) (q : ℕ) (S e : Finset (Fin n))
    (h : ¬ ((e ∩ S).Nonempty ∧ (e \ S).Nonempty)) : QF th q S e = 0 := by
  rw [QF_eq]
  rcases not_and_or.1 h with h | h <;>
    simp [Finset.not_nonempty_iff_eq_empty.1 h]
theorem sum_QF_eq_bdry (th : ℕ → ℕ → F) (q : ℕ) (E : Finset (Finset (Fin n))) (S : Finset (Fin n)) :
    ∑ e ∈ E, QF th q S e = ∑ e ∈ bdry E S, QF th q S e := by
  unfold bdry
  rw [Finset.sum_filter_of_ne]
  intro e _ hne
  by_contra h
  exact hne (QF_eq_zero_of_not_crossing th q S e h)
theorem sum_regF (th : ℕ → ℕ → F) (q : ℕ) (E : Finset (Finset (Fin n))) (S : Finset (Fin n)) :
    ∑ v ∈ S, regF th q E v = ∑ e ∈ E, QF th q S e := by
  unfold regF QF; exact Finset.sum_comm
theorem sum_regF_eq_bdry (th : ℕ → ℕ → F) (q : ℕ) (E : Finset (Finset (Fin n))) (S : Finset (Fin n)) :
    ∑ v ∈ S, regF th q E v = ∑ e ∈ bdry E S, QF th q S e := by
  rw [sum_regF, sum_QF_eq_bdry]
theorem regF_sdiff (th : ℕ → ℕ → F) (q : ℕ) {E D : Finset (Finset (Fin n))} (hD : D ⊆ E) (v : Fin n) :
    regF th q (E \ D) v = regF th q E v - ∑ e ∈ D, PvF th q v e := by
  unfold regF; rw [← Finset.sum_sdiff hD]; ring
theorem regZ_indicator (th : ℕ → ℕ → F) (q : ℕ) (E : Finset (Finset (Fin n))) (v : Fin n) :
    regZ th q (fun e => if e ∈ E then 1 else 0) v = regF th q E v := by
  unfold regZ regF
  simp only [ite_smul, one_smul, zero_smul]
  rw [Finset.sum_ite_mem, Finset.univ_inter]
theorem regZ_sub (th : ℕ → ℕ → F) (q : ℕ) (z z' : Finset (Fin n) → ℤ) (v : Fin n) :
    regZ th q (z - z') v = regZ th q z v - regZ th q z' v := by
  unfold regZ; simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
def RegsOf (th : ℕ → ℕ → F) (q : ℕ) (E : Finset (Finset (Fin n))) (regs : List F) : Prop :=
  ∀ v : Fin n, regs.getD v.val 0 = regF th q E v
theorem getD_map_range (f : ℕ → F) (v : ℕ) (hv : v < n) :
    ((List.range n).map f).getD v 0 = f v := by
  simp [List.getD_eq_getElem?_getD, hv]
theorem regsOf_subEdgeL (th : ℕ → ℕ → F) (q : ℕ) {E : Finset (Finset (Fin n))} {regs : List F}
    (h : RegsOf th q E regs) {l : List ℕ} {e : Finset (Fin n)} (hl : Rep n l e) (he : e ∈ E) :
    RegsOf th q (E.erase e) (subEdgeL th n q regs l) := by
  intro v
  unfold subEdgeL
  rw [getD_map_range _ _ v.2, h v, PvL_eq th q v hl]
  have := regF_sdiff th q (D := {e}) (Finset.singleton_subset_iff.2 he) v
  rw [Finset.sdiff_singleton_eq_erase, Finset.sum_singleton] at this
  exact this.symm
theorem regsOf_subEdgesL (th : ℕ → ℕ → F) (q : ℕ) :
    ∀ (D : List (List ℕ)) {E : Finset (Finset (Fin n))} {regs : List F}, RegsOf th q E regs →
      (∀ l ∈ D, Rep n l (toFS n l) ∧ toFS n l ∈ E) → (D.map (toFS n)).Nodup →
      RegsOf th q (E \ toFam n D) (subEdgesL th n q regs D)
  | [], E, regs, h, _, _ => by simpa [subEdgesL, toFam] using h
  | l :: D, E, regs, h, hD, hnd => by
    have hl := hD l (List.mem_cons_self ..)
    have h1 := regsOf_subEdgeL th q h hl.1 hl.2
    have hnd' : toFS n l ∉ D.map (toFS n) ∧ (D.map (toFS n)).Nodup := by
      rw [List.map_cons, List.nodup_cons] at hnd; exact hnd
    have h2 := regsOf_subEdgesL th q D h1
      (fun l' hl' => ⟨(hD l' (List.mem_cons_of_mem _ hl')).1,
        Finset.mem_erase.2 ⟨fun he => hnd'.1 (by
          rw [List.mem_map]; exact ⟨l', hl', he⟩), (hD l' (List.mem_cons_of_mem _ hl')).2⟩⟩)
      hnd'.2
    have he : E.erase (toFS n l) \ toFam n D = E \ toFam n (l :: D) := by
      ext x; simp [toFam, Finset.mem_sdiff, Finset.mem_erase]; tauto
    simpa [subEdgesL, List.foldl_cons, he] using h2
theorem regsOf_regsL (th : ℕ → ℕ → F) (q : ℕ) (El : List (List ℕ))
    (hEl : ∀ l ∈ El, Rep n l (toFS n l)) (hnd : (El.map (toFS n)).Nodup) :
    RegsOf th q (toFam n El) (regsL th n q El) := by
  intro v
  unfold regsL regF toFam
  rw [getD_map_range _ _ v.2, List.sum_toFinset _ hnd, List.map_map]
  congr 1
  apply List.map_congr_left
  intro l hl
  exact PvL_eq th q v (hEl l hl)
end HypRecov.VER

end
section
namespace HypRecov.VER
open HypRecov.ALG
variable {n : ℕ}
theorem rep_of_wfS {S : List ℕ} (h : wfS n S = true) : Rep n S (toFS n S) := by
  simp only [wfS, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact rep_toFS h.1 (fun i hi => by simpa using h.2 i hi)
theorem canonB_iff {e : List ℕ} : canonB n e = true ↔ e.Pairwise (· < ·) ∧ ∀ i ∈ e, i < n := by
  simp [canonB]
theorem rep_of_canonB {e : List ℕ} (h : canonB n e = true) : Rep n e (toFS n e) := by
  rw [canonB_iff] at h
  exact rep_toFS h.1.nodup h.2
theorem canonB_canon (e : Finset (Fin n)) : canonB n (canon e) = true :=
  canonB_iff.2 ⟨canon_pairwise e, fun _ hi => (rep_canon e).lt hi⟩
theorem toFS_canon (e : Finset (Fin n)) : toFS n (canon e) = e :=
  (rep_of_canonB (canonB_canon e)).unique (rep_canon e)
theorem crossB_iff {S e : List ℕ} {S' e' : Finset (Fin n)} (hS : Rep n S S') (he : Rep n e e') :
    crossB S e = true ↔ IsCrossing S' e' := by
  simp only [crossB, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq, IsCrossing]
  constructor
  · rintro ⟨⟨v, hv, hvS⟩, ⟨w, hw, hwS⟩⟩
    have hvn := he.lt hv; have hwn := he.lt hw
    refine ⟨⟨⟨v, hvn⟩, ?_⟩, ⟨⟨w, hwn⟩, ?_⟩⟩
    · exact Finset.mem_inter.2 ⟨(he.mem_iff ⟨v, hvn⟩).1 hv, (hS.mem_iff ⟨v, hvn⟩).1 hvS⟩
    · exact Finset.mem_sdiff.2 ⟨(he.mem_iff ⟨w, hwn⟩).1 hw, fun h => hwS ((hS.mem_iff ⟨w, hwn⟩).2 h)⟩
  · rintro ⟨⟨v, hv⟩, ⟨w, hw⟩⟩
    rw [Finset.mem_inter, ← he.mem_iff, ← hS.mem_iff] at hv
    rw [Finset.mem_sdiff, ← he.mem_iff, ← hS.mem_iff] at hw
    exact ⟨⟨v, hv.1, hv.2⟩, ⟨w, hw.1, hw.2⟩⟩
theorem wfEdge_spec {r : ℕ} {S e : List ℕ} (hS : Rep n S (toFS n S)) (h : wfEdge n r S e = true) :
    canonB n e = true ∧ Rep n e (toFS n e) ∧ (toFS n e).card = r ∧ IsCrossing (toFS n S) (toFS n e) := by
  simp only [wfEdge, Bool.and_eq_true, beq_iff_eq] at h
  have he := rep_of_canonB h.1.1
  exact ⟨h.1.1, he, he.length_eq ▸ h.1.2, (crossB_iff hS he).1 h.2⟩
theorem nodup_map_toFS {D : List (List ℕ)} (hc : ∀ l ∈ D, canonB n l = true) (hnd : D.Nodup) :
    (D.map (toFS n)).Nodup := by
  refine hnd.map_on (fun l hl l' hl' heq => ?_)
  have h1 := hc l hl; have h2 := hc l' hl'
  rw [canonB_iff] at h1 h2
  apply eq_of_pairwise_lt h1.1 h2.1
  intro i
  have r1 := rep_of_canonB (hc l hl); have r2 := rep_of_canonB (hc l' hl')
  rw [r1.2, r2.2, heq]
theorem wfProp_spec {r K : ℕ} {S : List ℕ} {D : List (List ℕ)} (hS : Rep n S (toFS n S))
    (h : wfProp n r K S D = true) :
    (D.map (toFS n)).Nodup ∧ (∀ l ∈ D, Rep n l (toFS n l)) ∧
      (∀ e ∈ toFam n D, e.card = r ∧ IsCrossing (toFS n S) e) ∧ (toFam n D).card ≤ K := by
  simp only [wfProp, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  have hnd := nodup_map_toFS (fun l hl => (wfEdge_spec hS (h.1.1 l hl)).1) h.1.2
  refine ⟨hnd, fun l hl => (wfEdge_spec hS (h.1.1 l hl)).2.1, ?_, ?_⟩
  · intro e he
    simp only [toFam, List.mem_toFinset, List.mem_map] at he
    obtain ⟨l, hl, rfl⟩ := he
    exact (wfEdge_spec hS (h.1.1 l hl)).2.2
  · rw [toFam, List.toFinset_card_of_nodup hnd, List.length_map]; exact h.2
section
variable {F : Type} [CommRing F]
theorem sum_QL_eq {q : ℕ} (th : ℕ → ℕ → F) {S : List ℕ} {S' : Finset (Fin n)} (hS : Rep n S S')
    {D : List (List ℕ)} (hD : ∀ l ∈ D, Rep n l (toFS n l)) (hnd : (D.map (toFS n)).Nodup) :
    (D.map (QL th n q S)).sum = ∑ e ∈ toFam n D, QF th q S' e := by
  rw [toFam, List.sum_toFinset _ hnd, List.map_map]
  congr 1
  exact List.map_congr_left (fun l hl => QL_eq th q hS (hD l hl))
def errF (th : ℕ → ℕ → F) (q : ℕ) (E : Finset (Finset (Fin n))) (S : Finset (Fin n))
    (D : Finset (Finset (Fin n))) : F :=
  ∑ e ∈ bdry E S, QF th q S e - ∑ e ∈ D, QF th q S e
variable [DecidableEq F]
theorem verifyL_iff (th : ℕ → ℕ → F) {q r K : ℕ} {E : Finset (Finset (Fin n))} {regs : List F}
    (hregs : RegsOf th q E regs) {S : List ℕ} {D : List (List ℕ)} (hS : wfS n S = true)
    (hD : wfProp n r K S D = true) :
    verifyL th n q r K regs S D = true ↔ errF th q E (toFS n S) (toFam n D) = 0 := by
  have hSr := rep_of_wfS hS
  obtain ⟨hnd, hrep, -, -⟩ := wfProp_spec hSr hD
  simp only [verifyL, hS, hD, Bool.true_and, decide_eq_true_eq]
  rw [hSr.sum_eq (fun v => regs.getD v 0), sum_QL_eq th hSr hrep hnd, errF, sub_eq_zero]
  rw [Finset.sum_congr rfl (fun v _ => hregs v), sum_regF_eq_bdry]
theorem verifyL_sound (th : ℕ → ℕ → F) {q r K : ℕ} {E : Finset (Finset (Fin n))} {regs : List F}
    (hregs : RegsOf th q E regs) {S : List ℕ} {D : List (List ℕ)}
    (h : verifyL th n q r K regs S D = true) :
    wfS n S = true ∧ wfProp n r K S D = true ∧ errF th q E (toFS n S) (toFam n D) = 0 := by
  have hS : wfS n S = true := by
    simp only [verifyL, Bool.and_eq_true] at h; exact h.1.1
  have hD : wfProp n r K S D = true := by
    simp only [verifyL, Bool.and_eq_true] at h; exact h.1.2
  exact ⟨hS, hD, (verifyL_iff th hregs hS hD).1 h⟩
theorem verifyL_complete (th : ℕ → ℕ → F) {q r K : ℕ} {E : Finset (Finset (Fin n))} {regs : List F}
    (hregs : RegsOf th q E regs) (hE : ∀ e ∈ E, e.card = r) {S : List ℕ} (hS : wfS n S = true)
    {D : List (List ℕ)} (hnd : D.Nodup) (hmem : ∀ l ∈ D, ∃ e ∈ bdry E (toFS n S), l = canon e)
    (hall : ∀ e ∈ bdry E (toFS n S), canon e ∈ D) (hK : D.length ≤ K) :
    verifyL th n q r K regs S D = true := by
  have hSr := rep_of_wfS hS
  have hD : wfProp n r K S D = true := by
    simp only [wfProp, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    refine ⟨⟨fun l hl => ?_, hnd⟩, hK⟩
    obtain ⟨e, he, rfl⟩ := hmem l hl
    have heE := (Finset.mem_filter.1 he)
    simp only [wfEdge, Bool.and_eq_true, beq_iff_eq]
    refine ⟨⟨canonB_canon e, ?_⟩, ?_⟩
    · rw [(rep_canon e).length_eq]; exact hE e heE.1
    · exact (crossB_iff hSr (rep_canon e)).2 heE.2
  rw [verifyL_iff th hregs hS hD, errF, sub_eq_zero]
  congr 1
  ext e
  simp only [toFam, List.mem_toFinset, List.mem_map]
  constructor
  · intro he; exact ⟨canon e, hall e he, toFS_canon e⟩
  · rintro ⟨l, hl, rfl⟩
    obtain ⟨e', he', rfl⟩ := hmem l hl
    rw [toFS_canon]; exact he'
theorem verifyL_complete_sorted (th : ℕ → ℕ → F) {q r K : ℕ} {E : Finset (Finset (Fin n))}
    {regs : List F} (hregs : RegsOf th q E regs) (hE : ∀ e ∈ E, e.card = r) {S : List ℕ}
    (hS : wfS n S = true) (hK : (bdry E (toFS n S)).card ≤ K) :
    verifyL th n q r K regs S (((bdry E (toFS n S)).image canon).sort (· ≤ ·)) = true := by
  apply verifyL_complete th hregs hE hS (Finset.sort_nodup _ _)
  · intro l hl
    rw [Finset.mem_sort, Finset.mem_image] at hl
    obtain ⟨e, he, rfl⟩ := hl; exact ⟨e, he, rfl⟩
  · intro e he; rw [Finset.mem_sort]; exact Finset.mem_image_of_mem _ he
  · rw [Finset.length_sort]; exact Finset.card_image_le.trans hK
end
end HypRecov.VER

end
section
namespace HypRecov.VER
open HypRecov.ALG
variable {n : ℕ}
def mom (E D : Finset (Finset (Fin n))) (S B : Finset (Fin n)) : ℤ :=
  (((bdry E S).filter (B ⊆ ·)).card : ℤ) - ((D.filter (B ⊆ ·)).card : ℤ)
theorem qOf_le (r K : ℕ) : qOf r K ≤ r := min_le_left _ _
theorem two_le_qOf {r K : ℕ} (hr : 2 ≤ r) (hK : 1 ≤ K) : 2 ≤ qOf r K := by
  unfold qOf
  have : 1 ≤ Nat.clog 2 (K + 1) := Nat.clog_pos (by norm_num) (by omega)
  omega
theorem lt_two_pow_qOf {r K : ℕ} (h : qOf r K < r) : K < 2 ^ (qOf r K - 1) := by
  have hq : qOf r K = 1 + Nat.clog 2 (K + 1) := by unfold qOf at h ⊢; omega
  rw [hq, Nat.add_sub_cancel_left]
  have := Nat.le_pow_clog (by norm_num : 1 < 2) (K + 1)
  omega
theorem mom_bound_bdry {E : Finset (Finset (Fin n))} {S B : Finset (Fin n)} :
    ((bdry E S).filter (B ⊆ ·)).card ≤ 2 ^ n := by
  calc _ ≤ (Finset.univ : Finset (Finset (Fin n))).card := Finset.card_le_univ _
    _ = 2 ^ n := by simp
theorem natAbs_mom_lt {E D : Finset (Finset (Fin n))} {S B : Finset (Fin n)} {K : ℕ}
    (hK : D.card ≤ K) : (mom E D S B).natAbs < 2 ^ (n + Nat.log 2 K + 1) := by
  have h1 := @mom_bound_bdry n E S B
  have h2 : (D.filter (B ⊆ ·)).card ≤ K := (Finset.card_filter_le _ _).trans hK
  have h3 : K < 2 ^ (Nat.log 2 K + 1) := Nat.lt_pow_succ_log_self (by norm_num) K
  have h4 : 2 ^ n ≤ 2 ^ (n + Nat.log 2 K) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h5 : 2 ^ (Nat.log 2 K + 1) ≤ 2 ^ (n + Nat.log 2 K + 1) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have h6 : 2 ^ (n + Nat.log 2 K + 1) = 2 * 2 ^ (n + Nat.log 2 K) := by rw [pow_succ]; ring
  unfold mom
  omega
theorem sum_subtype_ind (Q : Finset (Fin n) → Prop) [DecidablePred Q] (X : Finset (Finset (Fin n)))
    (hX : ∀ e ∈ X, Q e) :
    ∑ e : {e // Q e}, (if e.1 ∈ X then (1 : ℝ) else 0) = X.card := by
  rw [Finset.sum_boole]
  congr 1
  refine Finset.card_bij (fun e _ => e.1) (fun e he => by simpa using he)
    (fun a _ b _ h => Subtype.ext h) (fun e he => ⟨⟨e, hX e he⟩, by simpa using he, rfl⟩)
theorem filter_superset_card {X : Finset (Finset (Fin n))} {r : ℕ} (hX : ∀ f ∈ X, f.card = r)
    {e : Finset (Fin n)} (he : e.card = r) :
    (X.filter (e ⊆ ·)).card = if e ∈ X then 1 else 0 := by
  have : X.filter (e ⊆ ·) = if e ∈ X then {e} else ∅ := by
    ext f
    simp only [Finset.mem_filter]
    split_ifs with h
    · simp only [Finset.mem_singleton]
      constructor
      · rintro ⟨hf, hsub⟩
        exact (Finset.eq_of_subset_of_card_le hsub (by rw [hX f hf, he])).symm
      · rintro rfl; exact ⟨h, subset_refl _⟩
    · simp only [Finset.notMem_empty, iff_false, not_and]
      intro hf hsub
      exact h ((Finset.eq_of_subset_of_card_le hsub (by rw [hX f hf, he])) ▸ hf)
  rw [this]; split_ifs <;> simp
theorem exists_moment {r K : ℕ} (hr : 2 ≤ r) (hK1 : 1 ≤ K) {E D : Finset (Finset (Fin n))}
    {S : Finset (Fin n)} (hE : ∀ e ∈ E, e.card = r) (hD : ∀ e ∈ D, e.card = r ∧ IsCrossing S e)
    (hK : D.card ≤ K) (hne : D ≠ bdry E S) :
    ∃ B, IsCrossing S B ∧ B.card ≤ qOf r K ∧ mom E D S B ≠ 0 := by
  have hbd : ∀ e ∈ bdry E S, e.card = r ∧ IsCrossing S e := by
    intro e he
    have := Finset.mem_filter.1 he
    exact ⟨hE e this.1, this.2⟩
  obtain ⟨e, he⟩ : ∃ e, (e ∈ bdry E S ∧ e ∉ D) ∨ (e ∈ D ∧ e ∉ bdry E S) := by
    by_contra hc
    push Not at hc
    exact hne (Finset.ext fun e => ⟨fun h => (hc e).2 h, fun h => (hc e).1 h⟩)
  have heR : e.card = r ∧ IsCrossing S e := by
    rcases he with h | h
    · exact hbd e h.1
    · exact hD e h.1
  by_cases hq : qOf r K = r
  · refine ⟨e, heR.2, by rw [hq, heR.1], ?_⟩
    unfold mom
    rw [filter_superset_card (fun f hf => (hbd f hf).1) heR.1,
      filter_superset_card (fun f hf => (hD f hf).1) heR.1]
    rcases he with h | h <;> simp [h.1, h.2]
  · have hlt : qOf r K < r := lt_of_le_of_ne (qOf_le r K) hq
    set q := qOf r K with hqdef
    have hq2 : 2 ≤ q := two_le_qOf hr hK1
    have hKq := lt_two_pow_qOf hlt
    by_contra hcon
    push Not at hcon
    let h : {e : Finset (Fin n) // e.card = r ∧ IsCrossing S e} → ℝ :=
      fun e => (if e.1 ∈ bdry E S then 1 else 0) - (if e.1 ∈ D then 1 else 0)
    have hne' : h ≠ 0 := by
      intro h0
      have := congrFun h0 ⟨e, heR⟩
      simp only [h, Pi.zero_apply] at this
      rcases he with hh | hh <;> simp [hh.1, hh.2] at this
    have hker : (crossingMatrix n q r S).mulVec h = 0 := by
      funext A
      have hA := hcon A.1 A.2.2 (le_of_eq A.2.1)
      simp only [Matrix.mulVec, dotProduct, crossingMatrix, Pi.zero_apply]
      have key : ∀ j : {e : Finset (Fin n) // e.card = r ∧ IsCrossing S e},
          (if A.1 ⊆ j.1 then (1 : ℝ) else 0) * h j =
            (if j.1 ∈ (bdry E S).filter (A.1 ⊆ ·) then 1 else 0) -
              (if j.1 ∈ D.filter (A.1 ⊆ ·) then 1 else 0) := by
        intro j
        simp only [h, Finset.mem_filter]
        split_ifs <;> simp_all
      rw [Finset.sum_congr rfl (fun j _ => key j), Finset.sum_sub_distrib,
        sum_subtype_ind (fun e => e.card = r ∧ IsCrossing S e) _
          (fun f hf => hbd f (Finset.mem_filter.1 hf).1),
        sum_subtype_ind (fun e => e.card = r ∧ IsCrossing S e) _
          (fun f hf => hD f (Finset.mem_filter.1 hf).1)]
      unfold mom at hA
      have : (((bdry E S).filter (A.1 ⊆ ·)).card : ℤ) = ((D.filter (A.1 ⊆ ·)).card : ℤ) := by
        linarith
      have : ((bdry E S).filter (A.1 ⊆ ·)).card = (D.filter (A.1 ⊆ ·)).card := by exact_mod_cast this
      rw [this]; ring
    have h32 := (HypRecov.lemma_3_2 n q r hq2 (qOf_le r K) S h hne' hker).2
    have hcount : (Finset.univ.filter (fun e => h e < 0)).card ≤ D.card := by
      apply Finset.card_le_card_of_injOn (fun e => e.1)
      · intro a ha
        simp only [Finset.coe_filter, Finset.mem_univ, true_and] at ha
        by_contra hnot
        have hnot' : a.1 ∉ D := by simpa using hnot
        have ha' : h a < 0 := by simpa using ha
        simp only [h, hnot', if_false, sub_zero] at ha'
        split_ifs at ha' <;> linarith
      · intro a _ b _ hab; exact Subtype.ext hab
    have hfin : 2 ^ (q - 1) ≤ K := h32.trans (hcount.trans hK)
    rw [hqdef] at hfin
    omega
section Witness
variable {F : Type} [CommRing F]
def thStar (n : ℕ) (u v : Fin n) (l : List (Fin n)) : ℕ → ℕ → F
  | 0, j => if j = u.val then 1 else 0
  | 1, j => if j = v.val then 1 else 0
  | i + 2, j => if h : i < l.length then (if (l[i]).val = j then 1 else 0) else (if j = n then 1 else 0)
theorem sF_thStar_zero (u v : Fin n) (l : List (Fin n)) (X : Finset (Fin n)) :
    sF (thStar (F := F) n u v l) 0 X = if u ∈ X then 1 else 0 := by
  simp [sF, thStar, Fin.val_inj]
theorem sF_thStar_one (u v : Fin n) (l : List (Fin n)) (X : Finset (Fin n)) :
    sF (thStar (F := F) n u v l) 1 X = if v ∈ X then 1 else 0 := by
  simp [sF, thStar, Fin.val_inj]
theorem affF_thStar (u v : Fin n) (l : List (Fin n)) (i : ℕ) (X : Finset (Fin n)) :
    affF (thStar (F := F) n u v l) n i X = if ∀ h : i < l.length, l[i] ∈ X then 1 else 0 := by
  unfold affF sF
  by_cases hi : i < l.length
  · have h1 : (l[i]).val ≠ n := (l[i]).isLt.ne
    simp [thStar, hi, h1, Fin.val_inj]
  · have h2 : ∀ w : Fin n, w.val ≠ n := fun w => w.isLt.ne
    simp [thStar, hi, h2]
theorem prodAffF_thStar (u v : Fin n) (B' : Finset (Fin n)) (q : ℕ) (hB' : B'.card ≤ q - 2)
    (X : Finset (Fin n)) :
    prodAffF (thStar (F := F) n u v B'.toList) n q X = if B' ⊆ X then 1 else 0 := by
  unfold prodAffF
  simp only [affF_thStar]
  rw [Finset.prod_boole]
  congr 1
  apply propext
  have hlen : B'.toList.length ≤ q - 2 := by rw [Finset.length_toList]; exact hB'
  constructor
  · intro hall x hx
    rw [← Finset.mem_toList] at hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    exact hall i (Finset.mem_range.2 (by omega)) hi
  · intro hsub i _ hi
    exact hsub (Finset.mem_toList.1 (List.getElem_mem hi))
theorem QF_thStar {q : ℕ} {S B : Finset (Fin n)} {u v : Fin n} (hu : u ∈ B) (huS : u ∈ S)
    (hv : v ∈ B) (hvS : v ∉ S) (hB : B.card ≤ q) (e : Finset (Fin n)) :
    QF (thStar (F := F) n u v (B \ {u, v}).toList) q S e = if B ⊆ e then 1 else 0 := by
  have huv : u ≠ v := by rintro rfl; exact hvS huS
  have hcard : (B \ {u, v}).card ≤ q - 2 := by
    have hsub : ({u, v} : Finset (Fin n)) ⊆ B := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_pair huv]; omega
  rw [QF_eq, prodAffF_thStar u v _ q hcard, sF_thStar_zero, sF_thStar_zero, sF_thStar_one,
    sF_thStar_one]
  have e1 : (u ∈ e ∩ S) ↔ u ∈ e := by simp [huS]
  have e2 : (v ∈ e \ S) ↔ v ∈ e := by simp [hvS]
  have e3 : v ∉ e ∩ S := by simp [hvS]
  have e4 : u ∉ e \ S := by simp [huS]
  simp only [e1, e2, e3, e4, if_false, mul_zero, sub_zero]
  have key : B ⊆ e ↔ u ∈ e ∧ v ∈ e ∧ B \ {u, v} ⊆ e := by
    constructor
    · intro h; exact ⟨h hu, h hv, Finset.sdiff_subset.trans h⟩
    · rintro ⟨h1, h2, h3⟩ x hx
      by_cases hxu : x = u
      · exact hxu ▸ h1
      by_cases hxv : x = v
      · exact hxv ▸ h2
      exact h3 (by simp [hx, hxu, hxv])
  by_cases hBe : B ⊆ e
  · obtain ⟨h1, h2, h3⟩ := key.1 hBe
    simp [hBe, h1, h2, h3]
  · rw [if_neg hBe]
    by_cases h1 : u ∈ e <;> by_cases h2 : v ∈ e <;> by_cases h3 : B \ {u, v} ⊆ e <;>
      simp_all
theorem errF_thStar {q : ℕ} {E D : Finset (Finset (Fin n))} {S B : Finset (Fin n)} {u v : Fin n}
    (hu : u ∈ B) (huS : u ∈ S) (hv : v ∈ B) (hvS : v ∉ S) (hB : B.card ≤ q) :
    errF (thStar (F := F) n u v (B \ {u, v}).toList) q E S D = (mom E D S B : F) := by
  unfold errF mom
  simp only [QF_thStar hu huS hv hvS hB, Finset.sum_boole]
  push_cast; ring
end Witness
end HypRecov.VER

end
section
namespace HypRecov.ALG
def clStep (n : ℕ) (adj : ℕ → ℕ → Bool) (avoid : ℕ → Bool) (S : List ℕ) : List ℕ :=
  (List.range n).filter (fun v => S.contains v || (!avoid v && S.any (fun u => !avoid u && adj u v)))
def reachL (n : ℕ) (adj : ℕ → ℕ → Bool) (avoid : ℕ → Bool) (z : ℕ) : List ℕ :=
  (clStep n adj avoid)^[n] ((List.range n).filter (fun v => v == z))
def nbhdL (n : ℕ) (adj : ℕ → ℕ → Bool) (L : List ℕ) : List ℕ :=
  (List.range n).filter (fun v => !L.contains v && L.any (fun u => adj u v))
def gAdj {F : Type} (I : Iface F) (P : List ℕ) (D : List (List ℕ)) (u v : ℕ) : Bool :=
  u != v && (lab P u == lab P v || decide (1 ≤ I.cnt D u v))
def lAdj (L : List (List ℕ)) (u v : ℕ) : Bool :=
  u != v && L.any (fun e => e.contains u && e.contains v)
def layerOf (Lp : List (ℕ × List ℕ)) (i : ℕ) : List (List ℕ) :=
  (Lp.filter (fun p => p.1 == i)).map Prod.snd
def meets2 (n : ℕ) (L : List (List ℕ)) (e : List ℕ) : Bool :=
  e.any (fun u => e.any (fun v => !(reachL n (lAdj L) (fun _ => false) u).contains v))
def firstLayer (n k : ℕ) (Lp : List (ℕ × List ℕ)) (e : List ℕ) : Option ℕ :=
  (List.range k).find? (fun i => meets2 n (layerOf Lp i) e)
def mergeL (P : List ℕ) (X : List ℕ) : List ℕ :=
  P.map (fun l => if X.any (fun a => lab P a == l) then lab P (X.headD 0) else l)
structure St where
  P : List ℕ
  Lp : List (ℕ × List ℕ)
def St.D (s : St) : List (List ℕ) := s.Lp.map Prod.snd
def processEdge (n k : ℕ) (s : St) (e : List ℕ) : St :=
  match firstLayer n k s.Lp e with
  | some i => ⟨s.P, s.Lp ++ [(i, e)]⟩
  | none => ⟨mergeL s.P e, s.Lp⟩
def spansL (P : List ℕ) (X : List ℕ) : Bool :=
  X.any (fun a => X.any (fun b => lab P a != lab P b))
def cliqueL (adj : ℕ → ℕ → Bool) (R : List ℕ) : Bool :=
  R.all (fun a => R.all (fun b => a == b || adj a b))
def fullTwo (n : ℕ) (adj : ℕ → ℕ → Bool) (R : List ℕ) : Bool :=
  let fulls := (List.range n).filter
    (fun s => !R.contains s && nbhdL n adj (reachL n adj R.contains s) == R)
  fulls.any (fun s1 => fulls.any (fun s2 => reachL n adj R.contains s1 != reachL n adj R.contains s2))
def sepOK (n r : ℕ) (adj : ℕ → ℕ → Bool) (P R : List ℕ) : Bool :=
  decide (0 < R.length) && decide (R.length < r) && cliqueL adj R && fullTwo n adj R && spansL P R
def sepCand (n : ℕ) (adj : ℕ → ℕ → Bool) (x s : ℕ) : Option (List ℕ) :=
  if (s == x || adj x s) then none
  else some (nbhdL n adj (reachL n adj (fun v => v == x || adj x v) s))
def sepScan (n r : ℕ) (adj : ℕ → ℕ → Bool) (P : List ℕ) : Option (List ℕ) :=
  (List.range n).findSome? (fun x => (List.range n).findSome? (fun s =>
    (sepCand n adj x s).bind (fun R => if sepOK n r adj P R then some R else none)))
def qCand (n : ℕ) (adj : ℕ → ℕ → Bool) (P : List ℕ) (u w : ℕ) : Option (List ℕ) :=
  if lab P w != lab P u then some (reachL n adj (fun v => lab P v == lab P u) w) else none
def isCanonL (n : ℕ) (e : List ℕ) : Bool :=
  e == (List.range n).filter (fun i => e.contains i)
def ansOK (n r : ℕ) (P : List ℕ) : Option (List (List ℕ)) → Option (List ℕ)
  | some (e :: _) => if (e.length == r && isCanonL n e && spansL P e) then some e else none
  | _ => none
def scanQ (orc : List (List ℕ) → List ℕ → Option (List (List ℕ))) (D : List (List ℕ))
    (n r : ℕ) (adj : ℕ → ℕ → Bool) (P : List ℕ) : Option (List ℕ) :=
  (List.range n).findSome? (fun u => (List.range n).findSome? (fun w =>
    (qCand n adj P u w).bind (fun C => ansOK n r P (orc D C))))
def pass {F : Type} (cs : List ℕ → List (List ℕ) → Option (List ℕ))
    (orc : List (List ℕ) → List ℕ → Option (List (List ℕ))) (n r k : ℕ) (I : Iface F) (s : St) :
    Option St :=
  match cs s.P s.D with
  | some e => some (processEdge n k s e)
  | none =>
    match sepScan n r (gAdj I s.P s.D) s.P with
    | some R => some ⟨mergeL s.P R, s.Lp⟩
    | none =>
      match scanQ orc s.D n r (gAdj I s.P s.D) s.P with
      | some e => some (processEdge n k s e)
      | none => none
def loopRes {F : Type} (cs : List ℕ → List (List ℕ) → Option (List ℕ))
    (orc : List (List ℕ) → List ℕ → Option (List (List ℕ))) (n r k : ℕ) (I : Iface F) :
    ℕ → St → Option (List (List ℕ))
  | 0, _ => none
  | b + 1, s =>
    match pass cs orc n r k I s with
    | some s' => loopRes cs orc n r k I b s'
    | none => some s.D
def Bpass (n k : ℕ) : ℕ := (k + 1) * (n - 1) + 1
def qList (n : ℕ) (adj : ℕ → ℕ → Bool) (P : List ℕ) : List (List ℕ) :=
  (List.range n).flatMap (fun u => (List.range n).filterMap (qCand n adj P u))
def qPrefix (orc : List (List ℕ) → List ℕ → Option (List (List ℕ))) (D : List (List ℕ))
    (n r : ℕ) (P : List ℕ) : List (List ℕ) → List (List ℕ)
  | [] => []
  | C :: cs =>
    match ansOK n r P (orc D C) with
    | some _ => [C]
    | none => C :: qPrefix orc D n r P cs
def passTr {F : Type} (cs : List ℕ → List (List ℕ) → Option (List ℕ))
    (orc : List (List ℕ) → List ℕ → Option (List (List ℕ))) (n r k : ℕ) (I : Iface F) (s : St) :
    List (List (List ℕ) × List ℕ) :=
  match cs s.P s.D with
  | some _ => []
  | none =>
    match sepScan n r (gAdj I s.P s.D) s.P with
    | some _ => []
    | none => (qPrefix orc s.D n r s.P (qList n (gAdj I s.P s.D) s.P)).map (fun C => (s.D, C))
def loopTr {F : Type} (cs : List ℕ → List (List ℕ) → Option (List ℕ))
    (orc : List (List ℕ) → List ℕ → Option (List (List ℕ))) (n r k : ℕ) (I : Iface F) :
    ℕ → St → List (List (List ℕ) × List ℕ)
  | 0, _ => []
  | b + 1, s =>
    passTr cs orc n r k I s ++
      match pass cs orc n r k I s with
      | some s' => loopTr cs orc n r k I b s'
      | none => []
def alg1Res {F : Type} (cs : List ℕ → List (List ℕ) → Option (List ℕ)) (n r k : ℕ) (I : Iface F)
    (orc : List (List ℕ) → List ℕ → Option (List (List ℕ))) : Option (List (List ℕ)) :=
  loopRes cs orc n r k I (Bpass n k) ⟨I.P0, []⟩
def alg1Gen {F : Type} (cs : List ℕ → List (List ℕ) → Option (List ℕ)) (n r k : ℕ) (I : Iface F)
    (orc : List (List ℕ) → List ℕ → Option (List (List ℕ))) :
    Option (List (List ℕ)) × List (List (List ℕ) × List ℕ) :=
  (alg1Res cs n r k I orc, loopTr cs orc n r k I (Bpass n k) ⟨I.P0, []⟩)
end HypRecov.ALG

end
section
open HypRecov
namespace HypRecov.ALG.M
theorem mem_toFS {n : ℕ} {l : List ℕ} {v : Fin n} : v ∈ toFS n l ↔ v.val ∈ l := by
  simp [toFS]
def IsRF (n : ℕ) (l : List ℕ) : Prop := (List.range n).filter (fun i => l.contains i) = l
theorem isRF_filter (n : ℕ) (p : ℕ → Bool) : IsRF n ((List.range n).filter p) := by
  unfold IsRF
  apply List.filter_congr
  intro x hx
  simp [List.mem_range.1 hx]
theorem IsRF.lt {n : ℕ} {l : List ℕ} (h : IsRF n l) {x : ℕ} (hx : x ∈ l) : x < n := by
  rw [← h] at hx
  exact List.mem_range.1 (List.mem_of_mem_filter hx)
theorem IsRF.nodup {n : ℕ} {l : List ℕ} (h : IsRF n l) : l.Nodup := by
  rw [← h]
  exact List.nodup_range.filter _
theorem eq_of_toFS {n : ℕ} {l₁ l₂ : List ℕ} (h₁ : IsRF n l₁) (h₂ : IsRF n l₂)
    (h : toFS n l₁ = toFS n l₂) : l₁ = l₂ := by
  rw [← h₁, ← h₂]
  apply List.filter_congr
  intro x hx
  have hx' : x < n := List.mem_range.1 hx
  have := congrArg (fun A => (⟨x, hx'⟩ : Fin n) ∈ A) h
  simp only [mem_toFS] at this
  simp [this]
theorem card_toFS {n : ℕ} {l : List ℕ} (h : IsRF n l) : (toFS n l).card = l.length := by
  have hm : (toFS n l).map Fin.valEmbedding = l.toFinset := by
    ext x
    simp only [Finset.mem_map, Fin.valEmbedding_apply, List.mem_toFinset, mem_toFS]
    constructor
    · rintro ⟨v, hv, rfl⟩; exact hv
    · intro hx; exact ⟨⟨x, h.lt hx⟩, hx, rfl⟩
  rw [← Finset.card_map Fin.valEmbedding, hm, List.toFinset_card_of_nodup h.nodup]
theorem mem_canon {n : ℕ} {e : Finset (Fin n)} {i : ℕ} :
    i ∈ canon e ↔ ∃ h : i < n, (⟨i, h⟩ : Fin n) ∈ e := by
  unfold canon
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨_, h⟩; exact h
  · rintro ⟨h, he⟩; exact ⟨h, h, he⟩
theorem toFS_canon {n : ℕ} (e : Finset (Fin n)) : toFS n (canon e) = e := by
  ext v
  rw [mem_toFS, mem_canon]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨v.2, h⟩⟩
theorem isRF_canon {n : ℕ} (e : Finset (Fin n)) : IsRF n (canon e) := isRF_filter _ _
theorem length_canon {n : ℕ} (e : Finset (Fin n)) : (canon e).length = e.card := by
  rw [← card_toFS (isRF_canon e), toFS_canon]
theorem canon_toFS {n : ℕ} {l : List ℕ} (h : IsRF n l) : canon (toFS n l) = l :=
  eq_of_toFS (isRF_canon _) h (toFS_canon _)
theorem isRF_iff_canon {n : ℕ} {l : List ℕ} : IsRF n l ↔ l = canon (toFS n l) :=
  ⟨fun h => (canon_toFS h).symm, fun h => h ▸ isRF_canon _⟩
theorem isCanonL_iff {n : ℕ} {e : List ℕ} : isCanonL n e = true ↔ IsRF n e := by
  unfold isCanonL IsRF
  rw [beq_iff_eq, eq_comm]
open Classical in
noncomputable def rc {n : ℕ} (G : SimpleGraph (Fin n)) (X : Finset (Fin n)) (z : Fin n) :
    Finset (Fin n) :=
  Finset.univ.filter (fun v => Relation.ReflTransGen (fun a b => G.Adj a b ∧ a ∉ X ∧ b ∉ X) z v)
open Classical in
theorem mem_rc {n : ℕ} {G : SimpleGraph (Fin n)} {X : Finset (Fin n)} {z v : Fin n} :
    v ∈ rc G X z ↔ Relation.ReflTransGen (fun a b => G.Adj a b ∧ a ∉ X ∧ b ∉ X) z v := by
  unfold rc
  rw [Finset.mem_filter]
  simp
theorem self_mem_rc {n : ℕ} {G : SimpleGraph (Fin n)} {X : Finset (Fin n)} {z : Fin n} :
    z ∈ rc G X z := mem_rc.2 Relation.ReflTransGen.refl
theorem rc_notMem {n : ℕ} {G : SimpleGraph (Fin n)} {X : Finset (Fin n)} {z v : Fin n}
    (hz : z ∉ X) (hv : v ∈ rc G X z) : v ∉ X := by
  have h := mem_rc.1 hv
  cases h with
  | refl => exact hz
  | tail _ hab => exact hab.2.2
theorem rc_subset {n : ℕ} {G : SimpleGraph (Fin n)} {X : Finset (Fin n)} {z : Fin n}
    {Y : Fin n → Prop} (hz : Y z)
    (hY : ∀ a b, Y a → G.Adj a b → a ∉ X → b ∉ X → Y b) : ∀ v ∈ rc G X z, Y v := by
  intro v hv
  have h := mem_rc.1 hv
  clear hv
  induction h with
  | refl => exact hz
  | tail _ hab ih => exact hY _ _ ih hab.1 hab.2.1 hab.2.2
theorem rc_isComp {n : ℕ} {G : SimpleGraph (Fin n)} {X : Finset (Fin n)} {z : Fin n}
    (hz : z ∉ X) : IsCompOf G X (rc G X z) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro v hv
    exact rc_notMem hz hv
  · have hzL : z ∈ ((rc G X z : Finset (Fin n)) : Set (Fin n)) := Finset.mem_coe.2 self_mem_rc
    have key : ∀ v (hv : v ∈ ((rc G X z : Finset (Fin n)) : Set (Fin n))),
        (G.induce ((rc G X z : Finset (Fin n)) : Set (Fin n))).Reachable ⟨z, hzL⟩ ⟨v, hv⟩ := by
      intro v hv
      have h := mem_rc.1 (Finset.mem_coe.1 hv)
      induction h with
      | refl => exact SimpleGraph.Reachable.refl _
      | tail hza hab ih =>
        rename_i a b
        have ha : a ∈ ((rc G X z : Finset (Fin n)) : Set (Fin n)) :=
          Finset.mem_coe.2 (mem_rc.2 hza)
        exact (ih ha).trans (SimpleGraph.Adj.reachable (by simpa using hab.1))
    rw [SimpleGraph.connected_iff]
    exact ⟨fun u v => (key u.1 u.2).symm.trans (key v.1 v.2), ⟨⟨z, hzL⟩⟩⟩
  · intro u hu v huv
    by_cases hv : v ∈ X
    · exact Or.inr hv
    · exact Or.inl (mem_rc.2 (Relation.ReflTransGen.tail (mem_rc.1 hu) ⟨huv, rc_notMem hz hu, hv⟩))
open Classical in
theorem mem_nbhd {n : ℕ} {G : SimpleGraph (Fin n)} {L : Finset (Fin n)} {v : Fin n} :
    v ∈ nbhd G L ↔ v ∉ L ∧ ∃ u ∈ L, G.Adj u v := by
  unfold nbhd
  rw [Finset.mem_filter]
  simp
theorem comp_sub {n : ℕ} {G : SimpleGraph (Fin n)} {R L₁ L₂ : Finset (Fin n)} (h1 : IsCompOf G R L₁)
    (h2 : IsCompOf G R L₂) {z : Fin n} (hz1 : z ∈ L₁) (hz2 : z ∈ L₂) : L₁ ⊆ L₂ := by
  intro w hw
  obtain ⟨p⟩ := h1.2.1.preconnected ⟨z, hz1⟩ ⟨w, hw⟩
  suffices H : ∀ (x y : ((L₁ : Finset (Fin n)) : Set (Fin n)))
      (_ : (G.induce ((L₁ : Finset (Fin n)) : Set (Fin n))).Walk x y),
      (x : Fin n) ∈ L₂ → (y : Fin n) ∈ L₂ from H _ _ p hz2
  intro x y q
  induction q with
  | nil => exact id
  | cons h q ih =>
    rename_i b c d
    intro hb
    apply ih
    have hc : (c : Fin n) ∈ L₁ := c.2
    rcases h2.2.2 _ hb _ h with h' | h'
    · exact h'
    · exact absurd h' (Finset.disjoint_left.mp h1.1 hc)
theorem comp_eq_rc {n : ℕ} {G : SimpleGraph (Fin n)} {X L : Finset (Fin n)} (hL : IsCompOf G X L)
    {w : Fin n} (hw : w ∈ L) : rc G X w = L := by
  have hwX : w ∉ X := Finset.disjoint_left.1 hL.1 hw
  exact Finset.Subset.antisymm (comp_sub (rc_isComp hwX) hL self_mem_rc hw)
    (comp_sub hL (rc_isComp hwX) hw self_mem_rc)
theorem IsCompOf.nonempty {n : ℕ} {G : SimpleGraph (Fin n)} {X L : Finset (Fin n)}
    (hL : IsCompOf G X L) : L.Nonempty := by
  obtain ⟨⟨v, hv⟩⟩ := hL.2.1.nonempty
  exact ⟨v, hv⟩
theorem iter_stable {n : ℕ} (A : ℕ → Finset (Fin n)) (f : Finset (Fin n) → Finset (Fin n))
    (hstep : ∀ t, A (t + 1) = f (A t)) (hmono : ∀ t, A t ⊆ A (t + 1)) (h0 : (A 0).Nonempty) :
    A n = A (n + 1) := by
  have key : ∀ t, (∃ s ≤ t, A s = A (s + 1)) ∨ t + 1 ≤ (A t).card := by
    intro t
    induction t with
    | zero => exact Or.inr (by simpa using h0.card_pos)
    | succ t ih =>
      rcases ih with h | h
      · obtain ⟨s, hs, h⟩ := h; exact Or.inl ⟨s, by omega, h⟩
      · by_cases he : A t = A (t + 1)
        · exact Or.inl ⟨t, by omega, he⟩
        · right
          have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hmono t, he⟩)
          omega
  rcases key n with ⟨s, hs, h⟩ | h
  · have hall : ∀ m, A (s + m) = A s := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [← Nat.add_assoc, hstep, ih, ← hstep, ← h]
    have h1 := hall (n - s)
    have h2 := hall (n - s + 1)
    rw [Nat.add_sub_cancel' hs] at h1
    rw [← Nat.add_assoc, Nat.add_sub_cancel' hs] at h2
    rw [h1, h2]
  · have := Finset.card_le_univ (A n)
    simp at this
    omega
theorem isRF_reachL (n : ℕ) (adj : ℕ → ℕ → Bool) (avoid : ℕ → Bool) (z : ℕ) :
    IsRF n (reachL n adj avoid z) := by
  unfold reachL
  rcases n with _ | n
  · exact isRF_filter _ _
  · rw [Function.iterate_succ_apply']
    exact isRF_filter _ _
theorem isRF_iter (n : ℕ) (adj : ℕ → ℕ → Bool) (avoid : ℕ → Bool) (z t : ℕ) :
    IsRF n ((clStep n adj avoid)^[t] ((List.range n).filter (fun v => v == z))) := by
  rcases t with _ | t
  · exact isRF_filter _ _
  · rw [Function.iterate_succ_apply']
    exact isRF_filter _ _
theorem toFS_reachL {n : ℕ} {G : SimpleGraph (Fin n)} {X : Finset (Fin n)}
    {adj : ℕ → ℕ → Bool} {avoid : ℕ → Bool}
    (hadj : ∀ u v : Fin n, adj u v = true ↔ G.Adj u v) (hav : ∀ v : Fin n, avoid v = true ↔ v ∈ X)
    (z : Fin n) : toFS n (reachL n adj avoid z) = rc G X z := by
  classical
  set A : ℕ → Finset (Fin n) :=
    fun t => toFS n ((clStep n adj avoid)^[t] ((List.range n).filter (fun v => v == z.val))) with hA
  let f : Finset (Fin n) → Finset (Fin n) := fun B =>
    B ∪ Finset.univ.filter (fun v => v ∉ X ∧ ∃ u ∈ B, u ∉ X ∧ G.Adj u v)
  have hstep : ∀ t, A (t + 1) = f (A t) := by
    intro t
    simp only [hA, f]
    rw [Function.iterate_succ_apply']
    have hlt : ∀ x ∈ (clStep n adj avoid)^[t] ((List.range n).filter (fun v => v == z.val)), x < n :=
      fun x hx => (isRF_iter n adj avoid z t).lt hx
    generalize (clStep n adj avoid)^[t] ((List.range n).filter (fun v => v == z.val)) = S at hlt ⊢
    ext v
    simp only [mem_toFS, clStep, List.mem_filter, List.mem_range, Finset.mem_union,
      Finset.mem_filter, Finset.mem_univ, true_and, v.2, Bool.or_eq_true, Bool.and_eq_true,
      Bool.not_eq_eq_eq_not, Bool.not_true, List.contains_iff_mem, List.any_eq_true]
    have hv := hav v
    constructor
    · rintro (h | ⟨h1, u, hu, h2, h3⟩)
      · exact Or.inl h
      · right
        refine ⟨fun hx => by simp [hv.2 hx] at h1, ⟨u, hlt u hu⟩, hu, fun hx => ?_, (hadj _ _).1 h3⟩
        have := (hav ⟨u, hlt u hu⟩).2 hx
        simp [this] at h2
    · rintro (h | ⟨h1, u, hu, h2, h3⟩)
      · exact Or.inl h
      · refine Or.inr ⟨?_, u.val, hu, ?_, (hadj _ _).2 h3⟩
        · cases h : avoid v
          · rfl
          · exact absurd (hv.1 h) h1
        · cases h : avoid u.val
          · rfl
          · exact absurd ((hav u).1 h) h2
  have hmono : ∀ t, A t ⊆ A (t + 1) := by
    intro t
    rw [hstep]
    exact Finset.subset_union_left
  have h0 : A 0 = {z} := by
    ext v
    simp [hA, mem_toFS, Fin.ext_iff]
  have hstab := iter_stable A f hstep hmono (by rw [h0]; exact Finset.singleton_nonempty z)
  have hA0n : ∀ t, A 0 ⊆ A t := by
    intro t
    induction t with
    | zero => exact le_rfl
    | succ t ih => exact ih.trans (hmono t)
  have hreach : toFS n (reachL n adj avoid z) = A n := rfl
  rw [hreach]
  apply Finset.Subset.antisymm
  ·
    have : ∀ t, A t ⊆ rc G X z := by
      intro t
      induction t with
      | zero => rw [h0]; simpa using self_mem_rc
      | succ t ih =>
        rw [hstep]
        intro v hv
        rcases Finset.mem_union.1 hv with h | h
        · exact ih h
        · obtain ⟨hvX, u, hu, huX, huv⟩ := (Finset.mem_filter.1 h).2
          exact mem_rc.2 (Relation.ReflTransGen.tail (mem_rc.1 (ih hu)) ⟨huv, huX, hvX⟩)
    exact this n
  · intro v hv
    refine rc_subset (Y := fun v => v ∈ A n) (hA0n n (by rw [h0]; simp)) ?_ v hv
    intro a b ha hab haX hbX
    rw [hstab, hstep]
    exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hbX, a, ha, haX, hab⟩)
end HypRecov.ALG.M

end
section
open HypRecov
namespace HypRecov.ALG.M
theorem toPF_eq {n : ℕ} {P : List ℕ} (hP : WFPart n P) (u : Fin n) :
    toPF n P u = ⟨lab P u, hP.2 u u.2⟩ := by
  unfold toPF
  rw [dif_pos (hP.2 u u.2)]
theorem toPF_eq_iff {n : ℕ} {P : List ℕ} (hP : WFPart n P) (u v : Fin n) :
    toPF n P u = toPF n P v ↔ lab P u = lab P v := by
  rw [toPF_eq hP, toPF_eq hP, Fin.mk.injEq]
theorem gAdj_iff {F : Type} [Field F] [DecidableEq F] {n r k : ℕ} {E : Finset (Finset (Fin n))}
    {I : Iface F} (hG : Good n r k E I) {D : List (List ℕ)} (hD : Genuine n k E D) {P : List ℕ}
    (hP : WFPart n P) (hco : Coarsens (toPF n I.P0) (toPF n P)) (u v : Fin n) :
    gAdj I P D u v = true ↔ (blockGraph (E \ toFam n D) (toPF n P)).Adj u v := by
  have huv : (u.val != v.val) = true ↔ u ≠ v := by
    rw [bne_iff_ne, ne_eq, ne_eq, Fin.val_inj]
  unfold gAdj
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, huv]
  show _ ↔ u ≠ v ∧ (toPF n P u = toPF n P v ∨ 1 ≤ codeg (E \ toFam n D) u v)
  rw [toPF_eq_iff hP]
  by_cases h0 : toPF n I.P0 u = toPF n I.P0 v
  · have h1 := (toPF_eq_iff hP u v).1 (hco u v h0)
    simp [h1]
  · rw [hG.cnt_eq D hD u v h0]
theorem mem_toFam {n : ℕ} {L : List (List ℕ)} {e : Finset (Fin n)} :
    e ∈ toFam n L ↔ ∃ l ∈ L, toFS n l = e := by
  simp [toFam]
theorem lAdj_iff {n : ℕ} (L : List (List ℕ)) (u v : Fin n) :
    lAdj L u v = true ↔ (twoSection (toFam n L)).Adj u v := by
  have huv : (u.val != v.val) = true ↔ u ≠ v := by
    rw [bne_iff_ne, ne_eq, ne_eq, Fin.val_inj]
  unfold lAdj
  simp only [Bool.and_eq_true, huv, List.any_eq_true, List.contains_iff_mem]
  show _ ↔ u ≠ v ∧ ∃ e ∈ toFam n L, u ∈ e ∧ v ∈ e
  constructor
  · rintro ⟨h, l, hl, hu, hv⟩
    exact ⟨h, toFS n l, mem_toFam.2 ⟨l, hl, rfl⟩, mem_toFS.2 hu, mem_toFS.2 hv⟩
  · rintro ⟨h, e, he, hu, hv⟩
    obtain ⟨l, hl, rfl⟩ := mem_toFam.1 he
    exact ⟨h, l, hl, mem_toFS.1 hu, mem_toFS.1 hv⟩
theorem mem_reachL_layer {n : ℕ} (L : List (List ℕ)) (u v : Fin n) :
    v.val ∈ reachL n (lAdj L) (fun _ => false) u ↔ (twoSection (toFam n L)).Reachable u v := by
  have h := toFS_reachL (G := twoSection (toFam n L)) (X := ∅) (adj := lAdj L)
    (avoid := fun _ => false) (lAdj_iff L) (by simp) u
  rw [← mem_toFS, h, mem_rc, SimpleGraph.reachable_iff_reflTransGen]
  simp
theorem meets2_iff {n : ℕ} (L : List (List ℕ)) {e : List ℕ} (he : ∀ x ∈ e, x < n) :
    meets2 n L e = true ↔
      ∃ u ∈ toFS n e, ∃ v ∈ toFS n e, ¬ (twoSection (toFam n L)).Reachable u v := by
  unfold meets2
  simp only [List.any_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, Bool.eq_false_iff, ne_eq,
    List.contains_iff_mem]
  constructor
  · rintro ⟨u, hu, v, hv, h⟩
    refine ⟨⟨u, he u hu⟩, mem_toFS.2 hu, ⟨v, he v hv⟩, mem_toFS.2 hv, ?_⟩
    rw [← mem_reachL_layer]
    exact h
  · rintro ⟨u, hu, v, hv, h⟩
    refine ⟨u, mem_toFS.1 hu, v, mem_toFS.1 hv, ?_⟩
    rw [← mem_reachL_layer] at h
    exact h
theorem lab_map {P : List ℕ} {f : ℕ → ℕ} {v : ℕ} (hv : v < P.length) :
    lab (P.map f) v = f (lab P v) := by
  unfold lab
  rw [List.getD_eq_getElem _ _ (by simpa using hv), List.getD_eq_getElem _ _ hv, List.getElem_map]
theorem lab_mergeL {P X : List ℕ} {v : ℕ} (hv : v < P.length) :
    lab (mergeL P X) v =
      (if X.any (fun a => lab P a == lab P v) then lab P (X.headD 0) else lab P v) := by
  unfold mergeL
  rw [lab_map hv]
theorem headD_mem {X : List ℕ} (hX : X ≠ []) : X.headD 0 ∈ X := by
  cases X with
  | nil => exact absurd rfl hX
  | cons a l => simp
theorem wf_mergeL {n : ℕ} {P X : List ℕ} (hP : WFPart n P) (hX : X ≠ []) (hXn : ∀ x ∈ X, x < n) :
    WFPart n (mergeL P X) := by
  refine ⟨by simp [mergeL, hP.1], fun v hv => ?_⟩
  rw [lab_mergeL (by rw [hP.1]; exact hv)]
  split_ifs
  · exact hP.2 _ (hXn _ (headD_mem hX))
  · exact hP.2 v hv
theorem hit_iff {n : ℕ} {P X : List ℕ} (hP : WFPart n P) (hXn : ∀ x ∈ X, x < n) (u : Fin n) :
    X.any (fun a => lab P a == lab P u) = true ↔ ∃ a ∈ toFS n X, toPF n P a = toPF n P u := by
  simp only [List.any_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨a, ha, h⟩
    exact ⟨⟨a, hXn a ha⟩, mem_toFS.2 ha, (toPF_eq_iff hP _ _).2 h⟩
  · rintro ⟨a, ha, h⟩
    exact ⟨a, mem_toFS.1 ha, (toPF_eq_iff hP _ _).1 h⟩
theorem isMergeOf_mergeL {n : ℕ} {P X : List ℕ} (hP : WFPart n P) (hX : X ≠ [])
    (hXn : ∀ x ∈ X, x < n) :
    IsMergeOf (toPF n P) (toFS n X) (toPF n (mergeL P X)) := by
  have hP' := wf_mergeL hP hX hXn
  have hm : X.any (fun a => lab P a == lab P (X.headD 0)) = true :=
    List.any_eq_true.2 ⟨_, headD_mem hX, beq_self_eq_true _⟩
  intro u v
  rw [toPF_eq_iff hP', toPF_eq_iff hP, lab_mergeL (by rw [hP.1]; exact u.2),
    lab_mergeL (by rw [hP.1]; exact v.2), ← hit_iff hP hXn u, ← hit_iff hP hXn v]
  by_cases hu : X.any (fun a => lab P a == lab P u) = true <;>
    by_cases hv : X.any (fun a => lab P a == lab P v) = true
  · rw [if_pos hu, if_pos hv]; simp [hu, hv]
  · rw [if_pos hu, if_neg hv]
    constructor
    · intro h; rw [h] at hm; exact absurd hm hv
    · rintro (h | ⟨_, h⟩)
      · rw [h] at hu; exact absurd hu hv
      · exact absurd h hv
  · rw [if_neg hu, if_pos hv]
    constructor
    · intro h; rw [← h] at hm; exact absurd hm hu
    · rintro (h | ⟨h, _⟩)
      · rw [h] at hu; exact absurd hv hu
      · exact absurd h hu
  · rw [if_neg hu, if_neg hv]
    simp [hu]
theorem spansL_iff {n : ℕ} {P X : List ℕ} (hP : WFPart n P) (hXn : ∀ x ∈ X, x < n) :
    spansL P X = true ↔ Spans (toPF n P) (toFS n X) := by
  unfold spansL Spans
  simp only [List.any_eq_true, bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨a, ha, b, hb, h⟩
    exact ⟨⟨a, hXn a ha⟩, mem_toFS.2 ha, ⟨b, hXn b hb⟩, mem_toFS.2 hb,
      fun h' => h ((toPF_eq_iff hP _ _).1 h')⟩
  · rintro ⟨a, ha, b, hb, h⟩
    exact ⟨a, mem_toFS.1 ha, b, mem_toFS.1 hb, fun h' => h ((toPF_eq_iff hP _ _).2 h')⟩
theorem numBlocks_mergeL {n : ℕ} {P X : List ℕ} (hP : WFPart n P) (hX : X ≠ [])
    (hXn : ∀ x ∈ X, x < n) (hsp : spansL P X = true) :
    numBlocks (toPF n (mergeL P X)) < numBlocks (toPF n P) := by
  classical
  have hP' := wf_mergeL hP hX hXn
  set m := lab P (X.headD 0) with hmdef
  have hmn : m < n := hP.2 _ (hXn _ (headD_mem hX))
  let g : Fin n → Fin n := fun c => if X.any (fun a => lab P a == c.val) then ⟨m, hmn⟩ else c
  have hg : ∀ u, toPF n (mergeL P X) u = g (toPF n P u) := by
    intro u
    rw [toPF_eq hP', toPF_eq hP]
    apply Fin.ext
    simp only [g]
    rw [lab_mergeL (by rw [hP.1]; exact u.2)]
    split_ifs <;> rfl
  unfold numBlocks
  have himg : Finset.univ.image (toPF n (mergeL P X)) =
      (Finset.univ.image (toPF n P)).image g := by
    rw [Finset.image_image]
    congr 1
    funext u
    exact hg u
  rw [himg]
  apply lt_of_le_of_ne Finset.card_image_le
  rw [Ne, Finset.card_image_iff]
  intro hinj
  obtain ⟨a, ha, b, hb, hab⟩ := (spansL_iff hP hXn).1 hsp
  apply hab
  apply hinj (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ a)))
    (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ b)))
  have h1 := (hit_iff hP hXn a).2 ⟨a, ha, rfl⟩
  have h2 := (hit_iff hP hXn b).2 ⟨b, hb, rfl⟩
  simp only [g, toPF_eq hP] at h1 h2 ⊢
  rw [if_pos h1, if_pos h2]
end HypRecov.ALG.M

end
section
open HypRecov
namespace HypRecov.ALG.M
variable {n : ℕ} {G : SimpleGraph (Fin n)} {adj : ℕ → ℕ → Bool}
theorem toFS_nbhdL (hadj : ∀ u v : Fin n, adj u v = true ↔ G.Adj u v) {L : List ℕ}
    (hL : ∀ x ∈ L, x < n) : toFS n (nbhdL n adj L) = nbhd G (toFS n L) := by
  ext v
  rw [mem_toFS, mem_nbhd]
  unfold nbhdL
  simp only [List.mem_filter, List.mem_range, v.2, true_and, Bool.and_eq_true, Bool.not_eq_eq_eq_not,
    Bool.not_true, Bool.eq_false_iff, ne_eq, List.contains_iff_mem, List.any_eq_true, mem_toFS]
  constructor
  · rintro ⟨h1, u, hu, h2⟩
    exact ⟨h1, ⟨u, hL u hu⟩, hu, (hadj _ _).1 h2⟩
  · rintro ⟨h1, u, hu, h2⟩
    exact ⟨h1, u, hu, (hadj _ _).2 h2⟩
theorem cliqueL_iff (hadj : ∀ u v : Fin n, adj u v = true ↔ G.Adj u v) {R : List ℕ}
    (hR : ∀ x ∈ R, x < n) : cliqueL adj R = true ↔ G.IsClique (toFS n R : Set (Fin n)) := by
  unfold cliqueL
  simp only [List.all_eq_true, Bool.or_eq_true, beq_iff_eq]
  constructor
  · intro h a ha b hb hab
    rcases h a (mem_toFS.1 ha) b (mem_toFS.1 hb) with h' | h'
    · exact absurd (Fin.ext h') hab
    · exact (hadj _ _).1 h'
  · intro h a ha b hb
    by_cases hab : a = b
    · exact Or.inl hab
    · right
      have hA : (⟨a, hR a ha⟩ : Fin n) ∈ (toFS n R : Set (Fin n)) := Finset.mem_coe.2 (mem_toFS.2 ha)
      have hB : (⟨b, hR b hb⟩ : Fin n) ∈ (toFS n R : Set (Fin n)) := Finset.mem_coe.2 (mem_toFS.2 hb)
      have := h hA hB (fun h' => hab (congrArg Fin.val h'))
      exact (hadj _ _).2 this
theorem contains_iff_toFS {R : List ℕ} (v : Fin n) : R.contains v = true ↔ v ∈ toFS n R := by
  rw [List.contains_iff_mem, mem_toFS]
theorem fullTwo_iff (hadj : ∀ u v : Fin n, adj u v = true ↔ G.Adj u v) {R : List ℕ}
    (hR : IsRF n R) : fullTwo n adj R = true ↔
      ∃ L₁ L₂ : Finset (Fin n), L₁ ≠ L₂ ∧ IsCompOf G (toFS n R) L₁ ∧ IsCompOf G (toFS n R) L₂ ∧
        nbhd G L₁ = toFS n R ∧ nbhd G L₂ = toFS n R := by
  have hcomp : ∀ s : Fin n, toFS n (reachL n adj R.contains s) = rc G (toFS n R) s :=
    fun s => toFS_reachL hadj contains_iff_toFS s
  have hfull : ∀ s : Fin n, nbhdL n adj (reachL n adj R.contains s) = R ↔
      nbhd G (rc G (toFS n R) s) = toFS n R := by
    intro s
    rw [← hcomp, ← toFS_nbhdL hadj (fun x hx => (isRF_reachL _ _ _ _).lt hx)]
    exact ⟨fun h => by rw [h], fun h => eq_of_toFS (isRF_filter _ _) hR h⟩
  have hmem : ∀ s, s ∈ (List.range n).filter
      (fun s => !R.contains s && nbhdL n adj (reachL n adj R.contains s) == R) ↔
      ∃ hs : s < n, (⟨s, hs⟩ : Fin n) ∉ toFS n R ∧
        nbhd G (rc G (toFS n R) ⟨s, hs⟩) = toFS n R := by
    intro s
    simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, Bool.not_eq_eq_eq_not,
      Bool.not_true, Bool.eq_false_iff, ne_eq, beq_iff_eq]
    constructor
    · rintro ⟨hs, h1, h2⟩
      exact ⟨hs, fun h => h1 ((contains_iff_toFS ⟨s, hs⟩).2 h), (hfull ⟨s, hs⟩).1 h2⟩
    · rintro ⟨hs, h1, h2⟩
      exact ⟨hs, fun h => h1 ((contains_iff_toFS ⟨s, hs⟩).1 h), (hfull ⟨s, hs⟩).2 h2⟩
  unfold fullTwo
  simp only [List.any_eq_true, bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨s1, hs1, s2, hs2, hne⟩
    obtain ⟨h1, hX1, hn1⟩ := (hmem s1).1 hs1
    obtain ⟨h2, hX2, hn2⟩ := (hmem s2).1 hs2
    refine ⟨rc G (toFS n R) ⟨s1, h1⟩, rc G (toFS n R) ⟨s2, h2⟩, ?_, rc_isComp hX1, rc_isComp hX2,
      hn1, hn2⟩
    intro heq
    apply hne
    apply eq_of_toFS (isRF_reachL _ _ _ _) (isRF_reachL _ _ _ _)
    rw [hcomp ⟨s1, h1⟩, hcomp ⟨s2, h2⟩] at *
    exact heq
  · rintro ⟨L₁, L₂, hne, hc1, hc2, hn1, hn2⟩
    obtain ⟨s1, hs1⟩ := IsCompOf.nonempty hc1
    obtain ⟨s2, hs2⟩ := IsCompOf.nonempty hc2
    have e1 := comp_eq_rc hc1 hs1
    have e2 := comp_eq_rc hc2 hs2
    refine ⟨s1, (hmem s1).2 ⟨s1.2, Finset.disjoint_left.1 hc1.1 hs1, by rw [e1]; exact hn1⟩,
      s2, (hmem s2).2 ⟨s2.2, Finset.disjoint_left.1 hc2.1 hs2, by rw [e2]; exact hn2⟩, ?_⟩
    intro heq
    apply hne
    have := congrArg (toFS n) heq
    rw [hcomp s1, hcomp s2, e1, e2] at this
    exact this
theorem sepOK_iff (hadj : ∀ u v : Fin n, adj u v = true ↔ G.Adj u v) {r : ℕ} {P R : List ℕ}
    (hP : WFPart n P) (hR : IsRF n R) :
    sepOK n r adj P R = true ↔ (toFS n R).Nonempty ∧ (toFS n R).card < r ∧
      IsMinCliqueSep G (toFS n R) ∧ Spans (toPF n P) (toFS n R) := by
  unfold sepOK
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  rw [cliqueL_iff hadj (fun x hx => hR.lt hx), fullTwo_iff hadj hR, spansL_iff hP (fun x hx => hR.lt hx),
    ← Finset.card_pos, card_toFS hR]
  unfold IsMinCliqueSep
  tauto
theorem isRF_of_sepCand {x s : ℕ} {R : List ℕ} (h : sepCand n adj x s = some R) : IsRF n R := by
  unfold sepCand at h
  split_ifs at h
  cases h
  exact isRF_filter _ _
theorem sepCand_complete (hadj : ∀ u v : Fin n, adj u v = true ↔ G.Adj u v) (x : Fin n)
    {L : Finset (Fin n)} (hL : IsCompOf G (insert x (nbhd G {x})) L) :
    ∃ s : Fin n, ∃ R, sepCand n adj x s = some R ∧ toFS n R = nbhd G L := by
  have hav : ∀ v : Fin n, (v.val == x.val || adj x v) = true ↔ v ∈ insert x (nbhd G {x}) := by
    intro v
    rw [Finset.mem_insert, mem_nbhd, Bool.or_eq_true, beq_iff_eq, hadj]
    constructor
    · rintro (h | h)
      · exact Or.inl (Fin.ext h)
      · right
        exact ⟨fun h' => G.loopless.irrefl x (by rw [Finset.mem_singleton] at h'; rw [h'] at h; exact h),
          x, Finset.mem_singleton_self x, h⟩
    · rintro (h | ⟨_, u, hu, h⟩)
      · exact Or.inl (congrArg Fin.val h)
      · rw [Finset.mem_singleton] at hu; subst hu; exact Or.inr h
  obtain ⟨s, hs⟩ := IsCompOf.nonempty hL
  have hsX : s ∉ insert x (nbhd G {x}) := Finset.disjoint_left.1 hL.1 hs
  refine ⟨s, nbhdL n adj (reachL n adj (fun v => v == x.val || adj x v) s), ?_, ?_⟩
  · unfold sepCand
    rw [if_neg (fun h => hsX ((hav s).1 h))]
  · rw [toFS_nbhdL hadj (fun y hy => (isRF_reachL _ _ _ _).lt hy), toFS_reachL hadj hav s,
      comp_eq_rc hL hs]
theorem hsat_of_sepScan (hadj : ∀ u v : Fin n, adj u v = true ↔ G.Adj u v) {r : ℕ} {P : List ℕ}
    (hP : WFPart n P) (hnone : sepScan n r adj P = none) :
    ∀ (x : Fin n) (L : Finset (Fin n)), IsCompOf G (insert x (nbhd G {x})) L →
      (nbhd G L).Nonempty → (nbhd G L).card < r → IsMinCliqueSep G (nbhd G L) →
      ∃ b : Fin n, ∀ v ∈ nbhd G L, toPF n P v = b := by
  intro x L hL hne hcard hmin
  obtain ⟨s, R, hRc, hR⟩ := sepCand_complete hadj x hL
  have hok : sepOK n r adj P R = false := by
    unfold sepScan at hnone
    rw [List.findSome?_eq_none_iff] at hnone
    have h1 := hnone x (List.mem_range.2 x.2)
    rw [List.findSome?_eq_none_iff] at h1
    have h2 := h1 s (List.mem_range.2 s.2)
    rw [hRc, Option.bind_some] at h2
    cases h : sepOK n r adj P R
    · rfl
    · rw [h, if_pos rfl] at h2; cases h2
  have hRF := isRF_of_sepCand hRc
  have hns : ¬ Spans (toPF n P) (nbhd G L) := by
    intro hsp
    have := (sepOK_iff hadj hP hRF).2 (by rw [hR]; exact ⟨hne, hcard, hmin, hsp⟩)
    rw [hok] at this
    exact absurd this (by simp)
  obtain ⟨v0, hv0⟩ := hne
  refine ⟨toPF n P v0, fun v hv => ?_⟩
  by_contra hc
  exact hns ⟨v, hv, v0, hv0, hc⟩
theorem sepScan_some {r : ℕ} {P R : List ℕ} (h : sepScan n r adj P = some R) :
    IsRF n R ∧ sepOK n r adj P R = true := by
  unfold sepScan at h
  obtain ⟨x, _, h1⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨s, _, h2⟩ := List.exists_of_findSome?_eq_some h1
  cases hc : sepCand n adj x s with
  | none => rw [hc] at h2; cases h2
  | some R' =>
    rw [hc, Option.bind_some] at h2
    split_ifs at h2 with hok
    cases h2
    exact ⟨isRF_of_sepCand hc, hok⟩
theorem qCand_complete (hadj : ∀ u v : Fin n, adj u v = true ↔ G.Adj u v) {P : List ℕ}
    (hP : WFPart n P) (u : Fin n) {C : Finset (Fin n)}
    (hC : IsCompOf G (Finset.univ.filter (fun v => toPF n P v = toPF n P u)) C) :
    ∃ w : Fin n, ∃ L, qCand n adj P u w = some L ∧ toFS n L = C := by
  have hav : ∀ v : Fin n, (lab P v == lab P u) = true ↔
      v ∈ Finset.univ.filter (fun v => toPF n P v = toPF n P u) := by
    intro v
    rw [beq_iff_eq, Finset.mem_filter, toPF_eq_iff hP]
    simp
  obtain ⟨w, hw⟩ := IsCompOf.nonempty hC
  have hwX := Finset.disjoint_left.1 hC.1 hw
  refine ⟨w, reachL n adj (fun v => lab P v == lab P u) w, ?_, ?_⟩
  · unfold qCand
    rw [if_pos]
    rw [bne_iff_ne, ne_eq]
    intro h
    exact hwX ((hav w).1 (by rw [h]; exact beq_self_eq_true _))
  · rw [toFS_reachL hadj hav w, comp_eq_rc hC hw]
theorem length_qList (P : List ℕ) : (qList n adj P).length ≤ n * n := by
  unfold qList
  rw [List.length_flatMap]
  have : ∀ u ∈ List.range n, ((List.range n).filterMap (qCand n adj P u)).length ≤ n := by
    intro u _
    exact (List.length_filterMap_le _ _).trans (by simp)
  refine (List.sum_le_card_nsmul _ n ?_).trans (by simp)
  intro x hx
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hx
  exact this u hu
theorem findSome?_flatMap {α β γ : Type} (l : List α) (g : α → List β) (f : β → Option γ) :
    (l.flatMap g).findSome? f = l.findSome? (fun a => (g a).findSome? f) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, List.findSome?_append, ih, List.findSome?_cons]
    cases (g a).findSome? f <;> rfl
theorem findSome?_filterMap {α β γ : Type} (l : List α) (g : α → Option β) (f : β → Option γ) :
    (l.filterMap g).findSome? f = l.findSome? (fun a => (g a).bind f) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.filterMap_cons, List.findSome?_cons]
    cases g a with
    | none => simp [ih]
    | some b =>
      simp only [Option.bind_some, List.findSome?_cons, ih]
theorem scanQ_eq (orc : List (List ℕ) → List ℕ → Option (List (List ℕ))) (D : List (List ℕ))
    (r : ℕ) (P : List ℕ) :
    scanQ orc D n r adj P = (qList n adj P).findSome? (fun C => ansOK n r P (orc D C)) := by
  unfold scanQ qList
  rw [findSome?_flatMap]
  congr 1
  funext u
  rw [findSome?_filterMap]
theorem mem_qList {P : List ℕ} {C : List ℕ} :
    C ∈ qList n adj P ↔ ∃ u < n, ∃ w < n, qCand n adj P u w = some C := by
  unfold qList
  simp [List.mem_flatMap, List.mem_filterMap]
end HypRecov.ALG.M

end
section
open HypRecov
namespace HypRecov.ALG.M
set_option linter.unusedSectionVars false
noncomputable def toState (n k : ℕ) (s : St) (acc mrg : ℕ) : ProcState n k :=
  ⟨toFam n s.D, toPF n s.P, fun i => toFam n (layerOf s.Lp i.val), acc, mrg⟩
variable {F : Type} [Field F] [DecidableEq F] {n r k : ℕ} {E : Finset (Finset (Fin n))}
  {I : Iface F}
structure Inv (n k : ℕ) (E : Finset (Finset (Fin n))) (I : Iface F) (s : St) (acc mrg : ℕ) :
    Prop where
  reach : Relation.ReflTransGen (ProcStep E k) (initState (toPF n I.P0)) (toState n k s acc mrg)
  wf : WFPart n s.P
  canonD : ∀ e ∈ s.D, toFS n e ∈ E ∧ IsRF n e
  nodup : s.D.Nodup
  idx : ∀ p ∈ s.Lp, p.1 < k
theorem inv_init (hG : Good n r k E I) : Inv n k E I ⟨I.P0, []⟩ 0 0 := by
  refine ⟨?_, hG.wf, by simp [St.D], by simp [St.D], by simp⟩
  have : toState n k ⟨I.P0, []⟩ 0 0 = initState (toPF n I.P0) := by
    simp [toState, initState, St.D, toFam, layerOf]
  rw [this]
theorem card_toFam {D : List (List ℕ)} (hD : ∀ e ∈ D, IsRF n e) (hnd : D.Nodup) :
    (toFam n D).card = D.length := by
  unfold toFam
  rw [List.toFinset_card_of_nodup, List.length_map]
  exact hnd.map_on (fun x hx y hy h => eq_of_toFS (hD x hx) (hD y hy) h)
theorem inv_t53 (hr : 2 ≤ r) (hk : 3 ≤ k) (hE : ∀ e ∈ E, e.card = r) (hG : Good n r k E I)
    {s : St} {acc mrg : ℕ} (h : Inv n k E I s acc mrg) :
    Safe E k (toPF n s.P) ∧ Coarsens (toPF n I.P0) (toPF n s.P) ∧ toFam n s.D ⊆ E ∧
      acc = s.D.length ∧ acc ≤ k * (n - 1) ∧ mrg ≤ n - 1 := by
  obtain ⟨h1, h2, h3, _, h5, h6, h7⟩ := (theorem_5_3 E r k hr hk hE _ hG.safe).1 _ h.reach
  refine ⟨h1, h2, h3, ?_, h6, h7⟩
  change acc = (toFam n s.D).card at h5
  rw [h5]
  exact card_toFam (fun e he => (h.canonD e he).2) h.nodup
theorem inv_genuine (hr : 2 ≤ r) (hk : 3 ≤ k) (hE : ∀ e ∈ E, e.card = r) (hG : Good n r k E I)
    {s : St} {acc mrg : ℕ} (h : Inv n k E I s acc mrg) : Genuine n k E s.D := by
  obtain ⟨_, _, _, h4, h5, _⟩ := inv_t53 hr hk hE hG h
  refine ⟨fun e he => ⟨(h.canonD e he).1, isRF_iff_canon.1 (h.canonD e he).2⟩, h.nodup, ?_⟩
  omega
theorem coarsens_of_merge {P P' : Fin n → Fin n} {X : Finset (Fin n)} (h : IsMergeOf P X P') :
    Coarsens P P' := fun u v huv => (h u v).2 (Or.inl huv)
theorem toFam_append (D : List (List ℕ)) (e : List ℕ) :
    toFam n (D ++ [e]) = insert (toFS n e) (toFam n D) := by
  ext x
  simp [toFam]
theorem layerOf_append (Lp : List (ℕ × List ℕ)) (i j : ℕ) (e : List ℕ) :
    layerOf (Lp ++ [(i, e)]) j = layerOf Lp j ++ (if j = i then [e] else []) := by
  unfold layerOf
  rw [List.filter_append, List.map_append]
  by_cases h : j = i
  · subst h; simp
  · simp [h, Ne.symm h]
theorem inv_processEdge {s : St} {acc mrg : ℕ} (h : Inv n k E I s acc mrg) {e : List ℕ}
    (he : toFS n e ∈ E \ toFam n s.D) (heRF : IsRF n e) (hsp : Spans (toPF n s.P) (toFS n e)) :
    ∃ acc' mrg', Inv n k E I (processEdge n k s e) acc' mrg' ∧ acc + mrg < acc' + mrg' := by
  have hen : ∀ x ∈ e, x < n := fun x hx => heRF.lt hx
  have hene : e ≠ [] := by
    rintro rfl
    obtain ⟨u, hu, _⟩ := hsp
    simp [mem_toFS] at hu
  obtain ⟨heE, heD⟩ := Finset.mem_sdiff.1 he
  unfold processEdge
  cases hfl : firstLayer n k s.Lp e with
  | some i =>
    unfold firstLayer at hfl
    rw [List.find?_range_eq_some] at hfl
    obtain ⟨hm, hi, hprev⟩ := hfl
    have hik : i < k := List.mem_range.1 hi
    refine ⟨acc + 1, mrg, ⟨?_, h.wf, ?_, ?_, ?_⟩, by omega⟩
    · refine Relation.ReflTransGen.tail h.reach ?_
      have hstep := ProcStep.accept (toState n k s acc mrg) (toFS n e) ⟨i, hik⟩ heE heD hsp
        ((meets2_iff _ hen).1 hm) (by
          intro j hj u hu v hv
          by_contra hc
          have := hprev j hj
          rw [(meets2_iff _ hen).2 ⟨u, hu, v, hv, hc⟩] at this
          exact absurd this (by simp))
      convert hstep using 1
      simp only [toState, St.D, List.map_append, List.map_cons, List.map_nil]
      congr 1
      · exact toFam_append _ _
      · funext j
        rw [layerOf_append]
        by_cases hj : j.val = i
        · have : j = ⟨i, hik⟩ := Fin.ext hj
          subst this
          simp [toFam_append]
        · have : j ≠ ⟨i, hik⟩ := fun h' => hj (by rw [h'])
          rw [Function.update_of_ne this, if_neg hj, List.append_nil]
    · intro x hx
      simp only [St.D, List.map_append, List.map_cons, List.map_nil, List.mem_append,
        List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact h.canonD x hx
      · exact ⟨heE, heRF⟩
    · show ((s.Lp ++ [(i, e)]).map Prod.snd).Nodup
      rw [List.map_append]
      show (s.D ++ [e]).Nodup
      rw [List.nodup_append]
      refine ⟨h.nodup, List.nodup_singleton _, ?_⟩
      intro a ha b hb
      rw [List.mem_singleton] at hb
      subst hb
      intro hab
      subst hab
      exact heD (by simp [toFam]; exact ⟨a, ha, rfl⟩)
    · intro p hp
      rcases List.mem_append.1 hp with hp | hp
      · exact h.idx p hp
      · rw [List.mem_singleton] at hp; subst hp; exact hik
  | none =>
    unfold firstLayer at hfl
    rw [List.find?_range_eq_none] at hfl
    refine ⟨acc, mrg + 1, ⟨?_, wf_mergeL h.wf hene hen, h.canonD, h.nodup, h.idx⟩, by omega⟩
    refine Relation.ReflTransGen.tail h.reach ?_
    exact ProcStep.reject (toState n k s acc mrg) (toFS n e) (toPF n (mergeL s.P e)) heE heD hsp
      (by
        intro j u hu v hv
        by_contra hc
        have := hfl j.val j.2
        rw [(meets2_iff _ hen).2 ⟨u, hu, v, hv, hc⟩] at this
        exact absurd this (by simp))
      (isMergeOf_mergeL h.wf hene hen)
theorem inv_sepMerge (hG : Good n r k E I) (hr : 2 ≤ r) (hk : 3 ≤ k)
    (hE : ∀ e ∈ E, e.card = r)
    {s : St} {acc mrg : ℕ} (h : Inv n k E I s acc mrg) {R : List ℕ} (hR : IsRF n R)
    (hok : sepOK n r (gAdj I s.P s.D) s.P R = true)
    (hterm : CompletionTerminal r (E \ toFam n s.D) (toPF n I.P0) (toPF n s.P) (Mpow k)) :
    ∃ mrg', Inv n k E I ⟨mergeL s.P R, s.Lp⟩ acc mrg' ∧ mrg < mrg' := by
  obtain ⟨hP, hco, hD, _, _, _⟩ := inv_t53 hr hk hE hG h
  have hgen := inv_genuine hr hk hE hG h
  have hadj := gAdj_iff hG hgen h.wf hco
  obtain ⟨hne, hcard, hmin, hsp⟩ := (sepOK_iff hadj h.wf hR).1 hok
  have hRn : ∀ x ∈ R, x < n := fun x hx => hR.lt hx
  have hRne : R ≠ [] := by
    rintro rfl
    obtain ⟨v, hv⟩ := hne
    simp [mem_toFS] at hv
  have hmerge := isMergeOf_mergeL h.wf hRne hRn
  have hsafe := (theorem_6_2 E (toFam n s.D) r k hr hk hE hD (toPF n I.P0) (toPF n s.P) hco hP hterm
    (toFS n R) hne hcard hmin).2 _ hmerge
  have hlt := numBlocks_mergeL h.wf hRne hRn ((spansL_iff h.wf hRn).2 hsp)
  refine ⟨mrg + 1, ⟨?_, wf_mergeL h.wf hRne hRn, h.canonD, h.nodup, h.idx⟩, by omega⟩
  refine Relation.ReflTransGen.tail h.reach ?_
  have hstep := ProcStep.merge (E := E) (toState n k s acc mrg) (toPF n (mergeL s.P R))
    (coarsens_of_merge hmerge) hsafe
  have hlt' : numBlocks (toPF n (mergeL s.P R)) < numBlocks (toState n k s acc mrg).P := hlt
  rw [if_pos hlt'] at hstep
  exact hstep
end HypRecov.ALG.M

end
section
open HypRecov
namespace HypRecov.ALG.M
set_option linter.unusedSectionVars false
def C1Spec {F : Type} [Field F] [DecidableEq F] (cs : List ℕ → List (List ℕ) → Option (List ℕ))
    (n r k : ℕ) (E : Finset (Finset (Fin n))) (I : Iface F) : Prop :=
  ∀ (P : List ℕ) (D : List (List ℕ)) (e : List ℕ), WFPart n P → Coarsens (toPF n I.P0) (toPF n P) →
    Safe E k (toPF n P) → Genuine n k E D → cs P D = some e →
    toFS n e ∈ E \ toFam n D ∧ e = canon (toFS n e) ∧ Spans (toPF n P) (toFS n e)
def C2Spec {F : Type} [Field F] [DecidableEq F] (cs : List ℕ → List (List ℕ) → Option (List ℕ))
    (n r k : ℕ) (E : Finset (Finset (Fin n))) (I : Iface F) : Prop :=
  ∀ (P : List ℕ) (D : List (List ℕ)), WFPart n P → Coarsens (toPF n I.P0) (toPF n P) →
    Safe E k (toPF n P) → Genuine n k E D →
    (∃ e, Qualifies r (E \ toFam n D) (toPF n I.P0) (toPF n P) (Mpow k) e) → cs P D ≠ none
variable {F : Type} [Field F] [DecidableEq F] {n r k : ℕ} {E : Finset (Finset (Fin n))}
  {I : Iface F} {cs : List ℕ → List (List ℕ) → Option (List ℕ)}
theorem ansOK_cons (P e : List ℕ) (rest : List (List ℕ)) :
    ansOK n r P (some (e :: rest)) =
      if (e.length == r && isCanonL n e && spansL P e) = true then some e else none := rfl
theorem ansOK_some {P : List ℕ} {o : Option (List (List ℕ))} {e : List ℕ}
    (h : ansOK n r P o = some e) :
    ∃ rest, o = some (e :: rest) ∧ e.length = r ∧ IsRF n e ∧ spansL P e = true := by
  match o, h with
  | some (e' :: rest), h =>
    rw [ansOK_cons] at h
    split_ifs at h with hc
    cases h
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    exact ⟨rest, rfl, hc.1.1, isCanonL_iff.1 hc.1.2, hc.2⟩
theorem idealOrc_some {K : ℕ} {D : List (List ℕ)} {S e : List ℕ} {rest : List (List ℕ)}
    (h : idealOrc n K E D S = some (e :: rest)) :
    ∃ e' ∈ bdry (E \ toFam n D) (toFS n S), e = canon e' := by
  unfold idealOrc at h
  split_ifs at h
  have hm : e ∈ ((bdry (E \ toFam n D) (toFS n S)).image canon).sort (· ≤ ·) := by
    rw [Option.some_inj] at h
    rw [h]; exact List.mem_cons_self
  rw [Finset.mem_sort, Finset.mem_image] at hm
  obtain ⟨e', he', rfl⟩ := hm
  exact ⟨e', he', rfl⟩
theorem idealOrc_cons {K : ℕ} {D : List (List ℕ)} {S : List ℕ}
    (hK : (bdry (E \ toFam n D) (toFS n S)).card ≤ K)
    (hne : (bdry (E \ toFam n D) (toFS n S)).Nonempty) :
    ∃ e rest, idealOrc n K E D S = some (e :: rest) := by
  unfold idealOrc
  rw [if_pos hK]
  have hlen : (((bdry (E \ toFam n D) (toFS n S)).image canon).sort (· ≤ ·)).length ≠ 0 := by
    rw [Finset.length_sort]
    exact (Finset.card_pos.2 (hne.image _)).ne'
  cases hl : ((bdry (E \ toFam n D) (toFS n S)).image canon).sort (· ≤ ·) with
  | nil => rw [hl] at hlen; exact absurd rfl hlen
  | cons e rest => exact ⟨e, rest, rfl⟩
theorem spans_of_bdry_comp {J : Finset (Finset (Fin n))} {P : Fin n → Fin n} {u : Fin n}
    {C : Finset (Fin n)} (hC : IsCompOf (blockGraph J P) (Finset.univ.filter (fun v => P v = P u)) C)
    {e : Finset (Fin n)} (he : e ∈ bdry J C) : Spans P e := by
  unfold bdry at he
  obtain ⟨_, ⟨a, ha⟩, ⟨b, hb⟩⟩ := Finset.mem_filter.1 he
  rw [Finset.mem_inter] at ha
  rw [Finset.mem_sdiff] at hb
  refine ⟨a, ha.1, b, hb.1, fun hab => ?_⟩
  have hne : a ≠ b := fun h => hb.2 (h ▸ ha.2)
  rcases hC.2.2 a ha.2 b ⟨hne, Or.inl hab⟩ with h | h
  · exact hb.2 h
  · have hbu := (Finset.mem_filter.1 h).2
    have : a ∈ Finset.univ.filter (fun v => P v = P u) := Finset.mem_filter.2 ⟨Finset.mem_univ _, hab.trans hbu⟩
    exact Finset.disjoint_left.1 hC.1 ha.2 this
theorem final_crisp (hr : 2 ≤ r) (hk : 3 ≤ k) (hE : ∀ e ∈ E, e.card = r) (hG : Good n r k E I)
    (hC2 : C2Spec cs n r k E I) {s : St} {acc mrg : ℕ} (h : Inv n k E I s acc mrg)
    (hcs : cs s.P s.D = none) (hsep : sepScan n r (gAdj I s.P s.D) s.P = none)
    (hq : scanQ (idealOrc n (k - 1) E) s.D n r (gAdj I s.P s.D) s.P = none) :
    crisp E k ⊆ toFam n s.D := by
  obtain ⟨hP, hco, hD, _, _, _⟩ := inv_t53 hr hk hE hG h
  have hgen := inv_genuine hr hk hE hG h
  have hadj := gAdj_iff hG hgen h.wf hco
  have hterm : CompletionTerminal r (E \ toFam n s.D) (toPF n I.P0) (toPF n s.P) (Mpow k) :=
    fun e he => hC2 s.P s.D h.wf hco hP hgen ⟨e, he⟩ hcs
  have hsat := hsat_of_sepScan hadj h.wf hsep
  intro e he
  unfold crisp at he
  obtain ⟨S, hS, heS⟩ := Finset.mem_biUnion.1 he
  have hScut : cut E S < k := (Finset.mem_filter.1 hS).2
  by_contra heD
  have hF : (bdry (E \ toFam n s.D) S).Nonempty := by
    refine ⟨e, ?_⟩
    unfold bdry at heS ⊢
    obtain ⟨he1, he2⟩ := Finset.mem_filter.1 heS
    exact Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨he1, heD⟩, he2⟩
  obtain ⟨u, C, hC, hCne, hCS⟩ := lemma_6_3_close E (toFam n s.D) r k hr hk hE hD (toPF n I.P0)
    (toPF n s.P) hco hP hterm hsat S hScut hF
  obtain ⟨w, L, hL, hLC⟩ := qCand_complete hadj h.wf u hC
  have hcard : (bdry (E \ toFam n s.D) (toFS n L)).card ≤ k - 1 := by
    rw [hLC]
    have h1 : bdry (E \ toFam n s.D) S ⊆ bdry E S := by
      intro x hx
      unfold bdry at hx ⊢
      obtain ⟨hx1, hx2⟩ := Finset.mem_filter.1 hx
      exact Finset.mem_filter.2 ⟨(Finset.mem_sdiff.1 hx1).1, hx2⟩
    have := Finset.card_le_card (hCS.trans h1)
    unfold cut at hScut
    omega
  obtain ⟨e0, rest, horc⟩ := idealOrc_cons hcard (by rw [hLC]; exact hCne)
  obtain ⟨e', he', rfl⟩ := idealOrc_some horc
  rw [hLC] at he'
  have hok : ansOK n r s.P (idealOrc n (k - 1) E s.D L) = some (canon e') := by
    rw [horc, ansOK_cons]
    rw [if_pos]
    have he'E : e' ∈ E := (Finset.mem_sdiff.1 (Finset.mem_filter.1 he').1).1
    simp only [Bool.and_eq_true, beq_iff_eq]
    refine ⟨⟨by rw [length_canon, hE e' he'E], isCanonL_iff.2 (isRF_canon e')⟩, ?_⟩
    rw [spansL_iff h.wf (fun x hx => (isRF_canon e').lt hx), toFS_canon]
    exact spans_of_bdry_comp hC he'
  unfold scanQ at hq
  rw [List.findSome?_eq_none_iff] at hq
  have h1 := hq u (List.mem_range.2 u.2)
  rw [List.findSome?_eq_none_iff] at h1
  have h2 := h1 w (List.mem_range.2 w.2)
  rw [hL, Option.bind_some, hok] at h2
  cases h2
theorem pass_some (hr : 2 ≤ r) (hk : 3 ≤ k) (hE : ∀ e ∈ E, e.card = r) (hG : Good n r k E I)
    (hC1 : C1Spec cs n r k E I) (hC2 : C2Spec cs n r k E I) {s s' : St} {acc mrg : ℕ}
    (h : Inv n k E I s acc mrg) (hp : pass cs (idealOrc n (k - 1) E) n r k I s = some s') :
    ∃ acc' mrg', Inv n k E I s' acc' mrg' ∧ acc + mrg < acc' + mrg' := by
  obtain ⟨hP, hco, hD, _, _, _⟩ := inv_t53 hr hk hE hG h
  have hgen := inv_genuine hr hk hE hG h
  unfold pass at hp
  cases hcs : cs s.P s.D with
  | some e =>
    rw [hcs] at hp
    cases hp
    obtain ⟨he, hcan, hsp⟩ := hC1 s.P s.D e h.wf hco hP hgen hcs
    exact inv_processEdge h he (isRF_iff_canon.2 hcan) hsp
  | none =>
    rw [hcs] at hp
    simp only at hp
    have hterm : CompletionTerminal r (E \ toFam n s.D) (toPF n I.P0) (toPF n s.P) (Mpow k) :=
      fun e he => hC2 s.P s.D h.wf hco hP hgen ⟨e, he⟩ hcs
    cases hsep : sepScan n r (gAdj I s.P s.D) s.P with
    | some R =>
      rw [hsep] at hp
      cases hp
      obtain ⟨hRF, hok⟩ := sepScan_some hsep
      obtain ⟨mrg', hinv, hlt⟩ := inv_sepMerge hG hr hk hE h hRF hok hterm
      exact ⟨acc, mrg', hinv, by omega⟩
    | none =>
      rw [hsep] at hp
      simp only at hp
      cases hq : scanQ (idealOrc n (k - 1) E) s.D n r (gAdj I s.P s.D) s.P with
      | none => rw [hq] at hp; cases hp
      | some e =>
        rw [hq] at hp
        cases hp
        rw [scanQ_eq] at hq
        obtain ⟨C, _, hC⟩ := List.exists_of_findSome?_eq_some hq
        obtain ⟨rest, ho, _, hRF, hsp⟩ := ansOK_some hC
        obtain ⟨e', he', rfl⟩ := idealOrc_some ho
        refine inv_processEdge h ?_ hRF ?_
        · rw [toFS_canon]; exact (Finset.mem_filter.1 he').1
        · exact (spansL_iff h.wf (fun x hx => hRF.lt hx)).1 hsp
theorem pass_none (hr : 2 ≤ r) (hk : 3 ≤ k) (hE : ∀ e ∈ E, e.card = r) (hG : Good n r k E I)
    (hC2 : C2Spec cs n r k E I) {s : St} {acc mrg : ℕ}
    (h : Inv n k E I s acc mrg) (hp : pass cs (idealOrc n (k - 1) E) n r k I s = none) :
    crisp E k ⊆ toFam n s.D := by
  unfold pass at hp
  cases hcs : cs s.P s.D with
  | some e => rw [hcs] at hp; cases hp
  | none =>
    rw [hcs] at hp
    simp only at hp
    cases hsep : sepScan n r (gAdj I s.P s.D) s.P with
    | some R => rw [hsep] at hp; cases hp
    | none =>
      rw [hsep] at hp
      simp only at hp
      cases hq : scanQ (idealOrc n (k - 1) E) s.D n r (gAdj I s.P s.D) s.P with
      | some e => rw [hq] at hp; cases hp
      | none => exact final_crisp hr hk hE hG hC2 h hcs hsep hq
theorem loop_spec (hr : 2 ≤ r) (hk : 3 ≤ k) (hE : ∀ e ∈ E, e.card = r) (hG : Good n r k E I)
    (hC1 : C1Spec cs n r k E I) (hC2 : C2Spec cs n r k E I) :
    ∀ (fuel : ℕ) (s : St) (acc mrg : ℕ), Inv n k E I s acc mrg →
      (k + 1) * (n - 1) < fuel + acc + mrg →
      ∃ D, loopRes cs (idealOrc n (k - 1) E) n r k I fuel s = some D ∧
        crisp E k ⊆ toFam n D ∧ Genuine n k E D := by
  intro fuel
  induction fuel with
  | zero =>
    intro s acc mrg h hb
    obtain ⟨_, _, _, _, h5, h6⟩ := inv_t53 hr hk hE hG h
    exfalso
    have : (k + 1) * (n - 1) = k * (n - 1) + (n - 1) := by ring
    omega
  | succ b ih =>
    intro s acc mrg h hb
    unfold loopRes
    cases hp : pass cs (idealOrc n (k - 1) E) n r k I s with
    | some s' =>
      simp only
      obtain ⟨acc', mrg', h', hlt⟩ := pass_some hr hk hE hG hC1 hC2 h hp
      exact ih s' acc' mrg' h' (by omega)
    | none =>
      exact ⟨s.D, rfl, pass_none hr hk hE hG hC2 h hp, inv_genuine hr hk hE hG h⟩
theorem alg1Gen_correct (hr : 2 ≤ r) (hk : 3 ≤ k) (hE : ∀ e ∈ E, e.card = r)
    (hG : Good n r k E I) (hC1 : C1Spec cs n r k E I) (hC2 : C2Spec cs n r k E I) :
    ∃ D, (alg1Gen cs n r k I (idealOrc n (k - 1) E)).1 = some D ∧
      crisp E k ⊆ toFam n D ∧ Genuine n k E D :=
  loop_spec hr hk hE hG hC1 hC2 (Bpass n k) ⟨I.P0, []⟩ 0 0 (inv_init hG) (by unfold Bpass; omega)
theorem passTr_fst {orc : List (List ℕ) → List ℕ → Option (List (List ℕ))} {s : St}
    {q : List (List ℕ) × List ℕ} (hq : q ∈ passTr cs orc n r k I s) :
    q.1 = s.D ∧ q.2 ∈ qPrefix orc s.D n r s.P (qList n (gAdj I s.P s.D) s.P) := by
  unfold passTr at hq
  cases hcs : cs s.P s.D with
  | some e => rw [hcs] at hq; simp at hq
  | none =>
    rw [hcs] at hq
    simp only at hq
    cases hsep : sepScan n r (gAdj I s.P s.D) s.P with
    | some R => rw [hsep] at hq; simp at hq
    | none =>
      rw [hsep] at hq
      simp only [List.mem_map] at hq
      obtain ⟨C, hC, rfl⟩ := hq
      exact ⟨rfl, hC⟩
theorem length_qPrefix (orc : List (List ℕ) → List ℕ → Option (List (List ℕ))) (D : List (List ℕ))
    (P : List ℕ) : ∀ l : List (List ℕ), (qPrefix orc D n r P l).length ≤ l.length
  | [] => le_rfl
  | C :: l => by
    unfold qPrefix
    cases ansOK n r P (orc D C) with
    | some _ => simp
    | none => simpa using length_qPrefix orc D P l
theorem length_passTr (orc : List (List ℕ) → List ℕ → Option (List (List ℕ))) (s : St) :
    (passTr cs orc n r k I s).length ≤ n * n := by
  unfold passTr
  cases cs s.P s.D with
  | some e => simp
  | none =>
    simp only
    cases sepScan n r (gAdj I s.P s.D) s.P with
    | some R => simp
    | none =>
      simp only [List.length_map]
      exact (length_qPrefix _ _ _ _).trans (length_qList _)
theorem length_loopTr (orc : List (List ℕ) → List ℕ → Option (List (List ℕ))) :
    ∀ (fuel : ℕ) (s : St), (loopTr cs orc n r k I fuel s).length ≤ fuel * (n * n)
  | 0, _ => by simp [loopTr]
  | b + 1, s => by
    unfold loopTr
    rw [List.length_append]
    have h1 := length_passTr (n := n) (cs := cs) (r := r) (k := k) (I := I) orc s
    cases pass cs orc n r k I s with
    | some s' =>
      have := length_loopTr orc b s'
      simp only
      rw [Nat.succ_mul]
      omega
    | none => simp only [List.length_nil]; rw [Nat.succ_mul]; omega
theorem loopTr_genuine (hr : 2 ≤ r) (hk : 3 ≤ k) (hE : ∀ e ∈ E, e.card = r) (hG : Good n r k E I)
    (hC1 : C1Spec cs n r k E I) (hC2 : C2Spec cs n r k E I) :
    ∀ (fuel : ℕ) (s : St) (acc mrg : ℕ), Inv n k E I s acc mrg →
      ∀ q ∈ loopTr cs (idealOrc n (k - 1) E) n r k I fuel s, Genuine n k E q.1 := by
  intro fuel
  induction fuel with
  | zero => intro s acc mrg _ q hq; simp [loopTr] at hq
  | succ b ih =>
    intro s acc mrg h q hq
    unfold loopTr at hq
    rcases List.mem_append.1 hq with hq | hq
    · rw [(passTr_fst hq).1]; exact inv_genuine hr hk hE hG h
    · cases hp : pass cs (idealOrc n (k - 1) E) n r k I s with
      | none => rw [hp] at hq; simp at hq
      | some s' =>
        rw [hp] at hq
        obtain ⟨acc', mrg', h', _⟩ := pass_some hr hk hE hG hC1 hC2 h hp
        exact ih s' acc' mrg' h' q hq
theorem alg1Gen_transcript (hr : 2 ≤ r) (hk : 3 ≤ k) (hE : ∀ e ∈ E, e.card = r)
    (hG : Good n r k E I) (hC1 : C1Spec cs n r k E I) (hC2 : C2Spec cs n r k E I) :
    (∀ q ∈ (alg1Gen cs n r k I (idealOrc n (k - 1) E)).2, Genuine n k E q.1) ∧
      ∀ orc : List (List ℕ) → List ℕ → Option (List (List ℕ)),
        (alg1Gen cs n r k I orc).2.length ≤ Bpass n k * (n * n) :=
  ⟨loopTr_genuine hr hk hE hG hC1 hC2 _ _ 0 0 (inv_init hG),
    fun orc => length_loopTr orc _ _⟩
theorem qPrefix_local {orc orc' : List (List ℕ) → List ℕ → Option (List (List ℕ))}
    {D : List (List ℕ)} {P : List ℕ} :
    ∀ l : List (List ℕ), (∀ C ∈ qPrefix orc D n r P l, orc D C = orc' D C) →
      l.findSome? (fun C => ansOK n r P (orc D C)) = l.findSome? (fun C => ansOK n r P (orc' D C)) ∧
        qPrefix orc D n r P l = qPrefix orc' D n r P l
  | [] => fun _ => ⟨rfl, rfl⟩
  | C :: l => by
    intro hag
    have hC : orc D C = orc' D C := hag C (by
      unfold qPrefix
      cases ansOK n r P (orc D C) <;> simp)
    simp only [List.findSome?_cons]
    unfold qPrefix
    rw [← hC]
    cases ha : ansOK n r P (orc D C) with
    | some e => exact ⟨rfl, rfl⟩
    | none =>
      have hag' : ∀ C' ∈ qPrefix orc D n r P l, orc D C' = orc' D C' := by
        intro C' hC'
        apply hag
        unfold qPrefix
        rw [ha]
        exact List.mem_cons_of_mem _ hC'
      obtain ⟨h1, h2⟩ := qPrefix_local l hag'
      exact ⟨h1, by simp only; rw [h2]⟩
theorem pass_local {orc orc' : List (List ℕ) → List ℕ → Option (List (List ℕ))} {s : St}
    (hag : ∀ q ∈ passTr cs orc n r k I s, orc q.1 q.2 = orc' q.1 q.2) :
    pass cs orc n r k I s = pass cs orc' n r k I s ∧
      passTr cs orc n r k I s = passTr cs orc' n r k I s := by
  unfold passTr at hag
  unfold pass passTr
  cases hcs : cs s.P s.D with
  | some e => exact ⟨rfl, rfl⟩
  | none =>
    rw [hcs] at hag
    simp only at hag ⊢
    cases hsep : sepScan n r (gAdj I s.P s.D) s.P with
    | some R => exact ⟨rfl, rfl⟩
    | none =>
      rw [hsep] at hag
      simp only at hag ⊢
      have hag' : ∀ C ∈ qPrefix orc s.D n r s.P (qList n (gAdj I s.P s.D) s.P),
          orc s.D C = orc' s.D C := fun C hC => hag (s.D, C) (List.mem_map.2 ⟨C, hC, rfl⟩)
      obtain ⟨h1, h2⟩ := qPrefix_local _ hag'
      rw [scanQ_eq, scanQ_eq, h1, h2]
      exact ⟨rfl, rfl⟩
theorem loop_local {orc orc' : List (List ℕ) → List ℕ → Option (List (List ℕ))} :
    ∀ (fuel : ℕ) (s : St), (∀ q ∈ loopTr cs orc n r k I fuel s, orc q.1 q.2 = orc' q.1 q.2) →
      loopRes cs orc n r k I fuel s = loopRes cs orc' n r k I fuel s ∧
        loopTr cs orc n r k I fuel s = loopTr cs orc' n r k I fuel s := by
  intro fuel
  induction fuel with
  | zero => intro s _; exact ⟨rfl, rfl⟩
  | succ b ih =>
    intro s hag
    unfold loopTr at hag
    obtain ⟨hp, ht⟩ := pass_local (fun q hq => hag q (List.mem_append_left _ hq))
    unfold loopRes loopTr
    rw [← hp, ← ht]
    cases hps : pass cs orc n r k I s with
    | none => exact ⟨rfl, rfl⟩
    | some s' =>
      rw [hps] at hag
      obtain ⟨h1, h2⟩ := ih s' (fun q hq => hag q (List.mem_append_right _ hq))
      simp only
      rw [h1, h2]
      exact ⟨rfl, rfl⟩
theorem alg1Gen_local {orc orc' : List (List ℕ) → List ℕ → Option (List (List ℕ))}
    (hag : ∀ q ∈ (alg1Gen cs n r k I orc).2, orc q.1 q.2 = orc' q.1 q.2) :
    alg1Gen cs n r k I orc = alg1Gen cs n r k I orc' := by
  obtain ⟨h1, h2⟩ := loop_local _ _ hag
  unfold alg1Gen alg1Res
  rw [h1, h2]
end HypRecov.ALG.M

end



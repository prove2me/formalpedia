-- Prove2me | Definitions.hex_7a.hex_6d.Def_HRC_IMPL2
-- name    : HRC_IMPL2
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T19:36:47.540233+00:00
-- url     : https://prove2.me/theorems/7a6dac1d-3ef3-50ca-8217-f10b9c8f2787
-- title:
--   Hypergraph recovery library, part IMPL2 (IMPL)
-- statement:
--   Part `HRC_IMPL2` of the Lean library behind the formalization of the main theorem (Theorem 1.1) of *Hypergraph Recovery from Anonymous Projection Streams* (Zhang, Chen, Shen; STOC 2027). The library implements the paper's linear sketches and decoders as explicit, computable algorithms on lists, bits and naturals, and proves their correctness, resource bounds and success probabilities. This file contains only definitions and fully proved lemmas (no axioms, no `sorry`).
--
--   Modules contained in this part, in dependency order (each in its own `section`):
--
--   - `Solutions.IMPL.FC.OutDefs`: IMPL-FC / OutDefs — list-level `FIN.finalOut` (`finalOutL`) and `finalOut = finalOutL`
--
--   - `Solutions.IMPL.SYN.ORaw`: IMPL/SYN/ORaw — fold forms of SYN's outer decoder (A.3) and full-cut decoder (A.6)
--
--   - `Solutions.IMPL.LA.GaussRaw`: IMPL/LA/GaussRaw — fold form of `gaussSolve` over an operation record
--
--   - `Solutions.IMPL.ALG.CS1`: IMPL-ALG / CS1 — the completion step over a raw operation record (definitions)
--
--   It builds on the parts `HRC_AGM1`, `HRC_ALG2`, `HRC_IMPL1`.
-- source:
--   Zhang–Chen–Shen, Hypergraph Recovery from Anonymous Projection Streams, STOC 2027 #167, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/167.pdf;

import Mathlib
import Definitions.hex_30.hex_bd.Def_HRC_AGM1
import Definitions.hex_0a.hex_e1.Def_HRC_ALG2
import Definitions.hex_9f.hex_bf.Def_HRC_IMPL1

section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.FC
open HypRecov.FIN HypRecov.FLOW HypRecov.ALG HypRecov.IMPL.FLOW
def rng (n : ℕ) (e : List ℕ) : List ℕ := (List.range n).filter (fun v => e.contains v)
def starV (n : ℕ) (labels : List ℕ) (v : ℕ) : Bool :=
  decide (labels.getD v 0 < n) && !decide (labels.getD v 0 = v)
def hatHL (n k : ℕ) (D : List (List ℕ)) (labels : List ℕ) : List (List ℕ × ℕ) :=
  D.map (fun e => (rng n e, 1)) ++
    ((List.range n).filter (starV n labels)).map (fun v => (rng n [labels.getD v 0, v], k))
def crispBL (n k : ℕ) (H : List (List ℕ × ℕ)) (e : List ℕ) : Bool :=
  (List.range n).any fun u => e.contains u && (List.range n).any fun v =>
    e.contains v && !decide (u = v) && decide ((capFlowL n H u v k).1 < k)
def encSetL (n : ℕ) (l : List ℕ) : List Bool :=
  (rng n l).flatMap (fun v => true :: HypRecov.encNat v) ++ [false]
def outL (n k : ℕ) (Ls Cls : List (List ℕ)) : List Bool :=
  (Ls.flatMap (fun e => true :: encSetL n e) ++ [false]) ++
    ((Ls.flatMap (fun e => true :: (encSetL n e ++ HypRecov.encNat 1)) ++
      Cls.flatMap (fun C => true :: (encSetL n C ++ HypRecov.encNat k))) ++ [false])
def finalOutL (n k : ℕ) (D : List (List ℕ)) (labels : List ℕ) : List Bool :=
  outL n k ((D.filter (crispBL n k (hatHL n k D labels))).insertionSort (· ≤ ·))
    (bigClassesKL n (hatHL n k D labels) k)
theorem filter_finRange (n : ℕ) (p : ℕ → Bool) :
    ((List.finRange n).filter (fun v => p v.val)).map Fin.val = (List.range n).filter p := by
  rw [← List.map_coe_finRange_eq_range, List.filter_map]; rfl
theorem flatMap_filter_finRange {β : Type} (n : ℕ) (p : ℕ → Bool) (g : ℕ → List β) :
    ((List.finRange n).filter (fun v => p v.val)).flatMap (fun v => g v.val) =
      ((List.range n).filter p).flatMap g := by
  rw [← filter_finRange, List.flatMap_map]
theorem filterMap_ite {α β : Type} (c : α → Bool) (h : α → β) (g : α → Option β)
    (hg : ∀ a, g a = if c a then some (h a) else none) :
    ∀ l : List α, l.filterMap g = (l.filter c).map h
  | [] => rfl
  | a :: l => by
    rw [List.filterMap_cons, hg, List.filter_cons, filterMap_ite c h g hg l]
    cases c a <;> rfl
theorem decide_mem_toFS (n : ℕ) (e : List ℕ) (x : Fin n) :
    decide (x ∈ toFS n e) = e.contains x.val := by
  rw [Bool.eq_iff_iff]; simp [toFS]
theorem toLE_toFS (n : ℕ) (e : List ℕ) : toLE (toFS n e) = rng n e := by
  unfold toLE rng
  rw [← filter_finRange]
  congr 2
  funext x
  exact decide_mem_toFS n e x
theorem pair_toFS {n : ℕ} (a : ℕ) (h : a < n) (v : Fin n) :
    ({⟨a, h⟩, v} : Finset (Fin n)) = toFS n [a, v.val] := by
  ext x; simp [toFS, Fin.ext_iff]
theorem stars_eq (n : ℕ) (labels : List ℕ) :
    stars n labels = ((List.finRange n).filter (fun v => starV n labels v.val)).map
      (fun v => toFS n [labels.getD v.val 0, v.val]) := by
  unfold stars
  refine filterMap_ite _ _ _ (fun v => ?_) _
  by_cases h1 : labels.getD v.val 0 < n
  · rw [dif_pos h1]
    by_cases h2 : labels.getD v.val 0 = v.val
    · have hc : starV n labels v.val = false := by
        unfold starV; rw [decide_eq_true h1, decide_eq_true h2]; rfl
      rw [if_pos h2, hc]; rfl
    · have hc : starV n labels v.val = true := by
        unfold starV; rw [decide_eq_true h1, decide_eq_false h2]; rfl
      rw [if_neg h2, hc, if_pos rfl, pair_toFS _ h1 v]
  · have hc : starV n labels v.val = false := by
      unfold starV; rw [decide_eq_false h1]; rfl
    rw [dif_neg h1, hc]; rfl
theorem hatHL_eq (n k : ℕ) (D : List (List ℕ)) (labels : List ℕ) :
    toLH (hatH n k D labels) = hatHL n k D labels := by
  unfold toLH hatH hatHL
  rw [List.map_append, List.map_map, List.map_map, stars_eq, List.map_map]
  congr 1
  · refine List.map_congr_left fun e _ => ?_
    simp [toLE_toFS]
  · rw [← filter_finRange, List.map_map]
    refine List.map_congr_left fun v _ => ?_
    simp [toLE_toFS]
theorem crispB_eq (n k : ℕ) (H : List (Finset (Fin n) × ℕ)) (e : List ℕ) :
    crispB n k H e = crispBL n k (toLH H) e := by
  unfold crispB crispBL
  rw [← List.map_coe_finRange_eq_range, List.any_map]
  congr 1
  funext u
  simp only [Function.comp_apply]
  rw [List.any_map]
  congr 1
  · simp
  · congr 1
    funext v
    simp only [Function.comp_apply, capFlow, ne_eq, Fin.ext_iff]
    simp <;> congr
theorem encSet_toFS (n : ℕ) (e : List ℕ) : encSet (toFS n e) = encSetL n e := by
  unfold encSet encSetL rng
  rw [← flatMap_filter_finRange n (fun v => e.contains v) (fun v => true :: HypRecov.encNat v)]
  congr 3
  funext x
  exact decide_mem_toFS n e x
theorem encSet_toFinset {n : ℕ} (C : List (Fin n)) :
    encSet C.toFinset = encSetL n (C.map Fin.val) := by
  unfold encSet encSetL rng
  rw [← flatMap_filter_finRange n (fun v => (C.map Fin.val).contains v)
    (fun v => true :: HypRecov.encNat v)]
  congr 3
  funext x
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, List.mem_toFinset, List.contains_iff_mem, List.mem_map]
  exact ⟨fun h => ⟨x, h, rfl⟩, fun ⟨y, hy, hxy⟩ => by rw [← Fin.ext hxy]; exact hy⟩
theorem outOf_eq (n k : ℕ) (Ls : List (List ℕ)) (Cls : List (List (Fin n))) :
    outOf n k Ls Cls = outL n k Ls (Cls.map (List.map Fin.val)) := by
  unfold outOf outL encOut encEdges
  simp only [List.flatMap_map, List.flatMap_append, encSet_toFS, encSet_toFinset]
theorem sortL_eq (L : List (List ℕ)) : sortL L = L.insertionSort (· ≤ ·) :=
  List.mergeSort_eq_insertionSort _ L
theorem finalOut_eq (n k : ℕ) (D : List (List ℕ)) (labels : List ℕ) :
    finalOut n k D labels = finalOutL n k D labels := by
  unfold finalOut finalOutL
  rw [outOf_eq, sortL_eq, ← bigClassesKL_eq, hatHL_eq]
  congr 2
  exact List.filter_congr fun e _ => by rw [crispB_eq, hatHL_eq]
end HypRecov.IMPL.FC

end
section
set_option linter.dupNamespace false
set_option linter.unusedSectionVars false
namespace HypRecov.IMPL.SYN
open HypRecov.IMPL HypRecov.LA HypRecov.SYN FOps
section Small
variable {R : Type} (O : FOps R)
def rSum (l : List R) : R := l.foldl O.add O.zero
def rPowN (x : R) (j : ℕ) : R := (List.replicate j x).foldl O.mul O.one
def rMapM {α β : Type} (dec : α → Option β) (zs : List α) : Option (List β) :=
  zs.foldl (fun st z => st.bind fun acc => (dec z).map fun e => acc ++ [e]) (some [])
def nodupStep {α : Type} [DecidableEq α] (st : Bool × List α) (a : α) : Bool × List α :=
  (st.1 && !decide (a ∈ st.2), st.2 ++ [a])
def nodupB {α : Type} [DecidableEq α] (l : List α) : Bool := (l.foldl nodupStep (true, [])).1
end Small
theorem rMapM_aux {α β : Type} (dec : α → Option β) :
    ∀ (zs : List α) (acc : List β),
      zs.foldl (fun st z => st.bind fun acc => (dec z).map fun e => acc ++ [e]) (some acc) =
        (zs.mapM dec).map (acc ++ ·)
  | [], acc => by simp
  | z :: zs, acc => by
    rw [List.foldl_cons, List.mapM_cons]
    cases h : dec z with
    | none =>
      simp only [Option.bind_some, h, Option.map_none]
      have : ∀ l : List α, l.foldl (fun st z => st.bind fun acc => (dec z).map fun e => acc ++ [e])
          (none : Option (List β)) = none := by
        intro l; induction l with
        | nil => rfl
        | cons a l ih => simpa using ih
      rw [this]; simp
    | some e =>
      simp only [Option.bind_some, h, Option.map_some]
      rw [rMapM_aux dec zs (acc ++ [e])]
      cases zs.mapM dec <;> simp
theorem rMapM_eq {α β : Type} (dec : α → Option β) (zs : List α) : rMapM dec zs = zs.mapM dec := by
  unfold rMapM; rw [rMapM_aux]; cases zs.mapM dec <;> simp
theorem nodup_cons_iff' {α : Type} (a : α) (l seen : List α) :
    (a ∉ seen ∧ (l.Nodup ∧ ∀ x ∈ l, x ∉ seen ++ [a])) ↔ ((a :: l).Nodup ∧ ∀ x ∈ a :: l, x ∉ seen) := by
  constructor
  · rintro ⟨ha, hl, hx⟩
    refine ⟨List.nodup_cons.2 ⟨fun hal => hx a hal (by simp), hl⟩, fun x hx' => ?_⟩
    rcases List.mem_cons.1 hx' with rfl | hx'
    · exact ha
    · exact fun hs => hx x hx' (List.mem_append_left _ hs)
  · rintro ⟨hn, hx⟩
    obtain ⟨hal, hl⟩ := List.nodup_cons.1 hn
    refine ⟨hx a (List.mem_cons_self ..), hl, fun x hxl hs => ?_⟩
    rcases List.mem_append.1 hs with hs | hs
    · exact hx x (List.mem_cons_of_mem _ hxl) hs
    · rw [List.mem_singleton] at hs; subst hs; exact hal hxl
theorem rMapM_pair {α β γ : Type} (dec : α → Option β) (c : α → γ) (zs : List α) :
    rMapM (fun z => (dec z).map fun T => (T, c z)) zs = (zs.mapM dec).map (fun es => es.zip (zs.map c)) := by
  rw [rMapM_eq]
  induction zs with
  | nil => rfl
  | cons z zs ih =>
    rw [List.mapM_cons, List.mapM_cons, ih]
    cases dec z with
    | none => rfl
    | some T =>
      cases zs.mapM dec with
      | none => rfl
      | some es => rfl
theorem nodupStep_fold {α : Type} [DecidableEq α] :
    ∀ (l : List α) (b : Bool) (seen : List α),
      (l.foldl nodupStep (b, seen)).1 = (b && decide (l.Nodup ∧ ∀ a ∈ l, a ∉ seen))
  | [], b, seen => by simp
  | a :: l, b, seen => by
    rw [List.foldl_cons, nodupStep, nodupStep_fold l]
    cases b
    · simp
    · simp only [Bool.true_and]
      rw [show (!decide (a ∈ seen)) = decide (a ∉ seen) by simp, ← Bool.decide_and]
      exact decide_eq_decide.2 (nodup_cons_iff' a l seen)
theorem nodupB_eq {α : Type} [DecidableEq α] (l : List α) : nodupB l = decide l.Nodup := by
  unfold nodupB; rw [nodupStep_fold]; simp
section SmallField
variable {K : Type} [Field K] [DecidableEq K]
theorem rSum_field (l : List K) : rSum (fieldOps K) l = l.sum := by
  unfold rSum; rw [List.sum_eq_foldl]; rfl
theorem rPowN_field (x : K) (j : ℕ) : rPowN (fieldOps K) x j = x ^ j := by
  unfold rPowN
  have : ∀ (m : ℕ) (c : K), (List.replicate m x).foldl (fieldOps K).mul c = c * x ^ m := by
    intro m; induction m with
    | zero => intro c; simp
    | succ m ih =>
      intro c; rw [List.replicate_succ, List.foldl_cons, ih]
      show c * x * x ^ m = _
      rw [pow_succ']; ring
  rw [this]; show 1 * x ^ j = _; rw [one_mul]
end SmallField
section SmallMap
variable {R₁ R₂ : Type} {O₁ : FOps R₁} {O₂ : FOps R₂} {h : R₁ → R₂} (hh : O₁.Hom O₂ h)
include hh
theorem rSum_map (l : List R₁) : rSum O₂ (l.map h) = h (rSum O₁ l) := by
  unfold rSum; rw [← hh.zero]
  exact foldl_map_hom' h h _ _ (fun s a => (hh.add s a).symm) _ _
theorem rPowN_map (x : R₁) (j : ℕ) : rPowN O₂ (h x) j = h (rPowN O₁ x j) := by
  unfold rPowN; rw [← hh.one, ← List.map_replicate]
  exact foldl_map_hom' h h _ _ (fun s a => (hh.mul s a).symm) _ _
end SmallMap
section Outer
variable {R : Type} (O : FOps R)
def rOChk (lab : List ℕ → R) (r Kb : ℕ) (S : List R) (L : List (List ℕ × R)) : Bool :=
  decide (L.length ≤ Kb) && nodupB (L.map Prod.fst) && L.all (fun p => p.1.length == r) &&
    (List.range (2 * Kb)).all (fun j =>
      O.eqb (S.getD j O.zero) (rSum O (L.map fun p => O.mul p.2 (rPowN O (lab p.1) j))))
def rOuter (lamF : ℕ → List R → Option (List R)) (rootsF : List R → Option (List R))
    (coefF : ℕ → List R → List R → R → R) (dec : R → Option (List ℕ)) (lab : List ℕ → R)
    (r Kb : ℕ) (S : List R) : Option (List (List ℕ × R)) :=
  (lamF Kb S).bind fun lam =>
    (rootsF (rMonic O lam)).bind fun ws =>
      (rMapM (fun z => (dec z).map fun T => (T, coefF Kb S lam z)) (ws.map O.inv)).bind fun L =>
        if rOChk O lab r Kb S L then some L else none
end Outer
section OuterField
variable {K : Type} [Field K] [DecidableEq K]
theorem rOChk_field (lab : List ℕ → K) (r Kb : ℕ) (S : List K) (L : List (List ℕ × K)) :
    rOChk (fieldOps K) lab r Kb S L =
      (decide (L.length ≤ Kb) && decide (L.map Prod.fst).Nodup && L.all (fun p => p.1.length == r) &&
        (List.range (2 * Kb)).all (fun j => S.getD j 0 == (L.map fun p => p.2 * lab p.1 ^ j).sum)) := by
  have h : ∀ j, (fieldOps K).eqb (S.getD j (fieldOps K).zero)
      (rSum (fieldOps K) (L.map fun p => (fieldOps K).mul p.2 (rPowN (fieldOps K) (lab p.1) j))) =
      (S.getD j 0 == (L.map fun p => p.2 * lab p.1 ^ j).sum) := by
    intro j
    rw [rSum_field]
    have : (L.map fun p => (fieldOps K).mul p.2 (rPowN (fieldOps K) (lab p.1) j)) =
        L.map fun p => p.2 * lab p.1 ^ j := by
      apply List.map_congr_left; intro p _; rw [rPowN_field]; rfl
    rw [this]; rfl
  unfold rOChk
  rw [nodupB_eq]
  simp only [h]
theorem rOuter_field (lamF : ℕ → List K → Option (List K)) (coefF : ℕ → List K → List K → K → K)
    (D : ℕ) (bs : List K) (dec : K → Option (List ℕ)) (lab : List ℕ → K) (r Kb : ℕ) (S : List K) :
    rOuter (fieldOps K) lamF (rootsTr D bs) coefF dec lab r Kb S =
      outerDec lamF coefF D bs dec lab r Kb S := by
  unfold rOuter outerDec
  simp only [rMonic_field, rMapM_pair, rOChk_field]
  show Option.bind _ _ = Option.bind _ _
  congr 1; funext lam
  show Option.bind _ _ = Option.bind _ _
  congr 1; funext ws
  have hi : (List.map (fieldOps K).inv ws) = ws.map (·⁻¹) := rfl
  rw [hi]
  cases (ws.map (·⁻¹)).mapM dec with
  | none => rfl
  | some es => rfl
end OuterField
section OuterMap
variable {R₁ R₂ : Type} {O₁ : FOps R₁} {O₂ : FOps R₂} {h : R₁ → R₂} (hh : O₁.Hom O₂ h)
include hh
theorem nodupB_map_fst (L : List (List ℕ × R₁)) :
    nodupB ((L.map (fun p => (p.1, h p.2))).map Prod.fst) = nodupB (L.map Prod.fst) := by
  rw [List.map_map]; rfl
theorem rOChk_map (lab₁ : List ℕ → R₁) (lab₂ : List ℕ → R₂) (hlab : ∀ T, lab₂ T = h (lab₁ T))
    (r Kb : ℕ) (S : List R₁) (L : List (List ℕ × R₁)) :
    rOChk O₂ lab₂ r Kb (S.map h) (L.map fun p => (p.1, h p.2)) = rOChk O₁ lab₁ r Kb S L := by
  have h2 : ∀ j, O₂.eqb ((S.map h).getD j O₂.zero) (rSum O₂ ((L.map fun p => (p.1, h p.2)).map
      fun p => O₂.mul p.2 (rPowN O₂ (lab₂ p.1) j))) =
      O₁.eqb (S.getD j O₁.zero) (rSum O₁ (L.map fun p => O₁.mul p.2 (rPowN O₁ (lab₁ p.1) j))) := by
    intro j
    rw [getD_map_hom hh, ← hh.eqb (S.getD j O₁.zero), ← rSum_map hh, List.map_map, List.map_map]
    congr 2
    apply List.map_congr_left
    intro p _
    simp only [Function.comp_apply, hlab, rPowN_map hh, hh.mul]
  unfold rOChk
  rw [List.length_map, nodupB_map_fst hh, List.all_map]
  simp only [h2]
  rfl
theorem rOuter_map (lam₁ : ℕ → List R₁ → Option (List R₁)) (lam₂ : ℕ → List R₂ → Option (List R₂))
    (roots₁ : List R₁ → Option (List R₁)) (roots₂ : List R₂ → Option (List R₂))
    (coef₁ : ℕ → List R₁ → List R₁ → R₁ → R₁) (coef₂ : ℕ → List R₂ → List R₂ → R₂ → R₂)
    (dec₁ : R₁ → Option (List ℕ)) (dec₂ : R₂ → Option (List ℕ))
    (lab₁ : List ℕ → R₁) (lab₂ : List ℕ → R₂) (r Kb : ℕ) (S : List R₁)
    (hlam : lam₂ Kb (S.map h) = (lam₁ Kb S).map (List.map h))
    (hroots : ∀ P, roots₂ (P.map h) = (roots₁ P).map (List.map h))
    (hcoef : ∀ lam x, coef₂ Kb (S.map h) (lam.map h) (h x) = h (coef₁ Kb S lam x))
    (hdec : ∀ z, dec₂ (h z) = dec₁ z) (hlab : ∀ T, lab₂ T = h (lab₁ T)) :
    rOuter O₂ lam₂ roots₂ coef₂ dec₂ lab₂ r Kb (S.map h) =
      (rOuter O₁ lam₁ roots₁ coef₁ dec₁ lab₁ r Kb S).map (List.map fun p => (p.1, h p.2)) := by
  unfold rOuter
  rw [hlam]
  cases lam₁ Kb S with
  | none => rfl
  | some lam =>
    simp only [Option.map_some, Option.bind_some]
    rw [rMonic_map hh, hroots]
    cases roots₁ (rMonic O₁ lam) with
    | none => rfl
    | some ws =>
      simp only [Option.map_some, Option.bind_some]
      have hinv : (ws.map h).map O₂.inv = (ws.map O₁.inv).map h := by
        simp [List.map_map, Function.comp_def, hh.inv]
      rw [hinv, rMapM_pair, rMapM_pair, List.mapM_map]
      have hdec' : (ws.map O₁.inv).mapM (dec₂ ∘ h) = (ws.map O₁.inv).mapM dec₁ := by
        congr 1; funext z; exact hdec z
      rw [hdec']
      cases (ws.map O₁.inv).mapM dec₁ with
      | none => rfl
      | some es =>
        simp only [Option.map_some, Option.bind_some]
        have hc : ((ws.map O₁.inv).map h).map (coef₂ Kb (S.map h) (lam.map h)) =
            ((ws.map O₁.inv).map (coef₁ Kb S lam)).map h := by
          simp only [List.map_map]
          apply List.map_congr_left; intro z _
          show coef₂ Kb (S.map h) (lam.map h) (h (O₁.inv z)) = h (coef₁ Kb S lam (O₁.inv z))
          exact hcoef lam _
        have hz : es.zip (((ws.map O₁.inv).map (coef₁ Kb S lam)).map h) =
            (es.zip ((ws.map O₁.inv).map (coef₁ Kb S lam))).map fun p => (p.1, h p.2) := by
          rw [List.zip_map_right]; rfl
        rw [hc, hz, rOChk_map hh lab₁ lab₂ hlab]
        split_ifs <;> rfl
end OuterMap
theorem rOuter_dec_none {R : Type} (O : FOps R) (lamF : ℕ → List R → Option (List R))
    (rootsF : List R → Option (List R)) (coefF : ℕ → List R → List R → R → R)
    (dec : R → Option (List ℕ)) (lab : List ℕ → R) (r Kb : ℕ) (S : List R)
    (hdec : ∀ z T, dec z = some T → T.length ≠ r) :
    rOuter O lamF rootsF coefF dec lab r Kb S =
      rOuter O lamF rootsF coefF (fun _ => none) lab r Kb S := by
  unfold rOuter
  cases lamF Kb S with
  | none => rfl
  | some lam =>
    simp only [Option.bind_some]
    cases rootsF (rMonic O lam) with
    | none => rfl
    | some ws =>
      simp only [Option.bind_some]
      cases ws with
      | nil => rfl
      | cons w ws =>
        rw [rMapM_pair, rMapM_pair]
        have hn : ((w :: ws).map O.inv).mapM (fun _ : R => (none : Option (List ℕ))) = none := by simp
        rw [hn]
        cases he : ((w :: ws).map O.inv).mapM dec with
        | none => rfl
        | some es =>
          simp only [Option.map_some, Option.bind_some, Option.map_none, Option.bind_none]
          simp only [List.map_cons, List.mapM_cons, bind, Option.bind_eq_some_iff, pure,
            Option.some.injEq] at he
          obtain ⟨e, he0, es', -, rfl⟩ := he
          have hne := hdec _ _ he0
          have : rOChk O lab r Kb S ((e :: es').zip ((O.inv w :: ws.map O.inv).map (coefF Kb S lam)))
              = false := by
            unfold rOChk
            simp [hne]
          rw [List.map_cons, if_neg (by rw [this]; decide)]
section Full
variable {R : Type} (O : FOps R)
def rFChk (lab : List ℕ → R) (S : List ℕ) (M : List (List ℕ × R)) : Bool :=
  M.all (fun p => p.1.any (fun v => decide (v ∈ S)) && p.1.any (fun v => decide (v ∉ S)) &&
    O.eqb p.2 (O.mul (lab (p.1.filter (fun v => decide (v ∈ S))))
      (lab (p.1.filter (fun v => decide (v ∉ S))))))
def rFullT (outer : List R → Option (List (List ℕ × R))) (lab : List ℕ → R) (S : List ℕ)
    (T : List R) : Option (List (List ℕ)) :=
  (outer T).bind fun M =>
    if rFChk O lab S M then some ((M.map Prod.fst).insertionSort (fun a b => a ≤ b)) else none
end Full
def synd {K : Type} [Field K] (n Kb : ℕ) (R : ℕ → ℕ → K) (S : List ℕ) : List K :=
  (List.range (2 * Kb)).map fun j =>
    (((List.range n).filter (fun v => decide (v ∈ S))).map fun v => R v j).sum
section FullField
variable {E K : Type} [Field E] [DecidableEq E] [Field K] [DecidableEq K]
theorem rFChk_field (lab : List ℕ → K) (S : List ℕ) (M : List (List ℕ × K)) :
    rFChk (fieldOps K) lab S M =
      M.all (fun p => p.1.any (fun v => decide (v ∈ S)) && p.1.any (fun v => decide (v ∉ S)) &&
        p.2 == lab (p.1.filter (fun v => decide (v ∈ S))) * lab (p.1.filter (fun v => decide (v ∉ S)))) :=
  rfl
theorem fullCutDec_eq_rFullT (L : LabelData E K) (lamF : ℕ → List K → Option (List K))
    (coefF : ℕ → List K → List K → K → K) (n r Kb D : ℕ) (bs : List K) (R : ℕ → ℕ → K)
    (S : List ℕ) :
    L.fullCutDec lamF coefF n r Kb D bs R S =
      rFullT (fieldOps K) (outerDec lamF coefF D bs (L.innerDec n r) (L.alphaL r) r Kb)
        (L.alphaL r) S (synd n Kb R S) := by
  unfold LabelData.fullCutDec rFullT synd
  show Option.bind _ _ = Option.bind _ _
  congr 1
  funext M
  rw [List.mergeSort_eq_insertionSort]
  rfl
end FullField
section FullMap
variable {R₁ R₂ : Type} {O₁ : FOps R₁} {O₂ : FOps R₂} {h : R₁ → R₂} (hh : O₁.Hom O₂ h)
include hh
theorem rFChk_map (lab₁ : List ℕ → R₁) (lab₂ : List ℕ → R₂) (hlab : ∀ T, lab₂ T = h (lab₁ T))
    (S : List ℕ) (M : List (List ℕ × R₁)) :
    rFChk O₂ lab₂ S (M.map fun p => (p.1, h p.2)) = rFChk O₁ lab₁ S M := by
  unfold rFChk
  rw [List.all_map]
  congr 1
  funext p
  simp only [Function.comp_apply, hlab, ← hh.mul, hh.eqb]
theorem rFullT_map (outer₁ : List R₁ → Option (List (List ℕ × R₁)))
    (outer₂ : List R₂ → Option (List (List ℕ × R₂))) (lab₁ : List ℕ → R₁) (lab₂ : List ℕ → R₂)
    (S : List ℕ) (T : List R₁)
    (houter : outer₂ (T.map h) = (outer₁ T).map (List.map fun p => (p.1, h p.2)))
    (hlab : ∀ T, lab₂ T = h (lab₁ T)) :
    rFullT O₂ outer₂ lab₂ S (T.map h) = rFullT O₁ outer₁ lab₁ S T := by
  unfold rFullT
  rw [houter]
  cases outer₁ T with
  | none => rfl
  | some M =>
    simp only [Option.map_some, Option.bind_some, rFChk_map hh lab₁ lab₂ hlab, List.map_map]
    rfl
end FullMap
end HypRecov.IMPL.SYN

end
section
set_option linter.dupNamespace false
set_option linter.unusedSectionVars false
namespace HypRecov.IMPL
open HypRecov.LA FOps
section Defs
variable {R : Type} (O : FOps R)
abbrev Row (R : Type) := List R × R
def rDotStep (s : List R × R) (a : R) : List R × R :=
  (s.1.tail, if s.1.isEmpty then s.2 else O.add s.2 (O.mul a (s.1.headD O.zero)))
def rDot (r x : List R) : R := ((r.map O.norm).foldl (rDotStep O) (x.map O.norm, O.zero)).2
def rPivStep (s : Bool × Row R × List (Row R)) (r : Row R) : Bool × Row R × List (Row R) :=
  if !s.1 && !(O.eqb (r.1.headD O.zero) O.zero) then (true, r, s.2.2) else (s.1, s.2.1, s.2.2 ++ [r])
def rPivot (rows : List (Row R)) : Bool × Row R × List (Row R) :=
  rows.foldl (rPivStep O) (false, ([], O.zero), [])
def rFac (p r : Row R) : R := O.mul (O.norm (r.1.headD O.zero)) (O.inv (O.norm (p.1.headD O.zero)))
def rElim (p r : Row R) : Row R :=
  (rSub O r.1.tail (rScale O (rFac O p r) p.1.tail), O.sub (O.norm r.2) (O.mul (rFac O p r) (O.norm p.2)))
def rFwdAux (pv : Bool × Row R × List (Row R)) (s : Bool × List (Row R) × List (Row R)) :
    Bool × List (Row R) × List (Row R) :=
  if pv.1 then (true, pv.2.2.map (rElim O pv.2.1), pv.2.1 :: s.2.2) else (false, s.2.1, s.2.2)
def rFwdStep (s : Bool × List (Row R) × List (Row R)) (_ : Bool) :
    Bool × List (Row R) × List (Row R) :=
  if s.1 then rFwdAux O (rPivot O s.2.1) s else s
def rBackStep (x : List R) (p : Row R) : List R :=
  O.mul (O.sub (O.norm p.2) (rDot O p.1.tail x)) (O.inv (O.norm (p.1.headD O.zero))) :: x
def rAugStep (s : List R × List (Row R)) (row : List R) : List R × List (Row R) :=
  (s.1.tail, s.2 ++ [(row.map O.norm, O.norm (s.1.headD O.zero))])
def rAug (A : List (List R)) (b : List R) : List (Row R) := (A.foldl (rAugStep O) (b, [])).2
def rFwd (n : ℕ) (rows : List (Row R)) : Bool × List (Row R) × List (Row R) :=
  (List.replicate n true).foldl (rFwdStep O) (true, rows, [])
def rGauss (A : List (List R)) (b : List R) : Bool × List R :=
  ((rFwd O A.length (rAug O A b)).1, (rFwd O A.length (rAug O A b)).2.2.foldl (rBackStep O) [])
theorem rFwd_false (L : List Bool) (rows ps : List (Row R)) :
    L.foldl (rFwdStep O) (false, rows, ps) = (false, rows, ps) := by
  induction L with
  | nil => rfl
  | cons _ L ih => rw [List.foldl_cons]; exact ih
end Defs
section Field
variable {K : Type} [Field K] [DecidableEq K]
theorem rDot_fold (r x : List K) (acc : K) :
    (r.foldl (rDotStep (fieldOps K)) (x, acc)).2 = acc + dot r x := by
  induction r generalizing x acc with
  | nil => simp
  | cons a r ih =>
    cases x with
    | nil =>
      rw [List.foldl_cons]
      have : rDotStep (fieldOps K) ([], acc) a = ([], acc) := rfl
      rw [this, ih]; simp
    | cons c x =>
      rw [List.foldl_cons]
      have : rDotStep (fieldOps K) (c :: x, acc) a = (x, acc + a * c) := rfl
      rw [this, ih, dot_cons_cons]; ring
theorem rDot_field (r x : List K) : rDot (fieldOps K) r x = dot r x := by
  unfold rDot
  rw [map_norm_field, map_norm_field, rDot_fold]
  show 0 + dot r x = dot r x
  ring
theorem rPiv_true (rows : List (Row K)) (pv : Row K) (acc : List (Row K)) :
    rows.foldl (rPivStep (fieldOps K)) (true, pv, acc) = (true, pv, acc ++ rows) := by
  induction rows generalizing acc with
  | nil => simp
  | cons r rows ih =>
    rw [List.foldl_cons]
    have : rPivStep (fieldOps K) (true, pv, acc) r = (true, pv, acc ++ [r]) := by simp [rPivStep]
    rw [this, ih]; simp
theorem rPiv_false (rows : List (Row K)) (dm : Row K) (acc : List (Row K)) :
    rows.foldl (rPivStep (fieldOps K)) (false, dm, acc) =
      match extractPivot rows with
      | some (p, rest) => (true, p, acc ++ rest)
      | none => (false, dm, acc ++ rows) := by
  induction rows generalizing acc with
  | nil => simp [extractPivot]
  | cons r rows ih =>
    rw [List.foldl_cons]
    by_cases h : r.1.headD 0 = 0
    · have h' : r.1.head?.getD 0 = 0 := by simpa using h
      have hs : rPivStep (fieldOps K) (false, dm, acc) r = (false, dm, acc ++ [r]) := by
        simp [rPivStep, fieldOps, h']
      rw [hs, ih]
      simp only [extractPivot, h, if_true]
      cases extractPivot rows with
      | none => simp
      | some pr => simp
    · have h' : ¬ r.1.head?.getD 0 = 0 := by simpa using h
      have hs : rPivStep (fieldOps K) (false, dm, acc) r = (true, r, acc) := by
        simp [rPivStep, fieldOps, h']
      rw [hs, rPiv_true]
      simp [extractPivot, h']
theorem rPivot_field (rows : List (Row K)) :
    extractPivot rows =
      if (rPivot (fieldOps K) rows).1 then some ((rPivot (fieldOps K) rows).2.1, (rPivot (fieldOps K) rows).2.2) else none := by
  unfold rPivot
  rw [rPiv_false]
  cases extractPivot rows with
  | none => simp
  | some pr => simp
theorem rElim_field (p r : Row K) : rElim (fieldOps K) p r = elimRow p r := by
  unfold rElim elimRow
  rw [rSub_field, rScale_field]
  rfl
theorem rBackStep_field (x : List K) (p : Row K) :
    rBackStep (fieldOps K) x p = ((p.2 - dot p.1.tail x) * (p.1.headD 0)⁻¹) :: x := by
  unfold rBackStep
  rw [rDot_field]
  rfl
theorem rFwd_field_aux (n : ℕ) (rows ps : List (Row K)) :
    (if ((List.replicate n true).foldl (rFwdStep (fieldOps K)) (true, rows, ps)).1 then
        some (((List.replicate n true).foldl (rFwdStep (fieldOps K)) (true, rows, ps)).2.2.foldl
          (rBackStep (fieldOps K)) [])
      else none) = (gaussAux n rows).map (fun x => ps.foldl (rBackStep (fieldOps K)) x) := by
  induction n generalizing rows ps with
  | zero => simp [gaussAux]
  | succ n ih =>
    rw [List.replicate_succ, List.foldl_cons]
    have hp := rPivot_field rows
    have hmap : ∀ (p : Row K) (l : List (Row K)), l.map (rElim (fieldOps K) p) = l.map (elimRow p) :=
      fun p l => List.map_congr_left fun r _ => rElim_field p r
    simp only [rFwdStep, if_true, rFwdAux]
    by_cases hb : (rPivot (fieldOps K) rows).1
    · rw [if_pos hb] at hp ⊢
      rw [ih, hmap]
      simp only [gaussAux, hp]
      cases gaussAux n ((rPivot (fieldOps K) rows).2.2.map (elimRow (rPivot (fieldOps K) rows).2.1)) with
      | none => rfl
      | some x => simp [rBackStep_field]
    · rw [if_neg hb] at hp ⊢
      rw [rFwd_false]
      simp [gaussAux, hp]
theorem rAug_fold (A : List (List K)) (b : List K) (acc : List (Row K)) :
    (A.foldl (rAugStep (fieldOps K)) (b, acc)).2 = acc ++ augRows A b := by
  induction A generalizing b acc with
  | nil => simp [augRows]
  | cons row A ih =>
    rw [List.foldl_cons]
    have hs : rAugStep (fieldOps K) (b, acc) row = (b.tail, acc ++ [(row, b.headD 0)]) := by
      simp [rAugStep, fieldOps]
    rw [hs, ih]
    have : augRows (row :: A) b = (row, b.headD 0) :: augRows A b.tail := by
      unfold augRows
      rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1
      · cases b <;> simp
      · apply List.map_congr_left
        intro i _
        cases b <;> simp
    rw [this]; simp
theorem rAug_field (A : List (List K)) (b : List K) : rAug (fieldOps K) A b = augRows A b := by
  unfold rAug; rw [rAug_fold]; simp
theorem rGauss_field (A : List (List K)) (b : List K) :
    gaussSolve A b = if (rGauss (fieldOps K) A b).1 then some (rGauss (fieldOps K) A b).2 else none := by
  have := rFwd_field_aux A.length (augRows A b) []
  simp only [List.foldl_nil, Option.map_id'] at this
  unfold gaussSolve rGauss rFwd
  rw [rAug_field, ← this]
end Field
section Map
variable {R₁ R₂ : Type} {O₁ : FOps R₁} {O₂ : FOps R₂} {h : R₁ → R₂}
def hRow (h : R₁ → R₂) (r : Row R₁) : Row R₂ := (r.1.map h, h r.2)
def hPiv (h : R₁ → R₂) (s : Bool × Row R₁ × List (Row R₁)) : Bool × Row R₂ × List (Row R₂) :=
  (s.1, hRow h s.2.1, s.2.2.map (hRow h))
def hFwd (h : R₁ → R₂) (s : Bool × List (Row R₁) × List (Row R₁)) :
    Bool × List (Row R₂) × List (Row R₂) :=
  (s.1, s.2.1.map (hRow h), s.2.2.map (hRow h))
variable (hh : O₁.Hom O₂ h)
include hh
theorem rDot_map (r x : List R₁) : rDot O₂ (r.map h) (x.map h) = h (rDot O₁ r x) := by
  unfold rDot
  rw [map_norm_hom hh, map_norm_hom hh, ← hh.zero]
  exact congrArg Prod.snd (foldl_map_hom' (fun s : List R₁ × R₁ => (s.1.map h, h s.2)) h
    (rDotStep O₁) (rDotStep O₂) (fun s a => by
      by_cases he : s.1.isEmpty
      · simp [rDotStep, he]
      · simp only [rDotStep, List.isEmpty_map, he, Bool.false_eq_true, if_false, ← List.map_tail,
          headD_map_hom hh, hh.add, hh.mul]) (r.map O₁.norm) (x.map O₁.norm, O₁.zero))
theorem rPivot_map (rows : List (Row R₁)) :
    rPivot O₂ (rows.map (hRow h)) = hPiv h (rPivot O₁ rows) := by
  unfold rPivot
  rw [← hh.zero]
  exact foldl_map_hom' (hPiv h) (hRow h) (rPivStep O₁) (rPivStep O₂) (fun s r => by
    simp only [rPivStep, hPiv, hRow, headD_map_hom hh]
    rw [← hh.zero, hh.eqb]
    split_ifs <;> simp [hRow]) rows (false, ([], O₁.zero), [])
theorem rElim_map (p r : Row R₁) : rElim O₂ (hRow h p) (hRow h r) = hRow h (rElim O₁ p r) := by
  simp only [rElim, rFac, hRow, headD_map_hom hh, ← hh.norm, ← hh.inv, ← hh.mul, ← hh.sub,
    ← List.map_tail, rScale_map hh, rSub_map hh]
theorem rFwdStep_map (s : Bool × List (Row R₁) × List (Row R₁)) (b : Bool) :
    rFwdStep O₂ (hFwd h s) b = hFwd h (rFwdStep O₁ s b) := by
  unfold rFwdStep
  by_cases hs : s.1
  · simp only [hFwd, hs, if_true]
    rw [rPivot_map hh]
    unfold rFwdAux hPiv
    by_cases hp : (rPivot O₁ s.2.1).1
    · simp only [hp, if_true, hFwd, List.map_map, List.map_cons]
      congr 2
      apply List.map_congr_left
      intro r _
      exact rElim_map hh _ _
    · simp [hp, hFwd]
  · simp [hFwd, hs]
theorem rBackStep_map (x : List R₁) (p : Row R₁) :
    rBackStep O₂ (x.map h) (hRow h p) = (rBackStep O₁ x p).map h := by
  simp only [rBackStep, hRow, ← List.map_tail, rDot_map hh, headD_map_hom hh, ← hh.norm, ← hh.inv,
    ← hh.sub, ← hh.mul, List.map_cons]
theorem rAug_map (A : List (List R₁)) (b : List R₁) :
    rAug O₂ (A.map (List.map h)) (b.map h) = (rAug O₁ A b).map (hRow h) := by
  unfold rAug
  exact congrArg Prod.snd (foldl_map_hom' (fun s : List R₁ × List (Row R₁) =>
    (s.1.map h, s.2.map (hRow h))) (List.map h) (rAugStep O₁) (rAugStep O₂) (fun s row => by
      simp only [rAugStep, ← List.map_tail, map_norm_hom hh, headD_map_hom hh, List.map_append,
        List.map_cons, List.map_nil, hRow, hh.norm]) A (b, []))
theorem rFwd_map (n : ℕ) (rows : List (Row R₁)) :
    rFwd O₂ n (rows.map (hRow h)) = hFwd h (rFwd O₁ n rows) := by
  unfold rFwd
  have := foldl_map_hom' (hFwd h) (fun b : Bool => b) (rFwdStep O₁) (rFwdStep O₂)
    (fun s b => rFwdStep_map hh s b) (List.replicate n true) (true, rows, [])
  rw [List.map_id'] at this
  exact this
theorem rGauss_map (A : List (List R₁)) (b : List R₁) :
    rGauss O₂ (A.map (List.map h)) (b.map h) = ((rGauss O₁ A b).1, (rGauss O₁ A b).2.map h) := by
  unfold rGauss
  rw [rAug_map hh, List.length_map, rFwd_map hh]
  simp only [hFwd, Prod.mk.injEq, true_and]
  exact foldl_map_hom' (List.map h) (hRow h) (rBackStep O₁) (rBackStep O₂)
    (fun x p => rBackStep_map hh x p) _ []
end Map
end HypRecov.IMPL

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.ALG
open HypRecov.ALG HypRecov.IMPL
structure CRd (R : Type) where
  P0 : List ℕ
  cnt : List (List ℕ) → ℕ → ℕ → ℕ
  link : List (List ℕ) → ℕ → ℕ → List (R × R × R)
  pole : ℕ → R
  pt : ℕ → ℕ → ℕ → R
def CRd.ofIface {F : Type} (I : Iface F) : CRd F := ⟨I.P0, I.cnt, I.link, I.pole, I.pt⟩
def CRd.map {R₁ R₂ : Type} (h : R₁ → R₂) (C : CRd R₁) : CRd R₂ :=
  ⟨C.P0, C.cnt, fun D u v => (C.link D u v).map (fun t => (h t.1, h t.2.1, h t.2.2)),
    fun w => h (C.pole w), fun u v l => h (C.pt u v l)⟩
def mpowF (k : ℕ) : ℕ := (List.range k).foldl (fun m _ => if 2 * m < k then 2 * m else m) 1
theorem mpow_iter (k : ℕ) : ∀ i, (List.range i).foldl (fun m _ => if 2 * m < k then 2 * m else m) 1 =
    2 ^ min i (Nat.clog 2 k - 1)
  | 0 => by simp
  | i + 1 => by
    rw [List.range_succ, List.foldl_append, mpow_iter k i]
    simp only [List.foldl_cons, List.foldl_nil]
    have hc : ∀ j, 2 ^ j < k ↔ j < Nat.clog 2 k := fun j => (Nat.lt_clog_iff_pow_lt (by norm_num)).symm
    by_cases h : i < Nat.clog 2 k - 1
    · have h1 : 2 * 2 ^ min i (Nat.clog 2 k - 1) < k := by
        rw [min_eq_left h.le, ← pow_succ']; exact (hc _).2 (by omega)
      rw [if_pos h1, min_eq_left h.le, min_eq_left (by omega), pow_succ']
    · have h1 : ¬ 2 * 2 ^ min i (Nat.clog 2 k - 1) < k := by
        rw [min_eq_right (by omega), ← pow_succ', hc]; omega
      rw [if_neg h1, min_eq_right (by omega), min_eq_right (by omega)]
theorem mpowF_eq (k : ℕ) : mpowF k = Mpow k := by
  unfold mpowF Mpow
  rw [mpow_iter, min_eq_right]
  have : Nat.clog 2 k ≤ k := (Nat.clog_le_of_le_pow (Nat.lt_two_pow_self).le)
  omega
section Defs
variable {R : Type} (O : FOps R) (rr : ℕ → List (R × R) → Option (List R)) (C : CRd R)
def rAvail (k : ℕ) (D : List (List ℕ)) (u v : ℕ) : Bool :=
  decide (u ≠ v) && decide (lab C.P0 u ≠ lab C.P0 v) && decide (1 ≤ C.cnt D u v) &&
    decide (C.cnt D u v < mpowF k)
def rLink (D : List (List ℕ)) (u v : ℕ) : List (R × R × R) := C.link D (min u v) (max u v)
def rHasTag (D : List (List ℕ)) (u v : ℕ) (τ : R) : Bool :=
  (rLink C D u v).any (fun x => O.eqb x.1 τ)
def rCarB (k : ℕ) (D : List (List ℕ)) (τ : R) (u v : ℕ) : Bool :=
  decide (u < v) && (rAvail C k D u v && rHasTag O C D u v τ)
def rCount (n k : ℕ) (D : List (List ℕ)) (τ : R) : ℕ :=
  (List.range n).foldl (fun c u => c + (List.range n).countP (fun v => rCarB O C k D τ u v)) 0
def rCarRow (k : ℕ) (D : List (List ℕ)) (τ : R) (m : ℕ) (n u : ℕ) (acc : List (ℕ × ℕ)) :
    List (ℕ × ℕ) :=
  (List.range n).foldl (fun acc v => if rCarB O C k D τ u v && decide (acc.length < m) then
    acc ++ [(u, v)] else acc) acc
def rCarTake (n k : ℕ) (D : List (List ℕ)) (τ : R) (m : ℕ) : List (ℕ × ℕ) :=
  (List.range n).foldl (fun acc u => rCarRow O C k D τ m n u acc) []
def rKnown (n k : ℕ) (D : List (List ℕ)) (τ : R) : List ℕ :=
  (List.range n).filter (fun w => (List.range n).any (fun v => rCarB O C k D τ w v || rCarB O C k D τ v w))
def rG0 (D : List (List ℕ)) (p w : ℕ) : Bool :=
  decide (p ≠ w) && (decide (lab C.P0 p = lab C.P0 w) || decide (1 ≤ C.cnt D p w))
def rEnv (n k : ℕ) (D : List (List ℕ)) (τ : R) (Pτ : List ℕ) : List ℕ :=
  (List.range n).filter (fun w => Pτ.all (fun p => decide (p = w) || rG0 C D p w) &&
    !(Pτ.any (fun p => rAvail C k D p w && !rHasTag O C D p w τ)))
def rRec (D : List (List ℕ)) (τ : R) (f : ℕ × ℕ) : Option (R × R × R) :=
  (rLink C D f.1 f.2).find? (fun x => O.eqb x.1 τ)
def rPairPts (D : List (List ℕ)) (τ : R) (f : ℕ × ℕ) : List (R × R) :=
  if (rRec O C D τ f).isSome then
    [(C.pt f.1 f.2 0, ((rRec O C D τ f).getD (O.zero, O.zero, O.zero)).2.1),
     (C.pt f.1 f.2 1, ((rRec O C D τ f).getD (O.zero, O.zero, O.zero)).2.2)]
  else []
def rPts (D : List (List ℕ)) (τ : R) (cs : List (ℕ × ℕ)) : List (R × R) :=
  cs.flatMap (rPairPts O C D τ)
def rCauchy (a : R) (S : List ℕ) : R :=
  S.foldl (fun acc w => O.add acc (O.inv (O.sub a (C.pole w)))) O.zero
def rPtsU (Uτ : List ℕ) (pts : List (R × R)) : List (R × R) :=
  pts.map (fun p => (p.1, O.sub (rCauchy O C p.1 Uτ) p.2))
def rPtsP (Pτ : List ℕ) (pts : List (R × R)) : List (R × R) :=
  pts.map (fun p => (p.1, O.sub p.2 (rCauchy O C p.1 Pτ)))
def rRecon (r : ℕ) (Pτ Uτ : List ℕ) (pts : List (R × R)) : Option (List ℕ) :=
  if Uτ.length - r ≤ r - Pτ.length then
    if (rr (Uτ.length - r) (rPtsU O C Uτ pts)).isSome then
      some (Uτ.filter (fun w =>
        !(O.eqb (rEval O ((rr (Uτ.length - r) (rPtsU O C Uτ pts)).getD []) (C.pole w)) O.zero)))
    else none
  else
    if (rr (r - Pτ.length) (rPtsP O C Pτ pts)).isSome then
      some (Uτ.filter (fun w => Pτ.contains w ||
        O.eqb (rEval O ((rr (r - Pτ.length) (rPtsP O C Pτ pts)).getD []) (C.pole w)) O.zero))
    else none
def rPtsT (n r k : ℕ) (D : List (List ℕ)) (τ : R) : List (R × R) :=
  rPts O C D τ (rCarTake O C n k D τ r)
def rRecT (n r k : ℕ) (D : List (List ℕ)) (τ : R) : Option (List ℕ) :=
  rRecon O rr C r (rKnown O C n k D τ) (rEnv O C n k D τ (rKnown O C n k D τ)) (rPtsT O C n r k D τ)
def rDecodeTag (n r k : ℕ) (P : List ℕ) (D : List (List ℕ)) (τ : R) : Option (List ℕ) :=
  if 2 * min (r - (rKnown O C n k D τ).length) ((rEnv O C n k D τ (rKnown O C n k D τ)).length - r) ≤
      2 * rCount O C n k D τ then
    if (rRecT O rr C n r k D τ).isSome && (spansB P ((rRecT O rr C n r k D τ).getD []) &&
        decide (((rRecT O rr C n r k D τ).getD []).length = r)) then rRecT O rr C n r k D τ
    else none
  else none
def rComplStep (n r k : ℕ) (P : List ℕ) (D : List (List ℕ)) : Option (List ℕ) :=
  (List.range n).findSome? (fun u => (List.range n).findSome? (fun v =>
    if decide (u < v) && rAvail C k D u v then
      (rLink C D u v).findSome? (fun x => rDecodeTag O rr C n r k P D x.1)
    else none))
end Defs
end HypRecov.IMPL.ALG

end



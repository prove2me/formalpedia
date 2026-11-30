-- Prove2me | Definitions.hex_a7.hex_90.Def_HRC_CACHE2
-- name    : HRC_CACHE2
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T17:05:08.509976+00:00
-- url     : https://prove2.me/theorems/a790bff4-1abb-588f-aec4-1c7c163ff27e
-- title:
--   Hypergraph recovery library, part CACHE2 (CACHE)
-- statement:
--   Part `HRC_CACHE2` of the Lean library behind the formalization of the main theorem (Theorem 1.1) of *Hypergraph Recovery from Anonymous Projection Streams* (Zhang, Chen, Shen; STOC 2027). The library implements the paper's linear sketches and decoders as explicit, computable algorithms on lists, bits and naturals, and proves their correctness, resource bounds and success probabilities. This file contains only definitions and fully proved lemmas (no axioms, no `sorry`).
--
--   Modules contained in this part, in dependency order (each in its own `section`):
--
--   - `Solutions.CACHE.AGMP`: CACHE / AGMP — the AGM forest sketch with payload rows (forest edges carry scalar and payload)
--
--   - `Solutions.CACHE.ASBox`: CACHE / ASBox — the sampled-certificate box (Assadi–Shah grouped colourings + AGM forests with payload on every colour class)
--
--   - `Solutions.CACHE.ASReg`: CACHE / ASReg — the registers of `asBox` read back as AGM's vertex sketches
--
--   - `Solutions.CACHE.ASProof`: CACHE / ASProof — `BoxSpec` of the sampled-certificate box `asBox` (Assadi–Shah `as_cert` + AGM payload forests `forestP_bad_le`)
--
--   - `Solutions.CACHE.ASSpec`: CACHE / ASSpec — **`BoxSpec` of the sampled-certificate box**
--
--   It builds on the parts `HRC_AGM1`, `HRC_CACHE1`.
-- source:
--   Zhang–Chen–Shen, Hypergraph Recovery from Anonymous Projection Streams, STOC 2027 #167, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/167.pdf;

import Mathlib
import Definitions.hex_30.hex_bd.Def_HRC_AGM1
import Definitions.hex_78.hex_18.Def_HRC_CACHE1

section
open PunctSketch
namespace HypRecov.CACHE
open HypRecov.GF HypRecov.PR HypRecov.AGM
variable {p : ℕ} {V : Type} [AddCommGroup V]
abbrev PRegs (V : Type) := List (List (List V))
def pregAt (r : PRegs V) (φ ρ j : ℕ) : V := ((r.getD φ []).getD ρ []).getD j 0
def incP (n : ℕ) (U : List ℕ) (Y : ℕ → ℕ → V) (a : ℕ) (i : ℕ) : V :=
  if i / n < i % n ∧ i / n ∈ U ∧ i % n ∈ U then
    (if a = i / n then Y (i / n) (i % n) else if a = i % n then -Y (i / n) (i % n) else 0)
  else 0
def vertexPRegs (n l L B : ℕ) (U : List ℕ) (Y : ℕ → ℕ → V) (seeds : List (List (List Bool)))
    (a : ℕ) : PRegs V :=
  (List.range L).map fun φ => (List.range B).map fun ρ =>
    (List.range (d l + 1)).map fun j => payloadRow l (n * n) (seedAt seeds φ ρ) (incP n U Y a) j
def compRowsP (p l : ℕ) (U : List ℕ) (regs : List (Regs p)) (pregs : List (PRegs V)) (C : List ℕ)
    (φ ρ : ℕ) : List (Tri p × V) :=
  (List.range (d l + 1)).map fun j =>
    ((((U.zip regs).filter (fun q => C.contains q.1)).map (fun q => regAt q.2 φ ρ j)).sum,
     (((U.zip pregs).filter (fun q => C.contains q.1)).map (fun q => pregAt q.2 φ ρ j)).sum)
def repDecodeP (p N l B : ℕ) (seeds : List (List Bool)) (rows : ℕ → List (Tri p × V)) :
    Option (ℕ × ZMod p × V) :=
  (List.range B).findSome? (fun ρ => sampDecodeP p N l (seeds.getD ρ []) (rows ρ))
def compQueryP (p n l B : ℕ) (U : List ℕ) (seeds : List (List (List Bool))) (regs : List (Regs p))
    (pregs : List (PRegs V)) (φ : ℕ) (C : List ℕ) : Option ((ℕ × ℕ) × ZMod p × V) :=
  (repDecodeP p (n * n) l B (seeds.getD φ []) (compRowsP p l U regs pregs C φ)).map
    (fun r => ((r.1 / n, r.1 % n), if C.contains (r.1 / n) then (r.2.1, r.2.2) else (-r.2.1, -r.2.2)))
def logP {α : Type} (U : List ℕ) (L : ℕ) (q : ℕ → List ℕ → Option ((ℕ × ℕ) × α)) :
    List ((ℕ × ℕ) × α) :=
  (List.range L).flatMap fun φ =>
    (parts (boruvka U φ (fun ψ C => (q ψ C).map Prod.fst)).1).filterMap (q φ)
def forestDecodeP (p n l L B : ℕ) (U : List ℕ) (seeds : List (List (List Bool)))
    (regs : List (Regs p)) (pregs : List (PRegs V)) : List ((ℕ × ℕ) × ZMod p × V) :=
  let q := compQueryP p n l B U seeds regs pregs
  let lg := logP U L q
  (boruvka U L (fun ψ C => (q ψ C).map Prod.fst)).2.filterMap
    (fun e => lg.find? (fun o => o.1 == e))
def ForestPOK (U : List ℕ) (W : ℕ → ℕ → ZMod p) (Y : ℕ → ℕ → V)
    (out : List ((ℕ × ℕ) × ZMod p × V)) : Prop :=
  IsSpanningForest (sAdj U W) U (out.map Prod.fst) ∧
    ∀ o ∈ out, o.1.1 < o.1.2 ∧ o.2.1 = W o.1.1 o.1.2 ∧ o.2.2 = Y o.1.1 o.1.2
def xCP (n : ℕ) (U : List ℕ) (Y : ℕ → ℕ → V) (C : List ℕ) (i : ℕ) : V :=
  ((U.filter (fun u => C.contains u)).map (fun v => incP n U Y v i)).sum
theorem xCP_eq (n : ℕ) (U : List ℕ) (hU : U.Nodup) (Y : ℕ → ℕ → V) (C : List ℕ) (i : ℕ) :
    xCP n U Y C i = if i / n < i % n ∧ i / n ∈ U ∧ i % n ∈ U then
      (if i / n ∈ C then Y (i / n) (i % n) else 0) - (if i % n ∈ C then Y (i / n) (i % n) else 0)
      else 0 := by
  unfold xCP incP
  set l := U.filter (fun u => C.contains u)
  have hl : l.Nodup := hU.filter _
  have hmem : ∀ a ∈ U, (a ∈ l ↔ a ∈ C) := by
    intro a ha; simp [l, ha]
  by_cases hc : i / n < i % n ∧ i / n ∈ U ∧ i % n ∈ U
  · rw [if_pos hc]
    simp only [hc, and_self, if_true]
    have hab : i / n ≠ i % n := hc.1.ne
    have : ∀ v, (if v = i / n then Y (i / n) (i % n) else if v = i % n then -Y (i / n) (i % n) else 0)
        = (if v = i / n then Y (i / n) (i % n) else 0) + (if v = i % n then -Y (i / n) (i % n) else 0) := by
      intro v; by_cases h1 : v = i / n
      · subst h1; simp [hab]
      · simp [h1]
    simp_rw [this]
    rw [List.sum_map_add, sum_ite_eq_nodup l hl, sum_ite_eq_nodup l hl]
    have h1 := hmem _ hc.2.1
    have h2 := hmem _ hc.2.2
    by_cases a1 : i / n ∈ C <;> by_cases a2 : i % n ∈ C <;> simp [h1, h2, a1, a2, sub_eq_add_neg]
  · rw [if_neg hc]; simp [hc]
theorem xCP_zero (n : ℕ) (U : List ℕ) (hU : U.Nodup) (W : ℕ → ℕ → ZMod p) (Y : ℕ → ℕ → V)
    (hY : ∀ u v, W u v = 0 → Y u v = 0) (C : List ℕ) (i : ℕ) (h : xC n U W C i = 0) :
    xCP n U Y C i = 0 := by
  rw [xC_eq n U hU] at h
  rw [xCP_eq n U hU]
  by_cases hW : W (i / n) (i % n) = 0
  · rw [hY _ _ hW]; simp
  · split_ifs at h ⊢ <;> simp_all
theorem pregAt_vertexPRegs (n l L B : ℕ) (U : List ℕ) (Y : ℕ → ℕ → V)
    (seeds : List (List (List Bool))) (a φ ρ j : ℕ) (hφ : φ < L) (hρ : ρ < B) (hj : j < d l + 1) :
    pregAt (vertexPRegs n l L B U Y seeds a) φ ρ j =
      payloadRow l (n * n) (seedAt seeds φ ρ) (incP n U Y a) j := by
  unfold pregAt vertexPRegs
  rw [getD_map_range' _ _ _ _ hφ, getD_map_range' _ _ _ _ hρ, getD_map_range' _ _ _ _ hj]
theorem compRowsP_eq (p n l L B : ℕ) (U : List ℕ) (W : ℕ → ℕ → ZMod p) (Y : ℕ → ℕ → V)
    (seeds : List (List (List Bool))) (C : List ℕ) (φ ρ : ℕ) (hφ : φ < L) (hρ : ρ < B) :
    compRowsP p l U (U.map (vertexRegs p n l L B U W seeds)) (U.map (vertexPRegs n l L B U Y seeds))
      C φ ρ = measRowsP p l (n * n) (seedAt seeds φ ρ) (xC n U W C) (xCP n U Y C) := by
  unfold compRowsP measRowsP
  apply List.map_congr_left
  intro j hj
  rw [List.mem_range] at hj
  rw [zip_map_filter U _ (fun u => C.contains u) (fun r => regAt r φ ρ j) (rfl : ℕ = ℕ),
    zip_map_filter U _ (fun u => C.contains u) (fun r => pregAt r φ ρ j) (rfl : ℕ = ℕ)]
  rw [List.map_congr_left (fun u _ => regAt_vertexRegs p n l L B U W seeds u φ ρ j hφ hρ hj),
    List.map_congr_left (fun u _ => pregAt_vertexPRegs n l L B U Y seeds u φ ρ j hφ hρ hj)]
  rw [meas_list_sum, payloadRow_list_sum]
  rfl
def scalR (p n l B Bz : ℕ) (U : List ℕ) (W : ℕ → ℕ → ZMod p) (c : Fin B → SCoin l Bz)
    (C : List ℕ) : Option (ℕ × ZMod p) :=
  repDecode p (n * n) l B (repSeeds c)
    (fun ρ => measRows p l (n * n) ((repSeeds c).getD ρ []) (xC n U W C))
def GoodRP [Fact p.Prime] (n l B Bz : ℕ) (U : List ℕ) (W : ℕ → ℕ → ZMod p) (C : List ℕ)
    (c : Fin B → SCoin l Bz) : Prop :=
  GoodR (n * n) (xC n U W C) (scalR p n l B Bz U W c C) ∧
    ∀ ρ : Fin B, ∀ j ∈ Finset.range (d l + 1), ¬ Wrong l (n * n) (xC n U W C) (seedBits (c ρ)) j
theorem compQueryP_eq [Fact p.Prime] (n l L B Bz : ℕ) (U : List ℕ) (hU : U.Nodup)
    (W : ℕ → ℕ → ZMod p) (Y : ℕ → ℕ → V) (hY : ∀ u v, W u v = 0 → Y u v = 0)
    (ω : Fin L → Fin B → SCoin l Bz) (φ : ℕ) (hφ : φ < L) (C : List ℕ)
    (hW : ∀ ρ : Fin B, ∀ j ∈ Finset.range (d l + 1),
      ¬ Wrong l (n * n) (xC n U W C) (seedBits (ω ⟨φ, hφ⟩ ρ)) j) :
    compQueryP p n l B U (forestSeeds ω) (U.map (vertexRegs p n l L B U W (forestSeeds ω)))
      (U.map (vertexPRegs n l L B U Y (forestSeeds ω))) φ C =
    (scalR p n l B Bz U W (ω ⟨φ, hφ⟩) C).map (fun r => ((r.1 / n, r.1 % n),
      if C.contains (r.1 / n) then (r.2, xCP n U Y C r.1) else (-r.2, -xCP n U Y C r.1))) := by
  unfold compQueryP repDecodeP scalR repDecode
  have hs : (forestSeeds ω).getD φ [] = repSeeds (ω ⟨φ, hφ⟩) := getD_ofFn _ _ _ hφ
  rw [hs]
  rw [findSome_congr (List.range B) _ (fun ρ => (sampDecode p (n * n) l
      ((repSeeds (ω ⟨φ, hφ⟩)).getD ρ []) (measRows p l (n * n) ((repSeeds (ω ⟨φ, hφ⟩)).getD ρ [])
        (xC n U W C))).map (fun q => (q.1, q.2, xCP n U Y C q.1))) ?_]
  · rw [findSome_map_option, Option.map_map]; rfl
  · intro ρ hρ
    rw [List.mem_range] at hρ
    rw [compRowsP_eq p n l L B U W Y _ C φ ρ hφ hρ, seedAt, hs]
    apply sampDecodeP_eq
    · exact fun i h => xCP_zero n U hU W Y hY C i h
    · intro j hj
      rw [repSeeds, getD_ofFn _ _ _ hρ]
      exact hW ⟨ρ, hρ⟩ j (Finset.mem_range.mpr hj)
theorem compQueryP_fst [Fact p.Prime] (n l L B Bz : ℕ) (U : List ℕ) (hU : U.Nodup)
    (W : ℕ → ℕ → ZMod p) (Y : ℕ → ℕ → V) (hY : ∀ u v, W u v = 0 → Y u v = 0)
    (ω : Fin L → Fin B → SCoin l Bz) (φ : ℕ) (hφ : φ < L) (C : List ℕ)
    (hW : ∀ ρ : Fin B, ∀ j ∈ Finset.range (d l + 1),
      ¬ Wrong l (n * n) (xC n U W C) (seedBits (ω ⟨φ, hφ⟩ ρ)) j) :
    (compQueryP p n l B U (forestSeeds ω) (U.map (vertexRegs p n l L B U W (forestSeeds ω)))
      (U.map (vertexPRegs n l L B U Y (forestSeeds ω))) φ C).map Prod.fst =
    qOf p n l L B Bz U W ω φ C := by
  rw [compQueryP_eq n l L B Bz U hU W Y hY ω φ hφ C hW, qOf, dif_pos hφ, phaseQuery, Option.map_map]
  rfl
def GoodO (W : ℕ → ℕ → ZMod p) (Y : ℕ → ℕ → V) (o : (ℕ × ℕ) × ZMod p × V) : Prop :=
  o.1.1 < o.1.2 ∧ o.2.1 = W o.1.1 o.1.2 ∧ o.2.2 = Y o.1.1 o.1.2
theorem good_of_compQueryP [Fact p.Prime] (n l L B Bz : ℕ) (U : List ℕ) (hU : U.Nodup)
    (W : ℕ → ℕ → ZMod p) (Y : ℕ → ℕ → V) (hY : ∀ u v, W u v = 0 → Y u v = 0)
    (ω : Fin L → Fin B → SCoin l Bz) (φ : ℕ) (hφ : φ < L) (C : List ℕ)
    (hg : GoodRP n l B Bz U W C (ω ⟨φ, hφ⟩)) (o : (ℕ × ℕ) × ZMod p × V)
    (ho : compQueryP p n l B U (forestSeeds ω) (U.map (vertexRegs p n l L B U W (forestSeeds ω)))
      (U.map (vertexPRegs n l L B U Y (forestSeeds ω))) φ C = some o) : GoodO W Y o := by
  rw [compQueryP_eq n l L B Bz U hU W Y hY ω φ hφ C hg.2] at ho
  obtain ⟨⟨i, a⟩, hr, rfl⟩ := Option.map_eq_some_iff.mp ho
  obtain ⟨_, hx, rfl⟩ := hg.1.1 i a hr
  obtain ⟨⟨hlt, hu, hv⟩, _, hC⟩ := (xC_ne_zero_iff n U hU W C i).mp hx
  have e1 := xC_eq n U hU W C i
  have e2 := xCP_eq n U hU Y C i
  rw [if_pos ⟨hlt, hu, hv⟩] at e1 e2
  unfold GoodO
  simp only
  by_cases ha : i / n ∈ C
  · have hb : i % n ∉ C := hC.mp ha
    simp only [ha, hb, if_true, if_false, sub_zero] at e1 e2
    simp [ha, hlt, e1, e2]
  · have hb : i % n ∈ C := by tauto
    simp only [ha, hb, if_true, if_false, zero_sub] at e1 e2
    simp [ha, hlt, e1, e2]
theorem phase_congr' (q q' : List ℕ → Option (ℕ × ℕ)) (s : List (ℕ × ℕ) × List (ℕ × ℕ))
    (h : ∀ C ∈ parts s.1, q C = q' C) : phase q s = phase q' s := by
  unfold phase; rw [List.filterMap_congr h]
theorem boruvka_congr_parts (U : List ℕ) (q q' : ℕ → List ℕ → Option (ℕ × ℕ)) (L : ℕ)
    (h : ∀ φ < L, ∀ C ∈ parts (boruvka U φ q').1, q φ C = q' φ C) :
    ∀ φ ≤ L, boruvka U φ q = boruvka U φ q' := by
  intro φ hφ
  induction φ with
  | zero => rfl
  | succ φ ih =>
    rw [boruvka_succ, boruvka_succ, ih (by omega)]
    exact phase_congr' _ _ _ (h φ (by omega))
theorem mem_foldl_addEdge (es : List (ℕ × ℕ)) (s : List (ℕ × ℕ) × List (ℕ × ℕ)) (e : ℕ × ℕ)
    (he : e ∈ (es.foldl addEdge s).2) : e ∈ s.2 ∨ e ∈ es := by
  induction es generalizing s with
  | nil => left; simpa using he
  | cons a es ih =>
    rw [List.foldl_cons] at he
    rcases ih _ he with h | h
    · unfold addEdge at h
      split_ifs at h
      · left; exact h
      · simp only [List.mem_append, List.mem_singleton] at h
        rcases h with h | h
        · left; exact h
        · right; simp [h]
    · right; simp [h]
theorem logP_succ {α : Type} (U : List ℕ) (L : ℕ) (q : ℕ → List ℕ → Option ((ℕ × ℕ) × α)) :
    logP U (L + 1) q = logP U L q ++
      (parts (boruvka U L (fun ψ C => (q ψ C).map Prod.fst)).1).filterMap (q L) := by
  unfold logP
  rw [List.range_succ, List.flatMap_append]
  simp
theorem boruvka_edges_logged {α : Type} (U : List ℕ) (q : ℕ → List ℕ → Option ((ℕ × ℕ) × α))
    (L : ℕ) : ∀ e ∈ (boruvka U L (fun ψ C => (q ψ C).map Prod.fst)).2, ∃ o ∈ logP U L q, o.1 = e := by
  induction L with
  | zero => intro e he; simp [boruvka_zero, initSt] at he
  | succ L ih =>
    intro e he
    rw [boruvka_succ, phase] at he
    rw [logP_succ]
    rcases mem_foldl_addEdge _ _ e he with h | h
    · obtain ⟨o, ho, rfl⟩ := ih e h
      exact ⟨o, List.mem_append_left _ ho, rfl⟩
    · obtain ⟨C, hC, hCe⟩ := List.mem_filterMap.mp h
      obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.mp hCe
      exact ⟨o, List.mem_append_right _ (List.mem_filterMap.mpr ⟨C, hC, ho⟩), rfl⟩
theorem filterMap_find_fst {α : Type} (F : List (ℕ × ℕ)) (lg : List ((ℕ × ℕ) × α))
    (h : ∀ e ∈ F, ∃ o ∈ lg, o.1 = e) :
    (F.filterMap (fun e => lg.find? (fun o => o.1 == e))).map Prod.fst = F := by
  induction F with
  | nil => rfl
  | cons e F ih =>
    obtain ⟨o, ho, hoe⟩ := h e List.mem_cons_self
    have hs : (lg.find? (fun o => o.1 == e)).isSome := List.find?_isSome.mpr ⟨o, ho, by simp [hoe]⟩
    obtain ⟨o', ho'⟩ := Option.isSome_iff_exists.mp hs
    have h1 := List.find?_some ho'
    rw [List.filterMap_cons, ho']
    simp only [List.map_cons]
    rw [ih (fun e' he' => h e' (List.mem_cons_of_mem _ he'))]
    simp only [beq_iff_eq] at h1
    rw [h1]
theorem forestPOK_of_good [Fact p.Prime] (n l L B Bz : ℕ) (U : List ℕ) (hU : U.Nodup)
    (hUn : ∀ u ∈ U, u < n) (W : ℕ → ℕ → ZMod p) (Y : ℕ → ℕ → V)
    (hY : ∀ u v, W u v = 0 → Y u v = 0) (hL : U.length < 2 ^ L) (ω : Fin L → Fin B → SCoin l Bz)
    (hgood : ∀ φ (hφ : φ < L), ∀ C ∈ parts (boruvka U φ (qOf p n l L B Bz U W ω)).1,
      GoodRP n l B Bz U W C (ω ⟨φ, hφ⟩)) :
    ForestPOK U W Y (forestDecodeP p n l L B U (forestSeeds ω)
        (U.map (vertexRegs p n l L B U W (forestSeeds ω)))
        (U.map (vertexPRegs n l L B U Y (forestSeeds ω)))) := by
  classical
  set qP := compQueryP p n l B U (forestSeeds ω) (U.map (vertexRegs p n l L B U W (forestSeeds ω)))
        (U.map (vertexPRegs n l L B U Y (forestSeeds ω))) with hqP
  have hbor : ∀ φ ≤ L, boruvka U φ (fun ψ C => (qP ψ C).map Prod.fst) =
      boruvka U φ (qOf p n l L B Bz U W ω) :=
    boruvka_congr_parts U _ _ L (fun φ hφ C hC =>
      compQueryP_fst n l L B Bz U hU W Y hY ω φ hφ C (hgood φ hφ C hC).2)
  have hlog : ∀ o ∈ logP U L qP, GoodO W Y o := by
    intro o ho
    unfold logP at ho
    obtain ⟨φ, hφ, ho⟩ := List.mem_flatMap.mp ho
    rw [List.mem_range] at hφ
    obtain ⟨C, hC, hCo⟩ := List.mem_filterMap.mp ho
    rw [hbor φ hφ.le] at hC
    exact good_of_compQueryP n l L B Bz U hU W Y hY ω φ hφ C (hgood φ hφ C hC) o hCo
  have hspan : IsSpanningForest (sAdj U W) U (boruvka U L (qOf p n l L B Bz U W ω)).2 := by
    apply boruvka_spanning hU (fun u v h => ⟨h.1, h.2.1⟩) (sAdj_symm U W) _ L hL
    intro φ hφ C hC
    rw [qOf, dif_pos hφ]
    exact goodQ_of_goodR n U hU hUn W C _ (hgood φ hφ C hC).1
  have hedges := boruvka_edges_logged U qP L
  rw [hbor L le_rfl] at hedges
  show ForestPOK U W Y ((boruvka U L (fun ψ C => (qP ψ C).map Prod.fst)).2.filterMap
    (fun e => (logP U L qP).find? (fun o => o.1 == e)))
  rw [hbor L le_rfl]
  refine ⟨?_, ?_⟩
  · rw [filterMap_find_fst _ _ hedges]; exact hspan
  · intro o ho
    obtain ⟨e, _, he⟩ := List.mem_filterMap.mp ho
    exact hlog o (List.mem_of_find?_eq_some he)
theorem coinProb_not_goodRP [Fact p.Prime] (n l B Bz : ℕ) (U : List ℕ) (W : ℕ → ℕ → ZMod p)
    (C : List ℕ) (hN : n * n ≤ p) (h4 : 4 * (n * n) ≤ 2 ^ d l) (hz : p ≤ 2 ^ Bz) :
    coinProb (fun c : Fin B → SCoin l Bz => ¬ GoodRP n l B Bz U W C c) ≤
      (13 / 16 : ℝ) ^ B + 2 * (B * ((d l + 1) * (2 * (n * n : ℕ) / p))) := by
  have hsub : ∀ c : Fin B → SCoin l Bz, ¬ GoodRP n l B Bz U W C c →
      ¬ GoodR (n * n) (xC n U W C) (scalR p n l B Bz U W c C) ∨
      ∃ ρ : Fin B, ∃ j ∈ Finset.range (d l + 1), Wrong l (n * n) (xC n U W C) (seedBits (c ρ)) j := by
    intro c h
    unfold GoodRP at h
    by_contra hc
    push Not at hc
    exact h ⟨hc.1, fun ρ j hj => hc.2 ρ j hj⟩
  refine (coinProb_mono hsub).trans ((coinProb_or_le _ _).trans ?_)
  have h1 : coinProb (fun c : Fin B → SCoin l Bz =>
      ¬ GoodR (n * n) (xC n U W C) (scalR p n l B Bz U W c C)) ≤
      (13 / 16 : ℝ) ^ B + B * ((d l + 1) * (2 * (n * n : ℕ) / p)) :=
    coinProb_rep_bad l (n * n) Bz B hN h4 hz (xC n U W C)
  have h2 : coinProb (fun c : Fin B → SCoin l Bz => ∃ ρ : Fin B, ∃ j ∈ Finset.range (d l + 1),
      Wrong l (n * n) (xC n U W C) (seedBits (c ρ)) j) ≤
      B * ((d l + 1) * (2 * (n * n : ℕ) / p)) := by
    refine (coinProb_exists_le (fun (ρ : Fin B) (c : Fin B → SCoin l Bz) =>
      ∃ j ∈ Finset.range (d l + 1), Wrong l (n * n) (xC n U W C) (seedBits (c ρ)) j)).trans ?_
    calc ∑ ρ : Fin B, coinProb (fun c : Fin B → SCoin l Bz =>
          ∃ j ∈ Finset.range (d l + 1), Wrong l (n * n) (xC n U W C) (seedBits (c ρ)) j)
        ≤ ∑ _ρ : Fin B, ((d l + 1) * (2 * (n * n : ℕ) / p) : ℝ) := by
          apply Finset.sum_le_sum; intro ρ _
          rw [coinProb_pi_coord ρ (fun c => ∃ j ∈ Finset.range (d l + 1),
            Wrong l (n * n) (xC n U W C) (seedBits c) j)]
          exact coinProb_some_wrong_le l (n * n) Bz hN hz _
      _ = _ := by simp
  linarith
def PhaseBadP [Fact p.Prime] (n l B Bz : ℕ) (U : List ℕ) (W : ℕ → ℕ → ZMod p) (Ps : List (List ℕ))
    (c : Fin B → SCoin l Bz) : Prop :=
  ∃ C ∈ Ps.take U.length, ¬ GoodRP n l B Bz U W C c
theorem forestP_bad_le [hp : Fact p.Prime] (n l L B Bz : ℕ) (U : List ℕ) (hU : U.Nodup)
    (hUn : ∀ u ∈ U, u < n) (W : ℕ → ℕ → ZMod p) (Y : ℕ → ℕ → V) (hY : ∀ u v, W u v = 0 → Y u v = 0)
    (hN : n * n ≤ p) (h4 : 4 * (n * n) ≤ 2 ^ d l) (hz : p ≤ 2 ^ Bz) (hL : U.length < 2 ^ L) :
    coinProb (fun ω : Fin L → Fin B → SCoin l Bz =>
      ¬ ForestPOK U W Y (forestDecodeP p n l L B U (forestSeeds ω)
        (U.map (vertexRegs p n l L B U W (forestSeeds ω)))
        (U.map (vertexPRegs n l L B U Y (forestSeeds ω))))) ≤
      L * (U.length * ((13 / 16 : ℝ) ^ B + 2 * (B * ((d l + 1) * (2 * (n * n : ℕ) / p))))) := by
  classical
  set δ : ℝ := (13 / 16 : ℝ) ^ B + 2 * (B * ((d l + 1) * (2 * (n * n : ℕ) / p))) with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hsub : ∀ ω : Fin L → Fin B → SCoin l Bz,
      ¬ ForestPOK U W Y (forestDecodeP p n l L B U (forestSeeds ω)
        (U.map (vertexRegs p n l L B U W (forestSeeds ω)))
        (U.map (vertexPRegs n l L B U Y (forestSeeds ω)))) →
      ∃ φ : Fin L, PhaseBadP n l B Bz U W (parts (boruvka U φ (qOf p n l L B Bz U W ω)).1) (ω φ) := by
    intro ω hbad
    by_contra hc
    push Not at hc
    apply hbad
    apply forestPOK_of_good n l L B Bz U hU hUn W Y hY hL ω
    intro φ hφ C hC
    have hlen : (parts (boruvka U φ (qOf p n l L B Bz U W ω)).1).length ≤ U.length := by
      refine (parts_length_le _).trans (le_of_eq ?_)
      have := congrArg List.length (boruvka_fst U φ (qOf p n l L B Bz U W ω))
      rwa [List.length_map] at this
    have hC' : C ∈ (parts (boruvka U φ (qOf p n l L B Bz U W ω)).1).take U.length := by
      rwa [List.take_of_length_le hlen]
    have := hc ⟨φ, hφ⟩
    unfold PhaseBadP at this
    push Not at this
    exact this C hC'
  refine (coinProb_mono (fun ω h => hsub ω h)).trans ?_
  refine (coinProb_exists_le (fun (φ : Fin L) (ω : Fin L → Fin B → SCoin l Bz) =>
    PhaseBadP n l B Bz U W (parts (boruvka U φ (qOf p n l L B Bz U W ω)).1) (ω φ))).trans ?_
  have hphase : ∀ φ : Fin L, coinProb (fun ω : Fin L → Fin B → SCoin l Bz =>
      PhaseBadP n l B Bz U W (parts (boruvka U φ (qOf p n l L B Bz U W ω)).1) (ω φ)) ≤
        U.length * δ := by
    intro φ
    apply coinProb_pi_fiber φ (fun ω => parts (boruvka U φ (qOf p n l L B Bz U W ω)).1)
      (E := PhaseBadP n l B Bz U W)
    · intro ω c
      show parts (boruvka U φ (qOf p n l L B Bz U W (Function.update ω φ c))).1 =
        parts (boruvka U φ (qOf p n l L B Bz U W ω)).1
      rw [boruvka_congr U φ (qOf p n l L B Bz U W (Function.update ω φ c)) (qOf p n l L B Bz U W ω)
        (fun ψ hψ => ?_)]
      unfold qOf
      rw [dif_pos (by omega : ψ < L), dif_pos (by omega : ψ < L)]
      rw [Function.update_of_ne (by intro h; rw [Fin.ext_iff] at h; simp at h; omega)]
    · positivity
    · intro Ps
      refine (coinProb_exists_list_le (Ps.take U.length) (fun C (c : Fin B → SCoin l Bz) =>
        ¬ GoodRP n l B Bz U W C c)).trans ?_
      have hb : ∀ C, coinProb (fun c : Fin B → SCoin l Bz => ¬ GoodRP n l B Bz U W C c) ≤ δ :=
        fun C => coinProb_not_goodRP n l B Bz U W C hN h4 hz
      calc ((Ps.take U.length).map _).sum ≤ ((Ps.take U.length).map (fun _ => δ)).sum :=
            List.sum_le_sum (fun C _ => hb C)
        _ = (Ps.take U.length).length * δ := by simp
        _ ≤ U.length * δ := by
            gcongr
            exact_mod_cast List.length_take_le _ _
  calc ∑ φ : Fin L, _ ≤ ∑ _φ : Fin L, (U.length * δ : ℝ) := Finset.sum_le_sum (fun φ _ => hphase φ)
    _ = L * (U.length * δ) := by simp
end HypRecov.CACHE

end
section
namespace HypRecov.CACHE
open HypRecov.GF HypRecov.PR HypRecov.AGM
variable {F : Type} [Field F] [DecidableEq F]
section Defs
variable (n m h LA Lg Bq l Bz : ℕ)
abbrev ACoin := Fin Lg → Fin Bq → SCoin l Bz
def colAt (ω : Fin LA → Fin n → Fin h) (g v : ℕ) : ℕ :=
  if hg : g < LA then (if hv : v < n then ((ω ⟨g, hg⟩ ⟨v, hv⟩ : Fin h) : ℕ) else 0) else 0
def sampL (ω : Fin LA → Fin n → Fin h) (g c : ℕ) : List ℕ :=
  (List.range n).filter (fun v => colAt n h LA ω g v = c)
def seedsAt (σ : Fin LA → Fin h → ACoin Lg Bq l Bz) (g c : ℕ) : List (List (List Bool)) :=
  if hg : g < LA then (if hc : c < h then forestSeeds (σ ⟨g, hg⟩ ⟨c, hc⟩) else []) else []
def ixR (g a φ ρ j : ℕ) : ℕ := (((g * n + a) * Lg + φ) * Bq + ρ) * (d l + 1) + j
def ixS (g a φ ρ j t : ℕ) : ℕ := ixR n Lg Bq l g a φ ρ j * 3 + t
def ixP (g a φ ρ j t : ℕ) : ℕ := ixR n Lg Bq l g a φ ρ j * m + t
def unR (i : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  (i / (d l + 1) / Bq / Lg / n, i / (d l + 1) / Bq / Lg % n, i / (d l + 1) / Bq % Lg,
    i / (d l + 1) % Bq, i % (d l + 1))
def sgnU {R : Type} [Ring R] (U : List ℕ) (a : ℕ) (f : ℕ × ℕ) : R :=
  if f.1 < f.2 ∧ f.1 ∈ U ∧ f.2 ∈ U then (if a = f.1 then 1 else if a = f.2 then -1 else 0) else 0
def triAt {p : ℕ} (x : Tri p) (t : ℕ) : ZMod p := if t = 0 then x.1 else if t = 1 then x.2.1 else x.2.2
def coefS (p : ℕ) (ω : Fin LA → Fin n → Fin h) (σ : Fin LA → Fin h → ACoin Lg Bq l Bz)
    (g a φ ρ j t : ℕ) (f : ℕ × ℕ) : ZMod p :=
  if g < LA ∧ a < n then
    sgnU (sampL n h LA ω g (colAt n h LA ω g a)) a f *
      triAt (coef p l (seedAt (seedsAt h LA Lg Bq l Bz σ g (colAt n h LA ω g a)) φ ρ) (f.1 * n + f.2) j) t
  else 0
def coefP (ω : Fin LA → Fin n → Fin h) (σ : Fin LA → Fin h → ACoin Lg Bq l Bz)
    (g a φ ρ j : ℕ) (f : ℕ × ℕ) : F :=
  if g < LA ∧ a < n then
    sgnU (sampL n h LA ω g (colAt n h LA ω g a)) a f *
      (let s := seedAt (seedsAt h LA Lg Bq l Bz σ g (colAt n h LA ω g a)) φ ρ
       if keep l (seedA l s) (seedB l s) (f.1 * n + f.2) j then 1 else 0)
  else 0
def readRegs {p : ℕ} (st : ℕ → ZMod p) (g a : ℕ) : Regs p :=
  (List.range Lg).map fun φ => (List.range Bq).map fun ρ => (List.range (d l + 1)).map fun j =>
    (st (ixS n Lg Bq l g a φ ρ j 0), st (ixS n Lg Bq l g a φ ρ j 1), st (ixS n Lg Bq l g a φ ρ j 2))
def readPRegs (st : ℕ → F) (g a : ℕ) : PRegs (Fin m → F) :=
  (List.range Lg).map fun φ => (List.range Bq).map fun ρ => (List.range (d l + 1)).map fun j =>
    fun t : Fin m => st (ixP n m Lg Bq l g a φ ρ j t)
def dedupK {α : Type} (L : List ((ℕ × ℕ) × α)) : List ((ℕ × ℕ) × α) :=
  L.foldl (fun acc o => if acc.any (fun o' => o'.1 == o.1) then acc else acc ++ [o]) []
def classRecs (p : ℕ) (ω : Fin LA → Fin n → Fin h) (σ : Fin LA → Fin h → ACoin Lg Bq l Bz)
    (a : ℕ → ZMod p) (b : ℕ → F) (g c : ℕ) : List ((ℕ × ℕ) × ZMod p × (Fin m → F)) :=
  let U := sampL n h LA ω g c
  forestDecodeP p n l Lg Bq U (seedsAt h LA Lg Bq l Bz σ g c)
    (U.map (readRegs n Lg Bq l a g)) (U.map (readPRegs n m Lg Bq l b g))
def asBox : Box F m where
  Seed := (Fin LA → Fin n → Fin h) × (Fin LA → Fin h → ACoin Lg Bq l Bz)
  nS := LA * n * Lg * Bq * (d l + 1) * 3
  nP := LA * n * Lg * Bq * (d l + 1) * m
  cS := fun p s i f =>
    let q := unR n Lg Bq l (i / 3)
    coefS n h LA Lg Bq l Bz p s.1 s.2 q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 (i % 3) f
  cP := fun s i f t =>
    if i % m = t then
      (let q := unR n Lg Bq l (i / m)
       coefP n h LA Lg Bq l Bz s.1 s.2 q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 f)
    else 0
  dec := fun p s a b => some (dedupK ((List.range LA).flatMap fun g => (List.range h).flatMap fun c =>
    classRecs n m h LA Lg Bq l Bz p s.1 s.2 a b g c))
end Defs
end HypRecov.CACHE

end
section
namespace HypRecov.CACHE
open HypRecov.GF HypRecov.PR HypRecov.AGM
variable {F : Type} [Field F] [DecidableEq F]
theorem div_mod_mk {b x y : ℕ} (hy : y < b) : (x * b + y) / b = x ∧ (x * b + y) % b = y := by
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hy, zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy]
section
variable {n m h LA Lg Bq l Bz : ℕ}
theorem unR_ixR {g a φ ρ j : ℕ} (ha : a < n) (hφ : φ < Lg) (hρ : ρ < Bq) (hj : j < d l + 1) :
    unR n Lg Bq l (ixR n Lg Bq l g a φ ρ j) = (g, a, φ, ρ, j) := by
  unfold unR ixR
  obtain ⟨e1, e1'⟩ := div_mod_mk (x := ((g * n + a) * Lg + φ) * Bq + ρ) hj
  obtain ⟨e2, e2'⟩ := div_mod_mk (x := (g * n + a) * Lg + φ) hρ
  obtain ⟨e3, e3'⟩ := div_mod_mk (x := g * n + a) hφ
  obtain ⟨e4, e4'⟩ := div_mod_mk (x := g) ha
  rw [e1, e1', e2, e2', e3, e3', e4, e4']
theorem ixS_div {g a φ ρ j t : ℕ} (ht : t < 3) :
    ixS n Lg Bq l g a φ ρ j t / 3 = ixR n Lg Bq l g a φ ρ j ∧ ixS n Lg Bq l g a φ ρ j t % 3 = t :=
  div_mod_mk ht
theorem ixP_div {g a φ ρ j t : ℕ} (ht : t < m) :
    ixP n m Lg Bq l g a φ ρ j t / m = ixR n Lg Bq l g a φ ρ j ∧ ixP n m Lg Bq l g a φ ρ j t % m = t :=
  div_mod_mk ht
end
theorem sum_range_pairs {M : Type*} [AddCommMonoid M] (n : ℕ) (G : ℕ → M)
    (hG : ∀ i, ¬ (i / n < i % n) → G i = 0) :
    ∑ i ∈ Finset.range (n * n), G i = ∑ f ∈ pairsF n, G (f.1 * n + f.2) := by
  classical
  rw [show ∑ f ∈ pairsF n, G (f.1 * n + f.2) = ∑ i ∈ (pairsF n).image (pIdx n), G i from
    (Finset.sum_image (fun f hf g hg h => pIdx_inj (mem_pairsF.1 hf).2 (mem_pairsF.1 hg).2 h)).symm]
  symm
  apply Finset.sum_subset
  · intro i hi
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hi
    obtain ⟨h1, h2⟩ := mem_pairsF.1 hf
    rw [Finset.mem_range]
    unfold pIdx
    nlinarith
  · intro i hi hni
    apply hG
    intro hlt
    apply hni
    rw [Finset.mem_image]
    have hn : 0 < n := by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · rw [h0] at hi; simp at hi
      · exact h0
    refine ⟨(i / n, i % n), mem_pairsF.2 ⟨hlt, Nat.mod_lt _ hn⟩, ?_⟩
    unfold pIdx
    exact Nat.div_add_mod' i n
theorem inc_pair {p n : ℕ} (U : List ℕ) (W : ℕ → ℕ → ZMod p) (a : ℕ) {f : ℕ × ℕ} (hf : f ∈ pairsF n) :
    inc n U W a (f.1 * n + f.2) = sgnU U a f * W f.1 f.2 := by
  obtain ⟨h1, h2⟩ := mem_pairsF.1 hf
  obtain ⟨e1, e2⟩ := div_mod_mk (x := f.1) h2
  unfold inc sgnU
  rw [e1, e2]
  split_ifs <;> simp
theorem incP_pair {n : ℕ} {V : Type} [AddCommGroup V] (U : List ℕ) (Y : ℕ → ℕ → V) (a : ℕ)
    {f : ℕ × ℕ} (hf : f ∈ pairsF n) :
    incP n U Y a (f.1 * n + f.2) = (sgnU U a f : ℤ) • Y f.1 f.2 := by
  obtain ⟨h1, h2⟩ := mem_pairsF.1 hf
  obtain ⟨e1, e2⟩ := div_mod_mk (x := f.1) h2
  unfold incP sgnU
  rw [e1, e2]
  split_ifs <;> simp
theorem inc_zero {p n : ℕ} (U : List ℕ) (W : ℕ → ℕ → ZMod p) (a i : ℕ) (h : ¬ (i / n < i % n)) :
    inc n U W a i = 0 := by
  unfold inc; rw [if_neg (fun h' => h h'.1)]
theorem incP_zero {n : ℕ} {V : Type} [AddCommGroup V] (U : List ℕ) (Y : ℕ → ℕ → V) (a i : ℕ)
    (h : ¬ (i / n < i % n)) : incP n U Y a i = 0 := by
  unfold incP; rw [if_neg (fun h' => h h'.1)]
theorem mem_sampL {n h LA : ℕ} {ω : Fin LA → Fin n → Fin h} {g c v : ℕ} :
    v ∈ sampL n h LA ω g c ↔ v < n ∧ colAt n h LA ω g v = c := by
  unfold sampL; simp [List.mem_filter]
theorem sampL_nodup (n h LA : ℕ) (ω : Fin LA → Fin n → Fin h) (g c : ℕ) :
    (sampL n h LA ω g c).Nodup := List.nodup_range.filter _
theorem triAt_sum {p : ℕ} {ι : Type*} (s : Finset ι) (x : ι → Tri p) (t : ℕ) :
    triAt (∑ i ∈ s, x i) t = ∑ i ∈ s, triAt (x i) t := by
  unfold triAt
  split_ifs <;> simp [Prod.fst_sum, Prod.snd_sum]
theorem tri_ext_triAt {p : ℕ} (x : Tri p) : (triAt x 0, triAt x 1, triAt x 2) = x := by
  simp [triAt]
def wOf {p m : ℕ} (x : ℕ × ℕ → ZMod p × (Fin m → F)) (u v : ℕ) : ZMod p := (x (u, v)).1
def yOf {p m : ℕ} (n : ℕ) (x : ℕ × ℕ → ZMod p × (Fin m → F)) (u v : ℕ) : Fin m → F :=
  if u < v ∧ v < n then (x (u, v)).2 else 0
section
variable {n m h LA Lg Bq l Bz : ℕ}
theorem stS_asBox {p : ℕ} (ω : Fin LA → Fin n → Fin h) (σ : Fin LA → Fin h → ACoin Lg Bq l Bz)
    (x : ℕ × ℕ → ZMod p × (Fin m → F)) {g c a : ℕ} (hg : g < LA) (ha : a ∈ sampL n h LA ω g c)
    {φ ρ j t : ℕ} (hφ : φ < Lg) (hρ : ρ < Bq) (hj : j < d l + 1) (ht : t < 3) :
    (stOf (asBox (F := F) n m h LA Lg Bq l Bz) p (ω, σ) n x).1 (ixS n Lg Bq l g a φ ρ j t) =
      triAt (meas p l (n * n) (seedAt (seedsAt h LA Lg Bq l Bz σ g c) φ ρ)
        (inc n (sampL n h LA ω g c) (wOf x) a) j) t := by
  obtain ⟨ha1, ha2⟩ := mem_sampL.1 ha
  obtain ⟨d1, d2⟩ := ixS_div (n := n) (Lg := Lg) (Bq := Bq) (l := l) (g := g) (a := a) (φ := φ)
    (ρ := ρ) (j := j) ht
  simp only [stOf, asBox]
  rw [d1, d2, unR_ixR ha1 hφ hρ hj]
  unfold meas
  rw [triAt_sum, sum_range_pairs n _ (fun i hi => by rw [inc_zero _ _ _ _ hi, zero_smul]; simp [triAt])]
  apply Finset.sum_congr rfl
  intro f hf
  unfold coefS
  rw [if_pos ⟨hg, ha1⟩, ha2, inc_pair _ _ _ hf]
  unfold wOf
  simp only [triAt, smul_eq_mul, Prod.smul_fst, Prod.smul_snd]
  split_ifs <;> ring
theorem readRegs_asBox {p : ℕ} (ω : Fin LA → Fin n → Fin h) (σ : Fin LA → Fin h → ACoin Lg Bq l Bz)
    (x : ℕ × ℕ → ZMod p × (Fin m → F)) {g c a : ℕ} (hg : g < LA) (ha : a ∈ sampL n h LA ω g c) :
    readRegs n Lg Bq l (stOf (asBox (F := F) n m h LA Lg Bq l Bz) p (ω, σ) n x).1 g a =
      vertexRegs p n l Lg Bq (sampL n h LA ω g c) (wOf x) (seedsAt h LA Lg Bq l Bz σ g c) a := by
  unfold readRegs vertexRegs measRows
  apply List.map_congr_left; intro φ hφ; rw [List.mem_range] at hφ
  apply List.map_congr_left; intro ρ hρ; rw [List.mem_range] at hρ
  apply List.map_congr_left; intro j hj; rw [List.mem_range] at hj
  rw [stS_asBox ω σ x hg ha hφ hρ hj (by norm_num), stS_asBox ω σ x hg ha hφ hρ hj (by norm_num),
    stS_asBox ω σ x hg ha hφ hρ hj (by norm_num), tri_ext_triAt]
theorem stP_asBox {p : ℕ} (ω : Fin LA → Fin n → Fin h) (σ : Fin LA → Fin h → ACoin Lg Bq l Bz)
    (x : ℕ × ℕ → ZMod p × (Fin m → F)) {g c a : ℕ} (hg : g < LA) (ha : a ∈ sampL n h LA ω g c)
    {φ ρ j : ℕ} (hφ : φ < Lg) (hρ : ρ < Bq) (hj : j < d l + 1) (t : Fin m) :
    (stOf (asBox (F := F) n m h LA Lg Bq l Bz) p (ω, σ) n x).2 (ixP n m Lg Bq l g a φ ρ j t) =
      payloadRow l (n * n) (seedAt (seedsAt h LA Lg Bq l Bz σ g c) φ ρ)
        (incP n (sampL n h LA ω g c) (yOf n x) a) j t := by
  obtain ⟨ha1, ha2⟩ := mem_sampL.1 ha
  obtain ⟨d1, d2⟩ := ixP_div (n := n) (m := m) (Lg := Lg) (Bq := Bq) (l := l) (g := g) (a := a)
    (φ := φ) (ρ := ρ) (j := j) t.2
  simp only [stOf, asBox]
  unfold payloadRow
  rw [Finset.sum_apply, sum_range_pairs n _ (fun i hi => by rw [incP_zero _ _ _ _ hi]; simp)]
  apply Finset.sum_congr rfl
  intro f hf
  rw [Finset.sum_eq_single t]
  · rw [d2, if_pos rfl, d1, unR_ixR ha1 hφ hρ hj]
    unfold coefP
    rw [if_pos ⟨hg, ha1⟩, ha2, incP_pair _ _ _ hf]
    obtain ⟨h1, h2⟩ := mem_pairsF.1 hf
    have hy : yOf n x f.1 f.2 = (x f).2 := by simp [yOf, h1, h2]
    rw [hy]
    unfold sgnU
    split_ifs <;> simp_all
  · intro t' _ ht'
    rw [d2, if_neg (fun h => ht' (Fin.ext h.symm))]; simp
  · simp
theorem readPRegs_asBox {p : ℕ} (ω : Fin LA → Fin n → Fin h) (σ : Fin LA → Fin h → ACoin Lg Bq l Bz)
    (x : ℕ × ℕ → ZMod p × (Fin m → F)) {g c a : ℕ} (hg : g < LA) (ha : a ∈ sampL n h LA ω g c) :
    readPRegs n m Lg Bq l (stOf (asBox (F := F) n m h LA Lg Bq l Bz) p (ω, σ) n x).2 g a =
      vertexPRegs n l Lg Bq (sampL n h LA ω g c) (yOf n x) (seedsAt h LA Lg Bq l Bz σ g c) a := by
  unfold readPRegs vertexPRegs
  apply List.map_congr_left; intro φ hφ; rw [List.mem_range] at hφ
  apply List.map_congr_left; intro ρ hρ; rw [List.mem_range] at hρ
  apply List.map_congr_left; intro j hj; rw [List.mem_range] at hj
  funext t
  exact stP_asBox ω σ x hg ha hφ hρ hj t
theorem classRecs_asBox {p : ℕ} (ω : Fin LA → Fin n → Fin h) (σ : Fin LA → Fin h → ACoin Lg Bq l Bz)
    (x : ℕ × ℕ → ZMod p × (Fin m → F)) {g c : ℕ} (hg : g < LA) :
    classRecs n m h LA Lg Bq l Bz p ω σ (stOf (asBox (F := F) n m h LA Lg Bq l Bz) p (ω, σ) n x).1
        (stOf (asBox (F := F) n m h LA Lg Bq l Bz) p (ω, σ) n x).2 g c =
      forestDecodeP p n l Lg Bq (sampL n h LA ω g c) (seedsAt h LA Lg Bq l Bz σ g c)
        ((sampL n h LA ω g c).map
          (vertexRegs p n l Lg Bq (sampL n h LA ω g c) (wOf x) (seedsAt h LA Lg Bq l Bz σ g c)))
        ((sampL n h LA ω g c).map
          (vertexPRegs n l Lg Bq (sampL n h LA ω g c) (yOf n x) (seedsAt h LA Lg Bq l Bz σ g c))) := by
  unfold classRecs
  simp only
  congr 1
  · apply List.map_congr_left; intro a ha; exact readRegs_asBox ω σ x hg ha
  · apply List.map_congr_left; intro a ha; exact readPRegs_asBox ω σ x hg ha
end
end HypRecov.CACHE

end
section
open PunctSketch
namespace HypRecov.CACHE
open HypRecov.GF HypRecov.PR HypRecov.AGM Relation
variable {F : Type} [Field F] [DecidableEq F]
theorem dedupK_aux {α : Type} (L acc : List ((ℕ × ℕ) × α)) (hacc : (acc.map Prod.fst).Nodup) :
    let R := L.foldl (fun acc o => if acc.any (fun o' => o'.1 == o.1) then acc else acc ++ [o]) acc
    (R.map Prod.fst).Nodup ∧ (∀ o ∈ R, o ∈ acc ∨ o ∈ L) ∧
      (∀ e, e ∈ acc.map Prod.fst ∨ e ∈ L.map Prod.fst → e ∈ R.map Prod.fst) := by
  induction L generalizing acc with
  | nil => simp only [List.foldl_nil]; exact ⟨hacc, fun o ho => Or.inl ho, fun e he => by simpa using he⟩
  | cons o L ih =>
    simp only [List.foldl_cons]
    by_cases hany : acc.any (fun o' => o'.1 == o.1) = true
    · rw [if_pos hany]
      obtain ⟨h1, h2, h3⟩ := ih acc hacc
      refine ⟨h1, fun o' ho' => ?_, fun e he => h3 e ?_⟩
      · rcases h2 o' ho' with h | h
        · exact Or.inl h
        · exact Or.inr (List.mem_cons_of_mem _ h)
      · rcases he with he | he
        · exact Or.inl he
        · rw [List.map_cons, List.mem_cons] at he
          rcases he with he | he
          · left
            rw [List.any_eq_true] at hany
            obtain ⟨o', ho', hoe⟩ := hany
            rw [he, ← (beq_iff_eq.1 hoe)]
            exact List.mem_map_of_mem ho'
          · exact Or.inr he
    · rw [if_neg hany]
      have hnd : ((acc ++ [o]).map Prod.fst).Nodup := by
        rw [List.map_append, List.nodup_append]
        refine ⟨hacc, by simp, ?_⟩
        intro a ha b hb hab
        simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
        apply hany
        rw [List.any_eq_true]
        obtain ⟨o', ho', rfl⟩ := List.mem_map.1 ha
        exact ⟨o', ho', by rw [beq_iff_eq, hab, hb]⟩
      obtain ⟨h1, h2, h3⟩ := ih (acc ++ [o]) hnd
      refine ⟨h1, fun o' ho' => ?_, fun e he => h3 e ?_⟩
      · rcases h2 o' ho' with h | h
        · rw [List.mem_append, List.mem_singleton] at h
          rcases h with h | h
          · exact Or.inl h
          · exact Or.inr (h ▸ List.mem_cons_self ..)
        · exact Or.inr (List.mem_cons_of_mem _ h)
      · rcases he with he | he
        · left; rw [List.map_append]; exact List.mem_append_left _ he
        · rw [List.map_cons, List.mem_cons] at he
          rcases he with he | he
          · left; rw [List.map_append]; exact List.mem_append_right _ (by simp [he])
          · exact Or.inr he
theorem dedupK_nodup {α : Type} (L : List ((ℕ × ℕ) × α)) : ((dedupK L).map Prod.fst).Nodup :=
  (dedupK_aux L [] List.nodup_nil).1
theorem mem_of_mem_dedupK {α : Type} {L : List ((ℕ × ℕ) × α)} {o} (h : o ∈ dedupK L) : o ∈ L := by
  rcases (dedupK_aux L [] List.nodup_nil).2.1 o h with h | h
  · simp at h
  · exact h
theorem key_mem_dedupK {α : Type} {L : List ((ℕ × ℕ) × α)} {e : ℕ × ℕ} (h : e ∈ L.map Prod.fst) :
    e ∈ (dedupK L).map Prod.fst :=
  (dedupK_aux L [] List.nodup_nil).2.2 e (Or.inr h)
def edgeG {α : Type} (n : ℕ) (out : List ((ℕ × ℕ) × α)) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel (fun a b : Fin n => ((a : ℕ), (b : ℕ)) ∈ out.map Prod.fst)
def indG {n : ℕ} (G : SimpleGraph (Fin n)) (R : Finset (Fin n)) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel (fun a b => G.Adj a b ∧ a ∈ R ∧ b ∈ R)
theorem eqv_reach {α : Type} (n : ℕ) (out : List ((ℕ × ℕ) × α))
    (hout : ∀ e ∈ out.map Prod.fst, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) {a b : ℕ}
    (h : EqvGen (fun x y => (x, y) ∈ out.map Prod.fst) a b) :
    (a < n ↔ b < n) ∧ ∀ (ha : a < n) (hb : b < n), (edgeG n out).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
  induction h with
  | rel x y hxy =>
    obtain ⟨h1, h2, h3⟩ := hout _ hxy
    refine ⟨by omega, fun ha hb => SimpleGraph.Adj.reachable ?_⟩
    simp only [edgeG, SimpleGraph.fromRel_adj]
    exact ⟨fun h => h3 (congrArg Fin.val h), Or.inl hxy⟩
  | refl x => exact ⟨Iff.rfl, fun _ _ => SimpleGraph.Reachable.refl _⟩
  | symm x y _ ih => exact ⟨ih.1.symm, fun ha hb => (ih.2 hb ha).symm⟩
  | trans x y z _ _ ih1 ih2 =>
    refine ⟨ih1.1.trans ih2.1, fun ha hc => ?_⟩
    have hb : y < n := ih1.1.1 ha
    exact (ih1.2 ha hb).trans (ih2.2 hb hc)
section Setting
variable {n m h LA Lg Bq l Bz p : ℕ}
def UR (n : ℕ) (R : Finset (Fin n)) : List ℕ := (List.range n).filter (fun v => v ∈ R.image Fin.val)
theorem mem_UR {R : Finset (Fin n)} {v : ℕ} : v ∈ UR n R ↔ ∃ hv : v < n, (⟨v, hv⟩ : Fin n) ∈ R := by
  unfold UR
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq, Finset.mem_image]
  constructor
  · rintro ⟨hv, w, hw, rfl⟩; exact ⟨hv, hw⟩
  · rintro ⟨hv, hR⟩; exact ⟨hv, _, hR, rfl⟩
theorem UR_sampleSet (ω : Fin LA → Fin n → Fin h) (i : Fin LA) (c : Fin h) :
    UR n (AS.sampleSet ω i c) = sampL n h LA ω i c := by
  unfold UR sampL
  apply List.filter_congr
  intro v hv
  rw [List.mem_range] at hv
  simp only [AS.sampleSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, colAt,
    dif_pos i.2, dif_pos hv]
  apply Bool.eq_iff_iff.2
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨w, hw, rfl⟩; rw [hw]
  · intro hc; exact ⟨⟨v, hv⟩, Fin.ext_iff.2 hc ▸ rfl, rfl⟩
def supG {m : ℕ} (n : ℕ) (x : ℕ × ℕ → ZMod p × (Fin m → F)) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel (fun a b : Fin n => (a : ℕ) < b ∧ (x ((a : ℕ), (b : ℕ))).1 ≠ 0)
def outR (x : ℕ × ℕ → ZMod p × (Fin m → F)) (σc : ACoin Lg Bq l Bz) (R : Finset (Fin n)) :
    List ((ℕ × ℕ) × ZMod p × (Fin m → F)) :=
  forestDecodeP p n l Lg Bq (UR n R) (forestSeeds σc)
    ((UR n R).map (vertexRegs p n l Lg Bq (UR n R) (wOf x) (forestSeeds σc)))
    ((UR n R).map (vertexPRegs n l Lg Bq (UR n R) (yOf n x) (forestSeeds σc)))
open Classical in
noncomputable def forestRule (x : ℕ × ℕ → ZMod p × (Fin m → F))
    (σ : Fin LA → Fin h → ACoin Lg Bq l Bz) (i : Fin LA) (c : Fin h) (R : Finset (Fin n)) :
    SimpleGraph (Fin n) :=
  if ForestPOK (UR n R) (wOf x) (yOf n x) (outR x (σ i c) R) then edgeG n (outR x (σ i c) R)
  else indG (supG n x) R
theorem supG_adj {x : ℕ × ℕ → ZMod p × (Fin m → F)} {a b : Fin n} :
    (supG n x).Adj a b ↔ a ≠ b ∧ (x (min (a : ℕ) b, max (a : ℕ) b)).1 ≠ 0 := by
  simp only [supG, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨hne, h | h⟩
    · refine ⟨hne, ?_⟩; rw [min_eq_left h.1.le, max_eq_right h.1.le]; exact h.2
    · refine ⟨hne, ?_⟩; rw [min_eq_right h.1.le, max_eq_left h.1.le]; exact h.2
  · rintro ⟨hne, h⟩
    refine ⟨hne, ?_⟩
    rcases lt_or_gt_of_ne (fun h' : (a : ℕ) = b => hne (Fin.ext h')) with hl | hl
    · left; rw [min_eq_left hl.le, max_eq_right hl.le] at h; exact ⟨hl, h⟩
    · right; rw [min_eq_right hl.le, max_eq_left hl.le] at h; exact ⟨hl, h⟩
theorem forestRule_sub (x : ℕ × ℕ → ZMod p × (Fin m → F)) (σ : Fin LA → Fin h → ACoin Lg Bq l Bz)
    (i : Fin LA) (c : Fin h) (R : Finset (Fin n)) (a b : Fin n)
    (hab : (forestRule x σ i c R).Adj a b) : (supG n x).Adj a b ∧ a ∈ R ∧ b ∈ R := by
  unfold forestRule at hab
  split_ifs at hab with hok
  · simp only [edgeG, SimpleGraph.fromRel_adj] at hab
    obtain ⟨hne, hk⟩ := hab
    have key : ∀ u v : Fin n, ((u : ℕ), (v : ℕ)) ∈ (outR x (σ i c) R).map Prod.fst →
        (supG n x).Adj u v ∧ u ∈ R ∧ v ∈ R := by
      intro u v huv
      obtain ⟨hu, hv, hne', hw⟩ := hok.1.1 _ huv
      obtain ⟨_, hu'⟩ := mem_UR.1 hu
      obtain ⟨_, hv'⟩ := mem_UR.1 hv
      refine ⟨supG_adj.2 ⟨fun h => hne' (congrArg Fin.val h), hw⟩, hu', hv'⟩
    rcases hk with hk | hk
    · exact key a b hk
    · obtain ⟨h1, h2, h3⟩ := key b a hk; exact ⟨h1.symm, h3, h2⟩
  · simp only [indG, SimpleGraph.fromRel_adj] at hab
    rcases hab.2 with h | h
    · exact h
    · exact ⟨h.1.symm, h.2.2, h.2.1⟩
theorem forestRule_conn (x : ℕ × ℕ → ZMod p × (Fin m → F)) (σ : Fin LA → Fin h → ACoin Lg Bq l Bz)
    (i : Fin LA) (c : Fin h) (R : Finset (Fin n)) (a b : Fin n) (hab : (supG n x).Adj a b)
    (ha : a ∈ R) (hb : b ∈ R) : (forestRule x σ i c R).Reachable a b := by
  unfold forestRule
  split_ifs with hok
  · have hs : sAdj (UR n R) (wOf x) a b := by
      obtain ⟨hne, hw⟩ := supG_adj.1 hab
      exact ⟨mem_UR.2 ⟨a.2, ha⟩, mem_UR.2 ⟨b.2, hb⟩, fun h => hne (Fin.ext h), hw⟩
    have hfr := (hok.1.2.1 a (mem_UR.2 ⟨a.2, ha⟩) b (mem_UR.2 ⟨b.2, hb⟩)).2 (EqvGen.rel _ _ hs)
    have hout : ∀ e ∈ (outR x (σ i c) R).map Prod.fst, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 := by
      intro e he
      obtain ⟨hu, hv, hne', -⟩ := hok.1.1 e he
      exact ⟨(mem_UR.1 hu).1, (mem_UR.1 hv).1, hne'⟩
    exact (eqv_reach n _ hout hfr).2 a.2 b.2
  · apply SimpleGraph.Adj.reachable
    simp only [indG, SimpleGraph.fromRel_adj]
    exact ⟨hab.ne, Or.inl ⟨hab, ha, hb⟩⟩
end Setting
end HypRecov.CACHE

end
section
open PunctSketch
namespace HypRecov.CACHE
open HypRecov.GF HypRecov.PR HypRecov.AGM Relation
variable {F : Type} [Field F] [DecidableEq F]
set_option synthInstance.maxSize 2048
instance asBox_fintype (n m h LA Lg Bq l Bz : ℕ) : Fintype (asBox (F := F) n m h LA Lg Bq l Bz).Seed :=
  inferInstanceAs (Fintype ((Fin LA → Fin n → Fin h) × (Fin LA → Fin h → ACoin Lg Bq l Bz)))
instance asBox_nonempty (n m h LA Lg Bq l Bz : ℕ) [NeZero h] :
    Nonempty (asBox (F := F) n m h LA Lg Bq l Bz).Seed :=
  inferInstanceAs (Nonempty ((Fin LA → Fin n → Fin h) × (Fin LA → Fin h → ACoin Lg Bq l Bz)))
section
variable {n m h LA Lg Bq l Bz p : ℕ}
theorem walk_connAv {G : SimpleGraph (Fin n)} (keys : List (ℕ × ℕ)) (X : Finset ℕ)
    (hG : ∀ a b, G.Adj a b → ((a : ℕ), (b : ℕ)) ∈ keys ∨ ((b : ℕ), (a : ℕ)) ∈ keys) :
    ∀ {a b : Fin n} (w : G.Walk a b), (∀ z ∈ w.support, (z : ℕ) ∉ X) → ConnAv keys X a b := by
  intro a b w
  induction w with
  | nil => intro _; exact ReflTransGen.refl
  | cons hadj w ih =>
    intro hw
    rw [SimpleGraph.Walk.support_cons] at hw
    refine ReflTransGen.head ⟨hw _ List.mem_cons_self, hw _ (List.mem_cons_of_mem _ w.start_mem_support),
      hG _ _ hadj⟩ (ih (fun z hz => hw z (List.mem_cons_of_mem _ hz)))
theorem lenUR_le (R : Finset (Fin n)) : (UR n R).length ≤ n := by
  unfold UR
  exact le_trans (List.length_filter_le _ _) (by simp)
theorem UR_nodup (R : Finset (Fin n)) : (UR n R).Nodup := List.nodup_range.filter _
theorem UR_lt (R : Finset (Fin n)) : ∀ u ∈ UR n R, u < n := fun _ hu => (mem_UR.1 hu).1
omit [DecidableEq F] in
theorem rec_ok {x : ℕ × ℕ → ZMod p × (Fin m → F)} {U : List ℕ} (hUn : ∀ u ∈ U, u < n)
    {out : List ((ℕ × ℕ) × ZMod p × (Fin m → F))} (hok : ForestPOK U (wOf x) (yOf n x) out)
    {o : (ℕ × ℕ) × ZMod p × (Fin m → F)} (ho : o ∈ out) :
    o.1 ∈ pairsF n ∧ (x o.1).1 ≠ 0 ∧ o.2 = x o.1 := by
  obtain ⟨hlt, hw, hy⟩ := hok.2 o ho
  obtain ⟨_, hv, _, hW⟩ := hok.1.1 o.1 (List.mem_map_of_mem ho)
  have hvn := hUn _ hv
  rw [min_eq_left hlt.le, max_eq_right hlt.le] at hW
  refine ⟨mem_pairsF.2 ⟨hlt, hvn⟩, hW, ?_⟩
  ext
  · rw [hw]; rfl
  · rw [hy]; unfold yOf; rw [if_pos ⟨hlt, hvn⟩]
theorem asBox_ok_of_good (x : ℕ × ℕ → ZMod p × (Fin m → F)) (ω : Fin LA → Fin n → Fin h)
    (σ : Fin LA → Fin h → ACoin Lg Bq l Bz)
    (hall : ∀ i c, ForestPOK (UR n (AS.sampleSet ω i c)) (wOf x) (yOf n x)
      (outR x (σ i c) (AS.sampleSet ω i c)))
    (hcert : AS.CertGood (supG n x) (AS.cert (forestRule x σ) ω) h) :
    BoxOK (asBox (F := F) n m h LA Lg Bq l Bz) p (ω, σ) n h x := by
  classical
  set flat := (List.range LA).flatMap fun g => (List.range h).flatMap fun c =>
    classRecs n m h LA Lg Bq l Bz p ω σ (stOf (asBox (F := F) n m h LA Lg Bq l Bz) p (ω, σ) n x).1
      (stOf (asBox (F := F) n m h LA Lg Bq l Bz) p (ω, σ) n x).2 g c with hflat
  have hcls : ∀ (i : Fin LA) (c : Fin h),
      classRecs n m h LA Lg Bq l Bz p ω σ (stOf (asBox (F := F) n m h LA Lg Bq l Bz) p (ω, σ) n x).1
        (stOf (asBox (F := F) n m h LA Lg Bq l Bz) p (ω, σ) n x).2 i c =
      outR x (σ i c) (AS.sampleSet ω i c) := by
    intro i c
    rw [classRecs_asBox ω σ x i.2, outR, UR_sampleSet]
    have : seedsAt h LA Lg Bq l Bz σ i c = forestSeeds (σ i c) := by
      unfold seedsAt; rw [dif_pos i.2, dif_pos c.2]
    rw [this]
  have hmem : ∀ o ∈ flat, ∃ (i : Fin LA) (c : Fin h), o ∈ outR x (σ i c) (AS.sampleSet ω i c) := by
    intro o ho
    rw [hflat, List.mem_flatMap] at ho
    obtain ⟨g, hg, ho⟩ := ho
    rw [List.mem_flatMap] at ho
    obtain ⟨c, hc, ho⟩ := ho
    rw [List.mem_range] at hg hc
    refine ⟨⟨g, hg⟩, ⟨c, hc⟩, ?_⟩
    rwa [← hcls ⟨g, hg⟩ ⟨c, hc⟩]
  have hsub : ∀ (i : Fin LA) (c : Fin h), ∀ o ∈ outR x (σ i c) (AS.sampleSet ω i c), o ∈ flat := by
    intro i c o ho
    rw [hflat, List.mem_flatMap]
    refine ⟨i, List.mem_range.2 i.2, ?_⟩
    rw [List.mem_flatMap]
    refine ⟨c, List.mem_range.2 c.2, ?_⟩
    rwa [hcls i c]
  have hrec : ∀ o ∈ dedupK flat, o.1 ∈ pairsF n ∧ (x o.1).1 ≠ 0 ∧ o.2 = x o.1 := by
    intro o ho
    obtain ⟨i, c, hio⟩ := hmem o (mem_of_mem_dedupK ho)
    exact rec_ok (UR_lt _) (hall i c) hio
  have hadj : ∀ a b, (AS.cert (forestRule x σ) ω).Adj a b →
      ((a : ℕ), (b : ℕ)) ∈ (dedupK flat).map Prod.fst ∨ ((b : ℕ), (a : ℕ)) ∈ (dedupK flat).map Prod.fst := by
    intro a b hab
    simp only [AS.cert, SimpleGraph.iSup_adj] at hab
    obtain ⟨i, c, hab⟩ := hab
    unfold forestRule at hab
    rw [if_pos (hall i c)] at hab
    simp only [edgeG, SimpleGraph.fromRel_adj] at hab
    have hk : ∀ e ∈ (outR x (σ i c) (AS.sampleSet ω i c)).map Prod.fst, e ∈ (dedupK flat).map Prod.fst := by
      intro e he
      obtain ⟨o, ho, rfl⟩ := List.mem_map.1 he
      exact key_mem_dedupK (List.mem_map_of_mem (hsub i c o ho))
    rcases hab.2 with h' | h'
    · exact Or.inl (hk _ h')
    · exact Or.inr (hk _ h')
  refine ⟨dedupK flat, rfl, ⟨dedupK_nodup _, hrec, ?_⟩⟩
  intro f hf hxf hfC X hX h1 h2
  obtain ⟨hlt, hfn⟩ := mem_pairsF.1 hf
  set u : Fin n := ⟨f.1, by omega⟩
  set v : Fin n := ⟨f.2, hfn⟩
  have hG : (supG n x).Adj u v := by
    rw [supG_adj]
    refine ⟨fun h => by have := congrArg Fin.val h; simp [u, v] at this; omega, ?_⟩
    simp only [u, v]
    rw [min_eq_left hlt.le, max_eq_right hlt.le]
    exact hxf
  have hnot : ¬ (AS.cert (forestRule x σ) ω).Adj u v := by
    intro huv
    rcases hadj u v huv with h' | h'
    · exact hfC h'
    · obtain ⟨o, ho, hoe⟩ := List.mem_map.1 h'
      have := (mem_pairsF.1 (hrec o ho).1).1
      rw [hoe] at this
      simp [u, v] at this
      omega
  set X' : Finset (Fin n) := Finset.univ.filter (fun w => (w : ℕ) ∈ X)
  have hX' : X'.card ≤ X.card := by
    apply Finset.card_le_card_of_injOn Fin.val
    · intro w hw; simp only [X', Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hw
      exact hw
    · intro a _ b _ hab; exact Fin.ext hab
  obtain ⟨w, hw⟩ := hcert u v hG hnot X' (by simp [X', u, h1]) (by simp [X', v, h2]) (by omega)
  exact walk_connAv _ X hadj w (fun z hz hzX => hw z hz (by simp [X', hzX]))
theorem asBox_spec {Z pmin pmax : ℕ} (hh : 2 ≤ h) (hZ : 1 ≤ Z) (hnZ : n ≤ Z) (hLg : n < 2 ^ Lg)
    (h4 : 4 * (n * n) ≤ 2 ^ d l) (hBz : pmax ≤ 2 ^ Bz) (hmin : n * n ≤ pmin) (hpmin : 0 < pmin) :
    BoxSpec (asBox (F := F) n m h (AS.asL h Z) Lg Bq l Bz) n h pmin pmax
      (1 / Z + ((AS.asL h Z * h : ℕ) : ℝ) *
        (Lg * (n * ((13 / 16 : ℝ) ^ Bq + 2 * (Bq * ((d l + 1) * (2 * (n * n : ℕ) / pmin))))))) := by
  classical
  intro p hp hp1 hp2 x hx
  have : Fact p.Prime := ⟨hp⟩
  set LA := AS.asL h Z with hLA
  set δ1 : ℝ := Lg * (n * ((13 / 16 : ℝ) ^ Bq + 2 * (Bq * ((d l + 1) * (2 * (n * n : ℕ) / pmin)))))
    with hδ1
  have hδ0 : 0 ≤ δ1 := by positivity
  have hY : ∀ u v, wOf x u v = 0 → yOf n x u v = 0 := by
    intro u v h0
    unfold yOf
    split_ifs with huv
    · exact hx (u, v) (mem_pairsF.2 huv) h0
    · rfl
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hpm : (pmin : ℝ) ≤ p := by exact_mod_cast hp1
  have hpmin' : (0 : ℝ) < pmin := by exact_mod_cast hpmin
  have hclass : ∀ R : Finset (Fin n), coinProb (fun σc : ACoin Lg Bq l Bz =>
      ¬ ForestPOK (UR n R) (wOf x) (yOf n x) (outR x σc R)) ≤ δ1 := by
    intro R
    refine le_trans (forestP_bad_le n l Lg Bq Bz (UR n R) (UR_nodup R) (UR_lt R) (wOf x) (yOf n x) hY
      (le_trans hmin hp1) h4 (by omega) (lt_of_le_of_lt (lenUR_le R) hLg)) ?_
    rw [hδ1]
    have hU : ((UR n R).length : ℝ) ≤ n := by exact_mod_cast lenUR_le R
    have hdiv : 2 * ((n * n : ℕ) : ℝ) / p ≤ 2 * ((n * n : ℕ) : ℝ) / pmin :=
      div_le_div_of_nonneg_left (by positivity) hpmin' hpm
    gcongr
  have hA : coinProb (fun s : (Fin LA → Fin n → Fin h) × (Fin LA → Fin h → ACoin Lg Bq l Bz) =>
      ∃ (i : Fin LA) (c : Fin h), ¬ ForestPOK (UR n (AS.sampleSet s.1 i c)) (wOf x) (yOf n x)
        (outR x (s.2 i c) (AS.sampleSet s.1 i c))) ≤ ((LA * h : ℕ) : ℝ) * δ1 := by
    refine AGM.coinProb_prod_fiber_fst (fun ω (σ : Fin LA → Fin h → ACoin Lg Bq l Bz) =>
      ∃ (i : Fin LA) (c : Fin h), ¬ ForestPOK (UR n (AS.sampleSet ω i c)) (wOf x) (yOf n x)
        (outR x (σ i c) (AS.sampleSet ω i c))) _ (by positivity) (fun ω => ?_)
    refine le_trans (coinProb_exists_le _) ?_
    have hi : ∀ i : Fin LA, coinProb (fun σ : Fin LA → Fin h → ACoin Lg Bq l Bz =>
        ∃ c : Fin h, ¬ ForestPOK (UR n (AS.sampleSet ω i c)) (wOf x) (yOf n x)
          (outR x (σ i c) (AS.sampleSet ω i c))) ≤ h * δ1 := by
      intro i
      refine le_trans (coinProb_exists_le _) ?_
      have hc : ∀ c : Fin h, coinProb (fun σ : Fin LA → Fin h → ACoin Lg Bq l Bz =>
          ¬ ForestPOK (UR n (AS.sampleSet ω i c)) (wOf x) (yOf n x)
            (outR x (σ i c) (AS.sampleSet ω i c))) ≤ δ1 := by
        intro c
        rw [coinProb_pi_coord i (fun σi : Fin h → ACoin Lg Bq l Bz =>
          ¬ ForestPOK (UR n (AS.sampleSet ω i c)) (wOf x) (yOf n x)
            (outR x (σi c) (AS.sampleSet ω i c)))]
        rw [coinProb_pi_coord c (fun σc : ACoin Lg Bq l Bz =>
          ¬ ForestPOK (UR n (AS.sampleSet ω i c)) (wOf x) (yOf n x)
            (outR x σc (AS.sampleSet ω i c)))]
        exact hclass _
      refine le_trans (Finset.sum_le_sum (fun c _ => hc c)) ?_
      simp
    refine le_trans (Finset.sum_le_sum (fun i _ => hi i)) ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    nlinarith
  have hB : coinProb (fun s : (Fin LA → Fin n → Fin h) × (Fin LA → Fin h → ACoin Lg Bq l Bz) =>
      ¬ AS.CertGood (supG n x) (AS.cert (forestRule x s.2) s.1) h) ≤ 1 / Z :=
    AGM.coinProb_prod_fiber_snd (fun ω (σ : Fin LA → Fin h → ACoin Lg Bq l Bz) =>
      ¬ AS.CertGood (supG n x) (AS.cert (forestRule x σ) ω) h) _ (by positivity)
      (fun σ => AS.as_cert n h Z hh hZ hnZ (supG n x) (forestRule x σ) (forestRule_sub x σ)
        (forestRule_conn x σ))
  have hred : ∀ s : (Fin LA → Fin n → Fin h) × (Fin LA → Fin h → ACoin Lg Bq l Bz),
      ¬ BoxOK (asBox (F := F) n m h LA Lg Bq l Bz) p s n h x →
      (∃ (i : Fin LA) (c : Fin h), ¬ ForestPOK (UR n (AS.sampleSet s.1 i c)) (wOf x) (yOf n x)
        (outR x (s.2 i c) (AS.sampleSet s.1 i c))) ∨
      ¬ AS.CertGood (supG n x) (AS.cert (forestRule x s.2) s.1) h := by
    intro s hs
    by_contra hc
    push Not at hc
    exact hs (asBox_ok_of_good x s.1 s.2 hc.1 hc.2)
  have h1 := coinProb_mono hred
  have h2 := coinProb_or_le
    (fun s : (Fin LA → Fin n → Fin h) × (Fin LA → Fin h → ACoin Lg Bq l Bz) =>
      ∃ (i : Fin LA) (c : Fin h), ¬ ForestPOK (UR n (AS.sampleSet s.1 i c)) (wOf x) (yOf n x)
        (outR x (s.2 i c) (AS.sampleSet s.1 i c)))
    (fun s => ¬ AS.CertGood (supG n x) (AS.cert (forestRule x s.2) s.1) h)
  show coinProb (fun s : (Fin LA → Fin n → Fin h) × (Fin LA → Fin h → ACoin Lg Bq l Bz) =>
    ¬ BoxOK (asBox (F := F) n m h LA Lg Bq l Bz) p s n h x) ≤ _
  linarith
end
end HypRecov.CACHE

end



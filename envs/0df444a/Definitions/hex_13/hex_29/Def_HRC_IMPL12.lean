-- Prove2me | Definitions.hex_13.hex_29.Def_HRC_IMPL12
-- name    : HRC_IMPL12
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T20:02:46.877259+00:00
-- url     : https://prove2.me/theorems/132944ff-3ecc-52d8-b64d-fefd5f091ee4
-- title:
--   Hypergraph recovery library, part IMPL12 (IMPL)
-- statement:
--   Part `HRC_IMPL12` of the Lean library behind the formalization of the main theorem (Theorem 1.1) of *Hypergraph Recovery from Anonymous Projection Streams* (Zhang, Chen, Shen; STOC 2027). The library implements the paper's linear sketches and decoders as explicit, computable algorithms on lists, bits and naturals, and proves their correctness, resource bounds and success probabilities. This file contains only definitions and fully proved lemmas (no axioms, no `sorry`).
--
--   Modules contained in this part, in dependency order (each in its own `section`):
--
--   - `Solutions.IMPL.SYN.InLab`: IMPL/SYN/InLab — raw labels `γ_v`, `α(T)`, `f_{v,j}(C)` of SYN's label data `gLD n r`
--
--   - `Solutions.IMPL.SYN.InDec1`: IMPL/SYN/InDec1 — raw inner decoder (Lemma A.2) and its semantics
--
--   - `Solutions.IMPL.SYN.GSem`: IMPL/SYN/GSem — the concrete raw full-cut decoder over bit lists and its semantics
--
--   - `Solutions.IMPL.SYN.OCert1`: IMPL/SYN/OCert1 — certificates for the small folds and the outer-decoder checks
--
--   - `Solutions.IMPL.SYN.OCert2`: IMPL/SYN/OCert2 — certificates of the outer decoder `rOuter` and the full-cut decoder `rFullT`
--
--   - `Solutions.IMPL.ALG.CSC1`: IMPL-ALG / CSC1 — certificates of the completion step, part 1 (combinatorial scans)
--
--   - `Solutions.IMPL.SYN.InDec2`: IMPL/SYN/InDec2 — certificate of the raw inner decoder `rInnerDec`
--
--   - `Solutions.IMPL.SYN.GFcv`: IMPL/SYN/GFcv — certificate of the SYN fragment functional `fcValL` (as bit lists)
--
--   - `Solutions.IMPL.K2.Br1`: IMPL-K2 (3): certificate of `brStep` (given IMPL-FLOW's `capFlowL` certificate) and the shape lemma used for the space invariant of the pair loops.
--
--   - `Solutions.IMPL.K2.Br2`: IMPL-K2 (4): the pair loops `bridgesRaw` and `bridges` (k = 2 bridge recovery)
--
--   - `Solutions.IMPL.ALG.CSC2`: IMPL-ALG / CSC2 — certificates of the completion step, part 2
--
--   - `Solutions.IMPL.ALG.CSC3`: IMPL-ALG / CSC3 — certificates of the completion step, part 3 (field computations)
--
--   It builds on the parts `HRC_IMPL6`, `HRC_IMPL7`, `HRC_IMPL8`.
-- source:
--   Zhang–Chen–Shen, Hypergraph Recovery from Anonymous Projection Streams, STOC 2027 #167, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/167.pdf;

import Definitions.hex_55.hex_3a.Def_HRC_IMPL6
import Definitions.hex_83.hex_52.Def_HRC_IMPL7
import Definitions.hex_79.hex_75.Def_HRC_IMPL8

section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.SYN
open Turing.MultiTapeTM HypRecov.LS HypRecov.IMPL HypRecov.IMPL.ALG HypRecov.GF HypRecov.SYN
def gRootB (l : ℕ) : List Bool := gfMulX l (gfOne l)
def gamTerm (a b v j : ℕ) : List Bool :=
  gfMul b (gfEmb a b (gfPow a (gfOfNat a (v + 1)) j)) (gfPow b (gRootB b) j)
def rGam (n r v : ℕ) : List Bool :=
  (List.range (2 * r)).foldl (fun acc j => gfAdd acc (gamTerm (levA n) (levB n r) v j))
    (gfZero (levB n r))
def rAlphaL (n r : ℕ) (T : List ℕ) : List Bool :=
  T.foldl (fun acc v => gfAdd acc (rGam n r v)) (gfZero (levB n r))
def rFcVal (n r v j : ℕ) (C : List ℕ) : List Bool :=
  if C.contains v then
    gfAdd (gfMul (levB n r) (rGam n r v) (gfPow (levB n r) (rAlphaL n r C) (j + 1)))
      (gfMul (levB n r) (gfPow (levB n r) (rGam n r v) 2) (gfPow (levB n r) (rAlphaL n r C) j))
  else gfZero (levB n r)
theorem sum_map_foldl {α M : Type} [AddCommMonoid M] (f : α → M) (l : List α) (acc : M) :
    acc + (l.map f).sum = l.foldl (fun acc x => acc + f x) acc := by
  induction l generalizing acc with
  | nil => simp
  | cons x l ih => rw [List.map_cons, List.sum_cons, List.foldl_cons, ← ih, add_assoc]
theorem val_foldl {α : Type} {l : ℕ} (f : α → G l) (g : α → List Bool) (hfg : ∀ x, (f x).1 = g x)
    (xs : List α) (acc : G l) :
    (xs.foldl (fun acc x => acc + f x) acc).1 = xs.foldl (fun acc x => gfAdd acc (g x)) acc.1 := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    show List.foldl _ (gfAdd acc.1 (f x).1) xs = _
    rw [hfg]
theorem rGam_eq (n r v : ℕ) : ((gLD n r).gam r v).1 = rGam n r v := by
  unfold LabelData.gam rGam
  rw [← zero_add (List.sum _), sum_map_foldl]
  exact val_foldl _ _ (fun j => rfl) _ _
theorem rAlphaL_eq (n r : ℕ) (T : List ℕ) : ((gLD n r).alphaL r T).1 = rAlphaL n r T := by
  unfold LabelData.alphaL rAlphaL
  rw [← zero_add (List.sum _), sum_map_foldl]
  exact val_foldl _ _ (fun v => rGam_eq n r v) _ _
theorem rFcVal_eq (n r v j : ℕ) (C : List ℕ) :
    ((gLD n r).fcValL r v j C).1 = rFcVal n r v j C := by
  unfold LabelData.fcValL rFcVal
  by_cases h : v ∈ C
  · have hc : C.contains v = true := List.contains_iff_mem.2 h
    rw [if_pos h, if_pos hc, ← rGam_eq, ← rAlphaL_eq]; rfl
  · have hc : ¬ C.contains v = true := fun h' => h (List.contains_iff_mem.1 h')
    rw [if_neg h, if_neg hc]; rfl
theorem foldl_gfAdd_len {α : Type} (b : ℕ) (g : α → List Bool) (hg : ∀ a, (g a).length ≤ d b)
    (l : List α) (acc : List Bool) (h : acc.length ≤ d b) :
    (l.foldl (fun acc a => gfAdd acc (g a)) acc).length ≤ d b :=
  foldl_inv (fun s : List Bool => s.length ≤ d b) _ l acc h
    (fun _ a _ _ => (length_gfAdd_le _ _).trans (hg a))
theorem length_gamTerm_le (a b v j : ℕ) : (gamTerm a b v j).length ≤ d b := length_gfMul_le _ _ _
theorem length_rGam_le (n r v : ℕ) : (rGam n r v).length ≤ d (levB n r) :=
  foldl_gfAdd_len _ _ (fun j => length_gamTerm_le _ _ _ _) _ _ (length_gfZero _).le
theorem length_rAlphaL_le (n r : ℕ) (T : List ℕ) : (rAlphaL n r T).length ≤ d (levB n r) :=
  foldl_gfAdd_len _ _ (fun v => length_rGam_le _ _ _) _ _ (length_gfZero _).le
theorem length_rFcVal_le (n r v j : ℕ) (C : List ℕ) : (rFcVal n r v j C).length ≤ d (levB n r) := by
  unfold rFcVal; split_ifs
  · exact (length_gfAdd_le _ _).trans (length_gfMul_le _ _ _)
  · exact (length_gfZero _).le
def ΦLab (n r : ℕ) : ℕ := wG (levB n r) + wG (levA n) + (2 * r + 1) * ((2 * r).bits.length + 1)
theorem ΦLab_ge (n r : ℕ) :
    wG (levB n r) ≤ ΦLab n r ∧ wG (levA n) ≤ ΦLab n r ∧ r ≤ ΦLab n r ∧
      (2 * r + 1) * ((2 * r).bits.length + 1) ≤ ΦLab n r ∧ 3 * d (levB n r) ≤ ΦLab n r := by
  unfold ΦLab
  have e2 : wG (levB n r) = 3 * d (levB n r) + 1 := rfl
  have h : 2 * r + 1 ≤ (2 * r + 1) * ((2 * r).bits.length + 1) := Nat.le_mul_of_pos_right _ (by omega)
  refine ⟨by omega, by omega, by omega, by omega, by omega⟩
section Comp
variable {γ : Type} {sz : γ → ℕ} {encIn : γ ↪ List Bool}
theorem levB_C' {n r : γ → ℕ} (hn : PL sz n encIn Turing.MultiTapeTM.encNat) (hr : PL sz r encIn Turing.MultiTapeTM.encNat)
    (hw : ∀ x, ΦLab (n x) (r x) ≤ sz x) : PL sz (fun x => levB (n x) (r x)) encIn Turing.MultiTapeTM.encNat :=
  levB_C hn hr fun x => (ΦLab_ge (n x) (r x)).2.2.1.trans (hw x)
theorem hwB {n r : γ → ℕ} (hw : ∀ x, ΦLab (n x) (r x) ≤ sz x) (x : γ) :
    wG (levB (n x) (r x)) ≤ sz x := (ΦLab_ge (n x) (r x)).1.trans (hw x)
theorem hwA {n r : γ → ℕ} (hw : ∀ x, ΦLab (n x) (r x) ≤ sz x) (x : γ) :
    wG (levA (n x)) ≤ sz x := (ΦLab_ge (n x) (r x)).2.1.trans (hw x)
theorem gRootB_C {n r : γ → ℕ} (hn : PL sz n encIn Turing.MultiTapeTM.encNat) (hr : PL sz r encIn Turing.MultiTapeTM.encNat)
    (hw : ∀ x, ΦLab (n x) (r x) ≤ sz x) :
    PL sz (fun x => gRootB (levB (n x) (r x))) encIn eB := by
  have hb := levB_C' hn hr hw
  have h1 : PL sz (fun x => gfOne (levB (n x) (r x))) encIn eB := gfOne_pl.comp_le hb (hwB hw)
  exact gfMulX_pl.comp_le (g := fun x => (levB (n x) (r x), gfOne (levB (n x) (r x))))
    (hb.prod h1) (hwB hw)
theorem gamTerm_C {n r v j : γ → ℕ} (hn : PL sz n encIn Turing.MultiTapeTM.encNat) (hr : PL sz r encIn Turing.MultiTapeTM.encNat)
    (hv : PL sz v encIn Turing.MultiTapeTM.encNat) (hj : PL sz j encIn Turing.MultiTapeTM.encNat) (hw : ∀ x, ΦLab (n x) (r x) ≤ sz x) :
    PL sz (fun x => gamTerm (levA (n x)) (levB (n x) (r x)) (v x) (j x)) encIn eB := by
  have ha : PL sz (fun x => levA (n x)) encIn Turing.MultiTapeTM.encNat := levA_C hn
  have hb := levB_C' hn hr hw
  have hbeta : PL sz (fun x => gfOfNat (levA (n x)) (v x + 1)) encIn eB :=
    gfOfNat_pl.comp_le (g := fun x => (levA (n x), v x + 1)) (ha.prod (PL.natAdd' hv (PL.const 1)))
      (hwA hw)
  have hbp : PL sz (fun x => gfPow (levA (n x)) (gfOfNat (levA (n x)) (v x + 1)) (j x)) encIn eB :=
    gfPow_pl.comp_le (g := fun x => (levA (n x), gfOfNat (levA (n x)) (v x + 1), j x))
      (ha.prod (hbeta.prod hj)) (hwA hw)
  have hemb : PL sz (fun x => gfEmb (levA (n x)) (levB (n x) (r x))
      (gfPow (levA (n x)) (gfOfNat (levA (n x)) (v x + 1)) (j x))) encIn eB :=
    gfEmb_pl.comp_le (g := fun x => (levA (n x), levB (n x) (r x),
      gfPow (levA (n x)) (gfOfNat (levA (n x)) (v x + 1)) (j x))) (ha.prod (hb.prod hbp)) (hwB hw)
  have hzp : PL sz (fun x => gfPow (levB (n x) (r x)) (gRootB (levB (n x) (r x))) (j x)) encIn eB :=
    gfPow_pl.comp_le (g := fun x => (levB (n x) (r x), gRootB (levB (n x) (r x)), j x))
      (hb.prod ((gRootB_C hn hr hw).prod hj)) (hwB hw)
  exact gfMul_pl.comp_le (g := fun x => (levB (n x) (r x), gfEmb (levA (n x)) (levB (n x) (r x))
      (gfPow (levA (n x)) (gfOfNat (levA (n x)) (v x + 1)) (j x)),
      gfPow (levB (n x) (r x)) (gRootB (levB (n x) (r x))) (j x)))
    (hb.prod (hemb.prod hzp)) (hwB hw)
theorem rGam_C {n r v : γ → ℕ} (hn : PL sz n encIn Turing.MultiTapeTM.encNat) (hr : PL sz r encIn Turing.MultiTapeTM.encNat)
    (hv : PL sz v encIn Turing.MultiTapeTM.encNat) (hw : ∀ x, ΦLab (n x) (r x) ≤ sz x) :
    PL sz (fun x => rGam (n x) (r x) (v x)) encIn eB := by
  have hb := levB_C' hn hr hw
  have hlist : PL sz (fun x => List.range (2 * r x)) encIn (encList Turing.MultiTapeTM.encNat) :=
    PL.range' (PL.natMul' (PL.const 2) hr) fun x => (ΦLab_ge (n x) (r x)).2.2.2.1.trans (hw x)
  have hinit : PL sz (fun x => gfZero (levB (n x) (r x))) encIn eB := gfZero_pl.comp_le hb (hwB hw)
  have hx : PL (fun q : (γ × List Bool) × ℕ => sz q.1.1) (fun q => q.1.1)
      (encPair (encPair encIn eB) Turing.MultiTapeTM.encNat) encIn := PL.fst' pl1
  have hterm : PL (fun q : (γ × List Bool) × ℕ => sz q.1.1)
      (fun q => gamTerm (levA (n q.1.1)) (levB (n q.1.1) (r q.1.1)) (v q.1.1) q.2)
      (encPair (encPair encIn eB) Turing.MultiTapeTM.encNat) eB :=
    gamTerm_C (hn.comp_le hx fun _ => le_rfl) (hr.comp_le hx fun _ => le_rfl)
      (hv.comp_le hx fun _ => le_rfl) pl2 fun q => hw q.1.1
  have hstep : PL (fun q : (γ × List Bool) × ℕ => sz q.1.1)
      (fun q => gfAdd q.1.2 (gamTerm (levA (n q.1.1)) (levB (n q.1.1) (r q.1.1)) (v q.1.1) q.2))
      (encPair (encPair encIn eB) Turing.MultiTapeTM.encNat) eB :=
    PL.ls₂ LS.gfAdd (PL.snd' pl1) hterm
  have h := PL.foldW (encA := Turing.MultiTapeTM.encNat) (encS := eB) (list := fun x => List.range (2 * r x))
    (init := fun x => gfZero (levB (n x) (r x)))
    (step := fun (x : γ) (acc : List Bool) (j : ℕ) =>
      gfAdd acc (gamTerm (levA (n x)) (levB (n x) (r x)) (v x) j))
    hlist hinit hstep
    ⟨1, fun x i _ => by
      have h1 := foldl_gfAdd_len (levB (n x) (r x))
        (fun j => gamTerm (levA (n x)) (levB (n x) (r x)) (v x) j)
        (fun j => length_gamTerm_le (levA (n x)) (levB (n x) (r x)) (v x) j)
        ((List.range (2 * r x)).take i) _ (length_gfZero _).le
      rw [length_eB]
      have := (ΦLab_ge (n x) (r x)).2.2.2.2
      have := hw x
      omega⟩
  exact h.congr fun x => rfl
theorem rAlphaL_C {n r : γ → ℕ} {T : γ → List ℕ} (hn : PL sz n encIn Turing.MultiTapeTM.encNat)
    (hr : PL sz r encIn Turing.MultiTapeTM.encNat) (hT : PL sz T encIn (encList Turing.MultiTapeTM.encNat))
    (hw : ∀ x, ΦLab (n x) (r x) ≤ sz x) :
    PL sz (fun x => rAlphaL (n x) (r x) (T x)) encIn eB := by
  have hb := levB_C' hn hr hw
  have hinit : PL sz (fun x => gfZero (levB (n x) (r x))) encIn eB := gfZero_pl.comp_le hb (hwB hw)
  have hx : PL (fun q : (γ × List Bool) × ℕ => sz q.1.1) (fun q => q.1.1)
      (encPair (encPair encIn eB) Turing.MultiTapeTM.encNat) encIn := PL.fst' pl1
  have hstep : PL (fun q : (γ × List Bool) × ℕ => sz q.1.1)
      (fun q => gfAdd q.1.2 (rGam (n q.1.1) (r q.1.1) q.2)) (encPair (encPair encIn eB) Turing.MultiTapeTM.encNat) eB :=
    PL.ls₂ LS.gfAdd (PL.snd' pl1) (rGam_C (hn.comp_le hx fun _ => le_rfl)
      (hr.comp_le hx fun _ => le_rfl) pl2 fun q => hw q.1.1)
  have h := PL.foldW (encA := Turing.MultiTapeTM.encNat) (encS := eB) (list := T)
    (init := fun x => gfZero (levB (n x) (r x)))
    (step := fun (x : γ) (acc : List Bool) (v : ℕ) => gfAdd acc (rGam (n x) (r x) v))
    hT hinit hstep
    ⟨1, fun x i _ => by
      have h1 := foldl_gfAdd_len (levB (n x) (r x)) (fun v => rGam (n x) (r x) v)
        (fun v => length_rGam_le (n x) (r x) v)
        ((T x).take i) _ (length_gfZero _).le
      rw [length_eB]
      have := (ΦLab_ge (n x) (r x)).2.2.2.2
      have := hw x
      omega⟩
  exact h.congr fun x => rfl
def fcA (n r v j : ℕ) (C : List ℕ) : List Bool :=
  gfMul (levB n r) (rGam n r v) (gfPow (levB n r) (rAlphaL n r C) (j + 1))
def fcB (n r v j : ℕ) (C : List ℕ) : List Bool :=
  gfMul (levB n r) (gfPow (levB n r) (rGam n r v) 2) (gfPow (levB n r) (rAlphaL n r C) j)
theorem rFcVal_eq_ite (n r v j : ℕ) (C : List ℕ) :
    rFcVal n r v j C = if C.contains v then gfAdd (fcA n r v j C) (fcB n r v j C)
      else gfZero (levB n r) := rfl
theorem fcA_C {n r v j : γ → ℕ} {C : γ → List ℕ} (hn : PL sz n encIn Turing.MultiTapeTM.encNat)
    (hr : PL sz r encIn Turing.MultiTapeTM.encNat) (hv : PL sz v encIn Turing.MultiTapeTM.encNat) (hj : PL sz j encIn Turing.MultiTapeTM.encNat)
    (hC : PL sz C encIn (encList Turing.MultiTapeTM.encNat)) (hw : ∀ x, ΦLab (n x) (r x) ≤ sz x) :
    PL sz (fun x => fcA (n x) (r x) (v x) (j x) (C x)) encIn eB := by
  have hb := levB_C' hn hr hw
  have hp : PL sz (fun x => gfPow (levB (n x) (r x)) (rAlphaL (n x) (r x) (C x)) (j x + 1)) encIn eB :=
    gfPow_pl.comp_le (g := fun x => (levB (n x) (r x), rAlphaL (n x) (r x) (C x), j x + 1))
      (hb.prod ((rAlphaL_C hn hr hC hw).prod (PL.natAdd' hj (PL.const 1)))) (hwB hw)
  exact gfMul_pl.comp_le (g := fun x => (levB (n x) (r x), rGam (n x) (r x) (v x),
      gfPow (levB (n x) (r x)) (rAlphaL (n x) (r x) (C x)) (j x + 1)))
    (hb.prod ((rGam_C hn hr hv hw).prod hp)) (hwB hw)
theorem fcB_C {n r v j : γ → ℕ} {C : γ → List ℕ} (hn : PL sz n encIn Turing.MultiTapeTM.encNat)
    (hr : PL sz r encIn Turing.MultiTapeTM.encNat) (hv : PL sz v encIn Turing.MultiTapeTM.encNat) (hj : PL sz j encIn Turing.MultiTapeTM.encNat)
    (hC : PL sz C encIn (encList Turing.MultiTapeTM.encNat)) (hw : ∀ x, ΦLab (n x) (r x) ≤ sz x) :
    PL sz (fun x => fcB (n x) (r x) (v x) (j x) (C x)) encIn eB := by
  have hb := levB_C' hn hr hw
  have hp1 : PL sz (fun x => gfPow (levB (n x) (r x)) (rGam (n x) (r x) (v x)) 2) encIn eB :=
    gfPow_pl.comp_le (g := fun x => (levB (n x) (r x), rGam (n x) (r x) (v x), 2))
      (hb.prod ((rGam_C hn hr hv hw).prod (PL.const 2))) (hwB hw)
  have hp2 : PL sz (fun x => gfPow (levB (n x) (r x)) (rAlphaL (n x) (r x) (C x)) (j x)) encIn eB :=
    gfPow_pl.comp_le (g := fun x => (levB (n x) (r x), rAlphaL (n x) (r x) (C x), j x))
      (hb.prod ((rAlphaL_C hn hr hC hw).prod hj)) (hwB hw)
  exact gfMul_pl.comp_le (g := fun x => (levB (n x) (r x),
      gfPow (levB (n x) (r x)) (rGam (n x) (r x) (v x)) 2,
      gfPow (levB (n x) (r x)) (rAlphaL (n x) (r x) (C x)) (j x)))
    (hb.prod (hp1.prod hp2)) (hwB hw)
theorem rFcVal_C {n r v j : γ → ℕ} {C : γ → List ℕ} (hn : PL sz n encIn Turing.MultiTapeTM.encNat)
    (hr : PL sz r encIn Turing.MultiTapeTM.encNat) (hv : PL sz v encIn Turing.MultiTapeTM.encNat) (hj : PL sz j encIn Turing.MultiTapeTM.encNat)
    (hC : PL sz C encIn (encList Turing.MultiTapeTM.encNat)) (hw : ∀ x, ΦLab (n x) (r x) ≤ sz x) :
    PL sz (fun x => rFcVal (n x) (r x) (v x) (j x) (C x)) encIn eB := by
  have hc : PL sz (fun x => (C x).contains (v x)) encIn encBool := PL.contains' hC hv
  have hadd : PL sz (fun x => gfAdd (fcA (n x) (r x) (v x) (j x) (C x))
      (fcB (n x) (r x) (v x) (j x) (C x))) encIn eB :=
    PL.ls₂ LS.gfAdd (fcA_C hn hr hv hj hC hw) (fcB_C hn hr hv hj hC hw)
  have hz : PL sz (fun x => gfZero (levB (n x) (r x))) encIn eB :=
    gfZero_pl.comp_le (levB_C' hn hr hw) (hwB hw)
  have h := PL.ite (c := fun x => (C x).contains (v x))
    (f := fun x => gfAdd (fcA (n x) (r x) (v x) (j x) (C x)) (fcB (n x) (r x) (v x) (j x) (C x)))
    (g := fun x => gfZero (levB (n x) (r x))) hc hadd hz
  exact h.congr fun x => (rFcVal_eq_ite _ _ _ _ _).symm
end Comp
theorem rAlphaL_inO : PL (fun q : ℕ × ℕ × List ℕ => ΦLab q.1 q.2.1)
    (fun q => rAlphaL q.1 q.2.1 q.2.2) (encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat (encList Turing.MultiTapeTM.encNat))) eB :=
  rAlphaL_C (PL.fst' PL.id) (PL.fst' (PL.snd' PL.id)) (PL.snd' (PL.snd' PL.id)) fun _ => le_rfl
theorem rFcVal_inO : PL (fun q : ℕ × ℕ × ℕ × ℕ × List ℕ => ΦLab q.1 q.2.1)
    (fun q => rFcVal q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)
    (encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat (encList Turing.MultiTapeTM.encNat))))) eB :=
  rFcVal_C (PL.fst' PL.id) (PL.fst' (PL.snd' PL.id)) (PL.fst' (PL.snd' (PL.snd' PL.id)))
    (PL.fst' (PL.snd' (PL.snd' (PL.snd' PL.id)))) (PL.snd' (PL.snd' (PL.snd' (PL.snd' PL.id))))
    fun _ => le_rfl
end HypRecov.IMPL.SYN

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.SYN
open HypRecov.IMPL HypRecov.GF HypRecov.SYN HypRecov.LA
def rHank (s : List (List Bool)) (m : ℕ) : List (List (List Bool)) :=
  (List.range m).map fun i => (List.range m).map fun j => s.getD (i + j) []
def rRhs (s : List (List Bool)) (m : ℕ) : List (List Bool) :=
  (List.range m).map fun i => s.getD (m + i) []
def rConnTry (a : ℕ) (s : List (List Bool)) (m : ℕ) : Option (List (List Bool)) :=
  if (rGauss (gfOps a) (rHank s m) (rRhs s m)).1 then
    some ((rGauss (gfOps a) (rHank s m) (rRhs s m)).2 ++ [gfOne a]) else none
def rConnPoly (a r : ℕ) (s : List (List Bool)) : Option (List (List Bool)) :=
  (List.range (r + 1)).reverse.findSome? fun m => rConnTry a s (min m r)
def rCoords (n r : ℕ) (x : List Bool) : List (List Bool) :=
  (List.range (2 * r)).map fun j => gfCoord (levA n) (levB n r) (gfFit (levB n r) x) j
def rRootT (n : ℕ) (P : List (List Bool)) : List ℕ :=
  (List.range n).filter fun v =>
    gfEq (rEval (gfOps (levA n)) P (gfOfNat (levA n) (v + 1))) (gfZero (levA n))
def rInnerFin (n r : ℕ) (x : List Bool) (P : List (List Bool)) : Option (List ℕ) :=
  if decide ((rRootT n P).length ≤ r) && gfEq (rAlphaL n r (rRootT n P)) (gfFit (levB n r) x)
  then some (rRootT n P) else none
def rInnerDec (n r : ℕ) (x : List Bool) : Option (List ℕ) :=
  if (rConnPoly (levA n) r (rCoords n r x)).isSome then
    rInnerFin n r x ((rConnPoly (levA n) r (rCoords n r x)).getD [])
  else none
theorem findSome_congr {α β : Type} (f g : α → Option β) :
    ∀ l : List α, (∀ x ∈ l, f x = g x) → l.findSome? f = l.findSome? g
  | [], _ => rfl
  | a :: l, h => by
    rw [List.findSome?_cons, List.findSome?_cons, h a (List.mem_cons_self ..),
      findSome_congr f g l fun x hx => h x (List.mem_cons_of_mem _ hx)]
theorem findSome_map {α β γ : Type} (f : α → Option β) (g : β → γ) :
    ∀ l : List α, (l.findSome? f).map g = l.findSome? fun x => (f x).map g
  | [] => rfl
  | a :: l => by
    rw [List.findSome?_cons, List.findSome?_cons]
    cases f a with
    | none => exact findSome_map f g l
    | some b => rfl
variable {F : Type} [Field F] [DecidableEq F]
theorem connAux_eq (s : List F) : ∀ K : ℕ,
    connAux s K = (List.range (K + 1)).reverse.findSome? (connTry s)
  | 0 => by
    show connTry s 0 = [0].findSome? (connTry s)
    rw [List.findSome?_cons]
    cases connTry s 0 <;> rfl
  | K + 1 => by
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.findSome?_cons, ← connAux_eq s K, connAux]
    cases connTry s (K + 1) <;> rfl
theorem mkB_nil (l : ℕ) : GFB.mkB l [] = (0 : G l) := GFB.ext (by simp [gfFit, gfZero])
theorem getD_map_val {l : ℕ} : ∀ (s : List (G l)) (k : ℕ),
    GFB.mkB l ((s.map Subtype.val).getD k []) = s.getD k 0
  | [], k => by simp only [List.map_nil, List.getD_nil]; exact mkB_nil l
  | y :: s, 0 => by simp only [List.map_cons, List.getD_cons_zero]; exact GFB.mkB_val y
  | y :: s, k + 1 => by simp only [List.map_cons, List.getD_cons_succ]; exact getD_map_val s k
theorem neg_G {l : ℕ} (y : G l) : -y = y := Subtype.ext rfl
theorem rConnTry_sem (a : ℕ) (s : List (G a)) (m : ℕ) :
    (connTry s m).map (List.map Subtype.val) = rConnTry a (s.map Subtype.val) m := by
  have hA : (rHank (s.map Subtype.val) m).map (List.map (GFB.mkB a)) = hankelMat s m := by
    simp only [rHank, hankelMat, List.map_map, Function.comp_def, getD_map_val]
  have hb : (rRhs (s.map Subtype.val) m).map (GFB.mkB a) = hankelRhs s m := by
    simp only [rRhs, hankelRhs, List.map_map, Function.comp_def, getD_map_val, neg_G]
  have hsem := sem_gaussSolve (gfOps_closed a) (gfHom a) (gf_val_mk a)
    (rHank (s.map Subtype.val) m) (rRhs (s.map Subtype.val) m)
  rw [hA, hb] at hsem
  unfold connTry rConnTry
  revert hsem
  cases gaussSolve (hankelMat s m) (hankelRhs s m) with
  | none =>
    intro hsem
    split_ifs at hsem ⊢
    · simp at hsem
    · rfl
  | some x =>
    intro hsem
    split_ifs at hsem ⊢
    · have e := Option.some.inj hsem
      show some ((x ++ [1]).map Subtype.val) = some (_ ++ _)
      rw [← e]
      exact congrArg some (List.map_append ..)
    · simp at hsem
theorem rConnPoly_sem (a r : ℕ) (s : List (G a)) :
    (connPoly r s).map (List.map Subtype.val) = rConnPoly a r (s.map Subtype.val) := by
  unfold connPoly rConnPoly
  rw [connAux_eq]
  refine (findSome_map _ _ _).trans (findSome_congr _ _ _ fun m hm => ?_)
  rw [List.mem_reverse, List.mem_range] at hm
  rw [min_eq_left (by omega), rConnTry_sem]
theorem rCoords_eq (n r : ℕ) (x : List Bool) :
    ((List.range (2 * r)).map ((gLD n r).coord (GFB.mkB (levB n r) x))).map Subtype.val =
      rCoords n r x := by
  unfold rCoords; exact List.map_map ..
theorem pEval_val (a : ℕ) (P : List (G a)) (z : G a) :
    (pEval P z).1 = rEval (gfOps a) (P.map Subtype.val) z.1 := by
  have h := rEval_map (gfHom a) P z
  rw [rEval_field] at h
  exact h.symm
theorem rRootT_eq (n r : ℕ) (P : List (G (levA n))) :
    (List.range n).filter (fun v => decide (pEval P ((gLD n r).β v) = 0)) =
      rRootT n (P.map Subtype.val) := by
  unfold rRootT
  congr 1
  funext v
  rw [GFB.decide_eq, pEval_val]
  rfl
theorem rInnerFin_eq (n r : ℕ) (x : List Bool) (P : List (G (levA n))) :
    rInnerFin n r x (P.map Subtype.val) =
      (if decide (((List.range n).filter (fun v => decide (pEval P ((gLD n r).β v) = 0))).length ≤ r) &&
          (gLD n r).alphaL r ((List.range n).filter (fun v => decide (pEval P ((gLD n r).β v) = 0))) ==
            GFB.mkB (levB n r) x
        then some ((List.range n).filter (fun v => decide (pEval P ((gLD n r).β v) = 0))) else none) := by
  unfold rInnerFin
  rw [← rRootT_eq n r P, ← rAlphaL_eq, beq_eq_decide, GFB.decide_eq]
  rfl
theorem rInnerDec_eq (n r : ℕ) (x : List Bool) :
    rInnerDec n r x = gInnerDec n r (GFB.mkB (levB n r) x) := by
  unfold gInnerDec LabelData.innerDec rInnerDec
  have hc := rConnPoly_sem (levA n) r ((List.range (2 * r)).map ((gLD n r).coord
    (GFB.mkB (levB n r) x)))
  rw [rCoords_eq] at hc
  rw [← hc]
  cases connPoly r ((List.range (2 * r)).map ((gLD n r).coord (GFB.mkB (levB n r) x))) with
  | none => rfl
  | some P => exact rInnerFin_eq n r x P
end HypRecov.IMPL.SYN

end
section
set_option linter.dupNamespace false
set_option linter.unusedSectionVars false
namespace HypRecov.IMPL.SYN
open HypRecov.IMPL HypRecov.LA HypRecov.SYN HypRecov.GF FOps
def gDecR (n r : ℕ) (z : List Bool) : Option (List ℕ) :=
  if n < r then none else rInnerDec n (min r n) z
def gLabR (n r : ℕ) (T : List ℕ) : List Bool :=
  if n < r then gfZero (levB n r) else rAlphaL n (min r n) T
def gOuterA (n r Kb : ℕ) (T : List (List Bool)) : Option (List (List ℕ × List Bool)) :=
  rOuter (gfOps (levB n r)) (rPadeLam (gfOps (levB n r)))
    (rRootsTrG (gfOps (levB n r)) (d (levB n r)) (d (levB n r)) (gRootB (levB n r)))
    (rPadeCoef (gfOps (levB n r))) (gDecR n r) (rAlphaL n r) r Kb T
def gOuterR (n r Kb : ℕ) (T : List (List Bool)) : Option (List (List ℕ × List Bool)) :=
  rOuter (gfOps (levB n r)) (rPadeLam (gfOps (levB n r)))
    (rRootsTrG (gfOps (levB n r)) (d (levB n r)) (d (levB n r)) (gRootB (levB n r)))
    (rPadeCoef (gfOps (levB n r))) (gDecR n r) (gLabR n r) r Kb T
def gFullA (n r Kb : ℕ) (T : List (List Bool)) (S : List ℕ) : Option (List (List ℕ)) :=
  rFullT (gfOps (levB n r)) (gOuterA n r Kb) (rAlphaL n r) S
    ((T.take (2 * Kb)).map (gfFit (levB n r)))
def gFullT (n r Kb : ℕ) (T : List (List Bool)) (S : List ℕ) : Option (List (List ℕ)) :=
  rFullT (gfOps (levB n r)) (gOuterR n r Kb) (gLabR n r) S
    ((T.take (2 * Kb)).map (gfFit (levB n r)))
theorem rOuter_nil_of_dec_none {R : Type} (O : FOps R) (lamF : ℕ → List R → Option (List R))
    (rootsF : List R → Option (List R)) (coefF : ℕ → List R → List R → R → R)
    (dec : R → Option (List ℕ)) (lab lab' : List ℕ → R) (r Kb : ℕ) (S : List R)
    (hdec : ∀ z, dec z = none) :
    rOuter O lamF rootsF coefF dec lab r Kb S = rOuter O lamF rootsF coefF dec lab' r Kb S ∧
      (rOuter O lamF rootsF coefF dec lab r Kb S = none ∨
        rOuter O lamF rootsF coefF dec lab r Kb S = some []) := by
  unfold rOuter
  cases lamF Kb S with
  | none => simp
  | some lam =>
    simp only [Option.bind_some]
    cases rootsF (rMonic O lam) with
    | none => simp
    | some ws =>
      simp only [Option.bind_some]
      cases ws with
      | nil =>
        simp only [List.map_nil, rMapM_eq, List.mapM_nil]
        refine ⟨rfl, ?_⟩
        show (if rOChk O lab r Kb S [] = true then some [] else none) = none ∨
          (if rOChk O lab r Kb S [] = true then some [] else none) = some []
        split_ifs <;> simp
      | cons w ws =>
        simp [rMapM_eq, List.mapM_cons, hdec]
theorem gFullT_eq_gFullA (n r Kb : ℕ) (T : List (List Bool)) (S : List ℕ) :
    gFullT n r Kb T S = gFullA n r Kb T S := by
  by_cases hnr : n < r
  · have hdec : ∀ z, gDecR n r z = none := fun z => by simp [gDecR, hnr]
    unfold gFullT gFullA gOuterR gOuterA rFullT
    dsimp only
    obtain ⟨e, h⟩ := rOuter_nil_of_dec_none (gfOps (levB n r)) (rPadeLam (gfOps (levB n r)))
      (rRootsTrG (gfOps (levB n r)) (d (levB n r)) (d (levB n r)) (gRootB (levB n r)))
      (rPadeCoef (gfOps (levB n r))) (gDecR n r) (gLabR n r) (rAlphaL n r) r Kb
      ((T.take (2 * Kb)).map (gfFit (levB n r))) hdec
    rw [← e]
    rcases h with h | h <;> rw [h] <;> rfl
  · have : gLabR n r = rAlphaL n r := funext fun T => by
      simp [gLabR, hnr, min_eq_left (show r ≤ n by omega)]
    unfold gFullT gFullA gOuterR gOuterA
    rw [this]
theorem pAdd_take {F : Type} [Field F] : ∀ (a b : List F) (m : ℕ),
    (pAdd a b).take m = pAdd (a.take m) (b.take m)
  | [], b, m => by simp [pAdd]
  | a :: p, [], m => by cases m <;> simp [pAdd]
  | a :: p, b :: q, 0 => by simp [pAdd]
  | a :: p, b :: q, m + 1 => by simp [pAdd, pAdd_take p q m]
theorem pMul_take {F : Type} [Field F] : ∀ (p q : List F) (m : ℕ),
    (pMul p q).take m = (pMul p (q.take m)).take m
  | [], q, m => by simp [pMul]
  | a :: p, q, 0 => by simp
  | a :: p, q, m + 1 => by
    simp only [pMul, pAdd_take, pScale, List.map_take, List.take_take, min_self,
      List.take_succ_cons]
    rw [pMul_take p q m, pMul_take p (q.take (m + 1)) m, List.take_take, min_eq_left (by omega)]
theorem pMul_take_le {F : Type} [Field F] (p q : List F) {m m' : ℕ} (h : m ≤ m') :
    (pMul p q).take m = (pMul p (q.take m')).take m := by
  rw [pMul_take p q m, pMul_take p (q.take m') m, List.take_take, min_eq_left h]
theorem padeLam_take {F : Type} [Field F] [DecidableEq F] (K : ℕ) (s : List F) :
    PADE.padeLam K s = PADE.padeLam K (s.take (2 * K)) := by
  unfold PADE.padeLam
  rw [List.take_take, min_self]
theorem padeCoef_take {F : Type} [Field F] [DecidableEq F] (K : ℕ) (s lam : List F) (x : F) :
    PADE.padeCoef K s lam x = PADE.padeCoef K (s.take (2 * K)) lam x := by
  unfold PADE.padeCoef PADE.padeOmega
  rw [pMul_take_le lam s (show K ≤ 2 * K by omega)]
theorem all_congr_mem {α : Type} {f g : α → Bool} : ∀ {l : List α}, (∀ a ∈ l, f a = g a) →
    l.all f = l.all g
  | [], _ => rfl
  | a :: l, h => by
    rw [List.all_cons, List.all_cons, h a (List.mem_cons_self ..),
      all_congr_mem fun x hx => h x (List.mem_cons_of_mem _ hx)]
theorem rOChk_take {R : Type} (O : FOps R) (lab : List ℕ → R) (r Kb : ℕ) (S : List R)
    (L : List (List ℕ × R)) : rOChk O lab r Kb S L = rOChk O lab r Kb (S.take (2 * Kb)) L := by
  unfold rOChk
  congr 1
  refine all_congr_mem fun j hj => ?_
  rw [List.mem_range] at hj
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hj]
theorem rOuter_take {R : Type} (O : FOps R) (lamF : ℕ → List R → Option (List R))
    (rootsF : List R → Option (List R)) (coefF : ℕ → List R → List R → R → R)
    (dec : R → Option (List ℕ)) (lab : List ℕ → R) (r Kb : ℕ) (S : List R)
    (hlam : ∀ S, lamF Kb S = lamF Kb (S.take (2 * Kb)))
    (hcoef : ∀ S lam x, coefF Kb S lam x = coefF Kb (S.take (2 * Kb)) lam x) :
    rOuter O lamF rootsF coefF dec lab r Kb S =
      rOuter O lamF rootsF coefF dec lab r Kb (S.take (2 * Kb)) := by
  have hc : coefF Kb S = coefF Kb (S.take (2 * Kb)) := funext fun lam => funext (hcoef S lam)
  unfold rOuter
  rw [← hlam S, hc]
  simp only [← rOChk_take]
theorem innerDec_length_le {E K : Type} [Field E] [DecidableEq E] [Field K] [DecidableEq K]
    (L : LabelData E K) {n r : ℕ} {x : K} {T : List ℕ} (h : L.innerDec n r x = some T) :
    T.length ≤ n := by
  rw [(L.innerDec_sound h).1, SYN.length_canon]
  exact (Finset.card_le_univ _).trans (by simp)
theorem length_synd {K : Type} [Field K] (n Kb : ℕ) (R : ℕ → ℕ → K) (S : List ℕ) :
    (synd n Kb R S).length = 2 * Kb := by simp [synd]
theorem outerDec_guard (n r Kb : ℕ) (T : List (G (levB n r))) :
    outerDec PADE.padeLam PADE.padeCoef (d (levB n r)) (gBasis n r) ((gLD n r).innerDec n r)
        ((gLD n r).alphaL r) r Kb T =
      rOuter (fieldOps (G (levB n r))) PADE.padeLam (rootsTr (d (levB n r)) (gBasis n r))
        PADE.padeCoef (fun z => if n < r then none else (gLD n r).innerDec n r z)
        ((gLD n r).alphaL r) r Kb T := by
  rw [← rOuter_field]
  by_cases hnr : n < r
  · simp only [hnr, if_true]
    exact rOuter_dec_none _ _ _ _ _ _ _ _ _ fun z T hT => by
      have := innerDec_length_le _ hT; omega
  · simp only [hnr, if_false]
theorem gOuterA_map (n r Kb : ℕ) (T : List (G (levB n r))) :
    gOuterA n r Kb (T.map Subtype.val) =
      (outerDec PADE.padeLam PADE.padeCoef (d (levB n r)) (gBasis n r) ((gLD n r).innerDec n r)
        ((gLD n r).alphaL r) r Kb T).map (List.map fun p => (p.1, p.2.1)) := by
  rw [outerDec_guard]
  have hh := gfHom (levB n r)
  refine rOuter_map hh _ _ _ _ _ _ _ _ _ _ r Kb T ?_ ?_ ?_ ?_ ?_
  · rw [rPadeLam_map hh, rPadeLam_field]
  · intro P
    have := rRootsTrG_map hh (d (levB n r)) (d (levB n r)) (gRoot (levB n r)) P
    rw [rRootsTrG_field] at this
    exact this
  · intro lam x
    rw [rPadeCoef_map hh, rPadeCoef_field]
  · intro z
    unfold gDecR
    split_ifs with hnr
    · rfl
    · rw [min_eq_left (by omega), rInnerDec_eq, GFB.mkB_val]; rfl
  · intro T'
    exact (rAlphaL_eq n r T').symm
theorem fit_map_val' (l : ℕ) : ∀ (m : ℕ) (T : List {x : List Bool // x.length = d l}),
    ((T.map Subtype.val).take m).map (gfFit l) = (T.take m).map Subtype.val
  | _, [] => by simp
  | 0, _ :: _ => by simp
  | m + 1, y :: T => by
    simp only [List.map_cons, List.take_succ_cons]
    rw [fit_map_val' l m T, gfFit_of_length y.2]
theorem fit_map_val (l m : ℕ) (T : List (GFB l)) :
    ((T.map Subtype.val).take m).map (gfFit l) = (T.take m).map Subtype.val :=
  fit_map_val' l m T
theorem gFull_sem (n r Kb : ℕ) (T : List (G (levB n r))) (S : List ℕ) :
    rFullT (fieldOps (G (levB n r)))
        (outerDec PADE.padeLam PADE.padeCoef (d (levB n r)) (gBasis n r) ((gLD n r).innerDec n r)
          ((gLD n r).alphaL r) r Kb) ((gLD n r).alphaL r) S T =
      gFullT n r Kb (T.map Subtype.val) S := by
  rw [gFullT_eq_gFullA]
  have htake : outerDec PADE.padeLam PADE.padeCoef (d (levB n r)) (gBasis n r)
      ((gLD n r).innerDec n r) ((gLD n r).alphaL r) r Kb T =
      outerDec PADE.padeLam PADE.padeCoef (d (levB n r)) (gBasis n r)
      ((gLD n r).innerDec n r) ((gLD n r).alphaL r) r Kb (T.take (2 * Kb)) := by
    rw [← rOuter_field, ← rOuter_field]
    exact rOuter_take _ _ _ _ _ _ _ _ _ (padeLam_take Kb) (padeCoef_take Kb)
  have h1 := rFullT_map (gfHom (levB n r))
    (outerDec PADE.padeLam PADE.padeCoef (d (levB n r)) (gBasis n r) ((gLD n r).innerDec n r)
      ((gLD n r).alphaL r) r Kb) (gOuterA n r Kb) ((gLD n r).alphaL r) (rAlphaL n r) S
    (T.take (2 * Kb)) (gOuterA_map n r Kb _) (fun T' => (rAlphaL_eq n r T').symm)
  have h2 : rFullT (fieldOps (G (levB n r)))
      (outerDec PADE.padeLam PADE.padeCoef (d (levB n r)) (gBasis n r) ((gLD n r).innerDec n r)
        ((gLD n r).alphaL r) r Kb) ((gLD n r).alphaL r) S T =
      rFullT (fieldOps (G (levB n r)))
      (outerDec PADE.padeLam PADE.padeCoef (d (levB n r)) (gBasis n r) ((gLD n r).innerDec n r)
        ((gLD n r).alphaL r) r Kb) ((gLD n r).alphaL r) S (T.take (2 * Kb)) := by
    unfold rFullT; rw [htake]
  exact h2.trans (h1.symm.trans (congrArg (rFullT (gfOps (levB n r)) (gOuterA n r Kb) (rAlphaL n r) S)
    (fit_map_val (levB n r) (2 * Kb) T).symm))
theorem gFullCutDec_eq_gFullT (n r Kb : ℕ) (R : ℕ → ℕ → G (levB n r)) (S : List ℕ) :
    gFullCutDec n r Kb R S = gFullT n r Kb ((synd n Kb R S).map Subtype.val) S := by
  unfold gFullCutDec
  rw [fullCutDec_eq_rFullT, gFull_sem]
end HypRecov.IMPL.SYN

end
section
set_option linter.dupNamespace false
set_option linter.unusedSectionVars false
namespace HypRecov.IMPL.SYN
open Turing.MultiTapeTM HypRecov.LS HypRecov.IMPL HypRecov.IMPL.ALG UFam
abbrev eNL : List ℕ ↪ List Bool := encList Turing.MultiTapeTM.encNat
variable {Y : Type} {sz : Y → ℕ} {encY : Y ↪ List Bool}
theorem lift1 {A B : Type} {encA : A ↪ List Bool} {encB : B ↪ List Bool} {f : Y → B}
    (h : PL sz f encY encB) : PL (fun q : Y × A => sz q.1) (fun q => f q.1) (encPair encY encA) encB :=
  h.comp_le pl1 (fun _ => le_rfl)
theorem memNL_pl {a : Y → List ℕ} {l : Y → List (List ℕ)} (ha : PL sz a encY eNL)
    (hl : PL sz l encY (encList eNL)) : PL sz (fun y => decide (a y ∈ l y)) encY encBool :=
  (PL.anyW (t := fun y b => decide (b = a y)) hl (PL.eqL pl2 (lift1 ha))).congr fun y => by
    rw [Bool.eq_iff_iff]; simp [List.any_eq_true]
theorem nodupStep_snd {α : Type} [DecidableEq α] :
    ∀ (l : List α) (b : Bool) (seen : List α), (l.foldl nodupStep (b, seen)).2 = seen ++ l
  | [], _, _ => by simp
  | a :: l, b, seen => by
    rw [List.foldl_cons, nodupStep, nodupStep_snd l]; simp
theorem nodupB_pl {l : Y → List (List ℕ)} (hl : PL sz l encY (encList eNL)) :
    PL sz (fun y => nodupB (l y)) encY encBool := by
  obtain ⟨c, hc⟩ := hl.length_le
  have hstep : PL (fun q : (Y × (Bool × List (List ℕ))) × List ℕ => sz q.1.1)
      (fun q => nodupStep q.1.2 q.2) (encPair (encPair encY (encPair encBool (encList eNL))) eNL)
      (encPair encBool (encList eNL)) :=
    ((PL.and' (PL.fst' (PL.snd' pl1)) (PL.not' (memNL_pl pl2 (PL.snd' (PL.snd' pl1))))).prod
      (PL.snoc' (PL.snd' (PL.snd' pl1)) pl2)).congr fun q => by unfold nodupStep; congr
  have h := PL.foldW (encS := encPair encBool (encList eNL)) (step := fun _ st a => nodupStep st a)
    (init := fun _ => (true, [])) hl (PL.const _) hstep
    ⟨c + 3, fun y i _ => by
      have e1 : (((l y).take i).foldl (fun st a => nodupStep st a) (true, [])).2 = (l y).take i := by
        rw [show (fun st a => nodupStep st a) = (nodupStep (α := List ℕ)) from rfl, nodupStep_snd]
        simp
      rw [length_encPair, e1]
      have h1 := length_encList_take_le eNL (l y) i
      have h2 := hc y
      simp only [encBool_apply, List.length_singleton]
      dsimp only at h2
      nlinarith⟩
  exact (PL.fst' h).congr fun y => rfl
section Field
variable {U : UFam} {par : Y → U.Par}
theorem rPowN_fold {R : Type} (O : FOps R) (x : R) (j : ℕ) :
    rPowN O x j = (List.replicate j true).foldl (fun acc _ => O.mul acc x) O.one := by
  unfold rPowN
  suffices ∀ acc, (List.replicate j x).foldl O.mul acc =
      (List.replicate j true).foldl (fun acc _ => O.mul acc x) acc from this _
  induction j with
  | zero => intro acc; rfl
  | succ j ih => intro acc; rw [List.replicate_succ, List.replicate_succ, List.foldl_cons,
      List.foldl_cons, ih]
theorem rPowN_valid {R : Type} {O : FOps R} {P : R → Prop} (hc : O.Closed P) {x : R} (hx : P x)
    (j : ℕ) : P (rPowN O x j) := by
  rw [rPowN_fold]
  exact foldl_inv P _ _ _ hc.one (fun s _ _ hs => hc.mul _ _ hs hx)
theorem rPowN_pl {γ : Type} {sz' : γ → ℕ} {encIn : γ ↪ List Bool} {par' : γ → U.Par}
    {x : γ → U.R} {j : γ → ℕ}
    (hpar : PL sz' par' encIn U.encPar) (hx : PL sz' x encIn U.encR) (hj : PL sz' j encIn Turing.MultiTapeTM.encNat)
    (hxv : ∀ a, U.valid (par' a) (x a)) (hw : ∀ a, U.w (par' a) * (j a + 1) ≤ sz' a) :
    PL sz' (fun a => rPowN (U.ops (par' a)) (x a) (j a)) encIn U.encR := by
  have hw0 : ∀ a, U.w (par' a) ≤ sz' a := fun a => by have := hw a; nlinarith
  have hj0 : ∀ a, j a ≤ sz' a := fun a => by have := hw a; have := U.w_pos (par' a); nlinarith
  have hlist : PL sz' (fun a => List.replicate (j a) true) encIn Turing.MultiTapeTM.encBits :=
    PL.ls LS.unaryBits (PL.natToUnary.comp_le hj hj0)
  have hstep : PL (fun q : ((U.Par × U.R) × U.R) × Bool => U.w q.1.1.1)
      (fun q => (fun pp acc (_ : Bool) => (U.ops pp.1).mul acc pp.2) q.1.1 q.1.2 q.2)
      (encPair (encPair (encPair U.encPar U.encR) U.encR) encBool) U.encR :=
    mulC (PL.fst' (PL.fst' pl1)) (PL.snd' pl1) (PL.snd' (PL.fst' pl1)) (fun _ => le_rfl)
  have h := PL.foldlWith (encA := encBool) (encL := Turing.MultiTapeTM.encBits) (encB := U.encR)
    (par := fun a => (par' a, x a)) (list := fun a => List.replicate (j a) true)
    (init := fun a => (U.ops (par' a)).one)
    (step := fun pp acc (_ : Bool) => (U.ops pp.1).mul acc pp.2)
    (hpar.prod hx) hlist (oneC hpar hw0) hstep
    ⟨1, fun a i _ => by
      have hv := foldl_take_inv (U.valid (par' a)) (fun acc (_ : Bool) => (U.ops (par' a)).mul acc (x a))
        (List.replicate (j a) true) _ (U.closed _).one
        (fun s _ _ hs => (U.closed _).mul _ _ hs (hxv a)) i
      have := U.len_valid _ _ hv
      have := hw0 a
      try dsimp only at this ⊢
      omega⟩
    ⟨1, fun a i _ => by have := hw0 a; dsimp only; omega⟩
  exact h.congr fun a => (rPowN_fold _ _ _).symm
theorem getDz_pl {γ : Type} {sz' : γ → ℕ} {encIn : γ ↪ List Bool} {par' : γ → U.Par}
    {S : γ → List U.R} {j : γ → ℕ}
    (hpar : PL sz' par' encIn U.encPar) (hS : PL sz' S encIn U.eL) (hj : PL sz' j encIn Turing.MultiTapeTM.encNat)
    (hw : ∀ a, U.w (par' a) + j a ≤ sz' a) :
    PL sz' (fun a => (S a).getD (j a) (U.ops (par' a)).zero) encIn U.encR := by
  have hu : PL sz' j encIn encUnary := PL.natToUnary.comp_le hj fun a => by have := hw a; omega
  have h := PL.ite (PL.natLt' hj (PL.length' hS)) (PL.ls (LS.getD U.r0) (hS.prod hu))
    (zeroC hpar fun a => by have := hw a; omega)
  refine h.congr fun a => ?_
  dsimp only
  by_cases hlt : j a < (S a).length
  · rw [if_pos (by simpa using hlt), List.getD_eq_getElem _ _ hlt, List.getD_eq_getElem _ _ hlt]
  · rw [if_neg (by simpa using hlt), List.getD_eq_default _ _ (by omega)]
def chkJ {R : Type} (O : FOps R) (lab : List ℕ → R) (S : List R) (L : List (List ℕ × R)) (j : ℕ) :
    Bool :=
  O.eqb (S.getD j O.zero) (rSum O (L.map fun p => O.mul p.2 (rPowN O (lab p.1) j)))
theorem rSum_map_fold {R : Type} (O : FOps R) {α : Type} (g : α → R) (L : List α) :
    rSum O (L.map g) = L.foldl (fun acc p => O.add acc (g p)) O.zero := by
  unfold rSum; rw [List.foldl_map]
abbrev ePR (U : UFam) : List ℕ × U.R ↪ List Bool := encPair eNL U.encR
theorem chkJ_pl {lab : Y → List ℕ → U.R} {S : Y → List U.R} {L : Y → List (List ℕ × U.R)}
    {j : Y → ℕ} (hpar : PL sz par encY U.encPar) (hS : PL sz S encY U.eL)
    (hL : PL sz L encY (encList (ePR U))) (hj : PL sz j encY Turing.MultiTapeTM.encNat)
    (hlab : PL (fun q : Y × List ℕ => sz q.1) (fun q => lab q.1 q.2) (encPair encY eNL) U.encR)
    (hlabv : ∀ y T, U.valid (par y) (lab y T)) (hLv : ∀ y, ∀ p ∈ L y, U.valid (par y) p.2)
    (hw : ∀ y, U.w (par y) * (j y + 1) ≤ sz y) :
    PL sz (fun y => chkJ (U.ops (par y)) (lab y) (S y) (L y) (j y)) encY encBool := by
  have hw0 : ∀ y, U.w (par y) ≤ sz y := fun y => by have := hw y; nlinarith
  let Q := (Y × U.R) × (List ℕ × U.R)
  have hp : PL (fun q : Q => sz q.1.1) (fun q => par q.1.1) (encPair (encPair encY U.encR) (ePR U))
      U.encPar := (hpar.comp_le pl1 fun _ => le_rfl).comp_le pl1 fun _ => le_rfl
  have hlabq : PL (fun q : Q => sz q.1.1) (fun q => lab q.1.1 q.2.1)
      (encPair (encPair encY U.encR) (ePR U)) U.encR :=
    hlab.comp_le ((PL.fst' pl1).prod (PL.fst' pl2)) fun _ => le_rfl
  have hjq : PL (fun q : Q => sz q.1.1) (fun q => j q.1.1) (encPair (encPair encY U.encR) (ePR U))
      Turing.MultiTapeTM.encNat := (hj.comp_le pl1 fun _ => le_rfl).comp_le pl1 fun _ => le_rfl
  have hpow := rPowN_pl hp hlabq hjq (fun q => hlabv _ _) (fun q => hw q.1.1)
  have hstep : PL (fun q : Q => sz q.1.1)
      (fun q => (fun y acc (p : List ℕ × U.R) => (U.ops (par y)).add acc
        ((U.ops (par y)).mul p.2 (rPowN (U.ops (par y)) (lab y p.1) (j y)))) q.1.1 q.1.2 q.2)
      (encPair (encPair encY U.encR) (ePR U)) U.encR :=
    addC hp (PL.snd' pl1) (mulC hp (PL.snd' pl2) hpow fun q => hw0 _) fun q => hw0 _
  have hsum := PL.foldW (encS := U.encR) (list := L) (init := fun y => (U.ops (par y)).zero)
    (step := fun y acc (p : List ℕ × U.R) => (U.ops (par y)).add acc
        ((U.ops (par y)).mul p.2 (rPowN (U.ops (par y)) (lab y p.1) (j y))))
    hL (zeroC hpar hw0) hstep
    ⟨1, fun y i _ => by
      have hv := foldl_take_inv (U.valid (par y)) (fun acc (p : List ℕ × U.R) =>
          (U.ops (par y)).add acc ((U.ops (par y)).mul p.2 (rPowN (U.ops (par y)) (lab y p.1) (j y))))
        (L y) _ (U.closed _).zero
        (fun s p hp hs => (U.closed _).add _ _ hs ((U.closed _).mul _ _ (hLv y p hp)
          (rPowN_valid (U.closed _) (hlabv _ _) _))) i
      have := U.len_valid _ _ hv
      have := hw0 y
      try dsimp only at this ⊢
      omega⟩
  have hg := getDz_pl hpar hS hj fun y => by have := hw y; have := U.w_pos (par y); nlinarith
  exact (eqbC hpar hg hsum hw0).congr fun y => by
    unfold chkJ; rw [rSum_map_fold]
theorem rOChk_pl {lab : Y → List ℕ → U.R} {S : Y → List U.R} {L : Y → List (List ℕ × U.R)}
    {r Kb : Y → ℕ} (hpar : PL sz par encY U.encPar) (hS : PL sz S encY U.eL)
    (hL : PL sz L encY (encList (ePR U))) (hr : PL sz r encY Turing.MultiTapeTM.encNat) (hKb : PL sz Kb encY Turing.MultiTapeTM.encNat)
    (hlab : PL (fun q : Y × List ℕ => sz q.1) (fun q => lab q.1 q.2) (encPair encY eNL) U.encR)
    (hlabv : ∀ y T, U.valid (par y) (lab y T)) (hLv : ∀ y, ∀ p ∈ L y, U.valid (par y) p.2)
    (hw : ∀ y, U.w (par y) * (2 * Kb y + 1) ≤ sz y)
    (hrg : ∀ y, (2 * Kb y + 1) * ((2 * Kb y).bits.length + 1) ≤ sz y) :
    PL sz (fun y => rOChk (U.ops (par y)) (lab y) (r y) (Kb y) (S y) (L y)) encY encBool := by
  have ha : PL sz (fun y => decide ((L y).length ≤ Kb y)) encY encBool := PL.natLe' (PL.length' hL) hKb
  obtain ⟨cL, hcL⟩ := hL.length_le
  have hfst : PL sz (fun y => (L y).map fun p => p.1) encY (encList eNL) := by
    refine PL.mapW (f := fun _ p => p.1) hL (PL.fst' pl2) ⟨cL, fun y => ?_⟩
    have h1 : (encList eNL ((L y).map fun p => p.1)).length ≤ (encList (ePR U) (L y)).length := by
      rw [FLOW.length_encList', FLOW.length_encList', List.map_map]
      apply List.sum_le_sum
      intro p _
      simp only [Function.comp_apply, length_encPair]
      omega
    have := hcL y
    dsimp only at this ⊢
    omega
  have hb := nodupB_pl hfst
  have hc : PL sz (fun y => (L y).all (fun p => p.1.length == r y)) encY encBool :=
    (PL.allW (t := fun y (p : List ℕ × U.R) => decide (p.1.length = r y)) hL
      (PL.natEq' (PL.length' (PL.fst' pl2)) (lift1 hr))).congr fun y => by
        congr 1
  have hK2 : PL sz (fun y => 2 * Kb y) encY Turing.MultiTapeTM.encNat := PL.natMul' (PL.const 2) hKb
  have hrange : PL sz (fun y => List.range (2 * Kb y)) encY (encList Turing.MultiTapeTM.encNat) :=
    FLOW.CS.range hK2 ⟨1, fun y => by have := hrg y; omega⟩
  let jc : Y × ℕ → ℕ := fun q => if q.2 ≤ 2 * Kb q.1 then q.2 else 2 * Kb q.1
  have hjc : PL (fun q : Y × ℕ => sz q.1) jc (encPair encY Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat :=
    (PL.ite (PL.natLe' pl2 (lift1 hK2)) pl2 (lift1 hK2)).congr fun q => by
      simp only [jc, decide_eq_true_eq]
  have ht := chkJ_pl (Y := Y × ℕ) (par := fun q => par q.1) (lab := fun q => lab q.1)
    (S := fun q => S q.1) (L := fun q => L q.1) (j := jc) (lift1 hpar) (lift1 hS) (lift1 hL) hjc
    (hlab.comp_le ((PL.fst' pl1).prod pl2) fun _ => le_rfl) (fun q T => hlabv q.1 T)
    (fun q p hp => hLv q.1 p hp) (fun q => by
      have := hw q.1
      refine le_trans (Nat.mul_le_mul_left _ ?_) this
      simp only [jc]; split_ifs <;> omega)
  have hd : PL sz (fun y => (List.range (2 * Kb y)).all fun j =>
      chkJ (U.ops (par y)) (lab y) (S y) (L y) (if j ≤ 2 * Kb y then j else 2 * Kb y)) encY encBool :=
    PL.allW hrange ht
  refine (PL.and' (PL.and' (PL.and' ha hb) hc) hd).congr fun y => ?_
  have e : ((List.range (2 * Kb y)).all fun j => chkJ (U.ops (par y)) (lab y) (S y) (L y)
      (if j ≤ 2 * Kb y then j else 2 * Kb y)) =
      (List.range (2 * Kb y)).all fun j => chkJ (U.ops (par y)) (lab y) (S y) (L y) j := by
    rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
    refine forall_congr' fun j => imp_congr_right fun hj => ?_
    rw [List.mem_range] at hj; rw [if_pos (by omega)]
  rw [e]; rfl
end Field
end HypRecov.IMPL.SYN

end
section
set_option linter.dupNamespace false
set_option linter.unusedSectionVars false
namespace HypRecov.IMPL.SYN
open Turing.MultiTapeTM HypRecov.LS HypRecov.IMPL HypRecov.IMPL.ALG UFam
variable {Y : Type} {sz : Y → ℕ} {encY : Y ↪ List Bool} {U : UFam} {par : Y → U.Par}
theorem mapFst_pl {L : Y → List (List ℕ × U.R)} (hL : PL sz L encY (encList (ePR U))) :
    PL sz (fun y => (L y).map fun p => p.1) encY (encList eNL) := by
  obtain ⟨cL, hcL⟩ := hL.length_le
  refine PL.mapW (f := fun _ p => p.1) hL (PL.fst' pl2) ⟨cL, fun y => ?_⟩
  have h1 : (encList eNL ((L y).map fun p => p.1)).length ≤ (encList (ePR U) (L y)).length := by
    rw [FLOW.length_encList', FLOW.length_encList', List.map_map]
    apply List.sum_le_sum
    intro p _
    simp only [Function.comp_apply, length_encPair]
    omega
  have := hcL y
  dsimp only at this ⊢
  omega
theorem mapInv_pl {l : Y → List U.R} (hpar : PL sz par encY U.encPar) (hl : PL sz l encY U.eL)
    (hv : ∀ y, ∀ e ∈ l y, U.valid (par y) e) (hw : ∀ y, U.w (par y) * ((l y).length + 1) ≤ sz y) :
    PL sz (fun y => (l y).map (U.ops (par y)).inv) encY U.eL := by
  refine PL.mapWith (f := fun q : U.Par × U.R => (U.ops q.1).inv q.2) U.inv_pl hpar hl
    ⟨1, fun y a _ => by have := hw y; dsimp only; nlinarith⟩ ⟨3, fun y => ?_⟩
  have h1 : (U.eL ((l y).map fun a => (U.ops (par y)).inv a)).length ≤
      (l y).length * (2 * U.w (par y) + 1) := by
    simpa using encL_le (p := par y) (l := (l y).map fun a => (U.ops (par y)).inv a)
      (fun e he => by
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 he
        exact (U.closed _).inv _ (hv y a ha))
  have h2 := hw y
  have h3 := U.w_pos (par y)
  show (U.eL ((l y).map fun a => (U.ops (par y)).inv a)).length ≤ _
  nlinarith
def pairStep {R : Type} (dec : R → Option (List ℕ)) (c : R → R) (st : Option (List (List ℕ × R)))
    (z : R) : Option (List (List ℕ × R)) :=
  st.bind fun acc => ((dec z).map fun T => (T, c z)).map fun e => acc ++ [e]
theorem pairStep_eq {R : Type} (dec : R → Option (List ℕ)) (c : R → R)
    (st : Option (List (List ℕ × R))) (z : R) :
    pairStep dec c st z = if st.isSome && (dec z).isSome
      then some (st.getD [] ++ [((dec z).getD [], c z)]) else none := by
  unfold pairStep
  cases st <;> cases dec z <;> rfl
theorem pairs_pl {dec : Y → U.R → Option (List ℕ)} {c : Y → U.R → U.R} {zs : Y → List U.R}
    {B : Y → ℕ} (hzs : PL sz zs encY U.eL)
    (hdec : PL (fun q : Y × U.R => sz q.1) (fun q => dec q.1 q.2) (encPair encY U.encR)
      (encOption eNL))
    (hc : PL (fun q : Y × U.R => sz q.1) (fun q => c q.1 q.2) (encPair encY U.encR) U.encR)
    (hcv : ∀ y z, U.valid (par y) (c y z)) (hdecB : ∀ y z T, dec y z = some T → (eNL T).length ≤ B y)
    (hB : ∀ y, ((zs y).length + 1) * (B y + 1) ≤ sz y)
    (hw : ∀ y, U.w (par y) * ((zs y).length + 1) ≤ sz y) :
    PL sz (fun y => rMapM (fun z => (dec y z).map fun T => (T, c y z)) (zs y)) encY
      (encOption (encList (ePR U))) := by
  let SS := Option (List (List ℕ × U.R))
  have hstep : PL (fun q : (Y × SS) × U.R => sz q.1.1)
      (fun q => (fun y st z => pairStep (dec y) (c y) st z) q.1.1 q.1.2 q.2)
      (encPair (encPair encY (encOption (encList (ePR U)))) U.encR) (encOption (encList (ePR U))) :=
    (PL.ite (PL.and' (PL.isSome' (PL.snd' pl1)) (PL.isSome' (lift_t hdec)))
      (PL.some' (PL.snoc' (PL.getD' [] (PL.snd' pl1)) ((PL.getD' [] (lift_t hdec)).prod (lift_t hc))))
      (PL.const none)).congr fun q => (pairStep_eq _ _ _ _).symm
  have h := PL.foldW (encS := encOption (encList (ePR U))) (list := zs) (init := fun _ => some [])
    (step := fun y st z => pairStep (dec y) (c y) st z) hzs (PL.const _) hstep
    ⟨7, fun y i hi => by
      have e1 : ((zs y).take i).foldl (fun st z => pairStep (dec y) (c y) st z) (some []) =
          (((zs y).take i).mapM (dec y)).map fun es => es.zip (((zs y).take i).map (c y)) := by
        rw [← rMapM_pair]; rfl
      rw [e1]
      cases hm : ((zs y).take i).mapM (dec y) with
      | none => simp
      | some es =>
        simp only [Option.map_some, encOption_some, List.length_cons]
        have hlen : (es.zip (((zs y).take i).map (c y))).length ≤ (zs y).length := by
          rw [List.length_zip, List.length_map]
          exact (min_le_right _ _).trans (by rw [List.length_take]; exact min_le_right _ _)
        have hb : ∀ p ∈ es.zip (((zs y).take i).map (c y)),
            (ePR U p).length ≤ 2 * B y + 1 + U.w (par y) := by
          intro p hp
          obtain ⟨h1, h2⟩ := List.of_mem_zip hp
          obtain ⟨z, -, hz⟩ := SYN.mem_of_mapM_some (dec y) _ es hm p.1 h1
          obtain ⟨z', -, hz'⟩ := List.mem_map.1 h2
          have := hdecB y z p.1 hz
          have := U.len_valid _ _ (show U.valid (par y) p.2 by rw [← hz']; exact hcv y z')
          rw [length_encPair]
          omega
        have h3 := length_encList_le (ePR U) _ hb
        have h4 := hB y
        have h5 := hw y
        have h6 : (es.zip (((zs y).take i).map (c y))).length * (2 * (2 * B y + 1 + U.w (par y)) + 1)
            ≤ ((zs y).length + 1) * (4 * (B y + 1)) + U.w (par y) * ((zs y).length + 1) * 2 := by
          have := Nat.mul_le_mul_right (2 * (2 * B y + 1 + U.w (par y)) + 1) hlen
          nlinarith
        nlinarith⟩
  exact h.congr fun y => rfl
section Outer
variable {lamF : Y → ℕ → List U.R → Option (List U.R)} {rootsF : Y → List U.R → Option (List U.R)}
  {coefF : Y → ℕ → List U.R → List U.R → U.R → U.R} {dec : Y → U.R → Option (List ℕ)}
  {lab : Y → List ℕ → U.R} {r Kb : Y → ℕ} {S : Y → List U.R}
theorem rOuter_ite {R : Type} (O : FOps R) (lamF : ℕ → List R → Option (List R))
    (rootsF : List R → Option (List R)) (coefF : ℕ → List R → List R → R → R)
    (dec : R → Option (List ℕ)) (lab : List ℕ → R) (r Kb : ℕ) (S : List R) :
    rOuter O lamF rootsF coefF dec lab r Kb S =
      if (lamF Kb S).isSome && (rootsF (rMonic O ((lamF Kb S).getD []))).isSome &&
          (rMapM (fun z => (dec z).map fun T => (T, coefF Kb S ((lamF Kb S).getD []) z))
            (((rootsF (rMonic O ((lamF Kb S).getD []))).getD []).map O.inv)).isSome &&
          rOChk O lab r Kb S ((rMapM (fun z => (dec z).map fun T => (T, coefF Kb S ((lamF Kb S).getD []) z))
            (((rootsF (rMonic O ((lamF Kb S).getD []))).getD []).map O.inv)).getD [])
      then rMapM (fun z => (dec z).map fun T => (T, coefF Kb S ((lamF Kb S).getD []) z))
            (((rootsF (rMonic O ((lamF Kb S).getD []))).getD []).map O.inv)
      else none := by
  unfold rOuter
  cases lamF Kb S with
  | none => rfl
  | some lam =>
    simp only [Option.bind_some, Option.isSome_some, Option.getD_some, Bool.true_and]
    cases rootsF (rMonic O lam) with
    | none => rfl
    | some ws =>
      simp only [Option.bind_some, Option.isSome_some, Option.getD_some, Bool.true_and]
      cases rMapM (fun z => (dec z).map fun T => (T, coefF Kb S lam z)) (ws.map O.inv) with
      | none => rfl
      | some L =>
        simp only [Option.bind_some, Option.isSome_some, Option.getD_some, Bool.true_and]
theorem rOuter_pl (hpar : PL sz par encY U.encPar) (hS : PL sz S encY U.eL)
    (hr : PL sz r encY Turing.MultiTapeTM.encNat) (hKb : PL sz Kb encY Turing.MultiTapeTM.encNat)
    (hlam : PL sz (fun y => lamF y (Kb y) (S y)) encY (encOption U.eL))
    (hroots : PL sz (fun y => rootsF y (rMonic (U.ops (par y)) ((lamF y (Kb y) (S y)).getD [])))
      encY (encOption U.eL))
    (hcoef : PL (fun q : Y × U.R => sz q.1)
      (fun q => coefF q.1 (Kb q.1) (S q.1) ((lamF q.1 (Kb q.1) (S q.1)).getD []) q.2)
      (encPair encY U.encR) U.encR)
    (hdec : PL (fun q : Y × U.R => sz q.1) (fun q => dec q.1 q.2) (encPair encY U.encR)
      (encOption eNL))
    (hlab : PL (fun q : Y × List ℕ => sz q.1) (fun q => lab q.1 q.2) (encPair encY eNL) U.encR)
    (hrootsLen : ∀ y ws, rootsF y (rMonic (U.ops (par y)) ((lamF y (Kb y) (S y)).getD [])) = some ws →
      ws.length ≤ Kb y + 1)
    (hrootsV : ∀ y ws, rootsF y (rMonic (U.ops (par y)) ((lamF y (Kb y) (S y)).getD [])) = some ws →
      ∀ e ∈ ws, U.valid (par y) e)
    (hcoefv : ∀ y lam z, U.valid (par y) (coefF y (Kb y) (S y) lam z))
    (hlabv : ∀ y T, U.valid (par y) (lab y T))
    {B : Y → ℕ} (hdecB : ∀ y z T, dec y z = some T → (eNL T).length ≤ B y)
    (hB : ∀ y, (Kb y + 2) * (B y + 1) ≤ sz y)
    (hw : ∀ y, U.w (par y) * (2 * Kb y + 2) ≤ sz y)
    (hrg : ∀ y, (2 * Kb y + 1) * ((2 * Kb y).bits.length + 1) ≤ sz y) :
    PL sz (fun y => rOuter (U.ops (par y)) (lamF y) (rootsF y) (coefF y) (dec y) (lab y) (r y) (Kb y)
      (S y)) encY (encOption (encList (ePR U))) := by
  have hwsLen : ∀ y, ((rootsF y (rMonic (U.ops (par y)) ((lamF y (Kb y) (S y)).getD []))).getD []).length
      ≤ Kb y + 1 := fun y => by
    cases h : rootsF y (rMonic (U.ops (par y)) ((lamF y (Kb y) (S y)).getD [])) with
    | none => simp
    | some l => simpa using hrootsLen y l h
  have hwsV : ∀ y, ∀ e ∈ (rootsF y (rMonic (U.ops (par y)) ((lamF y (Kb y) (S y)).getD []))).getD [],
      U.valid (par y) e := fun y => by
    cases h : rootsF y (rMonic (U.ops (par y)) ((lamF y (Kb y) (S y)).getD [])) with
    | none => simp
    | some l => simpa using hrootsV y l h
  have hzs := mapInv_pl hpar (PL.getD' [] hroots) hwsV fun y => by
    have h1 := hw y; have h2 := hwsLen y
    exact le_trans (Nat.mul_le_mul_left _ (by omega)) h1
  have hpairs := pairs_pl (par := par) (B := B)
    (c := fun y z => coefF y (Kb y) (S y) ((lamF y (Kb y) (S y)).getD []) z) hzs hdec hcoef
    (fun y z => hcoefv y _ z) hdecB
    (fun y => by
      have h1 := hB y; have h2 := hwsLen y
      rw [List.length_map]
      exact le_trans (Nat.mul_le_mul_right _ (by omega)) h1)
    (fun y => by
      have h1 := hw y; have h2 := hwsLen y
      rw [List.length_map]
      exact le_trans (Nat.mul_le_mul_left _ (by omega)) h1)
  have hLv : ∀ y, ∀ p ∈ (rMapM (fun z => (dec y z).map fun T =>
      (T, coefF y (Kb y) (S y) ((lamF y (Kb y) (S y)).getD []) z))
      (((rootsF y (rMonic (U.ops (par y)) ((lamF y (Kb y) (S y)).getD []))).getD []).map
        (U.ops (par y)).inv)).getD [], U.valid (par y) p.2 := by
    intro y p hp
    rw [rMapM_pair] at hp
    cases hm : (((rootsF y (rMonic (U.ops (par y)) ((lamF y (Kb y) (S y)).getD []))).getD []).map
        (U.ops (par y)).inv).mapM (dec y) with
    | none => rw [hm] at hp; simp at hp
    | some es =>
      rw [hm] at hp
      simp only [Option.map_some, Option.getD_some] at hp
      obtain ⟨-, h2⟩ := List.of_mem_zip hp
      obtain ⟨z, -, hz⟩ := List.mem_map.1 h2
      rw [← hz]; exact hcoefv y _ z
  have hchk := rOChk_pl (r := r) (Kb := Kb) hpar hS (PL.getD' [] hpairs) hr hKb hlab hlabv hLv
    (fun y => le_trans (Nat.mul_le_mul_left _ (by omega)) (hw y)) hrg
  have h := PL.ite (PL.and' (PL.and' (PL.and' (PL.isSome' hlam) (PL.isSome' hroots))
    (PL.isSome' hpairs)) hchk) hpairs (PL.const none)
  exact h.congr fun y => (rOuter_ite _ _ _ _ _ _ _ _ _).symm
end Outer
section Full
variable {outer : Y → List U.R → Option (List (List ℕ × U.R))} {lab : Y → List ℕ → U.R}
  {S : Y → List ℕ} {T : Y → List U.R}
theorem mem_contains (v : ℕ) (S : List ℕ) : S.contains v = decide (v ∈ S) := by
  rw [Bool.eq_iff_iff]; simp
theorem rFChk_pl {M : Y → List (List ℕ × U.R)} (hpar : PL sz par encY U.encPar)
    (hM : PL sz M encY (encList (ePR U))) (hS : PL sz S encY eNL)
    (hlab : PL (fun q : Y × List ℕ => sz q.1) (fun q => lab q.1 q.2) (encPair encY eNL) U.encR)
    (hw0 : ∀ y, U.w (par y) ≤ sz y) :
    PL sz (fun y => rFChk (U.ops (par y)) (lab y) (S y) (M y)) encY encBool := by
  let Q := Y × (List ℕ × U.R)
  let eQ : Q ↪ List Bool := encPair encY (ePR U)
  have hSQ : PL (fun q : Q => sz q.1) (fun q => S q.1) eQ eNL := lift1 hS
  have hT : PL (fun q : Q => sz q.1) (fun q => q.2.1) eQ eNL := PL.fst' pl2
  have hin : PL (fun q : Q × ℕ => sz q.1.1) (fun q => decide (q.2 ∈ S q.1.1)) (encPair eQ Turing.MultiTapeTM.encNat)
      encBool := (PL.contains' (lift1 hSQ) pl2).congr fun q => mem_contains _ _
  have hout : PL (fun q : Q × ℕ => sz q.1.1) (fun q => decide (q.2 ∉ S q.1.1)) (encPair eQ Turing.MultiTapeTM.encNat)
      encBool := (PL.not' hin).congr fun q => by simp
  have hany1 := PL.anyW (t := fun q v => decide (v ∈ S q.1)) hT hin
  have hany2 := PL.anyW (t := fun q v => decide (v ∉ S q.1)) hT hout
  have hf1 := PL.filterW (t := fun q v => decide (v ∈ S q.1)) hT hin
  have hf2 := PL.filterW (t := fun q v => decide (v ∉ S q.1)) hT hout
  have hpQ : PL (fun q : Q => sz q.1) (fun q => par q.1) eQ U.encPar := lift1 hpar
  have hl1 : PL (fun q : Q => sz q.1) (fun q => lab q.1 (q.2.1.filter fun v => decide (v ∈ S q.1)))
      eQ U.encR := hlab.comp_le (pl1.prod hf1) fun _ => le_rfl
  have hl2 : PL (fun q : Q => sz q.1) (fun q => lab q.1 (q.2.1.filter fun v => decide (v ∉ S q.1)))
      eQ U.encR := hlab.comp_le (pl1.prod hf2) fun _ => le_rfl
  have hmul := mulC hpQ hl1 hl2 fun q => hw0 q.1
  have heq := eqbC hpQ (PL.snd' pl2) hmul fun q => hw0 q.1
  have ht : PL (fun q : Q => sz q.1) (fun q =>
      q.2.1.any (fun v => decide (v ∈ S q.1)) && q.2.1.any (fun v => decide (v ∉ S q.1)) &&
        (U.ops (par q.1)).eqb q.2.2 ((U.ops (par q.1)).mul
          (lab q.1 (q.2.1.filter fun v => decide (v ∈ S q.1)))
          (lab q.1 (q.2.1.filter fun v => decide (v ∉ S q.1))))) eQ encBool :=
    PL.and' (PL.and' hany1 hany2) heq
  exact (PL.allW hM ht).congr fun y => rfl
theorem rFullT_ite {R : Type} (O : FOps R) (outer : List R → Option (List (List ℕ × R)))
    (lab : List ℕ → R) (S : List ℕ) (T : List R) :
    rFullT O outer lab S T = if (outer T).isSome && rFChk O lab S ((outer T).getD [])
      then some ((((outer T).getD []).map fun p => p.1).insertionSort (· ≤ ·)) else none := by
  unfold rFullT
  cases outer T with
  | none => rfl
  | some M => simp only [Option.bind_some, Option.isSome_some, Option.getD_some, Bool.true_and]
theorem rFullT_pl (hpar : PL sz par encY U.encPar)
    (hout : PL sz (fun y => outer y (T y)) encY (encOption (encList (ePR U))))
    (hS : PL sz S encY eNL)
    (hlab : PL (fun q : Y × List ℕ => sz q.1) (fun q => lab q.1 q.2) (encPair encY eNL) U.encR)
    (hw0 : ∀ y, U.w (par y) ≤ sz y) :
    PL sz (fun y => rFullT (U.ops (par y)) (outer y) (lab y) (S y) (T y)) encY
      (encOption (encList eNL)) := by
  have hM := PL.getD' [] hout
  have hchk := rFChk_pl hpar hM hS hlab hw0
  have hsort : PL sz (fun y => (((outer y (T y)).getD []).map fun p => p.1).insertionSort (· ≤ ·))
      encY (encList eNL) := PL.ls K2.insertionSort_ls (mapFst_pl hM)
  exact (PL.ite (PL.and' (PL.isSome' hout) hchk) (PL.some' hsort) (PL.const none)).congr
    fun y => (rFullT_ite _ _ _ _ _).symm
end Full
end HypRecov.IMPL.SYN

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.ALG
open Turing.MultiTapeTM HypRecov.LS HypRecov.IMPL HypRecov.ALG
variable {Y : Type} {sz : Y → ℕ} {encY : Y ↪ List Bool}
abbrev eT (U : UFam) : U.R × U.R × U.R ↪ List Bool := encPair U.encR (encPair U.encR U.encR)
structure CCert (U : UFam) (sz : Y → ℕ) (encY : Y ↪ List Bool) (par : Y → U.Par) (C : Y → CRd U.R) :
    Prop where
  hpar : PL sz par encY U.encPar
  P0 : PL sz (fun y => (C y).P0) encY eNL
  cnt : PL (fun q : Y × List (List ℕ) × ℕ × ℕ => sz q.1) (fun q => (C q.1).cnt q.2.1 q.2.2.1 q.2.2.2)
    (encPair encY (encPair eDL (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat))) Turing.MultiTapeTM.encNat
  link : PL (fun q : Y × List (List ℕ) × ℕ × ℕ => sz q.1) (fun q => (C q.1).link q.2.1 q.2.2.1 q.2.2.2)
    (encPair encY (encPair eDL (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat))) (encList (eT U))
  pole : PL (fun q : Y × ℕ => sz q.1) (fun q => (C q.1).pole q.2) (encPair encY Turing.MultiTapeTM.encNat) U.encR
  pt : PL (fun q : Y × ℕ × ℕ × ℕ => sz q.1) (fun q => (C q.1).pt q.2.1 q.2.2.1 q.2.2.2)
    (encPair encY (encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat))) U.encR
  vlink : ∀ y D u v t, t ∈ (C y).link D u v →
    U.valid (par y) t.1 ∧ U.valid (par y) t.2.1 ∧ U.valid (par y) t.2.2
  vpole : ∀ y w, U.valid (par y) ((C y).pole w)
  vpt : ∀ y u v l, U.valid (par y) ((C y).pt u v l)
  hw : ∀ y, U.w (par y) ≤ sz y
section Pull
variable {U : UFam} {par : Y → U.Par} {C : Y → CRd U.R}
theorem CCert.comp (h : CCert U sz encY par C) {Y' : Type} {encY' : Y' ↪ List Bool} (g : Y' → Y)
    (hg : PL (fun y' => sz (g y')) g encY' encY) :
    CCert U (fun y' => sz (g y')) encY' (fun y' => par (g y')) (fun y' => C (g y')) where
  hpar := pull hg h.hpar
  P0 := pull hg h.P0
  cnt := PL.comp_le (sz' := fun q : Y × List (List ℕ) × ℕ × ℕ => sz q.1)
    (f := fun q : Y × List (List ℕ) × ℕ × ℕ => (C q.1).cnt q.2.1 q.2.2.1 q.2.2.2) h.cnt
    (g := fun q : Y' × List (List ℕ) × ℕ × ℕ => (g q.1, q.2)) ((pull pl1 hg).prod pl2) (fun _ => le_rfl)
  link := PL.comp_le (sz' := fun q : Y × List (List ℕ) × ℕ × ℕ => sz q.1)
    (f := fun q : Y × List (List ℕ) × ℕ × ℕ => (C q.1).link q.2.1 q.2.2.1 q.2.2.2) h.link
    (g := fun q : Y' × List (List ℕ) × ℕ × ℕ => (g q.1, q.2)) ((pull pl1 hg).prod pl2) (fun _ => le_rfl)
  pole := PL.comp_le (sz' := fun q : Y × ℕ => sz q.1) (f := fun q : Y × ℕ => (C q.1).pole q.2) h.pole
    (g := fun q : Y' × ℕ => (g q.1, q.2)) ((pull pl1 hg).prod pl2) (fun _ => le_rfl)
  pt := PL.comp_le (sz' := fun q : Y × ℕ × ℕ × ℕ => sz q.1)
    (f := fun q : Y × ℕ × ℕ × ℕ => (C q.1).pt q.2.1 q.2.2.1 q.2.2.2) h.pt
    (g := fun q : Y' × ℕ × ℕ × ℕ => (g q.1, q.2)) ((pull pl1 hg).prod pl2) (fun _ => le_rfl)
  vlink y' := h.vlink (g y')
  vpole y' := h.vpole (g y')
  vpt y' := h.vpt (g y')
  hw y' := h.hw (g y')
end Pull
theorem PL.min' {a b : Y → ℕ} (ha : PL sz a encY Turing.MultiTapeTM.encNat) (hb : PL sz b encY Turing.MultiTapeTM.encNat) :
    PL sz (fun y => min (a y) (b y)) encY Turing.MultiTapeTM.encNat :=
  (PL.ite (PL.natLe' ha hb) ha hb).congr fun y => by rw [min_def]; simp only [decide_eq_true_eq]
theorem PL.max' {a b : Y → ℕ} (ha : PL sz a encY Turing.MultiTapeTM.encNat) (hb : PL sz b encY Turing.MultiTapeTM.encNat) :
    PL sz (fun y => max (a y) (b y)) encY Turing.MultiTapeTM.encNat :=
  (PL.ite (PL.natLe' ha hb) hb ha).congr fun y => by rw [max_def]; simp only [decide_eq_true_eq]
theorem PL.cons' {A : Type} {encA : A ↪ List Bool} {a : Y → A} {l : Y → List A}
    (ha : PL sz a encY encA) (hl : PL sz l encY (encList encA)) :
    PL sz (fun y => a y :: l y) encY (encList encA) := PL.ls₂ FLOW.LS.cons ha hl
theorem mpow_le (k : ℕ) : ∀ (l : List ℕ),
    l.foldl (fun m _ => if 2 * m < k then 2 * m else m) 1 ≤ max 1 k := by
  intro l
  refine foldl_inv (fun m => m ≤ max 1 k) _ l 1 (le_max_left _ _) (fun m _ _ hm => ?_)
  split_ifs with h
  · omega
  · exact hm
theorem PL.mpowW {kF : Y → ℕ} (hk : PL sz kF encY Turing.MultiTapeTM.encNat)
    (hΦk : ∀ y, (kF y + 1) * ((kF y).bits.length + 1) ≤ sz y) :
    PL sz (fun y => mpowF (kF y)) encY Turing.MultiTapeTM.encNat := by
  have hstep : PL (fun q : (Y × ℕ) × ℕ => sz q.1.1)
      (fun q => if 2 * q.1.2 < kF q.1.1 then 2 * q.1.2 else q.1.2)
      (encPair (encPair encY Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat :=
    (PL.ite (PL.natLt' (PL.natMul' (PL.const 2) (PL.snd' pl1)) (pull (PL.fst' pl1) hk))
      (PL.natMul' (PL.const 2) (PL.snd' pl1)) (PL.snd' pl1)).congr fun q => by
        simp only [decide_eq_true_eq]
  refine PL.foldW (list := fun y => List.range (kF y)) (init := fun _ => 1)
    (step := fun y m (_ : ℕ) => if 2 * m < kF y then 2 * m else m) (PL.range' hk hΦk) (PL.const 1)
    hstep ⟨1, fun y i _ => ?_⟩
  have h1 := mpow_le (kF y) ((List.range (kF y)).take i)
  have h2 : (((List.range (kF y)).take i).foldl (fun m _ => if 2 * m < kF y then 2 * m else m) 1).bits.length
      ≤ (kF y + 1).bits.length := FLOW.length_bits_le_of_le' (by omega)
  have h3 := FLOW.length_bits_le_self (kF y + 1)
  have h4 := hΦk y
  rw [encNat_apply]
  nlinarith
section Scans
variable {U : UFam} {par : Y → U.Par} {C : Y → CRd U.R}
theorem rAvail_eqC (C : CRd U.R) (k : ℕ) (D : List (List ℕ)) (u v : ℕ) :
    rAvail C k D u v = (!decide (u = v) && !decide (lab C.P0 u = lab C.P0 v) &&
      decide (1 ≤ C.cnt D u v) && decide (C.cnt D u v < mpowF k)) := by
  simp only [rAvail, decide_not]
theorem PL.cntW (hC : CCert U sz encY par C) {D : Y → List (List ℕ)} {u v : Y → ℕ}
    (hD : PL sz D encY eDL) (hu : PL sz u encY Turing.MultiTapeTM.encNat) (hv : PL sz v encY Turing.MultiTapeTM.encNat) :
    PL sz (fun y => (C y).cnt (D y) (u y) (v y)) encY Turing.MultiTapeTM.encNat :=
  PL.comp_le (sz' := fun q : Y × List (List ℕ) × ℕ × ℕ => sz q.1)
    (f := fun q : Y × List (List ℕ) × ℕ × ℕ => (C q.1).cnt q.2.1 q.2.2.1 q.2.2.2) hC.cnt
    (g := fun y => (y, D y, u y, v y)) (PL.id.prod (hD.prod (hu.prod hv))) (fun _ => le_rfl)
theorem PL.availW (hC : CCert U sz encY par C) {kF u v : Y → ℕ} {D : Y → List (List ℕ)}
    (hk : PL sz kF encY Turing.MultiTapeTM.encNat) (hD : PL sz D encY eDL) (hu : PL sz u encY Turing.MultiTapeTM.encNat)
    (hv : PL sz v encY Turing.MultiTapeTM.encNat) (hΦk : ∀ y, (kF y + 1) * ((kF y).bits.length + 1) ≤ sz y) :
    PL sz (fun y => rAvail (C y) (kF y) (D y) (u y) (v y)) encY encBool := by
  have hc := PL.cntW hC hD hu hv
  have h : PL sz (fun y => (!decide (u y = v y) && !decide (lab (C y).P0 (u y) = lab (C y).P0 (v y)) &&
      decide (1 ≤ (C y).cnt (D y) (u y) (v y)) && decide ((C y).cnt (D y) (u y) (v y) < mpowF (kF y))))
      encY encBool :=
    PL.and' (PL.and' (PL.and' (PL.not' (PL.natEq' hu hv))
      (PL.not' (PL.natEq' (PL.lab' hC.P0 hu) (PL.lab' hC.P0 hv)))) (PL.natLe' (PL.const 1) hc))
      (PL.natLt' hc (PL.mpowW hk hΦk))
  exact h.congr fun y => (rAvail_eqC (C y) (kF y) (D y) (u y) (v y)).symm
theorem PL.linkW (hC : CCert U sz encY par C) {D : Y → List (List ℕ)} {u v : Y → ℕ}
    (hD : PL sz D encY eDL) (hu : PL sz u encY Turing.MultiTapeTM.encNat) (hv : PL sz v encY Turing.MultiTapeTM.encNat) :
    PL sz (fun y => rLink (C y) (D y) (u y) (v y)) encY (encList (eT U)) :=
  PL.comp_le (sz' := fun q : Y × List (List ℕ) × ℕ × ℕ => sz q.1)
    (f := fun q : Y × List (List ℕ) × ℕ × ℕ => (C q.1).link q.2.1 q.2.2.1 q.2.2.2) hC.link
    (g := fun y => (y, D y, min (u y) (v y), max (u y) (v y)))
    (PL.id.prod (hD.prod ((PL.min' hu hv).prod (PL.max' hu hv)))) (fun _ => le_rfl)
theorem PL.hasTagW (hC : CCert U sz encY par C) {D : Y → List (List ℕ)} {u v : Y → ℕ} {τ : Y → U.R}
    (hD : PL sz D encY eDL) (hu : PL sz u encY Turing.MultiTapeTM.encNat) (hv : PL sz v encY Turing.MultiTapeTM.encNat)
    (hτ : PL sz τ encY U.encR) :
    PL sz (fun y => rHasTag (U.ops (par y)) (C y) (D y) (u y) (v y) (τ y)) encY encBool := by
  have ht : PL (fun q : Y × (U.R × U.R × U.R) => sz q.1)
      (fun q => (U.ops (par q.1)).eqb q.2.1 (τ q.1)) (encPair encY (eT U)) encBool :=
    UFam.eqbC (pull pl1 hC.hpar) (PL.fst' pl2) (pull pl1 hτ) (fun q => hC.hw q.1)
  exact PL.anyW (t := fun y x => (U.ops (par y)).eqb x.1 (τ y)) (PL.linkW hC hD hu hv) ht
theorem PL.carBW (hC : CCert U sz encY par C) {kF u v : Y → ℕ} {D : Y → List (List ℕ)} {τ : Y → U.R}
    (hk : PL sz kF encY Turing.MultiTapeTM.encNat) (hD : PL sz D encY eDL) (hτ : PL sz τ encY U.encR)
    (hu : PL sz u encY Turing.MultiTapeTM.encNat) (hv : PL sz v encY Turing.MultiTapeTM.encNat)
    (hΦk : ∀ y, (kF y + 1) * ((kF y).bits.length + 1) ≤ sz y) :
    PL sz (fun y => rCarB (U.ops (par y)) (C y) (kF y) (D y) (τ y) (u y) (v y)) encY encBool :=
  PL.and' (PL.natLt' hu hv) (PL.and' (PL.availW hC hk hD hu hv hΦk) (PL.hasTagW hC hD hu hv hτ))
end Scans
end HypRecov.IMPL.ALG

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.SYN
open Turing.MultiTapeTM HypRecov.LS HypRecov.IMPL HypRecov.IMPL.ALG HypRecov.GF HypRecov.SYN
def ΦInner (n r : ℕ) : ℕ := wG (levB n r) * (n + 1) + wG (levA n) * (r + 2) * (r + 2)
theorem ΦInner_ge (n r : ℕ) :
    ΦLab n r ≤ ΦInner n r ∧ wG (levA n) * ((r + 1) * (r + 1)) ≤ ΦInner n r ∧
      (n + 1) * (n.bits.length + 1) ≤ ΦInner n r ∧
      (r + 1 + 1) * ((r + 1).bits.length + 1) ≤ ΦInner n r ∧
      wG (levA n) + wG (levB n r) ≤ ΦInner n r ∧ wG (levA n) * (r + 2) * (r + 2) ≤ ΦInner n r := by
  have hA := two_le_d (levA n)
  have hAB := d_levA_le_d_levB n r
  have hbn := bits_n_le_d_levA n
  have hb2 := FLOW.length_bits_le_self (2 * r)
  have hb1 := FLOW.length_bits_le_self (r + 1)
  have eA : wG (levA n) = 3 * d (levA n) + 1 := rfl
  have eB' : wG (levB n r) = 3 * d (levB n r) + 1 := rfl
  have e3 : wG (levA n) * (r + 2) * (r + 2) = wG (levA n) * ((r + 2) * (r + 2)) := Nat.mul_assoc _ _ _
  have hsq : 7 * ((r + 2) * (r + 2)) ≤ wG (levA n) * ((r + 2) * (r + 2)) :=
    Nat.mul_le_mul_right _ (by omega)
  have hsq1 : wG (levA n) * ((r + 1) * (r + 1)) ≤ wG (levA n) * ((r + 2) * (r + 2)) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))
  have hW : wG (levA n) + 3 * ((r + 1) * (r + 1)) ≤ wG (levA n) * ((r + 2) * (r + 2)) := by
    nlinarith
  have hB : wG (levB n r) ≤ wG (levB n r) * (n + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hn : (n + 1) * (n.bits.length + 1) ≤ wG (levB n r) * (n + 1) := by
    rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ (by omega)
  have h2r : (2 * r + 1) * ((2 * r).bits.length + 1) ≤ 3 * ((r + 1) * (r + 1)) + (r + 1) * (r + 1) := by
    nlinarith
  have hr1 : (r + 1 + 1) * ((r + 1).bits.length + 1) ≤ 3 * ((r + 1) * (r + 1)) + 1 := by nlinarith
  unfold ΦInner ΦLab
  refine ⟨by nlinarith, by omega, by omega, by nlinarith, by nlinarith, by omega⟩
theorem maxLen_le {R : Type} {A : List (List R)} {L : ℕ} (h : ∀ r ∈ A, r.length ≤ L) :
    maxLen A ≤ L := by
  induction A with
  | nil => simp [maxLen]
  | cons a A ih =>
    simp only [maxLen, List.map_cons, List.foldr_cons] at ih ⊢
    exact max_le (h a (List.mem_cons_self ..)) (ih fun r hr => h r (List.mem_cons_of_mem _ hr))
theorem length_rHank (s : List (List Bool)) (m : ℕ) : (rHank s m).length = m := by simp [rHank]
theorem rHank_rows (s : List (List Bool)) (m : ℕ) : ∀ row ∈ rHank s m, row.length ≤ m := by
  intro row h; simp only [rHank, List.mem_map] at h; obtain ⟨i, -, rfl⟩ := h; simp
theorem mem_rCoords_len {n r : ℕ} {x e : List Bool} (h : e ∈ rCoords n r x) : e.length = d (levA n) := by
  simp only [rCoords, List.mem_map] at h; obtain ⟨j, -, rfl⟩ := h; exact length_gfCoord _ _ _ _
theorem getD_rCoords_len (n r : ℕ) (x : List Bool) (k : ℕ) :
    ((rCoords n r x).getD k []).length ≤ d (levA n) := by
  rw [List.getD_eq_getElem?_getD]
  rcases h : (rCoords n r x)[k]? with _ | e
  · simp
  · simp only [Option.getD_some]; exact (mem_rCoords_len (List.mem_of_getElem? h)).le
theorem length_rGauss_le' (U : UFam) (p : U.Par) (A : List (List U.R)) (b : List U.R) :
    (rGauss (U.ops p) A b).2.length ≤ A.length := by
  have h := rFwd_take_inv (U := U) p A b A.length
  rw [List.take_of_length_le (by simp)] at h
  unfold rGauss
  rw [rBack_len]
  have := h.2.2
  unfold rFwd
  simp only [List.length_nil, zero_add]
  omega
theorem length_rGauss_le (a : ℕ) (A : List (List (List Bool))) (b : List (List Bool)) :
    (rGauss (gfOps a) A b).2.length ≤ A.length := length_rGauss_le' gfFam a A b
theorem rConnPoly_len {a r : ℕ} {s P : List (List Bool)} (h : rConnPoly a r s = some P) :
    P.length ≤ r + 1 := by
  obtain ⟨m, -, hm⟩ := List.exists_of_findSome?_eq_some h
  unfold rConnTry at hm
  split_ifs at hm
  · obtain rfl := Option.some.inj hm
    have := length_rGauss_le a (rHank s (min m r)) (rRhs s (min m r))
    rw [length_rHank] at this
    simp only [List.length_append, List.length_singleton]
    omega
theorem rConnPoly_getD_len (a r : ℕ) (s : List (List Bool)) :
    ((rConnPoly a r s).getD []).length ≤ r + 1 := by
  cases h : rConnPoly a r s with
  | none => simp
  | some P => exact rConnPoly_len h
theorem eB_le_wG {l : ℕ} {e : List Bool} (h : e.length ≤ d l) : (eB e).length ≤ wG l := by
  rw [length_eB]; unfold wG; omega
section Comp
variable {γ : Type} {sz : γ → ℕ} {encIn : γ ↪ List Bool} {n r : γ → ℕ} {x : γ → List Bool}
theorem rCoords_C (hn : PL sz n encIn Turing.MultiTapeTM.encNat) (hr : PL sz r encIn Turing.MultiTapeTM.encNat) (hx : PL sz x encIn eB)
    (hw : ∀ y, ΦInner (n y) (r y) ≤ sz y) :
    PL sz (fun y => rCoords (n y) (r y) (x y)) encIn (encList eB) := by
  have hg := fun y => ΦInner_ge (n y) (r y)
  have hwL : ∀ y, ΦLab (n y) (r y) ≤ sz y := fun y => (hg y).1.trans (hw y)
  have hlist : PL sz (fun y => List.range (2 * r y)) encIn (encList Turing.MultiTapeTM.encNat) :=
    PL.range' (PL.natMul' (PL.const 2) hr) fun y => (ΦLab_ge (n y) (r y)).2.2.2.1.trans (hwL y)
  have hx1 : PL (fun q : γ × ℕ => sz q.1) (fun q => q.1) (encPair encIn Turing.MultiTapeTM.encNat) encIn := pl1
  have hn1 : PL (fun q : γ × ℕ => sz q.1) (fun q => n q.1) (encPair encIn Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat :=
    hn.comp_le hx1 fun _ => le_rfl
  have hr1 : PL (fun q : γ × ℕ => sz q.1) (fun q => r q.1) (encPair encIn Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat :=
    hr.comp_le hx1 fun _ => le_rfl
  have hxx : PL (fun q : γ × ℕ => sz q.1) (fun q => x q.1) (encPair encIn Turing.MultiTapeTM.encNat) eB :=
    hx.comp_le hx1 fun _ => le_rfl
  have ha : PL (fun q : γ × ℕ => sz q.1) (fun q => levA (n q.1)) (encPair encIn Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat :=
    levA_C hn1
  have hb : PL (fun q : γ × ℕ => sz q.1) (fun q => levB (n q.1) (r q.1)) (encPair encIn Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat :=
    levB_C' hn1 hr1 fun q => hwL q.1
  have hfit : PL (fun q : γ × ℕ => sz q.1) (fun q => gfFit (levB (n q.1) (r q.1)) (x q.1))
      (encPair encIn Turing.MultiTapeTM.encNat) eB :=
    gfFit_pl.comp_le (g := fun q : γ × ℕ => (levB (n q.1) (r q.1), x q.1)) (hb.prod hxx)
      fun q => hwB hwL q.1
  have hf : PL (fun q : γ × ℕ => sz q.1) (fun q => gfCoord (levA (n q.1)) (levB (n q.1) (r q.1))
      (gfFit (levB (n q.1) (r q.1)) (x q.1)) q.2) (encPair encIn Turing.MultiTapeTM.encNat) eB :=
    gfCoord_pl.comp_le (g := fun q : γ × ℕ => (levA (n q.1), levB (n q.1) (r q.1),
      gfFit (levB (n q.1) (r q.1)) (x q.1), q.2)) (ha.prod (hb.prod (hfit.prod pl2)))
      fun q => (hg q.1).2.2.2.2.1.trans (hw q.1)
  exact PL.mapW (encA := Turing.MultiTapeTM.encNat) (encB := eB) (list := fun y => List.range (2 * r y))
    (f := fun (y : γ) (j : ℕ) => gfCoord (levA (n y)) (levB (n y) (r y))
      (gfFit (levB (n y) (r y)) (x y)) j) hlist hf
    ⟨3, fun y => by
      have h1 := length_encList_le eB ((List.range (2 * r y)).map fun j => gfCoord (levA (n y))
        (levB (n y) (r y)) (gfFit (levB (n y) (r y)) (x y)) j) (b := wG (levA (n y)))
        (fun e he => by
          obtain ⟨j, -, rfl⟩ := List.mem_map.1 he
          exact eB_le_wG (length_gfCoord _ _ _ _).le)
      have h2 := (hg y).2.1
      have h3 := hw y
      simp only [List.length_map, List.length_range] at h1
      have h4 : 2 * r y * (2 * wG (levA (n y)) + 1) ≤ 3 * (wG (levA (n y)) * ((r y + 1) * (r y + 1))) := by
        have := one_le_wG (levA (n y)); nlinarith
      omega⟩
variable {m i : γ → ℕ}
def hRow (s : List (List Bool)) (m i : ℕ) : List (List Bool) := (List.range m).map fun j => s.getD (i + j) []
theorem hRow_C (hn : PL sz n encIn Turing.MultiTapeTM.encNat) (hr : PL sz r encIn Turing.MultiTapeTM.encNat) (hx : PL sz x encIn eB)
    (hm : PL sz m encIn Turing.MultiTapeTM.encNat) (hi : PL sz i encIn Turing.MultiTapeTM.encNat) (hmr : ∀ y, m y ≤ r y)
    (hw : ∀ y, ΦInner (n y) (r y) ≤ sz y) :
    PL sz (fun y => hRow (rCoords (n y) (r y) (x y)) (m y) (i y)) encIn (encList eB) := by
  have hg := fun y => ΦInner_ge (n y) (r y)
  have hlist : PL sz (fun y => List.range (m y)) encIn (encList Turing.MultiTapeTM.encNat) :=
    PL.range' hm fun y => by
      have := (hg y).2.1; have := hw y; have := hmr y
      have := FLOW.length_bits_le_self (m y)
      have : (m y + 1) * ((m y).bits.length + 1) ≤ (r y + 1) * (r y + 1) :=
        Nat.mul_le_mul (by omega) (by omega)
      have := one_le_wG (levA (n y)); nlinarith
  have hx1 : PL (fun q : γ × ℕ => sz q.1) (fun q => q.1) (encPair encIn Turing.MultiTapeTM.encNat) encIn := pl1
  have hs : PL (fun q : γ × ℕ => sz q.1) (fun q => rCoords (n q.1) (r q.1) (x q.1))
      (encPair encIn Turing.MultiTapeTM.encNat) (encList eB) :=
    rCoords_C (hn.comp_le hx1 fun _ => le_rfl) (hr.comp_le hx1 fun _ => le_rfl)
      (hx.comp_le hx1 fun _ => le_rfl) fun q => hw q.1
  have hk : PL (fun q : γ × ℕ => sz q.1) (fun q => i q.1 + q.2) (encPair encIn Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat :=
    PL.natAdd' (hi.comp_le hx1 fun _ => le_rfl) pl2
  have hf : PL (fun q : γ × ℕ => sz q.1) (fun q => (rCoords (n q.1) (r q.1) (x q.1)).getD (i q.1 + q.2) [])
      (encPair encIn Turing.MultiTapeTM.encNat) eB :=
    PL.ls₂ (K2.getD_ls (enc := eB) []) hs hk
  exact PL.mapW (encA := Turing.MultiTapeTM.encNat) (encB := eB) (list := fun y => List.range (m y))
    (f := fun (y : γ) (j : ℕ) => (rCoords (n y) (r y) (x y)).getD (i y + j) []) hlist hf
    ⟨3, fun y => by
      have h1 := length_encList_le eB ((List.range (m y)).map fun j =>
        (rCoords (n y) (r y) (x y)).getD (i y + j) []) (b := wG (levA (n y)))
        (fun e he => by
          obtain ⟨j, -, rfl⟩ := List.mem_map.1 he
          exact eB_le_wG (getD_rCoords_len _ _ _ _))
      have h2 := (hg y).2.1
      have h3 := hw y
      have h5 := hmr y
      simp only [List.length_map, List.length_range] at h1
      have h4 : m y * (2 * wG (levA (n y)) + 1) ≤ 3 * (wG (levA (n y)) * ((r y + 1) * (r y + 1))) := by
        have := one_le_wG (levA (n y))
        have : m y * (2 * wG (levA (n y)) + 1) ≤ (r y + 1) * (3 * wG (levA (n y))) :=
          Nat.mul_le_mul (by omega) (by omega)
        nlinarith
      exact h1.trans (by omega)⟩
theorem rHank_C (hn : PL sz n encIn Turing.MultiTapeTM.encNat) (hr : PL sz r encIn Turing.MultiTapeTM.encNat) (hx : PL sz x encIn eB)
    (hm : PL sz m encIn Turing.MultiTapeTM.encNat) (hmr : ∀ y, m y ≤ r y) (hw : ∀ y, ΦInner (n y) (r y) ≤ sz y) :
    PL sz (fun y => rHank (rCoords (n y) (r y) (x y)) (m y)) encIn (encList (encList eB)) := by
  have hg := fun y => ΦInner_ge (n y) (r y)
  have hlist : PL sz (fun y => List.range (m y)) encIn (encList Turing.MultiTapeTM.encNat) :=
    PL.range' hm fun y => by
      have := (hg y).2.1; have := hw y; have := hmr y
      have := FLOW.length_bits_le_self (m y)
      have : (m y + 1) * ((m y).bits.length + 1) ≤ (r y + 1) * (r y + 1) :=
        Nat.mul_le_mul (by omega) (by omega)
      have := one_le_wG (levA (n y)); nlinarith
  have hx1 : PL (fun q : γ × ℕ => sz q.1) (fun q => q.1) (encPair encIn Turing.MultiTapeTM.encNat) encIn := pl1
  have hf : PL (fun q : γ × ℕ => sz q.1)
      (fun q => hRow (rCoords (n q.1) (r q.1) (x q.1)) (m q.1) q.2) (encPair encIn Turing.MultiTapeTM.encNat) (encList eB) :=
    hRow_C (hn.comp_le hx1 fun _ => le_rfl) (hr.comp_le hx1 fun _ => le_rfl)
      (hx.comp_le hx1 fun _ => le_rfl) (hm.comp_le hx1 fun _ => le_rfl) pl2 (fun q => hmr q.1)
      fun q => hw q.1
  exact PL.mapW (encA := Turing.MultiTapeTM.encNat) (encB := encList eB) (list := fun y => List.range (m y))
    (f := fun (y : γ) (i : ℕ) => hRow (rCoords (n y) (r y) (x y)) (m y) i) hlist hf
    ⟨7, fun y => by
      have hrow : ∀ i, (encList eB (hRow (rCoords (n y) (r y) (x y)) (m y) i)).length ≤
          m y * (2 * wG (levA (n y)) + 1) := fun i => by
        have := length_encList_le eB (hRow (rCoords (n y) (r y) (x y)) (m y) i) (b := wG (levA (n y)))
          (fun e he => by
            simp only [hRow, List.mem_map] at he
            obtain ⟨j, -, rfl⟩ := he
            exact eB_le_wG (getD_rCoords_len _ _ _ _))
        simpa [hRow] using this
      have h1 := length_encList_le (encList eB) ((List.range (m y)).map fun i =>
        hRow (rCoords (n y) (r y) (x y)) (m y) i) (b := m y * (2 * wG (levA (n y)) + 1))
        (fun e he => by obtain ⟨i, -, rfl⟩ := List.mem_map.1 he; exact hrow i)
      simp only [List.length_map, List.length_range] at h1
      have h2 := (hg y).2.1
      have h3 := hw y
      have h5 := hmr y
      have hA := one_le_wG (levA (n y))
      have h6 : m y * (2 * (m y * (2 * wG (levA (n y)) + 1)) + 1) ≤
          7 * (wG (levA (n y)) * ((r y + 1) * (r y + 1))) := by
        have e1 : m y * (2 * wG (levA (n y)) + 1) ≤ (r y + 1) * (3 * wG (levA (n y))) :=
          Nat.mul_le_mul (by omega) (by omega)
        have e2 : m y * (2 * (m y * (2 * wG (levA (n y)) + 1)) + 1) ≤
            (r y + 1) * (2 * ((r y + 1) * (3 * wG (levA (n y)))) + 1) :=
          Nat.mul_le_mul (by omega) (by omega)
        nlinarith
      exact h1.trans (by omega)⟩
theorem rRhs_C (hn : PL sz n encIn Turing.MultiTapeTM.encNat) (hr : PL sz r encIn Turing.MultiTapeTM.encNat) (hx : PL sz x encIn eB)
    (hm : PL sz m encIn Turing.MultiTapeTM.encNat) (hmr : ∀ y, m y ≤ r y) (hw : ∀ y, ΦInner (n y) (r y) ≤ sz y) :
    PL sz (fun y => rRhs (rCoords (n y) (r y) (x y)) (m y)) encIn (encList eB) := by
  have hrow := hRow_C hn hr hx hm hm hmr hw
  exact hrow.congr fun y => by simp only [hRow, rRhs]
theorem rConnTry_C (hn : PL sz n encIn Turing.MultiTapeTM.encNat) (hr : PL sz r encIn Turing.MultiTapeTM.encNat) (hx : PL sz x encIn eB)
    (hm : PL sz m encIn Turing.MultiTapeTM.encNat) (hmr : ∀ y, m y ≤ r y) (hw : ∀ y, ΦInner (n y) (r y) ≤ sz y) :
    PL sz (fun y => rConnTry (levA (n y)) (rCoords (n y) (r y) (x y)) (m y)) encIn
      (encOption (encList eB)) := by
  have hg := fun y => ΦInner_ge (n y) (r y)
  have ha : PL sz (fun y => levA (n y)) encIn Turing.MultiTapeTM.encNat := levA_C hn
  have hH := rHank_C hn hr hx hm hmr hw
  have hR := rRhs_C hn hr hx hm hmr hw
  have hG : PL sz (fun y => rGauss (gfOps (levA (n y))) (rHank (rCoords (n y) (r y) (x y)) (m y))
      (rRhs (rCoords (n y) (r y) (x y)) (m y))) encIn (encPair encBool (encList eB)) :=
    (rGauss_inO (U := gfFam)).comp_le (g := fun y => (levA (n y), rHank (rCoords (n y) (r y) (x y)) (m y),
      rRhs (rCoords (n y) (r y) (x y)) (m y))) (ha.prod (hH.prod hR)) fun y => by
        show wG (levA (n y)) * (((rHank (rCoords (n y) (r y) (x y)) (m y)).length + 1) *
          (maxLen (rHank (rCoords (n y) (r y) (x y)) (m y)) + 1)) ≤ sz y
        rw [length_rHank]
        have e1 := maxLen_le (rHank_rows (rCoords (n y) (r y) (x y)) (m y))
        have e2 := hmr y
        have e3 : (m y + 1) * (maxLen (rHank (rCoords (n y) (r y) (x y)) (m y)) + 1) ≤
            (r y + 1) * (r y + 1) := Nat.mul_le_mul (by omega) (by omega)
        exact (Nat.mul_le_mul_left _ e3).trans ((hg y).2.1.trans (hw y))
  have hone : PL sz (fun y => gfOne (levA (n y))) encIn eB :=
    gfOne_pl.comp_le ha fun y => (le_trans (Nat.le_add_right _ _) (hg y).2.2.2.2.1).trans (hw y)
  have h := PL.ite (PL.fst' hG) (PL.some' (PL.snoc' (PL.snd' hG) hone))
    (PL.const (encOut := encOption (encList eB)) none)
  exact h.congr fun y => rfl
theorem rConnPoly_C (hn : PL sz n encIn Turing.MultiTapeTM.encNat) (hr : PL sz r encIn Turing.MultiTapeTM.encNat) (hx : PL sz x encIn eB)
    (hw : ∀ y, ΦInner (n y) (r y) ≤ sz y) :
    PL sz (fun y => rConnPoly (levA (n y)) (r y) (rCoords (n y) (r y) (x y))) encIn
      (encOption (encList eB)) := by
  have hg := fun y => ΦInner_ge (n y) (r y)
  have hlist : PL sz (fun y => (List.range (r y + 1)).reverse) encIn (encList Turing.MultiTapeTM.encNat) :=
    PL.ls LS.reverse (PL.range' (PL.natAdd' hr (PL.const 1)) fun y => (hg y).2.2.2.1.trans (hw y))
  have hx1 : PL (fun q : γ × ℕ => sz q.1) (fun q => q.1) (encPair encIn Turing.MultiTapeTM.encNat) encIn := pl1
  have hr1 : PL (fun q : γ × ℕ => sz q.1) (fun q => r q.1) (encPair encIn Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat :=
    hr.comp_le hx1 fun _ => le_rfl
  have hf : PL (fun q : γ × ℕ => sz q.1)
      (fun q => rConnTry (levA (n q.1)) (rCoords (n q.1) (r q.1) (x q.1)) (min q.2 (r q.1)))
      (encPair encIn Turing.MultiTapeTM.encNat) (encOption (encList eB)) :=
    rConnTry_C (hn.comp_le hx1 fun _ => le_rfl) hr1 (hx.comp_le hx1 fun _ => le_rfl)
      (PL.min' pl2 hr1) (fun q => min_le_right _ _) fun q => hw q.1
  exact PL.findSomeW (encA := Turing.MultiTapeTM.encNat) (encB := encList eB)
    (list := fun y => (List.range (r y + 1)).reverse)
    (f := fun (y : γ) (m : ℕ) => rConnTry (levA (n y)) (rCoords (n y) (r y) (x y)) (min m (r y)))
    hlist hf
theorem rRootT_C {P : γ → List (List Bool)} (hn : PL sz n encIn Turing.MultiTapeTM.encNat) (hr : PL sz r encIn Turing.MultiTapeTM.encNat)
    (hP : PL sz P encIn (encList eB)) (hPl : ∀ y, (P y).length ≤ r y + 1)
    (hw : ∀ y, ΦInner (n y) (r y) ≤ sz y) :
    PL sz (fun y => rRootT (n y) (P y)) encIn (encList Turing.MultiTapeTM.encNat) := by
  have hg := fun y => ΦInner_ge (n y) (r y)
  have hlist : PL sz (fun y => List.range (n y)) encIn (encList Turing.MultiTapeTM.encNat) :=
    PL.range' hn fun y => (hg y).2.2.1.trans (hw y)
  have hx1 : PL (fun q : γ × ℕ => sz q.1) (fun q => q.1) (encPair encIn Turing.MultiTapeTM.encNat) encIn := pl1
  have ha : PL (fun q : γ × ℕ => sz q.1) (fun q => levA (n q.1)) (encPair encIn Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat :=
    levA_C (hn.comp_le hx1 fun _ => le_rfl)
  have hwa : ∀ q : γ × ℕ, wG (levA (n q.1)) ≤ sz q.1 := fun q =>
    (le_trans (Nat.le_add_right _ _) (hg q.1).2.2.2.2.1).trans (hw q.1)
  have hbeta : PL (fun q : γ × ℕ => sz q.1) (fun q => gfOfNat (levA (n q.1)) (q.2 + 1))
      (encPair encIn Turing.MultiTapeTM.encNat) eB :=
    gfOfNat_pl.comp_le (g := fun q : γ × ℕ => (levA (n q.1), q.2 + 1))
      (ha.prod (PL.natAdd' pl2 (PL.const 1))) hwa
  have hev : PL (fun q : γ × ℕ => sz q.1)
      (fun q => rEval (gfOps (levA (n q.1))) (P q.1) (gfOfNat (levA (n q.1)) (q.2 + 1)))
      (encPair encIn Turing.MultiTapeTM.encNat) eB :=
    rEval_pl (U := gfFam) (par := fun q : γ × ℕ => levA (n q.1)) ha
      (hP.comp_le hx1 fun _ => le_rfl) hbeta fun q => by
        show wG (levA (n q.1)) * ((P q.1).length + 1) ≤ sz q.1
        have e1 : wG (levA (n q.1)) * ((P q.1).length + 1) ≤ wG (levA (n q.1)) * ((r q.1 + 2) * (r q.1 + 2)) :=
          Nat.mul_le_mul_left _ (by have := hPl q.1; nlinarith)
        rw [← Nat.mul_assoc] at e1
        exact e1.trans ((hg q.1).2.2.2.2.2.trans (hw q.1))
  have hz : PL (fun q : γ × ℕ => sz q.1) (fun q => gfZero (levA (n q.1))) (encPair encIn Turing.MultiTapeTM.encNat) eB :=
    gfZero_pl.comp_le ha hwa
  have ht : PL (fun q : γ × ℕ => sz q.1)
      (fun q => gfEq (rEval (gfOps (levA (n q.1))) (P q.1) (gfOfNat (levA (n q.1)) (q.2 + 1)))
        (gfZero (levA (n q.1)))) (encPair encIn Turing.MultiTapeTM.encNat) encBool :=
    PL.ls₂ LS.gfEq hev hz
  exact PL.filterW (encA := Turing.MultiTapeTM.encNat) (list := fun y => List.range (n y))
    (t := fun (y : γ) (v : ℕ) => gfEq (rEval (gfOps (levA (n y))) (P y) (gfOfNat (levA (n y)) (v + 1)))
      (gfZero (levA (n y)))) hlist ht
theorem rInnerFin_C {P : γ → List (List Bool)} (hn : PL sz n encIn Turing.MultiTapeTM.encNat) (hr : PL sz r encIn Turing.MultiTapeTM.encNat)
    (hx : PL sz x encIn eB) (hP : PL sz P encIn (encList eB)) (hPl : ∀ y, (P y).length ≤ r y + 1)
    (hw : ∀ y, ΦInner (n y) (r y) ≤ sz y) :
    PL sz (fun y => rInnerFin (n y) (r y) (x y) (P y)) encIn (encOption (encList Turing.MultiTapeTM.encNat)) := by
  have hg := fun y => ΦInner_ge (n y) (r y)
  have hwL : ∀ y, ΦLab (n y) (r y) ≤ sz y := fun y => (hg y).1.trans (hw y)
  have hT := rRootT_C hn hr hP hPl hw
  have hfit : PL sz (fun y => gfFit (levB (n y) (r y)) (x y)) encIn eB :=
    gfFit_pl.comp_le (g := fun y => (levB (n y) (r y), x y)) ((levB_C' hn hr hwL).prod hx) (hwB hwL)
  have hc : PL sz (fun y => decide ((rRootT (n y) (P y)).length ≤ r y) &&
      gfEq (rAlphaL (n y) (r y) (rRootT (n y) (P y))) (gfFit (levB (n y) (r y)) (x y))) encIn encBool :=
    PL.and' (PL.natLe' (PL.length' hT) hr) (PL.ls₂ LS.gfEq (rAlphaL_C hn hr hT hwL) hfit)
  exact (PL.ite hc (PL.some' hT) (PL.const (encOut := encOption (encList Turing.MultiTapeTM.encNat)) none)).congr
    fun y => rfl
theorem rInnerDec_C (hn : PL sz n encIn Turing.MultiTapeTM.encNat) (hr : PL sz r encIn Turing.MultiTapeTM.encNat) (hx : PL sz x encIn eB)
    (hw : ∀ y, ΦInner (n y) (r y) ≤ sz y) :
    PL sz (fun y => rInnerDec (n y) (r y) (x y)) encIn (encOption (encList Turing.MultiTapeTM.encNat)) := by
  have hC := rConnPoly_C hn hr hx hw
  have hF := rInnerFin_C (P := fun y => (rConnPoly (levA (n y)) (r y) (rCoords (n y) (r y) (x y))).getD [])
    hn hr hx (PL.getD' [] hC) (fun y => rConnPoly_getD_len _ _ _) hw
  exact (PL.ite (PL.isSome' hC) hF (PL.const (encOut := encOption (encList Turing.MultiTapeTM.encNat)) none)).congr
    fun y => rfl
end Comp
theorem rInnerDec_inO : PL (fun q : ℕ × ℕ × List Bool => ΦInner q.1 q.2.1)
    (fun q => rInnerDec q.1 q.2.1 q.2.2) (encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat eB))
    (encOption (encList Turing.MultiTapeTM.encNat)) :=
  rInnerDec_C (PL.fst' PL.id) (PL.fst' (PL.snd' PL.id)) (PL.snd' (PL.snd' PL.id)) fun _ => le_rfl
theorem rInnerDec_sublist {n r : ℕ} {x : List Bool} {T : List ℕ} (h : rInnerDec n r x = some T) :
    T.Sublist (List.range n) ∧ T.length ≤ r := by
  unfold rInnerDec at h
  split_ifs at h
  unfold rInnerFin at h
  split_ifs at h with hc
  obtain rfl := Option.some.inj h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  exact ⟨List.filter_sublist, hc.1⟩
theorem rInnerDec_encLen {n r : ℕ} {x : List Bool} {T : List ℕ} (h : rInnerDec n r x = some T) :
    (encList Turing.MultiTapeTM.encNat T).length ≤ 2 * ((n + 1) * (n.bits.length + 1)) :=
  length_encNL_sublist_range (rInnerDec_sublist h).1
theorem ΦInner_shape {n r : ℕ} (h : r ≤ n) :
    ΦInner n r ≤ 200 * ((n + 1) * (r + 1) * (Nat.log2 n + 1)) := by
  have hB := d_levB_le n r
  have hA := d_levA_le n
  set L := Nat.log2 n
  have eA : wG (levA n) = 3 * d (levA n) + 1 := rfl
  have eB' : wG (levB n r) = 3 * d (levB n r) + 1 := rfl
  have w1 : wG (levB n r) ≤ 109 * ((r + 1) * (L + 1)) := by
    have : (3 * L + 6) * (6 * r + 1) ≤ 36 * ((r + 1) * (L + 1)) := by nlinarith
    have : 1 ≤ (r + 1) * (L + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
    omega
  have w2 : wG (levA n) ≤ 19 * (L + 1) := by omega
  have s1 : (r + 2) * (r + 2) ≤ 4 * ((n + 1) * (r + 1)) := by nlinarith
  unfold ΦInner
  have t1 : wG (levB n r) * (n + 1) ≤ 109 * ((r + 1) * (L + 1)) * (n + 1) := Nat.mul_le_mul_right _ w1
  have t2 : wG (levA n) * (r + 2) * (r + 2) ≤ 19 * (L + 1) * (4 * ((n + 1) * (r + 1))) := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul w2 s1
  have e1 : 109 * ((r + 1) * (L + 1)) * (n + 1) = 109 * ((n + 1) * (r + 1) * (L + 1)) := by ring
  have e2 : 19 * (L + 1) * (4 * ((n + 1) * (r + 1))) = 76 * ((n + 1) * (r + 1) * (L + 1)) := by ring
  omega
theorem ΦLab_shape {n r : ℕ} (h : r ≤ n) :
    ΦLab n r ≤ 200 * ((n + 1) * (r + 1) * (Nat.log2 n + 1)) :=
  (ΦInner_ge n r).1.trans (ΦInner_shape h)
end HypRecov.IMPL.SYN

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.SYN
open Turing.MultiTapeTM HypRecov.LS HypRecov.IMPL HypRecov.GF HypRecov.SYN
theorem ΦLab_le_ψ (n r : ℕ) : ΦLab n r ≤ ψS 132 1 ((n + 1) * (r + 1)) := by
  unfold ψS ΦLab
  set m := (n + 1) * (r + 1)
  have hn : n ≤ m := by
    have : n + 1 ≤ m := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hr : r + 1 ≤ m := Nat.le_mul_of_pos_left _ (by omega)
  have hn1 : 1 ≤ m := by omega
  have h1 := wB_le_size r hn
  have h2 := wA_le_size hn
  have h3 := bits_two_mul_le (show r ≤ m by omega)
  have e1 : 109 * (m.size + 1) * (r + 1) ≤ 109 * m * (m.size + 1) := by
    have := Nat.mul_le_mul_left (109 * (m.size + 1)) hr; nlinarith
  have e2 : 19 * (m.size + 1) ≤ 19 * m * (m.size + 1) := by nlinarith
  have e3 : (2 * r + 1) * ((2 * r).bits.length + 1) ≤ (2 * m) * (2 * (m.size + 1)) :=
    Nat.mul_le_mul (by omega) (by omega)
  rw [pow_one]
  nlinarith
abbrev encFcvIn : ℕ × ℕ × ℕ × ℕ × List ℕ ↪ List Bool :=
  encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat (encList Turing.MultiTapeTM.encNat))))
theorem fcValL_pl : PL (fun y : ℕ × ℕ × ℕ × ℕ × List ℕ => ψS 132 1 ((y.1 + 1) * (y.2.1 + 1)))
    (fun y => ((gLD y.1 y.2.1).fcValL y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2).val) encFcvIn eB :=
  (rFcVal_inO.mono_sz ⟨1, fun y => by
    have := ΦLab_le_ψ y.1 y.2.1; dsimp only at this ⊢; omega⟩).congr
    fun y => (rFcVal_eq _ _ _ _ _).symm
end HypRecov.IMPL.SYN

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.K2
open Turing.MultiTapeTM HypRecov.LS HypRecov.IMPL.FLOW
abbrev encAcc : List (List ℕ) ↪ List Bool := encList encNL
abbrev Ctx := ℕ × ℕ × List (ℕ × ℕ) × List (List ℕ × ℕ)
abbrev encCtx : Ctx ↪ List Bool := encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat (encPair encC encH))
abbrev BrI := (Ctx × List (List ℕ)) × ℕ × ℕ
abbrev encBrI : BrI ↪ List Bool := encPair (encPair encCtx encAcc) encPN
def Φbr (x : BrI) : ℕ := ΦF (x.1.1.1, x.1.1.2.2.2, x.2.1, x.2.2, x.1.1.2.1 + 1) + Φrg x.1.1.1
def brStepI (x : BrI) : List (List ℕ) :=
  HypRecov.K2.brStep x.1.1.1 x.1.1.2.1 x.1.1.2.2.1 x.1.1.2.2.2 x.1.2 x.2.1 x.2.2
theorem contains_ls : LS (fun p : List (List ℕ) × List ℕ => p.1.contains p.2)
    (encPair encAcc encNL) encBool := by
  have ht : LS (fun z : List ℕ × List ℕ => decide (z.2 = z.1)) (encPair encNL encNL) encBool :=
    HypRecov.IMPL.LS.eq.comp (LS.snd.prod LS.fst)
  exact ((LS.anyP ht).comp (LS.snd.prod LS.fst)).congr fun p => by
    rw [Bool.eq_iff_iff]; simp [List.any_eq_true]
def resI (x : BrI) : ℕ × List ℕ :=
  HypRecov.FLOW.capFlowL x.1.1.1 x.1.1.2.2.2 x.2.1 x.2.2 (x.1.1.2.1 + 1)
def UI (x : BrI) : List ℕ := HypRecov.K2.incL x.1.1.1 x.1.1.2.2.1 (resI x).2
theorem brStepI_eq (x : BrI) : brStepI x =
    if decide ((resI x).1 = x.1.1.2.1) then
      (if x.1.2.contains (UI x) || decide (x.1.1.1 ≤ x.1.2.length) then x.1.2 else UI x :: x.1.2)
    else x.1.2 := by
  simp only [brStepI, HypRecov.K2.brStep, resI, UI]
  by_cases h : (HypRecov.FLOW.capFlowL x.1.1.1 x.1.1.2.2.2 x.2.1 x.2.2 (x.1.1.2.1 + 1)).1 = x.1.1.2.1
  · simp only [h, decide_true, if_true]
    rfl
  · simp only [h, decide_false, if_false, Bool.false_eq_true]
theorem hn_ls : LS (fun x : BrI => x.1.1.1) encBrI Turing.MultiTapeTM.encNat := LS.fst.comp (LS.fst.comp LS.fst)
theorem hr_ls : LS (fun x : BrI => x.1.1.2.1) encBrI Turing.MultiTapeTM.encNat :=
  LS.fst.comp (LS.snd.comp (LS.fst.comp LS.fst))
theorem hacc_ls : LS (fun x : BrI => x.1.2) encBrI encAcc := LS.snd.comp LS.fst
theorem hin_ls : LS (fun x : BrI => ((x.1.1.1, x.1.1.2.2.2, x.2.1, x.2.2, x.1.1.2.1 + 1) : FI))
    encBrI encFI := by
  have hH : LS (fun x : BrI => x.1.1.2.2.2) encBrI encH :=
    LS.snd.comp (LS.snd.comp (LS.snd.comp (LS.fst.comp LS.fst)))
  have hu : LS (fun x : BrI => x.2.1) encBrI Turing.MultiTapeTM.encNat := LS.fst.comp LS.snd
  have hv : LS (fun x : BrI => x.2.2) encBrI Turing.MultiTapeTM.encNat := LS.snd.comp LS.snd
  exact (hn_ls).prod (hH.prod (hu.prod (hv.prod (LS.add' hr_ls (LS.const 1)))))
theorem resI_cs : CS Φbr resI encBrI (encPair Turing.MultiTapeTM.encNat encNL) := by
  have h : CS Φbr (fun x : BrI => (fun y : FI => HypRecov.FLOW.capFlowL y.1 y.2.1 y.2.2.1 y.2.2.2.1
      y.2.2.2.2) ((x.1.1.1, x.1.1.2.2.2, x.2.1, x.2.2, x.1.1.2.1 + 1) : FI)) encBrI
      (encPair Turing.MultiTapeTM.encNat encNL) :=
    CS.comp (Φ := ΦF) capFlowL_cs (CS.of_LS hin_ls) ⟨1, fun x => by unfold Φbr; dsimp only; omega⟩
  exact h
theorem UI_cs : CS Φbr UI encBrI encNL := by
  have hC : LS (fun x : BrI => x.1.1.2.2.1) encBrI encC :=
    LS.fst.comp (LS.snd.comp (LS.snd.comp (LS.fst.comp LS.fst)))
  have h : CS Φbr (fun x : BrI => (fun y : ℕ × List (ℕ × ℕ) × List ℕ => HypRecov.K2.incL y.1 y.2.1
      y.2.2) (x.1.1.1, x.1.1.2.2.1, (resI x).2)) encBrI encNL :=
    CS.comp incL_cs (CS.prod (CS.of_LS hn_ls) (CS.prod (CS.of_LS hC) (CS.snd' resI_cs)))
      ⟨1, fun x => by unfold Φbr; dsimp only; omega⟩
  exact h
theorem brStep_cs : CS Φbr brStepI encBrI encAcc := by
  have hc1 : CS Φbr (fun x : BrI => decide ((resI x).1 = x.1.1.2.1)) encBrI encBool :=
    LS.compCS (LS.eq' LS.fst LS.snd) (CS.prod (CS.fst' resI_cs) (CS.of_LS hr_ls))
  have hc2 : CS Φbr (fun x : BrI => x.1.2.contains (UI x) || decide (x.1.1.1 ≤ x.1.2.length))
      encBrI encBool :=
    LS.compCS (LS.or' (contains_ls.comp ((LS.snd.comp LS.fst).prod LS.snd))
        (LS.le' (LS.fst.comp LS.fst) (LS.length.comp (LS.snd.comp LS.fst))))
      (CS.prod (CS.of_LS (hn_ls.prod hacc_ls)) UI_cs)
  have hcons : CS Φbr (fun x : BrI => UI x :: x.1.2) encBrI encAcc :=
    LS.compCS (HypRecov.IMPL.FLOW.LS.cons (enc := encNL)) (CS.prod UI_cs (CS.of_LS hacc_ls))
  exact (CS.ite hc1 (CS.ite hc2 (CS.of_LS hacc_ls) hcons) (CS.of_LS hacc_ls)).congr
    fun x => (brStepI_eq x).symm
theorem length_toLE {n : ℕ} (e : Finset (Fin n)) : (HypRecov.FLOW.toLE e).length = e.card := by
  unfold HypRecov.FLOW.toLE
  rw [List.length_map, HypRecov.K2.length_finRange_filter n (· ∈ e)]
  congr 1
  ext x; simp
theorem starL_wf (n : ℕ) (C : List (ℕ × ℕ)) :
    ∀ p ∈ HypRecov.K2.starL n C, ∀ x ∈ p.1, x < n := by
  intro p hp x hx
  simp only [HypRecov.K2.starL, List.mem_map, List.mem_range] at hp
  obtain ⟨w, hw, rfl⟩ := hp
  simp only [List.mem_cons] at hx
  rcases hx with rfl | hx
  · exact hw
  · exact List.mem_range.1 ((nbrs_sublist n C w).subset hx)
theorem length_incL_of_val (n r : ℕ) (C : List (ℕ × ℕ)) (u v : ℕ) (hu : u < n) (hv : v < n)
    (hval : (HypRecov.FLOW.capFlowL n (HypRecov.K2.starL n C) u v (r + 1)).1 = r) :
    (HypRecov.K2.incL n C (HypRecov.FLOW.capFlowL n (HypRecov.K2.starL n C) u v (r + 1)).2).length
      = r := by
  obtain ⟨-, -, h3⟩ := HypRecov.FLOW.capFlowL_spec n (HypRecov.K2.starL n C) u v (r + 1)
    (starL_wf n C) hu hv
  obtain ⟨-, -, -, hcut⟩ := h3 (by omega)
  rw [HypRecov.K2.incL_eq, length_toLE, ← HypRecov.K2.cutL_starL, hcut, hval]
theorem brStep_shape (n r : ℕ) (C : List (ℕ × ℕ)) (H : List (List ℕ × ℕ)) (acc : List (List ℕ))
    (u v : ℕ) : HypRecov.K2.brStep n r C H acc u v = acc ∨
      ∃ U, HypRecov.K2.brStep n r C H acc u v = U :: acc ∧ acc.length < n ∧
        U.Sublist (List.range n) ∧
        (H = HypRecov.K2.starL n C → u < n → v < n → U.length ≤ r) := by
  unfold HypRecov.K2.brStep
  dsimp only
  split_ifs with h1 h2
  · exact Or.inl rfl
  · refine Or.inr ⟨_, rfl, ?_, incL_sublist n C _, fun hH hu hv => ?_⟩
    · simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at h2
      omega
    · subst hH
      exact (length_incL_of_val n r C u v hu hv h1).le
  · exact Or.inl rfl
end HypRecov.IMPL.K2

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.K2
open Turing.MultiTapeTM HypRecov.LS HypRecov.IMPL.FLOW
def innerStep (c : Ctx) (u : ℕ) (acc : List (List ℕ)) (v : ℕ) : List (List ℕ) :=
  if u < v then HypRecov.K2.brStep c.1 c.2.1 c.2.2.1 c.2.2.2 acc u v else acc
def outerStep (c : Ctx) (acc : List (List ℕ)) (u : ℕ) : List (List ℕ) :=
  (List.range c.1).foldl (innerStep c u) acc
theorem bridgesRaw_eq (n r : ℕ) (C : List (ℕ × ℕ)) :
    HypRecov.K2.bridgesRaw n r C =
      (List.range n).foldl (outerStep (n, r, C, HypRecov.K2.starL n C)) [] := rfl
def Rof (c : Ctx) : ℕ := if c.2.2.2 = HypRecov.K2.starL c.1 c.2.2.1 then c.2.1 else c.1
def GoodAcc (n R : ℕ) (A : List (List ℕ)) : Prop := ∀ U ∈ A, U.length ≤ R ∧ ∀ y ∈ U, y < n
theorem innerStep_shape (c : Ctx) (u : ℕ) (acc : List (List ℕ)) (v : ℕ) (hv : v < c.1) :
    innerStep c u acc v = acc ∨ ∃ U, innerStep c u acc v = U :: acc ∧ acc.length < c.1 ∧
      U.length ≤ Rof c ∧ ∀ y ∈ U, y < c.1 := by
  unfold innerStep
  split_ifs with huv
  · rcases brStep_shape c.1 c.2.1 c.2.2.1 c.2.2.2 acc u v with h | ⟨U, h1, h2, h3, h4⟩
    · exact Or.inl h
    · refine Or.inr ⟨U, h1, h2, ?_, fun y hy => List.mem_range.1 (h3.subset hy)⟩
      unfold Rof
      split_ifs with hH
      · exact h4 hH (by omega) hv
      · simpa using h3.length_le
  · exact Or.inl rfl
theorem inner_shape (c : Ctx) (u : ℕ) : ∀ (l : List ℕ) (acc0 : List (List ℕ)),
    (∀ v ∈ l, v < c.1) → ∃ A, l.foldl (innerStep c u) acc0 = A ++ acc0 ∧
      (A = [] ∨ (A ++ acc0).length ≤ c.1) ∧ GoodAcc c.1 (Rof c) A
  | [], acc0, _ => ⟨[], by simp, Or.inl rfl, by simp [GoodAcc]⟩
  | v :: l, acc0, hl => by
    rw [List.foldl_cons]
    have hl' : ∀ w ∈ l, w < c.1 := fun w hw => hl w (List.mem_cons_of_mem _ hw)
    rcases innerStep_shape c u acc0 v (hl v List.mem_cons_self) with h | ⟨U, h1, h2, h3, h4⟩
    · rw [h]; exact inner_shape c u l acc0 hl'
    · rw [h1]
      obtain ⟨A, e1, e2, e3⟩ := inner_shape c u l (U :: acc0) hl'
      refine ⟨A ++ [U], by rw [e1]; simp, Or.inr ?_, ?_⟩
      · rcases e2 with rfl | e2
        · simp; omega
        · simpa using e2
      · intro W hW
        simp only [List.mem_append, List.mem_singleton] at hW
        rcases hW with hW | rfl
        · exact e3 W hW
        · exact ⟨h3, h4⟩
theorem length_encAcc_good (n R : ℕ) (A : List (List ℕ)) (hA : GoodAcc n R A) :
    (encAcc A).length ≤ A.length * (2 * (R * (2 * n.bits.length + 1)) + 1) :=
  length_encList_le encNL A fun U hU =>
    (length_encList_lt_le U n (hA U hU).2).trans (Nat.mul_le_mul_right _ (hA U hU).1)
def Φo (q : (Ctx × List (List ℕ)) × ℕ) : ℕ :=
  ΦF (q.1.1.1, q.1.1.2.2.2, q.2, q.1.1.1, q.1.1.2.1 + 1) + Φrg q.1.1.1 +
    q.1.1.1 * (2 * (Rof q.1.1 * (2 * q.1.1.1.bits.length + 1)) + 1)
theorem ΦF_mono_v (n : ℕ) (H : List (List ℕ × ℕ)) (u v v' k : ℕ) (h : v ≤ v') :
    ΦF (n, H, u, v, k) ≤ ΦF (n, H, u, v', k) := by
  unfold ΦF LI BI NI
  exact Nat.mul_le_mul_left _ (Nat.succ_le_succ (length_bits_le_of_le' (by dsimp only; omega)))
abbrev encOI' : (Ctx × List (List ℕ)) × ℕ ↪ List Bool := encPair (encPair encCtx encAcc) Turing.MultiTapeTM.encNat
theorem innerStep_cs : CS (fun z : ((Ctx × ℕ) × List (List ℕ)) × ℕ => Φbr ((z.1.1.1, z.1.2), z.1.1.2, z.2))
    (fun z : ((Ctx × ℕ) × List (List ℕ)) × ℕ => innerStep z.1.1.1 z.1.1.2 z.1.2 z.2)
    (encPair (encPair (encPair encCtx Turing.MultiTapeTM.encNat) encAcc) Turing.MultiTapeTM.encNat) encAcc := by
  have hu : LS (fun z : ((Ctx × ℕ) × List (List ℕ)) × ℕ => z.1.1.2)
      (encPair (encPair (encPair encCtx Turing.MultiTapeTM.encNat) encAcc) Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat := LS.snd.comp (LS.fst.comp LS.fst)
  have hv : LS (fun z : ((Ctx × ℕ) × List (List ℕ)) × ℕ => z.2)
      (encPair (encPair (encPair encCtx Turing.MultiTapeTM.encNat) encAcc) Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat := LS.snd
  have hacc : LS (fun z : ((Ctx × ℕ) × List (List ℕ)) × ℕ => z.1.2)
      (encPair (encPair (encPair encCtx Turing.MultiTapeTM.encNat) encAcc) Turing.MultiTapeTM.encNat) encAcc := LS.snd.comp LS.fst
  have hg : LS (fun z : ((Ctx × ℕ) × List (List ℕ)) × ℕ => (((z.1.1.1, z.1.2), z.1.1.2, z.2) : BrI))
      (encPair (encPair (encPair encCtx Turing.MultiTapeTM.encNat) encAcc) Turing.MultiTapeTM.encNat) encBrI :=
    ((LS.fst.comp (LS.fst.comp LS.fst)).prod hacc).prod (hu.prod hv)
  have hbr : CS (fun z : ((Ctx × ℕ) × List (List ℕ)) × ℕ => Φbr ((z.1.1.1, z.1.2), z.1.1.2, z.2))
      (fun z : ((Ctx × ℕ) × List (List ℕ)) × ℕ => brStepI ((z.1.1.1, z.1.2), z.1.1.2, z.2))
      (encPair (encPair (encPair encCtx Turing.MultiTapeTM.encNat) encAcc) Turing.MultiTapeTM.encNat) encAcc :=
    CS.comp brStep_cs (CS.of_LS hg) ⟨1, fun z => by dsimp only; omega⟩
  refine (CS.ite (CS.of_LS (LS.lt' hu hv)) hbr (CS.of_LS hacc)).congr fun z => ?_
  unfold innerStep
  by_cases h : z.1.1.2 < z.2
  · simp only [h, decide_true, if_true]; rfl
  · simp only [h, decide_false, if_false, Bool.false_eq_true]
theorem outerStep_cs : CS Φo (fun q : (Ctx × List (List ℕ)) × ℕ => outerStep q.1.1 q.1.2 q.2)
    encOI' encAcc := by
  have hpar : CS Φo (fun q : (Ctx × List (List ℕ)) × ℕ => ((q.1.1, q.2) : Ctx × ℕ)) encOI'
      (encPair encCtx Turing.MultiTapeTM.encNat) := CS.of_LS ((LS.fst.comp LS.fst).prod LS.snd)
  have hlist : CS Φo (fun q : (Ctx × List (List ℕ)) × ℕ => List.range q.1.1.1) encOI' encNL :=
    range_cs (LS.fst.comp (LS.fst.comp LS.fst)) fun q => by unfold Φo; omega
  have hinit : CS Φo (fun q : (Ctx × List (List ℕ)) × ℕ => q.1.2) encOI' encAcc :=
    CS.of_LS (LS.snd.comp LS.fst)
  have h := HypRecov.IMPL.PL.foldlWith (encA := Turing.MultiTapeTM.encNat) (encL := encNL)
    (step := fun (p : Ctx × ℕ) acc v => innerStep p.1 p.2 acc v) hpar hlist hinit innerStep_cs
    ⟨2, fun q i hi => ?_⟩ ⟨1, fun q i hi => ?_⟩
  · exact h
  · obtain ⟨A, e1, e2, e3⟩ := inner_shape q.1.1 q.2 ((List.range q.1.1.1).take i) q.1.2
      (fun v hv => List.mem_range.1 (List.mem_of_mem_take hv))
    have h1 := length_encAcc_good _ _ A e3
    have h2 : A.length ≤ q.1.1.1 := by
      rcases e2 with rfl | e2
      · simp
      · simp only [List.length_append] at e2; omega
    have h3 : (encAcc q.1.2).length ≤ (encOI' q).length := by
      simp only [length_encPair]; omega
    have h4 : A.length * (2 * (Rof q.1.1 * (2 * q.1.1.1.bits.length + 1)) + 1) ≤ Φo q := by
      unfold Φo
      have := Nat.mul_le_mul_right (2 * (Rof q.1.1 * (2 * q.1.1.1.bits.length + 1)) + 1) h2
      omega
    have key : (encAcc (A ++ q.1.2)).length ≤ 2 * (Φo q + (encOI' q).length + 1) := by
      have e : encAcc (A ++ q.1.2) = encAcc A ++ encAcc q.1.2 := encList_append encNL A q.1.2
      rw [e, List.length_append]; omega
    rw [e1]; exact key
  · dsimp only
    have hv : (List.range q.1.1.1)[i] < q.1.1.1 := by simpa using hi
    have := ΦF_mono_v q.1.1.1 q.1.1.2.2.2 q.2 _ q.1.1.1 (q.1.1.2.1 + 1) hv.le
    unfold Φbr Φo
    dsimp only
    omega
abbrev encK : ℕ × ℕ × List (ℕ × ℕ) ↪ List Bool := encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat encC)
def ΦK (n r m : ℕ) : ℕ := (n * (4 * r + 8) + 2 * m + r + 4) * ((5 * n + r + 2).bits.length + 1)
def ΦKx (x : ℕ × ℕ × List (ℕ × ℕ)) : ℕ := ΦK x.1 x.2.1 x.2.2.length
theorem AI_starL (n r u v : ℕ) (C : List (ℕ × ℕ)) :
    AI ((n, HypRecov.K2.starL n C, u, v, r) : FI) ≤ 2 * n + 2 * C.length := by
  unfold AI
  dsimp only
  have hs := sum_length_nbrs_le n C
  have : ((HypRecov.K2.starL n C).map fun p => p.1.length).sum =
      n + ((List.range n).map fun w => (HypRecov.K2.nbrs n C w).length).sum := by
    unfold HypRecov.K2.starL
    rw [List.map_map]
    have : ((fun p : List ℕ × ℕ => p.1.length) ∘ fun w => (w :: HypRecov.K2.nbrs n C w, 1)) =
        fun w => (HypRecov.K2.nbrs n C w).length + 1 := by funext w; simp
    rw [this, List.sum_map_add]
    simp; omega
  rw [this]
  simp only [HypRecov.K2.starL, List.length_map, List.length_range]
  omega
theorem ΦF_starL_le (n r u : ℕ) (C : List (ℕ × ℕ)) (hu : u < n) :
    ΦF ((n, HypRecov.K2.starL n C, u, n, r + 1) : FI) ≤
      (5 * n + 2 * C.length + r + 2) * ((5 * n + r + 2).bits.length + 1) := by
  have hA := AI_starL n (r + 1) u n C
  have hlen : (HypRecov.K2.starL n C).length = n := by simp [HypRecov.K2.starL]
  unfold ΦF
  apply Nat.mul_le_mul
  · unfold NI; dsimp only; rw [hlen]; omega
  · unfold LI BI NI; dsimp only; rw [hlen]
    exact Nat.succ_le_succ (length_bits_le_of_le' (by omega))
theorem Φo_le (n r u : ℕ) (C : List (ℕ × ℕ)) (acc : List (List ℕ)) (hu : u < n) :
    Φo (((n, r, C, HypRecov.K2.starL n C), acc), u) ≤ ΦK n r C.length := by
  unfold Φo ΦK Φrg
  dsimp only
  have hR : Rof (n, r, C, HypRecov.K2.starL n C) = r := by simp [Rof]
  rw [hR]
  have h1 := ΦF_starL_le n r u C hu
  set L := (5 * n + r + 2).bits.length
  have hb : n.bits.length ≤ L := length_bits_le_of_le' (by omega)
  have h2 : (n + 1) * (n.bits.length + 1) ≤ (n + 1) * (L + 1) := Nat.mul_le_mul_left _ (by omega)
  have h3 : 2 * (r * (2 * n.bits.length + 1)) + 1 ≤ (4 * r + 1) * (L + 1) := by nlinarith
  have h4 := Nat.mul_le_mul_left n h3
  have e : (n * (4 * r + 8) + 2 * C.length + r + 4) * (L + 1) =
      (5 * n + 2 * C.length + r + 2) * (L + 1) + (n + 1) * (L + 1) + n * ((4 * r + 1) * (L + 1)) +
        (n + 1) * (L + 1) := by ring
  rw [e]
  omega
theorem bridgesRaw_cs : CS ΦKx
    (fun x : ℕ × ℕ × List (ℕ × ℕ) => HypRecov.K2.bridgesRaw x.1 x.2.1 x.2.2) encK encAcc := by
  have hb : ∀ x : ℕ × ℕ × List (ℕ × ℕ), (x.1 + 1) * (x.1.bits.length + 1) ≤ ΦKx x ∧
      ΦSt x.1 x.2.2.length ≤ ΦKx x := by
    intro x
    have hb : x.1.bits.length ≤ (5 * x.1 + x.2.1 + 2).bits.length := length_bits_le_of_le' (by omega)
    have e1 : (x.1 + 1) * (x.1.bits.length + 1) ≤ (x.1 + 1) * ((5 * x.1 + x.2.1 + 2).bits.length + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    have e2 : (x.1 + x.2.2.length + 1) * (x.1.bits.length + 1) ≤
        (x.1 + x.2.2.length + 1) * ((5 * x.1 + x.2.1 + 2).bits.length + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    have e3 : x.1 * 8 ≤ x.1 * (4 * x.2.1 + 8) := Nat.mul_le_mul_left _ (by omega)
    unfold ΦKx ΦK
    constructor
    · refine e1.trans (Nat.mul_le_mul_right _ ?_); omega
    · unfold ΦSt; refine e2.trans (Nat.mul_le_mul_right _ ?_); omega
  have hn : LS (fun x : ℕ × ℕ × List (ℕ × ℕ) => x.1) encK Turing.MultiTapeTM.encNat := LS.fst
  have hC : LS (fun x : ℕ × ℕ × List (ℕ × ℕ) => x.2.2) encK encC := LS.snd.comp LS.snd
  have hH : CS ΦKx (fun x : ℕ × ℕ × List (ℕ × ℕ) => HypRecov.K2.starL x.1 x.2.2) encK encH :=
    CS.comp starL_cs (CS.of_LS (hn.prod hC)) ⟨1, fun x => by have := (hb x).2; dsimp only; omega⟩
  have hpar : CS ΦKx (fun x : ℕ × ℕ × List (ℕ × ℕ) =>
      ((x.1, x.2.1, x.2.2, HypRecov.K2.starL x.1 x.2.2) : Ctx)) encK encCtx :=
    CS.prod (CS.of_LS hn) (CS.prod (CS.of_LS (LS.fst.comp LS.snd)) (CS.prod (CS.of_LS hC) hH))
  have hlist : CS ΦKx (fun x : ℕ × ℕ × List (ℕ × ℕ) => List.range x.1) encK encNL :=
    range_cs hn fun x => (hb x).1
  have hinit : CS ΦKx (fun _ : ℕ × ℕ × List (ℕ × ℕ) => ([] : List (List ℕ))) encK encAcc := CS.const []
  have P : ∀ x : ℕ × ℕ × List (ℕ × ℕ), ∀ i,
      (((List.range x.1).take i).foldl (outerStep (x.1, x.2.1, x.2.2, HypRecov.K2.starL x.1 x.2.2)) []).length
        ≤ x.1 ∧ GoodAcc x.1 x.2.1
        (((List.range x.1).take i).foldl (outerStep (x.1, x.2.1, x.2.2, HypRecov.K2.starL x.1 x.2.2)) []) := by
    intro x i
    refine HypRecov.IMPL.foldl_take_inv (fun acc => acc.length ≤ x.1 ∧ GoodAcc x.1 x.2.1 acc) _ _ []
      ⟨by simp, by simp [GoodAcc]⟩ (fun acc u hu hacc => ?_) i
    obtain ⟨A, e1, e2, e3⟩ := inner_shape (x.1, x.2.1, x.2.2, HypRecov.K2.starL x.1 x.2.2) u
      (List.range x.1) acc (fun v hv => List.mem_range.1 hv)
    have hR : Rof (x.1, x.2.1, x.2.2, HypRecov.K2.starL x.1 x.2.2) = x.2.1 := by simp [Rof]
    rw [hR] at e3
    unfold outerStep
    rw [e1]
    refine ⟨?_, ?_⟩
    · rcases e2 with rfl | e2
      · simpa using hacc.1
      · exact e2
    · intro U hU
      rcases List.mem_append.1 hU with hU | hU
      · exact e3 U hU
      · exact hacc.2 U hU
  have h := HypRecov.IMPL.PL.foldlWith (encA := Turing.MultiTapeTM.encNat) (encL := encNL) (step := outerStep)
    hpar hlist hinit outerStep_cs ⟨3, fun x i hi => ?_⟩ ⟨1, fun x i hi => ?_⟩
  · exact h.congr fun x => (bridgesRaw_eq x.1 x.2.1 x.2.2).symm
  · obtain ⟨h1, h2⟩ := P x i
    have h3 := length_encAcc_good _ _ _ h2
    have h5 := Nat.mul_le_mul_right (2 * (x.2.1 * (2 * x.1.bits.length + 1)) + 1) h1
    have h6 : x.1 * (2 * (x.2.1 * (2 * x.1.bits.length + 1)) + 1) ≤
        Φo (((x.1, x.2.1, x.2.2, HypRecov.K2.starL x.1 x.2.2), []), 0) := by
      unfold Φo
      have hR : Rof (x.1, x.2.1, x.2.2, HypRecov.K2.starL x.1 x.2.2) = x.2.1 := by simp [Rof]
      dsimp only
      rw [hR]; omega
    have h7 : x.1 * (2 * (x.2.1 * (2 * x.1.bits.length + 1)) + 1) ≤ ΦKx x := by
      rcases Nat.eq_zero_or_pos x.1 with h0 | hpos
      · rw [h0, Nat.zero_mul]; exact Nat.zero_le _
      · exact h6.trans (Φo_le x.1 x.2.1 0 x.2.2 [] hpos)
    omega
  · have hu : (List.range x.1)[i] < x.1 := by simpa using hi
    have := Φo_le x.1 x.2.1 _ x.2.2
      (((List.range x.1).take i).foldl (outerStep (x.1, x.2.1, x.2.2, HypRecov.K2.starL x.1 x.2.2)) [])
      hu
    have h' : Φo (((x.1, x.2.1, x.2.2, HypRecov.K2.starL x.1 x.2.2),
      ((List.range x.1).take i).foldl (outerStep (x.1, x.2.1, x.2.2, HypRecov.K2.starL x.1 x.2.2)) []),
      (List.range x.1)[i]) ≤ ΦKx x := this
    omega
theorem bridges_cs : CS ΦKx
    (fun x : ℕ × ℕ × List (ℕ × ℕ) => HypRecov.K2.bridges x.1 x.2.1 x.2.2) encK encAcc :=
  LS.compCS insertionSort_ls bridgesRaw_cs
theorem bridges_contract : ∃ c d, ComputableInO
    (fun x : ℕ × ℕ × List (ℕ × ℕ) => HypRecov.K2.bridges x.1 x.2.1 x.2.2) encK encAcc
    (fun x => c * (ΦKx x + (encK x).length + 1) ^ d)
    (fun x => c * (ΦKx x + (encK x).length + 1)) :=
  bridges_cs.contract
end HypRecov.IMPL.K2

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.ALG
open Turing.MultiTapeTM HypRecov.LS HypRecov.IMPL HypRecov.ALG
variable {Y : Type} {sz : Y → ℕ} {encY : Y ↪ List Bool}
theorem foldl_add_le {α : Type} (g : α → ℕ) (B : ℕ) (hg : ∀ a, g a ≤ B) :
    ∀ (l : List α) (c : ℕ), l.foldl (fun c a => c + g a) c ≤ c + l.length * B
  | [], c => by simp
  | a :: l, c => by
    rw [List.foldl_cons]
    have := foldl_add_le g B hg l (c + g a)
    have := hg a
    simp only [List.length_cons]
    nlinarith
abbrev ePr : ℕ × ℕ ↪ List Bool := encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat
section CS
variable {U : UFam} {par : Y → U.Par} {C : Y → CRd U.R}
  {nF kF : Y → ℕ} {D : Y → List (List ℕ)} {τ : Y → U.R}
structure ScanH (U : UFam) (sz : Y → ℕ) (encY : Y ↪ List Bool) (par : Y → U.Par) (C : Y → CRd U.R)
    (nF kF : Y → ℕ) (D : Y → List (List ℕ)) (τ : Y → U.R) : Prop where
  hC : CCert U sz encY par C
  hn : PL sz nF encY Turing.MultiTapeTM.encNat
  hk : PL sz kF encY Turing.MultiTapeTM.encNat
  hD : PL sz D encY eDL
  hτ : PL sz τ encY U.encR
  hΦn : ∀ y, (nF y + 1) * ((nF y).bits.length + 1) ≤ sz y
  hΦk : ∀ y, (kF y + 1) * ((kF y).bits.length + 1) ≤ sz y
theorem ScanH.comp (h : ScanH U sz encY par C nF kF D τ) {Y' : Type} {encY' : Y' ↪ List Bool}
    (g : Y' → Y) (hg : PL (fun y' => sz (g y')) g encY' encY) :
    ScanH U (fun y' => sz (g y')) encY' (fun y' => par (g y')) (fun y' => C (g y'))
      (fun y' => nF (g y')) (fun y' => kF (g y')) (fun y' => D (g y')) (fun y' => τ (g y')) where
  hC := h.hC.comp g hg
  hn := pull hg h.hn
  hk := pull hg h.hk
  hD := pull hg h.hD
  hτ := pull hg h.hτ
  hΦn y' := h.hΦn (g y')
  hΦk y' := h.hΦk (g y')
theorem ScanH.carB (h : ScanH U sz encY par C nF kF D τ) {u v : Y → ℕ} (hu : PL sz u encY Turing.MultiTapeTM.encNat)
    (hv : PL sz v encY Turing.MultiTapeTM.encNat) :
    PL sz (fun y => rCarB (U.ops (par y)) (C y) (kF y) (D y) (τ y) (u y) (v y)) encY encBool :=
  PL.carBW h.hC h.hk h.hD h.hτ hu hv h.hΦk
theorem PL.rCountW (h : ScanH U sz encY par C nF kF D τ) :
    PL sz (fun y => rCount (U.ops (par y)) (C y) (nF y) (kF y) (D y) (τ y)) encY Turing.MultiTapeTM.encNat := by
  let g1 : (Y × ℕ) × ℕ → Y := fun q => q.1.1
  have hg1 : PL (fun q : (Y × ℕ) × ℕ => sz q.1.1) g1 (encPair (encPair encY Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat) encY :=
    PL.fst' pl1
  have h1 := h.comp g1 hg1
  have hrow : PL (fun q : (Y × ℕ) × ℕ => sz q.1.1)
      (fun q => (List.range (nF q.1.1)).countP
        (fun v => rCarB (U.ops (par q.1.1)) (C q.1.1) (kF q.1.1) (D q.1.1) (τ q.1.1) q.2 v))
      (encPair (encPair encY Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat := by
    have h2 := h1.comp (Y' := ((Y × ℕ) × ℕ) × ℕ) (encY' := encPair (encPair (encPair encY Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat)
      Turing.MultiTapeTM.encNat) (fun q => q.1) pl1
    exact PL.countW (t := fun (q : (Y × ℕ) × ℕ) v =>
        rCarB (U.ops (par q.1.1)) (C q.1.1) (kF q.1.1) (D q.1.1) (τ q.1.1) q.2 v)
      (PL.range' h1.hn h1.hΦn) (h2.carB (PL.snd' pl1) pl2)
  refine PL.foldW (list := fun y => List.range (nF y)) (init := fun _ => 0)
    (step := fun y c u => c + (List.range (nF y)).countP
      (fun v => rCarB (U.ops (par y)) (C y) (kF y) (D y) (τ y) u v))
    (PL.range' h.hn h.hΦn) (PL.const 0) (PL.natAdd' (PL.snd' pl1) hrow) ⟨2, fun y i _ => ?_⟩
  have h3 := foldl_add_le (fun u => (List.range (nF y)).countP
      (fun v => rCarB (U.ops (par y)) (C y) (kF y) (D y) (τ y) u v)) (nF y)
    (fun u => by simpa using List.countP_le_length (l := List.range (nF y))) ((List.range (nF y)).take i) 0
  have h4 : ((List.range (nF y)).take i).length ≤ nF y := by simp
  have h5 : (((List.range (nF y)).take i).foldl (fun c u => c + (List.range (nF y)).countP
      (fun v => rCarB (U.ops (par y)) (C y) (kF y) (D y) (τ y) u v)) 0).bits.length ≤
      (nF y * nF y).bits.length := FLOW.length_bits_le_of_le' (by nlinarith)
  have h6 := FLOW.length_bits_mul_le (nF y) (nF y)
  have h7 := h.hΦn y
  have h8 : (nF y).bits.length ≤ sz y := by nlinarith
  rw [encNat_apply]
  omega
theorem carRow_inv {R : Type} (O : FOps R) (c : CRd R) (k : ℕ) (Dl : List (List ℕ)) (t0 : R)
    (m n u : ℕ) (acc0 : List (ℕ × ℕ)) (l : List ℕ) (hl : ∀ v ∈ l, v < n) :
    ∃ t, l.foldl (fun acc v => if rCarB O c k Dl t0 u v && decide (acc.length < m) then
        acc ++ [(u, v)] else acc) acc0 = acc0 ++ t ∧ t.length ≤ m ∧ (∀ p ∈ t, p.1 < n ∧ p.2 < n) ∧
      (acc0 ++ t).length ≤ max acc0.length m := by
  have := foldl_inv (fun acc : List (ℕ × ℕ) => ∃ t, acc = acc0 ++ t ∧ t.length ≤ m ∧
      (∀ p ∈ t, p.1 < n ∧ p.2 < n) ∧ (acc0 ++ t).length ≤ max acc0.length m)
    (fun acc v => if rCarB O c k Dl t0 u v && decide (acc.length < m) then acc ++ [(u, v)] else acc)
    l acc0 ⟨[], by simp⟩ (fun acc v hv hacc => by
      obtain ⟨t, rfl, h1, h2, h3⟩ := hacc
      split_ifs with hc
      · simp only [rCarB, Bool.and_eq_true, decide_eq_true_eq] at hc
        refine ⟨t ++ [(u, v)], by simp, ?_, ?_, ?_⟩
        · simp only [List.length_append, List.length_singleton]
          simp only [List.length_append] at hc; omega
        · intro p hp
          rcases List.mem_append.1 hp with hp | hp
          · exact h2 p hp
          · rw [List.mem_singleton] at hp; subst hp
            have := hl v hv; exact ⟨by omega, this⟩
        · simp only [List.length_append, List.length_singleton]
          simp only [List.length_append] at hc; omega
      · exact ⟨t, rfl, h1, h2, h3⟩)
  exact this
theorem len_ePrs {l : List (ℕ × ℕ)} {n : ℕ} (h : ∀ p ∈ l, p.1 < n ∧ p.2 < n) :
    (encList ePr l).length ≤ l.length * (6 * n.bits.length + 3) := by
  have := length_encList_le ePr l (b := 3 * n.bits.length + 1) (fun p hp => by
    rw [length_encPair, encNat_apply, encNat_apply]
    have h1 := FLOW.length_bits_le_of_le' (h p hp).1.le
    have h2 := FLOW.length_bits_le_of_le' (h p hp).2.le
    omega)
  calc _ ≤ l.length * (2 * (3 * n.bits.length + 1) + 1) := this
    _ = l.length * (6 * n.bits.length + 3) := by ring
theorem PL.rCarTakeW (h : ScanH U sz encY par C nF kF D τ) {m : Y → ℕ} (hm : PL sz m encY Turing.MultiTapeTM.encNat)
    (hΦm : ∀ y, (m y + 1) * ((nF y).bits.length + 1) ≤ sz y) :
    PL sz (fun y => rCarTake (U.ops (par y)) (C y) (nF y) (kF y) (D y) (τ y) (m y)) encY (encList ePr) := by
  let Y1 := (Y × List (ℕ × ℕ)) × ℕ
  have hg1 : PL (fun q : Y1 => sz q.1.1) (fun q => q.1.1) (encPair (encPair encY (encList ePr)) Turing.MultiTapeTM.encNat)
      encY := PL.fst' pl1
  have h1 := h.comp (fun q : Y1 => q.1.1) hg1
  let Y2 := (Y1 × List (ℕ × ℕ)) × ℕ
  have hg2 : PL (fun q : Y2 => sz q.1.1.1.1) (fun q => q.1.1) (encPair (encPair
      (encPair (encPair encY (encList ePr)) Turing.MultiTapeTM.encNat) (encList ePr)) Turing.MultiTapeTM.encNat)
      (encPair (encPair encY (encList ePr)) Turing.MultiTapeTM.encNat) := PL.fst' pl1
  have h2 := h1.comp (fun q : Y2 => q.1.1) hg2
  have hm2 : PL (fun q : Y2 => sz q.1.1.1.1) (fun q => m q.1.1.1.1)
      (encPair (encPair (encPair (encPair encY (encList ePr)) Turing.MultiTapeTM.encNat) (encList ePr)) Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat :=
    pull (PL.fst' (PL.fst' (PL.fst' pl1))) hm
  have hinner : PL (fun q : Y2 => sz q.1.1.1.1)
      (fun q => if rCarB (U.ops (par q.1.1.1.1)) (C q.1.1.1.1) (kF q.1.1.1.1) (D q.1.1.1.1) (τ q.1.1.1.1)
          q.1.1.2 q.2 && decide (q.1.2.length < m q.1.1.1.1) then q.1.2 ++ [(q.1.1.2, q.2)] else q.1.2)
      (encPair (encPair (encPair (encPair encY (encList ePr)) Turing.MultiTapeTM.encNat) (encList ePr)) Turing.MultiTapeTM.encNat)
      (encList ePr) :=
    PL.ite (PL.and' (h2.carB (PL.snd' (PL.fst' pl1)) pl2) (PL.natLt' (PL.length' (PL.snd' pl1)) hm2))
      (PL.snoc' (PL.snd' pl1) ((PL.snd' (PL.fst' pl1)).prod pl2)) (PL.snd' pl1)
  have hrow : PL (fun q : Y1 => sz q.1.1)
      (fun q => rCarRow (U.ops (par q.1.1)) (C q.1.1) (kF q.1.1) (D q.1.1) (τ q.1.1) (m q.1.1) (nF q.1.1)
        q.2 q.1.2) (encPair (encPair encY (encList ePr)) Turing.MultiTapeTM.encNat) (encList ePr) := by
    refine PL.foldW (list := fun q : Y1 => List.range (nF q.1.1)) (init := fun q => q.1.2)
      (step := fun q acc v => if rCarB (U.ops (par q.1.1)) (C q.1.1) (kF q.1.1) (D q.1.1) (τ q.1.1)
          q.2 v && decide (acc.length < m q.1.1) then acc ++ [(q.2, v)] else acc)
      (PL.range' h1.hn h1.hΦn) (PL.snd' pl1) hinner ⟨7, fun q i _ => ?_⟩
    obtain ⟨t, ht, h3, h4, -⟩ := carRow_inv (U.ops (par q.1.1)) (C q.1.1) (kF q.1.1) (D q.1.1) (τ q.1.1)
      (m q.1.1) (nF q.1.1) q.2 q.1.2 ((List.range (nF q.1.1)).take i)
      (fun v hv => by simpa using List.mem_of_mem_take hv)
    rw [ht, encList_append, List.length_append]
    have h5 := len_ePrs h4
    have h6 : t.length * (6 * (nF q.1.1).bits.length + 3) ≤ 6 * ((m q.1.1 + 1) * ((nF q.1.1).bits.length + 1)) := by
      nlinarith
    have h7 := hΦm q.1.1
    have h8 : (encList ePr q.1.2).length ≤ (encPair (encPair encY (encList ePr)) Turing.MultiTapeTM.encNat q).length := by
      rw [length_encPair, length_encPair]; omega
    omega
  refine PL.foldW (list := fun y => List.range (nF y)) (init := fun _ => [])
    (step := fun y acc u => rCarRow (U.ops (par y)) (C y) (kF y) (D y) (τ y) (m y) (nF y) u acc)
    (PL.range' h.hn h.hΦn) (PL.const []) hrow ⟨6, fun y i _ => ?_⟩
  have hinv := foldl_inv (fun acc : List (ℕ × ℕ) => acc.length ≤ m y ∧ ∀ p ∈ acc, p.1 < nF y ∧ p.2 < nF y)
    (fun acc u => rCarRow (U.ops (par y)) (C y) (kF y) (D y) (τ y) (m y) (nF y) u acc)
    ((List.range (nF y)).take i) [] ⟨by simp, by simp⟩ (fun acc u _ hacc => by
      obtain ⟨t, ht, h3, h4, h5⟩ := carRow_inv (U.ops (par y)) (C y) (kF y) (D y) (τ y)
        (m y) (nF y) u acc (List.range (nF y)) (fun v hv => by simpa using hv)
      unfold rCarRow
      rw [ht]
      refine ⟨by have := hacc.1; omega, fun p hp => ?_⟩
      rcases List.mem_append.1 hp with hp | hp
      · exact hacc.2 p hp
      · exact h4 p hp)
  have h5 := len_ePrs hinv.2
  have h6 : (((List.range (nF y)).take i).foldl (fun acc u => rCarRow (U.ops (par y)) (C y) (kF y) (D y)
      (τ y) (m y) (nF y) u acc) []).length * (6 * (nF y).bits.length + 3) ≤
      6 * ((m y + 1) * ((nF y).bits.length + 1)) := by
    have := hinv.1; nlinarith
  have h7 := hΦm y
  omega
theorem PL.rKnownW (h : ScanH U sz encY par C nF kF D τ) :
    PL sz (fun y => rKnown (U.ops (par y)) (C y) (nF y) (kF y) (D y) (τ y)) encY eNL := by
  have h1 := h.comp (Y' := Y × ℕ) (encY' := encPair encY Turing.MultiTapeTM.encNat) (fun q => q.1) pl1
  have h2 := h1.comp (Y' := (Y × ℕ) × ℕ) (encY' := encPair (encPair encY Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat)
    (fun q => q.1) pl1
  have ht : PL (fun q : (Y × ℕ) × ℕ => sz q.1.1)
      (fun q => rCarB (U.ops (par q.1.1)) (C q.1.1) (kF q.1.1) (D q.1.1) (τ q.1.1) q.1.2 q.2 ||
        rCarB (U.ops (par q.1.1)) (C q.1.1) (kF q.1.1) (D q.1.1) (τ q.1.1) q.2 q.1.2)
      (encPair (encPair encY Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat) encBool :=
    PL.or' (h2.carB (PL.snd' pl1) pl2) (h2.carB pl2 (PL.snd' pl1))
  have hin : PL (fun q : Y × ℕ => sz q.1)
      (fun q => (List.range (nF q.1)).any (fun v =>
        rCarB (U.ops (par q.1)) (C q.1) (kF q.1) (D q.1) (τ q.1) q.2 v ||
        rCarB (U.ops (par q.1)) (C q.1) (kF q.1) (D q.1) (τ q.1) v q.2))
      (encPair encY Turing.MultiTapeTM.encNat) encBool :=
    PL.anyW (t := fun (q : Y × ℕ) v => rCarB (U.ops (par q.1)) (C q.1) (kF q.1) (D q.1) (τ q.1) q.2 v ||
        rCarB (U.ops (par q.1)) (C q.1) (kF q.1) (D q.1) (τ q.1) v q.2) (PL.range' h1.hn h1.hΦn) ht
  exact PL.filterW (t := fun y w => (List.range (nF y)).any (fun v =>
      rCarB (U.ops (par y)) (C y) (kF y) (D y) (τ y) w v ||
      rCarB (U.ops (par y)) (C y) (kF y) (D y) (τ y) v w)) (PL.range' h.hn h.hΦn) hin
theorem rG0_eq (C : CRd U.R) (Dl : List (List ℕ)) (p w : ℕ) :
    rG0 C Dl p w = (!decide (p = w) && (decide (lab C.P0 p = lab C.P0 w) || decide (1 ≤ C.cnt Dl p w))) := by
  simp only [rG0, decide_not]
theorem PL.rEnvW (h : ScanH U sz encY par C nF kF D τ) {Pτ : Y → List ℕ} (hP : PL sz Pτ encY eNL) :
    PL sz (fun y => rEnv (U.ops (par y)) (C y) (nF y) (kF y) (D y) (τ y) (Pτ y)) encY eNL := by
  have h1 := h.comp (Y' := Y × ℕ) (encY' := encPair encY Turing.MultiTapeTM.encNat) (fun q => q.1) pl1
  have h2 := h1.comp (Y' := (Y × ℕ) × ℕ) (encY' := encPair (encPair encY Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat)
    (fun q => q.1) pl1
  have hg0 : PL (fun q : (Y × ℕ) × ℕ => sz q.1.1)
      (fun q => decide (q.2 = q.1.2) || rG0 (C q.1.1) (D q.1.1) q.2 q.1.2)
      (encPair (encPair encY Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat) encBool := by
    have hc := PL.cntW h2.hC h2.hD pl2 (PL.snd' pl1)
    have hl : PL (fun q : (Y × ℕ) × ℕ => sz q.1.1)
        (fun q => decide (q.2 = q.1.2) || (!decide (q.2 = q.1.2) &&
          (decide (lab (C q.1.1).P0 q.2 = lab (C q.1.1).P0 q.1.2) || decide (1 ≤ (C q.1.1).cnt (D q.1.1) q.2 q.1.2))))
        (encPair (encPair encY Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat) encBool :=
      PL.or' (PL.natEq' pl2 (PL.snd' pl1)) (PL.and' (PL.not' (PL.natEq' pl2 (PL.snd' pl1)))
        (PL.or' (PL.natEq' (PL.lab' h2.hC.P0 pl2) (PL.lab' h2.hC.P0 (PL.snd' pl1)))
          (PL.natLe' (PL.const 1) hc)))
    exact hl.congr fun q => by rw [rG0_eq]
  have hav : PL (fun q : (Y × ℕ) × ℕ => sz q.1.1)
      (fun q => rAvail (C q.1.1) (kF q.1.1) (D q.1.1) q.2 q.1.2 &&
        !rHasTag (U.ops (par q.1.1)) (C q.1.1) (D q.1.1) q.2 q.1.2 (τ q.1.1))
      (encPair (encPair encY Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat) encBool :=
    PL.and' (PL.availW h2.hC h2.hk h2.hD pl2 (PL.snd' pl1) h2.hΦk)
      (PL.not' (PL.hasTagW h2.hC h2.hD pl2 (PL.snd' pl1) h2.hτ))
  have hP1 : PL (fun q : Y × ℕ => sz q.1) (fun q => Pτ q.1) (encPair encY Turing.MultiTapeTM.encNat) eNL := pull pl1 hP
  have ht : PL (fun q : Y × ℕ => sz q.1)
      (fun q => (Pτ q.1).all (fun p => decide (p = q.2) || rG0 (C q.1) (D q.1) p q.2) &&
        !((Pτ q.1).any (fun p => rAvail (C q.1) (kF q.1) (D q.1) p q.2 &&
          !rHasTag (U.ops (par q.1)) (C q.1) (D q.1) p q.2 (τ q.1))))
      (encPair encY Turing.MultiTapeTM.encNat) encBool :=
    PL.and' (PL.allW (t := fun (q : Y × ℕ) p => decide (p = q.2) || rG0 (C q.1) (D q.1) p q.2) hP1 hg0)
      (PL.not' (PL.anyW (t := fun (q : Y × ℕ) p => rAvail (C q.1) (kF q.1) (D q.1) p q.2 &&
          !rHasTag (U.ops (par q.1)) (C q.1) (D q.1) p q.2 (τ q.1)) hP1 hav))
  exact PL.filterW (t := fun y w => (Pτ y).all (fun p => decide (p = w) || rG0 (C y) (D y) p w) &&
      !((Pτ y).any (fun p => rAvail (C y) (kF y) (D y) p w &&
        !rHasTag (U.ops (par y)) (C y) (D y) p w (τ y)))) (PL.range' h.hn h.hΦn) ht
end CS
end HypRecov.IMPL.ALG

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.ALG
open Turing.MultiTapeTM HypRecov.LS HypRecov.IMPL HypRecov.ALG
variable {Y A B : Type} {sz : Y → ℕ} {encY : Y ↪ List Bool}
theorem foldl_append_eq_flatMap (g : A → List B) : ∀ (l : List A) (acc : List B),
    l.foldl (fun acc a => acc ++ g a) acc = acc ++ l.flatMap g
  | [], acc => by simp
  | a :: l, acc => by rw [List.foldl_cons, foldl_append_eq_flatMap g l]; simp
theorem PL.flatMapW {encA : A ↪ List Bool} {encB : B ↪ List Bool} {list : Y → List A}
    {g : Y → A → List B} (hlist : PL sz list encY (encList encA))
    (hg : PL (fun q : Y × A => sz q.1) (fun q => g q.1 q.2) (encPair encY encA) (encList encB))
    (hout : ∃ c, ∀ y, (encList encB ((list y).flatMap (g y))).length ≤ c * (sz y + (encY y).length + 1)) :
    PL sz (fun y => (list y).flatMap (g y)) encY (encList encB) := by
  obtain ⟨c, hc⟩ := hout
  have h := PL.foldW (list := list) (init := fun _ => []) (step := fun y acc a => acc ++ g y a)
    hlist (PL.const []) (PL.append' (PL.snd' pl1) (lift_t hg)) ⟨c, fun y i _ => by
      rw [foldl_append_eq_flatMap, List.nil_append]
      have h1 : ((list y).take i).flatMap (g y) <+: (list y).flatMap (g y) := by
        conv_rhs => rw [← List.take_append_drop i (list y)]
        rw [List.flatMap_append]
        exact List.prefix_append _ _
      exact (length_encList_sublist encB h1.sublist).trans (hc y)⟩
  exact h.congr fun y => by rw [foldl_append_eq_flatMap, List.nil_append]
abbrev eP2 (U : UFam) : U.R × U.R ↪ List Bool := encPair U.encR U.encR
section F
variable {U : UFam} {par : Y → U.Par} {C : Y → CRd U.R} {nF kF : Y → ℕ} {D : Y → List (List ℕ)}
  {τ : Y → U.R}
theorem PL.rRecW (hC : CCert U sz encY par C) {D : Y → List (List ℕ)} {τ : Y → U.R}
    {f : Y → ℕ × ℕ} (hD : PL sz D encY eDL) (hτ : PL sz τ encY U.encR) (hf : PL sz f encY ePr) :
    PL sz (fun y => rRec (U.ops (par y)) (C y) (D y) (τ y) (f y)) encY (encOption (eT U)) := by
  have ht : PL (fun q : Y × (U.R × U.R × U.R) => sz q.1)
      (fun q => (U.ops (par q.1)).eqb q.2.1 (τ q.1)) (encPair encY (eT U)) encBool :=
    UFam.eqbC (pull pl1 hC.hpar) (PL.fst' pl2) (pull pl1 hτ) (fun q => hC.hw q.1)
  exact PL.findW (t := fun y x => (U.ops (par y)).eqb x.1 (τ y))
    (PL.linkW hC hD (PL.fst' hf) (PL.snd' hf)) ht
theorem rPairPts_eqC {R : Type} (O : FOps R) (c : CRd R) (Dl : List (List ℕ)) (t : R) (f : ℕ × ℕ)
    (d : R × R × R) : rPairPts O c Dl t f = if (rRec O c Dl t f).isSome then
      [(c.pt f.1 f.2 0, ((rRec O c Dl t f).getD d).2.1), (c.pt f.1 f.2 1, ((rRec O c Dl t f).getD d).2.2)]
      else [] := by
  unfold rPairPts
  cases rRec O c Dl t f <;> rfl
theorem PL.rPairPtsW (hC : CCert U sz encY par C) {D : Y → List (List ℕ)} {τ : Y → U.R}
    {f : Y → ℕ × ℕ} (hD : PL sz D encY eDL) (hτ : PL sz τ encY U.encR) (hf : PL sz f encY ePr) :
    PL sz (fun y => rPairPts (U.ops (par y)) (C y) (D y) (τ y) (f y)) encY (encList (eP2 U)) := by
  have ho := PL.rRecW hC hD hτ hf
  have hrec : PL sz (fun y => (rRec (U.ops (par y)) (C y) (D y) (τ y) (f y)).getD (U.r0, U.r0, U.r0))
      encY (eT U) := PL.getD' _ ho
  have hpt : ∀ l : ℕ, PL sz (fun y => (C y).pt (f y).1 (f y).2 l) encY U.encR := fun l =>
    PL.comp_le (sz' := fun q : Y × ℕ × ℕ × ℕ => sz q.1)
      (f := fun q : Y × ℕ × ℕ × ℕ => (C q.1).pt q.2.1 q.2.2.1 q.2.2.2) hC.pt
      (g := fun y => (y, (f y).1, (f y).2, l))
      (PL.id.prod ((PL.fst' hf).prod ((PL.snd' hf).prod (PL.const l)))) (fun _ => le_rfl)
  have h : PL sz (fun y => if (rRec (U.ops (par y)) (C y) (D y) (τ y) (f y)).isSome then
      [((C y).pt (f y).1 (f y).2 0, ((rRec (U.ops (par y)) (C y) (D y) (τ y) (f y)).getD (U.r0, U.r0, U.r0)).2.1),
       ((C y).pt (f y).1 (f y).2 1, ((rRec (U.ops (par y)) (C y) (D y) (τ y) (f y)).getD (U.r0, U.r0, U.r0)).2.2)]
      else []) encY (encList (eP2 U)) :=
    PL.ite (PL.isSome' ho) (PL.cons' ((hpt 0).prod (PL.fst' (PL.snd' hrec)))
      (PL.cons' ((hpt 1).prod (PL.snd' (PL.snd' hrec))) (PL.const []))) (PL.const [])
  exact h.congr fun y => (rPairPts_eqC (U.ops (par y)) (C y) (D y) (τ y) (f y) (U.r0, U.r0, U.r0)).symm
theorem rPairPts_valid {R : Type} (O : FOps R) (c : CRd R) (Dl : List (List ℕ)) (t : R) (f : ℕ × ℕ)
    (V : R → Prop) (hl : ∀ D u v x, x ∈ c.link D u v → V x.1 ∧ V x.2.1 ∧ V x.2.2)
    (hp : ∀ u v l, V (c.pt u v l)) :
    (rPairPts O c Dl t f).length ≤ 2 ∧ ∀ p ∈ rPairPts O c Dl t f, V p.1 ∧ V p.2 := by
  unfold rPairPts
  rcases h : rRec O c Dl t f with _ | x
  · simp
  · have hx : x ∈ c.link Dl (min f.1 f.2) (max f.1 f.2) := List.mem_of_find?_eq_some h
    have := hl _ _ _ x hx
    refine ⟨by simp, ?_⟩
    simp only [Option.isSome_some, if_true, Option.getD_some, List.mem_cons, List.not_mem_nil,
      or_false]
    rintro p (rfl | rfl)
    · exact ⟨hp _ _ _, this.2.1⟩
    · exact ⟨hp _ _ _, this.2.2⟩
theorem rPts_valid {R : Type} (O : FOps R) (c : CRd R) (Dl : List (List ℕ)) (t : R) (cs : List (ℕ × ℕ))
    (V : R → Prop) (hl : ∀ D u v x, x ∈ c.link D u v → V x.1 ∧ V x.2.1 ∧ V x.2.2)
    (hp : ∀ u v l, V (c.pt u v l)) :
    (rPts O c Dl t cs).length ≤ 2 * cs.length ∧ ∀ p ∈ rPts O c Dl t cs, V p.1 ∧ V p.2 := by
  unfold rPts
  induction cs with
  | nil => simp
  | cons f cs ih =>
    obtain ⟨h1, h2⟩ := rPairPts_valid O c Dl t f V hl hp
    rw [List.flatMap_cons, List.length_append]
    refine ⟨by simp only [List.length_cons]; omega, fun p hp' => ?_⟩
    rcases List.mem_append.1 hp' with hp' | hp'
    · exact h2 p hp'
    · exact ih.2 p hp'
theorem len_pts_le {U : UFam} {p : U.Par} {l : List (U.R × U.R)} (hv : ∀ x ∈ l, U.valid p x.1 ∧ U.valid p x.2) :
    (encList (eP2 U) l).length ≤ l.length * (6 * U.w p + 3) := by
  have := length_encList_le (eP2 U) l (b := 3 * U.w p + 1) (fun x hx => by
    rw [length_encPair]
    have := U.len_valid p _ (hv x hx).1
    have := U.len_valid p _ (hv x hx).2
    omega)
  calc _ ≤ l.length * (2 * (3 * U.w p + 1) + 1) := this
    _ = l.length * (6 * U.w p + 3) := by ring
theorem PL.rPtsTW (h : ScanH U sz encY par C nF kF D τ) {rF : Y → ℕ} (hr : PL sz rF encY Turing.MultiTapeTM.encNat)
    (hΦr : ∀ y, (rF y + 1) * ((nF y).bits.length + 1) ≤ sz y)
    (hΦw : ∀ y, U.w (par y) * ((rF y + 2) * (rF y + 2)) ≤ sz y) :
    PL sz (fun y => rPtsT (U.ops (par y)) (C y) (nF y) (rF y) (kF y) (D y) (τ y)) encY (encList (eP2 U)) := by
  have hct := PL.rCarTakeW h hr hΦr
  have h1 := h.comp (Y' := Y × (ℕ × ℕ)) (encY' := encPair encY ePr) (fun q => q.1) pl1
  have hg : PL (fun q : Y × (ℕ × ℕ) => sz q.1)
      (fun q => rPairPts (U.ops (par q.1)) (C q.1) (D q.1) (τ q.1) q.2) (encPair encY ePr)
      (encList (eP2 U)) := PL.rPairPtsW h1.hC h1.hD h1.hτ pl2
  refine PL.flatMapW (g := fun y f => rPairPts (U.ops (par y)) (C y) (D y) (τ y) f) hct hg
    ⟨18, fun y => ?_⟩
  obtain ⟨h2, h3⟩ := rPts_valid (U.ops (par y)) (C y) (D y) (τ y)
    (rCarTake (U.ops (par y)) (C y) (nF y) (kF y) (D y) (τ y) (rF y)) (U.valid (par y))
    (h.hC.vlink y) (h.hC.vpt y)
  have h4 := len_pts_le h3
  have h5 : (rCarTake (U.ops (par y)) (C y) (nF y) (kF y) (D y) (τ y) (rF y)).length ≤ rF y := by
    unfold rCarTake
    exact (foldl_inv (fun acc : List (ℕ × ℕ) => acc.length ≤ rF y) _ _ [] (by simp)
      (fun acc u _ hacc => by
        obtain ⟨t, ht, -, -, h6⟩ := carRow_inv (U.ops (par y)) (C y) (kF y) (D y) (τ y) (rF y) (nF y)
          u acc (List.range (nF y)) (fun v hv => by simpa using hv)
        unfold rCarRow; rw [ht]; omega))
  have h6 := hΦw y
  have h7 := U.w_pos (par y)
  show (encList (eP2 U) (rPts (U.ops (par y)) (C y) (D y) (τ y)
    (rCarTake (U.ops (par y)) (C y) (nF y) (kF y) (D y) (τ y) (rF y)))).length ≤ _
  have h8 : (rPts (U.ops (par y)) (C y) (D y) (τ y)
      (rCarTake (U.ops (par y)) (C y) (nF y) (kF y) (D y) (τ y) (rF y))).length * (6 * U.w (par y) + 3)
      ≤ (2 * rF y) * (6 * U.w (par y) + 3) := Nat.mul_le_mul_right _ (by omega)
  have h9 : (2 * rF y) * (6 * U.w (par y) + 3) ≤ 18 * (U.w (par y) * ((rF y + 2) * (rF y + 2))) := by
    nlinarith
  omega
theorem PL.rCauchyNW (hC : CCert U sz encY par C) {a : Y → U.R} {S : Y → List ℕ}
    (ha : PL sz a encY U.encR) (hS : PL sz S encY eNL) :
    PL sz (fun y => rCauchy (U.ops (par y)) (C y) ((U.ops (par y)).norm (a y)) (S y)) encY U.encR := by
  have hp : PL (fun q : (Y × U.R) × ℕ => sz q.1.1) (fun q => par q.1.1)
      (encPair (encPair encY U.encR) Turing.MultiTapeTM.encNat) U.encPar := pull (PL.fst' pl1) hC.hpar
  have hw : ∀ q : (Y × U.R) × ℕ, U.w (par q.1.1) ≤ sz q.1.1 := fun q => hC.hw q.1.1
  have hna : PL (fun q : (Y × U.R) × ℕ => sz q.1.1) (fun q => (U.ops (par q.1.1)).norm (a q.1.1))
      (encPair (encPair encY U.encR) Turing.MultiTapeTM.encNat) U.encR :=
    UFam.normC hp (pull (PL.fst' pl1) ha) hw
  have hpole : PL (fun q : (Y × U.R) × ℕ => sz q.1.1) (fun q => (C q.1.1).pole q.2)
      (encPair (encPair encY U.encR) Turing.MultiTapeTM.encNat) U.encR :=
    PL.comp_le (sz' := fun q : Y × ℕ => sz q.1) (f := fun q : Y × ℕ => (C q.1).pole q.2) hC.pole
      (g := fun q : (Y × U.R) × ℕ => (q.1.1, q.2)) ((PL.fst' pl1).prod pl2) (fun _ => le_rfl)
  have hstep : PL (fun q : (Y × U.R) × ℕ => sz q.1.1)
      (fun q => (U.ops (par q.1.1)).add q.1.2 ((U.ops (par q.1.1)).inv
        ((U.ops (par q.1.1)).sub ((U.ops (par q.1.1)).norm (a q.1.1)) ((C q.1.1).pole q.2))))
      (encPair (encPair encY U.encR) Turing.MultiTapeTM.encNat) U.encR :=
    UFam.addC hp (PL.snd' pl1) (UFam.invC hp (UFam.subC hp hna hpole hw) hw) hw
  refine PL.foldW (list := S) (init := fun y => (U.ops (par y)).zero)
    (step := fun y acc w => (U.ops (par y)).add acc ((U.ops (par y)).inv
      ((U.ops (par y)).sub ((U.ops (par y)).norm (a y)) ((C y).pole w))))
    hS (UFam.zeroC hC.hpar hC.hw) hstep ⟨1, fun y i _ => ?_⟩
  have hv := foldl_inv (U.valid (par y)) (fun acc w => (U.ops (par y)).add acc ((U.ops (par y)).inv
      ((U.ops (par y)).sub ((U.ops (par y)).norm (a y)) ((C y).pole w)))) ((S y).take i) _
    (U.closed _).zero (fun s w _ hs => (U.closed _).add _ _ hs ((U.closed _).inv _
      ((U.closed _).sub _ _ ((U.closed _).norm _) (hC.vpole y w))))
  have := U.len_valid _ _ hv
  have := hC.hw y
  omega
end F
end HypRecov.IMPL.ALG

end



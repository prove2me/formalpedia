-- Prove2me | Definitions.hex_db.hex_3e.Def_ProperEqExtensive_P54A
-- name    : ProperEqExtensive_P54A
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-18T11:08:52.985364+00:00
-- url     : https://prove2.me/theorems/db3efa9f-7f3f-5086-ab11-f3b86c72f1e6
-- title:
--   Lemma 5.4 circuit: flat builder library (chunk A)
-- statement:
--   Library chunk A for the polynomial-time construction of the circuit of Lemma 5.4.
--
--   It contains the following parts:
--
--   1. The *flat* (offset-based) description of the gate-list builder of the PPAD circuit and of the Lemma 5.4 circuit. Every building stage is shown to append an explicit list of gates, encoded as tuples $(\mathrm{tag}, q, a, b)$, whose indices are closed-form offsets.
--   2. The data record extracted from an extensive-form game $\Gamma$.
--   3. The proof that the flat gate list and output indices coincide with those of $\mathrm{genW}(\Gamma, pl)$ for both utility branches $pl$.
--
--   This chunk is a supporting library: it introduces no new mathematical objects beyond these helper encodings and lemmas.
--
--   **Formalization Note** This is a concatenation of the workspace modules `CP_g`…`CP_f` and `P54_s`, `P54_p`, `P54_e`. It is published as one compilation unit so that later chunks can import it.
-- source:
--   Lemma 5.4 of the source paper (circuit construction); supporting formalization library

import Mathlib
import Definitions.hex_ff.hex_2d.Def_ProperEqExtensive_PPADRed_Circ
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq
import Definitions.hex_83.hex_39.Def_BuhaiPapers_Background_PolyTime_Rat
import Definitions.hex_df.hex_a1.Def_ProperEqExtensive_L54G

section
namespace ProperEqExtensive.PPADRed.CP
open ProperEqExtensive ProperEqExtensive.PPADRed

theorem emit_eq (g : Gate) (gs : List Gate) : emit g gs = (gs.length, gs ++ [g]) := rfl

def linG (base : ℕ) : List (ℚ × ℕ) → ℕ → List Gate
  | [], _ => []
  | t :: ts, n => [.const t.1, .mul n t.2, .add base (n + 1)] ++ linG (n + 2) ts (n + 3)

def linR (base : ℕ) : List (ℚ × ℕ) → ℕ → ℕ
  | [], _ => base
  | _ :: ts, n => linR (n + 2) ts (n + 3)

theorem lin_eq (ts : List (ℚ × ℕ)) : ∀ (base : ℕ) (gs : List Gate),
    lin base ts gs = (linR base ts gs.length, gs ++ linG base ts gs.length) := by
  induction ts with
  | nil => intro base gs; simp [lin, linR, linG]
  | cons t ts ih =>
    intro base gs
    simp only [lin, mulc, emit, linR, linG]
    rw [ih]
    simp only [List.length_append, List.length_cons, List.length_nil, List.append_assoc,
      List.cons_append, List.nil_append]

theorem linG_len (ts : List (ℚ × ℕ)) : ∀ base n, (linG base ts n).length = 3 * ts.length := by
  induction ts with
  | nil => intro base n; simp [linG]
  | cons t ts ih => intro base n; simp only [linG, List.length_append, ih]; simp; ring

def fmaxG (acc : ℕ) : List ℕ → ℕ → List Gate
  | [], _ => []
  | s :: ss, n => [.max acc s] ++ fmaxG n ss (n + 1)

def fmaxR (acc : ℕ) : List ℕ → ℕ → ℕ
  | [], _ => acc
  | _ :: ss, n => fmaxR n ss (n + 1)

theorem fmax_eq (ss : List ℕ) : ∀ (acc : ℕ) (gs : List Gate),
    fmax acc ss gs = (fmaxR acc ss gs.length, gs ++ fmaxG acc ss gs.length) := by
  induction ss with
  | nil => intro acc gs; simp [fmax, fmaxR, fmaxG]
  | cons s ss ih =>
    intro acc gs
    simp only [fmax, emit, fmaxR, fmaxG]
    rw [ih]
    simp only [List.length_append, List.length_cons, List.length_nil, List.append_assoc,
      List.cons_append, List.nil_append]

theorem fmaxG_len (ss : List ℕ) : ∀ acc n, (fmaxG acc ss n).length = ss.length := by
  induction ss with
  | nil => intro acc n; simp [fmaxG]
  | cons s ss ih => intro acc n; simp only [fmaxG, List.length_append, ih]; simp; ring

abbrev G := ℕ × ℚ × ℕ × ℕ

def tg (g : G) : Gate :=
  match g.1 with
  | 0 => .input g.2.2.1
  | 1 => .const g.2.1
  | 2 => .add g.2.2.1 g.2.2.2
  | 3 => .sub g.2.2.1 g.2.2.2
  | 4 => .mul g.2.2.1 g.2.2.2
  | 5 => .max g.2.2.1 g.2.2.2
  | _ => .min g.2.2.1 g.2.2.2

def gIn (k : ℕ) : G := (0, 0, k, 0)
def gC (q : ℚ) : G := (1, q, 0, 0)
def gAdd (a b : ℕ) : G := (2, 0, a, b)
def gSub (a b : ℕ) : G := (3, 0, a, b)
def gMul (a b : ℕ) : G := (4, 0, a, b)
def gMax (a b : ℕ) : G := (5, 0, a, b)
def gMin (a b : ℕ) : G := (6, 0, a, b)

@[simp] theorem tg_gIn (k : ℕ) : tg (gIn k) = .input k := rfl
@[simp] theorem tg_gC (q : ℚ) : tg (gC q) = .const q := rfl
@[simp] theorem tg_gAdd (a b : ℕ) : tg (gAdd a b) = .add a b := rfl
@[simp] theorem tg_gSub (a b : ℕ) : tg (gSub a b) = .sub a b := rfl
@[simp] theorem tg_gMul (a b : ℕ) : tg (gMul a b) = .mul a b := rfl
@[simp] theorem tg_gMax (a b : ℕ) : tg (gMax a b) = .max a b := rfl
@[simp] theorem tg_gMin (a b : ℕ) : tg (gMin a b) = .min a b := rfl

theorem flatMap_range_succ {γ : Type} (k : ℕ) (F : ℕ → List γ) :
    (List.range (k + 1)).flatMap F = F 0 ++ (List.range k).flatMap (fun i => F (i + 1)) := by
  rw [List.range_succ_eq_map]; simp [List.flatMap_map]

def linGI (base : ℕ) (ts : List (ℚ × ℕ)) (n : ℕ) : List G :=
  (List.range ts.length).flatMap (fun i => [gC (ts.getD i (0, 0)).1, gMul (n + 3 * i) (ts.getD i (0, 0)).2,
    gAdd (if i = 0 then base else n + 3 * i - 1) (n + 3 * i + 1)])

def linRI (base len n : ℕ) : ℕ := if len = 0 then base else n + 3 * len - 1

theorem linG_eq (ts : List (ℚ × ℕ)) : ∀ base n, linG base ts n = (linGI base ts n).map tg := by
  induction ts with
  | nil => intro base n; simp [linG, linGI]
  | cons t ts ih =>
    intro base n
    rw [linG, ih]
    unfold linGI
    rw [List.length_cons, flatMap_range_succ, List.map_append]
    simp only [List.map_cons, List.map_nil, List.getD_cons_zero, tg_gC, tg_gMul, tg_gAdd,
      List.cons_append, List.nil_append, List.cons.injEq, true_and]
    refine ⟨by simp, by simp, ?_⟩
    congr 1
    apply List.flatMap_congr
    intro i _
    simp only [List.getD_cons_succ, gC, gMul, gAdd, List.cons.injEq, Prod.mk.injEq, and_true, true_and]
    rw [if_neg (Nat.add_one_ne_zero i)]
    split_ifs <;> omega

theorem linR_eq (ts : List (ℚ × ℕ)) : ∀ base n, linR base ts n = linRI base ts.length n := by
  induction ts with
  | nil => intro base n; simp [linR, linRI]
  | cons t ts ih =>
    intro base n
    simp only [linR, ih, linRI, List.length_cons]
    rw [if_neg (Nat.succ_ne_zero _)]
    split_ifs <;> omega

def fmaxGI (acc : ℕ) (ss : List ℕ) (n : ℕ) : List G :=
  (List.range ss.length).flatMap (fun i => [gMax (if i = 0 then acc else n + i - 1) (ss.getD i 0)])

def fmaxRI (acc len n : ℕ) : ℕ := if len = 0 then acc else n + len - 1

theorem fmaxG_eq (ss : List ℕ) : ∀ acc n, fmaxG acc ss n = (fmaxGI acc ss n).map tg := by
  induction ss with
  | nil => intro acc n; simp [fmaxG, fmaxGI]
  | cons s ss ih =>
    intro acc n
    rw [fmaxG, ih]
    unfold fmaxGI
    rw [List.length_cons, flatMap_range_succ, List.map_append]
    simp only [List.map_cons, List.map_nil, List.getD_cons_zero, tg_gMax,
      List.cons_append, List.nil_append, List.cons.injEq]
    refine ⟨by simp, ?_⟩
    congr 1
    apply List.flatMap_congr
    intro i _
    simp only [List.getD_cons_succ, gMax, List.cons.injEq, Prod.mk.injEq, and_true, true_and]
    rw [if_neg (Nat.add_one_ne_zero i)]
    split_ifs <;> omega

theorem fmaxR_eq (ss : List ℕ) : ∀ acc n, fmaxR acc ss n = fmaxRI acc ss.length n := by
  induction ss with
  | nil => intro acc n; simp [fmaxR, fmaxRI]
  | cons s ss ih =>
    intro acc n
    simp only [fmaxR, ih, fmaxRI, List.length_cons]
    rw [if_neg (Nat.succ_ne_zero _)]
    split_ifs <;> omega

section
variable {α β : Type}

def seqG (g : α → ℕ → List Gate) (c : α → ℕ) : List α → ℕ → List Gate
  | [], _ => []
  | a :: l, n => g a n ++ seqG g c l (n + c a)

theorem seqG_len (g : α → ℕ → List Gate) (c : α → ℕ) (hc : ∀ a n, (g a n).length = c a) :
    ∀ (l : List α) n, (seqG g c l n).length = (l.map c).sum := by
  intro l
  induction l with
  | nil => intro n; simp [seqG]
  | cons a l ih => intro n; simp only [seqG, List.length_append, hc, ih, List.map_cons, List.sum_cons]

theorem mapB_snd [DecidableEq α] [Inhabited β] (f : α → Bld β) (r : α → ℕ → β)
    (g : α → ℕ → List Gate) (c : α → ℕ)
    (hf : ∀ a gs, f a gs = (r a gs.length, gs ++ g a gs.length)) (hc : ∀ a n, (g a n).length = c a) :
    ∀ (l : List α) (gs : List Gate), (mapB f l gs).2 = gs ++ seqG g c l gs.length := by
  intro l
  induction l with
  | nil => intro gs; simp [mapB, seqG]
  | cons a l ih =>
    intro gs
    simp only [mapB, hf, seqG]
    rw [ih]
    simp only [List.length_append, hc, List.append_assoc]

theorem mapB_fst [DecidableEq α] [Inhabited β] (f : α → Bld β) (r : α → ℕ → β)
    (g : α → ℕ → List Gate) (c : α → ℕ)
    (hf : ∀ a gs, f a gs = (r a gs.length, gs ++ g a gs.length)) (hc : ∀ a n, (g a n).length = c a) :
    ∀ (l : List α) (gs : List Gate), l.Nodup → ∀ (i : ℕ) (hi : i < l.length),
      (mapB f l gs).1 l[i] = r l[i] (gs.length + ((l.take i).map c).sum) := by
  intro l
  induction l with
  | nil => intro gs _ i hi; simp at hi
  | cons a l ih =>
    intro gs hnd i hi
    rcases i with _ | i
    · simp [mapB, hf]
    · have hnd' := List.nodup_cons.1 hnd
      have hil : i < l.length := by simpa using hi
      have hne : l[i] ≠ a := by
        intro h; apply hnd'.1; rw [← h]; exact List.getElem_mem _
      simp only [mapB, List.getElem_cons_succ, hne, if_false]
      rw [hf a gs]
      rw [ih _ hnd'.2 i hil]
      simp only [List.length_append, hc, List.take_succ_cons, List.map_cons, List.sum_cons]
      congr 1
      omega

theorem seqG_append (g : α → ℕ → List Gate) (c : α → ℕ) (l1 l2 : List α) :
    ∀ n, seqG g c (l1 ++ l2) n = seqG g c l1 n ++ seqG g c l2 (n + (l1.map c).sum) := by
  induction l1 with
  | nil => intro n; simp [seqG]
  | cons a l ih =>
    intro n
    simp only [List.cons_append, seqG, ih, List.append_assoc, List.map_cons, List.sum_cons]
    congr 3
    omega

theorem seqG_map (g : α → ℕ → List Gate) (c : α → ℕ) (φ : β → α) (l : List β) :
    ∀ n, seqG g c (l.map φ) n = seqG (fun b => g (φ b)) (fun b => c (φ b)) l n := by
  induction l with
  | nil => intro n; simp [seqG]
  | cons a l ih => intro n; simp only [List.map_cons, seqG, ih]

end

theorem seqG_range (g : ℕ → ℕ → List Gate) (c : ℕ → ℕ) (m : ℕ) :
    ∀ n, seqG g c (List.range m) n = (List.range m).flatMap (fun i => g i (n + ((List.range i).map c).sum)) := by
  induction m with
  | zero => intro n; simp [seqG]
  | succ m ih =>
    intro n
    rw [List.range_succ, seqG_append, ih, List.flatMap_append]
    simp [seqG]

theorem finRange_map_val (m : ℕ) : (List.finRange m).map Fin.val = List.range m := by
  apply List.ext_getElem <;> simp

theorem seqG_finRange (m : ℕ) (g : Fin m → ℕ → List Gate) (c : Fin m → ℕ) (GI : ℕ → ℕ → List G)
    (CI : ℕ → ℕ) (hg : ∀ σ n, g σ n = (GI σ.val n).map tg) (hc : ∀ σ, c σ = CI σ.val) (n : ℕ) :
    seqG g c (List.finRange m) n =
      ((List.range m).flatMap (fun i => GI i (n + ((List.range i).map CI).sum))).map tg := by
  have h1 : seqG g c (List.finRange m) n = seqG (fun i n => (GI i n).map tg) CI ((List.finRange m).map Fin.val) n := by
    rw [seqG_map]
    congr 1
    · funext σ n; exact hg σ n
    · funext σ; exact hc σ
  rw [h1, finRange_map_val, seqG_range, List.map_flatMap]

theorem mapB_finRange {β : Type} [Inhabited β] (m : ℕ) (f : Fin m → Bld β) (r : Fin m → ℕ → β)
    (GI : ℕ → ℕ → List G) (CI : ℕ → ℕ)
    (hf : ∀ a gs, f a gs = (r a gs.length, gs ++ (GI a.val gs.length).map tg))
    (hc : ∀ i n, (GI i n).length = CI i) (gs : List Gate) :
    (mapB f (List.finRange m) gs).2 =
      gs ++ ((List.range m).flatMap (fun i => GI i (gs.length + ((List.range i).map CI).sum))).map tg ∧
    ∀ σ : Fin m, (mapB f (List.finRange m) gs).1 σ =
      r σ (gs.length + ((List.range σ.val).map CI).sum) := by
  have hf' : ∀ a gs, f a gs = (r a gs.length, gs ++ (fun a n => (GI a.val n).map tg) a gs.length) := hf
  have hc' : ∀ (a : Fin m) n, ((fun a n => (GI a.val n).map tg) a n).length = CI a.val := by
    intro a n; simp [hc]
  refine ⟨?_, ?_⟩
  · rw [mapB_snd f r _ (fun a => CI a.val) hf' hc', seqG_finRange m _ _ GI CI (fun _ _ => rfl) (fun _ => rfl)]
  · intro σ
    have h := mapB_fst f r _ (fun a => CI a.val) hf' hc' (List.finRange m) gs (List.nodup_finRange m) σ.val
      (by simp)
    simp only [List.getElem_finRange, Fin.cast_mk, Fin.eta] at h
    rw [h]
    congr 2
    have : (List.take σ.val (List.finRange m)).map (fun a => CI a.val) =
        (List.range σ.val).map CI := by
      have e : (fun a : Fin m => CI a.val) = CI ∘ Fin.val := rfl
      rw [e, ← List.map_map, List.map_take, finRange_map_val, List.take_range,
        Nat.min_eq_left σ.2.le]
    rw [this]

theorem mapB_range {β : Type} [Inhabited β] (R : ℕ) (f : ℕ → Bld β) (r : ℕ → ℕ → β)
    (GI : ℕ → ℕ → List G) (CI : ℕ → ℕ)
    (hf : ∀ a gs, f a gs = (r a gs.length, gs ++ (GI a gs.length).map tg))
    (hc : ∀ i n, (GI i n).length = CI i) (gs : List Gate) :
    (mapB f (List.range R) gs).2 =
      gs ++ ((List.range R).flatMap (fun i => GI i (gs.length + ((List.range i).map CI).sum))).map tg ∧
    ∀ ρ < R, (mapB f (List.range R) gs).1 ρ =
      r ρ (gs.length + ((List.range ρ).map CI).sum) := by
  have hf' : ∀ a gs, f a gs = (r a gs.length, gs ++ (fun a n => (GI a n).map tg) a gs.length) := hf
  have hc' : ∀ (a : ℕ) n, ((fun a n => (GI a n).map tg) a n).length = CI a := by
    intro a n; simp [hc]
  refine ⟨?_, ?_⟩
  · rw [mapB_snd f r _ CI hf' hc', seqG_range, List.map_flatMap]
  · intro ρ hρ
    have h := mapB_fst f r _ CI hf' hc' (List.range R) gs (List.nodup_range) ρ (by simpa using hρ)
    simp only [List.getElem_range] at h
    rw [h, List.take_range, Nat.min_eq_left hρ.le]

end ProperEqExtensive.PPADRed.CP
end

section
namespace ProperEqExtensive.PPADRed.CP
open ProperEqExtensive ProperEqExtensive.PPADRed

theorem linGI_len (base : ℕ) (ts : List (ℚ × ℕ)) (n : ℕ) : (linGI base ts n).length = 3 * ts.length := by
  simp [linGI, List.length_flatMap, Nat.mul_comm]

theorem fmaxGI_len (acc : ℕ) (ss : List ℕ) (n : ℕ) : (fmaxGI acc ss n).length = ss.length := by
  simp [fmaxGI, List.length_flatMap]

theorem lin_eqI (base : ℕ) (ts : List (ℚ × ℕ)) (gs : List Gate) :
    lin base ts gs = (linRI base ts.length gs.length, gs ++ (linGI base ts gs.length).map tg) := by
  rw [lin_eq, linR_eq, linG_eq]

theorem fmax_eqI (acc : ℕ) (ss : List ℕ) (gs : List Gate) :
    fmax acc ss gs = (fmaxRI acc ss.length gs.length, gs ++ (fmaxGI acc ss gs.length).map tg) := by
  rw [fmax_eq, fmaxR_eq, fmaxG_eq]

def offs (CI : ℕ → ℕ) (n i : ℕ) : ℕ := n + ((List.range i).map CI).sum

section stU
variable (Γ : EFG) (i : Fin Γ.n) (X : ℕ → ℕ) (ucI : ℕ → ℚ) (tsI : ℕ → List (ℚ × ℕ))

def cU (σ : ℕ) : ℕ := 1 + 3 * (tsI σ).length
def stUGI (m n : ℕ) : List G :=
  (List.range m).flatMap (fun σ => gC (ucI σ) :: linGI (offs (cU tsI) n σ) (tsI σ) (offs (cU tsI) n σ + 1))
def stURI (n σ : ℕ) : ℕ := linRI (offs (cU tsI) n σ) (tsI σ).length (offs (cU tsI) n σ + 1)

theorem stU_eq (h1 : ∀ σ : Fin (Γ.T i).m, utConst Γ i σ = ucI σ)
    (h2 : ∀ σ : Fin (Γ.T i).m, (utTerms Γ i σ).map (fun p => (p.1, X (xslot Γ p.2.1 p.2.2))) = tsI σ)
    (gs : List Gate) :
    (stU Γ i X gs).2 = gs ++ (stUGI ucI tsI (Γ.T i).m gs.length).map tg ∧
    ∀ σ : Fin (Γ.T i).m, (stU Γ i X gs).1 σ = stURI tsI gs.length σ := by
  have hf : ∀ (σ : Fin (Γ.T i).m) (gs : List Gate),
      bnd (emit (.const (utConst Γ i σ))) (fun c =>
        lin c ((utTerms Γ i σ).map (fun p => (p.1, X (xslot Γ p.2.1 p.2.2))))) gs =
      (linRI gs.length (tsI σ.val).length (gs.length + 1),
        gs ++ (gC (ucI σ.val) :: linGI gs.length (tsI σ.val) (gs.length + 1)).map tg) := by
    intro σ gs
    simp only [bnd, emit, h1, h2, lin_eqI, List.length_append, List.length_singleton,
      List.map_cons, tg_gC, List.append_assoc, List.singleton_append]
  have hc : ∀ σ n, (gC (ucI σ) :: linGI n (tsI σ) (n + 1)).length = cU tsI σ := by
    intro σ n; simp [linGI_len, cU]; ring
  obtain ⟨e1, e2⟩ := mapB_finRange (Γ.T i).m
    (fun σ : Fin (Γ.T i).m => bnd (emit (.const (utConst Γ i σ))) (fun c =>
        lin c ((utTerms Γ i σ).map (fun p => (p.1, X (xslot Γ p.2.1 p.2.2))))))
    (fun σ n => linRI n (tsI σ.val).length (n + 1))
    (fun σ n => gC (ucI σ) :: linGI n (tsI σ) (n + 1)) (cU tsI) hf hc gs
  exact ⟨by rw [stU, e1]; rfl, fun σ => by rw [stU, e2]; rfl⟩

end stU

def decN' {k : ℕ} : Option (Fin k) → ℕ
  | none => 0
  | some j => j.val + 1

section tree
variable (m k : ℕ) (T : TFDP) (acts : ℕ → List ℕ) (a0 : ℕ → ℕ) (kids : ℕ → List ℕ) (UI : ℕ → ℕ)

def cA (j : ℕ) : ℕ := (acts j).length
def cK (τ : ℕ) : ℕ := 3 * (kids τ).length

def VR (WI : ℕ → ℕ) (n j : ℕ) : ℕ := fmaxRI (WI (a0 j)) (acts j).length (offs (cA acts) n j)
def vGI (WI : ℕ → ℕ) (n : ℕ) : List G :=
  (List.range k).flatMap (fun j => fmaxGI (WI (a0 j)) ((acts j).map WI) (offs (cA acts) n j))

theorem vGI_len (WI : ℕ → ℕ) (n : ℕ) : (vGI k acts a0 WI n).length = ((List.range k).map (cA acts)).sum := by
  simp [vGI, List.length_flatMap, fmaxGI_len]; rfl

theorem stV_eq (hacts : ∀ j : Fin T.k, (actL T j).map Fin.val = acts j.val)
    (ha0 : ∀ j : Fin T.k, (act0 T j).val = a0 j.val)
    (W : Fin T.m → ℕ) (WI : ℕ → ℕ) (hW : ∀ τ, W τ = WI τ.val) (gs : List Gate) :
    stV T W gs = (fun j => VR acts a0 WI gs.length j.val, gs ++ (vGI T.k acts a0 WI gs.length).map tg) := by
  have hf : ∀ (j : Fin T.k) (gs : List Gate),
      fmax (W (act0 T j)) ((actL T j).map W) gs =
      (fmaxRI (WI (a0 j.val)) (acts j.val).length gs.length,
        gs ++ (fmaxGI (WI (a0 j.val)) ((acts j.val).map WI) gs.length).map tg) := by
    intro j gs
    have e1 : (actL T j).map W = (acts j.val).map WI := by
      rw [← hacts j, List.map_map]; congr 1; funext τ; exact hW τ
    rw [fmax_eqI, e1, hW, ha0, List.length_map]
  have hc : ∀ j n, (fmaxGI (WI (a0 j)) ((acts j).map WI) n).length = cA acts j := by
    intro j n; simp [fmaxGI_len, cA]
  obtain ⟨e1, e2⟩ := mapB_finRange T.k (fun j => fmax (W (act0 T j)) ((actL T j).map W))
    (fun j n => fmaxRI (WI (a0 j.val)) (acts j.val).length n)
    (fun j n => fmaxGI (WI (a0 j)) ((acts j).map WI) n) (cA acts) hf hc gs
  refine Prod.ext ?_ ?_
  · funext j; rw [stV, e2]; rfl
  · rw [stV, e1]; rfl

def Wnext (n τ : ℕ) : ℕ := linRI (UI τ) (kids τ).length (offs (cK kids) n τ)
def wGI (VI : ℕ → ℕ) (n : ℕ) : List G :=
  (List.range m).flatMap (fun τ => linGI (UI τ) ((kids τ).map (fun j => ((1 : ℚ), VI j))) (offs (cK kids) n τ))

theorem wGI_len (VI : ℕ → ℕ) (n : ℕ) : (wGI m kids UI VI n).length = ((List.range m).map (cK kids)).sum := by
  simp [wGI, List.length_flatMap, linGI_len]; rfl

theorem stW_eq (hkids : ∀ τ : Fin T.m, (kidL T τ).map Fin.val = kids τ.val)
    (U : Fin T.m → ℕ) (hU : ∀ τ, U τ = UI τ.val) (V : Fin T.k → ℕ) (VI : ℕ → ℕ) (hV : ∀ j, V j = VI j.val)
    (gs : List Gate) :
    mapB (fun τ => lin (U τ) ((kidL T τ).map (fun j => (1, V j)))) (List.finRange T.m) gs =
      (fun τ => Wnext kids UI gs.length τ.val, gs ++ (wGI T.m kids UI VI gs.length).map tg) := by
  have hf : ∀ (τ : Fin T.m) (gs : List Gate),
      lin (U τ) ((kidL T τ).map (fun j => (1, V j))) gs =
      (linRI (UI τ.val) (kids τ.val).length gs.length,
        gs ++ (linGI (UI τ.val) ((kids τ.val).map (fun j => ((1 : ℚ), VI j))) gs.length).map tg) := by
    intro τ gs
    have e1 : (kidL T τ).map (fun j => ((1 : ℚ), V j)) = (kids τ.val).map (fun j => ((1 : ℚ), VI j)) := by
      rw [← hkids τ, List.map_map]; congr 1; funext j; simp [hV]
    rw [lin_eqI, e1, hU, List.length_map]
  have hc : ∀ τ n, (linGI (UI τ) ((kids τ).map (fun j => ((1 : ℚ), VI j))) n).length = cK kids τ := by
    intro τ n; simp [linGI_len, cK]
  obtain ⟨e1, e2⟩ := mapB_finRange T.m (fun τ => lin (U τ) ((kidL T τ).map (fun j => (1, V j))))
    (fun τ n => linRI (UI τ.val) (kids τ.val).length n)
    (fun τ n => linGI (UI τ) ((kids τ).map (fun j => ((1 : ℚ), VI j))) n) (cK kids) hf hc gs
  refine Prod.ext ?_ ?_
  · funext τ; rw [e2]; rfl
  · rw [e1]; rfl

def cV : ℕ := ((List.range k).map (cA acts)).sum
def cR : ℕ := cV k acts + ((List.range m).map (cK kids)).sum

def roundG (WI : ℕ → ℕ) (n : ℕ) : List G :=
  vGI k acts a0 WI n ++ wGI m kids UI (VR acts a0 WI n) (n + cV k acts)

theorem roundG_len (WI : ℕ → ℕ) (n : ℕ) : (roundG m k acts a0 kids UI WI n).length = cR m k acts kids := by
  simp only [roundG, List.length_append, vGI_len, wGI_len, cR, cV]

def Wafter (n : ℕ) : ℕ → ℕ := Wnext kids UI (n + cV k acts)

def roundsGI (WI : ℕ → ℕ) (t n : ℕ) : List G :=
  (List.range t).flatMap (fun r => roundG m k acts a0 kids UI
    (if r = 0 then WI else Wafter k acts kids UI (n + (r - 1) * cR m k acts kids)) (n + r * cR m k acts kids))

def roundsR (WI : ℕ → ℕ) (t n : ℕ) : ℕ → ℕ :=
  if t = 0 then WI else Wafter k acts kids UI (n + (t - 1) * cR m k acts kids)

theorem roundsGI_succ (WI : ℕ → ℕ) (t n : ℕ) :
    roundsGI T.m T.k acts a0 kids UI WI (t + 1) n = roundG T.m T.k acts a0 kids UI WI n ++
      roundsGI T.m T.k acts a0 kids UI (Wafter T.k acts kids UI n) t (n + cR T.m T.k acts kids) := by
  simp only [roundsGI, flatMap_range_succ, if_true, Nat.zero_mul, Nat.add_zero,
    Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel]
  congr 1
  apply List.flatMap_congr
  intro r _
  congr 1
  · split_ifs with h0
    · subst h0; simp
    · obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
      simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]; congr 1; ring
  · ring

theorem rounds_eq (hacts : ∀ j : Fin T.k, (actL T j).map Fin.val = acts j.val)
    (ha0 : ∀ j : Fin T.k, (act0 T j).val = a0 j.val)
    (hkids : ∀ τ : Fin T.m, (kidL T τ).map Fin.val = kids τ.val)
    (U : Fin T.m → ℕ) (hU : ∀ τ, U τ = UI τ.val) :
    ∀ (t : ℕ) (W : Fin T.m → ℕ) (WI : ℕ → ℕ) (_ : ∀ τ, W τ = WI τ.val) (gs : List Gate),
    rounds T U t W gs = (fun τ => roundsR T.m T.k acts kids UI WI t gs.length τ.val,
      gs ++ (roundsGI T.m T.k acts a0 kids UI WI t gs.length).map tg) := by
  intro t
  induction t with
  | zero => intro W WI hW gs; simp [rounds, roundsR, roundsGI]; funext τ; exact hW τ
  | succ t ih =>
    intro W WI hW gs
    simp only [rounds]
    rw [stV_eq T acts a0 hacts ha0 W WI hW gs]
    simp only
    rw [stW_eq T kids UI hkids U hU _ (VR acts a0 WI gs.length) (fun j => rfl)]
    simp only
    rw [ih _ (Wnext kids UI (gs ++ (vGI T.k acts a0 WI gs.length).map tg).length) (fun τ => rfl)]
    have hl : (gs ++ (vGI T.k acts a0 WI gs.length).map tg).length = gs.length + cV T.k acts := by
      simp [vGI_len, cV]
    have hl2 : (gs ++ List.map tg (vGI T.k acts a0 WI gs.length) ++
        List.map tg (wGI T.m kids UI (VR acts a0 WI gs.length) (gs ++ List.map tg (vGI T.k acts a0 WI gs.length)).length)).length
        = gs.length + cR T.m T.k acts kids := by
      simp only [List.length_append, List.length_map, vGI_len, wGI_len, cR, cV]; ring
    rw [hl2, hl]
    refine Prod.ext ?_ ?_
    · funext τ
      simp only [roundsR, Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel]
      split_ifs with h0
      · subst h0; simp [Wafter]
      · simp only [Wafter]; congr 2
        obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
        simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]; ring
    · rw [roundsGI_succ]
      simp only [roundG, List.map_append, List.append_assoc, Wafter]

end tree

section tree2
variable (m : ℕ) (T : TFDP) (decI : ℕ → ℕ) (ancs : ℕ → List ℕ)

def cD (τ : ℕ) : ℕ := if decI τ = 0 then 0 else 1
def dGI (VI WI : ℕ → ℕ) : List G :=
  (List.range m).flatMap (fun τ => if decI τ = 0 then [] else [gSub (VI (decI τ - 1)) (WI τ)])
def DR (zs n τ : ℕ) : ℕ := if decI τ = 0 then zs else offs (cD decI) n τ

theorem dGI_len (VI WI : ℕ → ℕ) : (dGI m decI VI WI).length = ((List.range m).map (cD decI)).sum := by
  simp only [dGI, List.length_flatMap]
  congr 1; apply List.map_congr_left; intro τ _
  simp only [cD]; split_ifs <;> simp

theorem stD_eq (hdec : ∀ τ : Fin T.m, decN' (T.dec τ) = decI τ.val) (zs : ℕ)
    (V : Fin T.k → ℕ) (VI : ℕ → ℕ) (hV : ∀ j, V j = VI j.val)
    (W : Fin T.m → ℕ) (WI : ℕ → ℕ) (hW : ∀ τ, W τ = WI τ.val) (gs : List Gate) :
    stD T zs V W gs = (fun τ => DR decI zs gs.length τ.val, gs ++ (dGI T.m decI VI WI).map tg) := by
  have hf : ∀ (τ : Fin T.m) (gs : List Gate),
      dgate T zs V W τ (T.dec τ) gs =
      ((fun (τ : Fin T.m) n => if decI τ.val = 0 then zs else n) τ gs.length,
        gs ++ ((fun τ (_ : ℕ) => if decI τ = 0 then [] else [gSub (VI (decI τ - 1)) (WI τ)]) τ.val
          gs.length).map tg) := by
    intro τ gs
    have h := hdec τ
    cases hd : T.dec τ with
    | none =>
      rw [hd] at h; simp only [decN'] at h
      simp [dgate, ← h]
    | some j =>
      rw [hd] at h; simp only [decN'] at h
      have h1 : decI τ.val ≠ 0 := by omega
      have h2 : decI τ.val - 1 = j.val := by omega
      simp [dgate, emit, h1, h2, hV, hW]
  have hc : ∀ τ n, ((fun τ (_ : ℕ) => if decI τ = 0 then [] else [gSub (VI (decI τ - 1)) (WI τ)]) τ n).length
      = cD decI τ := by
    intro τ n; simp only [cD]; split_ifs <;> simp
  obtain ⟨e1, e2⟩ := mapB_finRange T.m (fun τ : Fin T.m => dgate T zs V W τ (T.dec τ)) _ _ _ hf hc gs
  refine Prod.ext ?_ ?_
  · funext τ; rw [stD, e2]; simp only [DR, offs]
  · rw [stD, e1]; rfl

def cS (σ : ℕ) : ℕ := 3 * (ancs σ).length
def SR (WI : ℕ → ℕ) (rootI n σ : ℕ) : ℕ := linRI (WI rootI) (ancs σ).length (offs (cS ancs) n σ)
def sGI (WI DI : ℕ → ℕ) (rootI n : ℕ) : List G :=
  (List.range m).flatMap (fun σ =>
    linGI (WI rootI) ((ancs σ).map (fun τ => ((-1 : ℚ), DI τ))) (offs (cS ancs) n σ))

theorem sGI_len (WI DI : ℕ → ℕ) (rootI n : ℕ) :
    (sGI m ancs WI DI rootI n).length = ((List.range m).map (cS ancs)).sum := by
  simp [sGI, List.length_flatMap, linGI_len]; rfl

theorem stS_eq (hancs : ∀ σ : Fin T.m, (ancL T σ).map Fin.val = ancs σ.val) (rootI : ℕ)
    (hroot : T.root.val = rootI)
    (W : Fin T.m → ℕ) (WI : ℕ → ℕ) (hW : ∀ τ, W τ = WI τ.val)
    (D : Fin T.m → ℕ) (DI : ℕ → ℕ) (hD : ∀ τ, D τ = DI τ.val) (gs : List Gate) :
    stS T W D gs = (fun σ => SR ancs WI rootI gs.length σ.val,
      gs ++ (sGI T.m ancs WI DI rootI gs.length).map tg) := by
  have hf : ∀ (σ : Fin T.m) (gs : List Gate),
      lin (W T.root) ((ancL T σ).map (fun τ => (-1, D τ))) gs =
      (linRI (WI rootI) (ancs σ.val).length gs.length,
        gs ++ (linGI (WI rootI) ((ancs σ.val).map (fun τ => ((-1 : ℚ), DI τ))) gs.length).map tg) := by
    intro σ gs
    have e1 : (ancL T σ).map (fun τ => ((-1 : ℚ), D τ)) = (ancs σ.val).map (fun τ => ((-1 : ℚ), DI τ)) := by
      rw [← hancs σ, List.map_map]; congr 1; funext τ; simp [hD]
    rw [lin_eqI, e1, hW, hroot, List.length_map]
  have hc : ∀ σ n, (linGI (WI rootI) ((ancs σ).map (fun τ => ((-1 : ℚ), DI τ))) n).length = cS ancs σ := by
    intro σ n; simp [linGI_len, cS]
  obtain ⟨e1, e2⟩ := mapB_finRange T.m (fun σ => lin (W T.root) ((ancL T σ).map (fun τ => (-1, D τ))))
    (fun σ n => linRI (WI rootI) (ancs σ.val).length n)
    (fun σ n => linGI (WI rootI) ((ancs σ).map (fun τ => ((-1 : ℚ), DI τ))) n) (cS ancs) hf hc gs
  refine Prod.ext ?_ ?_
  · funext σ; rw [stS, e2]; rfl
  · rw [stS, e1]; rfl

end tree2

theorem mapB_congr {α β : Type} [DecidableEq α] [Inhabited β] (f f' : α → Bld β) :
    ∀ (l : List α), (∀ a ∈ l, f a = f' a) → mapB f l = mapB f' l := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons a l ih =>
    intro h
    funext gs
    simp only [mapB]
    rw [h a (by simp), ih (fun b hb => h b (by simp [hb]))]

section rows
variable (m zs os : ℕ) (ra : ℕ → ℕ → ℚ) (rb : ℕ → ℚ) (rhs : ℕ → Bool) (rh1 rh2 : ℕ → ℕ)
  (XI SI : ℕ → ℕ)

def cL (ρ : ℕ) : ℕ := 4 + 3 * m + (if rhs ρ then 1 else 0)
def LR (o ρ : ℕ) : ℕ := o + 3 + 3 * m + (if rhs ρ then 1 else 0)
def rowGI (ρ o : ℕ) : List G :=
  gC (-rb ρ) :: (linGI o ((List.range m).map (fun l => (ra ρ l, XI l))) (o + 1) ++
    (gMax (linRI o m (o + 1)) zs :: ((if rhs ρ then [gSub (SI (rh2 ρ)) (SI (rh1 ρ))] else []) ++
      [gMax (if rhs ρ then o + 2 + 3 * m else os) zs,
       gMin (o + 2 + 3 * m + (if rhs ρ then 1 else 0)) (o + 1 + 3 * m)])))

theorem rowGI_len (ρ o : ℕ) : (rowGI m zs os ra rb rhs rh1 rh2 XI SI ρ o).length = cL m rhs ρ := by
  simp only [rowGI, cL, List.length_cons, List.length_append, linGI_len, List.length_map,
    List.length_range]
  split_ifs <;> simp <;> ring

def RowOK (Γ : EFG) (i : Fin Γ.n) (R : ℕ) : Prop :=
  (rowsOf (Γ.T i) (ppadEps Γ)).length = R ∧
  ∀ ρ < R, (∀ l : Fin (Γ.T i).m, ((rowsOf (Γ.T i) (ppadEps Γ)).getD ρ default).a l = ra ρ l.val) ∧
    ((rowsOf (Γ.T i) (ppadEps Γ)).getD ρ default).b = rb ρ ∧
    (match ((rowsOf (Γ.T i) (ppadEps Γ)).getD ρ default).hs with
      | none => rhs ρ = false
      | some p => rhs ρ = true ∧ p.1.val = rh1 ρ ∧ p.2.val = rh2 ρ)

theorem map_finRange_eq {β : Type} (m : ℕ) (f : Fin m → β) (g : ℕ → β) (h : ∀ l : Fin m, f l = g l.val) :
    (List.finRange m).map f = (List.range m).map g := by
  rw [← finRange_map_val, List.map_map]; congr 1; funext l; exact h l

theorem rowB_eq (Γ : EFG) (i : Fin Γ.n) (hm : (Γ.T i).m = m) (R : ℕ) (hR : RowOK ra rb rhs rh1 rh2 Γ i R)
    (X : ℕ → ℕ) (hX : ∀ l : Fin (Γ.T i).m, X (xslot Γ i l) = XI l.val)
    (S : Fin (Γ.T i).m → ℕ) (hS : ∀ σ, S σ = SI σ.val) (ρ : ℕ) (hρ : ρ < R) (gs : List Gate) :
    rowB Γ i zs os X S ρ gs = (LR m rhs gs.length ρ, gs ++ (rowGI m zs os ra rb rhs rh1 rh2 XI SI ρ gs.length).map tg) := by
  obtain ⟨hra, hrb, hrh⟩ := hR.2 ρ hρ
  have e1 : (List.finRange (Γ.T i).m).map
      (fun l => (((rowsOf (Γ.T i) (ppadEps Γ)).getD ρ default).a l, X (xslot Γ i l))) =
      (List.range m).map (fun l => (ra ρ l, XI l)) := by
    rw [← hm]; exact map_finRange_eq _ _ _ (fun l => by rw [hra, hX])
  have hlen : ∀ (L : List Gate), (L ++ (linGI L.length ((List.range m).map (fun l => (ra ρ l, XI l)))
      (L.length + 1)).map tg).length = L.length + 3 * m := by
    intro L; simp [linGI_len]
  simp only [rowB, bnd, emit, e1, lin_eqI, hrb]
  revert hrh
  cases ((rowsOf (Γ.T i) (ppadEps Γ)).getD ρ default).hs with
  | none =>
    intro hrh
    simp only at hrh
    simp only [hgate, emit, List.length_append, List.length_singleton, hlen]
    simp only [LR, rowGI, hrh, Bool.false_eq_true, if_false, List.map_cons, List.map_append, List.map_nil,
      tg_gC, tg_gMax, tg_gMin, List.append_assoc, List.cons_append, List.nil_append, List.singleton_append,
      linRI, Prod.mk.injEq, List.append_cancel_left_eq, List.cons.injEq, true_and, Gate.max.injEq,
      Gate.min.injEq, and_true]
    split_ifs <;> simp only [List.length_map, linGI_len, List.length_range] at * <;> and_intros <;> (try trivial) <;> omega
  | some p =>
    intro hrh
    simp only at hrh
    obtain ⟨h1, h2, h3⟩ := hrh
    simp only [hgate, emit, List.length_append, List.length_singleton, hlen]
    simp only [LR, rowGI, h1, if_true, List.map_cons, List.map_append, List.map_nil, hS, h2, h3,
      tg_gC, tg_gMax, tg_gMin, tg_gSub, List.append_assoc, List.cons_append, List.nil_append,
      List.singleton_append, linRI, Prod.mk.injEq, List.append_cancel_left_eq, List.cons.injEq, true_and,
      Gate.max.injEq, Gate.min.injEq, and_true]
    split_ifs <;> simp only [List.length_map, linGI_len, List.length_range] at * <;> and_intros <;> (try trivial) <;> omega

theorem stL_eq (Γ : EFG) (i : Fin Γ.n) (hm : (Γ.T i).m = m) (R : ℕ) (hR : RowOK ra rb rhs rh1 rh2 Γ i R)
    (X : ℕ → ℕ) (hX : ∀ l : Fin (Γ.T i).m, X (xslot Γ i l) = XI l.val)
    (S : Fin (Γ.T i).m → ℕ) (hS : ∀ σ, S σ = SI σ.val) (gs : List Gate) :
    (stL Γ i zs os X S gs).2 = gs ++ ((List.range R).flatMap (fun ρ =>
      rowGI m zs os ra rb rhs rh1 rh2 XI SI ρ (offs (cL m rhs) gs.length ρ))).map tg ∧
    ∀ ρ < R, (stL Γ i zs os X S gs).1 ρ = LR m rhs (offs (cL m rhs) gs.length ρ) ρ := by
  have e : stL Γ i zs os X S = mapB (fun ρ => if ρ < R then rowB Γ i zs os X S ρ else
      (fun gs => (LR m rhs gs.length ρ, gs ++ (rowGI m zs os ra rb rhs rh1 rh2 XI SI ρ gs.length).map tg)))
      (List.range R) := by
    rw [stL, hR.1]
    apply mapB_congr
    intro ρ hρ
    rw [if_pos (List.mem_range.mp hρ)]
  have hf : ∀ ρ gs, (if ρ < R then rowB Γ i zs os X S ρ else
      (fun gs => (LR m rhs gs.length ρ, gs ++ (rowGI m zs os ra rb rhs rh1 rh2 XI SI ρ gs.length).map tg))) gs
      = (LR m rhs gs.length ρ, gs ++ (rowGI m zs os ra rb rhs rh1 rh2 XI SI ρ gs.length).map tg) := by
    intro ρ gs
    split_ifs with h
    · exact rowB_eq m zs os ra rb rhs rh1 rh2 XI SI Γ i hm R hR X hX S hS ρ h gs
    · rfl
  obtain ⟨e1, e2⟩ := mapB_range R _ (fun ρ n => LR m rhs n ρ) _ (cL m rhs) hf
    (rowGI_len m zs os ra rb rhs rh1 rh2 XI SI) gs
  rw [e]
  exact ⟨e1, e2⟩

def cO (R : ℕ) (_ : ℕ) : ℕ := 3 * R + 3
def oGI (R : ℕ) (LI : ℕ → ℕ) (σ o : ℕ) : List G :=
  linGI zs ((List.range R).map (fun ρ => (ra ρ σ, LI ρ))) o ++
    [gSub (XI σ) (linRI zs R o), gMin (o + 3 * R) os, gMax (o + 3 * R + 1) zs]

theorem oGI_len (R : ℕ) (LI : ℕ → ℕ) (σ o : ℕ) : (oGI zs os ra XI R LI σ o).length = cO R σ := by
  simp [oGI, linGI_len, cO]

theorem stO_eq (Γ : EFG) (i : Fin Γ.n) (R : ℕ) (hR : RowOK ra rb rhs rh1 rh2 Γ i R)
    (X : ℕ → ℕ) (hX : ∀ l : Fin (Γ.T i).m, X (xslot Γ i l) = XI l.val)
    (L : ℕ → ℕ) (LI : ℕ → ℕ) (hL : ∀ ρ < R, L ρ = LI ρ) (gs : List Gate) :
    stO Γ i zs os X L gs = (fun σ => offs (cO R) gs.length σ.val + 3 * R + 2,
      gs ++ ((List.range (Γ.T i).m).flatMap (fun σ => oGI zs os ra XI R LI σ (offs (cO R) gs.length σ))).map tg) := by
  have hf : ∀ (σ : Fin (Γ.T i).m) (gs : List Gate), outB Γ i zs os X L σ gs =
      (gs.length + 3 * R + 2, gs ++ (oGI zs os ra XI R LI σ.val gs.length).map tg) := by
    intro σ gs
    have e1 : (List.range (rowsOf (Γ.T i) (ppadEps Γ)).length).map
        (fun ρ => (((rowsOf (Γ.T i) (ppadEps Γ)).getD ρ default).a σ, L ρ)) =
        (List.range R).map (fun ρ => (ra ρ σ.val, LI ρ)) := by
      rw [hR.1]; apply List.map_congr_left; intro ρ hρ
      have hρ' := List.mem_range.mp hρ
      rw [(hR.2 ρ hρ').1 σ, hL ρ hρ']
    simp only [outB, bnd, emit, e1, lin_eqI, hX, oGI, List.length_append, List.length_map, linGI_len,
      List.length_range, List.length_singleton, List.map_append, List.map_cons, List.map_nil, tg_gSub,
      tg_gMin, tg_gMax, List.append_assoc, List.cons_append, List.nil_append]
    refine Prod.ext ?_ ?_
    · simp only [List.length_cons, List.length_nil]; ring
    · simp only [List.append_cancel_left_eq, List.cons.injEq, Gate.min.injEq, Gate.max.injEq, and_true,
        true_and]
      constructor <;> ring
  obtain ⟨e1, e2⟩ := mapB_finRange (Γ.T i).m (outB Γ i zs os X L) (fun _ n => n + 3 * R + 2)
    (oGI zs os ra XI R LI) (cO R) hf (oGI_len zs os ra XI R LI) gs
  refine Prod.ext ?_ ?_
  · funext σ; rw [stO, e2]; rfl
  · rw [stO, e1]; rfl

end rows

end ProperEqExtensive.PPADRed.CP
end

section
namespace ProperEqExtensive.PPADRed.CP
open ProperEqExtensive ProperEqExtensive.PPADRed

structure PD where
  m : ℕ
  k : ℕ
  rootI : ℕ
  acts : ℕ → List ℕ
  kids : ℕ → List ℕ
  ancs : ℕ → List ℕ
  a0 : ℕ → ℕ
  decI : ℕ → ℕ
  uc : ℕ → ℚ
  ts : ℕ → List (ℚ × ℕ)
  R : ℕ
  ra : ℕ → ℕ → ℚ
  rb : ℕ → ℚ
  rhs : ℕ → Bool
  rh1 : ℕ → ℕ
  rh2 : ℕ → ℕ
  XI : ℕ → ℕ

structure Good (Γ : EFG) (i : Fin Γ.n) (X : ℕ → ℕ) (P : PD) : Prop where
  hm : (Γ.T i).m = P.m
  hk : (Γ.T i).k = P.k
  hacts : ∀ j : Fin (Γ.T i).k, (actL (Γ.T i) j).map Fin.val = P.acts j.val
  ha0 : ∀ j : Fin (Γ.T i).k, (act0 (Γ.T i) j).val = P.a0 j.val
  hkids : ∀ τ : Fin (Γ.T i).m, (kidL (Γ.T i) τ).map Fin.val = P.kids τ.val
  hancs : ∀ σ : Fin (Γ.T i).m, (ancL (Γ.T i) σ).map Fin.val = P.ancs σ.val
  hdec : ∀ τ : Fin (Γ.T i).m, decN' ((Γ.T i).dec τ) = P.decI τ.val
  hroot : (Γ.T i).root.val = P.rootI
  huc : ∀ σ : Fin (Γ.T i).m, utConst Γ i σ = P.uc σ.val
  hts : ∀ σ : Fin (Γ.T i).m, (utTerms Γ i σ).map (fun p => (p.1, X (xslot Γ p.2.1 p.2.2))) = P.ts σ.val
  hR : RowOK P.ra P.rb P.rhs P.rh1 P.rh2 Γ i P.R
  hX : ∀ l : Fin (Γ.T i).m, X (xslot Γ i l) = P.XI l.val

section
variable (P : PD) (zs os : ℕ)

def sumR (m : ℕ) (c : ℕ → ℕ) : ℕ := ((List.range m).map c).sum

def n1 (n0 : ℕ) : ℕ := n0 + sumR P.m (cU P.ts)
def UF (n0 : ℕ) : ℕ → ℕ := stURI P.ts n0
def WF (n0 : ℕ) : ℕ → ℕ := roundsR P.m P.k P.acts P.kids (UF P n0) (UF P n0) P.m (n1 P n0)
def n2 (n0 : ℕ) : ℕ := n1 P n0 + P.m * cR P.m P.k P.acts P.kids
def VF (n0 : ℕ) : ℕ → ℕ := VR P.acts P.a0 (WF P n0) (n2 P n0)
def n3 (n0 : ℕ) : ℕ := n2 P n0 + cV P.k P.acts
def DF (n0 : ℕ) : ℕ → ℕ := DR P.decI zs (n3 P n0)
def n4 (n0 : ℕ) : ℕ := n3 P n0 + sumR P.m (cD P.decI)
def SF (n0 : ℕ) : ℕ → ℕ := SR P.ancs (WF P n0) P.rootI (n4 P n0)
def n5 (n0 : ℕ) : ℕ := n4 P n0 + sumR P.m (cS P.ancs)
def LF (n0 : ℕ) (ρ : ℕ) : ℕ := LR P.m P.rhs (offs (cL P.m P.rhs) (n5 P n0) ρ) ρ
def n6 (n0 : ℕ) : ℕ := n5 P n0 + sumR P.R (cL P.m P.rhs)
def OF (n0 : ℕ) (σ : ℕ) : ℕ := offs (cO P.R) (n6 P n0) σ + 3 * P.R + 2

def playerGI (n0 : ℕ) : List G :=
  stUGI P.uc P.ts P.m n0 ++
  roundsGI P.m P.k P.acts P.a0 P.kids (UF P n0) (UF P n0) P.m (n1 P n0) ++
  vGI P.k P.acts P.a0 (WF P n0) (n2 P n0) ++
  dGI P.m P.decI (VF P n0) (WF P n0) ++
  sGI P.m P.ancs (WF P n0) (DF P zs n0) P.rootI (n4 P n0) ++
  (List.range P.R).flatMap (fun ρ => rowGI P.m zs os P.ra P.rb P.rhs P.rh1 P.rh2 P.XI (SF P n0) ρ
    (offs (cL P.m P.rhs) (n5 P n0) ρ)) ++
  (List.range P.m).flatMap (fun σ => oGI zs os P.ra P.XI P.R (LF P n0) σ (offs (cO P.R) (n6 P n0) σ))

end

theorem stUGI_len (uc : ℕ → ℚ) (ts : ℕ → List (ℚ × ℕ)) (m n : ℕ) :
    (stUGI uc ts m n).length = sumR m (cU ts) := by
  simp only [stUGI, List.length_flatMap, List.length_cons, linGI_len, sumR]
  congr 1; apply List.map_congr_left; intro σ _; simp only [cU]; ring

theorem roundsGI_len (m k : ℕ) (acts : ℕ → List ℕ) (a0 : ℕ → ℕ) (kids : ℕ → List ℕ) (UI WI : ℕ → ℕ)
    (t n : ℕ) : (roundsGI m k acts a0 kids UI WI t n).length = t * cR m k acts kids := by
  simp only [roundsGI, List.length_flatMap, roundG_len, List.map_const', List.length_range,
    List.sum_replicate, smul_eq_mul]

theorem flatMap_len_const {β : Type} (R : ℕ) (f : ℕ → List β) (c : ℕ → ℕ) (h : ∀ ρ, (f ρ).length = c ρ) :
    ((List.range R).flatMap f).length = sumR R c := by
  simp only [List.length_flatMap, sumR, h]

theorem player_eq (Γ : EFG) (i : Fin Γ.n) (X : ℕ → ℕ) (P : PD) (hG : Good Γ i X P) (zs os : ℕ)
    (gs : List Gate) :
    player Γ i zs os X gs = (fun σ => if σ < P.m then OF P gs.length σ else zs,
      gs ++ (playerGI P zs os gs.length).map tg) := by
  obtain ⟨hm, hk, hacts, ha0, hkids, hancs, hdec, hroot, huc, hts, hR, hX⟩ := hG
  have hU := stU_eq Γ i X P.uc P.ts huc hts gs
  have eU : stU Γ i X gs = (fun σ => UF P gs.length σ.val, (gs ++ (stUGI P.uc P.ts P.m gs.length).map tg)) := Prod.ext (funext hU.2) (by rw [hU.1, hm])
  have l1 : (gs ++ (stUGI P.uc P.ts P.m gs.length).map tg).length = n1 P gs.length := by simp [stUGI_len, n1]
  have eR : rounds (Γ.T i) (fun σ => UF P gs.length σ.val) (Γ.T i).m (fun σ => UF P gs.length σ.val) (gs ++ (stUGI P.uc P.ts P.m gs.length).map tg) =
      (fun τ => WF P gs.length τ.val, ((gs ++ (stUGI P.uc P.ts P.m gs.length).map tg) ++ (roundsGI P.m P.k P.acts P.a0 P.kids (UF P gs.length) (UF P gs.length) P.m (n1 P gs.length)).map tg)) := by
    rw [rounds_eq (Γ.T i) P.acts P.a0 P.kids (UF P gs.length) hacts ha0 hkids _ (fun _ => rfl) _ _
      (UF P gs.length) (fun _ => rfl), l1]
    simp only [WF, hm, hk]
  have l2 : ((gs ++ (stUGI P.uc P.ts P.m gs.length).map tg) ++ (roundsGI P.m P.k P.acts P.a0 P.kids (UF P gs.length) (UF P gs.length) P.m (n1 P gs.length)).map tg).length = n2 P gs.length := by
    rw [List.length_append, l1, List.length_map, roundsGI_len]; rfl
  have eV : stV (Γ.T i) (fun τ => WF P gs.length τ.val) ((gs ++ (stUGI P.uc P.ts P.m gs.length).map tg) ++ (roundsGI P.m P.k P.acts P.a0 P.kids (UF P gs.length) (UF P gs.length) P.m (n1 P gs.length)).map tg) = (fun j => VF P gs.length j.val, (((gs ++ (stUGI P.uc P.ts P.m gs.length).map tg) ++ (roundsGI P.m P.k P.acts P.a0 P.kids (UF P gs.length) (UF P gs.length) P.m (n1 P gs.length)).map tg) ++ (vGI P.k P.acts P.a0 (WF P gs.length) (n2 P gs.length)).map tg)) := by
    rw [stV_eq (Γ.T i) P.acts P.a0 hacts ha0 _ (WF P gs.length) (fun _ => rfl), l2, hk]; rfl
  have l3 : (((gs ++ (stUGI P.uc P.ts P.m gs.length).map tg) ++ (roundsGI P.m P.k P.acts P.a0 P.kids (UF P gs.length) (UF P gs.length) P.m (n1 P gs.length)).map tg) ++ (vGI P.k P.acts P.a0 (WF P gs.length) (n2 P gs.length)).map tg).length = n3 P gs.length := by
    rw [List.length_append, l2, List.length_map, vGI_len]; rfl
  have eD : stD (Γ.T i) zs (fun j => VF P gs.length j.val) (fun τ => WF P gs.length τ.val) (((gs ++ (stUGI P.uc P.ts P.m gs.length).map tg) ++ (roundsGI P.m P.k P.acts P.a0 P.kids (UF P gs.length) (UF P gs.length) P.m (n1 P gs.length)).map tg) ++ (vGI P.k P.acts P.a0 (WF P gs.length) (n2 P gs.length)).map tg) =
      (fun τ => DF P zs gs.length τ.val, ((((gs ++ (stUGI P.uc P.ts P.m gs.length).map tg) ++ (roundsGI P.m P.k P.acts P.a0 P.kids (UF P gs.length) (UF P gs.length) P.m (n1 P gs.length)).map tg) ++ (vGI P.k P.acts P.a0 (WF P gs.length) (n2 P gs.length)).map tg) ++ (dGI P.m P.decI (VF P gs.length) (WF P gs.length)).map tg)) := by
    rw [stD_eq (Γ.T i) P.decI hdec zs _ (VF P gs.length) (fun _ => rfl) _ (WF P gs.length) (fun _ => rfl), l3, hm]; rfl
  have l4 : ((((gs ++ (stUGI P.uc P.ts P.m gs.length).map tg) ++ (roundsGI P.m P.k P.acts P.a0 P.kids (UF P gs.length) (UF P gs.length) P.m (n1 P gs.length)).map tg) ++ (vGI P.k P.acts P.a0 (WF P gs.length) (n2 P gs.length)).map tg) ++ (dGI P.m P.decI (VF P gs.length) (WF P gs.length)).map tg).length = n4 P gs.length := by
    rw [List.length_append, l3, List.length_map, dGI_len]; rfl
  have eS : stS (Γ.T i) (fun τ => WF P gs.length τ.val) (fun τ => DF P zs gs.length τ.val) ((((gs ++ (stUGI P.uc P.ts P.m gs.length).map tg) ++ (roundsGI P.m P.k P.acts P.a0 P.kids (UF P gs.length) (UF P gs.length) P.m (n1 P gs.length)).map tg) ++ (vGI P.k P.acts P.a0 (WF P gs.length) (n2 P gs.length)).map tg) ++ (dGI P.m P.decI (VF P gs.length) (WF P gs.length)).map tg) =
      (fun σ => SF P gs.length σ.val, (((((gs ++ (stUGI P.uc P.ts P.m gs.length).map tg) ++ (roundsGI P.m P.k P.acts P.a0 P.kids (UF P gs.length) (UF P gs.length) P.m (n1 P gs.length)).map tg) ++ (vGI P.k P.acts P.a0 (WF P gs.length) (n2 P gs.length)).map tg) ++ (dGI P.m P.decI (VF P gs.length) (WF P gs.length)).map tg) ++ (sGI P.m P.ancs (WF P gs.length) (DF P zs gs.length) P.rootI (n4 P gs.length)).map tg)) := by
    rw [stS_eq (Γ.T i) P.ancs hancs P.rootI hroot _ (WF P gs.length) (fun _ => rfl) _ (DF P zs gs.length) (fun _ => rfl),
      l4, hm]; rfl
  have l5 : (((((gs ++ (stUGI P.uc P.ts P.m gs.length).map tg) ++ (roundsGI P.m P.k P.acts P.a0 P.kids (UF P gs.length) (UF P gs.length) P.m (n1 P gs.length)).map tg) ++ (vGI P.k P.acts P.a0 (WF P gs.length) (n2 P gs.length)).map tg) ++ (dGI P.m P.decI (VF P gs.length) (WF P gs.length)).map tg) ++ (sGI P.m P.ancs (WF P gs.length) (DF P zs gs.length) P.rootI (n4 P gs.length)).map tg).length = n5 P gs.length := by
    rw [List.length_append, l4, List.length_map, sGI_len]; rfl
  have hL := stL_eq P.m zs os P.ra P.rb P.rhs P.rh1 P.rh2 P.XI (SF P gs.length) Γ i hm P.R hR X hX
    (fun σ => SF P gs.length σ.val) (fun _ => rfl) (((((gs ++ (stUGI P.uc P.ts P.m gs.length).map tg) ++ (roundsGI P.m P.k P.acts P.a0 P.kids (UF P gs.length) (UF P gs.length) P.m (n1 P gs.length)).map tg) ++ (vGI P.k P.acts P.a0 (WF P gs.length) (n2 P gs.length)).map tg) ++ (dGI P.m P.decI (VF P gs.length) (WF P gs.length)).map tg) ++ (sGI P.m P.ancs (WF P gs.length) (DF P zs gs.length) P.rootI (n4 P gs.length)).map tg)
  rw [l5] at hL
  have l6 : ((((((gs ++ (stUGI P.uc P.ts P.m gs.length).map tg) ++ (roundsGI P.m P.k P.acts P.a0 P.kids (UF P gs.length) (UF P gs.length) P.m (n1 P gs.length)).map tg) ++ (vGI P.k P.acts P.a0 (WF P gs.length) (n2 P gs.length)).map tg) ++ (dGI P.m P.decI (VF P gs.length) (WF P gs.length)).map tg) ++ (sGI P.m P.ancs (WF P gs.length) (DF P zs gs.length) P.rootI (n4 P gs.length)).map tg) ++ ((List.range P.R).flatMap (fun ρ => rowGI P.m zs os P.ra P.rb P.rhs P.rh1 P.rh2 P.XI (SF P gs.length) ρ (offs (cL P.m P.rhs) (n5 P gs.length) ρ))).map tg).length = n6 P gs.length := by
    rw [List.length_append, l5, List.length_map, flatMap_len_const P.R _ (cL P.m P.rhs)
      (fun ρ => rowGI_len _ _ _ _ _ _ _ _ _ _ ρ _)]; rfl
  have eO := stO_eq zs os P.ra P.rb P.rhs P.rh1 P.rh2 P.XI Γ i P.R hR X hX
    (stL Γ i zs os X (fun σ => SF P gs.length σ.val) (((((gs ++ (stUGI P.uc P.ts P.m gs.length).map tg) ++ (roundsGI P.m P.k P.acts P.a0 P.kids (UF P gs.length) (UF P gs.length) P.m (n1 P gs.length)).map tg) ++ (vGI P.k P.acts P.a0 (WF P gs.length) (n2 P gs.length)).map tg) ++ (dGI P.m P.decI (VF P gs.length) (WF P gs.length)).map tg) ++ (sGI P.m P.ancs (WF P gs.length) (DF P zs gs.length) P.rootI (n4 P gs.length)).map tg)).1 (LF P gs.length) (fun ρ hρ => hL.2 ρ hρ)
    (stL Γ i zs os X (fun σ => SF P gs.length σ.val) (((((gs ++ (stUGI P.uc P.ts P.m gs.length).map tg) ++ (roundsGI P.m P.k P.acts P.a0 P.kids (UF P gs.length) (UF P gs.length) P.m (n1 P gs.length)).map tg) ++ (vGI P.k P.acts P.a0 (WF P gs.length) (n2 P gs.length)).map tg) ++ (dGI P.m P.decI (VF P gs.length) (WF P gs.length)).map tg) ++ (sGI P.m P.ancs (WF P gs.length) (DF P zs gs.length) P.rootI (n4 P gs.length)).map tg)).2
  rw [hL.1, l6] at eO
  simp only [player, bnd]
  rw [eU]; dsimp only
  rw [eR]; dsimp only
  rw [eV]; dsimp only
  rw [eD]; dsimp only
  rw [eS]; dsimp only
  rw [hL.1, eO]
  dsimp only
  simp only [dite_eq_ite, hm, playerGI, OF, List.map_append, List.append_assoc]

def CPl (P : PD) : ℕ := sumR P.m (cU P.ts) + P.m * cR P.m P.k P.acts P.kids + cV P.k P.acts +
  sumR P.m (cD P.decI) + sumR P.m (cS P.ancs) + sumR P.R (cL P.m P.rhs) + sumR P.m (cO P.R)

theorem playerGI_len (P : PD) (zs os n : ℕ) : (playerGI P zs os n).length = CPl P := by
  simp only [playerGI, List.length_append, stUGI_len, roundsGI_len, vGI_len, dGI_len, sGI_len,
    flatMap_len_const P.R _ (cL P.m P.rhs) (fun ρ => rowGI_len _ _ _ _ _ _ _ _ _ _ ρ _),
    flatMap_len_const P.m _ (cO P.R) (fun σ => oGI_len _ _ _ _ _ _ σ _), CPl, cV, sumR]

theorem seqG_input (l : List ℕ) : ∀ n, seqG (fun a _ => [Gate.input a]) (fun _ => 1) l n = l.map Gate.input := by
  induction l with
  | nil => intro n; rfl
  | cons a l ih => intro n; simp [seqG, ih]

def Xin (Γ : EFG) : ℕ → ℕ := (mapB (fun p : ℕ => emit (Gate.input p)) (List.range' 1 Γ.dim) [Gate.const 0]).1

theorem Xin_eq (Γ : EFG) (p : ℕ) (h1 : 1 ≤ p) (h2 : p ≤ Γ.dim) : Xin Γ p = p := by
  have hf : ∀ (a : ℕ) (gs : List Gate), emit (Gate.input a) gs = ((fun _ n => n) a gs.length, gs ++ (fun a _ => [Gate.input a]) a gs.length) :=
    fun _ _ => rfl
  have h := mapB_fst (fun p : ℕ => emit (Gate.input p)) (fun _ n => n) (fun a _ => [Gate.input a]) (fun _ => 1)
    hf (fun _ _ => rfl) (List.range' 1 Γ.dim) [Gate.const 0] List.nodup_range' (p - 1) (by simp; omega)
  simp only [List.getElem_range', List.length_singleton] at h
  unfold Xin
  have e : 1 + 1 * (p - 1) = p := by omega
  rw [e] at h
  rw [h]
  simp [List.map_const', List.length_take]
  omega

def baseP (dim : ℕ) (P : ℕ → PD) (i : ℕ) : ℕ := dim + 2 + sumR i (fun j => CPl (P j))

def genGI (dim n : ℕ) (P : ℕ → PD) : List G :=
  gC 0 :: ((List.range dim).map (fun p => gIn (p + 1)) ++ (gC 1 ::
    (List.range n).flatMap (fun i => playerGI (P i) 0 (dim + 1) (baseP dim P i))))

theorem genB_eq (Γ : EFG) (P : ℕ → PD) (hG : ∀ i : Fin Γ.n, Good Γ i (Xin Γ) (P i.val)) :
    (genB Γ []).2 = (genGI Γ.dim Γ.n P).map tg ∧ (genB Γ []).1.1 = 0 ∧
    ∀ i : Fin Γ.n, (genB Γ []).1.2 i = fun σ => if σ < (P i.val).m then OF (P i.val) (baseP Γ.dim P i.val) σ else 0 := by
  have hf : ∀ (a : ℕ) (gs : List Gate), emit (Gate.input a) gs = ((fun _ n => n) a gs.length, gs ++ (fun a _ => [Gate.input a]) a gs.length) :=
    fun _ _ => rfl
  have hin := mapB_snd (fun p : ℕ => emit (Gate.input p)) (fun _ n => n) (fun a _ => [Gate.input a]) (fun _ => 1)
    hf (fun _ _ => rfl) (List.range' 1 Γ.dim) [Gate.const 0]
  rw [seqG_input] at hin
  have hpl := mapB_finRange Γ.n (fun i : Fin Γ.n => player Γ i 0 (Γ.dim + 1) (Xin Γ))
    (fun i n => fun σ => if σ < (P i.val).m then OF (P i.val) n σ else 0)
    (fun i n => playerGI (P i) 0 (Γ.dim + 1) n) (fun i => CPl (P i))
    (fun i gs => player_eq Γ i (Xin Γ) (P i.val) (hG i) 0 (Γ.dim + 1) gs) (fun i n => playerGI_len _ _ _ _)
    ((mapB (fun p : ℕ => emit (Gate.input p)) (List.range' 1 Γ.dim) [Gate.const 0]).2 ++ [Gate.const 1])
  have hl : ((mapB (fun p : ℕ => emit (Gate.input p)) (List.range' 1 Γ.dim) [Gate.const 0]).2 ++
      [Gate.const 1]).length = Γ.dim + 2 := by
    rw [List.length_append, hin]; simp
  rw [hl] at hpl
  have hos : (mapB (fun p : ℕ => emit (Gate.input p)) (List.range' 1 Γ.dim) [Gate.const 0]).2.length = Γ.dim + 1 := by
    rw [hin]; simp
  refine ⟨?_, ?_, ?_⟩
  · simp only [genB, bnd, emit, List.nil_append, List.length_nil]
    rw [hos]
    show (mapB (fun i : Fin Γ.n => player Γ i 0 (Γ.dim + 1) (Xin Γ)) (List.finRange Γ.n)
      ((mapB (fun p : ℕ => emit (Gate.input p)) (List.range' 1 Γ.dim) [Gate.const 0]).2 ++ [Gate.const 1])).2 = _
    rw [hpl.1, hin]
    simp only [genGI, baseP, sumR, List.map_cons, List.map_append, tg_gC, tg_gIn, List.cons_append,
      List.append_assoc, List.singleton_append, List.nil_append, List.map_map]
    congr 2
    rw [List.range'_eq_map_range]
    simp [Function.comp_def, Nat.add_comm]
  · rfl
  · intro i
    simp only [genB, bnd, emit, List.nil_append, List.length_nil]
    rw [hos]
    show (mapB (fun i : Fin Γ.n => player Γ i 0 (Γ.dim + 1) (Xin Γ)) (List.finRange Γ.n)
      ((mapB (fun p : ℕ => emit (Gate.input p)) (List.range' 1 Γ.dim) [Gate.const 0]).2 ++ [Gate.const 1])).1 i = _
    rw [hpl.2 i]
    rfl

end ProperEqExtensive.PPADRed.CP
end

section
namespace ProperEqExtensive
namespace ALG

abbrev Data := ℕ × List ℕ × List ℕ × List ℚ

def valS (us : List ℚ) (s : List Bool) : ℚ :=
  (((List.range us.length).filter (fun i => s.getD i false)).map (fun i => us.getD i 0)).sum

def bestOf (us : List ℚ) (S : List (List Bool)) (as : List ℕ) : ℕ :=
  (as.find? (fun a => as.all (fun b => decide (valS us (S.getD b []) ≤ valS us (S.getD a []))))).getD 0

def Sstep (p : List ℚ × List (List ℕ) × List (List ℕ)) (S : List (List Bool)) :
    List (List Bool) :=
  (List.range p.1.length).map (fun τ => (List.range p.1.length).map (fun i =>
    i == τ || (p.2.2.getD τ []).any (fun j =>
      (S.getD (bestOf p.1 S (p.2.1.getD j [])) []).getD i false)))

def Astep (p : ℕ × List ℕ) (A : List (List Bool)) : List (List Bool) :=
  (List.range p.2.length).map (fun σ => (List.range p.2.length).map (fun i =>
    i == σ || (σ != p.1 && (A.getD (p.2.getD σ 0) []).getD i false)))

def Xstep (p : ℕ × List (ℕ × ℕ × Bool × ℕ × List (Bool × ℕ))) (X : List (List (Bool × ℕ))) :
    List (List (Bool × ℕ)) :=
  p.2.map (fun t => if t.1 == p.1 then [(false, 0)] else
    if t.2.2.1 then X.getD t.2.1 [] ++ t.2.2.2.2 else [(false, 2 * t.2.2.2.1)])

section
variable (d : Data)

def M : ℕ := d.2.2.2.length
def K : ℕ := d.2.1.length
def decOf (σ : ℕ) : ℕ := d.2.2.1.getD σ 0
def parOf (j : ℕ) : ℕ := d.2.1.getD j 0
def actsL : List (List ℕ) :=
  (List.range (K d)).map (fun j => (List.range (M d)).filter (fun a => decOf d a == j + 1))
def kidsJ : List (List ℕ) :=
  (List.range (M d)).map (fun τ => (List.range (K d)).filter (fun j => parOf d j == τ))
def pseqL : List ℕ :=
  (List.range (M d)).map (fun σ => if decOf d σ = 0 then σ else parOf d (decOf d σ - 1))

def Sf : List (List Bool) := (Sstep (d.2.2.2, actsL d, kidsJ d))^[M d] []
def Wv (τ : ℕ) : ℚ := valS d.2.2.2 ((Sf d).getD τ [])
def bestF (j : ℕ) : ℕ := bestOf d.2.2.2 (Sf d) ((actsL d).getD j [])
def Af : List (List Bool) := (Astep (d.1, pseqL d))^[M d] []
def anc (σ i : ℕ) : Bool := ((Af d).getD σ []).getD i false
def dv (i : ℕ) : ℚ := if decOf d i = 0 then 0 else Wv d (bestF d (decOf d i - 1)) - Wv d i
def Ust (σ : ℕ) : ℚ := Wv d d.1 - (((List.range (M d)).filter (anc d σ)).map (dv d)).sum
def hh (σ : ℕ) : ℕ := ((List.range (M d)).filter (fun i => anc d σ i && i != σ)).length
def ltK (τ σ : ℕ) : Bool :=
  decide (Ust d σ < Ust d τ) || (!decide (Ust d τ < Ust d σ) &&
    (decide (hh d τ < hh d σ) || (decide (hh d τ = hh d σ) && decide (τ < σ))))
def kk (σ : ℕ) : ℕ := ((List.range (M d)).filter (fun τ => ltK d τ σ)).length
def isBest (σ : ℕ) : Bool := decOf d σ != 0 && bestF d (decOf d σ - 1) == σ
def negs (σ : ℕ) : List (Bool × ℕ) :=
  (((actsL d).getD (decOf d σ - 1) []).filter (· != σ)).map (fun b => (true, 2 * kk d b))
def info : List (ℕ × ℕ × Bool × ℕ × List (Bool × ℕ)) :=
  (List.range (M d)).map (fun σ => (σ, (pseqL d).getD σ 0, isBest d σ, kk d σ, negs d σ))
def Xf : List (List (Bool × ℕ)) := (Xstep (d.1, info d))^[M d] []

end

def termQ (t : Bool × ℕ) : ℚ × ℕ := (if t.1 then -1 else 1, t.2)

def decN {k : ℕ} : Option (Fin k) → ℕ
  | none => 0
  | some j => j.val + 1

def dataOf (T : TFDP) (u : Fin T.m → ℚ) : Data :=
  ((T.root : ℕ), List.ofFn (fun j => (T.parent j : ℕ)), List.ofFn (fun σ => decN (T.dec σ)),
    List.ofFn u)

end ALG
end ProperEqExtensive
end

section
namespace ProperEqExtensive.PPADRed.CP
open ProperEqExtensive ProperEqExtensive.PPADRed ProperEqExtensive.ALG

abbrev DD := ℕ × List ALG.Data × List (List ℚ × List ℕ)

section
variable (D : DD)

def pd (i : ℕ) : ALG.Data := D.2.1.getD i default
def nP : ℕ := D.2.1.length
def mP (i : ℕ) : ℕ := M (pd D i)
def kP (i : ℕ) : ℕ := K (pd D i)
def rootP (i : ℕ) : ℕ := (pd D i).1
def offP (i : ℕ) : ℕ := ((List.range i).map (mP D)).sum
def dimP : ℕ := offP D (nP D)
def actsP (i j : ℕ) : List ℕ := (actsL (pd D i)).getD j []
def kidsP (i τ : ℕ) : List ℕ := (kidsJ (pd D i)).getD τ []
def ancsP (i σ : ℕ) : List ℕ := (List.range (mP D i)).filter (anc (pd D i) σ)
def a0P (i j : ℕ) : ℕ := (actsP D i j).headD (rootP D i)
def decP (i σ : ℕ) : ℕ := decOf (pd D i) σ
def parP (i j : ℕ) : ℕ := parOf (pd D i) j
def refB (l τ : ℕ) : Bool :=
  (List.range (mP D l)).all (fun τ' => !(anc (pd D l) τ τ') || decP D l τ' == 0 ||
    τ' == a0P D l (decP D l τ' - 1))
def ucP (i σ : ℕ) : ℚ :=
  ((D.2.2.filter (fun t => t.2.getD i 0 == σ)).map (fun t =>
    if (List.range (nP D)).all (fun l => l == i || refB D l (t.2.getD l 0))
    then -((nP D : ℚ) - 2) * t.1.getD i 0 else 0)).sum
def tsP (i σ : ℕ) : List (ℚ × ℕ) :=
  (D.2.2.filter (fun t => t.2.getD i 0 == σ)).flatMap (fun t =>
    ((List.range (nP D)).filter (fun j => j != i)).map (fun j =>
      (if (List.range (nP D)).all (fun l => l == i || l == j || refB D l (t.2.getD l 0))
        then t.1.getD i 0 else 0, 1 + offP D j + t.2.getD j 0)))
def epsP : ℚ := ((2 : ℚ) ^ ((D.1 + 10) ^ 6))⁻¹
def floorP (i : ℕ) : ℚ := ((2 : ℚ) ^ (((D.1 + 10) ^ 6 + 1) * mP D i))⁻¹
def RP (i : ℕ) : ℕ := 2 + 2 * kP D i + mP D i + mP D i * mP D i
def ind (a b : ℕ) : ℚ := if a = b then 1 else 0
def raP (i ρ l : ℕ) : ℚ :=
  if ρ = 0 then ind l (rootP D i) else
  if ρ = 1 then -ind l (rootP D i) else
  if ρ < 2 + 2 * kP D i then
    (if (ρ - 2) % 2 = 0 then ind l (parP D i ((ρ - 2) / 2)) - ind (decP D i l) ((ρ - 2) / 2 + 1)
     else -(ind l (parP D i ((ρ - 2) / 2)) - ind (decP D i l) ((ρ - 2) / 2 + 1))) else
  if ρ < 2 + 2 * kP D i + mP D i then -ind l (ρ - (2 + 2 * kP D i)) else
  ind l ((ρ - (2 + 2 * kP D i + mP D i)) / mP D i) -
    epsP D * ind l ((ρ - (2 + 2 * kP D i + mP D i)) % mP D i)
def rbP (i ρ : ℕ) : ℚ :=
  if ρ = 0 then 1 else if ρ = 1 then -1 else if ρ < 2 + 2 * kP D i then 0 else
  if ρ < 2 + 2 * kP D i + mP D i then -floorP D i else 0
def rhsP (i ρ : ℕ) : Bool := decide (2 + 2 * kP D i + mP D i ≤ ρ)
def rh1P (i ρ : ℕ) : ℕ := (ρ - (2 + 2 * kP D i + mP D i)) / mP D i
def rh2P (i ρ : ℕ) : ℕ := (ρ - (2 + 2 * kP D i + mP D i)) % mP D i

def PDof (i : ℕ) : PD :=
  ⟨mP D i, kP D i, rootP D i, actsP D i, kidsP D i, ancsP D i, a0P D i, decP D i, ucP D i, tsP D i,
    RP D i, raP D i, rbP D i, rhsP D i, rh1P D i, rh2P D i, fun l => 1 + offP D i + l⟩

end

noncomputable def dOf (Γ : EFG) : DD :=
  (Γ.enc.length, List.ofFn (fun i => dataOf (Γ.T i) (fun _ => 0)),
    Γ.terms.map (fun t => (List.ofFn t.pay, List.ofFn (fun i => (t.seq i : ℕ)))))

end ProperEqExtensive.PPADRed.CP
end

section
namespace ALGP
open Turing.MultiTapeTM
open ProperEqExtensive.ALG

abbrev EQ : List ℚ ↪ List Bool := Turing.MultiTapeTM.encList Encoding.encRat
abbrev ES : List (List Bool) ↪ List Bool := Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits
abbrev EL : List ℕ ↪ List Bool := Turing.MultiTapeTM.encList encUnary
abbrev ELL : List (List ℕ) ↪ List Bool := Turing.MultiTapeTM.encList EL
abbrev PS := List ℚ × List (List ℕ) × List (List ℕ)
abbrev EPS : PS ↪ List Bool := encPair EQ (encPair ELL ELL)
abbrev DE : Data ↪ List Bool := encPair encUnary (encPair EL (encPair EL EQ))
abbrev ET : Bool × ℕ ↪ List Bool := encPair encBool encUnary
abbrev ETL : List (Bool × ℕ) ↪ List Bool := Turing.MultiTapeTM.encList ET
abbrev EIt : ℕ × ℕ × Bool × ℕ × List (Bool × ℕ) ↪ List Bool :=
  encPair encUnary (encPair encUnary (encPair encBool (encPair encUnary ETL)))
abbrev EI : List (ℕ × ℕ × Bool × ℕ × List (Bool × ℕ)) ↪ List Bool := Turing.MultiTapeTM.encList EIt
abbrev EX : List (List (Bool × ℕ)) ↪ List Bool := Turing.MultiTapeTM.encList ETL

section
variable {α : Type} {e : α ↪ List Bool}

theorem valS_pt : ComputableInPolyTime (fun p : List ℚ × List Bool => valS p.1 p.2)
    (encPair EQ Turing.MultiTapeTM.encBits) Encoding.encRat := by
  unfold valS
  fun_prop

@[fun_prop]
theorem valS_pt' {f : α → List ℚ} {g : α → List Bool}
    (hf : ComputableInPolyTime f e EQ) (hg : ComputableInPolyTime g e Turing.MultiTapeTM.encBits) :
    ComputableInPolyTime (fun x => valS (f x) (g x)) e Encoding.encRat := by
  have h1 := valS_pt.comp (hf.prod hg)
  exact h1

theorem bestOf_pt : ComputableInPolyTime (fun p : (List ℚ × List (List Bool)) × List ℕ =>
    bestOf p.1.1 p.1.2 p.2) (encPair (encPair EQ ES) EL) encUnary := by
  unfold bestOf
  fun_prop

@[fun_prop]
theorem bestOf_pt' {f : α → List ℚ} {g : α → List (List Bool)}
    {h : α → List ℕ} (hf : ComputableInPolyTime f e EQ) (hg : ComputableInPolyTime g e ES)
    (hh : ComputableInPolyTime h e EL) :
    ComputableInPolyTime (fun x => bestOf (f x) (g x) (h x)) e encUnary := by
  have h1 := bestOf_pt.comp ((hf.prod hg).prod hh)
  exact h1

def sB (q : PS × List (List Bool)) (j i : ℕ) : Bool :=
  (q.2.getD (bestOf q.1.1 q.2 (q.1.2.1.getD j [])) []).getD i false

theorem sB_pt : ComputableInPolyTime (fun r : ((PS × List (List Bool)) × ℕ) × ℕ => sB r.1.1 r.1.2 r.2)
    (encPair (encPair (encPair EPS ES) encUnary) encUnary) encBool := by
  unfold sB
  fun_prop

@[fun_prop]
theorem sB_pt' {q : α → PS × List (List Bool)} {j i : α → ℕ}
    (hq : ComputableInPolyTime q e (encPair EPS ES)) (hj : ComputableInPolyTime j e encUnary)
    (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x => sB (q x) (j x) (i x)) e encBool := by
  have h1 := sB_pt.comp ((hq.prod hj).prod hi)
  exact h1

def sBit (q : PS × List (List Bool)) (τ i : ℕ) : Bool :=
  i == τ || (q.1.2.2.getD τ []).any (fun j => sB q j i)

theorem sBit_pt : ComputableInPolyTime (fun r : ((PS × List (List Bool)) × ℕ) × ℕ => sBit r.1.1 r.1.2 r.2)
    (encPair (encPair (encPair EPS ES) encUnary) encUnary) encBool := by
  unfold sBit
  fun_prop

@[fun_prop]
theorem sBit_pt' {q : α → PS × List (List Bool)} {j i : α → ℕ}
    (hq : ComputableInPolyTime q e (encPair EPS ES)) (hj : ComputableInPolyTime j e encUnary)
    (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x => sBit (q x) (j x) (i x)) e encBool := by
  have h1 := sBit_pt.comp ((hq.prod hj).prod hi)
  exact h1

theorem Sstep_pt : ComputableInPolyTime
    (fun q : PS × List (List Bool) => Sstep q.1 q.2) (encPair EPS ES) ES := by
  have h : (fun q : PS × List (List Bool) => Sstep q.1 q.2) =
      fun q => (List.range q.1.1.length).map (fun τ =>
        (List.range q.1.1.length).map (fun i => sBit q τ i)) := rfl
  rw [h]
  fun_prop

theorem Astep_pt : ComputableInPolyTime
    (fun q : (ℕ × List ℕ) × List (List Bool) => Astep q.1 q.2)
    (encPair (encPair encUnary EL) ES) ES := by
  unfold Astep
  fun_prop

theorem encList_len_le {β : Type} (enc : β ↪ List Bool) (l : List β) (B : ℕ)
    (h : ∀ a ∈ l, (enc a).length ≤ B) :
    (Turing.MultiTapeTM.encList enc l).length ≤ l.length * (2 * B + 1) := by
  rw [length_encList]
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := h a (by simp)
    have h2 := ih (fun b hb => h b (by simp [hb]))
    nlinarith

theorem M_le (d : Data) : M d ≤ (DE d).length := by
  have h1 : d.2.2.2.length ≤ (EQ d.2.2.2).length := by
    rw [length_encList]
    have : ∀ l : List ℚ, l.length ≤ (l.map fun a => 2 * (Encoding.encRat a).length + 1).sum := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
    exact this _
  unfold M
  simp only [DE, encPair_apply, List.length_append]
  omega

theorem sz_poly (c : ℕ) : PolyBounded (fun d : Data => (DE d).length) (fun d => M d * (c * M d + 1)) :=
  PolyBounded.of_forall_le (c + 1) 2 (fun d => by
    have := M_le d
    have h2 : M d * (c * M d + 1) ≤ (c + 1) * ((DE d).length + 1) ^ 2 := by
      have h3 : M d ≤ (DE d).length + 1 := by omega
      calc M d * (c * M d + 1) ≤ ((DE d).length + 1) * (c * ((DE d).length + 1) + ((DE d).length + 1)) := by
            gcongr; omega
        _ = (c + 1) * ((DE d).length + 1) ^ 2 := by ring
    exact h2)

theorem Sf_pt : ComputableInPolyTime Sf DE ES := by
  have hpar : ComputableInPolyTime (fun d : Data => (d.2.2.2, actsL d, kidsJ d)) DE EPS := by
    unfold actsL kidsJ M K decOf parOf; fun_prop
  have hc : ComputableInPolyTime (fun d : Data => M d) DE encUnary := by unfold M; fun_prop
  have key := ComputableTidilyInPolyTime.iterateWith_spec (encState := ES) hpar.tidy hc.tidy
    (init := fun _ => ([] : List (List Bool))) (ComputableTidilyInPolyTime.const _) Sstep_pt.tidy
    (fun d _ S => S.length ≤ M d ∧ ∀ l ∈ S, l.length ≤ M d)
    (fun d => by simp) (fun d i S _ _ => by
      refine ⟨by simp [Sstep, M], ?_⟩
      intro l hl
      simp only [Sstep, List.mem_map, List.mem_range] at hl
      obtain ⟨τ, _, rfl⟩ := hl
      simp [M])
    (sz_poly 2) (fun d i S _ hS => by
      have := encList_len_le Turing.MultiTapeTM.encBits S (M d) (fun l hl => by simpa using hS.2 l hl)
      calc _ ≤ S.length * (2 * M d + 1) := this
        _ ≤ M d * (2 * M d + 1) := Nat.mul_le_mul_right _ hS.1)
  exact .of_tidy key.1

theorem Af_pt : ComputableInPolyTime Af DE ES := by
  have hpar : ComputableInPolyTime (fun d : Data => (d.1, pseqL d)) DE (encPair encUnary EL) := by
    unfold pseqL M decOf parOf; fun_prop
  have hc : ComputableInPolyTime (fun d : Data => M d) DE encUnary := by unfold M; fun_prop
  have key := ComputableTidilyInPolyTime.iterateWith_spec (encState := ES) hpar.tidy hc.tidy
    (init := fun _ => ([] : List (List Bool))) (ComputableTidilyInPolyTime.const _) Astep_pt.tidy
    (fun d _ S => S.length ≤ M d ∧ ∀ l ∈ S, l.length ≤ M d)
    (fun d => by simp) (fun d i S _ _ => by
      refine ⟨by simp [Astep, pseqL], ?_⟩
      intro l hl
      simp only [Astep, List.mem_map, List.mem_range] at hl
      obtain ⟨τ, _, rfl⟩ := hl
      simp [pseqL])
    (sz_poly 2) (fun d i S _ hS => by
      have := encList_len_le Turing.MultiTapeTM.encBits S (M d) (fun l hl => by simpa using hS.2 l hl)
      calc _ ≤ S.length * (2 * M d + 1) := this
        _ ≤ M d * (2 * M d + 1) := Nat.mul_le_mul_right _ hS.1)
  exact .of_tidy key.1

@[fun_prop]
theorem Sf_pt' {d : α → Data} (hd : ComputableInPolyTime d e DE) :
    ComputableInPolyTime (fun x => Sf (d x)) e ES := by
  have h1 := Sf_pt.comp hd
  exact h1

@[fun_prop]
theorem Af_pt' {d : α → Data} (hd : ComputableInPolyTime d e DE) :
    ComputableInPolyTime (fun x => Af (d x)) e ES := by
  have h1 := Af_pt.comp hd
  exact h1

theorem actsL_pt : ComputableInPolyTime actsL DE ELL := by
  unfold actsL M K decOf; fun_prop

@[fun_prop]
theorem actsL_pt' {d : α → Data} (hd : ComputableInPolyTime d e DE) :
    ComputableInPolyTime (fun x => actsL (d x)) e ELL := by
  have h1 := actsL_pt.comp hd
  exact h1

theorem pseqL_pt : ComputableInPolyTime pseqL DE EL := by
  unfold pseqL M decOf parOf; fun_prop

@[fun_prop]
theorem pseqL_pt' {d : α → Data} (hd : ComputableInPolyTime d e DE) :
    ComputableInPolyTime (fun x => pseqL (d x)) e EL := by
  have h1 := pseqL_pt.comp hd
  exact h1

@[fun_prop]
theorem decOf_pt' {d : α → Data} {i : α → ℕ} (hd : ComputableInPolyTime d e DE)
    (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x => decOf (d x) (i x)) e encUnary := by
  unfold decOf; fun_prop

@[fun_prop]
theorem M_pt' {d : α → Data} (hd : ComputableInPolyTime d e DE) :
    ComputableInPolyTime (fun x => M (d x)) e encUnary := by
  unfold M; fun_prop

theorem Wv_pt : ComputableInPolyTime (fun p : Data × ℕ => Wv p.1 p.2) (encPair DE encUnary)
    Encoding.encRat := by
  unfold Wv; fun_prop

@[fun_prop]
theorem Wv_pt' {d : α → Data} {i : α → ℕ} (hd : ComputableInPolyTime d e DE)
    (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x => Wv (d x) (i x)) e Encoding.encRat := by
  have h1 := Wv_pt.comp (hd.prod hi)
  exact h1

theorem bestF_pt : ComputableInPolyTime (fun p : Data × ℕ => bestF p.1 p.2) (encPair DE encUnary)
    encUnary := by
  unfold bestF; fun_prop

@[fun_prop]
theorem bestF_pt' {d : α → Data} {i : α → ℕ} (hd : ComputableInPolyTime d e DE)
    (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x => bestF (d x) (i x)) e encUnary := by
  have h1 := bestF_pt.comp (hd.prod hi)
  exact h1

theorem anc_pt : ComputableInPolyTime (fun p : (Data × ℕ) × ℕ => anc p.1.1 p.1.2 p.2)
    (encPair (encPair DE encUnary) encUnary) encBool := by
  unfold anc; fun_prop

@[fun_prop]
theorem anc_pt' {d : α → Data} {i j : α → ℕ} (hd : ComputableInPolyTime d e DE)
    (hi : ComputableInPolyTime i e encUnary) (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun x => anc (d x) (i x) (j x)) e encBool := by
  have h1 := anc_pt.comp ((hd.prod hi).prod hj)
  exact h1

theorem dv_pt : ComputableInPolyTime (fun p : Data × ℕ => dv p.1 p.2) (encPair DE encUnary)
    Encoding.encRat := by
  unfold dv; fun_prop

@[fun_prop]
theorem dv_pt' {d : α → Data} {i : α → ℕ} (hd : ComputableInPolyTime d e DE)
    (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x => dv (d x) (i x)) e Encoding.encRat := by
  have h1 := dv_pt.comp (hd.prod hi)
  exact h1

theorem Ust_pt : ComputableInPolyTime (fun p : Data × ℕ => Ust p.1 p.2) (encPair DE encUnary)
    Encoding.encRat := by
  unfold Ust; fun_prop

@[fun_prop]
theorem Ust_pt' {d : α → Data} {i : α → ℕ} (hd : ComputableInPolyTime d e DE)
    (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x => Ust (d x) (i x)) e Encoding.encRat := by
  have h1 := Ust_pt.comp (hd.prod hi)
  exact h1

theorem hh_pt : ComputableInPolyTime (fun p : Data × ℕ => hh p.1 p.2) (encPair DE encUnary)
    encUnary := by
  unfold hh; fun_prop

@[fun_prop]
theorem hh_pt' {d : α → Data} {i : α → ℕ} (hd : ComputableInPolyTime d e DE)
    (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x => hh (d x) (i x)) e encUnary := by
  have h1 := hh_pt.comp (hd.prod hi)
  exact h1

theorem ltK_pt : ComputableInPolyTime (fun p : (Data × ℕ) × ℕ => ltK p.1.1 p.1.2 p.2)
    (encPair (encPair DE encUnary) encUnary) encBool := by
  unfold ltK; fun_prop

@[fun_prop]
theorem ltK_pt' {d : α → Data} {i j : α → ℕ} (hd : ComputableInPolyTime d e DE)
    (hi : ComputableInPolyTime i e encUnary) (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun x => ltK (d x) (i x) (j x)) e encBool := by
  have h1 := ltK_pt.comp ((hd.prod hi).prod hj)
  exact h1

theorem kk_pt : ComputableInPolyTime (fun p : Data × ℕ => kk p.1 p.2) (encPair DE encUnary)
    encUnary := by
  unfold kk; fun_prop

@[fun_prop]
theorem kk_pt' {d : α → Data} {i : α → ℕ} (hd : ComputableInPolyTime d e DE)
    (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x => kk (d x) (i x)) e encUnary := by
  have h1 := kk_pt.comp (hd.prod hi)
  exact h1

theorem isBest_pt : ComputableInPolyTime (fun p : Data × ℕ => isBest p.1 p.2) (encPair DE encUnary)
    encBool := by
  unfold isBest; fun_prop

@[fun_prop]
theorem isBest_pt' {d : α → Data} {i : α → ℕ} (hd : ComputableInPolyTime d e DE)
    (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x => isBest (d x) (i x)) e encBool := by
  have h1 := isBest_pt.comp (hd.prod hi)
  exact h1

theorem negs_pt : ComputableInPolyTime (fun p : Data × ℕ => negs p.1 p.2) (encPair DE encUnary)
    ETL := by
  unfold negs; fun_prop

@[fun_prop]
theorem negs_pt' {d : α → Data} {i : α → ℕ} (hd : ComputableInPolyTime d e DE)
    (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x => negs (d x) (i x)) e ETL := by
  have h1 := negs_pt.comp (hd.prod hi)
  exact h1

theorem info_pt : ComputableInPolyTime info DE EI := by
  unfold info; fun_prop

theorem Xstep_pt : ComputableInPolyTime
    (fun q : (ℕ × List (ℕ × ℕ × Bool × ℕ × List (Bool × ℕ))) × List (List (Bool × ℕ)) =>
      Xstep q.1 q.2) (encPair (encPair encUnary EI) EX) EX := by
  unfold Xstep; fun_prop

theorem kk_le (d : Data) (σ : ℕ) : kk d σ ≤ M d := by
  unfold kk
  exact (List.length_filter_le _ _).trans (by simp)

theorem acts_len (d : Data) (j : ℕ) : ((actsL d).getD j []).length ≤ M d := by
  rw [List.getD_eq_getElem?_getD]
  cases h : (actsL d)[j]? with
  | none => simp
  | some l =>
    have hm := List.mem_of_getElem? h
    simp only [actsL, List.mem_map, List.mem_range] at hm
    obtain ⟨_, _, rfl⟩ := hm
    simpa using (List.length_filter_le _ (List.range (M d)))

theorem info_facts (d : Data) : ∀ t ∈ info d, t.2.2.2.1 ≤ M d ∧ t.2.2.2.2.length ≤ M d ∧
    ∀ s ∈ t.2.2.2.2, s.2 ≤ 2 * M d := by
  intro t ht
  simp only [info, List.mem_map, List.mem_range] at ht
  obtain ⟨σ, _, rfl⟩ := ht
  refine ⟨kk_le d σ, ?_, ?_⟩
  · simp only [negs, List.length_map]
    exact (List.length_filter_le _ _).trans (acts_len d _)
  · intro s hs
    simp only [negs, List.mem_map] at hs
    obtain ⟨b, _, rfl⟩ := hs
    have := kk_le d b
    simp only; omega

theorem Xf_pt : ComputableInPolyTime Xf DE EX := by
  have hpar : ComputableInPolyTime (fun d : Data => (d.1, info d)) DE (encPair encUnary EI) := by
    have := info_pt
    fun_prop
  have hc : ComputableInPolyTime (fun d : Data => M d) DE encUnary := by unfold M; fun_prop
  have hsz : PolyBounded (fun d : Data => (DE d).length)
      (fun d => M d * (2 * ((M d * M d + 1) * (2 * (3 + 2 * M d) + 1)) + 1)) := by
    have hM : PolyBounded (fun d : Data => (DE d).length) (fun d => M d) :=
      PolyBounded.self.mono (fun d => M_le d)
    exact hM.mul (((PolyBounded.const 2).mul (((hM.mul hM).add (PolyBounded.const 1)).mul
      (((PolyBounded.const 2).mul ((PolyBounded.const 3).add ((PolyBounded.const 2).mul hM))).add
        (PolyBounded.const 1)))).add (PolyBounded.const 1))
  have key := ComputableTidilyInPolyTime.iterateWith_spec (encState := EX) hpar.tidy hc.tidy
    (init := fun _ => ([] : List (List (Bool × ℕ)))) (ComputableTidilyInPolyTime.const _) Xstep_pt.tidy
    (fun d i X => X.length ≤ M d ∧ ∀ l ∈ X, l.length ≤ i * M d + 1 ∧ ∀ t ∈ l, t.2 ≤ 2 * M d)
    (fun d => by simp) (fun d i X _ hX => by
      refine ⟨by simp [Xstep, info], ?_⟩
      intro l hl
      simp only [Xstep, List.mem_map] at hl
      obtain ⟨t, ht, rfl⟩ := hl
      obtain ⟨f1, f2, f3⟩ := info_facts d t ht
      split_ifs
      · simp
      · have hg : ((X.getD t.2.1 []).length ≤ i * M d + 1) ∧
            ∀ s ∈ X.getD t.2.1 [], s.2 ≤ 2 * M d := by
          rw [List.getD_eq_getElem?_getD]
          cases h : X[t.2.1]? with
          | none => simp
          | some l => exact hX.2 l (List.mem_of_getElem? h)
        refine ⟨?_, ?_⟩
        · rw [List.length_append]; nlinarith [hg.1]
        · intro s hs
          rcases List.mem_append.1 hs with hs | hs
          · exact hg.2 s hs
          · exact f3 s hs
      · simp only [List.length_cons, List.length_nil, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq]
        exact ⟨by omega, by omega⟩)
    hsz (fun d i X hi hX => by
      have hl : ∀ l ∈ X, (ETL l).length ≤ (M d * M d + 1) * (2 * (3 + 2 * M d) + 1) := by
        intro l hl
        have := encList_len_le ET l (3 + 2 * M d) (fun t ht => by
          have := (hX.2 l hl).2 t ht
          simp only [ET, encPair_apply, List.length_append, length_frame, encBool_apply,
            encUnary_apply, List.length_replicate, List.length_cons, List.length_nil]
          omega)
        refine this.trans (Nat.mul_le_mul_right _ ?_)
        have := (hX.2 l hl).1
        have : i * M d ≤ M d * M d := Nat.mul_le_mul_right _ hi
        omega
      have := encList_len_le ETL X _ hl
      exact this.trans (Nat.mul_le_mul_right _ hX.1))
  exact .of_tidy key.1

end

end ALGP
end

section
namespace ProperEqExtensive.PPADRed.CP
open Turing.MultiTapeTM
open ProperEqExtensive ProperEqExtensive.PPADRed ProperEqExtensive.ALG ALGP

abbrev EL : List ℕ ↪ List Bool := Turing.MultiTapeTM.encList encUnary
abbrev ETm : List ℚ × List ℕ ↪ List Bool := encPair EQ EL
abbrev EDD : DD ↪ List Bool := encPair encUnary (encPair (Turing.MultiTapeTM.encList DE) (Turing.MultiTapeTM.encList ETm))

section
variable {α : Type} {e : α ↪ List Bool}

theorem usum_eq (L : List ℕ) : L.sum = (L.flatMap (fun n => List.replicate n true)).length := by
  induction L with
  | nil => rfl
  | cons a L ih => simp only [List.sum_cons, List.flatMap_cons, List.length_append, List.length_replicate, ih]

@[fun_prop]
theorem usum_pt' {f : α → List ℕ} (hf : ComputableInPolyTime f e EL) :
    ComputableInPolyTime (fun x => (f x).sum) e encUnary := by
  simp only [usum_eq]
  fun_prop

@[fun_prop]
theorem udiv_pt' {f g : α → ℕ} (hf : ComputableInPolyTime f e encUnary) (hg : ComputableInPolyTime g e encUnary) :
    ComputableInPolyTime (fun x => f x / g x) e encUnary :=
  (ComputableInPolyTime.of_tidy ComputableTidilyInPolyTime.unary_div).comp (hf.prod hg)

@[fun_prop]
theorem umod_pt' {f g : α → ℕ} (hf : ComputableInPolyTime f e encUnary) (hg : ComputableInPolyTime g e encUnary) :
    ComputableInPolyTime (fun x => f x % g x) e encUnary :=
  (ComputableInPolyTime.of_tidy ComputableTidilyInPolyTime.unary_mod).comp (hf.prod hg)

@[fun_prop]
theorem pd_pt' {D : α → DD} {i : α → ℕ} (hD : ComputableInPolyTime D e EDD)
    (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x => pd (D x) (i x)) e DE := by
  unfold pd; fun_prop

@[fun_prop]
theorem nP_pt' {D : α → DD} (hD : ComputableInPolyTime D e EDD) :
    ComputableInPolyTime (fun x => nP (D x)) e encUnary := by
  unfold nP; fun_prop

@[fun_prop]
theorem mP_pt' {D : α → DD} {i : α → ℕ} (hD : ComputableInPolyTime D e EDD)
    (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x => mP (D x) (i x)) e encUnary := by
  unfold mP; fun_prop

@[fun_prop]
theorem kP_pt' {D : α → DD} {i : α → ℕ} (hD : ComputableInPolyTime D e EDD)
    (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x => kP (D x) (i x)) e encUnary := by
  unfold kP K; fun_prop

@[fun_prop]
theorem rootP_pt' {D : α → DD} {i : α → ℕ} (hD : ComputableInPolyTime D e EDD)
    (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x => rootP (D x) (i x)) e encUnary := by
  unfold rootP; fun_prop

@[fun_prop]
theorem offP_pt' {D : α → DD} {i : α → ℕ} (hD : ComputableInPolyTime D e EDD)
    (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x => offP (D x) (i x)) e encUnary := by
  unfold offP; fun_prop

@[fun_prop]
theorem kidsJ_pt' {d : α → Data} (hd : ComputableInPolyTime d e DE) :
    ComputableInPolyTime (fun x => kidsJ (d x)) e (Turing.MultiTapeTM.encList EL) := by
  unfold kidsJ M K parOf; fun_prop

@[fun_prop]
theorem parOf_pt' {d : α → Data} {j : α → ℕ} (hd : ComputableInPolyTime d e DE)
    (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun x => parOf (d x) (j x)) e encUnary := by
  unfold parOf; fun_prop

theorem headD_eq (l : List ℕ) (d : ℕ) : l.headD d = if l.isEmpty then d else l.getD 0 0 := by
  cases l <;> rfl

@[fun_prop]
theorem headD_pt' {l : α → List ℕ} {d : α → ℕ} (hl : ComputableInPolyTime l e EL)
    (hd : ComputableInPolyTime d e encUnary) :
    ComputableInPolyTime (fun x => (l x).headD (d x)) e encUnary := by
  simp only [headD_eq]; fun_prop

@[fun_prop]
theorem dimP_pt' {D : α → DD} (hD : ComputableInPolyTime D e EDD) :
    ComputableInPolyTime (fun x => dimP (D x)) e encUnary := by
  unfold dimP; fun_prop

@[fun_prop]
theorem actsP_pt' {D : α → DD} {i : α → ℕ} {j : α → ℕ} (hD : ComputableInPolyTime D e EDD) (hi : ComputableInPolyTime i e encUnary) (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun x => actsP (D x) (i x) (j x)) e EL := by
  unfold actsP; fun_prop

@[fun_prop]
theorem kidsP_pt' {D : α → DD} {i : α → ℕ} {j : α → ℕ} (hD : ComputableInPolyTime D e EDD) (hi : ComputableInPolyTime i e encUnary) (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun x => kidsP (D x) (i x) (j x)) e EL := by
  unfold kidsP; fun_prop

@[fun_prop]
theorem ancsP_pt' {D : α → DD} {i : α → ℕ} {j : α → ℕ} (hD : ComputableInPolyTime D e EDD) (hi : ComputableInPolyTime i e encUnary) (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun x => ancsP (D x) (i x) (j x)) e EL := by
  unfold ancsP; fun_prop

@[fun_prop]
theorem a0P_pt' {D : α → DD} {i : α → ℕ} {j : α → ℕ} (hD : ComputableInPolyTime D e EDD) (hi : ComputableInPolyTime i e encUnary) (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun x => a0P (D x) (i x) (j x)) e encUnary := by
  unfold a0P; fun_prop

@[fun_prop]
theorem decP_pt' {D : α → DD} {i : α → ℕ} {j : α → ℕ} (hD : ComputableInPolyTime D e EDD) (hi : ComputableInPolyTime i e encUnary) (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun x => decP (D x) (i x) (j x)) e encUnary := by
  unfold decP; fun_prop

@[fun_prop]
theorem parP_pt' {D : α → DD} {i : α → ℕ} {j : α → ℕ} (hD : ComputableInPolyTime D e EDD) (hi : ComputableInPolyTime i e encUnary) (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun x => parP (D x) (i x) (j x)) e encUnary := by
  unfold parP; fun_prop

@[fun_prop]
theorem refB_pt' {D : α → DD} {i : α → ℕ} {j : α → ℕ} (hD : ComputableInPolyTime D e EDD) (hi : ComputableInPolyTime i e encUnary) (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun x => refB (D x) (i x) (j x)) e encBool := by
  unfold refB; fun_prop

@[fun_prop]
theorem ucP_pt' {D : α → DD} {i : α → ℕ} {j : α → ℕ} (hD : ComputableInPolyTime D e EDD) (hi : ComputableInPolyTime i e encUnary) (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun x => ucP (D x) (i x) (j x)) e Encoding.encRat := by
  unfold ucP; fun_prop

@[fun_prop]
theorem tsP_pt' {D : α → DD} {i : α → ℕ} {j : α → ℕ} (hD : ComputableInPolyTime D e EDD) (hi : ComputableInPolyTime i e encUnary) (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun x => tsP (D x) (i x) (j x)) e (Turing.MultiTapeTM.encList (encPair Encoding.encRat encUnary)) := by
  unfold tsP; fun_prop

@[fun_prop]
theorem epsP_pt' {D : α → DD} (hD : ComputableInPolyTime D e EDD) :
    ComputableInPolyTime (fun x => epsP (D x)) e Encoding.encRat := by
  unfold epsP; fun_prop

@[fun_prop]
theorem floorP_pt' {D : α → DD} {i : α → ℕ} (hD : ComputableInPolyTime D e EDD) (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x => floorP (D x) (i x)) e Encoding.encRat := by
  unfold floorP; fun_prop

@[fun_prop]
theorem RP_pt' {D : α → DD} {i : α → ℕ} (hD : ComputableInPolyTime D e EDD) (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x => RP (D x) (i x)) e encUnary := by
  unfold RP; fun_prop

@[fun_prop]
theorem ind_pt' {i : α → ℕ} {j : α → ℕ} (hi : ComputableInPolyTime i e encUnary) (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun x => ind (i x) (j x)) e Encoding.encRat := by
  unfold ind; fun_prop

@[fun_prop]
theorem raP_pt' {D : α → DD} {i : α → ℕ} {j : α → ℕ} {k : α → ℕ} (hD : ComputableInPolyTime D e EDD) (hi : ComputableInPolyTime i e encUnary) (hj : ComputableInPolyTime j e encUnary) (hk : ComputableInPolyTime k e encUnary) :
    ComputableInPolyTime (fun x => raP (D x) (i x) (j x) (k x)) e Encoding.encRat := by
  unfold raP; fun_prop

@[fun_prop]
theorem rbP_pt' {D : α → DD} {i : α → ℕ} {j : α → ℕ} (hD : ComputableInPolyTime D e EDD) (hi : ComputableInPolyTime i e encUnary) (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun x => rbP (D x) (i x) (j x)) e Encoding.encRat := by
  unfold rbP; fun_prop

@[fun_prop]
theorem rhsP_pt' {D : α → DD} {i : α → ℕ} {j : α → ℕ} (hD : ComputableInPolyTime D e EDD) (hi : ComputableInPolyTime i e encUnary) (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun x => rhsP (D x) (i x) (j x)) e encBool := by
  unfold rhsP; fun_prop

@[fun_prop]
theorem rh1P_pt' {D : α → DD} {i : α → ℕ} {j : α → ℕ} (hD : ComputableInPolyTime D e EDD) (hi : ComputableInPolyTime i e encUnary) (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun x => rh1P (D x) (i x) (j x)) e encUnary := by
  unfold rh1P; fun_prop

@[fun_prop]
theorem rh2P_pt' {D : α → DD} {i : α → ℕ} {j : α → ℕ} (hD : ComputableInPolyTime D e EDD) (hi : ComputableInPolyTime i e encUnary) (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun x => rh2P (D x) (i x) (j x)) e encUnary := by
  unfold rh2P; fun_prop

end

end ProperEqExtensive.PPADRed.CP
end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace ProperEqExtensive.PPADRed.CP
open Turing.MultiTapeTM
open ProperEqExtensive ProperEqExtensive.PPADRed ProperEqExtensive.ALG ALGP

abbrev EG : G ↪ List Bool := encPair encUnary (encPair Encoding.encRat (encPair encUnary encUnary))
abbrev ELG : List G ↪ List Bool := Turing.MultiTapeTM.encList EG
abbrev ETS : List (ℚ × ℕ) ↪ List Bool := Turing.MultiTapeTM.encList (encPair Encoding.encRat encUnary)

theorem cU_fun (ts : ℕ → List (ℚ × ℕ)) : cU ts = fun σ => 1 + 3 * (ts σ).length := rfl
theorem cA_fun (acts : ℕ → List ℕ) : cA acts = fun j => (acts j).length := rfl
theorem cK_fun (kids : ℕ → List ℕ) : cK kids = fun τ => 3 * (kids τ).length := rfl
theorem cD_fun (decI : ℕ → ℕ) : cD decI = fun τ => if decI τ = 0 then 0 else 1 := rfl
theorem cS_fun (ancs : ℕ → List ℕ) : cS ancs = fun σ => 3 * (ancs σ).length := rfl
theorem cL_fun (m : ℕ) (rhs : ℕ → Bool) : cL m rhs = fun ρ => 4 + 3 * m + (if rhs ρ then 1 else 0) := rfl
theorem cO_fun (R : ℕ) : cO R = fun _ => 3 * R + 3 := rfl

theorem PDof_m (D : DD) (i : ℕ) : (PDof D i).m = mP D i := rfl
theorem PDof_k (D : DD) (i : ℕ) : (PDof D i).k = kP D i := rfl
theorem PDof_rootI (D : DD) (i : ℕ) : (PDof D i).rootI = rootP D i := rfl
theorem PDof_acts (D : DD) (i : ℕ) : (PDof D i).acts = actsP D i := rfl
theorem PDof_kids (D : DD) (i : ℕ) : (PDof D i).kids = kidsP D i := rfl
theorem PDof_ancs (D : DD) (i : ℕ) : (PDof D i).ancs = ancsP D i := rfl
theorem PDof_a0 (D : DD) (i : ℕ) : (PDof D i).a0 = a0P D i := rfl
theorem PDof_decI (D : DD) (i : ℕ) : (PDof D i).decI = decP D i := rfl
theorem PDof_uc (D : DD) (i : ℕ) : (PDof D i).uc = ucP D i := rfl
theorem PDof_ts (D : DD) (i : ℕ) : (PDof D i).ts = tsP D i := rfl
theorem PDof_R (D : DD) (i : ℕ) : (PDof D i).R = RP D i := rfl
theorem PDof_ra (D : DD) (i : ℕ) : (PDof D i).ra = raP D i := rfl
theorem PDof_rb (D : DD) (i : ℕ) : (PDof D i).rb = rbP D i := rfl
theorem PDof_rhs (D : DD) (i : ℕ) : (PDof D i).rhs = rhsP D i := rfl
theorem PDof_rh1 (D : DD) (i : ℕ) : (PDof D i).rh1 = rh1P D i := rfl
theorem PDof_rh2 (D : DD) (i : ℕ) : (PDof D i).rh2 = rh2P D i := rfl
theorem PDof_XI (D : DD) (i : ℕ) : (PDof D i).XI = fun l => 1 + offP D i + l := rfl

theorem roundsR_apply (m k : ℕ) (acts kids : ℕ → List ℕ) (UI WI : ℕ → ℕ) (t n τ : ℕ) :
    roundsR m k acts kids UI WI t n τ = if t = 0 then WI τ else Wafter k acts kids UI (n + (t - 1) * cR m k acts kids) τ := by
  unfold roundsR; split_ifs <;> rfl

theorem roundsGI_eq (m k : ℕ) (acts : ℕ → List ℕ) (a0 : ℕ → ℕ) (kids : ℕ → List ℕ) (UI WI : ℕ → ℕ) (t n : ℕ) :
    roundsGI m k acts a0 kids UI WI t n = (List.range t).flatMap (fun r => roundG m k acts a0 kids UI
      (fun τ => if r = 0 then WI τ else Wafter k acts kids UI (n + (r - 1) * cR m k acts kids) τ)
      (n + r * cR m k acts kids)) := by
  unfold roundsGI
  apply List.flatMap_congr
  intro r _
  congr 1
  funext τ
  split_ifs <;> rfl

section
variable {α : Type} {e : α ↪ List Bool}

@[fun_prop]
theorem linGI_pt' {b : α → ℕ} {ts : α → List (ℚ × ℕ)} {n : α → ℕ} (hb : ComputableInPolyTime b e encUnary)
    (hts : ComputableInPolyTime ts e ETS) (hn : ComputableInPolyTime n e encUnary) :
    ComputableInPolyTime (fun x => linGI (b x) (ts x) (n x)) e ELG := by
  unfold linGI gC gMul gAdd; fun_prop

@[fun_prop]
theorem linRI_pt' {b l n : α → ℕ} (hb : ComputableInPolyTime b e encUnary)
    (hl : ComputableInPolyTime l e encUnary) (hn : ComputableInPolyTime n e encUnary) :
    ComputableInPolyTime (fun x => linRI (b x) (l x) (n x)) e encUnary := by
  unfold linRI; fun_prop

@[fun_prop]
theorem fmaxGI_pt' {b : α → ℕ} {ss : α → List ℕ} {n : α → ℕ} (hb : ComputableInPolyTime b e encUnary)
    (hss : ComputableInPolyTime ss e EL) (hn : ComputableInPolyTime n e encUnary) :
    ComputableInPolyTime (fun x => fmaxGI (b x) (ss x) (n x)) e ELG := by
  unfold fmaxGI gMax; fun_prop

@[fun_prop]
theorem fmaxRI_pt' {b l n : α → ℕ} (hb : ComputableInPolyTime b e encUnary)
    (hl : ComputableInPolyTime l e encUnary) (hn : ComputableInPolyTime n e encUnary) :
    ComputableInPolyTime (fun x => fmaxRI (b x) (l x) (n x)) e encUnary := by
  unfold fmaxRI; fun_prop

@[fun_prop]
theorem UF_pt' {D : α → DD} {i n τ : α → ℕ} (hD : ComputableInPolyTime D e EDD)
    (hi : ComputableInPolyTime i e encUnary) (hn : ComputableInPolyTime n e encUnary)
    (hτ : ComputableInPolyTime τ e encUnary) :
    ComputableInPolyTime (fun x => UF (PDof (D x) (i x)) (n x) (τ x)) e encUnary := by
  simp only [UF, stURI, offs, cU_fun, PDof_m, PDof_k, PDof_rootI, PDof_acts, PDof_kids, PDof_ancs, PDof_a0, PDof_decI, PDof_uc, PDof_ts, PDof_R, PDof_ra, PDof_rb, PDof_rhs, PDof_rh1, PDof_rh2, PDof_XI]; fun_prop

theorem stUGI_pt' {D : α → DD} {i n : α → ℕ} (hD : ComputableInPolyTime D e EDD)
    (hi : ComputableInPolyTime i e encUnary) (hn : ComputableInPolyTime n e encUnary) :
    ComputableInPolyTime (fun x => stUGI (PDof (D x) (i x)).uc (PDof (D x) (i x)).ts (PDof (D x) (i x)).m (n x)) e ELG := by
  simp only [stUGI, offs, cU_fun, PDof, gC]; fun_prop

variable {D : α → DD} {i n : α → ℕ} (hD : ComputableInPolyTime D e EDD)
    (hi : ComputableInPolyTime i e encUnary) (hn : ComputableInPolyTime n e encUnary)
include hD hi hn

@[fun_prop]
theorem n1_pt' : ComputableInPolyTime (fun x => n1 (PDof (D x) (i x)) (n x)) e encUnary := by
  simp only [n1, sumR, cU_fun, PDof_m, PDof_k, PDof_rootI, PDof_acts, PDof_kids, PDof_ancs, PDof_a0, PDof_decI, PDof_uc, PDof_ts, PDof_R, PDof_ra, PDof_rb, PDof_rhs, PDof_rh1, PDof_rh2, PDof_XI]; fun_prop

@[fun_prop]
theorem cR_pt' : ComputableInPolyTime (fun x => cR (mP (D x) (i x)) (kP (D x) (i x))
    (actsP (D x) (i x)) (kidsP (D x) (i x))) e encUnary := by
  simp only [cR, cV, cA_fun, cK_fun, PDof_m, PDof_k, PDof_rootI, PDof_acts, PDof_kids, PDof_ancs, PDof_a0, PDof_decI, PDof_uc, PDof_ts, PDof_R, PDof_ra, PDof_rb, PDof_rhs, PDof_rh1, PDof_rh2, PDof_XI]; fun_prop

@[fun_prop]
theorem cV_pt' : ComputableInPolyTime (fun x => cV (kP (D x) (i x)) (actsP (D x) (i x))) e encUnary := by
  simp only [cV, cA_fun, PDof_m, PDof_k, PDof_rootI, PDof_acts, PDof_kids, PDof_ancs, PDof_a0, PDof_decI, PDof_uc, PDof_ts, PDof_R, PDof_ra, PDof_rb, PDof_rhs, PDof_rh1, PDof_rh2, PDof_XI]; fun_prop

@[fun_prop]
theorem Wafter_pt' {a τ : α → ℕ} (ha : ComputableInPolyTime a e encUnary) (hτ : ComputableInPolyTime τ e encUnary) :
    ComputableInPolyTime (fun x => Wafter (kP (D x) (i x)) (actsP (D x) (i x)) (kidsP (D x) (i x))
      (UF (PDof (D x) (i x)) (n x)) (a x) (τ x)) e encUnary := by
  have h1 := cV_pt' hD hi hn
  simp only [Wafter, Wnext, offs, cK_fun]
  fun_prop

@[fun_prop]
theorem WF_pt' {τ : α → ℕ} (hτ : ComputableInPolyTime τ e encUnary) :
    ComputableInPolyTime (fun x => WF (PDof (D x) (i x)) (n x) (τ x)) e encUnary := by
  have h1 := n1_pt' hD hi hn
  have h2 := cR_pt' hD hi hn
  simp only [WF, roundsR_apply]
  simp only [PDof_m, PDof_k, PDof_rootI, PDof_acts, PDof_kids, PDof_ancs, PDof_a0, PDof_decI, PDof_uc, PDof_ts, PDof_R, PDof_ra, PDof_rb, PDof_rhs, PDof_rh1, PDof_rh2, PDof_XI]
  fun_prop

@[fun_prop]
theorem n2_pt' : ComputableInPolyTime (fun x => n2 (PDof (D x) (i x)) (n x)) e encUnary := by
  have h1 := n1_pt' hD hi hn
  have h2 := cR_pt' hD hi hn
  simp only [n2]; fun_prop

@[fun_prop]
theorem VF_pt' {j : α → ℕ} (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun x => VF (PDof (D x) (i x)) (n x) (j x)) e encUnary := by
  have h1 := n2_pt' hD hi hn
  simp only [VF, VR, offs, cA_fun, PDof_m, PDof_k, PDof_rootI, PDof_acts, PDof_kids, PDof_ancs, PDof_a0, PDof_decI, PDof_uc, PDof_ts, PDof_R, PDof_ra, PDof_rb, PDof_rhs, PDof_rh1, PDof_rh2, PDof_XI]; fun_prop

@[fun_prop]
theorem n3_pt' : ComputableInPolyTime (fun x => n3 (PDof (D x) (i x)) (n x)) e encUnary := by
  have h1 := n2_pt' hD hi hn
  have h2 := cV_pt' hD hi hn
  simp only [n3]; fun_prop

@[fun_prop]
theorem n4_pt' : ComputableInPolyTime (fun x => n4 (PDof (D x) (i x)) (n x)) e encUnary := by
  have h1 := n3_pt' hD hi hn
  simp only [n4, sumR, cD_fun, PDof_m, PDof_k, PDof_rootI, PDof_acts, PDof_kids, PDof_ancs, PDof_a0, PDof_decI, PDof_uc, PDof_ts, PDof_R, PDof_ra, PDof_rb, PDof_rhs, PDof_rh1, PDof_rh2, PDof_XI]; fun_prop

@[fun_prop]
theorem n5_pt' : ComputableInPolyTime (fun x => n5 (PDof (D x) (i x)) (n x)) e encUnary := by
  have h1 := n4_pt' hD hi hn
  simp only [n5, sumR, cS_fun, PDof_m, PDof_k, PDof_rootI, PDof_acts, PDof_kids, PDof_ancs, PDof_a0, PDof_decI, PDof_uc, PDof_ts, PDof_R, PDof_ra, PDof_rb, PDof_rhs, PDof_rh1, PDof_rh2, PDof_XI]; fun_prop

@[fun_prop]
theorem n6_pt' : ComputableInPolyTime (fun x => n6 (PDof (D x) (i x)) (n x)) e encUnary := by
  have h1 := n5_pt' hD hi hn
  simp only [n6, sumR, cL_fun, PDof_m, PDof_k, PDof_rootI, PDof_acts, PDof_kids, PDof_ancs, PDof_a0, PDof_decI, PDof_uc, PDof_ts, PDof_R, PDof_ra, PDof_rb, PDof_rhs, PDof_rh1, PDof_rh2, PDof_XI]; fun_prop

@[fun_prop]
theorem DF_pt' {zs j : α → ℕ} (hzs : ComputableInPolyTime zs e encUnary) (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun x => DF (PDof (D x) (i x)) (zs x) (n x) (j x)) e encUnary := by
  have h1 := n3_pt' hD hi hn
  simp only [DF, DR, offs, cD_fun, PDof_m, PDof_k, PDof_rootI, PDof_acts, PDof_kids, PDof_ancs, PDof_a0, PDof_decI, PDof_uc, PDof_ts, PDof_R, PDof_ra, PDof_rb, PDof_rhs, PDof_rh1, PDof_rh2, PDof_XI]; fun_prop

@[fun_prop]
theorem SF_pt' {j : α → ℕ} (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun x => SF (PDof (D x) (i x)) (n x) (j x)) e encUnary := by
  have h1 := n4_pt' hD hi hn
  simp only [SF, SR, offs, cS_fun, PDof_m, PDof_k, PDof_rootI, PDof_acts, PDof_kids, PDof_ancs, PDof_a0, PDof_decI, PDof_uc, PDof_ts, PDof_R, PDof_ra, PDof_rb, PDof_rhs, PDof_rh1, PDof_rh2, PDof_XI]; fun_prop

@[fun_prop]
theorem LF_pt' {j : α → ℕ} (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun x => LF (PDof (D x) (i x)) (n x) (j x)) e encUnary := by
  have h1 := n5_pt' hD hi hn
  simp only [LF, LR, offs, cL_fun, PDof_m, PDof_k, PDof_rootI, PDof_acts, PDof_kids, PDof_ancs, PDof_a0, PDof_decI, PDof_uc, PDof_ts, PDof_R, PDof_ra, PDof_rb, PDof_rhs, PDof_rh1, PDof_rh2, PDof_XI]; fun_prop

@[fun_prop]
theorem OF_pt' {j : α → ℕ} (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun x => OF (PDof (D x) (i x)) (n x) (j x)) e encUnary := by
  have h1 := n6_pt' hD hi hn
  simp only [OF, offs, cO_fun, PDof_m, PDof_k, PDof_rootI, PDof_acts, PDof_kids, PDof_ancs, PDof_a0, PDof_decI, PDof_uc, PDof_ts, PDof_R, PDof_ra, PDof_rb, PDof_rhs, PDof_rh1, PDof_rh2, PDof_XI]; fun_prop

end

end ProperEqExtensive.PPADRed.CP
end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace ProperEqExtensive.PPADRed.CP
open Turing.MultiTapeTM
open ProperEqExtensive ProperEqExtensive.PPADRed ProperEqExtensive.ALG ALGP

def Wr (P : PD) (n0 r τ : ℕ) : ℕ :=
  if r = 0 then UF P n0 τ else Wafter P.k P.acts P.kids (UF P n0) (n1 P n0 + (r - 1) * cR P.m P.k P.acts P.kids) τ

def rnd (P : PD) (n0 r : ℕ) : List G :=
  vGI P.k P.acts P.a0 (Wr P n0 r) (n1 P n0 + r * cR P.m P.k P.acts P.kids) ++
      wGI P.m P.kids (UF P n0) (VR P.acts P.a0 (Wr P n0 r) (n1 P n0 + r * cR P.m P.k P.acts P.kids))
        (n1 P n0 + r * cR P.m P.k P.acts P.kids + cV P.k P.acts)

theorem roundsGI_Wr (P : PD) (n0 : ℕ) :
    roundsGI P.m P.k P.acts P.a0 P.kids (UF P n0) (UF P n0) P.m (n1 P n0) =
    (List.range P.m).flatMap (rnd P n0) := by
  rw [roundsGI_eq]
  rfl

def rowE (P : PD) (zs os n0 ρ : ℕ) : List G :=
  rowGI P.m zs os P.ra P.rb P.rhs P.rh1 P.rh2 P.XI (SF P n0) ρ (offs (cL P.m P.rhs) (n5 P n0) ρ)
def oE (P : PD) (zs os n0 σ : ℕ) : List G := oGI zs os P.ra P.XI P.R (LF P n0) σ (offs (cO P.R) (n6 P n0) σ)

theorem playerGI_split (P : PD) (zs os n0 : ℕ) : playerGI P zs os n0 =
    stUGI P.uc P.ts P.m n0 ++ (List.range P.m).flatMap (rnd P n0) ++
    vGI P.k P.acts P.a0 (WF P n0) (n2 P n0) ++ dGI P.m P.decI (VF P n0) (WF P n0) ++
    sGI P.m P.ancs (WF P n0) (DF P zs n0) P.rootI (n4 P n0) ++
    (List.range P.R).flatMap (rowE P zs os n0) ++ (List.range P.m).flatMap (oE P zs os n0) := by
  rw [playerGI, roundsGI_Wr]; rfl

section
variable {α : Type} {e : α ↪ List Bool}
variable {D : α → DD} {i n : α → ℕ} (hD : ComputableInPolyTime D e EDD)
    (hi : ComputableInPolyTime i e encUnary) (hn : ComputableInPolyTime n e encUnary)
include hD hi hn

@[fun_prop]
theorem Wr_pt' {r τ : α → ℕ} (hr : ComputableInPolyTime r e encUnary) (hτ : ComputableInPolyTime τ e encUnary) :
    ComputableInPolyTime (fun x => Wr (PDof (D x) (i x)) (n x) (r x) (τ x)) e encUnary := by
  have h1 := n1_pt' hD hi hn
  have h2 := cR_pt' hD hi hn
  simp only [Wr, PDof_m, PDof_k, PDof_rootI, PDof_acts, PDof_kids, PDof_ancs, PDof_a0, PDof_decI, PDof_uc, PDof_ts, PDof_R, PDof_ra, PDof_rb, PDof_rhs, PDof_rh1, PDof_rh2, PDof_XI]
  fun_prop

@[fun_prop]
theorem VRr_pt' {r a j : α → ℕ} (hr : ComputableInPolyTime r e encUnary) (ha : ComputableInPolyTime a e encUnary)
    (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun x => VR (actsP (D x) (i x)) (a0P (D x) (i x)) (Wr (PDof (D x) (i x)) (n x) (r x)) (a x) (j x))
      e encUnary := by
  simp only [VR, offs, cA_fun]
  fun_prop

@[fun_prop]
theorem vGIr_pt' {r a : α → ℕ} (hr : ComputableInPolyTime r e encUnary) (ha : ComputableInPolyTime a e encUnary) :
    ComputableInPolyTime (fun x => vGI (kP (D x) (i x)) (actsP (D x) (i x)) (a0P (D x) (i x))
      (Wr (PDof (D x) (i x)) (n x) (r x)) (a x)) e ELG := by
  simp only [vGI, offs, cA_fun]
  fun_prop

@[fun_prop]
theorem wGIr_pt' {r a b : α → ℕ} (hr : ComputableInPolyTime r e encUnary) (ha : ComputableInPolyTime a e encUnary)
    (hb : ComputableInPolyTime b e encUnary) :
    ComputableInPolyTime (fun x => wGI (mP (D x) (i x)) (kidsP (D x) (i x)) (UF (PDof (D x) (i x)) (n x))
      (VR (actsP (D x) (i x)) (a0P (D x) (i x)) (Wr (PDof (D x) (i x)) (n x) (r x)) (a x)) (b x)) e ELG := by
  simp only [wGI, offs, cK_fun, gC]
  fun_prop

@[fun_prop]
theorem rnd_pt' {r : α → ℕ} (hr : ComputableInPolyTime r e encUnary) :
    ComputableInPolyTime (fun x => rnd (PDof (D x) (i x)) (n x) (r x)) e ELG := by
  have h1 := n1_pt' hD hi hn
  have h2 := cR_pt' hD hi hn
  have h3 := cV_pt' hD hi hn
  simp only [rnd, PDof_m, PDof_k, PDof_acts, PDof_a0, PDof_kids]
  fun_prop

theorem roundsP_pt : ComputableInPolyTime (fun x => roundsGI (PDof (D x) (i x)).m (PDof (D x) (i x)).k
    (PDof (D x) (i x)).acts (PDof (D x) (i x)).a0 (PDof (D x) (i x)).kids (UF (PDof (D x) (i x)) (n x))
    (UF (PDof (D x) (i x)) (n x)) (PDof (D x) (i x)).m (n1 (PDof (D x) (i x)) (n x))) e ELG := by
  have h1 := n1_pt' hD hi hn
  have h2 := cR_pt' hD hi hn
  have h3 := cV_pt' hD hi hn
  simp only [roundsGI_Wr]
  simp only [PDof_m, PDof_k, PDof_acts, PDof_a0, PDof_kids]
  fun_prop

theorem vF_pt : ComputableInPolyTime (fun x => vGI (PDof (D x) (i x)).k (PDof (D x) (i x)).acts (PDof (D x) (i x)).a0
    (WF (PDof (D x) (i x)) (n x)) (n2 (PDof (D x) (i x)) (n x))) e ELG := by
  have h1 := n2_pt' hD hi hn
  simp only [vGI, offs, cA_fun, PDof_m, PDof_k, PDof_rootI, PDof_acts, PDof_kids, PDof_ancs, PDof_a0, PDof_decI, PDof_uc, PDof_ts, PDof_R, PDof_ra, PDof_rb, PDof_rhs, PDof_rh1, PDof_rh2, PDof_XI]
  fun_prop

theorem dF_pt : ComputableInPolyTime (fun x => dGI (PDof (D x) (i x)).m (PDof (D x) (i x)).decI
    (VF (PDof (D x) (i x)) (n x)) (WF (PDof (D x) (i x)) (n x))) e ELG := by
  simp only [dGI, gSub, PDof_m, PDof_k, PDof_rootI, PDof_acts, PDof_kids, PDof_ancs, PDof_a0, PDof_decI, PDof_uc, PDof_ts, PDof_R, PDof_ra, PDof_rb, PDof_rhs, PDof_rh1, PDof_rh2, PDof_XI]
  fun_prop

theorem sF_pt {zs : α → ℕ} (hzs : ComputableInPolyTime zs e encUnary) :
    ComputableInPolyTime (fun x => sGI (PDof (D x) (i x)).m (PDof (D x) (i x)).ancs
    (WF (PDof (D x) (i x)) (n x)) (DF (PDof (D x) (i x)) (zs x) (n x)) (PDof (D x) (i x)).rootI
    (n4 (PDof (D x) (i x)) (n x))) e ELG := by
  have h1 := n4_pt' hD hi hn
  simp only [sGI, offs, cS_fun, gC, PDof_m, PDof_k, PDof_rootI, PDof_acts, PDof_kids, PDof_ancs, PDof_a0, PDof_decI, PDof_uc, PDof_ts, PDof_R, PDof_ra, PDof_rb, PDof_rhs, PDof_rh1, PDof_rh2, PDof_XI]
  fun_prop

@[fun_prop]
theorem rowMap_pt' {ρ : α → ℕ} (hρ : ComputableInPolyTime ρ e encUnary) :
    ComputableInPolyTime (fun x => (List.range (mP (D x) (i x))).map (fun l => (raP (D x) (i x) (ρ x) l,
      1 + offP (D x) (i x) + l))) e ETS := by
  fun_prop

def rowG' (zs os : ℕ) (rb : ℚ) (ts : List (ℚ × ℕ)) (m : ℕ) (rhs : Bool) (s1 s2 o : ℕ) : List G :=
  gC (-rb) :: (linGI o ts (o + 1) ++ (gMax (linRI o m (o + 1)) zs ::
    ((if rhs then [gSub s2 s1] else []) ++
      [gMax (if rhs then o + 2 + 3 * m else os) zs, gMin (o + 2 + 3 * m + (if rhs then 1 else 0)) (o + 1 + 3 * m)])))

theorem rowE_eq (P : PD) (zs os n0 ρ : ℕ) : rowE P zs os n0 ρ =
    rowG' zs os (P.rb ρ) ((List.range P.m).map (fun l => (P.ra ρ l, P.XI l))) P.m (P.rhs ρ)
      (SF P n0 (P.rh1 ρ)) (SF P n0 (P.rh2 ρ)) (offs (cL P.m P.rhs) (n5 P n0) ρ) := rfl

@[fun_prop]
theorem rowG'_pt' {zs os m s1 s2 o : α → ℕ} {rb : α → ℚ} {ts : α → List (ℚ × ℕ)} {rhs : α → Bool}
    (hzs : ComputableInPolyTime zs e encUnary) (hos : ComputableInPolyTime os e encUnary)
    (hrb : ComputableInPolyTime rb e Encoding.encRat) (hts : ComputableInPolyTime ts e ETS)
    (hm : ComputableInPolyTime m e encUnary) (hrhs : ComputableInPolyTime rhs e encBool)
    (hs1 : ComputableInPolyTime s1 e encUnary) (hs2 : ComputableInPolyTime s2 e encUnary)
    (ho : ComputableInPolyTime o e encUnary) :
    ComputableInPolyTime (fun x => rowG' (zs x) (os x) (rb x) (ts x) (m x) (rhs x) (s1 x) (s2 x) (o x)) e ELG := by
  unfold rowG' gC gMax gSub gMin
  fun_prop

@[fun_prop]
theorem offL_pt' {ρ : α → ℕ} (hρ : ComputableInPolyTime ρ e encUnary) :
    ComputableInPolyTime (fun x => offs (cL (PDof (D x) (i x)).m (PDof (D x) (i x)).rhs) (n5 (PDof (D x) (i x)) (n x)) (ρ x))
      e encUnary := by
  have h1 := n5_pt' hD hi hn
  simp only [offs, cL_fun, PDof_m, PDof_rhs]
  fun_prop

@[fun_prop]
theorem rowE_pt' {zs os ρ : α → ℕ} (hzs : ComputableInPolyTime zs e encUnary) (hos : ComputableInPolyTime os e encUnary)
    (hρ : ComputableInPolyTime ρ e encUnary) :
    ComputableInPolyTime (fun x => rowE (PDof (D x) (i x)) (zs x) (os x) (n x) (ρ x)) e ELG := by
  have h1 := offL_pt' hD hi hn hρ
  have h2 := rowMap_pt' hD hi hn hρ
  have h3 : ComputableInPolyTime (fun x => (PDof (D x) (i x)).rb (ρ x)) e Encoding.encRat := by
    simp only [PDof_rb]; fun_prop
  have h4 : ComputableInPolyTime (fun x => (PDof (D x) (i x)).rhs (ρ x)) e encBool := by
    simp only [PDof_rhs]; fun_prop
  have h5 : ComputableInPolyTime (fun x => SF (PDof (D x) (i x)) (n x) ((PDof (D x) (i x)).rh1 (ρ x))) e encUnary := by
    simp only [PDof_rh1]; fun_prop
  have h6 : ComputableInPolyTime (fun x => SF (PDof (D x) (i x)) (n x) ((PDof (D x) (i x)).rh2 (ρ x))) e encUnary := by
    simp only [PDof_rh2]; fun_prop
  have h7 : ComputableInPolyTime (fun x => (List.range (PDof (D x) (i x)).m).map
      (fun l => ((PDof (D x) (i x)).ra (ρ x) l, (PDof (D x) (i x)).XI l))) e ETS := by
    simp only [PDof_m, PDof_ra, PDof_XI]; exact h2
  have h8 : ComputableInPolyTime (fun x => (PDof (D x) (i x)).m) e encUnary := by
    simp only [PDof_m]; fun_prop
  exact rowG'_pt' hD hi hn hzs hos h3 h7 h8 h4 h5 h6 h1

def oG' (zs os : ℕ) (ts : List (ℚ × ℕ)) (xi R o : ℕ) : List G :=
  linGI zs ts o ++ [gSub xi (linRI zs R o), gMin (o + 3 * R) os, gMax (o + 3 * R + 1) zs]

theorem oE_eq (P : PD) (zs os n0 σ : ℕ) : oE P zs os n0 σ =
    oG' zs os ((List.range P.R).map (fun ρ => (P.ra ρ σ, LF P n0 ρ))) (P.XI σ) P.R
      (offs (cO P.R) (n6 P n0) σ) := rfl

@[fun_prop]
theorem oG'_pt' {zs os xi R o : α → ℕ} {ts : α → List (ℚ × ℕ)}
    (hzs : ComputableInPolyTime zs e encUnary) (hos : ComputableInPolyTime os e encUnary)
    (hts : ComputableInPolyTime ts e ETS) (hxi : ComputableInPolyTime xi e encUnary)
    (hR : ComputableInPolyTime R e encUnary) (ho : ComputableInPolyTime o e encUnary) :
    ComputableInPolyTime (fun x => oG' (zs x) (os x) (ts x) (xi x) (R x) (o x)) e ELG := by
  unfold oG' gSub gMin gMax
  fun_prop

@[fun_prop]
theorem oMap_pt' {σ : α → ℕ} (hσ : ComputableInPolyTime σ e encUnary) :
    ComputableInPolyTime (fun x => (List.range (RP (D x) (i x))).map (fun ρ => (raP (D x) (i x) ρ (σ x),
      LF (PDof (D x) (i x)) (n x) ρ))) e ETS := by
  fun_prop

@[fun_prop]
theorem offO_pt' {σ : α → ℕ} (hσ : ComputableInPolyTime σ e encUnary) :
    ComputableInPolyTime (fun x => offs (cO (PDof (D x) (i x)).R) (n6 (PDof (D x) (i x)) (n x)) (σ x)) e encUnary := by
  have h1 := n6_pt' hD hi hn
  simp only [offs, cO_fun, PDof_R]
  fun_prop

@[fun_prop]
theorem oE_pt' {zs os σ : α → ℕ} (hzs : ComputableInPolyTime zs e encUnary) (hos : ComputableInPolyTime os e encUnary)
    (hσ : ComputableInPolyTime σ e encUnary) :
    ComputableInPolyTime (fun x => oE (PDof (D x) (i x)) (zs x) (os x) (n x) (σ x)) e ELG := by
  have h1 := offO_pt' hD hi hn hσ
  have h2 := oMap_pt' hD hi hn hσ
  have h7 : ComputableInPolyTime (fun x => (List.range (PDof (D x) (i x)).R).map
      (fun ρ => ((PDof (D x) (i x)).ra ρ (σ x), LF (PDof (D x) (i x)) (n x) ρ))) e ETS := by
    simp only [PDof_R, PDof_ra]; exact h2
  have h3 : ComputableInPolyTime (fun x => (PDof (D x) (i x)).XI (σ x)) e encUnary := by
    simp only [PDof_XI]; fun_prop
  have h4 : ComputableInPolyTime (fun x => (PDof (D x) (i x)).R) e encUnary := by
    simp only [PDof_R]; fun_prop
  exact oG'_pt' hD hi hn hzs hos h7 h3 h4 h1

theorem rowsF_pt {zs os : α → ℕ} (hzs : ComputableInPolyTime zs e encUnary) (hos : ComputableInPolyTime os e encUnary) :
    ComputableInPolyTime (fun x => (List.range (RP (D x) (i x))).flatMap
      (rowE (PDof (D x) (i x)) (zs x) (os x) (n x))) e ELG := by
  fun_prop

theorem outsF_pt {zs os : α → ℕ} (hzs : ComputableInPolyTime zs e encUnary) (hos : ComputableInPolyTime os e encUnary) :
    ComputableInPolyTime (fun x => (List.range (mP (D x) (i x))).flatMap
      (oE (PDof (D x) (i x)) (zs x) (os x) (n x))) e ELG := by
  fun_prop

@[fun_prop]
theorem playerGI_pt {zs os : α → ℕ} (hzs : ComputableInPolyTime zs e encUnary) (hos : ComputableInPolyTime os e encUnary) :
    ComputableInPolyTime (fun x => playerGI (PDof (D x) (i x)) (zs x) (os x) (n x)) e ELG := by
  have h1 := stUGI_pt' hD hi hn
  have h2 := roundsP_pt hD hi hn
  have h3 := vF_pt hD hi hn
  have h4 := dF_pt hD hi hn
  have h5 := sF_pt hD hi hn hzs
  have h6 := rowsF_pt hD hi hn hzs hos
  have h7 := outsF_pt hD hi hn hzs hos
  simp only [roundsGI_Wr] at h2
  simp only [playerGI_split]
  open ComputableInPolyTime in
  exact listAppend' (listAppend' (listAppend' (listAppend' (listAppend' (listAppend' h1 h2) h3) h4) h5) h6) h7

end

end ProperEqExtensive.PPADRed.CP
end

section
namespace ProperEqExtensive.L54G.P
open ProperEqExtensive ProperEqExtensive.PPADRed ProperEqExtensive.PPADRed.CP

def powGI (acc e k n : ℕ) : List G :=
  (List.range k).map (fun j => gMul (if j = 0 then acc else n + j - 1) e)
def powRI (acc k n : ℕ) : ℕ := if k = 0 then acc else n + k - 1

theorem powGI_len (acc e k n : ℕ) : (powGI acc e k n).length = k := by simp [powGI]

theorem powGI_succ (acc e k n : ℕ) : powGI acc e (k + 1) n = gMul acc e :: powGI n e k (n + 1) := by
  simp only [powGI, List.range_succ_eq_map, List.map_cons, List.map_map, if_pos]
  congr 1
  apply List.map_congr_left
  intro j _
  simp only [Function.comp, gMul]
  rw [if_neg (Nat.succ_ne_zero j)]
  split_ifs with h
  · subst h; rfl
  · simp only [Prod.mk.injEq, true_and, and_true]; omega

theorem powB_eq (e : ℕ) : ∀ (k acc : ℕ) (gs : List Gate),
    L54G.powB e acc k gs = (powRI acc k gs.length, gs ++ (powGI acc e k gs.length).map tg) := by
  intro k
  induction k with
  | zero => intro acc gs; simp [L54G.powB, powRI, powGI]
  | succ k ih =>
    intro acc gs
    simp only [L54G.powB, bnd, emit]
    rw [ih, powGI_succ]
    simp only [List.length_append, List.length_cons, List.length_nil, List.map_cons, tg_gMul,
      List.append_assoc, List.singleton_append]
    refine Prod.ext ?_ rfl
    simp only [powRI, if_neg (Nat.succ_ne_zero k)]
    split_ifs <;> omega

def prodGI (acc : ℕ) (ss : List ℕ) (n : ℕ) : List G :=
  (List.range ss.length).map (fun j => gMul (if j = 0 then acc else n + j - 1) (ss.getD j 0))

theorem prodGI_len (acc : ℕ) (ss : List ℕ) (n : ℕ) : (prodGI acc ss n).length = ss.length := by
  simp [prodGI]

theorem prodGI_cons (acc s : ℕ) (ss : List ℕ) (n : ℕ) :
    prodGI acc (s :: ss) n = gMul acc s :: prodGI n ss (n + 1) := by
  simp only [prodGI, List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, if_pos,
    List.getD_cons_zero]
  congr 1
  apply List.map_congr_left
  intro j _
  simp only [Function.comp, gMul, List.getD_cons_succ]
  rw [if_neg (Nat.succ_ne_zero j)]
  split_ifs with h
  · subst h; rfl
  · simp only [Prod.mk.injEq, true_and, and_true]; omega

theorem prodB_eq (ss : List ℕ) : ∀ (acc : ℕ) (gs : List Gate),
    L54G.prodB acc ss gs = (powRI acc ss.length gs.length, gs ++ (prodGI acc ss gs.length).map tg) := by
  induction ss with
  | nil => intro acc gs; simp [L54G.prodB, powRI, prodGI]
  | cons s ss ih =>
    intro acc gs
    simp only [L54G.prodB, bnd, emit]
    rw [ih, prodGI_cons]
    simp only [List.length_append, List.length_cons, List.length_nil, List.map_cons, tg_gMul,
      List.append_assoc, List.singleton_append]
    refine Prod.ext ?_ rfl
    simp only [powRI, if_neg (Nat.succ_ne_zero _)]
    split_ifs <;> omega

def tlen (x : ℚ × List ℕ) : ℕ := x.2.length + 3
def toff (tl : List (ℚ × List ℕ)) (n j : ℕ) : ℕ :=
  n + ((List.range j).map (fun j' => tlen (tl.getD j' (0, [])))).sum
def termGI (a os : ℕ) (x : ℚ × List ℕ) (o : ℕ) : List G :=
  prodGI os x.2 o ++ [gC x.1, gMul (o + x.2.length) (powRI os x.2.length o), gAdd a (o + x.2.length + 1)]
def termsGI (acc os : ℕ) (tl : List (ℚ × List ℕ)) (n : ℕ) : List G :=
  (List.range tl.length).flatMap (fun j =>
    termGI (if j = 0 then acc else toff tl n j - 1) os (tl.getD j (0, [])) (toff tl n j))
def termsRI (acc : ℕ) (tl : List (ℚ × List ℕ)) (n : ℕ) : ℕ :=
  if tl.length = 0 then acc else toff tl n tl.length - 1

theorem termGI_len (a os : ℕ) (x : ℚ × List ℕ) (o : ℕ) : (termGI a os x o).length = tlen x := by
  simp [termGI, prodGI_len, tlen]

theorem sum_range_getD {β : Type} (tl : List β) (d : β) (f : β → ℕ) :
    ((List.range tl.length).map (fun j => f (tl.getD j d))).sum = (tl.map f).sum := by
  congr 1
  apply List.ext_getElem
  · simp
  · intro q h1 h2
    have hq : q < tl.length := by simpa using h2
    simp [List.getD_eq_getElem?_getD, hq]

theorem termsGI_len (acc os : ℕ) (tl : List (ℚ × List ℕ)) (n : ℕ) :
    (termsGI acc os tl n).length = (tl.map tlen).sum := by
  simp only [termsGI, List.length_flatMap, termGI_len]
  exact sum_range_getD tl (0, []) tlen

theorem toff_cons (x : ℚ × List ℕ) (tl : List (ℚ × List ℕ)) (n j : ℕ) :
    toff (x :: tl) n (j + 1) = toff tl (n + tlen x) j := by
  simp only [toff, List.range_succ_eq_map, List.map_cons, List.map_map, List.sum_cons, List.getD_cons_zero]
  simp only [Function.comp_def, List.getD_cons_succ]
  ring

theorem toff_zero (tl : List (ℚ × List ℕ)) (n : ℕ) : toff tl n 0 = n := by simp [toff]

theorem termsGI_cons (acc os : ℕ) (x : ℚ × List ℕ) (tl : List (ℚ × List ℕ)) (n : ℕ) :
    termsGI acc os (x :: tl) n = termGI acc os x n ++ termsGI (n + tlen x - 1) os tl (n + tlen x) := by
  unfold termsGI
  rw [List.length_cons, flatMap_range_succ]
  simp only [if_pos, toff_zero, List.getD_cons_zero]
  congr 1
  apply List.flatMap_congr
  intro j _
  rw [if_neg (Nat.succ_ne_zero j), toff_cons, List.getD_cons_succ]
  congr 1
  split_ifs with h
  · subst h; rw [toff_zero]
  · rfl

theorem termsRI_cons (acc : ℕ) (x : ℚ × List ℕ) (tl : List (ℚ × List ℕ)) (n : ℕ) :
    termsRI acc (x :: tl) n = termsRI (n + tlen x - 1) tl (n + tlen x) := by
  simp only [termsRI, List.length_cons, Nat.add_one_ne_zero, if_false, toff_cons]
  split_ifs with h
  · rw [h, toff_zero]
  · rfl

theorem termsB_eq (Γ : EFG) (i : Fin Γ.n) (os : ℕ) (X : ℕ → ℕ) :
    ∀ (ts : List (EFGTerm Γ.n Γ.T)) (acc : ℕ) (gs : List Gate),
    L54G.termsB Γ i os X acc ts gs =
      (termsRI acc (ts.map (fun t => (t.pay i, ((List.finRange Γ.n).filter (fun l => l ≠ i)).map
        (fun l => X (xslot Γ l (t.seq l)))))) gs.length,
       gs ++ (termsGI acc os (ts.map (fun t => (t.pay i, ((List.finRange Γ.n).filter (fun l => l ≠ i)).map
        (fun l => X (xslot Γ l (t.seq l)))))) gs.length).map tg) := by
  intro ts
  induction ts with
  | nil => intro acc gs; simp [L54G.termsB, termsRI, termsGI]
  | cons t ts ih =>
    intro acc gs
    simp only [L54G.termsB, bnd, prodB_eq, lin, mulc, emit]
    rw [ih]
    simp only [List.map_cons, termsGI_cons, termsRI_cons, List.length_append, List.length_map,
      prodGI_len, List.length_singleton, tlen, List.length_nil]
    simp only [termGI, List.map_append, List.append_assoc, List.map_cons, List.map_nil, tg_gC, tg_gMul,
      tg_gAdd, List.length_map, List.singleton_append, List.cons_append, List.nil_append]
    generalize ((List.finRange Γ.n).filter (fun l => decide (l ≠ i))).length = L
    have e1 : gs.length + (L + 3) - 1 = gs.length + L + 1 + 1 := by omega
    have e2 : gs.length + (L + 3) = gs.length + L + 1 + 1 + 1 := by omega
    rw [e1, e2]

def cUg (TL : ℕ → List (ℚ × List ℕ)) (σ : ℕ) : ℕ := ((TL σ).map tlen).sum
def stUgGI (TL : ℕ → List (ℚ × List ℕ)) (zs os m n : ℕ) : List G :=
  (List.range m).flatMap (fun σ => termsGI zs os (TL σ) (offs (cUg TL) n σ))
def stUgRI (TL : ℕ → List (ℚ × List ℕ)) (zs n σ : ℕ) : ℕ := termsRI zs (TL σ) (offs (cUg TL) n σ)

theorem stUg_eq (Γ : EFG) (i : Fin Γ.n) (zs os : ℕ) (X : ℕ → ℕ) (TL : ℕ → List (ℚ × List ℕ))
    (h : ∀ σ : Fin (Γ.T i).m, (Γ.terms.filter (fun t => t.seq i = σ)).map (fun t => (t.pay i,
      ((List.finRange Γ.n).filter (fun l => l ≠ i)).map (fun l => X (xslot Γ l (t.seq l))))) = TL σ.val)
    (gs : List Gate) :
    L54G.stUg Γ i zs os X gs = (fun σ => stUgRI TL zs gs.length σ.val,
      gs ++ (stUgGI TL zs os (Γ.T i).m gs.length).map tg) := by
  have hf : ∀ (σ : Fin (Γ.T i).m) (gs : List Gate),
      L54G.termsB Γ i os X zs (Γ.terms.filter (fun t => t.seq i = σ)) gs =
      ((fun σ n => termsRI zs (TL σ.val) n) σ gs.length, gs ++ (termsGI zs os (TL σ.val) gs.length).map tg) := by
    intro σ gs
    rw [termsB_eq, h]
  obtain ⟨e1, e2⟩ := mapB_finRange (Γ.T i).m
    (fun σ : Fin (Γ.T i).m => L54G.termsB Γ i os X zs (Γ.terms.filter (fun t => t.seq i = σ)))
    (fun σ n => termsRI zs (TL σ.val) n) (fun σ n => termsGI zs os (TL σ) n) (cUg TL) hf
    (fun σ n => termsGI_len _ _ _ _) gs
  refine Prod.ext ?_ ?_
  · funext σ; show (mapB _ _ gs).1 σ = _; rw [e2]; rfl
  · show (mapB _ _ gs).2 = _; rw [e1]; rfl

section rows
variable (m zs os eg F : ℕ) (ra rae : ℕ → ℕ → ℚ) (rb : ℕ → ℚ) (rbf rhs : ℕ → Bool) (rh1 rh2 : ℕ → ℕ)
  (XI SI : ℕ → ℕ)

def bI (ρ : ℕ) : ℕ := if rbf ρ then 1 else 0
def hI (ρ : ℕ) : ℕ := if rhs ρ then 1 else 0

def cL4 (ρ : ℕ) : ℕ := 6 + 6 * m + bI rbf ρ + hI rhs ρ
def LR4 (o ρ : ℕ) : ℕ := o + 5 + 6 * m + bI rbf ρ + hI rhs ρ
def rowGI4 (ρ o : ℕ) : List G :=
  gC (-rb ρ) :: (linGI o ((List.range m).map (fun l => (ra ρ l, XI l))) (o + 1) ++
    (linGI zs ((List.range m).map (fun l => (rae ρ l, XI l))) (o + 1 + 3 * m) ++
    (gMul eg (linRI zs m (o + 1 + 3 * m)) :: gAdd (linRI o m (o + 1)) (o + 1 + 6 * m) ::
    ((if rbf ρ then [gAdd (o + 2 + 6 * m) F] else []) ++
    (gMax (o + 2 + 6 * m + bI rbf ρ) zs ::
    ((if rhs ρ then [gSub (SI (rh2 ρ)) (SI (rh1 ρ))] else []) ++
      [gMax (if rhs ρ then o + 4 + 6 * m + bI rbf ρ else os) zs,
       gMin (o + 4 + 6 * m + bI rbf ρ + hI rhs ρ) (o + 3 + 6 * m + bI rbf ρ)]))))))

theorem rowGI4_len (ρ o : ℕ) :
    (rowGI4 m zs os eg F ra rae rb rbf rhs rh1 rh2 XI SI ρ o).length = cL4 m rbf rhs ρ := by
  simp only [rowGI4, cL4, bI, hI, List.length_cons, List.length_append, linGI_len, List.length_map,
    List.length_range]
  split_ifs <;> simp <;> ring

def RowOK4 (Γ : EFG) (i : Fin Γ.n) (R : ℕ) : Prop :=
  (L54G.rows (Γ.T i)).length = R ∧
  ∀ ρ < R, (∀ l : Fin (Γ.T i).m, ((L54G.rows (Γ.T i)).getD ρ default).a l = ra ρ l.val) ∧
    (∀ l : Fin (Γ.T i).m, ((L54G.rows (Γ.T i)).getD ρ default).ae l = rae ρ l.val) ∧
    ((L54G.rows (Γ.T i)).getD ρ default).b = rb ρ ∧
    ((L54G.rows (Γ.T i)).getD ρ default).bf = rbf ρ ∧
    (match ((L54G.rows (Γ.T i)).getD ρ default).hs with
      | none => rhs ρ = false
      | some p => rhs ρ = true ∧ p.1.val = rh1 ρ ∧ p.2.val = rh2 ρ)

theorem rowB4_eq (Γ : EFG) (i : Fin Γ.n) (hm : (Γ.T i).m = m) (R : ℕ)
    (hR : RowOK4 ra rae rb rbf rhs rh1 rh2 Γ i R)
    (X : ℕ → ℕ) (hX : ∀ l : Fin (Γ.T i).m, X (xslot Γ i l) = XI l.val)
    (S : Fin (Γ.T i).m → ℕ) (hS : ∀ σ, S σ = SI σ.val) (ρ : ℕ) (hρ : ρ < R) (gs : List Gate) :
    L54G.rowB Γ i zs os eg F X S ρ gs = (LR4 m rbf rhs gs.length ρ,
      gs ++ (rowGI4 m zs os eg F ra rae rb rbf rhs rh1 rh2 XI SI ρ gs.length).map tg) := by
  obtain ⟨hra, hrae, hrb, hbf, hrh⟩ := hR.2 ρ hρ
  have e1 : (List.finRange (Γ.T i).m).map
      (fun l => (((L54G.rows (Γ.T i)).getD ρ default).a l, X (xslot Γ i l))) =
      (List.range m).map (fun l => (ra ρ l, XI l)) := by
    rw [← hm]; exact map_finRange_eq _ _ _ (fun l => by rw [hra, hX])
  have e2 : (List.finRange (Γ.T i).m).map
      (fun l => (((L54G.rows (Γ.T i)).getD ρ default).ae l, X (xslot Γ i l))) =
      (List.range m).map (fun l => (rae ρ l, XI l)) := by
    rw [← hm]; exact map_finRange_eq _ _ _ (fun l => by rw [hrae, hX])
  simp only [L54G.rowB, bnd, emit, e1, e2, lin_eqI, hrb, hbf, List.length_append, List.length_map,
    linGI_len, List.length_range, List.length_singleton]
  revert hrh
  cases ((L54G.rows (Γ.T i)).getD ρ default).hs with
  | none =>
    intro hrh
    simp only at hrh
    cases hb : rbf ρ
    · simp only [hgate, emit, Bool.false_eq_true, if_false, List.length_append, List.length_singleton]
      simp only [LR4, rowGI4, bI, hI, hrh, hb, Bool.false_eq_true, if_false, List.map_cons, List.map_append,
        List.map_nil, tg_gC, tg_gMax, tg_gMin, tg_gMul, tg_gAdd, List.append_assoc, List.cons_append,
        List.nil_append, List.singleton_append, linRI, Prod.mk.injEq, List.append_cancel_left_eq,
        List.cons.injEq, true_and, Gate.max.injEq, Gate.min.injEq, Gate.add.injEq, Gate.mul.injEq, and_true]
      (try simp only [List.length_map, linGI_len, List.length_range]) <;> (try split_ifs) <;> and_intros <;>
        (try trivial) <;> omega
    · simp only [hgate, emit, if_true, List.length_append, List.length_singleton]
      simp only [LR4, rowGI4, bI, hI, hrh, hb, Bool.false_eq_true, if_false, if_true, List.map_cons,
        List.map_append, List.map_nil, tg_gC, tg_gMax, tg_gMin, tg_gMul, tg_gAdd, List.append_assoc,
        List.cons_append, List.nil_append, List.singleton_append, linRI, Prod.mk.injEq,
        List.append_cancel_left_eq, List.cons.injEq, true_and, Gate.max.injEq, Gate.min.injEq,
        Gate.add.injEq, Gate.mul.injEq, and_true]
      (try simp only [List.length_map, linGI_len, List.length_range]) <;> (try split_ifs) <;> and_intros <;>
        (try trivial) <;> omega
  | some p =>
    intro hrh
    simp only at hrh
    obtain ⟨h1, h2, h3⟩ := hrh
    cases hb : rbf ρ
    · simp only [hgate, emit, Bool.false_eq_true, if_false, List.length_append, List.length_singleton]
      simp only [LR4, rowGI4, bI, hI, h1, hb, Bool.false_eq_true, if_false, if_true, List.map_cons,
        List.map_append, List.map_nil, hS, h2, h3, tg_gC, tg_gMax, tg_gMin, tg_gSub, tg_gMul, tg_gAdd,
        List.append_assoc, List.cons_append, List.nil_append, List.singleton_append, linRI, Prod.mk.injEq,
        List.append_cancel_left_eq, List.cons.injEq, true_and, Gate.max.injEq, Gate.min.injEq,
        Gate.add.injEq, Gate.mul.injEq, and_true]
      (try simp only [List.length_map, linGI_len, List.length_range]) <;> (try split_ifs) <;> and_intros <;>
        (try trivial) <;> omega
    · simp only [hgate, emit, if_true, List.length_append, List.length_singleton]
      simp only [LR4, rowGI4, bI, hI, h1, hb, if_true, List.map_cons, List.map_append, List.map_nil, hS, h2,
        h3, tg_gC, tg_gMax, tg_gMin, tg_gSub, tg_gMul, tg_gAdd, List.append_assoc, List.cons_append,
        List.nil_append, List.singleton_append, linRI, Prod.mk.injEq, List.append_cancel_left_eq,
        List.cons.injEq, true_and, Gate.max.injEq, Gate.min.injEq, Gate.add.injEq, Gate.mul.injEq, and_true]
      (try simp only [List.length_map, linGI_len, List.length_range]) <;> (try split_ifs) <;> and_intros <;>
        (try trivial) <;> omega

theorem stL4_eq (Γ : EFG) (i : Fin Γ.n) (hm : (Γ.T i).m = m) (R : ℕ)
    (hR : RowOK4 ra rae rb rbf rhs rh1 rh2 Γ i R)
    (X : ℕ → ℕ) (hX : ∀ l : Fin (Γ.T i).m, X (xslot Γ i l) = XI l.val)
    (S : Fin (Γ.T i).m → ℕ) (hS : ∀ σ, S σ = SI σ.val) (gs : List Gate) :
    (L54G.stL Γ i zs os eg F X S gs).2 = gs ++ ((List.range R).flatMap (fun ρ =>
      rowGI4 m zs os eg F ra rae rb rbf rhs rh1 rh2 XI SI ρ (offs (cL4 m rbf rhs) gs.length ρ))).map tg ∧
    ∀ ρ < R, (L54G.stL Γ i zs os eg F X S gs).1 ρ = LR4 m rbf rhs (offs (cL4 m rbf rhs) gs.length ρ) ρ := by
  have e : L54G.stL Γ i zs os eg F X S = mapB (fun ρ => if ρ < R then L54G.rowB Γ i zs os eg F X S ρ else
      (fun gs => (LR4 m rbf rhs gs.length ρ,
        gs ++ (rowGI4 m zs os eg F ra rae rb rbf rhs rh1 rh2 XI SI ρ gs.length).map tg)))
      (List.range R) := by
    rw [L54G.stL, hR.1]
    apply mapB_congr
    intro ρ hρ
    rw [if_pos (List.mem_range.mp hρ)]
  have hf : ∀ ρ gs, (if ρ < R then L54G.rowB Γ i zs os eg F X S ρ else
      (fun gs => (LR4 m rbf rhs gs.length ρ,
        gs ++ (rowGI4 m zs os eg F ra rae rb rbf rhs rh1 rh2 XI SI ρ gs.length).map tg))) gs
      = (LR4 m rbf rhs gs.length ρ, gs ++ (rowGI4 m zs os eg F ra rae rb rbf rhs rh1 rh2 XI SI ρ gs.length).map tg) := by
    intro ρ gs
    split_ifs with h
    · exact rowB4_eq m zs os eg F ra rae rb rbf rhs rh1 rh2 XI SI Γ i hm R hR X hX S hS ρ h gs
    · rfl
  obtain ⟨e1, e2⟩ := mapB_range R _ (fun ρ n => LR4 m rbf rhs n ρ) _ (cL4 m rbf rhs) hf
    (rowGI4_len m zs os eg F ra rae rb rbf rhs rh1 rh2 XI SI) gs
  rw [e]
  exact ⟨e1, e2⟩

def cO4 (R : ℕ) (_ : ℕ) : ℕ := 6 * R + 5
def oGI4 (R : ℕ) (LI : ℕ → ℕ) (σ o : ℕ) : List G :=
  linGI zs ((List.range R).map (fun ρ => (ra ρ σ, LI ρ))) o ++
    (linGI zs ((List.range R).map (fun ρ => (rae ρ σ, LI ρ))) (o + 3 * R) ++
    [gMul eg (linRI zs R (o + 3 * R)), gAdd (linRI zs R o) (o + 6 * R), gSub (XI σ) (o + 6 * R + 1),
     gMin (o + 6 * R + 2) os, gMax (o + 6 * R + 3) zs])

theorem oGI4_len (R : ℕ) (LI : ℕ → ℕ) (σ o : ℕ) : (oGI4 zs os eg ra rae XI R LI σ o).length = cO4 R σ := by
  simp [oGI4, linGI_len, cO4]; ring

theorem stO4_eq (Γ : EFG) (i : Fin Γ.n) (R : ℕ) (hR : RowOK4 ra rae rb rbf rhs rh1 rh2 Γ i R)
    (X : ℕ → ℕ) (hX : ∀ l : Fin (Γ.T i).m, X (xslot Γ i l) = XI l.val)
    (L : ℕ → ℕ) (LI : ℕ → ℕ) (hL : ∀ ρ < R, L ρ = LI ρ) (gs : List Gate) :
    L54G.stO Γ i zs os eg X L gs = (fun σ => offs (cO4 R) gs.length σ.val + 6 * R + 4,
      gs ++ ((List.range (Γ.T i).m).flatMap (fun σ => oGI4 zs os eg ra rae XI R LI σ
        (offs (cO4 R) gs.length σ))).map tg) := by
  have hf : ∀ (σ : Fin (Γ.T i).m) (gs : List Gate), L54G.outB Γ i zs os eg X L σ gs =
      (gs.length + 6 * R + 4, gs ++ (oGI4 zs os eg ra rae XI R LI σ.val gs.length).map tg) := by
    intro σ gs
    have e1 : (List.range (L54G.rows (Γ.T i)).length).map
        (fun ρ => (((L54G.rows (Γ.T i)).getD ρ default).a σ, L ρ)) =
        (List.range R).map (fun ρ => (ra ρ σ.val, LI ρ)) := by
      rw [hR.1]; apply List.map_congr_left; intro ρ hρ
      have hρ' := List.mem_range.mp hρ
      rw [(hR.2 ρ hρ').1 σ, hL ρ hρ']
    have e2 : (List.range (L54G.rows (Γ.T i)).length).map
        (fun ρ => (((L54G.rows (Γ.T i)).getD ρ default).ae σ, L ρ)) =
        (List.range R).map (fun ρ => (rae ρ σ.val, LI ρ)) := by
      rw [hR.1]; apply List.map_congr_left; intro ρ hρ
      have hρ' := List.mem_range.mp hρ
      rw [(hR.2 ρ hρ').2.1 σ, hL ρ hρ']
    simp only [L54G.outB, bnd, emit, e1, e2, lin_eqI, hX, oGI4, List.length_append, List.length_map,
      linGI_len, List.length_range, List.length_singleton, List.map_append, List.map_cons, List.map_nil,
      tg_gSub, tg_gMin, tg_gMax, tg_gMul, tg_gAdd, List.append_assoc, List.cons_append, List.nil_append]
    refine Prod.ext ?_ ?_
    · simp only [List.length_cons, List.length_nil]; ring
    · simp only [List.length_cons, List.length_nil, List.append_cancel_left_eq, List.cons.injEq,
        Gate.min.injEq, Gate.max.injEq, Gate.mul.injEq, Gate.add.injEq, Gate.sub.injEq, and_true, true_and]
      (try and_intros) <;> omega
  obtain ⟨e1, e2⟩ := mapB_finRange (Γ.T i).m (L54G.outB Γ i zs os eg X L) (fun _ n => n + 6 * R + 4)
    (oGI4 zs os eg ra rae XI R LI) (cO4 R) hf (oGI4_len zs os eg ra rae XI R LI) gs
  refine Prod.ext ?_ ?_
  · funext σ; rw [L54G.stO, e2]; rfl
  · rw [L54G.stO, e1]; rfl

end rows

end ProperEqExtensive.L54G.P
end

section
namespace ProperEqExtensive.L54G.P
open ProperEqExtensive ProperEqExtensive.PPADRed ProperEqExtensive.PPADRed.CP

structure PE extends CP.PD where
  pl : Bool
  TL : ℕ → List (ℚ × List ℕ)
  rae : ℕ → ℕ → ℚ
  rbf : ℕ → Bool

structure Good4 (Γ : EFG) (i : Fin Γ.n) (X : ℕ → ℕ) (P : PE) : Prop where
  hm : (Γ.T i).m = P.m
  hk : (Γ.T i).k = P.k
  hacts : ∀ j : Fin (Γ.T i).k, (actL (Γ.T i) j).map Fin.val = P.acts j.val
  ha0 : ∀ j : Fin (Γ.T i).k, (act0 (Γ.T i) j).val = P.a0 j.val
  hkids : ∀ τ : Fin (Γ.T i).m, (kidL (Γ.T i) τ).map Fin.val = P.kids τ.val
  hancs : ∀ σ : Fin (Γ.T i).m, (ancL (Γ.T i) σ).map Fin.val = P.ancs σ.val
  hdec : ∀ τ : Fin (Γ.T i).m, decN' ((Γ.T i).dec τ) = P.decI τ.val
  hroot : (Γ.T i).root.val = P.rootI
  huc : ∀ σ : Fin (Γ.T i).m, utConst Γ i σ = P.uc σ.val
  hts : ∀ σ : Fin (Γ.T i).m, (utTerms Γ i σ).map (fun p => (p.1, X (xslot Γ p.2.1 p.2.2))) = P.ts σ.val
  hTL : ∀ σ : Fin (Γ.T i).m, (Γ.terms.filter (fun t => t.seq i = σ)).map (fun t => (t.pay i,
      ((List.finRange Γ.n).filter (fun l => l ≠ i)).map (fun l => X (xslot Γ l (t.seq l))))) = P.TL σ.val
  hR : RowOK4 P.ra P.rae P.rb P.rbf P.rhs P.rh1 P.rh2 Γ i P.R
  hX : ∀ l : Fin (Γ.T i).m, X (xslot Γ i l) = P.XI l.val

section
variable (P : PE) (zs os eg hh : ℕ)

def cUt : ℕ := if P.pl then sumR P.m (cU P.ts) else sumR P.m (cUg P.TL)
def UGI (n0 : ℕ) : List G := if P.pl then stUGI P.uc P.ts P.m n0 else stUgGI P.TL zs os P.m n0
def UF4 (n0 : ℕ) : ℕ → ℕ := if P.pl then stURI P.ts n0 else stUgRI P.TL zs n0
def q1 (n0 : ℕ) : ℕ := n0 + cUt P
def WF4 (n0 : ℕ) : ℕ → ℕ := roundsR P.m P.k P.acts P.kids (UF4 P zs n0) (UF4 P zs n0) P.m (q1 P n0)
def q2 (n0 : ℕ) : ℕ := q1 P n0 + P.m * cR P.m P.k P.acts P.kids
def VF4 (n0 : ℕ) : ℕ → ℕ := VR P.acts P.a0 (WF4 P zs n0) (q2 P n0)
def q3 (n0 : ℕ) : ℕ := q2 P n0 + cV P.k P.acts
def DF4 (n0 : ℕ) : ℕ → ℕ := DR P.decI zs (q3 P n0)
def q4 (n0 : ℕ) : ℕ := q3 P n0 + sumR P.m (cD P.decI)
def SF4 (n0 : ℕ) : ℕ → ℕ := SR P.ancs (WF4 P zs n0) P.rootI (q4 P n0)
def q5 (n0 : ℕ) : ℕ := q4 P n0 + sumR P.m (cS P.ancs)
def FF4 (n0 : ℕ) : ℕ := powRI os P.m (q5 P n0)
def q5' (n0 : ℕ) : ℕ := q5 P n0 + P.m
def LF4 (n0 : ℕ) (ρ : ℕ) : ℕ := LR4 P.m P.rbf P.rhs (offs (cL4 P.m P.rbf P.rhs) (q5' P n0) ρ) ρ
def q6 (n0 : ℕ) : ℕ := q5' P n0 + sumR P.R (cL4 P.m P.rbf P.rhs)
def OF4 (n0 : ℕ) (σ : ℕ) : ℕ := offs (cO4 P.R) (q6 P n0) σ + 6 * P.R + 4

def playerGI4 (n0 : ℕ) : List G :=
  UGI P zs os n0 ++
  roundsGI P.m P.k P.acts P.a0 P.kids (UF4 P zs n0) (UF4 P zs n0) P.m (q1 P n0) ++
  vGI P.k P.acts P.a0 (WF4 P zs n0) (q2 P n0) ++
  dGI P.m P.decI (VF4 P zs n0) (WF4 P zs n0) ++
  sGI P.m P.ancs (WF4 P zs n0) (DF4 P zs n0) P.rootI (q4 P n0) ++
  powGI os hh P.m (q5 P n0) ++
  (List.range P.R).flatMap (fun ρ => rowGI4 P.m zs os eg (FF4 P os n0) P.ra P.rae P.rb P.rbf P.rhs P.rh1 P.rh2
    P.XI (SF4 P zs n0) ρ (offs (cL4 P.m P.rbf P.rhs) (q5' P n0) ρ)) ++
  (List.range P.m).flatMap (fun σ => oGI4 zs os eg P.ra P.rae P.XI P.R (LF4 P n0) σ (offs (cO4 P.R) (q6 P n0) σ))

end

theorem stUgGI_len (TL : ℕ → List (ℚ × List ℕ)) (zs os m n : ℕ) :
    (stUgGI TL zs os m n).length = sumR m (cUg TL) := by
  simp only [stUgGI, List.length_flatMap, termsGI_len, sumR]; rfl

theorem UGI_len (P : PE) (zs os n : ℕ) : (UGI P zs os n).length = cUt P := by
  unfold UGI cUt
  split_ifs
  · exact stUGI_len _ _ _ _
  · exact stUgGI_len _ _ _ _ _

theorem bnd_len {β γ : Type} (b1 : Bld β) (b2 : β → Bld γ) (gs : List Gate) (N : ℕ) (r : β) (A : List G)
    (hN : gs.length = N) (h : ∀ gs' : List Gate, gs'.length = N → b1 gs' = (r, gs' ++ A.map tg)) :
    bnd b1 b2 gs = b2 r (gs ++ A.map tg) := by
  simp only [bnd, h gs hN]

theorem len_app (gs : List Gate) (A : List G) : (gs ++ A.map tg).length = gs.length + A.length := by
  simp

theorem player4_eq (Γ : EFG) (i : Fin Γ.n) (X : ℕ → ℕ) (P : PE) (hG : Good4 Γ i X P) (zs os eg hh : ℕ)
    (gs : List Gate) :
    L54G.player Γ P.pl i zs os eg hh X gs = (fun σ => if σ < P.m then OF4 P gs.length σ else zs,
      gs ++ (playerGI4 P zs os eg hh gs.length).map tg) := by
  obtain ⟨hm, hk, hacts, ha0, hkids, hancs, hdec, hroot, huc, hts, hTL, hR, hX⟩ := hG
  have eU : ∀ gs' : List Gate, gs'.length = gs.length →
      (if P.pl then stU Γ i X else L54G.stUg Γ i zs os X) gs' =
        (fun σ => UF4 P zs gs.length σ.val, gs' ++ (UGI P zs os gs.length).map tg) := by
    intro gs' hl
    cases hp : P.pl
    · simp only [Bool.false_eq_true, if_false]
      rw [stUg_eq Γ i zs os X P.TL hTL, hl, hm]
      simp only [UF4, UGI, hp, Bool.false_eq_true, if_false]
    · simp only [if_true]
      have hU := stU_eq Γ i X P.uc P.ts huc hts gs'
      rw [hl] at hU
      refine Prod.ext (funext fun σ => ?_) ?_
      · rw [hU.2]; simp only [UF4, hp, if_true]
      · rw [hU.1, hm]; simp only [UGI, hp, if_true]
  have eR : ∀ gs' : List Gate, gs'.length = q1 P gs.length →
      rounds (Γ.T i) (fun σ => UF4 P zs gs.length σ.val) (Γ.T i).m (fun σ => UF4 P zs gs.length σ.val) gs' =
      (fun τ => WF4 P zs gs.length τ.val, gs' ++ (roundsGI P.m P.k P.acts P.a0 P.kids (UF4 P zs gs.length)
        (UF4 P zs gs.length) P.m (q1 P gs.length)).map tg) := by
    intro gs' hl
    rw [rounds_eq (Γ.T i) P.acts P.a0 P.kids (UF4 P zs gs.length) hacts ha0 hkids _ (fun _ => rfl) _ _
      (UF4 P zs gs.length) (fun _ => rfl), hl]
    simp only [WF4, hm, hk]
  have eV : ∀ gs' : List Gate, gs'.length = q2 P gs.length →
      stV (Γ.T i) (fun τ => WF4 P zs gs.length τ.val) gs' =
      (fun j => VF4 P zs gs.length j.val, gs' ++ (vGI P.k P.acts P.a0 (WF4 P zs gs.length) (q2 P gs.length)).map tg) := by
    intro gs' hl
    rw [stV_eq (Γ.T i) P.acts P.a0 hacts ha0 _ (WF4 P zs gs.length) (fun _ => rfl), hl, hk]; rfl
  have eD : ∀ gs' : List Gate, gs'.length = q3 P gs.length →
      stD (Γ.T i) zs (fun j => VF4 P zs gs.length j.val) (fun τ => WF4 P zs gs.length τ.val) gs' =
      (fun τ => DF4 P zs gs.length τ.val, gs' ++ (dGI P.m P.decI (VF4 P zs gs.length) (WF4 P zs gs.length)).map tg) := by
    intro gs' hl
    rw [stD_eq (Γ.T i) P.decI hdec zs _ (VF4 P zs gs.length) (fun _ => rfl) _ (WF4 P zs gs.length)
      (fun _ => rfl), hl, hm]; rfl
  have eS : ∀ gs' : List Gate, gs'.length = q4 P gs.length →
      stS (Γ.T i) (fun τ => WF4 P zs gs.length τ.val) (fun τ => DF4 P zs gs.length τ.val) gs' =
      (fun σ => SF4 P zs gs.length σ.val, gs' ++ (sGI P.m P.ancs (WF4 P zs gs.length) (DF4 P zs gs.length)
        P.rootI (q4 P gs.length)).map tg) := by
    intro gs' hl
    rw [stS_eq (Γ.T i) P.ancs hancs P.rootI hroot _ (WF4 P zs gs.length) (fun _ => rfl) _
      (DF4 P zs gs.length) (fun _ => rfl), hl, hm]; rfl
  have eF : ∀ gs' : List Gate, gs'.length = q5 P gs.length →
      L54G.powB hh os (Γ.T i).m gs' = (FF4 P os gs.length, gs' ++ (powGI os hh P.m (q5 P gs.length)).map tg) := by
    intro gs' hl
    rw [powB_eq, hl, hm]; rfl
  have lens : ∀ (A : List G) (gs' : List Gate) (N M : ℕ), gs'.length = N → A.length = M →
      (gs' ++ A.map tg).length = N + M := by
    intro A gs' N M h1 h2; simp [h1, h2]
  have l1 := lens _ gs _ _ rfl (UGI_len P zs os gs.length)
  have l2 := lens _ _ _ _ l1 (roundsGI_len P.m P.k P.acts P.a0 P.kids (UF4 P zs gs.length)
    (UF4 P zs gs.length) P.m (q1 P gs.length))
  have l3 := lens _ _ _ _ l2 (vGI_len P.k P.acts P.a0 (WF4 P zs gs.length) (q2 P gs.length))
  have l4 := lens _ _ _ _ l3 (dGI_len P.m P.decI (VF4 P zs gs.length) (WF4 P zs gs.length))
  have l5 := lens _ _ _ _ l4 (sGI_len P.m P.ancs (WF4 P zs gs.length) (DF4 P zs gs.length) P.rootI
    (q4 P gs.length))
  have l6 := lens _ _ _ _ l5 (powGI_len os hh P.m (q5 P gs.length))
  simp only [L54G.player]
  rw [bnd_len _ _ gs _ _ _ rfl eU]
  rw [bnd_len _ _ _ _ _ _ l1 eR]
  rw [bnd_len _ _ _ _ _ _ (l2.trans (by simp only [q2]; rfl)) eV]
  rw [bnd_len _ _ _ _ _ _ (l3.trans (by simp only [q3, cV, sumR]; rfl)) eD]
  rw [bnd_len _ _ _ _ _ _ (l4.trans (by simp only [q4, sumR]; rfl)) eS]
  rw [bnd_len _ _ _ _ _ _ (l5.trans (by simp only [q5, sumR]; rfl)) eF]
  generalize hG5 : (((((gs ++ (UGI P zs os gs.length).map tg) ++ (roundsGI P.m P.k P.acts P.a0 P.kids
    (UF4 P zs gs.length) (UF4 P zs gs.length) P.m (q1 P gs.length)).map tg) ++
    (vGI P.k P.acts P.a0 (WF4 P zs gs.length) (q2 P gs.length)).map tg) ++
    (dGI P.m P.decI (VF4 P zs gs.length) (WF4 P zs gs.length)).map tg) ++
    (sGI P.m P.ancs (WF4 P zs gs.length) (DF4 P zs gs.length) P.rootI (q4 P gs.length)).map tg) ++
    (powGI os hh P.m (q5 P gs.length)).map tg = g5 at l6
  have l6' : g5.length = q5' P gs.length := by rw [l6]; simp only [q5', q5, q4, sumR]; rfl
  have hL := stL4_eq P.m zs os eg (FF4 P os gs.length) P.ra P.rae P.rb P.rbf P.rhs P.rh1 P.rh2 P.XI
    (SF4 P zs gs.length) Γ i hm P.R hR X hX (fun σ => SF4 P zs gs.length σ.val) (fun _ => rfl) g5
  rw [l6'] at hL
  have eO := stO4_eq zs os eg P.ra P.rae P.rb P.rbf P.rhs P.rh1 P.rh2 P.XI Γ i P.R hR X hX
    (L54G.stL Γ i zs os eg (FF4 P os gs.length) X (fun σ => SF4 P zs gs.length σ.val) g5).1 (LF4 P gs.length)
    (fun ρ hρ => hL.2 ρ hρ)
    (L54G.stL Γ i zs os eg (FF4 P os gs.length) X (fun σ => SF4 P zs gs.length σ.val) g5).2
  have l7 : (L54G.stL Γ i zs os eg (FF4 P os gs.length) X (fun σ => SF4 P zs gs.length σ.val) g5).2.length =
      q6 P gs.length := by
    rw [hL.1, List.length_append, l6', List.length_map, flatMap_len_const P.R _ (cL4 P.m P.rbf P.rhs)
      (fun ρ => rowGI4_len _ _ _ _ _ _ _ _ _ _ _ _ _ _ ρ _)]
    rfl
  rw [l7, hL.1] at eO
  show bnd (L54G.stL Γ i zs os eg (FF4 P os gs.length) X (fun σ => SF4 P zs gs.length σ.val)) _ g5 = _
  simp only [bnd]
  rw [hL.1, eO]
  subst hG5
  simp only [dite_eq_ite, hm, playerGI4, OF4, List.map_append, List.append_assoc]

def CPl4 (P : PE) : ℕ := cUt P + P.m * cR P.m P.k P.acts P.kids + cV P.k P.acts +
  sumR P.m (cD P.decI) + sumR P.m (cS P.ancs) + P.m + sumR P.R (cL4 P.m P.rbf P.rhs) + sumR P.m (cO4 P.R)

theorem playerGI4_len (P : PE) (zs os eg hh n : ℕ) : (playerGI4 P zs os eg hh n).length = CPl4 P := by
  simp only [playerGI4, List.length_append, UGI_len, roundsGI_len, vGI_len, dGI_len, sGI_len, powGI_len,
    flatMap_len_const P.R _ (cL4 P.m P.rbf P.rhs) (fun ρ => rowGI4_len _ _ _ _ _ _ _ _ _ _ _ _ _ _ ρ _),
    flatMap_len_const P.m _ (cO4 P.R) (fun σ => oGI4_len _ _ _ _ _ _ _ _ σ _), CPl4, cV, sumR]

def Xin4 (Γ : EFG) : ℕ → ℕ :=
  (mapB (fun p : ℕ => emit (Gate.input p)) (List.range' 1 Γ.dim) [Gate.const 0, Gate.input 0]).1

theorem Xin4_eq (Γ : EFG) (p : ℕ) (h1 : 1 ≤ p) (h2 : p ≤ Γ.dim) : Xin4 Γ p = p + 1 := by
  have hf : ∀ (a : ℕ) (gs : List Gate), emit (Gate.input a) gs =
      ((fun _ n => n) a gs.length, gs ++ (fun a _ => [Gate.input a]) a gs.length) :=
    fun _ _ => rfl
  have h := mapB_fst (fun p : ℕ => emit (Gate.input p)) (fun _ n => n) (fun a _ => [Gate.input a]) (fun _ => 1)
    hf (fun _ _ => rfl) (List.range' 1 Γ.dim) [Gate.const 0, Gate.input 0] List.nodup_range' (p - 1)
    (by simp; omega)
  simp only [List.getElem_range', List.length_cons, List.length_nil] at h
  unfold Xin4
  have e : 1 + 1 * (p - 1) = p := by omega
  rw [e] at h
  rw [h]
  simp [List.map_const', List.length_take]
  omega

def baseP4 (dim : ℕ) (P : ℕ → PE) (i : ℕ) : ℕ := dim + 5 + sumR i (fun j => CPl4 (P j))

def genGI4 (dim n : ℕ) (P : ℕ → PE) : List G :=
  gC 0 :: gIn 0 :: ((List.range dim).map (fun p => gIn (p + 1)) ++ (gC 1 :: gC (1 / 2) :: gMul (dim + 3) 1 ::
    (List.range n).flatMap (fun i => playerGI4 (P i) 0 (dim + 2) 1 (dim + 4) (baseP4 dim P i))))

theorem genB4_eq (Γ : EFG) (pl : Bool) (P : ℕ → PE) (hG : ∀ i : Fin Γ.n, Good4 Γ i (Xin4 Γ) (P i.val))
    (hpl : ∀ i : Fin Γ.n, (P i.val).pl = pl) :
    (L54G.genB Γ pl []).2 = (genGI4 Γ.dim Γ.n P).map tg ∧ (L54G.genB Γ pl []).1.1 = 0 ∧
    ∀ i : Fin Γ.n, (L54G.genB Γ pl []).1.2 i =
      fun σ => if σ < (P i.val).m then OF4 (P i.val) (baseP4 Γ.dim P i.val) σ else 0 := by
  have hf : ∀ (a : ℕ) (gs : List Gate), emit (Gate.input a) gs =
      ((fun _ n => n) a gs.length, gs ++ (fun a _ => [Gate.input a]) a gs.length) :=
    fun _ _ => rfl
  have hin := mapB_snd (fun p : ℕ => emit (Gate.input p)) (fun _ n => n) (fun a _ => [Gate.input a])
    (fun _ => 1) hf (fun _ _ => rfl) (List.range' 1 Γ.dim) [Gate.const 0, Gate.input 0]
  rw [seqG_input] at hin
  have hpl' : ∀ (i : Fin Γ.n) (gs : List Gate),
      L54G.player Γ pl i 0 (Γ.dim + 2) 1 (Γ.dim + 4) (Xin4 Γ) gs =
      ((fun i n => fun σ => if σ < (P i.val).m then OF4 (P i.val) n σ else 0) i gs.length,
        gs ++ ((fun i n => playerGI4 (P i) 0 (Γ.dim + 2) 1 (Γ.dim + 4) n) i.val gs.length).map tg) := by
    intro i gs
    rw [← hpl i]
    exact player4_eq Γ i (Xin4 Γ) (P i.val) (hG i) 0 (Γ.dim + 2) 1 (Γ.dim + 4) gs
  have hpl2 := mapB_finRange Γ.n (fun i : Fin Γ.n => L54G.player Γ pl i 0 (Γ.dim + 2) 1 (Γ.dim + 4) (Xin4 Γ))
    (fun i n => fun σ => if σ < (P i.val).m then OF4 (P i.val) n σ else 0)
    (fun i n => playerGI4 (P i) 0 (Γ.dim + 2) 1 (Γ.dim + 4) n) (fun i => CPl4 (P i))
    hpl' (fun i n => playerGI4_len _ _ _ _ _ _)
    (([Gate.const 0, Gate.input 0] ++ (List.range' 1 Γ.dim).map Gate.input) ++ [Gate.const 1] ++
      [Gate.const (1 / 2)] ++ [Gate.mul (Γ.dim + 3) 1])
  have hl : (([Gate.const 0, Gate.input 0] ++ (List.range' 1 Γ.dim).map Gate.input) ++ [Gate.const 1] ++
      [Gate.const (1 / 2)] ++ [Gate.mul (Γ.dim + 3) 1]).length = Γ.dim + 5 := by
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_map, List.length_range']; omega
  rw [hl] at hpl2
  have hgen : L54G.genB Γ pl [] = ((0, (mapB (fun i : Fin Γ.n => L54G.player Γ pl i 0 (Γ.dim + 2) 1
      (Γ.dim + 4) (Xin4 Γ)) (List.finRange Γ.n)
      (([Gate.const 0, Gate.input 0] ++ (List.range' 1 Γ.dim).map Gate.input) ++ [Gate.const 1] ++
      [Gate.const (1 / 2)] ++ [Gate.mul (Γ.dim + 3) 1])).1),
      (mapB (fun i : Fin Γ.n => L54G.player Γ pl i 0 (Γ.dim + 2) 1 (Γ.dim + 4) (Xin4 Γ)) (List.finRange Γ.n)
      (([Gate.const 0, Gate.input 0] ++ (List.range' 1 Γ.dim).map Gate.input) ++ [Gate.const 1] ++
      [Gate.const (1 / 2)] ++ [Gate.mul (Γ.dim + 3) 1])).2) := by
    have e0 : ([] : List Gate) ++ [Gate.const 0] ++ [Gate.input 0] = [Gate.const 0, Gate.input 0] := rfl
    simp only [L54G.genB, bnd, emit, mulc, List.length_nil, List.length_singleton, List.length_append, e0]
    rw [hin]
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_map, List.length_range']
    have e1 : 0 + 1 + 1 + Γ.dim = Γ.dim + 2 := by omega
    have e2 : 0 + 1 + 1 + Γ.dim + 1 = Γ.dim + 3 := by omega
    have e3 : 0 + 1 + 1 + Γ.dim + 1 + 1 = Γ.dim + 4 := by omega
    simp only [e1, e2, e3]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hgen]
    show (mapB _ _ _).2 = _
    rw [hpl2.1]
    simp only [genGI4, baseP4, sumR, List.map_cons, List.map_append, tg_gC, tg_gIn, tg_gMul, List.cons_append,
      List.append_assoc, List.singleton_append, List.nil_append, List.map_map]
    congr 3
    rw [List.range'_eq_map_range]
    simp [Function.comp_def, Nat.add_comm]
  · rw [hgen]
  · intro i
    rw [hgen]
    show (mapB _ _ _).1 i = _
    rw [hpl2.2 i]
    rfl

end ProperEqExtensive.L54G.P
end

section
open Classical

namespace ProperEqExtensive
namespace L41a

variable (T : TFDP)

theorem l41a_mem_acts {j : Fin T.k} {σ : Fin T.m} : σ ∈ T.acts j ↔ T.dec σ = some j := by
  simp [TFDP.acts]

theorem l41a_anc_depth_le {a b : Fin T.m} (h : T.Anc a b) : T.depth a ≤ T.depth b := by
  induction h with
  | refl => exact le_refl _
  | tail _ hr ih =>
    obtain ⟨j, hj, rfl⟩ := hr
    exact ih.trans (T.depth_lt _ j hj).le

theorem l41a_anc_child {c σ : Fin T.m} {j : Fin T.k} (h : T.dec σ = some j) :
    T.Anc c σ ↔ c = σ ∨ T.Anc c (T.parent j) := by
  constructor
  · intro hc
    rcases (Relation.ReflTransGen.cases_tail_iff _ _ _).1 hc with h1 | ⟨d, hd, j', hj', rfl⟩
    · exact Or.inl h1.symm
    · rw [h] at hj'
      cases hj'
      exact Or.inr hd
  · rintro (rfl | hc)
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.tail hc ⟨j, h, rfl⟩

theorem l41a_anc_root' {c : Fin T.m} (h : T.Anc c T.root) : c = T.root := by
  rcases (Relation.ReflTransGen.cases_tail_iff _ _ _).1 h with h1 | ⟨d, _, j', hj', _⟩
  · exact h1.symm
  · have := (T.dec_eq_none_iff T.root).2 rfl
    rw [this] at hj'
    cases hj'

theorem l41a_anc_lt {a b : Fin T.m} (h : T.Anc a b) (hne : a ≠ b) : T.depth a < T.depth b := by
  rcases (Relation.ReflTransGen.cases_tail_iff _ _ _).1 h with h1 | ⟨d, hd, j', hj', rfl⟩
  · exact absurd h1.symm hne
  · exact (l41a_anc_depth_le T hd).trans_lt (T.depth_lt _ j' hj')

theorem l41a_anc_total {a b τ : Fin T.m} (h1 : T.Anc a τ) (h2 : T.Anc b τ) :
    T.Anc a b ∨ T.Anc b a := by
  revert h2
  induction h1 with
  | refl => intro h2; exact Or.inr h2
  | @tail c d hac hcd ih =>
    intro h2
    rcases (Relation.ReflTransGen.cases_tail_iff _ _ _).1 h2 with h3 | ⟨e, he, j', hj', rfl⟩
    · subst h3
      exact Or.inl (Relation.ReflTransGen.tail hac hcd)
    · obtain ⟨j, hj, rfl⟩ := hcd
      rw [hj] at hj'
      cases hj'
      exact ih he

theorem l41a_not_anc_parent {j : Fin T.k} {b : Fin T.m} (hb : b ∈ T.acts j) :
    ¬ T.Anc b (T.parent j) := by
  intro h
  have := l41a_anc_depth_le T h
  have := T.depth_lt b j ((l41a_mem_acts T).1 hb)
  omega

theorem l41a_act_unique {j : Fin T.k} {a b τ : Fin T.m} (ha : a ∈ T.acts j) (hb : b ∈ T.acts j)
    (h1 : T.Anc a τ) (h2 : T.Anc b τ) : a = b := by
  have key : ∀ a b, a ∈ T.acts j → b ∈ T.acts j → T.Anc a b → a = b := by
    intro a b ha hb h
    rcases (l41a_anc_child T ((l41a_mem_acts T).1 hb)).1 h with h | h
    · exact h
    · exact absurd h (l41a_not_anc_parent T ha)
  rcases l41a_anc_total T h1 h2 with h | h
  · exact key a b ha hb h
  · exact (key b a hb ha h).symm

theorem l41a_anc_root (τ : Fin T.m) : T.Anc T.root τ := by
  match h : T.dec τ with
  | none =>
    rw [(T.dec_eq_none_iff τ).1 h]
    exact Relation.ReflTransGen.refl
  | some j => exact Relation.ReflTransGen.tail (l41a_anc_root (T.parent j)) ⟨j, h, rfl⟩
termination_by T.depth τ
decreasing_by exact T.depth_lt τ j h

theorem l41a_depth_root_lt {τ : Fin T.m} (h : τ ≠ T.root) : T.depth T.root < T.depth τ :=
  l41a_anc_lt T (l41a_anc_root T τ) (Ne.symm h)

theorem l41a_le_parent {x : Fin T.m → ℝ} (hx : x ∈ T.seqPoly) {τ : Fin T.m} {j : Fin T.k}
    (h : T.dec τ = some j) : x τ ≤ x (T.parent j) := by
  rw [hx.2.1 j]
  exact Finset.single_le_sum (fun i _ => hx.2.2 i) ((l41a_mem_acts T).2 h)

theorem l41a_le_anc {x : Fin T.m → ℝ} (hx : x ∈ T.seqPoly) {b τ : Fin T.m} (h : T.Anc b τ) :
    x τ ≤ x b := by
  induction h with
  | refl => exact le_refl _
  | tail _ hr ih =>
    obtain ⟨j, hj, rfl⟩ := hr
    exact (l41a_le_parent T hx hj).trans ih

theorem l41a_le_one {x : Fin T.m → ℝ} (hx : x ∈ T.seqPoly) (τ : Fin T.m) : x τ ≤ 1 := by
  have := l41a_le_anc T hx (l41a_anc_root T τ)
  rwa [hx.1] at this

def face (σ : Fin T.m) : Set (Fin T.m → ℝ) := {x | x ∈ T.seqPoly ∧ x σ = 1}

theorem l41a_ustar_eq (u : Fin T.m → ℝ) (σ : Fin T.m) :
    T.ustar u σ = sSup ((fun x => ip u x) '' face T σ) := rfl

theorem l41a_ip_le (u : Fin T.m → ℝ) {x : Fin T.m → ℝ} (hx : x ∈ T.seqPoly) :
    ip u x ≤ ∑ k, |u k| := by
  unfold ip
  apply Finset.sum_le_sum
  intro k _
  have h0 := hx.2.2 k
  have h1 := l41a_le_one T hx k
  calc u k * x k ≤ |u k * x k| := le_abs_self _
    _ = |u k| * x k := by rw [abs_mul, abs_of_nonneg h0]
    _ ≤ |u k| * 1 := by gcongr
    _ = |u k| := mul_one _

theorem l41a_bdd (u : Fin T.m → ℝ) (σ : Fin T.m) :
    BddAbove ((fun x => ip u x) '' face T σ) := by
  refine ⟨∑ k, |u k|, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact l41a_ip_le T u hx.1

noncomputable def l41a_x (a : Fin T.k → Fin T.m) (w : Fin T.m → ℝ) (τ : Fin T.m) : ℝ :=
  match h : T.dec τ with
  | none => 1
  | some j => if τ = a j then l41a_x a w (T.parent j) - ∑ b ∈ (T.acts j).erase τ, w b else w τ
termination_by T.depth τ
decreasing_by exact T.depth_lt τ j h

theorem l41a_x_none (a : Fin T.k → Fin T.m) (w : Fin T.m → ℝ) {τ : Fin T.m}
    (h : T.dec τ = none) : l41a_x T a w τ = 1 := by
  rw [l41a_x]; split <;> simp_all

theorem l41a_x_some (a : Fin T.k → Fin T.m) (w : Fin T.m → ℝ) {τ : Fin T.m} {j : Fin T.k}
    (h : T.dec τ = some j) : l41a_x T a w τ =
      if τ = a j then l41a_x T a w (T.parent j) - ∑ b ∈ (T.acts j).erase τ, w b else w τ := by
  rw [l41a_x]
  split
  · simp_all
  · rename_i j' h'
    rw [h] at h'
    cases h'
    rfl

theorem l41a_x_root (a : Fin T.k → Fin T.m) (w : Fin T.m → ℝ) : l41a_x T a w T.root = 1 :=
  l41a_x_none T a w ((T.dec_eq_none_iff _).2 rfl)

theorem l41a_x_flow (a : Fin T.k → Fin T.m) (ha : ∀ j, a j ∈ T.acts j) (w : Fin T.m → ℝ)
    (j : Fin T.k) : l41a_x T a w (T.parent j) = ∑ σ ∈ T.acts j, l41a_x T a w σ := by
  rw [← Finset.add_sum_erase _ _ (ha j)]
  rw [l41a_x_some T a w ((l41a_mem_acts T).1 (ha j)), if_pos rfl]
  have : ∀ b ∈ (T.acts j).erase (a j), l41a_x T a w b = w b := by
    intro b hb
    rw [l41a_x_some T a w ((l41a_mem_acts T).1 (Finset.mem_of_mem_erase hb)),
      if_neg (Finset.ne_of_mem_erase hb)]
  rw [Finset.sum_congr rfl this]
  ring

theorem l41a_x_mem (a : Fin T.k → Fin T.m) (ha : ∀ j, a j ∈ T.acts j) (w : Fin T.m → ℝ)
    (hnn : ∀ τ, 0 ≤ l41a_x T a w τ) : l41a_x T a w ∈ T.seqPoly :=
  ⟨l41a_x_root T a w, l41a_x_flow T a ha w, hnn⟩

theorem l41a_pure_nonneg (c : Fin T.k → Fin T.m) (τ : Fin T.m) : 0 ≤ l41a_x T c 0 τ := by
  match h : T.dec τ with
  | none => rw [l41a_x_none T c 0 h]; norm_num
  | some j =>
    rw [l41a_x_some T c 0 h]
    split_ifs
    · simp only [Pi.zero_apply, Finset.sum_const_zero, sub_zero]
      exact l41a_pure_nonneg c (T.parent j)
    · simp
termination_by T.depth τ
decreasing_by exact T.depth_lt τ j h

noncomputable def l41a_choice (σ : Fin T.m) (j : Fin T.k) : Fin T.m :=
  if h : ∃ b ∈ T.acts j, T.Anc b σ then h.choose else (T.actions_nonempty j).choose

theorem l41a_choice_mem (σ : Fin T.m) (j : Fin T.k) : l41a_choice T σ j ∈ T.acts j := by
  unfold l41a_choice
  split_ifs with h
  · exact h.choose_spec.1
  · exact (l41a_mem_acts T).2 (T.actions_nonempty j).choose_spec

theorem l41a_pure_path (σ τ : Fin T.m) (hτ : T.Anc τ σ) : l41a_x T (l41a_choice T σ) 0 τ = 1 := by
  match h : T.dec τ with
  | none => exact l41a_x_none T _ 0 h
  | some j =>
    rw [l41a_x_some T _ 0 h]
    have hτa : τ ∈ T.acts j := (l41a_mem_acts T).2 h
    have hex : ∃ b ∈ T.acts j, T.Anc b σ := ⟨τ, hτa, hτ⟩
    have hc : τ = l41a_choice T σ j := by
      unfold l41a_choice
      rw [dif_pos hex]
      exact l41a_act_unique T hτa hex.choose_spec.1 hτ hex.choose_spec.2
    rw [if_pos hc]
    simp only [Pi.zero_apply, Finset.sum_const_zero, sub_zero]
    have hp : T.Anc (T.parent j) σ :=
      Relation.ReflTransGen.trans (Relation.ReflTransGen.single ⟨j, h, rfl⟩) hτ
    exact l41a_pure_path σ (T.parent j) hp
termination_by T.depth τ
decreasing_by exact T.depth_lt τ j h

theorem l41a_face_nonempty (σ : Fin T.m) : (face T σ).Nonempty :=
  ⟨l41a_x T (l41a_choice T σ) 0,
    l41a_x_mem T _ (l41a_choice_mem T σ) 0 (l41a_pure_nonneg T _),
    l41a_pure_path T σ σ Relation.ReflTransGen.refl⟩

theorem l41a_face_sub {j : Fin T.k} {b : Fin T.m} (hb : b ∈ T.acts j) :
    face T b ⊆ face T (T.parent j) := by
  rintro x ⟨hx, hxb⟩
  refine ⟨hx, le_antisymm (l41a_le_one T hx _) ?_⟩
  rw [← hxb]
  exact l41a_le_parent T hx ((l41a_mem_acts T).1 hb)

theorem l41a_ustar_le_parent (u : Fin T.m → ℝ) {j : Fin T.k} {b : Fin T.m} (hb : b ∈ T.acts j) :
    T.ustar u b ≤ T.ustar u (T.parent j) := by
  rw [l41a_ustar_eq, l41a_ustar_eq]
  exact csSup_le_csSup (l41a_bdd T u _) ((l41a_face_nonempty T b).image _)
    (Set.image_mono (l41a_face_sub T hb))

noncomputable def l41a_cond (j : Fin T.k) (a : Fin T.m) (x : Fin T.m → ℝ) (τ : Fin T.m) : ℝ :=
  if T.Anc a τ then x τ / x a else if ∃ b ∈ T.acts j, T.Anc b τ then 0 else x τ

noncomputable def l41a_fac (j : Fin T.k) (a : Fin T.m) (x : Fin T.m → ℝ) (τ : Fin T.m) : ℝ :=
  if T.Anc a τ then 1 / x a else if ∃ b ∈ T.acts j, T.Anc b τ then 0 else 1

theorem l41a_cond_eq (j : Fin T.k) (a : Fin T.m) (x : Fin T.m → ℝ) (τ : Fin T.m) :
    l41a_cond T j a x τ = l41a_fac T j a x τ * x τ := by
  unfold l41a_cond l41a_fac
  split_ifs <;> ring

theorem l41a_cond_mem {j : Fin T.k} {a : Fin T.m} {x : Fin T.m → ℝ} (hx : x ∈ T.seqPoly)
    (hp : x (T.parent j) = 1) (ha : a ∈ T.acts j) (hxa : 0 < x a) :
    l41a_cond T j a x ∈ face T a := by
  have hnotS : ∀ τ, T.dec τ = none → ¬ ∃ b ∈ T.acts j, T.Anc b τ := by
    rintro τ hτ ⟨b, hb, hbτ⟩
    have h1 := l41a_anc_root' T ((T.dec_eq_none_iff τ).1 hτ ▸ hbτ)
    have h2 := (l41a_mem_acts T).1 hb
    rw [h1, (T.dec_eq_none_iff _).2 rfl] at h2
    cases h2
  have hnotA : ¬ T.Anc a T.root := by
    intro h
    have := l41a_anc_root' T h
    rw [this] at ha
    have := (l41a_mem_acts T).1 ha
    rw [(T.dec_eq_none_iff _).2 rfl] at this
    cases this
  have hrefl : T.Anc a a := Relation.ReflTransGen.refl
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · unfold l41a_cond
    rw [if_neg hnotA, if_neg (hnotS _ ((T.dec_eq_none_iff _).2 rfl))]
    exact hx.1
  · intro j'
    by_cases hj : j' = j
    · subst hj
      have hpA : ¬ T.Anc a (T.parent j') := l41a_not_anc_parent T ha
      have hpS : ¬ ∃ b ∈ T.acts j', T.Anc b (T.parent j') := by
        rintro ⟨b, hb, h⟩; exact l41a_not_anc_parent T hb h
      have lhs : l41a_cond T j' a x (T.parent j') = 1 := by
        unfold l41a_cond; rw [if_neg hpA, if_neg hpS, hp]
      rw [lhs, Finset.sum_eq_single a]
      · unfold l41a_cond; rw [if_pos hrefl, div_self hxa.ne']
      · intro b hb hba
        unfold l41a_cond
        have : ¬ T.Anc a b := by
          intro h
          rcases (l41a_anc_child T ((l41a_mem_acts T).1 hb)).1 h with h | h
          · exact hba h.symm
          · exact hpA h
        rw [if_neg this, if_pos ⟨b, hb, Relation.ReflTransGen.refl⟩]
      · intro h; exact absurd ha h
    · have hfac : ∀ σ ∈ T.acts j', l41a_fac T j a x σ = l41a_fac T j a x (T.parent j') := by
        intro σ hσ
        have hd := (l41a_mem_acts T).1 hσ
        have e1 : T.Anc a σ ↔ T.Anc a (T.parent j') := by
          rw [l41a_anc_child T hd]
          constructor
          · rintro (h | h)
            · subst h
              have := (l41a_mem_acts T).1 ha
              rw [hd] at this; cases this; exact absurd rfl hj
            · exact h
          · exact Or.inr
        have e2 : (∃ b ∈ T.acts j, T.Anc b σ) ↔ ∃ b ∈ T.acts j, T.Anc b (T.parent j') := by
          constructor
          · rintro ⟨b, hb, h⟩
            rcases (l41a_anc_child T hd).1 h with h | h
            · subst h
              have := (l41a_mem_acts T).1 hb
              rw [hd] at this; cases this; exact absurd rfl hj
            · exact ⟨b, hb, h⟩
          · rintro ⟨b, hb, h⟩
            exact ⟨b, hb, (l41a_anc_child T hd).2 (Or.inr h)⟩
        unfold l41a_fac
        simp only [e1, e2]
      rw [l41a_cond_eq, Finset.sum_congr rfl (fun σ hσ => by rw [l41a_cond_eq, hfac σ hσ]),
        ← Finset.mul_sum, ← hx.2.1 j']
  · intro τ
    rw [l41a_cond_eq]
    have h0 := hx.2.2 τ
    unfold l41a_fac
    split_ifs
    · exact mul_nonneg (by positivity) h0
    · simp
    · simpa using h0
  · unfold l41a_cond; rw [if_pos hrefl, div_self hxa.ne']

theorem l41a_decomp {j : Fin T.k} {x : Fin T.m → ℝ} (hx : x ∈ T.seqPoly)
    (hp : x (T.parent j) = 1) (τ : Fin T.m) :
    x τ = ∑ a ∈ (T.acts j).filter (fun a => 0 < x a), x a * l41a_cond T j a x τ := by
  by_cases hS : ∃ b ∈ T.acts j, T.Anc b τ
  · obtain ⟨b, hb, hbτ⟩ := hS
    have : ∀ a ∈ (T.acts j).filter (fun a => 0 < x a),
        x a * l41a_cond T j a x τ = if b = a then x τ else 0 := by
      intro a ha
      rw [Finset.mem_filter] at ha
      unfold l41a_cond
      by_cases hab : b = a
      · subst hab
        rw [if_pos hbτ, if_pos rfl]
        have := ha.2.ne'
        field_simp
      · have : ¬ T.Anc a τ := fun h => hab (l41a_act_unique T hb ha.1 hbτ h)
        rw [if_neg this, if_pos ⟨b, hb, hbτ⟩, if_neg hab, mul_zero]
    rw [Finset.sum_congr rfl this, Finset.sum_ite_eq]
    split_ifs with h
    · rfl
    · rw [Finset.mem_filter, not_and] at h
      have h1 : x b = 0 := le_antisymm (not_lt.1 (h hb)) (hx.2.2 b)
      exact le_antisymm (h1 ▸ l41a_le_anc T hx hbτ) (hx.2.2 τ)
  · have : ∀ a ∈ (T.acts j).filter (fun a => 0 < x a), x a * l41a_cond T j a x τ = x a * x τ := by
      intro a ha
      rw [Finset.mem_filter] at ha
      unfold l41a_cond
      rw [if_neg (fun h => hS ⟨a, ha.1, h⟩), if_neg hS]
    rw [Finset.sum_congr rfl this, ← Finset.sum_mul]
    have hsum : ∑ a ∈ (T.acts j).filter (fun a => 0 < x a), x a = 1 := by
      rw [Finset.sum_filter, ← hp, hx.2.1 j]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      split_ifs with h
      · rfl
      · exact (le_antisymm (not_lt.1 h) (hx.2.2 a)).symm
    rw [hsum, one_mul]

theorem l41a_ip_le_max (u : Fin T.m → ℝ) (j : Fin T.k) {x : Fin T.m → ℝ} (hx : x ∈ face T (T.parent j)) :
    ip u x ≤ (T.acts j).sup' (let ⟨σ, h⟩ := T.actions_nonempty j; ⟨σ, (l41a_mem_acts T).2 h⟩)
      (T.ustar u) := by
  set M := (T.acts j).sup' _ (T.ustar u)
  have hdec : ip u x = ∑ a ∈ (T.acts j).filter (fun a => 0 < x a), x a * ip u (l41a_cond T j a x) := by
    unfold ip
    rw [Finset.sum_congr rfl (fun τ _ => by rw [l41a_decomp T hx.1 hx.2 τ])]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun τ _ => by ring))
  rw [hdec]
  have hsum : ∑ a ∈ (T.acts j).filter (fun a => 0 < x a), x a = 1 := by
    rw [Finset.sum_filter, ← hx.2, hx.1.2.1 j]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    split_ifs with h
    · rfl
    · exact (le_antisymm (not_lt.1 h) (hx.1.2.2 a)).symm
  calc ∑ a ∈ (T.acts j).filter (fun a => 0 < x a), x a * ip u (l41a_cond T j a x)
      ≤ ∑ a ∈ (T.acts j).filter (fun a => 0 < x a), x a * M := by
        apply Finset.sum_le_sum
        intro a ha
        rw [Finset.mem_filter] at ha
        apply mul_le_mul_of_nonneg_left _ ha.2.le
        calc ip u (l41a_cond T j a x) ≤ T.ustar u a := by
              rw [l41a_ustar_eq]
              exact le_csSup (l41a_bdd T u a) ⟨_, l41a_cond_mem T hx.1 hx.2 ha.1 ha.2, rfl⟩
          _ ≤ M := Finset.le_sup' _ ha.1
    _ = M := by rw [← Finset.sum_mul, hsum, one_mul]

theorem l41a_ustar_best (u : Fin T.m → ℝ) (j : Fin T.k) :
    ∃ a ∈ T.acts j, T.ustar u a = T.ustar u (T.parent j) := by
  have hne : (T.acts j).Nonempty :=
    let ⟨σ, h⟩ := T.actions_nonempty j; ⟨σ, (l41a_mem_acts T).2 h⟩
  obtain ⟨a, ha, hM⟩ := Finset.exists_mem_eq_sup' hne (T.ustar u)
  refine ⟨a, ha, le_antisymm (l41a_ustar_le_parent T u ha) ?_⟩
  rw [l41a_ustar_eq T u (T.parent j)]
  apply csSup_le ((l41a_face_nonempty T _).image _)
  rintro _ ⟨x, hx, rfl⟩
  have := l41a_ip_le_max T u j hx
  rw [← hM]
  convert this using 2

end L41a
end ProperEqExtensive

namespace ProperEqExtensive
namespace L41a

variable (T : TFDP)

noncomputable def l41a_hd (a : Fin T.k → Fin T.m) (τ : Fin T.m) : Fin T.m :=
  match h : T.dec τ with
  | none => τ
  | some j => if τ = a j then l41a_hd a (T.parent j) else τ
termination_by T.depth τ
decreasing_by exact T.depth_lt τ j h

theorem l41a_hd_none (a : Fin T.k → Fin T.m) {τ : Fin T.m} (h : T.dec τ = none) :
    l41a_hd T a τ = τ := by
  rw [l41a_hd]; split <;> simp_all

theorem l41a_hd_some (a : Fin T.k → Fin T.m) {τ : Fin T.m} {j : Fin T.k} (h : T.dec τ = some j) :
    l41a_hd T a τ = if τ = a j then l41a_hd T a (T.parent j) else τ := by
  rw [l41a_hd]
  split
  · simp_all
  · rename_i j' h'
    rw [h] at h'
    cases h'
    rfl

def l41a_lt (v : Fin T.m → ℝ) (τ σ : Fin T.m) : Prop :=
  v σ < v τ ∨ (v σ = v τ ∧ (T.depth τ < T.depth σ ∨ (T.depth τ = T.depth σ ∧ τ < σ)))

theorem l41a_lt_irrefl (v : Fin T.m → ℝ) (τ : Fin T.m) : ¬ l41a_lt T v τ τ := by
  unfold l41a_lt
  rintro (h | ⟨_, h | ⟨_, h⟩⟩) <;> exact lt_irrefl _ h

theorem l41a_lt_trans (v : Fin T.m → ℝ) {a b c : Fin T.m} (h1 : l41a_lt T v a b)
    (h2 : l41a_lt T v b c) : l41a_lt T v a c := by
  unfold l41a_lt at *
  rcases h1 with h1 | ⟨e1, h1⟩ <;> rcases h2 with h2 | ⟨e2, h2⟩
  · left; linarith
  · left; linarith
  · left; linarith
  · right
    refine ⟨by linarith, ?_⟩
    rcases h1 with h1 | ⟨d1, h1⟩ <;> rcases h2 with h2 | ⟨d2, h2⟩
    · left; omega
    · left; omega
    · left; omega
    · right; exact ⟨by omega, lt_trans h1 h2⟩

theorem l41a_lt_total (v : Fin T.m → ℝ) {τ σ : Fin T.m} (hne : τ ≠ σ) :
    l41a_lt T v τ σ ∨ l41a_lt T v σ τ := by
  unfold l41a_lt
  rcases lt_trichotomy (v σ) (v τ) with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases lt_trichotomy (T.depth τ) (T.depth σ) with d | d | d
    · exact Or.inl (Or.inr ⟨h, Or.inl d⟩)
    · rcases lt_trichotomy τ σ with e | e | e
      · exact Or.inl (Or.inr ⟨h, Or.inr ⟨d, e⟩⟩)
      · exact absurd e hne
      · exact Or.inr (Or.inr ⟨h.symm, Or.inr ⟨d.symm, e⟩⟩)
    · exact Or.inr (Or.inr ⟨h.symm, Or.inl d⟩)
  · exact Or.inr (Or.inl h)

noncomputable def l41a_kk (v : Fin T.m → ℝ) (σ : Fin T.m) : ℕ :=
  (Finset.univ.filter (fun τ => l41a_lt T v τ σ)).card

theorem l41a_kk_lt (v : Fin T.m → ℝ) {τ σ : Fin T.m} (h : l41a_lt T v τ σ) :
    l41a_kk T v τ < l41a_kk T v σ := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨τ, by simp [h], by simp [l41a_lt_irrefl]⟩
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    exact l41a_lt_trans T v hb h

theorem l41a_kk_inj (v : Fin T.m → ℝ) {τ σ : Fin T.m} (h : l41a_kk T v τ = l41a_kk T v σ) :
    τ = σ := by
  by_contra hne
  rcases l41a_lt_total T v hne with h1 | h1
  · have := l41a_kk_lt T v h1; omega
  · have := l41a_kk_lt T v h1; omega

theorem l41a_kk_lt_m (v : Fin T.m → ℝ) (σ : Fin T.m) : l41a_kk T v σ < T.m := by
  unfold l41a_kk
  calc _ < (Finset.univ : Finset (Fin T.m)).card :=
        Finset.card_lt_card ((Finset.filter_ssubset (p := fun τ => l41a_lt T v τ σ)).2 ⟨σ, Finset.mem_univ _, l41a_lt_irrefl T v σ⟩)
    _ = T.m := by simp

theorem l41a_v_le_root (v : Fin T.m → ℝ) (hv : ∀ j, ∀ b ∈ T.acts j, v b ≤ v (T.parent j))
    (τ : Fin T.m) : v τ ≤ v T.root := by
  match h : T.dec τ with
  | none => rw [(T.dec_eq_none_iff τ).1 h]
  | some j =>
    exact (hv j τ ((l41a_mem_acts T).2 h)).trans (l41a_v_le_root v hv (T.parent j))
termination_by T.depth τ
decreasing_by exact T.depth_lt τ j h

theorem l41a_kk_root (v : Fin T.m → ℝ) (hv : ∀ j, ∀ b ∈ T.acts j, v b ≤ v (T.parent j)) :
    l41a_kk T v T.root = 0 := by
  unfold l41a_kk
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro τ _ h
  have h1 := l41a_v_le_root T v hv τ
  unfold l41a_lt at h
  rcases h with h | ⟨_, h | ⟨d, h⟩⟩
  · linarith
  · by_cases hτ : τ = T.root
    · subst hτ; exact lt_irrefl _ h
    · have := l41a_depth_root_lt T hτ; omega
  · have hτ : τ ≠ T.root := ne_of_lt h
    have := l41a_depth_root_lt T hτ; omega

theorem l41a_inv (v : Fin T.m → ℝ) (hv : ∀ j, ∀ b ∈ T.acts j, v b ≤ v (T.parent j))
    (a : Fin T.k → Fin T.m) (hav : ∀ j, v (a j) = v (T.parent j)) (r : ℝ) (τ : Fin T.m) :
    ∃ S : Finset (Fin T.m),
      l41a_x T a (fun b => r ^ l41a_kk T v b) τ =
        r ^ l41a_kk T v (l41a_hd T a τ) - ∑ b ∈ S, r ^ l41a_kk T v b ∧
      (∀ b ∈ S, l41a_kk T v (l41a_hd T a τ) < l41a_kk T v b) ∧
      (∀ b ∈ S, ∃ j, T.dec b = some j ∧ T.depth (T.parent j) < T.depth τ) ∧
      v (l41a_hd T a τ) = v τ ∧ T.depth (l41a_hd T a τ) ≤ T.depth τ := by
  match h : T.dec τ with
  | none =>
    have hτ := (T.dec_eq_none_iff τ).1 h
    refine ⟨∅, ?_, by simp, by simp, ?_, ?_⟩
    · rw [l41a_x_none T a _ h, l41a_hd_none T a h, hτ, l41a_kk_root T v hv]; simp
    · rw [l41a_hd_none T a h]
    · rw [l41a_hd_none T a h]
  | some j =>
    rw [l41a_x_some T a _ h, l41a_hd_some T a h]
    by_cases hτ : τ = a j
    · rw [if_pos hτ, if_pos hτ]
      obtain ⟨S, h1, h2, h3, h4, h5⟩ := l41a_inv v hv a hav r (T.parent j)
      have hlt := T.depth_lt τ j h
      have hdisj : Disjoint S ((T.acts j).erase τ) := by
        rw [Finset.disjoint_left]
        intro b hb1 hb2
        obtain ⟨j', hj', hd'⟩ := h3 b hb1
        have := (l41a_mem_acts T).1 (Finset.mem_of_mem_erase hb2)
        rw [hj'] at this
        cases this
        exact lt_irrefl _ hd'
      refine ⟨S ∪ (T.acts j).erase τ, ?_, ?_, ?_, ?_, ?_⟩
      · rw [Finset.sum_union hdisj, h1]; ring
      · intro b hb
        rcases Finset.mem_union.1 hb with hb | hb
        · exact h2 b hb
        · apply l41a_kk_lt
          have hbj := Finset.mem_of_mem_erase hb
          have hvb := hv j b hbj
          have hdb := T.depth_lt b j ((l41a_mem_acts T).1 hbj)
          unfold l41a_lt
          rcases (hvb.trans_eq h4.symm).lt_or_eq with e | e
          · exact Or.inl e
          · exact Or.inr ⟨e, Or.inl (by omega)⟩
      · intro b hb
        rcases Finset.mem_union.1 hb with hb | hb
        · obtain ⟨j', hj', hd'⟩ := h3 b hb
          exact ⟨j', hj', by omega⟩
        · exact ⟨j, (l41a_mem_acts T).1 (Finset.mem_of_mem_erase hb), hlt⟩
      · rw [h4, hτ, hav j]
      · omega
    · rw [if_neg hτ, if_neg hτ]
      exact ⟨∅, by simp, by simp, by simp, rfl, le_refl _⟩
termination_by T.depth τ
decreasing_by exact T.depth_lt τ j h

theorem l41a_geom {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1 / 3) (K m : ℕ) :
    ∑ i ∈ Finset.Ico (K + 1) m, r ^ i ≤ r ^ K / 2 := by
  rw [Finset.sum_Ico_eq_sum_range]
  have : ∑ k ∈ Finset.range (m - (K + 1)), r ^ (K + 1 + k) =
      r ^ (K + 1) * ∑ k ∈ Finset.range (m - (K + 1)), r ^ k := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun k _ => pow_add _ _ _)
  rw [this]
  have hg : ∑ k ∈ Finset.range (m - (K + 1)), r ^ k ≤ 3 / 2 := by
    have hr1 : r ≠ 1 := by intro h; rw [h] at h1; norm_num at h1
    rw [geom_sum_eq hr1, div_le_iff_of_neg (by linarith)]
    have hpow : 0 ≤ r ^ (m - (K + 1)) := pow_nonneg h0 _
    nlinarith
  have hK := pow_nonneg h0 K
  calc r ^ (K + 1) * ∑ k ∈ Finset.range (m - (K + 1)), r ^ k ≤ r ^ (K + 1) * (3 / 2) :=
        mul_le_mul_of_nonneg_left hg (pow_nonneg h0 _)
    _ ≤ r ^ K / 2 := by rw [pow_succ]; nlinarith

theorem l41a_sumS (v : Fin T.m → ℝ) {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1 / 3) (K : ℕ)
    (S : Finset (Fin T.m)) (hS : ∀ b ∈ S, K < l41a_kk T v b) :
    ∑ b ∈ S, r ^ l41a_kk T v b ≤ r ^ K / 2 := by
  rw [← Finset.sum_image (f := fun i => r ^ i) (fun x _ y _ h => l41a_kk_inj T v h)]
  calc ∑ i ∈ S.image (l41a_kk T v), r ^ i ≤ ∑ i ∈ Finset.Ico (K + 1) T.m, r ^ i := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro i hi
          obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hi
          exact Finset.mem_Ico.2 ⟨hS b hb, l41a_kk_lt_m T v b⟩
        · intro _ _ _; exact pow_nonneg h0 _
    _ ≤ r ^ K / 2 := l41a_geom h0 h1 K T.m

theorem l41a_main (u : Fin T.m → ℝ) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 2 / 3) :
    ∃ x, T.IsSeqProperBR u ε x ∧ ∀ σ, (ε / 2) ^ T.m ≤ x σ := by
  have hv : ∀ j, ∀ b ∈ T.acts j, T.ustar u b ≤ T.ustar u (T.parent j) :=
    fun j b hb => l41a_ustar_le_parent T u hb
  choose a ha hav using l41a_ustar_best T u
  have hr0 : 0 < ε / 2 := by positivity
  have hr1 : ε / 2 ≤ 1 / 3 := by linarith
  have bounds : ∀ τ,
      (ε / 2) ^ l41a_kk T (T.ustar u) (l41a_hd T a τ) / 2 ≤
        l41a_x T a (fun b => (ε / 2) ^ l41a_kk T (T.ustar u) b) τ ∧
      l41a_x T a (fun b => (ε / 2) ^ l41a_kk T (T.ustar u) b) τ ≤
        (ε / 2) ^ l41a_kk T (T.ustar u) (l41a_hd T a τ) ∧
      T.ustar u (l41a_hd T a τ) = T.ustar u τ := by
    intro τ
    obtain ⟨S, h1, h2, _, h4, _⟩ := l41a_inv T (T.ustar u) hv a hav (ε / 2) τ
    have hs := l41a_sumS T (T.ustar u) hr0.le hr1 _ S h2
    have hs0 : 0 ≤ ∑ b ∈ S, (ε / 2) ^ l41a_kk T (T.ustar u) b :=
      Finset.sum_nonneg (fun _ _ => pow_nonneg hr0.le _)
    exact ⟨by rw [h1]; linarith, by rw [h1]; linarith, h4⟩
  have hpos : ∀ τ, 0 < l41a_x T a (fun b => (ε / 2) ^ l41a_kk T (T.ustar u) b) τ :=
    fun τ => lt_of_lt_of_le (by positivity) (bounds τ).1
  refine ⟨l41a_x T a (fun b => (ε / 2) ^ l41a_kk T (T.ustar u) b),
    ⟨l41a_x_mem T a ha _ (fun τ => (hpos τ).le), hpos, ?_⟩, ?_⟩
  · intro σ σ' hlt
    obtain ⟨_, b2, b3⟩ := bounds σ
    obtain ⟨c1, _, c3⟩ := bounds σ'
    have hk : l41a_kk T (T.ustar u) (l41a_hd T a σ') < l41a_kk T (T.ustar u) (l41a_hd T a σ) :=
      l41a_kk_lt T _ (Or.inl (by rw [b3, c3]; exact hlt))
    calc _ ≤ (ε / 2) ^ l41a_kk T (T.ustar u) (l41a_hd T a σ) := b2
      _ ≤ (ε / 2) ^ (l41a_kk T (T.ustar u) (l41a_hd T a σ') + 1) :=
          pow_le_pow_of_le_one hr0.le (by linarith) hk
      _ = (ε / 2) * (ε / 2) ^ l41a_kk T (T.ustar u) (l41a_hd T a σ') := by ring
      _ ≤ (ε / 2) * (2 * l41a_x T a (fun b => (ε / 2) ^ l41a_kk T (T.ustar u) b) σ') := by
          gcongr; linarith
      _ = _ := by ring
  · intro σ
    obtain ⟨b1, _, _⟩ := bounds σ
    have hK := l41a_kk_lt_m T (T.ustar u) (l41a_hd T a σ)
    have hp := pow_nonneg hr0.le (l41a_kk T (T.ustar u) (l41a_hd T a σ))
    calc (ε / 2) ^ T.m ≤ (ε / 2) ^ (l41a_kk T (T.ustar u) (l41a_hd T a σ) + 1) :=
          pow_le_pow_of_le_one hr0.le (by linarith) (by omega)
      _ = (ε / 2) * (ε / 2) ^ l41a_kk T (T.ustar u) (l41a_hd T a σ) := by ring
      _ ≤ (ε / 2) ^ l41a_kk T (T.ustar u) (l41a_hd T a σ) / 2 := by nlinarith
      _ ≤ _ := b1

end L41a
end ProperEqExtensive

open ProperEqExtensive
end

section
open Classical

namespace ProperEqExtensive
namespace ALG
open L41a

variable (T : TFDP)

noncomputable def alg_dl (W : Fin T.m → ℝ) (b : Fin T.k → Fin T.m) (τ : Fin T.m) : ℝ :=
  match T.dec τ with
  | none => 0
  | some j => W (b j) - W τ

theorem alg_dl_none (W : Fin T.m → ℝ) (b : Fin T.k → Fin T.m) {τ : Fin T.m}
    (h : T.dec τ = none) : alg_dl T W b τ = 0 := by
  unfold alg_dl; rw [h]

theorem alg_dl_some (W : Fin T.m → ℝ) (b : Fin T.k → Fin T.m) {τ : Fin T.m} {j : Fin T.k}
    (h : T.dec τ = some j) : alg_dl T W b τ = W (b j) - W τ := by
  unfold alg_dl; rw [h]

theorem alg_sum_dec (g : Fin T.k → Fin T.m → ℝ) :
    ∑ a, (match T.dec a with | none => 0 | some j => g j a) = ∑ j, ∑ a ∈ T.acts j, g j a := by
  rw [← Finset.sum_fiberwise Finset.univ T.dec, Fintype.sum_option]
  have h0 : ∑ a ∈ Finset.univ.filter (fun a => T.dec a = none),
      (match T.dec a with | none => 0 | some j => g j a) = 0 := by
    apply Finset.sum_eq_zero
    intro a ha
    rw [(Finset.mem_filter.1 ha).2]
  rw [h0, zero_add]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have hs : Finset.univ.filter (fun a => T.dec a = some j) = T.acts j := by
    ext a; simp [TFDP.acts]
  rw [hs]
  refine Finset.sum_congr rfl (fun a ha => ?_)
  rw [(l41a_mem_acts T).1 ha]

theorem alg_ip_eq (u W : Fin T.m → ℝ) (b : Fin T.k → Fin T.m)
    (hbell : ∀ τ, W τ = u τ + ∑ j ∈ Finset.univ.filter (fun j => T.parent j = τ), W (b j))
    {x : Fin T.m → ℝ} (hx : x ∈ T.seqPoly) :
    ip u x = W T.root - ∑ τ, x τ * alg_dl T W b τ := by
  have hsplit : ip u x = ∑ a, W a * x a - ∑ j, W (b j) * x (T.parent j) := by
    unfold ip
    have e : ∀ τ, u τ * x τ = W τ * x τ -
        (∑ j ∈ Finset.univ.filter (fun j => T.parent j = τ), W (b j)) * x τ := by
      intro τ
      have := hbell τ
      rw [show u τ = W τ - ∑ j ∈ Finset.univ.filter (fun j => T.parent j = τ), W (b j) by linarith]
      ring
    rw [Finset.sum_congr rfl (fun τ _ => e τ), Finset.sum_sub_distrib]
    congr 1
    rw [← Finset.sum_fiberwise Finset.univ T.parent (fun j => W (b j) * x (T.parent j))]
    refine Finset.sum_congr rfl (fun τ _ => ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [(Finset.mem_filter.1 hj).2]
  have hflow : ∑ j, W (b j) * x (T.parent j) =
      ∑ a, (match T.dec a with | none => 0 | some j => W (b j) * x a) := by
    rw [alg_sum_dec T (fun j a => W (b j) * x a)]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [hx.2.1 j, Finset.mul_sum]
  rw [hsplit, hflow, ← Finset.sum_sub_distrib]
  have hpt : ∀ a, W a * x a - (match T.dec a with | none => 0 | some j => W (b j) * x a) =
      (if a = T.root then W T.root else 0) - x a * alg_dl T W b a := by
    intro a
    match h : T.dec a with
    | none =>
      have ha := (T.dec_eq_none_iff a).1 h
      subst ha
      rw [alg_dl_none T W b h, if_pos rfl, hx.1]; ring
    | some j =>
      have ha : a ≠ T.root := fun e => by rw [(T.dec_eq_none_iff a).2 e] at h; cases h
      rw [alg_dl_some T W b h, if_neg ha]; ring
  rw [Finset.sum_congr rfl (fun a _ => hpt a), Finset.sum_sub_distrib, Finset.sum_ite_eq']
  simp

theorem alg_dl_nonneg (W : Fin T.m → ℝ) (b : Fin T.k → Fin T.m)
    (hmax : ∀ j, ∀ a ∈ T.acts j, W a ≤ W (b j)) (τ : Fin T.m) : 0 ≤ alg_dl T W b τ := by
  match h : T.dec τ with
  | none => rw [alg_dl_none T W b h]
  | some j =>
    rw [alg_dl_some T W b h]
    have := hmax j τ ((l41a_mem_acts T).2 h)
    linarith

theorem alg_pure_path (σ : Fin T.m) (c : Fin T.k → Fin T.m)
    (hc : ∀ j a, a ∈ T.acts j → T.Anc a σ → c j = a) (τ : Fin T.m) (hτ : T.Anc τ σ) :
    l41a_x T c 0 τ = 1 := by
  match h : T.dec τ with
  | none => exact l41a_x_none T _ 0 h
  | some j =>
    rw [l41a_x_some T _ 0 h]
    have hτa : τ ∈ T.acts j := (l41a_mem_acts T).2 h
    rw [if_pos (hc j τ hτa hτ).symm]
    simp only [Pi.zero_apply, Finset.sum_const_zero, sub_zero]
    have hp : T.Anc (T.parent j) σ :=
      Relation.ReflTransGen.trans (Relation.ReflTransGen.single ⟨j, h, rfl⟩) hτ
    exact alg_pure_path σ c hc (T.parent j) hp
termination_by T.depth τ
decreasing_by exact T.depth_lt τ j h

noncomputable def alg_c (σ : Fin T.m) (b : Fin T.k → Fin T.m) (j : Fin T.k) : Fin T.m :=
  if h : ∃ a ∈ T.acts j, T.Anc a σ then h.choose else b j

theorem alg_ustar_eq (u W : Fin T.m → ℝ) (b : Fin T.k → Fin T.m) (hb : ∀ j, b j ∈ T.acts j)
    (hmax : ∀ j, ∀ a ∈ T.acts j, W a ≤ W (b j))
    (hbell : ∀ τ, W τ = u τ + ∑ j ∈ Finset.univ.filter (fun j => T.parent j = τ), W (b j))
    (σ : Fin T.m) :
    T.ustar u σ = W T.root - ∑ τ ∈ Finset.univ.filter (fun τ => T.Anc τ σ), alg_dl T W b τ := by
  have hdl := alg_dl_nonneg T W b hmax
  apply le_antisymm
  · rw [l41a_ustar_eq]
    apply csSup_le ((l41a_face_nonempty T σ).image _)
    rintro _ ⟨x, hx, rfl⟩
    show ip u x ≤ _
    rw [alg_ip_eq T u W b hbell hx.1]
    have h1 : ∑ τ ∈ Finset.univ.filter (fun τ => T.Anc τ σ), alg_dl T W b τ =
        ∑ τ ∈ Finset.univ.filter (fun τ => T.Anc τ σ), x τ * alg_dl T W b τ := by
      refine Finset.sum_congr rfl (fun τ hτ => ?_)
      have hA := (Finset.mem_filter.1 hτ).2
      have : x τ = 1 := le_antisymm (l41a_le_one T hx.1 τ) (hx.2 ▸ l41a_le_anc T hx.1 hA)
      rw [this, one_mul]
    have h2 : ∑ τ ∈ Finset.univ.filter (fun τ => T.Anc τ σ), x τ * alg_dl T W b τ ≤
        ∑ τ, x τ * alg_dl T W b τ :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun τ _ _ => mul_nonneg (hx.1.2.2 τ) (hdl τ))
    linarith
  · have hcs : ∀ j a, a ∈ T.acts j → T.Anc a σ → alg_c T σ b j = a := by
      intro j a ha hA
      have hex : ∃ a ∈ T.acts j, T.Anc a σ := ⟨a, ha, hA⟩
      unfold alg_c
      rw [dif_pos hex]
      exact l41a_act_unique T hex.choose_spec.1 ha hex.choose_spec.2 hA
    have hcm : ∀ j, alg_c T σ b j ∈ T.acts j := by
      intro j
      unfold alg_c
      split_ifs with h
      · exact h.choose_spec.1
      · exact hb j
    set z := l41a_x T (alg_c T σ b) 0 with hz
    have hzmem : z ∈ T.seqPoly := l41a_x_mem T _ hcm 0 (l41a_pure_nonneg T _)
    have hzσ : z σ = 1 := alg_pure_path T σ _ hcs σ Relation.ReflTransGen.refl
    have hle : ip u z ≤ T.ustar u σ := by
      rw [l41a_ustar_eq]
      exact le_csSup (l41a_bdd T u σ) ⟨z, ⟨hzmem, hzσ⟩, rfl⟩
    rw [alg_ip_eq T u W b hbell hzmem] at hle
    have hsum : ∑ τ, z τ * alg_dl T W b τ =
        ∑ τ ∈ Finset.univ.filter (fun τ => T.Anc τ σ), alg_dl T W b τ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl (fun τ _ => ?_)
      split_ifs with hA
      · rw [hz, alg_pure_path T σ _ hcs τ hA, one_mul]
      · match h : T.dec τ with
        | none => rw [alg_dl_none T W b h, mul_zero]
        | some j =>
          rw [hz, l41a_x_some T _ 0 h]
          split_ifs with hτ
          · have : alg_dl T W b τ = 0 := by
              rw [alg_dl_some T W b h]
              have hc : alg_c T σ b j = b j := by
                unfold alg_c
                rw [dif_neg]
                rintro ⟨a, ha, hAa⟩
                have := hcs j a ha hAa
                exact hA (by rw [hτ, this]; exact hAa)
              rw [hτ, hc]; ring
            rw [this, mul_zero]
          · simp
    linarith

end ALG
end ProperEqExtensive
end

section
open Classical

namespace ProperEqExtensive
namespace ALG
open L41a

theorem alg_getD_map_range {β : Type} (m : ℕ) (f : ℕ → β) (d : β) (τ : ℕ) :
    ((List.range m).map f).getD τ d = if τ < m then f τ else d := by
  split_ifs with h
  · simp [List.getD_eq_getElem?_getD, h]
  · simp [List.getD_eq_getElem?_getD, h]

theorem alg_sum_filter_range {R : Type} [AddCommMonoid R] (m : ℕ) (p : ℕ → Bool) (f : ℕ → R) :
    (((List.range m).filter p).map f).sum = ∑ i : Fin m, if p i then f i else 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.filter_append, List.map_append, List.sum_append, ih,
      Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    congr 1
    by_cases hp : p m <;> simp [hp]

theorem alg_len_filter_range (m : ℕ) (p : ℕ → Bool) :
    ((List.range m).filter p).length = (Finset.univ.filter (fun i : Fin m => p i = true)).card := by
  have h := alg_sum_filter_range (R := ℕ) m p (fun _ => 1)
  rw [List.map_const', List.sum_replicate, smul_eq_mul, mul_one] at h
  rw [h, Finset.card_filter]

theorem alg_find_congr (l : List ℕ) (p q : ℕ → Bool) (h : ∀ x ∈ l, p x = q x) :
    l.find? p = l.find? q := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ha := h a (by simp)
    simp only [List.find?_cons, ha]
    rw [ih (fun x hx => h x (by simp [hx]))]

theorem alg_any_congr {α : Type} (l : List α) (p q : α → Bool) (h : ∀ x ∈ l, p x = q x) :
    l.any p = l.any q := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.any_cons, h a (by simp)]
    rw [ih (fun x hx => h x (by simp [hx]))]

theorem alg_bestOf_spec (us : List ℚ) (S : List (List Bool)) (as : List ℕ) (h : as ≠ []) :
    bestOf us S as ∈ as ∧
      ∀ b ∈ as, valS us (S.getD b []) ≤ valS us (S.getD (bestOf us S as) []) := by
  obtain ⟨a, ha, hmax⟩ := as.toFinset.exists_max_image (fun b => valS us (S.getD b []))
    (by obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil as h; exact ⟨x, by simpa using hx⟩)
  rw [List.mem_toFinset] at ha
  unfold bestOf
  cases hf : as.find? (fun a => as.all (fun b => decide (valS us (S.getD b []) ≤
      valS us (S.getD a [])))) with
  | none =>
    exfalso
    have := List.find?_eq_none.1 hf a ha
    apply this
    simp only [List.all_eq_true, decide_eq_true_eq]
    intro b hb
    exact hmax b (by simpa using hb)
  | some c =>
    have hc := List.find?_some hf
    simp only [List.all_eq_true, decide_eq_true_eq] at hc
    exact ⟨List.mem_of_find?_eq_some hf, hc⟩

theorem alg_bestOf_congr (us : List ℚ) (S S' : List (List Bool)) (as : List ℕ)
    (h : ∀ a ∈ as, S.getD a [] = S'.getD a []) : bestOf us S as = bestOf us S' as := by
  unfold bestOf
  rw [alg_find_congr as _ _ (fun x hx => ?_)]
  rw [Bool.eq_iff_iff]
  simp only [List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro H b hb; rw [← h b hb, ← h x hx]; exact H b hb
  · intro H b hb; rw [h b hb, h x hx]; exact H b hb

theorem alg_decN_zero {k : ℕ} (o : Option (Fin k)) : decN o = 0 ↔ o = none := by
  cases o <;> simp [decN]

theorem alg_decN_succ {k : ℕ} (o : Option (Fin k)) (j : Fin k) :
    decN o = j.val + 1 ↔ o = some j := by
  cases o with
  | none => simp [decN]
  | some i => simp [decN, Fin.ext_iff]

section
variable (T : TFDP) (u : Fin T.m → ℚ)

theorem alg_M : M (dataOf T u) = T.m := by simp [M, dataOf]
theorem alg_K : K (dataOf T u) = T.k := by simp [K, dataOf]
theorem alg_len_us : (dataOf T u).2.2.2.length = T.m := by simp [dataOf]

theorem alg_decOf (σ : ℕ) (h : σ < T.m) : decOf (dataOf T u) σ = decN (T.dec ⟨σ, h⟩) := by
  simp [decOf, dataOf, List.getD_eq_getElem?_getD, h]

theorem alg_parOf (j : ℕ) (h : j < T.k) : parOf (dataOf T u) j = T.parent ⟨j, h⟩ := by
  simp [parOf, dataOf, List.getD_eq_getElem?_getD, h]

theorem alg_us (i : ℕ) (h : i < T.m) : (dataOf T u).2.2.2.getD i 0 = u ⟨i, h⟩ := by
  simp [dataOf, List.getD_eq_getElem?_getD, h]

theorem alg_mem_acts (j : Fin T.k) (a : ℕ) :
    a ∈ (actsL (dataOf T u)).getD j [] ↔ ∃ h : a < T.m, T.dec ⟨a, h⟩ = some j := by
  rw [actsL, alg_getD_map_range, if_pos (by rw [alg_K]; exact j.2)]
  simp only [List.mem_filter, List.mem_range, alg_M, beq_iff_eq]
  constructor
  · rintro ⟨h, e⟩
    exact ⟨h, (alg_decN_succ _ j).1 (by rw [← alg_decOf T u a h]; exact e)⟩
  · rintro ⟨h, e⟩
    exact ⟨h, by rw [alg_decOf T u a h]; exact (alg_decN_succ _ j).2 e⟩

theorem alg_acts_ne (j : Fin T.k) : (actsL (dataOf T u)).getD j [] ≠ [] := by
  obtain ⟨σ, hσ⟩ := T.actions_nonempty j
  intro h
  have := (alg_mem_acts T u j σ).2 ⟨σ.2, by simpa using hσ⟩
  rw [h] at this
  simp at this

theorem alg_mem_kids (τ : Fin T.m) (j : ℕ) :
    j ∈ (kidsJ (dataOf T u)).getD τ [] ↔ ∃ h : j < T.k, T.parent ⟨j, h⟩ = τ := by
  rw [kidsJ, alg_getD_map_range, if_pos (by rw [alg_M]; exact τ.2)]
  simp only [List.mem_filter, List.mem_range, alg_K, beq_iff_eq]
  constructor
  · rintro ⟨h, e⟩
    exact ⟨h, Fin.ext (by rw [← alg_parOf T u j h]; exact e)⟩
  · rintro ⟨h, e⟩
    exact ⟨h, by rw [alg_parOf T u j h, e]⟩

theorem alg_valS (s : List Bool) :
    valS (dataOf T u).2.2.2 s = ∑ i : Fin T.m, if s.getD i false then u i else 0 := by
  unfold valS
  rw [alg_sum_filter_range]
  have e1 : ∀ i : Fin T.m, (if s.getD i false then u i else 0) =
      (fun n : ℕ => if s.getD n false then (dataOf T u).2.2.2.getD n 0 else 0) i := by
    intro i
    simp only
    split_ifs
    · rw [alg_us T u i i.2]
    · rfl
  rw [Finset.sum_congr rfl (fun i _ => e1 i)]
  rw [Fin.sum_univ_eq_sum_range (fun n : ℕ => if s.getD n false then (dataOf T u).2.2.2.getD n 0 else 0),
    Fin.sum_univ_eq_sum_range (fun n : ℕ => if s.getD n false then (dataOf T u).2.2.2.getD n 0 else 0),
    alg_len_us]

end

end ALG
end ProperEqExtensive
end

section
open Classical

namespace ProperEqExtensive
namespace ALG
open L41a

section
variable (T : TFDP) (u : Fin T.m → ℚ)

def alg_S (n : ℕ) : List (List Bool) :=
  (Sstep ((dataOf T u).2.2.2, actsL (dataOf T u), kidsJ (dataOf T u)))^[n] []

def alg_bN (n j : ℕ) : ℕ :=
  bestOf (dataOf T u).2.2.2 (alg_S T u n) ((actsL (dataOf T u)).getD j [])

theorem alg_bN_spec (n : ℕ) (j : Fin T.k) :
    ∃ h : alg_bN T u n j < T.m, T.dec ⟨alg_bN T u n j, h⟩ = some j :=
  (alg_mem_acts T u j _).1 (alg_bestOf_spec _ _ _ (alg_acts_ne T u j)).1

def alg_bF (n : ℕ) (j : Fin T.k) : Fin T.m := ⟨alg_bN T u n j, (alg_bN_spec T u n j).1⟩

theorem alg_bF_dec (n : ℕ) (j : Fin T.k) : T.dec (alg_bF T u n j) = some j :=
  (alg_bN_spec T u n j).2

theorem alg_bF_max (n : ℕ) (j : Fin T.k) (a : Fin T.m) (ha : T.dec a = some j) :
    valS (dataOf T u).2.2.2 ((alg_S T u n).getD a []) ≤
      valS (dataOf T u).2.2.2 ((alg_S T u n).getD (alg_bF T u n j) []) :=
  (alg_bestOf_spec _ _ _ (alg_acts_ne T u j)).2 a ((alg_mem_acts T u j a).2 ⟨a.2, ha⟩)

theorem alg_Sstep_getD (S : List (List Bool)) (τ : Fin T.m) :
    (Sstep ((dataOf T u).2.2.2, actsL (dataOf T u), kidsJ (dataOf T u)) S).getD τ [] =
      (List.range T.m).map (fun i => i == (τ : ℕ) ||
        ((kidsJ (dataOf T u)).getD τ []).any (fun j =>
          (S.getD (bestOf (dataOf T u).2.2.2 S ((actsL (dataOf T u)).getD j [])) []).getD i
            false)) := by
  unfold Sstep
  simp only
  rw [alg_len_us, alg_getD_map_range, if_pos τ.2]

theorem alg_S_succ_getD (n : ℕ) (τ : Fin T.m) :
    (alg_S T u (n + 1)).getD τ [] =
      (List.range T.m).map (fun i => i == (τ : ℕ) ||
        ((kidsJ (dataOf T u)).getD τ []).any (fun j =>
          ((alg_S T u n).getD (alg_bN T u n j) []).getD i false)) := by
  rw [alg_S, Function.iterate_succ_apply', ← alg_S, alg_Sstep_getD]
  rfl

theorem alg_S_bit (n : ℕ) (τ : Fin T.m) (i : ℕ) :
    ((alg_S T u (n + 1)).getD τ []).getD i false = true ↔
      ∃ hi : i < T.m, ((⟨i, hi⟩ : Fin T.m) = τ ∨ ∃ j : Fin T.k, T.parent j = τ ∧
        ((alg_S T u n).getD (alg_bF T u n j) []).getD i false = true) := by
  rw [alg_S_succ_getD, alg_getD_map_range]
  by_cases hi : i < T.m
  · rw [if_pos hi]
    simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true]
    constructor
    · rintro (h | ⟨j, hj, h⟩)
      · exact ⟨hi, Or.inl (Fin.ext h)⟩
      · obtain ⟨hjk, hp⟩ := (alg_mem_kids T u τ j).1 hj
        exact ⟨hi, Or.inr ⟨⟨j, hjk⟩, hp, h⟩⟩
    · rintro ⟨_, h | ⟨j, hj, h⟩⟩
      · exact Or.inl (by rw [← h])
      · exact Or.inr ⟨j, (alg_mem_kids T u τ j).2 ⟨j.2, hj⟩, h⟩
  · rw [if_neg hi]
    simp [hi]

theorem alg_S_anc (n : ℕ) (τ : Fin T.m) (i : ℕ)
    (h : ((alg_S T u n).getD τ []).getD i false = true) : ∃ hi : i < T.m, T.Anc τ ⟨i, hi⟩ := by
  induction n generalizing τ i with
  | zero => simp [alg_S] at h
  | succ n ih =>
    obtain ⟨hi, h | ⟨j, hj, h⟩⟩ := (alg_S_bit T u n τ i).1 h
    · exact ⟨hi, by rw [h]; exact Relation.ReflTransGen.refl⟩
    · obtain ⟨hi', hA⟩ := ih _ i h
      refine ⟨hi', Relation.ReflTransGen.trans (Relation.ReflTransGen.single ⟨j, alg_bF_dec T u n j, hj⟩) hA⟩

theorem alg_S_val (n : ℕ) (τ : Fin T.m) :
    valS (dataOf T u).2.2.2 ((alg_S T u (n + 1)).getD τ []) = u τ +
      ∑ j ∈ Finset.univ.filter (fun j => T.parent j = τ),
        valS (dataOf T u).2.2.2 ((alg_S T u n).getD (alg_bF T u n j) []) := by
  simp only [alg_valS]
  simp_rw [← Finset.sum_filter]
  set F : Fin T.k → Finset (Fin T.m) := fun j => Finset.univ.filter
    (fun i : Fin T.m => ((alg_S T u n).getD (alg_bF T u n j) []).getD i false = true) with hF
  have hset : Finset.univ.filter (fun i : Fin T.m => ((alg_S T u (n + 1)).getD τ []).getD i false = true) =
      insert τ ((Finset.univ.filter (fun j => T.parent j = τ)).biUnion F) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_biUnion,
      hF]
    rw [alg_S_bit]
    constructor
    · rintro ⟨_, h | h⟩
      · exact Or.inl (by rw [← h])
      · exact Or.inr h
    · rintro (h | h)
      · exact ⟨i.2, Or.inl (by rw [h])⟩
      · exact ⟨i.2, Or.inr h⟩
  have hnot : τ ∉ (Finset.univ.filter (fun j => T.parent j = τ)).biUnion F := by
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, hF]
    rintro ⟨j, hj, h⟩
    obtain ⟨_, hA⟩ := alg_S_anc T u n _ _ h
    apply l41a_not_anc_parent T ((l41a_mem_acts T).2 (alg_bF_dec T u n j))
    rw [hj]; exact hA
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ.filter (fun j => T.parent j = τ))) F := by
    intro j hj j' hj' hne
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hj hj'
    rw [Function.onFun, Finset.disjoint_left]
    intro i h1 h2
    simp only [hF, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    obtain ⟨_, hA1⟩ := alg_S_anc T u n _ _ h1
    obtain ⟨_, hA2⟩ := alg_S_anc T u n _ _ h2
    have key : ∀ a b : Fin T.k, T.parent a = τ → T.parent b = τ → a ≠ b →
        ¬ T.Anc (alg_bF T u n a) (alg_bF T u n b) := by
      intro a b ha hb hab hA
      rcases (l41a_anc_child T (alg_bF_dec T u n b)).1 hA with e | e
      · apply hab
        have := alg_bF_dec T u n a
        rw [e, alg_bF_dec T u n b] at this
        exact (Option.some_inj.1 this).symm
      · rw [hb, ← ha] at e
        exact l41a_not_anc_parent T ((l41a_mem_acts T).2 (alg_bF_dec T u n a)) e
    rcases l41a_anc_total T hA1 hA2 with e | e
    · exact key j j' hj hj' hne e
    · exact key j' j hj' hj (Ne.symm hne) e
  rw [hset, Finset.sum_insert hnot, Finset.sum_biUnion hdisj]

noncomputable def alg_h (τ : Fin T.m) : ℕ := (Finset.univ.filter (fun i => T.Anc i τ ∧ i ≠ τ)).card

theorem alg_h_lt (τ : Fin T.m) : alg_h T τ < T.m := by
  unfold alg_h
  calc _ < (Finset.univ : Finset (Fin T.m)).card :=
        Finset.card_lt_card ((Finset.filter_ssubset).2 ⟨τ, Finset.mem_univ _, by simp⟩)
    _ = T.m := by simp

theorem alg_h_child {σ : Fin T.m} {j : Fin T.k} (h : T.dec σ = some j) :
    alg_h T σ = alg_h T (T.parent j) + 1 := by
  have hσ : σ ∈ T.acts j := (l41a_mem_acts T).2 h
  have e1 : Finset.univ.filter (fun i => T.Anc i σ ∧ i ≠ σ) =
      Finset.univ.filter (fun i => T.Anc i (T.parent j)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [l41a_anc_child T h]
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · exact absurd h1 h2
      · exact h1
    · intro h1
      refine ⟨Or.inr h1, ?_⟩
      rintro rfl
      exact l41a_not_anc_parent T hσ h1
  have e2 : Finset.univ.filter (fun i => T.Anc i (T.parent j)) =
      insert (T.parent j) (Finset.univ.filter (fun i => T.Anc i (T.parent j) ∧ i ≠ T.parent j)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro h1
      by_cases e : i = T.parent j
      · exact Or.inl e
      · exact Or.inr ⟨h1, e⟩
    · rintro (e | ⟨h1, _⟩)
      · rw [e]; exact Relation.ReflTransGen.refl
      · exact h1
  unfold alg_h
  rw [e1, e2, Finset.card_insert_of_notMem (by simp)]

theorem alg_h_root : alg_h T T.root = 0 := by
  unfold alg_h
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro i _ ⟨h1, h2⟩
  exact h2 (l41a_anc_root' T h1)

theorem alg_S_stab (n : ℕ) (τ : Fin T.m) (h : T.m ≤ alg_h T τ + n) :
    (alg_S T u (n + 1)).getD τ [] = (alg_S T u n).getD τ [] := by
  induction n generalizing τ with
  | zero => have := alg_h_lt T τ; omega
  | succ n ih =>
    have hag : ∀ j : Fin T.k, T.parent j = τ → ∀ a : Fin T.m, T.dec a = some j →
        (alg_S T u (n + 1)).getD a [] = (alg_S T u n).getD a [] := by
      intro j hj a ha
      apply ih
      rw [alg_h_child T ha, hj]; omega
    rw [alg_S_succ_getD, alg_S_succ_getD]
    congr 1
    funext i
    congr 1
    apply alg_any_congr
    intro j hj
    obtain ⟨hjk, hp⟩ := (alg_mem_kids T u τ j).1 hj
    have hb : alg_bN T u (n + 1) j = alg_bN T u n j := by
      unfold alg_bN
      apply alg_bestOf_congr
      intro a ha
      obtain ⟨ha', hd⟩ := (alg_mem_acts T u ⟨j, hjk⟩ a).1 ha
      exact hag ⟨j, hjk⟩ hp ⟨a, ha'⟩ hd
    rw [hb]
    have := hag ⟨j, hjk⟩ hp (alg_bF T u n ⟨j, hjk⟩) (alg_bF_dec T u n _)
    exact congrArg (fun l => l.getD i false) this

theorem alg_Sf : Sf (dataOf T u) = alg_S T u T.m := by
  unfold Sf alg_S; rw [alg_M]

theorem alg_bestF (j : Fin T.k) : bestF (dataOf T u) j = alg_bF T u T.m j := by
  unfold bestF; rw [alg_Sf]; rfl

theorem alg_bell (τ : Fin T.m) :
    Wv (dataOf T u) τ = u τ + ∑ j ∈ Finset.univ.filter (fun j => T.parent j = τ),
      Wv (dataOf T u) (alg_bF T u T.m j) := by
  unfold Wv
  rw [alg_Sf, ← alg_S_stab T u T.m τ (by omega), alg_S_val]

theorem alg_Wmax (j : Fin T.k) (a : Fin T.m) (ha : T.dec a = some j) :
    Wv (dataOf T u) a ≤ Wv (dataOf T u) (alg_bF T u T.m j) := by
  unfold Wv; rw [alg_Sf]; exact alg_bF_max T u T.m j a ha

end

end ALG
end ProperEqExtensive
end

section
open Classical

namespace ProperEqExtensive
namespace ALG
open L41a

section
variable (T : TFDP) (u : Fin T.m → ℚ)

def alg_A (n : ℕ) : List (List Bool) :=
  (Astep ((dataOf T u).1, pseqL (dataOf T u)))^[n] []

theorem alg_pseq (σ : Fin T.m) : (pseqL (dataOf T u)).getD σ 0 = (T.pseq σ : ℕ) := by
  rw [pseqL, alg_getD_map_range, if_pos (by rw [alg_M]; exact σ.2), alg_decOf T u σ σ.2]
  cases h : T.dec σ with
  | none => simp [decN, TFDP.pseq, h]
  | some j => simp [decN, TFDP.pseq, h, alg_parOf T u j j.2]

theorem alg_A_bit (n : ℕ) (σ : Fin T.m) (i : ℕ) :
    ((alg_A T u (n + 1)).getD σ []).getD i false = true ↔
      ∃ hi : i < T.m, ((⟨i, hi⟩ : Fin T.m) = σ ∨
        (σ ≠ T.root ∧ ((alg_A T u n).getD (T.pseq σ) []).getD i false = true)) := by
  rw [alg_A, Function.iterate_succ_apply', ← alg_A]
  unfold Astep
  simp only [pseqL, List.length_map, List.length_range, alg_M]
  rw [alg_getD_map_range, if_pos σ.2]
  have hp := alg_pseq T u σ
  simp only [pseqL, alg_M] at hp
  rw [hp, alg_getD_map_range]
  by_cases hi : i < T.m
  · rw [if_pos hi]
    simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, bne_iff_ne, ne_eq]
    have e : (σ : ℕ) = (dataOf T u).1 ↔ σ = T.root := by
      rw [Fin.ext_iff]; rfl
    rw [e]
    constructor
    · rintro (h | h)
      · exact ⟨hi, Or.inl (Fin.ext h)⟩
      · exact ⟨hi, Or.inr h⟩
    · rintro ⟨_, h | h⟩
      · exact Or.inl (by rw [← h])
      · exact Or.inr h
  · rw [if_neg hi]; simp [hi]

theorem alg_A_spec (n : ℕ) (σ : Fin T.m) (h : alg_h T σ < n) (i : Fin T.m) :
    ((alg_A T u n).getD σ []).getD i false = true ↔ T.Anc i σ := by
  induction n generalizing σ with
  | zero => omega
  | succ n ih =>
    rw [alg_A_bit]
    simp only [i.2, exists_true_left, Fin.eta]
    cases hd : T.dec σ with
    | none =>
      have hr := (T.dec_eq_none_iff σ).1 hd
      subst hr
      constructor
      · rintro (e | ⟨e, _⟩)
        · rw [e]; exact Relation.ReflTransGen.refl
        · exact absurd rfl e
      · intro hA; exact Or.inl (l41a_anc_root' T hA)
    | some j =>
      have hne : σ ≠ T.root := fun e => by rw [(T.dec_eq_none_iff σ).2 e] at hd; cases hd
      have hps : T.pseq σ = T.parent j := by simp [TFDP.pseq, hd]
      rw [hps, ih (T.parent j) (by rw [alg_h_child T hd] at h; omega), l41a_anc_child T hd]
      constructor
      · rintro (e | ⟨_, e⟩)
        · exact Or.inl e
        · exact Or.inr e
      · rintro (e | e)
        · exact Or.inl e
        · exact Or.inr ⟨hne, e⟩

theorem alg_Af : Af (dataOf T u) = alg_A T u T.m := by
  unfold Af alg_A; rw [alg_M]

theorem alg_anc (σ i : Fin T.m) : anc (dataOf T u) σ i = true ↔ T.Anc i σ := by
  unfold anc; rw [alg_Af]; exact alg_A_spec T u T.m σ (alg_h_lt T σ) i

noncomputable def alg_W (τ : Fin T.m) : ℝ := (Wv (dataOf T u) τ : ℝ)

theorem alg_dv (τ : Fin T.m) :
    (dv (dataOf T u) τ : ℝ) = alg_dl T (alg_W T u) (alg_bF T u T.m) τ := by
  unfold dv
  rw [alg_decOf T u τ τ.2]
  cases h : T.dec τ with
  | none => simp [decN, alg_dl_none T _ _ h]
  | some j =>
    simp only [decN, Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel]
    rw [alg_dl_some T _ _ h, alg_bestF]
    unfold alg_W
    push_cast; rfl

theorem alg_ustar (σ : Fin T.m) :
    T.ustar (ratVec u) σ = alg_W T u T.root -
      ∑ τ ∈ Finset.univ.filter (fun τ => T.Anc τ σ), alg_dl T (alg_W T u) (alg_bF T u T.m) τ := by
  apply alg_ustar_eq
  · intro j; exact (l41a_mem_acts T).2 (alg_bF_dec T u T.m j)
  · intro j a ha
    unfold alg_W
    exact_mod_cast alg_Wmax T u j a ((l41a_mem_acts T).1 ha)
  · intro τ
    unfold alg_W
    rw [alg_bell T u τ]
    push_cast
    rfl

theorem alg_Ust (σ : Fin T.m) : (Ust (dataOf T u) σ : ℝ) = T.ustar (ratVec u) σ := by
  rw [alg_ustar]
  unfold Ust
  rw [alg_M, alg_sum_filter_range]
  push_cast
  rw [Finset.sum_filter]
  have e : ((dataOf T u).1) = (T.root : ℕ) := rfl
  rw [e]
  unfold alg_W
  congr 1
  refine Finset.sum_congr rfl (fun τ _ => ?_)
  by_cases hA : T.Anc τ σ
  · rw [if_pos ((alg_anc T u σ τ).2 hA), if_pos hA]
    push_cast
    exact alg_dv T u τ
  · rw [if_neg (fun h => hA ((alg_anc T u σ τ).1 h)), if_neg hA]
    simp

theorem alg_hh (σ : Fin T.m) : hh (dataOf T u) σ = alg_h T σ := by
  unfold hh alg_h
  rw [alg_M, alg_len_filter_range]
  congr 1
  apply Finset.filter_congr
  intro i _
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, alg_anc, Fin.val_inj]

noncomputable abbrev alg_T' : TFDP :=
  { T with depth := alg_h T, depth_lt := fun σ j h => by rw [alg_h_child T h]; omega }

theorem alg_lt_iff (x y : ℚ) (a b c e : ℕ) :
    (decide (x < y) || (!decide (y < x) && (decide (a < b) || (decide (a = b) && decide (c < e))))) =
      true ↔ ((x : ℝ) < y ∨ ((x : ℝ) = y ∧ (a < b ∨ (a = b ∧ c < e)))) := by
  rw [Rat.cast_lt, Rat.cast_inj]
  rcases lt_trichotomy x y with h | h | h
  · simp [h]
  · simp [h]
  · have h1 : ¬ x < y := not_lt.2 h.le
    have h2 : x ≠ y := h.ne'
    simp [h1, h2, h]

theorem alg_kk (σ : Fin T.m) :
    kk (dataOf T u) σ = l41a_kk (alg_T' T) (T.ustar (ratVec u)) σ := by
  unfold kk l41a_kk
  rw [alg_M, alg_len_filter_range]
  congr 1
  apply Finset.filter_congr
  intro τ _
  unfold ltK l41a_lt
  rw [← alg_Ust, ← alg_Ust, alg_hh, alg_hh]
  exact alg_lt_iff _ _ _ _ _ _

end

end ALG
end ProperEqExtensive
end

section
open Classical

namespace ProperEqExtensive.PPADRed.CP
open ProperEqExtensive ProperEqExtensive.PPADRed ProperEqExtensive.ALG

theorem take_ofFn_sum' {n : ℕ} (f : Fin n → ℕ) (i : ℕ) :
    ((List.ofFn f).take i).sum = ∑ j ∈ Finset.univ.filter (fun j : Fin n => (j : ℕ) < i), f j := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ]
    cases i with
    | zero => simp
    | succ i =>
      rw [List.take_succ_cons, List.sum_cons, ih (fun j => f j.succ) i]
      rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_succ]
      simp [Fin.val_succ]

theorem map_val_filter (m : ℕ) (q : Fin m → Bool) (q' : ℕ → Bool) (h : ∀ σ : Fin m, q σ = q' σ.val) :
    ((List.finRange m).filter q).map Fin.val = (List.range m).filter q' := by
  rw [← finRange_map_val, List.filter_map]
  congr 1
  apply List.filter_congr
  intro σ _
  simp [h]

theorem headD_map_val {m : ℕ} (l : List (Fin m)) (d : Fin m) : (l.headD d).val = (l.map Fin.val).headD d.val := by
  cases l <;> rfl

theorem decN'_eq {k : ℕ} (o : Option (Fin k)) : decN' o = decN o := by cases o <;> rfl

section
variable (Γ : EFG)

theorem pd_dOf (i : Fin Γ.n) : pd (dOf Γ) i = dataOf (Γ.T i) (fun _ => 0) := by
  simp [pd, dOf, List.getD_eq_getElem?_getD]

theorem nP_dOf : nP (dOf Γ) = Γ.n := by simp [nP, dOf]

theorem mP_dOf (i : Fin Γ.n) : mP (dOf Γ) i = (Γ.T i).m := by rw [mP, pd_dOf, alg_M]
theorem kP_dOf (i : Fin Γ.n) : kP (dOf Γ) i = (Γ.T i).k := by rw [kP, pd_dOf, alg_K]
theorem rootP_dOf (i : Fin Γ.n) : rootP (dOf Γ) i = (Γ.T i).root := by rw [rootP, pd_dOf]; rfl

theorem range_map_mP (i : ℕ) (hi : i ≤ Γ.n) :
    (List.range i).map (mP (dOf Γ)) = (List.ofFn (fun j => (Γ.T j).m)).take i := by
  apply List.ext_getElem
  · simp; omega
  · intro q h1 h2
    simp only [List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_ofFn]
    simp only [List.length_map, List.length_range] at h1
    exact mP_dOf Γ ⟨q, by omega⟩

theorem offP_dOf (i : Fin Γ.n) : offP (dOf Γ) i = Γ.off i := by
  rw [offP, range_map_mP Γ i i.2.le, take_ofFn_sum']
  rfl

theorem dimP_dOf : dimP (dOf Γ) = Γ.dim := by
  rw [dimP, offP, nP_dOf, range_map_mP Γ Γ.n le_rfl, List.take_of_length_le (by simp), List.sum_ofFn]
  rfl

theorem off_add_le (i : Fin Γ.n) : Γ.off i + (Γ.T i).m ≤ Γ.dim := by
  have h1 : Γ.off i + (Γ.T i).m = ∑ j ∈ Finset.univ.filter (fun j : Fin Γ.n => j ≤ i), (Γ.T j).m := by
    rw [EFG.off, ← Finset.sum_erase_add _ _ (by simp : i ∈ Finset.univ.filter (fun j : Fin Γ.n => j ≤ i))]
    congr 1
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext j; simp [lt_iff_le_and_ne, and_comm]
  rw [h1, EFG.dim]
  exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

theorem Xin_xslot (j : Fin Γ.n) (τ : Fin (Γ.T j).m) : Xin Γ (xslot Γ j τ) = 1 + offP (dOf Γ) j + τ.val := by
  rw [offP_dOf, xslot]
  have := off_add_le Γ j
  exact Xin_eq Γ _ (by omega) (by have := τ.2; omega)

theorem acts_dOf (i : Fin Γ.n) (j : Fin (Γ.T i).k) :
    (actL (Γ.T i) j).map Fin.val = actsP (dOf Γ) i j.val := by
  rw [actL, actsP, pd_dOf, actsL, alg_getD_map_range, if_pos (by rw [alg_K]; exact j.2), alg_M]
  apply map_val_filter
  intro σ
  rw [alg_decOf _ _ σ.val σ.2, Fin.eta, Bool.eq_iff_iff, decide_eq_true_iff, beq_iff_eq, alg_decN_succ]

theorem a0_dOf (i : Fin Γ.n) (j : Fin (Γ.T i).k) : (act0 (Γ.T i) j).val = a0P (dOf Γ) i j.val := by
  rw [act0, headD_map_val, acts_dOf, a0P, rootP_dOf]

theorem kids_dOf (i : Fin Γ.n) (τ : Fin (Γ.T i).m) :
    (kidL (Γ.T i) τ).map Fin.val = kidsP (dOf Γ) i τ.val := by
  rw [kidL, kidsP, pd_dOf, kidsJ, alg_getD_map_range, if_pos (by rw [alg_M]; exact τ.2), alg_K]
  apply map_val_filter
  intro j
  rw [alg_parOf _ _ j.val j.2, Bool.eq_iff_iff]
  simp [Fin.ext_iff]

theorem ancs_dOf (i : Fin Γ.n) (σ : Fin (Γ.T i).m) :
    (ancL (Γ.T i) σ).map Fin.val = ancsP (dOf Γ) i σ.val := by
  rw [ancL, ancsP, mP_dOf, pd_dOf]
  apply map_val_filter
  intro τ
  have := alg_anc (Γ.T i) (fun _ => 0) σ τ
  by_cases h : (Γ.T i).Anc τ σ
  · simp [h, this.2 h]
  · simp only [h, decide_false]
    symm; simpa using fun h' => h (this.1 h')

theorem dec_dOf (i : Fin Γ.n) (τ : Fin (Γ.T i).m) : decN' ((Γ.T i).dec τ) = decP (dOf Γ) i τ.val := by
  rw [decP, pd_dOf, alg_decOf _ _ τ.val τ.2, decN'_eq]

theorem par_dOf (i : Fin Γ.n) (j : Fin (Γ.T i).k) : parP (dOf Γ) i j.val = ((Γ.T i).parent j).val := by
  rw [parP, pd_dOf, alg_parOf _ _ j.val j.2]

theorem refStrat_dOf (l : Fin Γ.n) (τ : Fin (Γ.T l).m) :
    refStrat (Γ.T l) τ = if refB (dOf Γ) l τ.val then 1 else 0 := by
  have key : (∀ τ', (Γ.T l).Anc τ' τ → ∀ j, (Γ.T l).dec τ' = some j → τ' = act0 (Γ.T l) j) ↔
      refB (dOf Γ) l τ.val = true := by
    rw [refB, mP_dOf, List.all_eq_true]
    constructor
    · intro h τ' hτ'
      rw [List.mem_range] at hτ'
      simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq]
      by_cases ha : anc (pd (dOf Γ) l) τ τ' = true
      · rw [pd_dOf] at ha
        have hA := (alg_anc (Γ.T l) (fun _ => 0) τ ⟨τ', hτ'⟩).1 ha
        have e1 := dec_dOf Γ l ⟨τ', hτ'⟩
        cases hd : (Γ.T l).dec ⟨τ', hτ'⟩ with
        | none =>
          rw [hd] at e1; simp only [decN'] at e1
          left; right; exact e1.symm
        | some j =>
          rw [hd] at e1; simp only [decN'] at e1
          have e2 := h ⟨τ', hτ'⟩ hA j hd
          have e3 := a0_dOf Γ l j
          rw [← e2] at e3
          simp only at e3
          right
          rw [← e1]; simp [e3]
      · left; left; simpa using ha
    · intro h τ' hA j hd
      have h1 := h τ'.val (List.mem_range.mpr τ'.2)
      have ha : anc (pd (dOf Γ) l) τ τ' = true := by
        rw [pd_dOf]; exact (alg_anc (Γ.T l) (fun _ => 0) τ τ').2 hA
      have e1 := dec_dOf Γ l τ'
      rw [hd] at e1; simp only [decN'] at e1
      rw [ha, ← e1] at h1
      simp only [Bool.not_true, Bool.false_or, Nat.add_sub_cancel, Bool.or_eq_true, beq_iff_eq] at h1
      rcases h1 with h1 | h1
      · omega
      · apply Fin.ext; rw [h1, a0_dOf]
  rw [refStrat]
  by_cases h : refB (dOf Γ) l τ.val = true
  · rw [if_pos (key.2 h), if_pos h]
  · rw [if_neg (fun h' => h (key.1 h')), if_neg h]

theorem all_range_iff (n : ℕ) (p : ℕ → Bool) : (List.range n).all p = true ↔ ∀ l : Fin n, p l.val = true := by
  rw [List.all_eq_true]
  constructor
  · intro h l; exact h l.val (List.mem_range.mpr l.2)
  · intro h l hl; exact h ⟨l, List.mem_range.mp hl⟩

def tD (t : EFGTerm Γ.n Γ.T) : List ℚ × List ℕ := (List.ofFn t.pay, List.ofFn (fun i => (t.seq i : ℕ)))

theorem tD_seq (t : EFGTerm Γ.n Γ.T) (l : Fin Γ.n) : (tD Γ t).2.getD l 0 = (t.seq l).val := by
  simp [tD, List.getD_eq_getElem?_getD]

theorem tD_pay (t : EFGTerm Γ.n Γ.T) (l : Fin Γ.n) : (tD Γ t).1.getD l 0 = t.pay l := by
  simp [tD, List.getD_eq_getElem?_getD]

theorem filter_tD (i : Fin Γ.n) (σ : Fin (Γ.T i).m) :
    (dOf Γ).2.2.filter (fun t => t.2.getD i 0 == σ.val) = (Γ.terms.filter (fun t => t.seq i = σ)).map (tD Γ) := by
  rw [show (dOf Γ).2.2 = Γ.terms.map (tD Γ) from rfl, List.filter_map]
  congr 1
  apply List.filter_congr
  intro t _
  simp only [Function.comp_apply, tD_seq]
  rw [Bool.eq_iff_iff]
  simp [Fin.val_inj]

theorem prod_ref1 (i : Fin Γ.n) (t : EFGTerm Γ.n Γ.T) :
    (∏ l ∈ Finset.univ.erase i, refStrat (Γ.T l) (t.seq l)) =
      if (List.range (nP (dOf Γ))).all (fun l => l == i.val || refB (dOf Γ) l ((tD Γ t).2.getD l 0)) then 1 else 0 := by
  simp only [refStrat_dOf, Finset.prod_boole]
  congr 1
  rw [nP_dOf, eq_iff_iff, all_range_iff]
  simp only [Finset.mem_erase, Finset.mem_univ, and_true, Bool.or_eq_true, beq_iff_eq, Fin.val_inj, tD_seq]
  constructor
  · intro h l; by_cases hl : l = i
    · left; exact hl
    · right; exact h l hl
  · intro h l hl; exact (h l).resolve_left hl

theorem prod_ref2 (i j : Fin Γ.n) (t : EFGTerm Γ.n Γ.T) :
    (∏ l ∈ (Finset.univ.erase i).erase j, refStrat (Γ.T l) (t.seq l)) =
      if (List.range (nP (dOf Γ))).all (fun l => l == i.val || l == j.val ||
        refB (dOf Γ) l ((tD Γ t).2.getD l 0)) then 1 else 0 := by
  simp only [refStrat_dOf, Finset.prod_boole]
  congr 1
  rw [nP_dOf, eq_iff_iff, all_range_iff]
  simp only [Finset.mem_erase, Finset.mem_univ, and_true, Bool.or_eq_true, beq_iff_eq, Fin.val_inj, tD_seq]
  constructor
  · intro h l; by_cases hl : l = i
    · left; left; exact hl
    · by_cases hl' : l = j
      · left; right; exact hl'
      · right; exact h l ⟨hl', hl⟩
  · intro h l hl; rcases h l with (h1 | h1) | h1
    · exact absurd h1 hl.2
    · exact absurd h1 hl.1
    · exact h1

theorem uc_dOf (i : Fin Γ.n) (σ : Fin (Γ.T i).m) : utConst Γ i σ = ucP (dOf Γ) i σ.val := by
  rw [utConst, ucP, filter_tD, List.map_map]
  congr 1
  apply List.map_congr_left
  intro t _
  simp only [Function.comp, prod_ref1, tD_pay, nP_dOf]
  split_ifs <;> ring

theorem ts_dOf (i : Fin Γ.n) (σ : Fin (Γ.T i).m) :
    (utTerms Γ i σ).map (fun p => (p.1, Xin Γ (xslot Γ p.2.1 p.2.2))) = tsP (dOf Γ) i σ.val := by
  rw [utTerms, tsP, filter_tD, List.flatMap_map, List.map_flatMap]
  apply List.flatMap_congr
  intro t _
  rw [List.map_map, nP_dOf]
  have e : ∀ (h' : ℕ → ℚ × ℕ),
      (∀ j : Fin Γ.n, (fun p : ℚ × (Σ j : Fin Γ.n, Fin (Γ.T j).m) => (p.1, Xin Γ (xslot Γ p.2.1 p.2.2))) ∘
        (fun j => (t.pay i * ∏ l ∈ (Finset.univ.erase i).erase j, refStrat (Γ.T l) (t.seq l),
          (⟨j, t.seq j⟩ : Σ j : Fin Γ.n, Fin (Γ.T j).m))) = (fun j : Fin Γ.n => h' j.val)) → True := fun _ _ => trivial
  clear e
  have hf : ∀ j : Fin Γ.n, ((fun p : ℚ × (Σ j : Fin Γ.n, Fin (Γ.T j).m) => (p.1, Xin Γ (xslot Γ p.2.1 p.2.2))) ∘
      (fun j => (t.pay i * ∏ l ∈ (Finset.univ.erase i).erase j, refStrat (Γ.T l) (t.seq l),
        (⟨j, t.seq j⟩ : Σ j : Fin Γ.n, Fin (Γ.T j).m)))) j =
      (fun j : ℕ => (if (List.range (nP (dOf Γ))).all (fun l => l == i.val || l == j ||
          refB (dOf Γ) l ((tD Γ t).2.getD l 0)) then (tD Γ t).1.getD i 0 else 0,
        1 + offP (dOf Γ) j + (tD Γ t).2.getD j 0)) j.val := by
    intro j
    simp only [Function.comp, prod_ref2, tD_pay, tD_seq, Xin_xslot]
    split_ifs <;> simp
  have e2 : (((List.finRange Γ.n).filter (fun j => j ≠ i)).map
      ((fun p : ℚ × (Σ j : Fin Γ.n, Fin (Γ.T j).m) => (p.1, Xin Γ (xslot Γ p.2.1 p.2.2))) ∘
      (fun j => (t.pay i * ∏ l ∈ (Finset.univ.erase i).erase j, refStrat (Γ.T l) (t.seq l),
        (⟨j, t.seq j⟩ : Σ j : Fin Γ.n, Fin (Γ.T j).m))))) =
      (((List.finRange Γ.n).filter (fun j => j ≠ i)).map Fin.val).map (fun j : ℕ =>
        (if (List.range (nP (dOf Γ))).all (fun l => l == i.val || l == j ||
          refB (dOf Γ) l ((tD Γ t).2.getD l 0)) then (tD Γ t).1.getD i 0 else 0,
        1 + offP (dOf Γ) j + (tD Γ t).2.getD j 0)) := by
    rw [List.map_map]; apply List.map_congr_left; intro j _; exact hf j
  rw [e2, map_val_filter Γ.n _ (fun j => j != i.val) (fun j => by by_cases h : j = i <;> simp_all [Fin.ext_iff])]
  simp only [nP_dOf]

end

end ProperEqExtensive.PPADRed.CP
end

section
open Classical

namespace ProperEqExtensive.PPADRed.CP
open ProperEqExtensive ProperEqExtensive.PPADRed ProperEqExtensive.ALG

theorem getD_app_left {α : Type} (l1 l2 : List α) (ρ : ℕ) (d : α) (h : ρ < l1.length) :
    (l1 ++ l2).getD ρ d = l1.getD ρ d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_app_right {α : Type} (l1 l2 : List α) (ρ : ℕ) (d : α) (h : l1.length ≤ ρ) :
    (l1 ++ l2).getD ρ d = l2.getD (ρ - l1.length) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

theorem flatMap_finRange_getD {α : Type} (c : ℕ) : ∀ (k : ℕ) (F : Fin k → List α)
    (_ : ∀ j, (F j).length = c) (j : Fin k) (r : ℕ) (_ : r < c) (d : α),
    ((List.finRange k).flatMap F).getD (j.val * c + r) d = (F j).getD r d := by
  intro k
  induction k with
  | zero => intro F _ j; exact j.elim0
  | succ k ih =>
    intro F hF j r hr d
    rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]
    cases j using Fin.cases with
    | zero => simp only [Fin.val_zero, Nat.zero_mul, Nat.zero_add]; rw [getD_app_left _ _ _ _ (by rw [hF]; exact hr)]
    | succ j =>
      rw [getD_app_right _ _ _ _ (by rw [hF, Fin.val_succ]; nlinarith)]
      have e : (j.succ.val * c + r) - (F 0).length = j.val * c + r := by
        rw [hF, Fin.val_succ]; rw [Nat.add_mul, Nat.one_mul]; omega
      rw [e]
      exact ih (fun j => F j.succ) (fun j => hF _) j r hr d

theorem flatMap_finRange_len {α : Type} (k c : ℕ) (F : Fin k → List α) (hF : ∀ j, (F j).length = c) :
    ((List.finRange k).flatMap F).length = k * c := by
  simp [List.length_flatMap, hF]

theorem map_finRange_getD {α : Type} (k : ℕ) (F : Fin k → α) (j : Fin k) (d : α) :
    ((List.finRange k).map F).getD j.val d = F j := by
  simp [List.getD_eq_getElem?_getD]

section
variable (T : TFDP) (ε : ℚ)

theorem rows_len : (rowsOf T ε).length = 2 + 2 * T.k + T.m + T.m * T.m := by
  simp [rowsOf, List.length_flatMap]
  ring

theorem rows_c0 : (rowsOf T ε).getD 0 default = ⟨eV T.root, 1, none⟩ := by
  simp only [rowsOf, List.append_assoc]
  rfl

theorem rows_c1 : (rowsOf T ε).getD 1 default = ⟨fun l => -eV T.root l, -1, none⟩ := by
  simp only [rowsOf, List.append_assoc]
  rfl

theorem rows_c2 (j : Fin T.k) (r : ℕ) (hr : r < 2) :
    (rowsOf T ε).getD (2 + (j.val * 2 + r)) default =
      if r = 0 then ⟨fun l => eV (T.parent j) l - (if T.dec l = some j then 1 else 0), 0, none⟩
      else ⟨fun l => -(eV (T.parent j) l - (if T.dec l = some j then 1 else 0)), 0, none⟩ := by
  have h2 : j.val * 2 + r < 2 * T.k := by have := j.2; omega
  simp only [rowsOf]
  rw [getD_app_left, getD_app_left, getD_app_right]
  · simp only [List.length_cons, List.length_nil]
    rw [show 2 + (j.val * 2 + r) - (0 + 1 + 1) = j.val * 2 + r by omega, flatMap_finRange_getD]
    · interval_cases r <;> rfl
    · intro _; rfl
    · exact hr
  all_goals simp [List.length_flatMap]
  all_goals omega

theorem rows_c3 (σ : Fin T.m) :
    (rowsOf T ε).getD (2 + 2 * T.k + σ.val) default = ⟨fun l => -eV σ l, -(ε / 2) ^ T.m, none⟩ := by
  simp only [rowsOf]
  rw [getD_app_left, getD_app_right]
  · have e : (2 + 2 * T.k + σ.val) - ([(⟨eV T.root, 1, none⟩ : Row T.m), ⟨fun l => -eV T.root l, -1, none⟩] ++
        (List.finRange T.k).flatMap (fun j =>
          [(⟨fun l => eV (T.parent j) l - (if T.dec l = some j then 1 else 0), 0, none⟩ : Row T.m),
           ⟨fun l => -(eV (T.parent j) l - (if T.dec l = some j then 1 else 0)), 0, none⟩])).length = σ.val := by
      simp [List.length_flatMap]; omega
    rw [e, map_finRange_getD]
  all_goals simp [List.length_flatMap]
  all_goals omega

theorem rows_c4 (σ σ' : Fin T.m) :
    (rowsOf T ε).getD (2 + 2 * T.k + T.m + (σ.val * T.m + σ'.val)) default =
      ⟨fun l => eV σ l - ε * eV σ' l, 0, some (σ, σ')⟩ := by
  simp only [rowsOf]
  rw [getD_app_right]
  · have e : (2 + 2 * T.k + T.m + (σ.val * T.m + σ'.val)) - ([(⟨eV T.root, 1, none⟩ : Row T.m),
        ⟨fun l => -eV T.root l, -1, none⟩] ++
        (List.finRange T.k).flatMap (fun j =>
          [(⟨fun l => eV (T.parent j) l - (if T.dec l = some j then 1 else 0), 0, none⟩ : Row T.m),
           ⟨fun l => -(eV (T.parent j) l - (if T.dec l = some j then 1 else 0)), 0, none⟩]) ++
        (List.finRange T.m).map (fun σ => (⟨fun l => -eV σ l, -(ε / 2) ^ T.m, none⟩ : Row T.m))).length
        = σ.val * T.m + σ'.val := by
      simp [List.length_flatMap]; omega
    rw [e, flatMap_finRange_getD]
    · rw [map_finRange_getD]
    · intro _; simp
    · exact σ'.2
  all_goals simp [List.length_flatMap]
  all_goals omega

end

theorem eV_ind {m : ℕ} (σ l : Fin m) : eV σ l = ind l.val σ.val := by
  simp [eV, ind, Fin.ext_iff]

section
variable (Γ : EFG)

theorem eps_dOf : epsP (dOf Γ) = ppadEps Γ := by
  simp [epsP, ppadEps, dOf]

theorem floor_dOf (i : Fin Γ.n) : floorP (dOf Γ) i = (ppadEps Γ / 2) ^ (Γ.T i).m := by
  rw [floorP, mP_dOf, ppadEps, div_div, ← pow_succ, one_div, inv_pow, ← pow_mul]
  simp [dOf]

theorem decind_dOf (i : Fin Γ.n) (j : Fin (Γ.T i).k) (l : Fin (Γ.T i).m) :
    (if (Γ.T i).dec l = some j then (1 : ℚ) else 0) = ind (decP (dOf Γ) i l.val) (j.val + 1) := by
  rw [← dec_dOf, decN'_eq, ind]
  by_cases h : (Γ.T i).dec l = some j
  · rw [if_pos h, if_pos ((alg_decN_succ _ j).2 h)]
  · rw [if_neg h, if_neg (fun h' => h ((alg_decN_succ _ j).1 h'))]

theorem rowOK_dOf (i : Fin Γ.n) :
    RowOK (raP (dOf Γ) i) (rbP (dOf Γ) i) (rhsP (dOf Γ) i) (rh1P (dOf Γ) i) (rh2P (dOf Γ) i) Γ i (RP (dOf Γ) i) := by
  have hRP : RP (dOf Γ) i = 2 + 2 * (Γ.T i).k + (Γ.T i).m + (Γ.T i).m * (Γ.T i).m := by
    rw [RP, mP_dOf, kP_dOf]
  refine ⟨by rw [rows_len, hRP], ?_⟩
  intro ρ hρ
  rw [hRP] at hρ
  have hk := kP_dOf Γ i
  have hm := mP_dOf Γ i
  have hroot := rootP_dOf Γ i
  have hmpos : 0 < (Γ.T i).m := Fin.pos (Γ.T i).root
  by_cases h0 : ρ = 0
  · subst h0
    rw [rows_c0]
    refine ⟨fun l => ?_, ?_, ?_⟩
    · simp [raP, eV_ind, hroot]
    · simp [rbP]
    · simp [rhsP, hk, hm]
  by_cases h1 : ρ = 1
  · subst h1
    rw [rows_c1]
    refine ⟨fun l => ?_, ?_, ?_⟩
    · simp [raP, eV_ind, hroot]
    · simp [rbP]
    · simp [rhsP, hk, hm]; omega
  by_cases h2 : ρ < 2 + 2 * (Γ.T i).k
  · obtain ⟨j, r, hr, rfl⟩ : ∃ (j : Fin (Γ.T i).k) (r : ℕ), r < 2 ∧ ρ = 2 + (j.val * 2 + r) :=
      ⟨⟨(ρ - 2) / 2, by omega⟩, (ρ - 2) % 2, by omega, by simp only; omega⟩
    have hpar := par_dOf Γ i j
    have h2' : 2 + (j.val * 2 + r) < 2 + 2 * kP (dOf Γ) i := by rw [hk]; exact h2
    interval_cases r
    · rw [rows_c2 _ _ j 0 (by norm_num), if_pos rfl]
      have e1 : (2 + (j.val * 2 + 0) - 2) % 2 = 0 := by omega
      have e2 : (2 + (j.val * 2 + 0) - 2) / 2 = j.val := by omega
      refine ⟨fun l => ?_, ?_, ?_⟩
      · rw [raP, if_neg h0, if_neg h1, if_pos h2', e1, if_pos rfl, e2, hpar]
        simp [eV_ind, decind_dOf]
      · rw [rbP, if_neg h0, if_neg h1, if_pos h2']
      · simp only [rhsP, hk, hm, decide_eq_false_iff_not]; omega
    · rw [rows_c2 _ _ j 1 (by norm_num), if_neg (by norm_num)]
      have e1 : (2 + (j.val * 2 + 1) - 2) % 2 = 1 := by omega
      have e2 : (2 + (j.val * 2 + 1) - 2) / 2 = j.val := by omega
      refine ⟨fun l => ?_, ?_, ?_⟩
      · rw [raP, if_neg h0, if_neg h1, if_pos h2', e1, if_neg (by norm_num), e2, hpar]
        simp [eV_ind, decind_dOf]
      · rw [rbP, if_neg h0, if_neg h1, if_pos h2']
      · simp only [rhsP, hk, hm, decide_eq_false_iff_not]; omega
  by_cases h3 : ρ < 2 + 2 * (Γ.T i).k + (Γ.T i).m
  · obtain ⟨σ, rfl⟩ : ∃ σ : Fin (Γ.T i).m, ρ = 2 + 2 * (Γ.T i).k + σ.val := ⟨⟨ρ - (2 + 2 * (Γ.T i).k), by omega⟩, by simp only; omega⟩
    rw [rows_c3]
    refine ⟨fun l => ?_, ?_, ?_⟩
    · rw [raP, if_neg h0, if_neg h1, if_neg (by rw [hk]; exact h2), if_pos (by rw [hk, hm]; exact h3), hk,
        show 2 + 2 * (Γ.T i).k + σ.val - (2 + 2 * (Γ.T i).k) = σ.val by omega]
      simp only [eV_ind]
    · rw [rbP, if_neg h0, if_neg h1, if_neg (by rw [hk]; exact h2), if_pos (by rw [hk, hm]; exact h3),
        floor_dOf]
    · simp [rhsP, hk, hm]
  · obtain ⟨σ, σ', rfl⟩ : ∃ σ σ' : Fin (Γ.T i).m,
        ρ = 2 + 2 * (Γ.T i).k + (Γ.T i).m + (σ.val * (Γ.T i).m + σ'.val) := by
      have hmpos : 0 < (Γ.T i).m := Fin.pos (Γ.T i).root
      refine ⟨⟨(ρ - (2 + 2 * (Γ.T i).k + (Γ.T i).m)) / (Γ.T i).m, ?_⟩,
        ⟨(ρ - (2 + 2 * (Γ.T i).k + (Γ.T i).m)) % (Γ.T i).m, Nat.mod_lt _ hmpos⟩, ?_⟩
      · rw [Nat.div_lt_iff_lt_mul hmpos]; omega
      · simp only
        have := Nat.div_add_mod (ρ - (2 + 2 * (Γ.T i).k + (Γ.T i).m)) (Γ.T i).m
        rw [Nat.mul_comm] at this
        omega
    rw [rows_c4]
    have hmpos : 0 < (Γ.T i).m := Fin.pos (Γ.T i).root
    have e0 : 2 + 2 * (Γ.T i).k + (Γ.T i).m + (σ.val * (Γ.T i).m + σ'.val) - (2 + 2 * (Γ.T i).k + (Γ.T i).m)
        = σ'.val + (Γ.T i).m * σ.val := by ring_nf; omega
    have e1 : (σ'.val + (Γ.T i).m * σ.val) / (Γ.T i).m = σ.val := by
      rw [Nat.add_mul_div_left _ _ hmpos, Nat.div_eq_of_lt σ'.2, Nat.zero_add]
    have e2 : (σ'.val + (Γ.T i).m * σ.val) % (Γ.T i).m = σ'.val := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt σ'.2]
    refine ⟨fun l => ?_, ?_, ?_⟩
    · rw [raP, if_neg h0, if_neg h1, if_neg (by rw [hk]; exact h2), if_neg (by rw [hk, hm]; exact h3), hk, hm,
        e0, e1, e2, eps_dOf]
      simp only [eV_ind]
    · rw [rbP, if_neg h0, if_neg h1, if_neg (by rw [hk]; exact h2), if_neg (by rw [hk, hm]; exact h3)]
    · simp only
      refine ⟨by simp [rhsP, hk, hm], ?_, ?_⟩
      · rw [rh1P, hk, hm, e0, e1]
      · rw [rh2P, hk, hm, e0, e2]

end

end ProperEqExtensive.PPADRed.CP
end

section
open Classical

namespace ProperEqExtensive.PPADRed.CP
open ProperEqExtensive ProperEqExtensive.PPADRed ProperEqExtensive.ALG

theorem good_dOf (Γ : EFG) (i : Fin Γ.n) : Good Γ i (Xin Γ) (PDof (dOf Γ) i.val) :=
  ⟨(mP_dOf Γ i).symm, (kP_dOf Γ i).symm, acts_dOf Γ i, a0_dOf Γ i, kids_dOf Γ i, ancs_dOf Γ i,
    dec_dOf Γ i, (rootP_dOf Γ i).symm, uc_dOf Γ i, ts_dOf Γ i, rowOK_dOf Γ i, fun l => Xin_xslot Γ i l⟩

def outI (D : DD) (p : ℕ) : ℕ :=
  if ((List.range (nP D)).filter (fun i => decide (1 + offP D i ≤ p) && decide (p < 1 + offP D i + mP D i))).headD
      (nP D) < nP D then
    (if p - 1 - offP D (((List.range (nP D)).filter (fun i => decide (1 + offP D i ≤ p) &&
        decide (p < 1 + offP D i + mP D i))).headD (nP D)) <
      mP D (((List.range (nP D)).filter (fun i => decide (1 + offP D i ≤ p) &&
        decide (p < 1 + offP D i + mP D i))).headD (nP D)) then
      OF (PDof D (((List.range (nP D)).filter (fun i => decide (1 + offP D i ≤ p) &&
        decide (p < 1 + offP D i + mP D i))).headD (nP D)))
        (baseP (dimP D) (PDof D) (((List.range (nP D)).filter (fun i => decide (1 + offP D i ≤ p) &&
        decide (p < 1 + offP D i + mP D i))).headD (nP D)))
        (p - 1 - offP D (((List.range (nP D)).filter (fun i => decide (1 + offP D i ≤ p) &&
        decide (p < 1 + offP D i + mP D i))).headD (nP D)))
    else 0)
  else 0

theorem find_finRange_val (n : ℕ) (q : Fin n → Bool) (q' : ℕ → Bool) (h : ∀ i : Fin n, q i = q' i.val) :
    ((List.finRange n).find? q).map Fin.val = ((List.range n).filter q').head? := by
  rw [List.head?_filter, ← finRange_map_val, List.find?_map]
  congr 1
  apply List.find?_congr
  intro i _
  simp [h]

theorem outs_eq (Γ : EFG) (p : ℕ) :
    (match decodeP Γ p with
      | some i => (genB Γ []).1.2 i (p - 1 - Γ.off i)
      | none => (genB Γ []).1.1) = outI (dOf Γ) p := by
  obtain ⟨_, h2, h3⟩ := genB_eq Γ (PDof (dOf Γ)) (good_dOf Γ)
  have hf := find_finRange_val Γ.n (fun i => decide (1 + Γ.off i ≤ p ∧ p < 1 + Γ.off i + (Γ.T i).m))
    (fun i => decide (1 + offP (dOf Γ) i ≤ p) && decide (p < 1 + offP (dOf Γ) i + mP (dOf Γ) i))
    (fun i => by rw [offP_dOf, mP_dOf]; simp)
  unfold outI
  rw [nP_dOf, dimP_dOf]
  generalize hc : (List.range Γ.n).filter (fun i => decide (1 + offP (dOf Γ) i ≤ p) &&
    decide (p < 1 + offP (dOf Γ) i + mP (dOf Γ) i)) = c at hf ⊢
  unfold decodeP
  cases hd : (List.finRange Γ.n).find? (fun i => decide (1 + Γ.off i ≤ p ∧ p < 1 + Γ.off i + (Γ.T i).m)) with
  | none =>
    rw [hd] at hf
    simp only [Option.map_none] at hf
    have : c = [] := List.head?_eq_none_iff.mp hf.symm
    subst this
    simp [h2]
  | some i =>
    rw [hd] at hf
    simp only [Option.map_some] at hf
    have hh : c.headD Γ.n = i.val := by
      cases c with
      | nil => simp at hf
      | cons a c => simp at hf; simp [hf]
    simp only
    rw [hh, h3 i, if_pos i.2, offP_dOf, mP_dOf]
    rw [show (PDof (dOf Γ) i.val).m = mP (dOf Γ) i.val from rfl, mP_dOf]

theorem gen_eq (Γ : EFG) : encCircuit (gen Γ) = encNat (1 + dimP (dOf Γ)) ++
    encList encGate ((genGI (dimP (dOf Γ)) (nP (dOf Γ)) (PDof (dOf Γ))).map tg) ++
    encList encNat ((List.range (1 + dimP (dOf Γ))).map (outI (dOf Γ))) := by
  obtain ⟨h1, _, _⟩ := genB_eq Γ (PDof (dOf Γ)) (good_dOf Γ)
  rw [dimP_dOf, nP_dOf]
  simp only [encCircuit, gen, h1]
  congr 2
  apply List.map_congr_left
  intro p _
  rw [← outs_eq]
  rfl

end ProperEqExtensive.PPADRed.CP
end

section
open Classical

namespace ProperEqExtensive.L54G.P
open ProperEqExtensive ProperEqExtensive.PPADRed ProperEqExtensive.PPADRed.CP ProperEqExtensive.ALG

def rb4 (_D : DD) (_i ρ : ℕ) : ℚ := if ρ = 0 then 1 else if ρ = 1 then -1 else 0

section
variable (D : DD)

def tsS (i σ : ℕ) : List (ℚ × ℕ) := (tsP D i σ).map (fun p => (p.1, p.2 + 1))
def TLP (i σ : ℕ) : List (ℚ × List ℕ) :=
  (D.2.2.filter (fun t => t.2.getD i 0 == σ)).map (fun t => (t.1.getD i 0,
    ((List.range (nP D)).filter (fun l => l != i)).map (fun l => 2 + offP D l + t.2.getD l 0)))
def ra4 (i ρ l : ℕ) : ℚ :=
  if ρ = 0 then ind l (rootP D i) else
  if ρ = 1 then -ind l (rootP D i) else
  if ρ < 2 + 2 * kP D i then
    (if (ρ - 2) % 2 = 0 then ind l (parP D i ((ρ - 2) / 2)) - ind (decP D i l) ((ρ - 2) / 2 + 1)
     else -(ind l (parP D i ((ρ - 2) / 2)) - ind (decP D i l) ((ρ - 2) / 2 + 1))) else
  if ρ < 2 + 2 * kP D i + mP D i then -ind l (ρ - (2 + 2 * kP D i)) else
  ind l ((ρ - (2 + 2 * kP D i + mP D i)) / mP D i)
def rae4 (i ρ l : ℕ) : ℚ :=
  if 2 + 2 * kP D i + mP D i ≤ ρ then -ind l ((ρ - (2 + 2 * kP D i + mP D i)) % mP D i) else 0
def rbf4 (i ρ : ℕ) : Bool := decide (2 + 2 * kP D i ≤ ρ) && decide (ρ < 2 + 2 * kP D i + mP D i)

def PEof (b : Bool) (i : ℕ) : PE :=
  ⟨⟨mP D i, kP D i, rootP D i, actsP D i, kidsP D i, ancsP D i, a0P D i, decP D i, ucP D i, tsS D i,
    RP D i, ra4 D i, rb4 D i, rhsP D i, rh1P D i, rh2P D i, fun l => 2 + offP D i + l⟩,
    b, TLP D i, rae4 D i, rbf4 D i⟩

end

section
variable (T : TFDP)

theorem rows4_len : (L54G.rows T).length = 2 + 2 * T.k + T.m + T.m * T.m := by
  simp [L54G.rows, List.length_flatMap]
  ring

theorem rows4_c0 : (L54G.rows T).getD 0 default = ⟨eV T.root, fun _ => 0, 1, false, none⟩ := by
  simp only [L54G.rows, List.append_assoc]
  rfl

theorem rows4_c1 : (L54G.rows T).getD 1 default = ⟨fun l => -eV T.root l, fun _ => 0, -1, false, none⟩ := by
  simp only [L54G.rows, List.append_assoc]
  rfl

theorem rows4_c2 (j : Fin T.k) (r : ℕ) (hr : r < 2) :
    (L54G.rows T).getD (2 + (j.val * 2 + r)) default =
      if r = 0 then ⟨fun l => eV (T.parent j) l - (if T.dec l = some j then 1 else 0), fun _ => 0, 0, false, none⟩
      else ⟨fun l => -(eV (T.parent j) l - (if T.dec l = some j then 1 else 0)), fun _ => 0, 0, false,
        none⟩ := by
  have h2 : j.val * 2 + r < 2 * T.k := by have := j.2; omega
  simp only [L54G.rows]
  rw [getD_app_left, getD_app_left, getD_app_right]
  · simp only [List.length_cons, List.length_nil]
    rw [show 2 + (j.val * 2 + r) - (0 + 1 + 1) = j.val * 2 + r by omega, flatMap_finRange_getD]
    · interval_cases r <;> rfl
    · intro _; rfl
    · exact hr
  all_goals simp [List.length_flatMap]
  all_goals omega

theorem rows4_c3 (σ : Fin T.m) :
    (L54G.rows T).getD (2 + 2 * T.k + σ.val) default = ⟨fun l => -eV σ l, fun _ => 0, 0, true, none⟩ := by
  simp only [L54G.rows]
  rw [getD_app_left, getD_app_right]
  · rw [show (2 + 2 * T.k + σ.val) - ([(⟨eV T.root, fun _ => 0, 1, false, none⟩ : L54G.Row T.m),
        ⟨fun l => -eV T.root l, fun _ => 0, -1, false, none⟩] ++
        (List.finRange T.k).flatMap (fun j =>
          [(⟨fun l => eV (T.parent j) l - (if T.dec l = some j then 1 else 0), fun _ => 0, 0, false, none⟩ :
            L54G.Row T.m),
           ⟨fun l => -(eV (T.parent j) l - (if T.dec l = some j then 1 else 0)), fun _ => 0, 0, false,
             none⟩])).length = σ.val by simp [List.length_flatMap]; omega]
    rw [map_finRange_getD]
  all_goals simp [List.length_flatMap]
  all_goals omega

theorem rows4_c4 (σ σ' : Fin T.m) :
    (L54G.rows T).getD (2 + 2 * T.k + T.m + (σ.val * T.m + σ'.val)) default =
      ⟨eV σ, fun l => -eV σ' l, 0, false, some (σ, σ')⟩ := by
  simp only [L54G.rows]
  rw [getD_app_right]
  · rw [show (2 + 2 * T.k + T.m + (σ.val * T.m + σ'.val)) - ([(⟨eV T.root, fun _ => 0, 1, false, none⟩ :
        L54G.Row T.m), ⟨fun l => -eV T.root l, fun _ => 0, -1, false, none⟩] ++
        (List.finRange T.k).flatMap (fun j =>
          [(⟨fun l => eV (T.parent j) l - (if T.dec l = some j then 1 else 0), fun _ => 0, 0, false, none⟩ :
            L54G.Row T.m),
           ⟨fun l => -(eV (T.parent j) l - (if T.dec l = some j then 1 else 0)), fun _ => 0, 0, false,
             none⟩]) ++
        (List.finRange T.m).map (fun σ => (⟨fun l => -eV σ l, fun _ => 0, 0, true, none⟩ : L54G.Row T.m))).length
        = σ.val * T.m + σ'.val by simp [List.length_flatMap]; omega]
    rw [flatMap_finRange_getD]
    · rw [map_finRange_getD]
    · intro _; simp
    · exact σ'.2
  all_goals simp [List.length_flatMap]
  all_goals omega

end

section
variable (Γ : EFG)

theorem rowOK4_dOf (i : Fin Γ.n) :
    RowOK4 (ra4 (dOf Γ) i) (rae4 (dOf Γ) i) (rb4 (dOf Γ) i) (rbf4 (dOf Γ) i) (rhsP (dOf Γ) i)
      (rh1P (dOf Γ) i) (rh2P (dOf Γ) i) Γ i (RP (dOf Γ) i) := by
  have hRP : RP (dOf Γ) i = 2 + 2 * (Γ.T i).k + (Γ.T i).m + (Γ.T i).m * (Γ.T i).m := by
    rw [RP, mP_dOf, kP_dOf]
  refine ⟨by rw [rows4_len, hRP], ?_⟩
  intro ρ hρ
  rw [hRP] at hρ
  have hk := kP_dOf Γ i
  have hm := mP_dOf Γ i
  have hroot := rootP_dOf Γ i
  have hmpos : 0 < (Γ.T i).m := Fin.pos (Γ.T i).root
  by_cases h0 : ρ = 0
  · subst h0
    rw [rows4_c0]
    refine ⟨fun l => ?_, fun l => ?_, ?_, ?_, ?_⟩
    · simp [ra4, eV_ind, hroot]
    · simp [rae4, hk, hm]
    · simp [rb4]
    · symm; simp only [rbf4, Bool.and_eq_false_iff, decide_eq_false_iff_not]; left; omega
    · simp [rhsP, hk, hm]
  by_cases h1 : ρ = 1
  · subst h1
    rw [rows4_c1]
    refine ⟨fun l => ?_, fun l => ?_, ?_, ?_, ?_⟩
    · simp [ra4, eV_ind, hroot]
    · simp [rae4, hk, hm]; omega
    · simp [rb4]
    · symm; simp only [rbf4, Bool.and_eq_false_iff, decide_eq_false_iff_not]; left; omega
    · simp [rhsP, hk, hm]; omega
  by_cases h2 : ρ < 2 + 2 * (Γ.T i).k
  · obtain ⟨j, r, hr, rfl⟩ : ∃ (j : Fin (Γ.T i).k) (r : ℕ), r < 2 ∧ ρ = 2 + (j.val * 2 + r) :=
      ⟨⟨(ρ - 2) / 2, by omega⟩, (ρ - 2) % 2, by omega, by simp only; omega⟩
    have hpar := par_dOf Γ i j
    have h2' : 2 + (j.val * 2 + r) < 2 + 2 * kP (dOf Γ) i := by rw [hk]; exact h2
    have hae : ∀ l : ℕ, rae4 (dOf Γ) i (2 + (j.val * 2 + r)) l = 0 := by
      intro l; simp only [rae4, hk, hm]; rw [if_neg (by omega)]
    have hbf : rbf4 (dOf Γ) i (2 + (j.val * 2 + r)) = false := by
      simp only [rbf4, hk, hm, Bool.and_eq_false_iff, decide_eq_false_iff_not]; left; omega
    interval_cases r
    · rw [rows4_c2 _ j 0 (by norm_num), if_pos rfl]
      have e1 : (2 + (j.val * 2 + 0) - 2) % 2 = 0 := by omega
      have e2 : (2 + (j.val * 2 + 0) - 2) / 2 = j.val := by omega
      refine ⟨fun l => ?_, fun l => by rw [hae], ?_, by rw [hbf], ?_⟩
      · rw [ra4, if_neg h0, if_neg h1, if_pos h2', e1, if_pos rfl, e2, hpar]
        simp [eV_ind, decind_dOf]
      · rw [rb4, if_neg h0, if_neg h1]
      · simp only [rhsP, hk, hm, decide_eq_false_iff_not]; omega
    · rw [rows4_c2 _ j 1 (by norm_num), if_neg (by norm_num)]
      have e1 : (2 + (j.val * 2 + 1) - 2) % 2 = 1 := by omega
      have e2 : (2 + (j.val * 2 + 1) - 2) / 2 = j.val := by omega
      refine ⟨fun l => ?_, fun l => by rw [hae], ?_, by rw [hbf], ?_⟩
      · rw [ra4, if_neg h0, if_neg h1, if_pos h2', e1, if_neg (by norm_num), e2, hpar]
        simp [eV_ind, decind_dOf]
      · rw [rb4, if_neg h0, if_neg h1]
      · simp only [rhsP, hk, hm, decide_eq_false_iff_not]; omega
  by_cases h3 : ρ < 2 + 2 * (Γ.T i).k + (Γ.T i).m
  · obtain ⟨σ, rfl⟩ : ∃ σ : Fin (Γ.T i).m, ρ = 2 + 2 * (Γ.T i).k + σ.val :=
      ⟨⟨ρ - (2 + 2 * (Γ.T i).k), by omega⟩, by simp only; omega⟩
    rw [rows4_c3]
    refine ⟨fun l => ?_, fun l => ?_, ?_, ?_, ?_⟩
    · rw [ra4, if_neg h0, if_neg h1, if_neg (by rw [hk]; exact h2), if_pos (by rw [hk, hm]; exact h3), hk,
        show 2 + 2 * (Γ.T i).k + σ.val - (2 + 2 * (Γ.T i).k) = σ.val by omega]
      simp only [eV_ind]
    · simp only [rae4, hk, hm]; rw [if_neg (by omega)]
    · rw [rb4, if_neg h0, if_neg h1]
    · symm; simp only [rbf4, hk, hm, Bool.and_eq_true, decide_eq_true_eq]; omega
    · simp [rhsP, hk, hm]
  · obtain ⟨σ, σ', rfl⟩ : ∃ σ σ' : Fin (Γ.T i).m,
        ρ = 2 + 2 * (Γ.T i).k + (Γ.T i).m + (σ.val * (Γ.T i).m + σ'.val) := by
      refine ⟨⟨(ρ - (2 + 2 * (Γ.T i).k + (Γ.T i).m)) / (Γ.T i).m, ?_⟩,
        ⟨(ρ - (2 + 2 * (Γ.T i).k + (Γ.T i).m)) % (Γ.T i).m, Nat.mod_lt _ hmpos⟩, ?_⟩
      · rw [Nat.div_lt_iff_lt_mul hmpos]; omega
      · simp only
        have := Nat.div_add_mod (ρ - (2 + 2 * (Γ.T i).k + (Γ.T i).m)) (Γ.T i).m
        rw [Nat.mul_comm] at this
        omega
    rw [rows4_c4]
    have e0 : 2 + 2 * (Γ.T i).k + (Γ.T i).m + (σ.val * (Γ.T i).m + σ'.val) - (2 + 2 * (Γ.T i).k + (Γ.T i).m)
        = σ'.val + (Γ.T i).m * σ.val := by ring_nf; omega
    have e1 : (σ'.val + (Γ.T i).m * σ.val) / (Γ.T i).m = σ.val := by
      rw [Nat.add_mul_div_left _ _ hmpos, Nat.div_eq_of_lt σ'.2, Nat.zero_add]
    have e2 : (σ'.val + (Γ.T i).m * σ.val) % (Γ.T i).m = σ'.val := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt σ'.2]
    refine ⟨fun l => ?_, fun l => ?_, ?_, ?_, ?_⟩
    · rw [ra4, if_neg h0, if_neg h1, if_neg (by rw [hk]; exact h2), if_neg (by rw [hk, hm]; exact h3), hk, hm,
        e0, e1]
      simp only [eV_ind]
    · rw [rae4, hk, hm, if_pos (by omega), e0, e2]
      simp only [eV_ind]
    · rw [rb4, if_neg h0, if_neg h1]
    · symm; simp only [rbf4, hk, hm, Bool.and_eq_false_iff, decide_eq_false_iff_not]; right; omega
    · simp only
      refine ⟨by simp [rhsP, hk, hm], ?_, ?_⟩
      · rw [rh1P, hk, hm, e0, e1]
      · rw [rh2P, hk, hm, e0, e2]

theorem Xin4_xslot (j : Fin Γ.n) (τ : Fin (Γ.T j).m) :
    Xin4 Γ (xslot Γ j τ) = 2 + offP (dOf Γ) j + τ.val := by
  rw [offP_dOf, xslot]
  have := off_add_le Γ j
  rw [Xin4_eq Γ _ (by omega) (by have := τ.2; omega)]
  omega

theorem ts4_dOf (i : Fin Γ.n) (σ : Fin (Γ.T i).m) :
    (utTerms Γ i σ).map (fun p => (p.1, Xin4 Γ (xslot Γ p.2.1 p.2.2))) = tsS (dOf Γ) i σ.val := by
  rw [tsS, ← ts_dOf, List.map_map]
  apply List.map_congr_left
  intro p _
  simp only [Function.comp, Xin4_xslot, Xin_xslot]
  congr 1
  omega

theorem TL_dOf (i : Fin Γ.n) (σ : Fin (Γ.T i).m) :
    (Γ.terms.filter (fun t => t.seq i = σ)).map (fun t => (t.pay i,
      ((List.finRange Γ.n).filter (fun l => l ≠ i)).map (fun l => Xin4 Γ (xslot Γ l (t.seq l))))) =
    TLP (dOf Γ) i σ.val := by
  rw [TLP, filter_tD, List.map_map]
  apply List.map_congr_left
  intro t _
  simp only [Function.comp, tD_pay, nP_dOf]
  congr 1
  have e2 : ((List.finRange Γ.n).filter (fun l => l ≠ i)).map (fun l => Xin4 Γ (xslot Γ l (t.seq l))) =
      (((List.finRange Γ.n).filter (fun l => l ≠ i)).map Fin.val).map
        (fun l : ℕ => 2 + offP (dOf Γ) l + (tD Γ t).2.getD l 0) := by
    rw [List.map_map]; apply List.map_congr_left; intro l _
    simp only [Function.comp, Xin4_xslot, tD_seq]
  rw [e2, map_val_filter Γ.n _ (fun j => j != i.val) (fun j => by by_cases h : j = i <;> simp_all [Fin.ext_iff])]

theorem good4_dOf (b : Bool) (i : Fin Γ.n) : Good4 Γ i (Xin4 Γ) (PEof (dOf Γ) b i.val) :=
  ⟨(mP_dOf Γ i).symm, (kP_dOf Γ i).symm, acts_dOf Γ i, a0_dOf Γ i, kids_dOf Γ i, ancs_dOf Γ i,
    dec_dOf Γ i, (rootP_dOf Γ i).symm, uc_dOf Γ i, ts4_dOf Γ i, TL_dOf Γ i, rowOK4_dOf Γ i,
    fun l => Xin4_xslot Γ i l⟩

end

def own4 (D : DD) (p : ℕ) : ℕ :=
  ((List.range (nP D)).filter (fun i => decide (1 + offP D i ≤ p) && decide (p < 1 + offP D i + mP D i))).headD
    (nP D)

def outJ4 (D : DD) (b : Bool) (o j : ℕ) : ℕ :=
  if j < nP D then (if o - offP D j < mP D j then
    OF4 (PEof D b j) (baseP4 (dimP D) (PEof D b) j) (o - offP D j) else 0) else 0

def outI4 (D : DD) (b : Bool) (o : ℕ) : ℕ := outJ4 D b o (own4 D (1 + o))

theorem outs4_eq (Γ : EFG) (pl : Bool) (o : ℕ) :
    (match decodeP Γ (1 + o) with
      | some i => (L54G.genB Γ pl []).1.2 i (o - Γ.off i)
      | none => (L54G.genB Γ pl []).1.1) = outI4 (dOf Γ) pl o := by
  obtain ⟨_, h2, h3⟩ := genB4_eq Γ pl (PEof (dOf Γ) pl) (good4_dOf Γ pl) (fun _ => rfl)
  have hf := find_finRange_val Γ.n (fun i => decide (1 + Γ.off i ≤ 1 + o ∧ 1 + o < 1 + Γ.off i + (Γ.T i).m))
    (fun i => decide (1 + offP (dOf Γ) i ≤ 1 + o) && decide (1 + o < 1 + offP (dOf Γ) i + mP (dOf Γ) i))
    (fun i => by rw [offP_dOf, mP_dOf]; simp)
  unfold outI4 outJ4 own4
  rw [nP_dOf, dimP_dOf]
  generalize hc : (List.range Γ.n).filter (fun i => decide (1 + offP (dOf Γ) i ≤ 1 + o) &&
    decide (1 + o < 1 + offP (dOf Γ) i + mP (dOf Γ) i)) = c at hf ⊢
  unfold decodeP
  cases hd : (List.finRange Γ.n).find?
      (fun i => decide (1 + Γ.off i ≤ 1 + o ∧ 1 + o < 1 + Γ.off i + (Γ.T i).m)) with
  | none =>
    rw [hd] at hf
    simp only [Option.map_none] at hf
    have : c = [] := List.head?_eq_none_iff.mp hf.symm
    subst this
    simp [h2]
  | some i =>
    rw [hd] at hf
    simp only [Option.map_some] at hf
    have hh : c.headD Γ.n = i.val := by
      cases c with
      | nil => simp at hf
      | cons a c => simp at hf; simp [hf]
    simp only
    rw [hh, h3 i, if_pos i.2, offP_dOf, mP_dOf]
    rw [show (PEof (dOf Γ) pl i.val).m = mP (dOf Γ) i.val from rfl, mP_dOf]

theorem gen4_eq (Γ : EFG) (pl : Bool) : encCircuit (genW Γ pl) = encNat (1 + dimP (dOf Γ)) ++
    encList encGate ((genGI4 (dimP (dOf Γ)) (nP (dOf Γ)) (PEof (dOf Γ) pl)).map tg) ++
    encList encNat ((List.range (dimP (dOf Γ))).map (outI4 (dOf Γ) pl)) := by
  obtain ⟨h1, _, _⟩ := genB4_eq Γ pl (PEof (dOf Γ) pl) (good4_dOf Γ pl) (fun _ => rfl)
  rw [dimP_dOf, nP_dOf]
  simp only [encCircuit, genW, h1]
  congr 2
  apply List.map_congr_left
  intro p _
  rw [← outs4_eq]
  rfl

end ProperEqExtensive.L54G.P
end



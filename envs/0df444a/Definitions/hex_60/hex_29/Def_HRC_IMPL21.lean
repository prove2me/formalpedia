-- Prove2me | Definitions.hex_60.hex_29.Def_HRC_IMPL21
-- name    : HRC_IMPL21
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T20:56:31.575442+00:00
-- url     : https://prove2.me/theorems/6029e37e-0628-555f-9ed2-acabc2f3d1eb
-- title:
--   Hypergraph recovery library, part IMPL21 (IMPL)
-- statement:
--   Part `HRC_IMPL21` of the Lean library behind the formalization of the main theorem (Theorem 1.1) of *Hypergraph Recovery from Anonymous Projection Streams* (Zhang, Chen, Shen; STOC 2027). The library implements the paper's linear sketches and decoders as explicit, computable algorithms on lists, bits and naturals, and proves their correctness, resource bounds and success probabilities. This file contains only definitions and fully proved lemmas (no axioms, no `sorry`).
--
--   Modules contained in this part, in dependency order (each in its own `section`):
--
--   - `Solutions.IMPL.CACHE.MCert1`: IMPL-CACHE / MCert1 — certificates: sums, powers, moments, tags, Cauchy values, triples
--
--   - `Solutions.IMPL.CACHE.MCert2`: IMPL-CACHE / MCert2 — certificates: locator, power-sum decoder, Forney coefficients, link decoder
--
--   - `Solutions.IMPL.CACHE.MCert3`: IMPL-CACHE / MCert3 — certificate of the link decoder `rDecodeLink` (raw `decodeLink`)
--
--   - `Solutions.IMPL.CACHE.MCert4`: IMPL-CACHE / MCert4 — certificates: residual moments, record lookups, counts, cross filters
--
--   - `Solutions.IMPL.CACHE.MCert5`: IMPL-CACHE / MCert5 — certificate of the residual link `rLinkF` (raw `linkF`)
--
--   - `Solutions.IMPL.CACHE.MGF`: IMPL-CACHE / MGF — GF instances of the cache field certificates (`U = gfFam`, `par = l`)
--
--   - `Solutions.IMPL.CACHE.MTr`: IMPL-CACHE / MTr — the root-finder hypothesis `TrHyp U` is discharged by SYN's `rRootsTrG_pl`
--
--   - `Solutions.IMPL.CACHE.DCertR1`: IMPL-CACHE / DCertR1 — facts for the reader certificates
--
--   - `Solutions.IMPL.CACHE.DStep`: IMPL-CACHE / DStep — the stage with normalised low records (certification target)
--
--   - `Solutions.IMPL.ALG.CSC4`: IMPL-ALG / CSC4 — certificates of the completion step, part 4 (reconstruction)
--
--   - `Solutions.IMPL.RR.Cert`: IMPL-RR / Cert — `rrCert : RRCert U (rrRaw U)` for every uniform field family `U`
--
--   - `Solutions.IMPL.ALG.CSC5`: IMPL-ALG / CSC5 — the completion step `rComplStep` (certificate)
--
--   - `Solutions.IMPL.ALG.CSMain`: IMPL-ALG / CSMain — Algorithm 1 with the completion step: machine certificate
--
--   - `Solutions.IMPL.CACHE.ARows`: IMPL-CACHE-A / ARows — payload vector sums and component rows with payload
--
--   - `Solutions.IMPL.CACHE.AQuery`: IMPL-CACHE-A / AQuery — component rows, sampler / repetition decoders and component queries with payload (`compRowsPN`, `sampDecodePN`, `repDecodePN`, `compQueryPN`)
--
--   - `Solutions.IMPL.CACHE.AFinal`: IMPL-CACHE-A / AFinal — certificate of the payload forest decoder `forestDecodePN`
--
--   It builds on the parts `HRC_IMPL10`, `HRC_IMPL12`, `HRC_IMPL20`, `HRC_IMPL9`.
-- source:
--   Zhang–Chen–Shen, Hypergraph Recovery from Anonymous Projection Streams, STOC 2027 #167, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/167.pdf;

import Mathlib
import Definitions.hex_b8.hex_01.Def_HRC_IMPL10
import Definitions.hex_13.hex_29.Def_HRC_IMPL12
import Definitions.hex_48.hex_bf.Def_HRC_IMPL20
import Definitions.hex_25.hex_5a.Def_HRC_IMPL9

section
set_option linter.dupNamespace false
set_option linter.unusedSectionVars false
namespace HypRecov.IMPL.CACHE
open Turing.MultiTapeTM HypRecov.LS HypRecov.IMPL HypRecov.IMPL.ALG HypRecov.CACHE UFam
def TV {R : Type} (P : R → Prop) (x : R × R × R) : Prop := P x.1 ∧ P x.2.1 ∧ P x.2.2
def nT {R : Type} (O : FOps R) (x : R × R × R) : R × R × R := (O.norm x.1, O.norm x.2.1, O.norm x.2.2)
section Valid
variable {R : Type} {O : FOps R} {P : R → Prop} (hc : O.Closed P)
include hc
theorem rSum_valid (l : List R) (hl : ∀ e ∈ l, P e) : P (rSum O l) :=
  foldl_inv P _ l _ hc.zero fun s a ha hs => hc.add _ _ hs (hl a ha)
theorem rPow_valid (x : R) (hx : P x) (j : ℕ) : P (rPow O x j) :=
  foldl_inv P _ _ _ hc.one fun s _ _ hs => hc.mul _ _ hs hx
theorem nT_valid (x : R × R × R) : TV P (nT O x) := ⟨hc.norm _, hc.norm _, hc.norm _⟩
theorem nT_id (x : R × R × R) (hx : TV P x) : nT O x = x := by
  unfold nT; rw [hc.norm_id _ hx.1, hc.norm_id _ hx.2.1, hc.norm_id _ hx.2.2]
theorem rMomN_valid (c : ℕ) (x : R × R × R) (hx : TV P x) (j : ℕ) : P (rMomN O c x j) := by
  unfold rMomN
  split_ifs
  · exact rPow_valid hc _ hx.1 _
  · exact hc.mul _ _ hx.2.1 (rPow_valid hc _ hx.1 _)
  · exact hc.mul _ _ hx.2.2 (rPow_valid hc _ hx.1 _)
theorem rMomOf_valid (c : ℕ) (Rl : List (R × R × R)) (hR : ∀ x ∈ Rl, TV P x) :
    ∀ e ∈ rMomOf O c Rl, P e := by
  intro e he
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 he
  exact rSum_valid hc _ fun a ha => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
    exact rMomN_valid hc c x (hR x hx) j
theorem getD_valid (l : List R) (hl : ∀ e ∈ l, P e) (i : ℕ) (d : R) (hd : P d) : P (l.getD i d) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : l[i]? with
  | none => exact hd
  | some a => exact hl a (List.mem_of_getElem? h)
theorem rTagL_valid (t : List R) (ht : ∀ e ∈ t, P e) (e : List ℕ) : P (rTagL O t e) :=
  rSum_valid hc _ fun a ha => by
    obtain ⟨v, -, rfl⟩ := List.mem_map.1 ha
    exact getD_valid hc t ht v _ hc.zero
theorem rBetaL_valid (n : ℕ) (elt : ℕ → R) (helt : ∀ i, P (elt i)) (f : ℕ × ℕ) (ℓ : ℕ)
    (e : List ℕ) : P (rBetaL O n elt f ℓ e) :=
  rSum_valid hc _ fun a ha => by
    obtain ⟨v, -, rfl⟩ := List.mem_map.1 ha
    exact hc.inv _ (hc.sub _ _ (helt _) (helt _))
theorem rTripL_valid (n : ℕ) (elt : ℕ → R) (helt : ∀ i, P (elt i)) (t : List R)
    (ht : ∀ e ∈ t, P e) (f : ℕ × ℕ) (e : List ℕ) : TV P (rTripL O n elt t f e) :=
  ⟨rTagL_valid hc t ht e, rBetaL_valid hc n elt helt f 0 e, rBetaL_valid hc n elt helt f 1 e⟩
end Valid
section GetD
variable {α : Type}
def gdStep (i : ℕ) (s : ℕ × α) (a : α) : ℕ × α := (s.1 + 1, if s.1 = i then a else s.2)
theorem gd_after (i : ℕ) : ∀ (l : List α) (j : ℕ) (acc : α), i < j →
    (l.foldl (gdStep i) (j, acc)).2 = acc
  | [], _, _, _ => rfl
  | a :: l, j, acc, h => by
    rw [List.foldl_cons, gdStep]
    simp only [show j ≠ i by omega, if_false]
    exact gd_after i l (j + 1) acc (by omega)
theorem gd_fold (i : ℕ) (d : α) : ∀ (l : List α) (j : ℕ) (acc : α), j ≤ i →
    (l.foldl (gdStep i) (j, acc)).2 = if i - j < l.length then l.getD (i - j) d else acc
  | [], _, _, _ => by simp
  | a :: l, j, acc, h => by
    rw [List.foldl_cons, gdStep]
    by_cases hji : j = i
    · subst hji
      simp only [if_true, Nat.sub_self, List.length_cons]
      rw [gd_after j l (j + 1) a (by omega)]
      simp
    · simp only [hji, if_false]
      rw [gd_fold i d l (j + 1) acc (by omega)]
      have e : i - j = (i - (j + 1)) + 1 := by omega
      rw [e]
      simp only [List.length_cons, List.getD_cons_succ]
      by_cases h2 : i - (j + 1) < l.length
      · simp [h2]
      · simp [h2]
theorem getD_eq_fold (l : List α) (i : ℕ) (d : α) : l.getD i d = (l.foldl (gdStep i) (0, d)).2 := by
  rw [gd_fold i d l 0 d (Nat.zero_le _), Nat.sub_zero]
  split_ifs with h
  · rfl
  · rw [List.getD_eq_default _ _ (by omega)]
theorem gd_state (i : ℕ) (d : α) (P : α → Prop) (l : List α) (hl : ∀ a ∈ l, P a) (hd : P d) :
    (l.foldl (gdStep i) (0, d)).1 = l.length ∧ P (l.foldl (gdStep i) (0, d)).2 := by
  have := foldl_inv (fun s : ℕ × α => P s.2) (gdStep i) l (0, d) hd (fun s a ha hs => by
    unfold gdStep; dsimp only; split_ifs
    · exact hl a ha
    · exact hs)
  refine ⟨?_, this⟩
  have key : ∀ (l : List α) (j : ℕ) (acc : α), (l.foldl (gdStep i) (j, acc)).1 = j + l.length := by
    intro l
    induction l with
    | nil => intro j acc; rfl
    | cons a l ih =>
      intro j acc
      rw [List.foldl_cons, gdStep, ih]; simp; omega
  rw [key]; simp
end GetD
section Cert
variable {γ : Type} {sz : γ → ℕ} {encIn : γ ↪ List Bool}
theorem getDW {α : Type} {encA : α ↪ List Bool} {l : γ → List α} {i : γ → ℕ} {d : γ → α}
    (hl : PL sz l encIn (encList encA)) (hi : PL sz i encIn Turing.MultiTapeTM.encNat) (hd : PL sz d encIn encA) :
    PL sz (fun x => (l x).getD (i x) (d x)) encIn encA := by
  obtain ⟨c1, hc1⟩ := hl.length_le
  obtain ⟨c2, hc2⟩ := hd.length_le
  have hstep : PL (fun q : (γ × (ℕ × α)) × α => sz q.1.1)
      (fun q => gdStep (i q.1.1) q.1.2 q.2) (encPair (encPair encIn (encPair Turing.MultiTapeTM.encNat encA)) encA)
      (encPair Turing.MultiTapeTM.encNat encA) := by
    have hi' : PL (fun q : (γ × (ℕ × α)) × α => sz q.1.1) (fun q => i q.1.1)
        (encPair (encPair encIn (encPair Turing.MultiTapeTM.encNat encA)) encA) Turing.MultiTapeTM.encNat := pull (PL.fst' pl1) hi
    exact ((PL.natAdd' (PL.fst' (PL.snd' pl1)) (PL.const 1)).prod
      (PL.ite (PL.natEq' (PL.fst' (PL.snd' pl1)) hi') pl2 (PL.snd' (PL.snd' pl1)))).congr
      fun q => by simp [gdStep]
  refine (PL.snd' (PL.foldW (list := l) (init := fun x => ((0 : ℕ), d x))
    (step := fun x => gdStep (i x)) hl ((PL.const 0).prod hd) hstep
    ⟨3 * c1 + c2 + 2, fun x j _ => ?_⟩)).congr fun x => (getD_eq_fold _ _ _).symm
  obtain ⟨h1, h2⟩ := gd_state (i x) (d x)
    (fun a => (encA a).length ≤ (encList encA (l x)).length + (encA (d x)).length)
    ((l x).take j) (fun a ha => by
      have := length_le_encList_of_mem encA (List.mem_of_mem_take ha); omega) (by omega)
  rw [length_encPair, encNat_apply]
  have h3 := FLOW.length_bits_le_self (((l x).take j).foldl (gdStep (i x)) (0, d x)).1
  have h4 : ((l x).take j).length ≤ (l x).length := by rw [List.length_take]; omega
  have h5 := length_le_length_encList encA (l x)
  have h6 := hc1 x
  have h7 := hc2 x
  dsimp only at h6 h7 h2 ⊢
  nlinarith
variable {U : UFam} {par : γ → U.Par}
theorem sumMapW {A : Type} {encA : A ↪ List Bool} {list : γ → List A} {f : γ → A → U.R}
    (hpar : PL sz par encIn U.encPar) (hlist : PL sz list encIn (encList encA))
    (hf : PL (fun q : γ × A => sz q.1) (fun q => f q.1 q.2) (encPair encIn encA) U.encR)
    (hv : ∀ x, ∀ a ∈ list x, U.valid (par x) (f x a)) (hw : ∀ x, U.w (par x) ≤ sz x) :
    PL sz (fun x => rSum (U.ops (par x)) ((list x).map (f x))) encIn U.encR := by
  have hp : PL (fun q : (γ × U.R) × A => sz q.1.1) (fun q => par q.1.1)
      (encPair (encPair encIn U.encR) encA) U.encPar := pull (PL.fst' pl1) hpar
  have hstep : PL (fun q : (γ × U.R) × A => sz q.1.1)
      (fun q => (U.ops (par q.1.1)).add q.1.2 (f q.1.1 q.2))
      (encPair (encPair encIn U.encR) encA) U.encR :=
    UFam.addC hp (PL.snd' pl1) (lift_t hf) (fun q => hw q.1.1)
  refine (PL.foldW (list := list) (init := fun x => (U.ops (par x)).zero)
    (step := fun x acc a => (U.ops (par x)).add acc (f x a))
    hlist (UFam.zeroC hpar hw) hstep ⟨1, fun x i _ => ?_⟩).congr fun x => ?_
  · have hv' := foldl_inv (U.valid (par x)) (fun acc a => (U.ops (par x)).add acc (f x a))
      ((list x).take i) _ (U.closed _).zero
      (fun s a ha hs => (U.closed _).add _ _ hs (hv x a (List.mem_of_mem_take ha)))
    have := U.len_valid _ _ hv'
    have := hw x
    omega
  · simp only [rSum, List.foldl_map]
theorem rPow_pl {a : γ → U.R} {j : γ → ℕ} (hpar : PL sz par encIn U.encPar)
    (ha : PL sz a encIn U.encR) (hj : PL sz j encIn Turing.MultiTapeTM.encNat)
    (hav : ∀ x, U.valid (par x) (a x)) (hw : ∀ x, U.w (par x) ≤ sz x) (hjw : ∀ x, j x ≤ sz x) :
    PL sz (fun x => rPow (U.ops (par x)) (a x) (j x)) encIn U.encR := by
  have hlist : PL sz (fun x => List.replicate (j x) true) encIn (encList encBool) :=
    PL.ls (LS.replicateU (enc := encBool) true) (PL.natToUnary.comp_le hj hjw)
  have hp : PL (fun q : (γ × U.R) × Bool => sz q.1.1) (fun q => par q.1.1)
      (encPair (encPair encIn U.encR) encBool) U.encPar := pull (PL.fst' pl1) hpar
  have ha' : PL (fun q : (γ × U.R) × Bool => sz q.1.1) (fun q => a q.1.1)
      (encPair (encPair encIn U.encR) encBool) U.encR := pull (PL.fst' pl1) ha
  have hstep : PL (fun q : (γ × U.R) × Bool => sz q.1.1)
      (fun q => (U.ops (par q.1.1)).mul q.1.2 (a q.1.1))
      (encPair (encPair encIn U.encR) encBool) U.encR :=
    UFam.mulC hp (PL.snd' pl1) ha' (fun q => hw q.1.1)
  refine (PL.foldW (list := fun x => List.replicate (j x) true)
    (init := fun x => (U.ops (par x)).one)
    (step := fun x acc _ => (U.ops (par x)).mul acc (a x))
    hlist (UFam.oneC hpar hw) hstep ⟨1, fun x i _ => ?_⟩).congr fun x => rfl
  have hv' := foldl_inv (U.valid (par x)) (fun acc (_ : Bool) => (U.ops (par x)).mul acc (a x))
    ((List.replicate (j x) true).take i) _ (U.closed _).one
    (fun s _ _ hs => (U.closed _).mul _ _ hs (hav x))
  have := U.len_valid _ _ hv'
  have := hw x
  omega
abbrev eT3 (U : UFam) : U.R × U.R × U.R ↪ List Bool := ALG.eT U
theorem rMomN_pl {c j : γ → ℕ} {xt : γ → U.R × U.R × U.R} (hpar : PL sz par encIn U.encPar)
    (hc : PL sz c encIn Turing.MultiTapeTM.encNat) (hx : PL sz xt encIn (eT3 U)) (hj : PL sz j encIn Turing.MultiTapeTM.encNat)
    (hxv : ∀ x, TV (U.valid (par x)) (xt x)) (hw : ∀ x, U.w (par x) ≤ sz x)
    (hjw : ∀ x, j x ≤ sz x) :
    PL sz (fun x => rMomN (U.ops (par x)) (c x) (xt x) (j x)) encIn U.encR := by
  have h1 : PL sz (fun x => (xt x).1) encIn U.encR := PL.fst' hx
  have h2 : PL sz (fun x => (xt x).2.1) encIn U.encR := PL.fst' (PL.snd' hx)
  have h3 : PL sz (fun x => (xt x).2.2) encIn U.encR := PL.snd' (PL.snd' hx)
  have c2 : PL sz (fun x => 2 * c x) encIn Turing.MultiTapeTM.encNat := PL.natMul' (PL.const 2) hc
  have c3 : PL sz (fun x => 3 * c x) encIn Turing.MultiTapeTM.encNat := PL.natMul' (PL.const 3) hc
  have p0 := rPow_pl hpar h1 hj (fun x => (hxv x).1) hw hjw
  have p2 := rPow_pl hpar h1 (PL.natSub' hj c2) (fun x => (hxv x).1) hw
    (fun x => (Nat.sub_le _ _).trans (hjw x))
  have p3 := rPow_pl hpar h1 (PL.natSub' hj c3) (fun x => (hxv x).1) hw
    (fun x => (Nat.sub_le _ _).trans (hjw x))
  refine (PL.ite (PL.natLt' hj c2) p0 (PL.ite (PL.natLt' hj c3) (UFam.mulC hpar h2 p2 hw)
    (UFam.mulC hpar h3 p3 hw))).congr fun x => ?_
  unfold rMomN
  by_cases e1 : j x < 2 * c x
  · simp [e1]
  · by_cases e2 : j x < 3 * c x
    · simp [e1, e2]
    · simp [e1, e2]
theorem PL.up {α β : Type} {s s' : α → ℕ} {f : α → β} {e : α ↪ List Bool} {o : β ↪ List Bool}
    (h : PL s f e o) (hle : ∀ a, s a ≤ s' a) : PL s' f e o :=
  h.mono_sz ⟨1, fun a => by have := hle a; dsimp only; omega⟩
theorem nT_pl {xt : γ → U.R × U.R × U.R} (hpar : PL sz par encIn U.encPar)
    (hx : PL sz xt encIn (eT3 U)) (hw : ∀ x, U.w (par x) ≤ sz x) :
    PL sz (fun x => nT (U.ops (par x)) (xt x)) encIn (eT3 U) :=
  (UFam.normC hpar (PL.fst' hx) hw).prod ((UFam.normC hpar (PL.fst' (PL.snd' hx)) hw).prod
    (UFam.normC hpar (PL.snd' (PL.snd' hx)) hw))
theorem momSum_pl {c : γ → ℕ} {Rl : γ → List (U.R × U.R × U.R)} (hpar : PL sz par encIn U.encPar)
    (hc : PL sz c encIn Turing.MultiTapeTM.encNat) (hR : PL sz Rl encIn (encList (eT3 U)))
    (hw0 : ∀ x, U.w (par x) ≤ sz x) :
    PL (fun q : γ × ℕ => sz q.1 + q.2)
      (fun q => rSum (U.ops (par q.1))
        ((Rl q.1).map (fun e => rMomN (U.ops (par q.1)) (c q.1) (nT (U.ops (par q.1)) e) q.2)))
      (encPair encIn Turing.MultiTapeTM.encNat) U.encR := by
  have hp : PL (fun q : γ × ℕ => sz q.1 + q.2) (fun q => par q.1) (encPair encIn Turing.MultiTapeTM.encNat) U.encPar :=
    PL.up (pull pl1 hpar) fun _ => Nat.le_add_right _ _
  have hR' : PL (fun q : γ × ℕ => sz q.1 + q.2) (fun q => Rl q.1) (encPair encIn Turing.MultiTapeTM.encNat)
      (encList (eT3 U)) := PL.up (pull pl1 hR) fun _ => Nat.le_add_right _ _
  have hin2 : PL (fun r : (γ × ℕ) × (U.R × U.R × U.R) => sz r.1.1 + r.1.2)
      (fun r => rMomN (U.ops (par r.1.1)) (c r.1.1) (nT (U.ops (par r.1.1)) r.2) r.1.2)
      (encPair (encPair encIn Turing.MultiTapeTM.encNat) (eT3 U)) U.encR := by
    have hp2 : PL (fun r : (γ × ℕ) × (U.R × U.R × U.R) => sz r.1.1 + r.1.2) (fun r => par r.1.1)
        (encPair (encPair encIn Turing.MultiTapeTM.encNat) (eT3 U)) U.encPar :=
      PL.up (pull (PL.fst' pl1) hpar) fun _ => Nat.le_add_right _ _
    have hc2 : PL (fun r : (γ × ℕ) × (U.R × U.R × U.R) => sz r.1.1 + r.1.2) (fun r => c r.1.1)
        (encPair (encPair encIn Turing.MultiTapeTM.encNat) (eT3 U)) Turing.MultiTapeTM.encNat :=
      PL.up (pull (PL.fst' pl1) hc) fun _ => Nat.le_add_right _ _
    have hw2 : ∀ r : (γ × ℕ) × (U.R × U.R × U.R), U.w (par r.1.1) ≤ sz r.1.1 + r.1.2 :=
      fun r => (hw0 r.1.1).trans (Nat.le_add_right _ _)
    exact rMomN_pl hp2 hc2 (nT_pl hp2 pl2 hw2) (PL.snd' pl1)
      (fun r => nT_valid (U.closed _) _) hw2 (fun r => Nat.le_add_left _ _)
  exact sumMapW (sz := fun q : γ × ℕ => sz q.1 + q.2) (par := fun q => par q.1)
    (f := fun q e => rMomN (U.ops (par q.1)) (c q.1) (nT (U.ops (par q.1)) e) q.2) hp hR' hin2
    (fun q e _ => rMomN_valid (U.closed _) _ _ (nT_valid (U.closed _) _) _)
    (fun q => (hw0 q.1).trans (Nat.le_add_right _ _))
theorem rMomOf_pl {c : γ → ℕ} {Rl : γ → List (U.R × U.R × U.R)} (hpar : PL sz par encIn U.encPar)
    (hc : PL sz c encIn Turing.MultiTapeTM.encNat) (hR : PL sz Rl encIn (encList (eT3 U)))
    (hRv : ∀ x, ∀ e ∈ Rl x, TV (U.valid (par x)) e)
    (hw : ∀ x, U.w (par x) * (4 * c x + 1) + (4 * c x + 1) * ((4 * c x).bits.length + 1) ≤ sz x) :
    PL sz (fun x => rMomOf (U.ops (par x)) (c x) (Rl x)) encIn U.eL := by
  have hw0 : ∀ x, U.w (par x) ≤ sz x := fun x => by have := hw x; nlinarith
  have hc0 : ∀ x, 4 * c x ≤ sz x := fun x => by have := hw x; have := U.w_pos (par x); nlinarith
  have hrange := PL.range' (PL.natMul' (PL.const 4) hc)
    (fun x => by have := hw x; (try dsimp only); omega)
  have hin := momSum_pl hpar hc hR hw0
  refine (PL.mapWith (par := fun x => x)
    (f := fun q : γ × ℕ => rSum (U.ops (par q.1))
      ((Rl q.1).map (fun e => rMomN (U.ops (par q.1)) (c q.1) (nT (U.ops (par q.1)) e) q.2)))
    hin PL.id hrange ⟨2, fun x a ha => ?_⟩ ⟨3, fun x => ?_⟩).congr fun x => ?_
  · have := List.mem_range.1 ha
    have := hc0 x
    (try dsimp only); omega
  · have hv : ∀ e ∈ (List.range (4 * c x)).map (fun a => rSum (U.ops (par x))
        ((Rl x).map (fun e => rMomN (U.ops (par x)) (c x) (nT (U.ops (par x)) e) a))),
        (U.encR e).length ≤ U.w (par x) := by
      intro e he
      obtain ⟨a, -, rfl⟩ := List.mem_map.1 he
      exact U.len_valid _ _ (rSum_valid (U.closed _) _ fun b hb => by
        obtain ⟨e, -, rfl⟩ := List.mem_map.1 hb
        exact rMomN_valid (U.closed _) _ _ (nT_valid (U.closed _) _) _)
    have h1 := length_encList_le U.encR _ hv
    rw [List.length_map, List.length_range] at h1
    have h2 := hw x
    have h3 := U.w_pos (par x)
    dsimp only
    nlinarith
  · unfold rMomOf
    apply List.map_congr_left
    intro j _
    congr 1
    apply List.map_congr_left
    intro e he
    rw [nT_id (U.closed _) e (hRv x e he)]
theorem rTagL_pl {t : γ → List U.R} {e : γ → List ℕ} (hpar : PL sz par encIn U.encPar)
    (ht : PL sz t encIn U.eL) (he : PL sz e encIn (encList Turing.MultiTapeTM.encNat))
    (htv : ∀ x, ∀ a ∈ t x, U.valid (par x) a) (hw : ∀ x, U.w (par x) ≤ sz x) :
    PL sz (fun x => rTagL (U.ops (par x)) (t x) (e x)) encIn U.encR := by
  have hf : PL (fun q : γ × ℕ => sz q.1) (fun q => (t q.1).getD q.2 (U.ops (par q.1)).zero)
      (encPair encIn Turing.MultiTapeTM.encNat) U.encR :=
    getDW (pull pl1 ht) pl2 (UFam.zeroC (pull pl1 hpar) fun q => hw q.1)
  exact sumMapW (f := fun x v => (t x).getD v (U.ops (par x)).zero) hpar he hf
    (fun x v _ => getD_valid (U.closed _) _ (htv x) _ _ (U.closed _).zero) hw
theorem ptIdx_pl {n u v ℓ : γ → ℕ} (hn : PL sz n encIn Turing.MultiTapeTM.encNat) (hu : PL sz u encIn Turing.MultiTapeTM.encNat)
    (hv : PL sz v encIn Turing.MultiTapeTM.encNat) (hl : PL sz ℓ encIn Turing.MultiTapeTM.encNat) :
    PL sz (fun x => ptIdx (n x) (u x) (v x) (ℓ x)) encIn Turing.MultiTapeTM.encNat :=
  (PL.natAdd' (PL.natAdd' hn (PL.natMul' (PL.const 2) (PL.natAdd' (PL.natMul' hu hn) hv))) hl).congr
    fun _ => rfl
theorem rBetaL_pl {n ℓ : γ → ℕ} {f : γ → ℕ × ℕ} {e : γ → List ℕ} {elt : γ → ℕ → U.R}
    (hpar : PL sz par encIn U.encPar) (hn : PL sz n encIn Turing.MultiTapeTM.encNat)
    (hf : PL sz f encIn (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat)) (hl : PL sz ℓ encIn Turing.MultiTapeTM.encNat)
    (he : PL sz e encIn (encList Turing.MultiTapeTM.encNat))
    (helt : PL (fun q : γ × ℕ => sz q.1) (fun q => elt q.1 q.2) (encPair encIn Turing.MultiTapeTM.encNat) U.encR)
    (hev : ∀ x i, U.valid (par x) (elt x i)) (hw : ∀ x, U.w (par x) ≤ sz x) :
    PL sz (fun x => rBetaL (U.ops (par x)) (n x) (elt x) (f x) (ℓ x) (e x)) encIn U.encR := by
  have hp : PL (fun q : γ × ℕ => sz q.1) (fun q => par q.1) (encPair encIn Turing.MultiTapeTM.encNat) U.encPar :=
    pull pl1 hpar
  have hw' : ∀ q : γ × ℕ, U.w (par q.1) ≤ sz q.1 := fun q => hw q.1
  have hidx : PL (fun q : γ × ℕ => sz q.1)
      (fun q => ptIdx (n q.1) (f q.1).1 (f q.1).2 (ℓ q.1)) (encPair encIn Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat :=
    ptIdx_pl (pull pl1 hn) (PL.fst' (pull pl1 hf)) (PL.snd' (pull pl1 hf)) (pull pl1 hl)
  have ha : PL (fun q : γ × ℕ => sz q.1) (fun q => elt q.1 (ptIdx (n q.1) (f q.1).1 (f q.1).2 (ℓ q.1)))
      (encPair encIn Turing.MultiTapeTM.encNat) U.encR :=
    PL.comp_le (sz' := fun q : γ × ℕ => sz q.1) (f := fun q : γ × ℕ => elt q.1 q.2) helt
      (g := fun q : γ × ℕ => (q.1, ptIdx (n q.1) (f q.1).1 (f q.1).2 (ℓ q.1))) (pl1.prod hidx)
      (fun _ => le_rfl)
  have hfun : PL (fun q : γ × ℕ => sz q.1)
      (fun q => (U.ops (par q.1)).inv ((U.ops (par q.1)).sub
        (elt q.1 (ptIdx (n q.1) (f q.1).1 (f q.1).2 (ℓ q.1))) (elt q.1 q.2)))
      (encPair encIn Turing.MultiTapeTM.encNat) U.encR :=
    UFam.invC hp (UFam.subC hp ha helt hw') hw'
  exact sumMapW (f := fun x w => (U.ops (par x)).inv ((U.ops (par x)).sub
      (elt x (ptIdx (n x) (f x).1 (f x).2 (ℓ x))) (elt x w))) hpar he hfun
    (fun x w _ => (U.closed _).inv _ ((U.closed _).sub _ _ (hev x _) (hev x _))) hw
theorem rTripL_pl {n : γ → ℕ} {t : γ → List U.R} {f : γ → ℕ × ℕ} {e : γ → List ℕ}
    {elt : γ → ℕ → U.R} (hpar : PL sz par encIn U.encPar) (hn : PL sz n encIn Turing.MultiTapeTM.encNat)
    (ht : PL sz t encIn U.eL) (hf : PL sz f encIn (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat))
    (he : PL sz e encIn (encList Turing.MultiTapeTM.encNat))
    (helt : PL (fun q : γ × ℕ => sz q.1) (fun q => elt q.1 q.2) (encPair encIn Turing.MultiTapeTM.encNat) U.encR)
    (hev : ∀ x i, U.valid (par x) (elt x i)) (htv : ∀ x, ∀ a ∈ t x, U.valid (par x) a)
    (hw : ∀ x, U.w (par x) ≤ sz x) :
    PL sz (fun x => rTripL (U.ops (par x)) (n x) (elt x) (t x) (f x) (e x)) encIn (eT3 U) :=
  ((rTagL_pl hpar ht he htv hw).prod ((rBetaL_pl hpar hn hf (PL.const 0) he helt hev hw).prod
    (rBetaL_pl hpar hn hf (PL.const 1) he helt hev hw))).congr fun _ => rfl
end Cert
end HypRecov.IMPL.CACHE

end
section
set_option linter.dupNamespace false
set_option linter.unusedSectionVars false
namespace HypRecov.IMPL.CACHE
open Turing.MultiTapeTM HypRecov.LS HypRecov.IMPL HypRecov.IMPL.ALG HypRecov.CACHE UFam
abbrev eTrIn (U : UFam) : U.Par × ℕ × ℕ × U.R × List U.R ↪ List Bool :=
  encPair U.encPar (encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat (encPair U.encR U.eL)))
def TrHyp (U : UFam) : Prop :=
  PL (fun q : U.Par × ℕ × ℕ × U.R × List U.R => U.w q.1 * (q.2.2.2.2.length + 1) + q.2.1 + q.2.2.1)
    (fun q => SYN.rRootsTrG (U.ops q.1) q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) (eTrIn U) (encOption U.eL)
section Facts
variable {R : Type} (O : FOps R)
theorem rRootsTrG_len (D nb : ℕ) (g : R) (P l : List R) (h : SYN.rRootsTrG O D nb g P = some l) :
    l.length ≤ P.length := by
  unfold SYN.rRootsTrG at h
  split_ifs at h with h1
  cases h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  rw [List.length_map]; exact h1.2
theorem rPsd_len (D nb : ℕ) (g : R) (w : ℕ) (s l : List R) (h : rPsd O D nb g w s = some l) :
    ∃ lam, SYN.rPadeLam O w s = some lam ∧ l.length ≤ lam.length := by
  unfold rPsd at h
  cases hl : SYN.rPadeLam O w s with
  | none => rw [hl] at h; cases h
  | some lam =>
    rw [hl, Option.bind_some] at h
    obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 h
    refine ⟨lam, rfl, ?_⟩
    rw [List.length_map]
    exact (rRootsTrG_len O _ _ _ _ _ hr).trans (length_rMonic_le O lam)
theorem rPsd_len' (D nb : ℕ) (g : R) (w : ℕ) (s l : List R) (h : rPsd O D nb g w s = some l) :
    l.length ≤ w + 1 := by
  obtain ⟨lam, h1, h2⟩ := rPsd_len O D nb g w s l h
  exact h2.trans (SYN.rPadeLam_length O w s lam h1)
theorem rPadeLam_short (K : ℕ) (s lam : List R) (hs : s.length ≤ K) (h : SYN.rPadeLam O K s = some lam) :
    lam.length ≤ 1 := by
  have hfold : SYN.rEeaFold O K s = (true, (SYN.rEeaInit O K s).2) := by
    unfold SYN.rEeaFold
    rw [show 2 * K + 2 = (2 * K + 1) + 1 by ring, List.replicate_succ, List.foldl_cons]
    have hstep : SYN.rEeaStep O K (SYN.rEeaInit O K s) true = (true, (SYN.rEeaInit O K s).2) := by
      have : (rTrim O (rTrim O (s.take (2 * K)))).length ≤ K := by
        have := length_rTrim_le O (rTrim O (s.take (2 * K)))
        have := length_rTrim_le O (s.take (2 * K))
        have := (List.take_sublist (2 * K) s).length_le
        omega
      unfold SYN.rEeaStep SYN.rEeaInit
      simp only [Bool.false_eq_true, ↓reduceIte, this]
    rw [hstep, SYN.rEea_done]
  unfold SYN.rPadeLam at h
  rw [hfold] at h
  simp only [if_true] at h
  unfold SYN.rPadeFin SYN.rEeaInit at h
  dsimp only at h
  split_ifs at h
  cases h
  refine (List.length_take_le' _ _).trans ?_
  refine (length_rTrim_le O _).trans ?_
  rw [length_rScale]; rfl
theorem rDecodeLink_guard (D nb : ℕ) (g : R) (w c : ℕ) (L : List R) (hw : 2 ≤ w) (hc : 2 * c < w) :
    rDecodeLink O D nb g w c L = none := by
  unfold rDecodeLink
  cases hp : rPsd O D nb g w (L.take (2 * c)) with
  | none => rfl
  | some τs =>
    obtain ⟨lam, h1, h2⟩ := rPsd_len O D nb g w _ _ hp
    have h3 := rPadeLam_short O w _ lam
      (by have := List.length_take_le (2 * c) L; omega) h1
    simp only
    rw [if_neg (by omega)]
theorem rDecodeLink_eq_min (D nb : ℕ) (g : R) (w c : ℕ) (L : List R) :
    rDecodeLink O D nb g w c L =
      if decide (2 ≤ w) && decide (2 * c < w) then none
      else rDecodeLink O D nb g (min w (2 * c + 1)) c L := by
  by_cases h : 2 ≤ w ∧ 2 * c < w
  · simp only [h.1, h.2, decide_true, Bool.and_self, if_true]
    exact rDecodeLink_guard O D nb g w c L h.1 h.2
  · have h' : (decide (2 ≤ w) && decide (2 * c < w)) = false := by
      rcases Nat.lt_or_ge w 2 with h1 | h1
      · simp [show ¬ 2 ≤ w by omega]
      · simp [show ¬ 2 * c < w from fun h2 => h ⟨h1, h2⟩]
    have hle : w ≤ 2 * c + 1 := by
      rcases Nat.lt_or_ge w 2 with h1 | h1
      · omega
      · have : ¬ 2 * c < w := fun h2 => h ⟨h1, h2⟩
        omega
    rw [h', if_neg (by simp), min_eq_left hle]
theorem zip3_eq {α : Type} (z : α) (τ A B : List α) (hA : A.length = τ.length) (hB : B.length = τ.length) :
    τ.zip (A.zip B) = (List.range τ.length).map (fun i => (τ.getD i z, A.getD i z, B.getD i z)) := by
  apply List.ext_getElem
  · simp [hA, hB]
  · intro i h1 h2
    simp only [List.length_map, List.length_range] at h2
    simp [List.getD_eq_getElem?_getD, h2, hA, hB]
end Facts
section Cert
variable {γ : Type} {sz : γ → ℕ} {encIn : γ ↪ List Bool} {U : UFam} {par : γ → U.Par}
theorem lin_pl {α : Type} {s : α → ℕ} {e : α ↪ List Bool} {p : α → U.Par} {a : α → U.R}
    (hp : PL s p e U.encPar) (ha : PL s a e U.encR) (hw : ∀ x, U.w (p x) ≤ s x) :
    PL s (fun x => [(U.ops (p x)).one, (U.ops (p x)).neg (a x)]) e U.eL :=
  PL.ls₂ HypRecov.IMPL.LS.cons (UFam.oneC hp hw)
    (PL.ls₂ HypRecov.IMPL.LS.cons (UFam.negC hp ha hw) (PL.const []))
theorem lamFold_len (O : FOps U.R) (l acc : List U.R) :
    (l.foldl (fun acc x => rMul O [O.one, O.neg x] acc) acc).length ≤ acc.length + 2 * l.length := by
  induction l generalizing acc with
  | nil => simp
  | cons a l ih =>
    rw [List.foldl_cons]
    have := ih (rMul O [O.one, O.neg a] acc)
    have := length_rMul_le O [O.one, O.neg a] acc
    simp only [List.length_cons, List.length_nil] at *
    omega
theorem rLamOf_len (O : FOps U.R) (xs : List U.R) : (rLamOf O xs).length ≤ 2 * xs.length + 1 := by
  have := lamFold_len O xs.reverse [O.one]
  simp only [List.length_reverse, List.length_singleton] at this
  unfold rLamOf; omega
theorem rLamOf_pl {xs : γ → List U.R} (hpar : PL sz par encIn U.encPar) (hxs : PL sz xs encIn U.eL)
    (hw : ∀ x, U.w (par x) * (2 * (xs x).length + 4) ≤ sz x) :
    PL sz (fun x => rLamOf (U.ops (par x)) (xs x)) encIn U.eL := by
  have hstep : PL (fun q : (U.Par × List U.R) × U.R => U.w q.1.1 * (q.1.2.length + 3))
      (fun q => rMul (U.ops q.1.1) [(U.ops q.1.1).one, (U.ops q.1.1).neg q.2] q.1.2)
      (encPair (encPair U.encPar U.eL) U.encR) U.eL := by
    have hp : PL (fun q : (U.Par × List U.R) × U.R => U.w q.1.1 * (q.1.2.length + 3)) (fun q => q.1.1)
        (encPair (encPair U.encPar U.eL) U.encR) U.encPar := PL.fst' pl1
    have hw1 : ∀ q : (U.Par × List U.R) × U.R, U.w q.1.1 ≤ U.w q.1.1 * (q.1.2.length + 3) :=
      fun q => Nat.le_mul_of_pos_right _ (by omega)
    exact rMul_pl hp (lin_pl hp pl2 hw1) (PL.snd' pl1) fun q => le_of_eq (by simp only [List.length_cons, List.length_nil]; ring)
  have hfold := PL.foldlWith (encA := U.encR) (encL := U.eL) (encB := U.eL)
    (szs := fun q : (U.Par × List U.R) × U.R => U.w q.1.1 * (q.1.2.length + 3))
    (par := par) (list := fun x => (xs x).reverse)
    (init := fun x => [(U.ops (par x)).one])
    (step := fun (p : U.Par) (acc : List U.R) (a : U.R) =>
      rMul (U.ops p) [(U.ops p).one, (U.ops p).neg a] acc)
    hpar (PL.ls HypRecov.IMPL.LS.reverse hxs)
    (PL.ls₂ HypRecov.IMPL.LS.cons (UFam.oneC hpar fun x => by have := hw x; nlinarith) (PL.const []))
    hstep ?_ ?_
  · exact hfold.congr fun x => rfl
  · refine ⟨3, fun x i _ => ?_⟩
    have hv := foldl_inv (fun acc : List U.R => ∀ e ∈ acc, U.valid (par x) e)
      (fun acc a => rMul (U.ops (par x)) [(U.ops (par x)).one, (U.ops (par x)).neg a] acc)
      (((xs x).reverse).take i) [(U.ops (par x)).one]
      (by intro e he; rw [List.mem_singleton] at he; rw [he]; exact (U.closed _).one)
      (fun s a _ _ => rMul_valid (U.closed _) _ _)
    have hl := lamFold_len (U.ops (par x)) (((xs x).reverse).take i) [(U.ops (par x)).one]
    have h1 := encL_le hv
    have h2 : (((xs x).reverse).take i).length ≤ (xs x).length := by
      rw [List.length_take, List.length_reverse]; omega
    have h3 := hw x
    have h4 := U.w_pos (par x)
    simp only [List.length_singleton] at hl
    have h5 : (U.eL (List.foldl (fun acc a => rMul (U.ops (par x)) [(U.ops (par x)).one,
        (U.ops (par x)).neg a] acc) [(U.ops (par x)).one] (List.take i (xs x).reverse))).length ≤
        (2 * (xs x).length + 1) * (2 * U.w (par x) + 1) :=
      h1.trans (Nat.mul_le_mul_right _ (by omega))
    refine h5.trans ?_
    nlinarith
  · refine ⟨1, fun x i hi => ?_⟩
    have hl := lamFold_len (U.ops (par x)) (((xs x).reverse).take i) [(U.ops (par x)).one]
    have h2 : (((xs x).reverse).take i).length ≤ (xs x).length := by
      rw [List.length_take, List.length_reverse]; omega
    simp only [List.length_singleton] at hl
    have h3 := hw x
    have h5 : U.w (par x) * ((List.foldl (fun acc a => rMul (U.ops (par x)) [(U.ops (par x)).one,
        (U.ops (par x)).neg a] acc) [(U.ops (par x)).one] (List.take i (xs x).reverse)).length + 3) ≤
        U.w (par x) * (2 * (xs x).length + 4) := Nat.mul_le_mul_left _ (by omega)
    dsimp only
    nlinarith
theorem rPsd_valid {R : Type} {O : FOps R} {P : R → Prop} (hc : O.Closed P) (D nb : ℕ) (g : R)
    (w : ℕ) (s l : List R) (h : rPsd O D nb g w s = some l) : ∀ e ∈ l, P e := by
  unfold rPsd at h
  cases hl : SYN.rPadeLam O w s with
  | none => rw [hl] at h; cases h
  | some lam =>
    rw [hl, Option.bind_some] at h
    obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 h
    intro e he
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 he
    exact hc.inv _ (SYN.rRootsTrG_valid hc _ _ _ _ _ hr a ha)
theorem rPsd_pl (htr : TrHyp U) {D nb K : γ → ℕ} {g : γ → U.R} {s : γ → List U.R}
    (hpar : PL sz par encIn U.encPar) (hD : PL sz D encIn Turing.MultiTapeTM.encNat) (hnb : PL sz nb encIn Turing.MultiTapeTM.encNat)
    (hg : PL sz g encIn U.encR) (hK : PL sz K encIn Turing.MultiTapeTM.encNat) (hs : PL sz s encIn U.eL)
    (hw : ∀ x, U.w (par x) * (K x + (s x).length + 2) + D x + nb x ≤ sz x) :
    PL sz (fun x => rPsd (U.ops (par x)) (D x) (nb x) (g x) (K x) (s x)) encIn (encOption U.eL) := by
  have hw0 : ∀ x, U.w (par x) ≤ sz x := fun x => by have := hw x; nlinarith
  have hlamO := SYN.rPadeLam_pl hpar hK hs fun x =>
    le_trans (Nat.mul_le_mul_left (U.w (par x))
      (show K x + (s x).length + 1 ≤ K x + (s x).length + 2 by omega)) (by have := hw x; omega)
  have hlam := PL.getD' [] hlamO
  have llam : ∀ x, ((SYN.rPadeLam (U.ops (par x)) (K x) (s x)).getD []).length ≤ K x + 1 := by
    intro x
    cases h : SYN.rPadeLam (U.ops (par x)) (K x) (s x) with
    | none => simp
    | some l => exact SYN.rPadeLam_length _ _ _ _ h
  have hmon := rMonic_pl hpar hlam fun x =>
    le_trans (Nat.mul_le_mul_left (U.w (par x))
      (show ((SYN.rPadeLam (U.ops (par x)) (K x) (s x)).getD []).length + 1 ≤ K x + (s x).length + 2
        by have := llam x; omega)) (by have := hw x; omega)
  have lmon : ∀ x, (rMonic (U.ops (par x)) ((SYN.rPadeLam (U.ops (par x)) (K x) (s x)).getD [])).length
      ≤ K x + 1 := fun x => (length_rMonic_le _ _).trans (llam x)
  have hroots : PL sz (fun x => SYN.rRootsTrG (U.ops (par x)) (D x) (nb x) (g x)
      (rMonic (U.ops (par x)) ((SYN.rPadeLam (U.ops (par x)) (K x) (s x)).getD [])))
      encIn (encOption U.eL) :=
    PL.comp_le (sz' := fun q : U.Par × ℕ × ℕ × U.R × List U.R =>
        U.w q.1 * (q.2.2.2.2.length + 1) + q.2.1 + q.2.2.1)
      (f := fun q : U.Par × ℕ × ℕ × U.R × List U.R =>
        SYN.rRootsTrG (U.ops q.1) q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) (encMid := eTrIn U) htr
      (g := fun x => (par x, D x, nb x, g x,
        rMonic (U.ops (par x)) ((SYN.rPadeLam (U.ops (par x)) (K x) (s x)).getD [])))
      (hpar.prod (hD.prod (hnb.prod (hg.prod hmon)))) fun x => by
      have := lmon x
      have h2 : U.w (par x) * ((rMonic (U.ops (par x))
          ((SYN.rPadeLam (U.ops (par x)) (K x) (s x)).getD [])).length + 1) ≤
          U.w (par x) * (K x + (s x).length + 2) := Nat.mul_le_mul_left _ (by omega)
      have := hw x
      (try dsimp only); omega
  have hrts := PL.getD' [] hroots
  have hinv := PL.mapWith (f := fun q : U.Par × U.R => (U.ops q.1).inv q.2) U.inv_pl hpar hrts
    ⟨1, fun x _ _ => by have := hw0 x; (try dsimp only); omega⟩ ⟨3, fun x => by
      set rts := (SYN.rRootsTrG (U.ops (par x)) (D x) (nb x) (g x)
        (rMonic (U.ops (par x)) ((SYN.rPadeLam (U.ops (par x)) (K x) (s x)).getD []))).getD [] with hr
      have hv : ∀ e ∈ rts, U.valid (par x) e := by
        intro e he
        rw [hr] at he
        cases h : SYN.rRootsTrG (U.ops (par x)) (D x) (nb x) (g x)
          (rMonic (U.ops (par x)) ((SYN.rPadeLam (U.ops (par x)) (K x) (s x)).getD [])) with
        | none => rw [h] at he; simp at he
        | some l => rw [h] at he; exact SYN.rRootsTrG_valid (U.closed _) _ _ _ _ _ h e he
      have hlen : rts.length ≤ K x + 1 := by
        rw [hr]
        cases h : SYN.rRootsTrG (U.ops (par x)) (D x) (nb x) (g x)
          (rMonic (U.ops (par x)) ((SYN.rPadeLam (U.ops (par x)) (K x) (s x)).getD [])) with
        | none => simp
        | some l => exact (rRootsTrG_len _ _ _ _ _ _ h).trans (lmon x)
      have h1 := length_encList_le U.encR (rts.map fun a => (U.ops (par x)).inv a)
        (b := U.w (par x)) (fun e he => by
          obtain ⟨a, ha, rfl⟩ := List.mem_map.1 he
          exact U.len_valid _ _ ((U.closed _).inv _ (hv a ha)))
      rw [List.length_map] at h1
      have h2 := hw x
      have h3 := U.w_pos (par x)
      have h4 : rts.length * (2 * U.w (par x) + 1) ≤ (K x + 1) * (2 * U.w (par x) + 1) :=
        Nat.mul_le_mul_right _ hlen
      dsimp only
      nlinarith⟩
  refine (PL.ite (PL.isSome' hlamO) (PL.ite (PL.isSome' hroots) (PL.some' hinv) (PL.const none))
    (PL.const none)).congr fun x => ?_
  unfold rPsd
  cases h1 : SYN.rPadeLam (U.ops (par x)) (K x) (s x) with
  | none => simp
  | some lam =>
    simp only [Option.isSome_some, Option.getD_some, Option.bind_some, ↓reduceIte]
    cases h2 : SYN.rRootsTrG (U.ops (par x)) (D x) (nb x) (g x) (rMonic (U.ops (par x)) lam) with
    | none => simp
    | some r => simp
theorem rCf_pl {K : γ → ℕ} {s xs : γ → List U.R} (hpar : PL sz par encIn U.encPar)
    (hK : PL sz K encIn Turing.MultiTapeTM.encNat) (hs : PL sz s encIn U.eL) (hxs : PL sz xs encIn U.eL)
    (hw : ∀ x, U.w (par x) * (K x + (s x).length + 2 * (xs x).length + 4) ≤ sz x) :
    PL sz (fun x => rCf (U.ops (par x)) (K x) (s x) (xs x)) encIn U.eL := by
  have hlam := rLamOf_pl hpar hxs fun x => (Nat.mul_le_mul_left _ (by omega)).trans (hw x)
  have hf : PL (fun q : (U.Par × ℕ × List U.R × List U.R) × U.R =>
        U.w q.1.1 * (q.1.2.1 + q.1.2.2.1.length + q.1.2.2.2.length + 1))
      (fun q => SYN.rPadeCoef (U.ops q.1.1) q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2)
      (encPair (encPair U.encPar (encPair Turing.MultiTapeTM.encNat (encPair U.eL U.eL))) U.encR) U.encR :=
    SYN.rPadeCoef_pl (PL.fst' pl1) (PL.fst' (PL.snd' pl1)) (PL.fst' (PL.snd' (PL.snd' pl1)))
      (PL.snd' (PL.snd' (PL.snd' pl1))) pl2 fun _ => le_rfl
  refine (PL.mapWith (par := fun x => (par x, K x, s x, rLamOf (U.ops (par x)) (xs x)))
    (f := fun q : (U.Par × ℕ × List U.R × List U.R) × U.R =>
      SYN.rPadeCoef (U.ops q.1.1) q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2)
    hf (hpar.prod (hK.prod (hs.prod hlam))) hxs ⟨1, fun x a _ => ?_⟩ ⟨3, fun x => ?_⟩).congr
    fun x => rfl
  · have := rLamOf_len (U.ops (par x)) (xs x)
    have h2 : U.w (par x) * (K x + (s x).length + (rLamOf (U.ops (par x)) (xs x)).length + 1) ≤
        U.w (par x) * (K x + (s x).length + 2 * (xs x).length + 4) :=
      Nat.mul_le_mul_left _ (by omega)
    have := hw x
    (try dsimp only); omega
  · have h1 := length_encList_le U.encR ((xs x).map fun a => SYN.rPadeCoef (U.ops (par x)) (K x)
      (s x) (rLamOf (U.ops (par x)) (xs x)) a) (b := U.w (par x)) (fun e he => by
        obtain ⟨a, -, rfl⟩ := List.mem_map.1 he
        exact U.len_valid _ _ (SYN.rPadeCoef_valid (U.closed _) _ _ _ _))
    rw [List.length_map] at h1
    have h2 := hw x
    have h3 := U.w_pos (par x)
    dsimp only
    nlinarith
end Cert
end HypRecov.IMPL.CACHE

end
section
set_option linter.dupNamespace false
set_option linter.unusedSectionVars false
namespace HypRecov.IMPL.CACHE
open Turing.MultiTapeTM HypRecov.LS HypRecov.IMPL HypRecov.IMPL.ALG HypRecov.CACHE UFam
section Cert
variable {γ : Type} {sz : γ → ℕ} {encIn : γ ↪ List Bool} {U : UFam} {par : γ → U.Par}
theorem unaryOf {n : γ → ℕ} (h : PL sz n encIn Turing.MultiTapeTM.encNat) (hle : ∀ x, n x ≤ sz x) :
    PL sz n encIn encUnary :=
  PL.natToUnary.comp_le h hle
theorem bits_len_mono {a b : ℕ} (h : a ≤ b) : a.bits.length ≤ b.bits.length := by
  rw [Nat.size_eq_bits_len, Nat.size_eq_bits_len]; exact Nat.size_le_size h
theorem getD_mem_of_lt {α : Type} (l : List α) (i : ℕ) (d : α) (h : i < l.length) : l.getD i d ∈ l := by
  rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h
theorem dec_body_eq {R : Type} (o : Option (List R)) (W : ℕ) (f1 f2 : List R → List R)
    (hf1 : ∀ τ, (f1 τ).length = τ.length) (hf2 : ∀ τ, (f2 τ).length = τ.length) (z : R) :
    (if (o.isSome && decide ((o.getD []).length = W)) = true then
      some ((List.range (o.getD []).length).map (fun i =>
        ((o.getD []).getD i z, (f1 (o.getD [])).getD i z, (f2 (o.getD [])).getD i z)))
      else none) =
    (match o with
      | none => none
      | some τs => if τs.length = W then some (τs.zip ((f1 τs).zip (f2 τs))) else none) := by
  cases o with
  | none => simp
  | some τs =>
    simp only [Option.isSome_some, Bool.true_and, Option.getD_some, decide_eq_true_eq]
    split_ifs
    · rw [zip3_eq z τs _ _ (hf1 τs) (hf2 τs)]
    · rfl
theorem decBody_pl (htr : TrHyp U) {D nb W c : γ → ℕ} {g : γ → U.R} {L : γ → List U.R}
    (hpar : PL sz par encIn U.encPar) (hD : PL sz D encIn Turing.MultiTapeTM.encNat) (hnb : PL sz nb encIn Turing.MultiTapeTM.encNat)
    (hg : PL sz g encIn U.encR) (hW : PL sz W encIn Turing.MultiTapeTM.encNat) (hc : PL sz c encIn Turing.MultiTapeTM.encNat)
    (hL : PL sz L encIn U.eL) (hWc : ∀ x, W x ≤ 2 * c x + 1)
    (hw : ∀ x, U.w (par x) * ((L x).length + 8 * c x + 12) + D x + nb x +
      (2 * c x + 3) * ((2 * c x + 3).bits.length + 1) ≤ sz x) :
    PL sz (fun x => rDecodeLink (U.ops (par x)) (D x) (nb x) (g x) (W x) (c x) (L x)) encIn
      (encOption (encList (eT3 U))) := by
  have hcs : ∀ x, 3 * c x ≤ sz x := fun x => by have := hw x; have := U.w_pos (par x); nlinarith
  have hw0 : ∀ x, U.w (par x) ≤ sz x := fun x => by have := hw x; nlinarith
  have hu2 := unaryOf (PL.natMul' (PL.const 2) hc) (fun x => by have := hcs x; omega)
  have hu3 := unaryOf (PL.natMul' (PL.const 3) hc) (fun x => by have := hcs x; omega)
  have hu1 := unaryOf hc (fun x => by have := hcs x; omega)
  have hs1 : PL sz (fun x => (L x).take (2 * c x)) encIn U.eL := PL.ls₂ HypRecov.IMPL.LS.take hL hu2
  have hs2 : PL sz (fun x => ((L x).drop (2 * c x)).take (c x)) encIn U.eL :=
    PL.ls₂ HypRecov.IMPL.LS.take (PL.ls₂ HypRecov.IMPL.LS.drop hL hu2) hu1
  have hs3 : PL sz (fun x => (L x).drop (3 * c x)) encIn U.eL := PL.ls₂ HypRecov.IMPL.LS.drop hL hu3
  have hps := rPsd_pl htr hpar hD hnb hg hW hs1 fun x => by
    have := hWc x
    have h1 : ((L x).take (2 * c x)).length ≤ 2 * c x := List.length_take_le _ _
    have h2 : U.w (par x) * (W x + ((L x).take (2 * c x)).length + 2) ≤
        U.w (par x) * ((L x).length + 8 * c x + 12) := Nat.mul_le_mul_left _ (by omega)
    have := hw x
    omega
  set ps := fun x => rPsd (U.ops (par x)) (D x) (nb x) (g x) (W x) ((L x).take (2 * c x)) with hps_def
  have hτ := PL.getD' [] hps
  have lτ : ∀ x, ((ps x).getD []).length ≤ 2 * c x + 2 := by
    intro x
    cases h : ps x with
    | none => simp
    | some l => have := rPsd_len' _ _ _ _ _ _ _ h; have := hWc x; simp only [Option.getD_some]; omega
  have vτ : ∀ x, ∀ e ∈ (ps x).getD [], U.valid (par x) e := by
    intro x e he
    cases h : ps x with
    | none => rw [h] at he; simp at he
    | some l => rw [h] at he; exact rPsd_valid (U.closed _) _ _ _ _ _ _ h e he
  have hcf1 := rCf_pl hpar hW hs2 hτ fun x => by
    have := hWc x; have := lτ x
    have h1 : (((L x).drop (2 * c x)).take (c x)).length ≤ c x := List.length_take_le _ _
    have h2 : U.w (par x) * (W x + (((L x).drop (2 * c x)).take (c x)).length +
        2 * ((ps x).getD []).length + 4) ≤ U.w (par x) * ((L x).length + 8 * c x + 12) :=
      Nat.mul_le_mul_left _ (by omega)
    have := hw x
    omega
  have hcf2 := rCf_pl hpar hW hs3 hτ fun x => by
    have := hWc x; have := lτ x
    have h1 : ((L x).drop (3 * c x)).length ≤ (L x).length := by simp
    have h2 : U.w (par x) * (W x + ((L x).drop (3 * c x)).length +
        2 * ((ps x).getD []).length + 4) ≤ U.w (par x) * ((L x).length + 8 * c x + 12) :=
      Nat.mul_le_mul_left _ (by omega)
    have := hw x
    omega
  set cf1 := fun x => rCf (U.ops (par x)) (W x) (((L x).drop (2 * c x)).take (c x)) ((ps x).getD [])
  set cf2 := fun x => rCf (U.ops (par x)) (W x) ((L x).drop (3 * c x)) ((ps x).getD [])
  have hrange := PL.range' (PL.length' hτ) fun x => by
    have := lτ x
    have h1 := bits_len_mono (show ((ps x).getD []).length ≤ 2 * c x + 3 by omega)
    have h2 : (((ps x).getD []).length + 1) * (((ps x).getD []).length.bits.length + 1) ≤
        (2 * c x + 3) * ((2 * c x + 3).bits.length + 1) := Nat.mul_le_mul (by omega) (by omega)
    have := hw x
    omega
  have hf : PL (fun q : γ × ℕ => sz q.1)
      (fun q => (((ps q.1).getD []).getD q.2 U.r0, (cf1 q.1).getD q.2 U.r0, (cf2 q.1).getD q.2 U.r0))
      (encPair encIn Turing.MultiTapeTM.encNat) (eT3 U) :=
    (getDW (pull pl1 hτ) pl2 (PL.const U.r0)).prod ((getDW (pull pl1 hcf1) pl2 (PL.const U.r0)).prod
      (getDW (pull pl1 hcf2) pl2 (PL.const U.r0)))
  have hzip := PL.mapW (list := fun x => List.range ((ps x).getD []).length)
    (f := fun x i => (((ps x).getD []).getD i U.r0, (cf1 x).getD i U.r0, (cf2 x).getD i U.r0))
    hrange hf ⟨30, fun x => by
      have l1 : (cf1 x).length = ((ps x).getD []).length := by simp [cf1, rCf]
      have l2 : (cf2 x).length = ((ps x).getD []).length := by simp [cf2, rCf]
      have hb : ∀ e ∈ (List.range ((ps x).getD []).length).map (fun i =>
          (((ps x).getD []).getD i U.r0, (cf1 x).getD i U.r0, (cf2 x).getD i U.r0)),
          (eT3 U e).length ≤ 5 * U.w (par x) + 2 := by
        intro e he
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 he
        rw [List.mem_range] at hi
        have v1 := U.len_valid _ _ (vτ x _ (getD_mem_of_lt _ i U.r0 hi))
        have v2 : U.valid (par x) ((cf1 x).getD i U.r0) := by
          obtain ⟨a, -, ha⟩ := List.mem_map.1 (getD_mem_of_lt (cf1 x) i U.r0 (by omega))
          rw [← ha]; exact SYN.rPadeCoef_valid (U.closed _) _ _ _ _
        have v3 : U.valid (par x) ((cf2 x).getD i U.r0) := by
          obtain ⟨a, -, ha⟩ := List.mem_map.1 (getD_mem_of_lt (cf2 x) i U.r0 (by omega))
          rw [← ha]; exact SYN.rPadeCoef_valid (U.closed _) _ _ _ _
        have := U.len_valid _ _ v2
        have := U.len_valid _ _ v3
        simp only [eT3, ALG.eT, length_encPair]
        omega
      have h1 := length_encList_le (eT3 U) _ hb
      rw [List.length_map, List.length_range] at h1
      have := lτ x
      have h2 := hw x
      have h3 := U.w_pos (par x)
      have h4 : ((ps x).getD []).length * (2 * (5 * U.w (par x) + 2) + 1) ≤
          (2 * c x + 2) * (2 * (5 * U.w (par x) + 2) + 1) := Nat.mul_le_mul_right _ this
      nlinarith⟩
  refine (PL.ite (PL.and' (PL.isSome' hps) (PL.natEq' (PL.length' hτ) hW)) (PL.some' hzip)
    (PL.const none)).congr fun x => ?_
  unfold rDecodeLink
  simp only [hps_def, cf1, cf2]
  exact dec_body_eq _ _ _ _ (fun τ => by simp [rCf]) (fun τ => by simp [rCf]) U.r0
theorem rDecodeLink_pl (htr : TrHyp U) {D nb w c : γ → ℕ} {g : γ → U.R} {L : γ → List U.R}
    (hpar : PL sz par encIn U.encPar) (hD : PL sz D encIn Turing.MultiTapeTM.encNat) (hnb : PL sz nb encIn Turing.MultiTapeTM.encNat)
    (hg : PL sz g encIn U.encR) (hwc : PL sz w encIn Turing.MultiTapeTM.encNat) (hc : PL sz c encIn Turing.MultiTapeTM.encNat)
    (hL : PL sz L encIn U.eL)
    (hw : ∀ x, U.w (par x) * ((L x).length + 8 * c x + 12) + D x + nb x +
      (2 * c x + 3) * ((2 * c x + 3).bits.length + 1) ≤ sz x) :
    PL sz (fun x => rDecodeLink (U.ops (par x)) (D x) (nb x) (g x) (w x) (c x) (L x)) encIn
      (encOption (encList (eT3 U))) := by
  have h2c : PL sz (fun x => 2 * c x) encIn Turing.MultiTapeTM.encNat := PL.natMul' (PL.const 2) hc
  have hW : PL sz (fun x => min (w x) (2 * c x + 1)) encIn Turing.MultiTapeTM.encNat :=
    PL.min' hwc (PL.natAdd' h2c (PL.const 1))
  have hb := decBody_pl htr hpar hD hnb hg hW hc hL (fun x => min_le_right _ _) hw
  exact (PL.ite (PL.and' (PL.natLe' (PL.const 2) hwc) (PL.natLt' h2c hwc)) (PL.const none) hb).congr
    fun x => (rDecodeLink_eq_min _ _ _ _ _ _ _).symm
end Cert
end HypRecov.IMPL.CACHE

end
section
set_option linter.dupNamespace false
set_option linter.unusedSectionVars false
namespace HypRecov.IMPL.CACHE
open Turing.MultiTapeTM HypRecov.LS HypRecov.IMPL HypRecov.IMPL.ALG HypRecov.CACHE UFam
section Free
variable {γ : Type} {sz : γ → ℕ} {encIn : γ ↪ List Bool}
theorem npair_pl {u v : γ → ℕ} (hu : PL sz u encIn Turing.MultiTapeTM.encNat) (hv : PL sz v encIn Turing.MultiTapeTM.encNat) :
    PL sz (fun x => npair (u x) (v x)) encIn (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat) :=
  ((PL.min' hu hv).prod (PL.max' hu hv)).congr fun _ => rfl
theorem dPair_pl {D : γ → List (List ℕ)} {u v : γ → ℕ} (hD : PL sz D encIn eDL)
    (hu : PL sz u encIn Turing.MultiTapeTM.encNat) (hv : PL sz v encIn Turing.MultiTapeTM.encNat) :
    PL sz (fun x => dPair (D x) (u x) (v x)) encIn eDL :=
  (PL.filterW (t := fun x (e : List ℕ) => e.contains (u x) && e.contains (v x)) hD
    (PL.and' (PL.contains' pl2 (pull pl1 hu)) (PL.contains' pl2 (pull pl1 hv)))).congr fun _ => rfl
theorem lookN_pl {α : Type} {encα : α ↪ List Bool} {A : γ → List ((ℕ × ℕ) × α)} {f : γ → ℕ × ℕ}
    (hA : PL sz A encIn (encList (encPair (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat) encα)))
    (hf : PL sz f encIn (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat)) :
    PL sz (fun x => lookN (A x) (f x)) encIn (encOption (encPair (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat) encα)) :=
  (PL.findW (t := fun x a => decide (a.1 = f x)) hA (PL.eqL (PL.fst' pl2) (pull pl1 hf))).congr
    fun x => by unfold lookN; congr 1; funext a; exact (beq_eq_decide _ _).symm
abbrev eRec {α : Type} (encα : α ↪ List Bool) : (ℕ × ℕ) × ℕ × α ↪ List Bool :=
  encPair (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat) (encPair Turing.MultiTapeTM.encNat encα)
theorem cntN_eq {α β : Type} [Inhabited α] [Inhabited β] (A : List ((ℕ × ℕ) × ℕ × α))
    (Cp : List ((ℕ × ℕ) × ℕ × β)) (D : List (List ℕ)) (u v : ℕ) :
    cntN A Cp D u v =
      if (lookN A (npair u v)).isSome then ((lookN A (npair u v)).getD default).2.1 - (dPair D u v).length
      else if (lookN Cp (npair u v)).isSome then
        ((lookN Cp (npair u v)).getD default).2.1 - (dPair D u v).length
      else 0 := by
  unfold cntN
  cases lookN A (npair u v) <;> cases lookN Cp (npair u v) <;> rfl
theorem cntN_pl {α β : Type} [Inhabited α] [Inhabited β] {encα : α ↪ List Bool} {encβ : β ↪ List Bool}
    {A : γ → List ((ℕ × ℕ) × ℕ × α)} {Cp : γ → List ((ℕ × ℕ) × ℕ × β)} {D : γ → List (List ℕ)}
    {u v : γ → ℕ} (hA : PL sz A encIn (encList (eRec encα))) (hC : PL sz Cp encIn (encList (eRec encβ)))
    (hD : PL sz D encIn eDL) (hu : PL sz u encIn Turing.MultiTapeTM.encNat) (hv : PL sz v encIn Turing.MultiTapeTM.encNat) :
    PL sz (fun x => cntN (A x) (Cp x) (D x) (u x) (v x)) encIn Turing.MultiTapeTM.encNat := by
  have hf := npair_pl hu hv
  have hla := lookN_pl hA hf
  have hlc := lookN_pl hC hf
  have hdl := PL.length' (dPair_pl hD hu hv)
  exact (PL.ite (PL.isSome' hla) (PL.natSub' (PL.fst' (PL.snd' (PL.getD' default hla))) hdl)
    (PL.ite (PL.isSome' hlc) (PL.natSub' (PL.fst' (PL.snd' (PL.getD' default hlc))) hdl)
      (PL.const 0))).congr fun x => (cntN_eq _ _ _ _ _).symm
theorem crossN_pl {α : Type} {encα : α ↪ List Bool} {P0 : γ → List ℕ} {A : γ → List ((ℕ × ℕ) × α)}
    (hP : PL sz P0 encIn (encList Turing.MultiTapeTM.encNat))
    (hA : PL sz A encIn (encList (encPair (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat) encα))) :
    PL sz (fun x => crossN (P0 x) (A x)) encIn (encList (encPair (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat) encα)) :=
  (PL.filterW (t := fun x a => !decide (HypRecov.ALG.lab (P0 x) a.1.1 = HypRecov.ALG.lab (P0 x) a.1.2)) hA
    (PL.not' (PL.natEq' (PL.lab' (pull pl1 hP) (PL.fst' (PL.fst' pl2)))
      (PL.lab' (pull pl1 hP) (PL.snd' (PL.fst' pl2)))))).congr
    fun x => by unfold crossN; congr 1
end Free
section Resid
variable {γ : Type} {sz : γ → ℕ} {encIn : γ ↪ List Bool} {U : UFam} {par : γ → U.Par}
theorem eltLift {δ : Type} {s : δ → ℕ} {e : δ ↪ List Bool} {elt : γ → ℕ → U.R} (π : δ → γ)
    (hπ : PL s π e encIn) (hle : ∀ y, sz (π y) ≤ s y)
    (helt : PL (fun q : γ × ℕ => sz q.1) (fun q => elt q.1 q.2) (encPair encIn Turing.MultiTapeTM.encNat) U.encR) :
    PL (fun q : δ × ℕ => s q.1) (fun q => elt (π q.1) q.2) (encPair e Turing.MultiTapeTM.encNat) U.encR :=
  PL.comp_le (sz' := fun q : γ × ℕ => sz q.1) (f := fun q : γ × ℕ => elt q.1 q.2) helt
    (g := fun q : δ × ℕ => (π q.1, q.2)) ((hπ.comp_le pl1 (fun _ => le_rfl)).prod pl2)
    (fun q => hle q.1)
theorem residCoord_pl {n c : γ → ℕ} {t L : γ → List U.R} {f : γ → ℕ × ℕ} {dD : γ → List (List ℕ)}
    {elt : γ → ℕ → U.R} (hpar : PL sz par encIn U.encPar) (hn : PL sz n encIn Turing.MultiTapeTM.encNat)
    (hc : PL sz c encIn Turing.MultiTapeTM.encNat) (ht : PL sz t encIn U.eL) (hf : PL sz f encIn (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat))
    (hL : PL sz L encIn U.eL) (hdD : PL sz dD encIn eDL)
    (helt : PL (fun q : γ × ℕ => sz q.1) (fun q => elt q.1 q.2) (encPair encIn Turing.MultiTapeTM.encNat) U.encR)
    (hev : ∀ x i, U.valid (par x) (elt x i)) (htv : ∀ x, ∀ a ∈ t x, U.valid (par x) a)
    (hw0 : ∀ x, U.w (par x) ≤ sz x) :
    PL (fun q : γ × ℕ => sz q.1 + q.2)
      (fun q => (U.ops (par q.1)).sub ((L q.1).getD q.2 (U.ops (par q.1)).zero)
        (rSum (U.ops (par q.1)) ((dD q.1).map (fun e => rMomN (U.ops (par q.1)) (c q.1)
          (rTripL (U.ops (par q.1)) (n q.1) (elt q.1) (t q.1) (f q.1) e) q.2))))
      (encPair encIn Turing.MultiTapeTM.encNat) U.encR := by
  have up : ∀ q : γ × ℕ, sz q.1 ≤ sz q.1 + q.2 := fun _ => Nat.le_add_right _ _
  have hp : PL (fun q : γ × ℕ => sz q.1 + q.2) (fun q => par q.1) (encPair encIn Turing.MultiTapeTM.encNat) U.encPar :=
    PL.up (pull pl1 hpar) up
  have hw' : ∀ q : γ × ℕ, U.w (par q.1) ≤ sz q.1 + q.2 := fun q => (hw0 q.1).trans (up q)
  have hg : PL (fun q : γ × ℕ => sz q.1 + q.2) (fun q => (L q.1).getD q.2 (U.ops (par q.1)).zero)
      (encPair encIn Turing.MultiTapeTM.encNat) U.encR :=
    getDW (PL.up (pull pl1 hL) up) pl2 (UFam.zeroC hp hw')
  have up2 : ∀ r : (γ × ℕ) × List ℕ, sz r.1.1 ≤ sz r.1.1 + r.1.2 := fun _ => Nat.le_add_right _ _
  have hp2 : PL (fun r : (γ × ℕ) × List ℕ => sz r.1.1 + r.1.2) (fun r => par r.1.1)
      (encPair (encPair encIn Turing.MultiTapeTM.encNat) (encList Turing.MultiTapeTM.encNat)) U.encPar := PL.up (pull (PL.fst' pl1) hpar) up2
  have hw2 : ∀ r : (γ × ℕ) × List ℕ, U.w (par r.1.1) ≤ sz r.1.1 + r.1.2 :=
    fun r => (hw0 r.1.1).trans (up2 r)
  have helt2 : PL (fun q : ((γ × ℕ) × List ℕ) × ℕ => sz q.1.1.1 + q.1.1.2)
      (fun q => elt q.1.1.1 q.2) (encPair (encPair (encPair encIn Turing.MultiTapeTM.encNat) (encList Turing.MultiTapeTM.encNat)) Turing.MultiTapeTM.encNat)
      U.encR :=
    eltLift (s := fun r : (γ × ℕ) × List ℕ => sz r.1.1 + r.1.2) (fun r => r.1.1) (PL.fst' pl1) up2 helt
  have htrip := rTripL_pl (sz := fun r : (γ × ℕ) × List ℕ => sz r.1.1 + r.1.2)
    (par := fun r => par r.1.1) (elt := fun r => elt r.1.1) hp2 (PL.up (pull (PL.fst' pl1) hn) up2)
    (PL.up (pull (PL.fst' pl1) ht) up2) (PL.up (pull (PL.fst' pl1) hf) up2) pl2 helt2
    (fun r i => hev r.1.1 i) (fun r => htv r.1.1) hw2
  have hm := rMomN_pl hp2 (PL.up (pull (PL.fst' pl1) hc) up2) htrip (PL.snd' pl1)
    (fun r => rTripL_valid (U.closed _) _ _ (hev r.1.1) _ (htv r.1.1) _ _) hw2
    (fun r => Nat.le_add_left _ _)
  have hs := sumMapW (sz := fun q : γ × ℕ => sz q.1 + q.2) (par := fun q => par q.1)
    (f := fun q e => rMomN (U.ops (par q.1)) (c q.1)
      (rTripL (U.ops (par q.1)) (n q.1) (elt q.1) (t q.1) (f q.1) e) q.2)
    hp (PL.up (pull pl1 hdD) up) hm
    (fun q e _ => rMomN_valid (U.closed _) _ _
      (rTripL_valid (U.closed _) _ _ (hev q.1) _ (htv q.1) _ _) _) hw'
  exact UFam.subC hp hg hs hw'
theorem rResidL_pl {n c : γ → ℕ} {t L : γ → List U.R} {f : γ → ℕ × ℕ} {dD : γ → List (List ℕ)}
    {elt : γ → ℕ → U.R} (hpar : PL sz par encIn U.encPar) (hn : PL sz n encIn Turing.MultiTapeTM.encNat)
    (hc : PL sz c encIn Turing.MultiTapeTM.encNat) (ht : PL sz t encIn U.eL) (hf : PL sz f encIn (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat))
    (hL : PL sz L encIn U.eL) (hdD : PL sz dD encIn eDL)
    (helt : PL (fun q : γ × ℕ => sz q.1) (fun q => elt q.1 q.2) (encPair encIn Turing.MultiTapeTM.encNat) U.encR)
    (hev : ∀ x i, U.valid (par x) (elt x i)) (htv : ∀ x, ∀ a ∈ t x, U.valid (par x) a)
    (hLv : ∀ x, ∀ a ∈ L x, U.valid (par x) a)
    (hw : ∀ x, U.w (par x) * (4 * c x + 1) + (4 * c x + 1) * ((4 * c x).bits.length + 1) ≤ sz x) :
    PL sz (fun x => rResidL (U.ops (par x)) (n x) (elt x) (t x) (c x) (f x) (L x) (dD x)) encIn U.eL := by
  have hw0 : ∀ x, U.w (par x) ≤ sz x := fun x => by have := hw x; nlinarith
  have hc0 : ∀ x, 4 * c x ≤ sz x := fun x => by have := hw x; have := U.w_pos (par x); nlinarith
  have hrange := PL.range' (PL.natMul' (PL.const 4) hc)
    (fun x => by have := hw x; (try dsimp only); omega)
  have hin := residCoord_pl hpar hn hc ht hf hL hdD helt hev htv hw0
  refine (PL.mapWith (par := fun x => x)
    (f := fun q : γ × ℕ => (U.ops (par q.1)).sub ((L q.1).getD q.2 (U.ops (par q.1)).zero)
        (rSum (U.ops (par q.1)) ((dD q.1).map (fun e => rMomN (U.ops (par q.1)) (c q.1)
          (rTripL (U.ops (par q.1)) (n q.1) (elt q.1) (t q.1) (f q.1) e) q.2))))
    hin PL.id hrange ⟨2, fun x a ha => ?_⟩ ⟨3, fun x => ?_⟩).congr fun x => rfl
  · have := List.mem_range.1 ha
    have := hc0 x
    (try dsimp only); omega
  · have hv : ∀ e ∈ (List.range (4 * c x)).map (fun j => (U.ops (par x)).sub
        ((L x).getD j (U.ops (par x)).zero) (rSum (U.ops (par x)) ((dD x).map (fun e =>
          rMomN (U.ops (par x)) (c x) (rTripL (U.ops (par x)) (n x) (elt x) (t x) (f x) e) j)))),
        (U.encR e).length ≤ U.w (par x) := by
      intro e he
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 he
      exact U.len_valid _ _ ((U.closed _).sub _ _
        (getD_valid (U.closed _) _ (hLv x) _ _ (U.closed _).zero)
        (rSum_valid (U.closed _) _ fun b hb => by
          obtain ⟨e, -, rfl⟩ := List.mem_map.1 hb
          exact rMomN_valid (U.closed _) _ _
            (rTripL_valid (U.closed _) _ _ (hev x) _ (htv x) _ _) _))
    have h1 := length_encList_le U.encR _ hv
    rw [List.length_map, List.length_range] at h1
    have h2 := hw x
    have h3 := U.w_pos (par x)
    dsimp only
    nlinarith
end Resid
end HypRecov.IMPL.CACHE

end
section
set_option linter.dupNamespace false
set_option linter.unusedSectionVars false
namespace HypRecov.IMPL.CACHE
open Turing.MultiTapeTM HypRecov.LS HypRecov.IMPL HypRecov.IMPL.ALG HypRecov.CACHE UFam
abbrev eAR (U : UFam) : (ℕ × ℕ) × ℕ × List (U.R × U.R × U.R) ↪ List Bool := eRec (encList (eT3 U))
abbrev eCR (U : UFam) : (ℕ × ℕ) × ℕ × List U.R ↪ List Bool := eRec U.eL
theorem rLinkF_eq {R : Type} (O : FOps R) (n c D' nb : ℕ) (g : R) (elt : ℕ → R) (t : List R)
    (A : List ((ℕ × ℕ) × ℕ × List (R × R × R))) (Cp : List ((ℕ × ℕ) × ℕ × List R))
    (D : List (List ℕ)) (u v : ℕ) :
    rLinkF O n c D' nb g elt t A Cp D u v =
      if (lookN A (npair u v)).isSome then
        ((lookN A (npair u v)).getD default).2.2.filter
          (fun x => !((dPair D u v).any (fun e => O.eqb (rTagL O t e) x.1)))
      else if (lookN Cp (npair u v)).isSome then
        (rDecodeLink O D' nb g (((lookN Cp (npair u v)).getD default).2.1 - (dPair D u v).length) c
          (rResidL O n elt t c (npair u v) ((lookN Cp (npair u v)).getD default).2.2
            (dPair D u v))).getD []
      else [] := by
  unfold rLinkF lookN
  cases A.find? (fun a => a.1 == npair u v) <;> cases Cp.find? (fun a => a.1 == npair u v) <;> rfl
theorem length_rResidL {R : Type} (O : FOps R) (n : ℕ) (elt : ℕ → R) (t : List R) (c : ℕ)
    (f : ℕ × ℕ) (L : List R) (dD : List (List ℕ)) : (rResidL O n elt t c f L dD).length = 4 * c := by
  simp [rResidL]
section Cert
variable {γ : Type} {sz : γ → ℕ} {encIn : γ ↪ List Bool} {U : UFam} {par : γ → U.Par}
theorem rLinkF_pl (htr : TrHyp U) {n c D' nb u v : γ → ℕ} {g : γ → U.R} {elt : γ → ℕ → U.R}
    {t : γ → List U.R} {A : γ → List ((ℕ × ℕ) × ℕ × List (U.R × U.R × U.R))}
    {Cp : γ → List ((ℕ × ℕ) × ℕ × List U.R)} {D : γ → List (List ℕ)}
    (hpar : PL sz par encIn U.encPar) (hn : PL sz n encIn Turing.MultiTapeTM.encNat) (hc : PL sz c encIn Turing.MultiTapeTM.encNat)
    (hD' : PL sz D' encIn Turing.MultiTapeTM.encNat) (hnb : PL sz nb encIn Turing.MultiTapeTM.encNat) (hg : PL sz g encIn U.encR)
    (helt : PL (fun q : γ × ℕ => sz q.1) (fun q => elt q.1 q.2) (encPair encIn Turing.MultiTapeTM.encNat) U.encR)
    (ht : PL sz t encIn U.eL) (hA : PL sz A encIn (encList (eAR U)))
    (hC : PL sz Cp encIn (encList (eCR U))) (hD : PL sz D encIn eDL)
    (hu : PL sz u encIn Turing.MultiTapeTM.encNat) (hv : PL sz v encIn Turing.MultiTapeTM.encNat)
    (hev : ∀ x i, U.valid (par x) (elt x i)) (htv : ∀ x, ∀ a ∈ t x, U.valid (par x) a)
    (hCv : ∀ x, ∀ cr ∈ Cp x, ∀ a ∈ cr.2.2, U.valid (par x) a)
    (hw : ∀ x, U.w (par x) * (12 * c x + 13) + D' x + nb x +
      (4 * c x + 3) * ((4 * c x + 3).bits.length + 1) ≤ sz x) :
    PL sz (fun x => rLinkF (U.ops (par x)) (n x) (c x) (D' x) (nb x) (g x) (elt x) (t x) (A x) (Cp x)
      (D x) (u x) (v x)) encIn (encList (eT3 U)) := by
  have hw0 : ∀ x, U.w (par x) ≤ sz x := fun x => by have := hw x; nlinarith
  have hf := npair_pl hu hv
  have hla := lookN_pl hA hf
  have hlc := lookN_pl hC hf
  have hdP := dPair_pl hD hu hv
  have hlst : PL sz (fun x => ((lookN (A x) (npair (u x) (v x))).getD default).2.2) encIn
      (encList (eT3 U)) := PL.snd' (PL.snd' (PL.getD' default hla))
  have htest : PL (fun q : γ × (U.R × U.R × U.R) => sz q.1)
      (fun q => !((dPair (D q.1) (u q.1) (v q.1)).any (fun e =>
        (U.ops (par q.1)).eqb (rTagL (U.ops (par q.1)) (t q.1) e) q.2.1)))
      (encPair encIn (eT3 U)) encBool := by
    have hin : PL (fun q : (γ × (U.R × U.R × U.R)) × List ℕ => sz q.1.1)
        (fun q => (U.ops (par q.1.1)).eqb (rTagL (U.ops (par q.1.1)) (t q.1.1) q.2) q.1.2.1)
        (encPair (encPair encIn (eT3 U)) (encList Turing.MultiTapeTM.encNat)) encBool := by
      have hp : PL (fun q : (γ × (U.R × U.R × U.R)) × List ℕ => sz q.1.1) (fun q => par q.1.1)
          (encPair (encPair encIn (eT3 U)) (encList Turing.MultiTapeTM.encNat)) U.encPar := pull (PL.fst' pl1) hpar
      exact UFam.eqbC hp (rTagL_pl hp (pull (PL.fst' pl1) ht) pl2 (fun q => htv q.1.1)
        (fun q => hw0 q.1.1)) (PL.fst' (PL.snd' pl1)) (fun q => hw0 q.1.1)
    exact PL.not' (PL.anyW (list := fun q : γ × (U.R × U.R × U.R) => dPair (D q.1) (u q.1) (v q.1))
      (t := fun q e => (U.ops (par q.1)).eqb (rTagL (U.ops (par q.1)) (t q.1) e) q.2.1)
      (pull pl1 hdP) hin)
  have hlow := PL.filterW (t := fun x xt => !((dPair (D x) (u x) (v x)).any (fun e =>
    (U.ops (par x)).eqb (rTagL (U.ops (par x)) (t x) e) xt.1))) hlst htest
  have hrec := PL.getD' default hlc
  have hcnt : PL sz (fun x => ((lookN (Cp x) (npair (u x) (v x))).getD default).2.1 -
      (dPair (D x) (u x) (v x)).length) encIn Turing.MultiTapeTM.encNat :=
    PL.natSub' (PL.fst' (PL.snd' hrec)) (PL.length' hdP)
  have hLv : ∀ x, ∀ a ∈ ((lookN (Cp x) (npair (u x) (v x))).getD default).2.2, U.valid (par x) a := by
    intro x a ha
    cases h : lookN (Cp x) (npair (u x) (v x)) with
    | none => rw [h] at ha; simp at ha; cases ha
    | some cr =>
      rw [h] at ha
      exact hCv x cr (List.mem_of_find?_eq_some h) a ha
  have hres := rResidL_pl hpar hn hc ht hf (PL.snd' (PL.snd' hrec)) hdP helt hev htv hLv fun x => by
    have h1 := bits_len_mono (show 4 * c x ≤ 4 * c x + 3 by omega)
    have h2 : (4 * c x + 1) * ((4 * c x).bits.length + 1) ≤
        (4 * c x + 3) * ((4 * c x + 3).bits.length + 1) := Nat.mul_le_mul (by omega) (by omega)
    have h3 : U.w (par x) * (4 * c x + 1) ≤ U.w (par x) * (12 * c x + 13) :=
      Nat.mul_le_mul_left _ (by omega)
    have := hw x
    omega
  have hdec := rDecodeLink_pl htr hpar hD' hnb hg hcnt hc hres fun x => by
    rw [length_rResidL]
    have h1 := bits_len_mono (show 2 * c x + 3 ≤ 4 * c x + 3 by omega)
    have h2 : (2 * c x + 3) * ((2 * c x + 3).bits.length + 1) ≤
        (4 * c x + 3) * ((4 * c x + 3).bits.length + 1) := Nat.mul_le_mul (by omega) (by omega)
    have h3 : U.w (par x) * (4 * c x + 8 * c x + 12) ≤ U.w (par x) * (12 * c x + 13) :=
      Nat.mul_le_mul_left _ (by omega)
    have := hw x
    omega
  exact (PL.ite (PL.isSome' hla) hlow (PL.ite (PL.isSome' hlc) (PL.getD' [] hdec) (PL.const []))).congr
    fun x => (rLinkF_eq _ _ _ _ _ _ _ _ _ _ _ _ _).symm
end Cert
end HypRecov.IMPL.CACHE

end
section
set_option linter.dupNamespace false
set_option linter.unusedSectionVars false
namespace HypRecov.IMPL.CACHE
open Turing.MultiTapeTM HypRecov.LS HypRecov.IMPL HypRecov.IMPL.ALG HypRecov.CACHE HypRecov.GF UFam
section Sum
variable {γ : Type} {sz : γ → ℕ} {encIn : γ ↪ List Bool} {U : UFam} {par : γ → U.Par}
theorem rSum_pl {l : γ → List U.R} (hpar : PL sz par encIn U.encPar) (hl : PL sz l encIn U.eL)
    (hv : ∀ x, ∀ a ∈ l x, U.valid (par x) a) (hw : ∀ x, U.w (par x) ≤ sz x) :
    PL sz (fun x => rSum (U.ops (par x)) (l x)) encIn U.encR :=
  (sumMapW (f := fun _ a => a) hpar hl pl2 hv hw).congr fun x => by rw [List.map_id']
end Sum
section GF
variable {γ : Type} {sz : γ → ℕ} {encIn : γ ↪ List Bool} {l : γ → ℕ}
theorem eltN_valid (l i : ℕ) : gfValid l (eltN l i) := length_gfOfNat l _
theorem gRootN_valid (l : ℕ) : gfValid l (gRootN l) := length_gfMulX (length_gfOne l)
theorem eltN_pl (hl : PL sz l encIn Turing.MultiTapeTM.encNat) (hw : ∀ x, wG (l x) ≤ sz x) :
    PL (fun q : γ × ℕ => sz q.1) (fun q => eltN (l q.1) q.2) (encPair encIn Turing.MultiTapeTM.encNat) eB :=
  (gfOfNat_pl.comp_le ((pull pl1 hl).prod (PL.natAdd' pl2 (PL.const 1))) fun q => hw q.1).congr
    fun _ => rfl
theorem gRootN_pl (hl : PL sz l encIn Turing.MultiTapeTM.encNat) (hw : ∀ x, wG (l x) ≤ sz x) :
    PL sz (fun x => gRootN (l x)) encIn eB :=
  (gfMulX_pl.comp_le (hl.prod (gfOne_pl.comp_le hl hw)) hw).congr fun _ => rfl
theorem dN_pl (hl : PL sz l encIn Turing.MultiTapeTM.encNat) (hw : ∀ x, wG (l x) ≤ sz x) :
    PL sz (fun x => d (l x)) encIn Turing.MultiTapeTM.encNat :=
  PL.ls (g := fun x => d (l x)) LS.natOfUnary (PL.dU.comp_le hl hw)
theorem rLinkF_gf (htr : TrHyp gfFam) {n c u v : γ → ℕ} {t : γ → List (List Bool)}
    {A : γ → List ((ℕ × ℕ) × ℕ × List (List Bool × List Bool × List Bool))}
    {Cp : γ → List ((ℕ × ℕ) × ℕ × List (List Bool))} {D : γ → List (List ℕ)}
    (hl : PL sz l encIn Turing.MultiTapeTM.encNat) (hn : PL sz n encIn Turing.MultiTapeTM.encNat) (hc : PL sz c encIn Turing.MultiTapeTM.encNat)
    (ht : PL sz t encIn (encList eB)) (hA : PL sz A encIn (encList (eAR gfFam)))
    (hC : PL sz Cp encIn (encList (eCR gfFam))) (hD : PL sz D encIn eDL)
    (hu : PL sz u encIn Turing.MultiTapeTM.encNat) (hv : PL sz v encIn Turing.MultiTapeTM.encNat)
    (htv : ∀ x, ∀ a ∈ t x, a.length = d (l x))
    (hCv : ∀ x, ∀ cr ∈ Cp x, ∀ a ∈ cr.2.2, a.length = d (l x))
    (hw : ∀ x, wG (l x) * (12 * c x + 13) + 2 * d (l x) +
      (4 * c x + 3) * ((4 * c x + 3).bits.length + 1) ≤ sz x) :
    PL sz (fun x => rLinkF (gfOps (l x)) (n x) (c x) (d (l x)) (d (l x)) (gRootN (l x)) (eltN (l x))
      (t x) (A x) (Cp x) (D x) (u x) (v x)) encIn (encList (eT3 gfFam)) := by
  have hw0 : ∀ x, wG (l x) ≤ sz x := fun x => by have := hw x; nlinarith
  exact rLinkF_pl (U := gfFam) (par := l) htr hl hn hc (dN_pl hl hw0) (dN_pl hl hw0)
    (gRootN_pl hl hw0) (eltN_pl hl hw0) ht hA hC hD hu hv (fun x i => eltN_valid _ _) htv hCv
    (fun x => by have := hw x; show wG (l x) * _ + d (l x) + d (l x) + _ ≤ _; omega)
end GF
end HypRecov.IMPL.CACHE

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.CACHE
open Turing.MultiTapeTM HypRecov.LS HypRecov.IMPL HypRecov.IMPL.ALG HypRecov.GF UFam
theorem trHyp (U : UFam) : TrHyp U :=
  SYN.rRootsTrG_pl (PL.fst' PL.id) (PL.fst' (PL.snd' PL.id)) (PL.fst' (PL.snd' (PL.snd' PL.id)))
    (PL.fst' (PL.snd' (PL.snd' (PL.snd' PL.id)))) (PL.snd' (PL.snd' (PL.snd' (PL.snd' PL.id))))
    fun _ => le_rfl
end HypRecov.IMPL.CACHE

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.CACHE
open HypRecov HypRecov.CACHE HypRecov.GF HypRecov.IMPL
section Valid
variable {R : Type} {O : FOps R} {P : R → Prop} (hc : O.Closed P)
include hc
theorem rDecodeLink_valid (D nb : ℕ) (g : R) (w c : ℕ) (L : List R) (l : List (R × R × R))
    (h : rDecodeLink O D nb g w c L = some l) : ∀ x ∈ l, P x.1 ∧ P x.2.1 ∧ P x.2.2 := by
  unfold rDecodeLink at h
  split at h
  · cases h
  · rename_i τs hτ
    split_ifs at h
    cases h
    intro x hx
    have hτv := rPsd_valid hc D nb g w _ _ hτ
    refine ⟨hτv _ (List.of_mem_zip hx).1, ?_, ?_⟩
    · have := (List.of_mem_zip (List.of_mem_zip hx).2).1
      unfold rCf at this
      obtain ⟨y, -, hy⟩ := List.mem_map.1 this
      rw [← hy]; exact SYN.rPadeCoef_valid hc _ _ _ _
    · have := (List.of_mem_zip (List.of_mem_zip hx).2).2
      unfold rCf at this
      obtain ⟨y, -, hy⟩ := List.mem_map.1 this
      rw [← hy]; exact SYN.rPadeCoef_valid hc _ _ _ _
theorem rLinkF_valid (n c D' nb : ℕ) (g : R) (elt : ℕ → R) (t : List R)
    (A : List ((ℕ × ℕ) × ℕ × List (R × R × R))) (Cp : List ((ℕ × ℕ) × ℕ × List R))
    (hA : ∀ a ∈ A, ∀ x ∈ a.2.2, P x.1 ∧ P x.2.1 ∧ P x.2.2) (D : List (List ℕ)) (u v : ℕ) :
    ∀ x ∈ rLinkF O n c D' nb g elt t A Cp D u v, P x.1 ∧ P x.2.1 ∧ P x.2.2 := by
  intro x hx
  unfold rLinkF at hx
  split at hx
  · rename_i a ha
    exact hA a (List.mem_of_find?_eq_some ha) x (List.mem_filter.1 hx).1
  · split at hx
    · rename_i cr _
      cases hd : rDecodeLink O D' nb g (cr.2.1 - (dPair D u v).length) c
          (rResidL O n elt t c (npair u v) cr.2.2 (dPair D u v)) with
      | none => rw [hd] at hx; simp at hx
      | some l => rw [hd] at hx; exact rDecodeLink_valid hc _ _ _ _ _ _ l hd x hx
    · simp at hx
end Valid
section Fix
variable (n k : ℕ) (cd : CDT)
theorem fixV_cases : fixV n k cd = cd ∧ cd.1 = lvF n k ∧ cd.2.1 = Mpow k - 1 ∧
      VCD (lvF n k, cd.2) = true ∨
    fixV n k cd = (lvF n k, Mpow k - 1, [], [], [], []) := by
  unfold fixV
  split_ifs with h
  · left
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨rfl, h.1.1, h.1.2, h.2⟩
  · right; rfl
theorem fixV_fst : (fixV n k cd).1 = lvF n k := by
  rcases fixV_cases n k cd with ⟨h, h1, -⟩ | h <;> rw [h]
  exact h1
theorem fixV_c : (fixV n k cd).2.1 = Mpow k - 1 := by
  rcases fixV_cases n k cd with ⟨h, -, h1, -⟩ | h <;> rw [h]
  exact h1
theorem fixV_valid :
    (∀ a ∈ (fixV n k cd).2.2.2.2.2, a.length = d (lvF n k)) ∧
    (∀ cr ∈ (fixV n k cd).2.2.2.2.1, ∀ a ∈ cr.2.2, a.length = d (lvF n k)) ∧
    (∀ a ∈ (fixV n k cd).2.2.2.1, ∀ x ∈ a.2.2, x.1.length = d (lvF n k) ∧
      x.2.1.length = d (lvF n k) ∧ x.2.2.length = d (lvF n k)) := by
  rcases fixV_cases n k cd with ⟨h, -, -, hv⟩ | h <;> rw [h]
  · unfold VCD at hv
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hv
    exact ⟨hv.1.1, hv.1.2, fun a ha x hx => ⟨(hv.2 a ha x hx).1.1, (hv.2 a ha x hx).1.2,
      (hv.2 a ha x hx).2⟩⟩
  · simp
end Fix
end HypRecov.IMPL.CACHE

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.CACHE
open HypRecov HypRecov.CACHE HypRecov.GF HypRecov.IMPL
def nAR (l : ℕ) (a : ARecN) : ARecN := (a.1, a.2.1, a.2.2.map (nT (gfOps l)))
def stageDecV (n r k p : ℕ) (ρ : List Bool) (vals : List ℕ) (s : ℕ) (A : List ARecN) :
    List ARecN × List CRecN :=
  stageDecN n r k p ρ vals s (A.map (nAR (lvF n k)))
def runPreV (n r k p : ℕ) (ρ : List Bool) (vals : List ℕ) : List ARecN × List CRecN :=
  (List.range (nSt k)).foldl (fun AC s =>
    ((AC.1 ++ (stageDecV n r k p ρ vals s AC.1).1), (stageDecV n r k p ρ vals s AC.1).2)) ([], [])
def cdecV (a : ℕ × ℕ × ℕ × List Bool × List ℕ) : Option CDT :=
  let n := a.1; let r := a.2.1; let k := a.2.2.1; let ρ := a.2.2.2.1; let vals := a.2.2.2.2
  let p := primeN n r k ρ
  let AC := runPreV n r k p ρ vals
  let P0 := finalP0N n r k p ρ vals AC.1 AC.2
  some (lvF n k, Mpow k - 1, P0, crossN P0 AC.1, crossN P0 AC.2, tagsN n r k ρ)
def AVal (l : ℕ) (A : List ARecN) : Prop := ∀ a ∈ A, ∀ x ∈ a.2.2, TV (gfValid l) x
theorem nAR_of_val {l : ℕ} {a : ARecN} (h : ∀ x ∈ a.2.2, TV (gfValid l) x) : nAR l a = a := by
  have : a.2.2.map (nT (gfOps l)) = a.2.2 := by
    conv_rhs => rw [← List.map_id a.2.2]
    exact List.map_congr_left fun x hx => nT_id (gfOps_closed l) x (h x hx)
  unfold nAR; rw [this]
theorem nAR_map_of_val {l : ℕ} {A : List ARecN} (h : AVal l A) : A.map (nAR l) = A := by
  conv_rhs => rw [← List.map_id A]
  exact List.map_congr_left fun a ha => nAR_of_val (h a ha)
theorem stageSplitN_val (l c : ℕ) (C : List (RecN (List Bool))) : AVal l (stageSplitN l c C).1 := by
  intro a ha x hx
  obtain ⟨e, -, he⟩ := List.mem_filterMap.1 ha
  by_cases hc : 1 ≤ e.2.1 ∧ e.2.1 ≤ c
  · rw [if_pos hc] at he
    obtain ⟨R, hR, rfl⟩ := Option.map_eq_some_iff.1 he
    exact rDecodeLink_valid (gfOps_closed l) _ _ _ _ _ _ R hR x hx
  · rw [if_neg hc] at he; cases he
theorem stageDecN_val (n r k p : ℕ) (ρ : List Bool) (vals : List ℕ) (s : ℕ) (A : List ARecN) :
    AVal (lvF n k) (stageDecN n r k p ρ vals s A).1 :=
  stageSplitN_val _ _ _
theorem stageDecV_eq {n r k p : ℕ} {ρ : List Bool} {vals : List ℕ} {s : ℕ} {A : List ARecN}
    (h : AVal (lvF n k) A) : stageDecV n r k p ρ vals s A = stageDecN n r k p ρ vals s A := by
  unfold stageDecV; rw [nAR_map_of_val h]
def stepN (n r k p : ℕ) (ρ : List Bool) (vals : List ℕ) (AC : List ARecN × List CRecN) (s : ℕ) :
    List ARecN × List CRecN :=
  ((AC.1 ++ (stageDecN n r k p ρ vals s AC.1).1), (stageDecN n r k p ρ vals s AC.1).2)
def stepV (n r k p : ℕ) (ρ : List Bool) (vals : List ℕ) (AC : List ARecN × List CRecN) (s : ℕ) :
    List ARecN × List CRecN :=
  ((AC.1 ++ (stageDecV n r k p ρ vals s AC.1).1), (stageDecV n r k p ρ vals s AC.1).2)
theorem fold_stepV (n r k p : ℕ) (ρ : List Bool) (vals : List ℕ) :
    ∀ (L : List ℕ) (AC : List ARecN × List CRecN), AVal (lvF n k) AC.1 →
      L.foldl (stepV n r k p ρ vals) AC = L.foldl (stepN n r k p ρ vals) AC := by
  intro L
  induction L with
  | nil => intro _ _; rw [List.foldl_nil, List.foldl_nil]
  | cons s L ih =>
    intro AC hAC
    have e : stepV n r k p ρ vals AC s = stepN n r k p ρ vals AC s := by
      unfold stepV stepN; rw [stageDecV_eq hAC]
    rw [List.foldl_cons, List.foldl_cons, e]
    apply ih
    intro a ha
    rcases List.mem_append.1 ha with h | h
    · exact hAC a h
    · exact stageDecN_val n r k p ρ vals s AC.1 a h
theorem runPreV_eq (n r k p : ℕ) (ρ : List Bool) (vals : List ℕ) :
    runPreV n r k p ρ vals = runPreN n r k p ρ vals :=
  fold_stepV n r k p ρ vals (List.range (nSt k)) ([], []) (by intro a ha; simp at ha)
theorem cdecV_eq (a : ℕ × ℕ × ℕ × List Bool × List ℕ) : cdecV a = cdecN a := by
  unfold cdecV cdecN; simp only [runPreV_eq]
end HypRecov.IMPL.CACHE

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.ALG
open Turing.MultiTapeTM HypRecov.LS HypRecov.IMPL HypRecov.ALG
variable {Y : Type} {sz : Y → ℕ} {encY : Y ↪ List Bool}
structure RRCert (U : UFam) (rr : U.Par → ℕ → List (U.R × U.R) → Option (List U.R)) : Prop where
  pl : PL (fun q : U.Par × ℕ × List (U.R × U.R) => U.w q.1 * ((q.2.1 + 1) * (q.2.1 + 1)))
    (fun q => rr q.1 q.2.1 q.2.2) (encPair U.encPar (encPair Turing.MultiTapeTM.encNat (encList (eP2 U)))) (encOption U.eL)
  len : ∀ p u pts Q, rr p u pts = some Q → Q.length ≤ u + 1
theorem rCauchy_valid {R : Type} {O : FOps R} {P : R → Prop} (hc : O.Closed P) (c : CRd R)
    (hp : ∀ w, P (c.pole w)) {a : R} (ha : P a) (S : List ℕ) : P (rCauchy O c a S) :=
  foldl_inv P _ S _ hc.zero fun _ w _ hs => hc.add _ _ hs (hc.inv _ (hc.sub _ _ ha (hp w)))
def rReconM {R : Type} (O : FOps R) (rr : ℕ → List (R × R) → Option (List R)) (C : CRd R) (r : ℕ)
    (Pτ Uτ : List ℕ) (pts : List (R × R)) : Option (List ℕ) :=
  if Uτ.length - r ≤ r - Pτ.length then
    if (rr (min (Uτ.length - r) r) (rPtsU O C Uτ pts)).isSome then
      some (Uτ.filter (fun w =>
        !(O.eqb (rEval O ((rr (min (Uτ.length - r) r) (rPtsU O C Uτ pts)).getD []) (C.pole w)) O.zero)))
    else none
  else
    if (rr (r - Pτ.length) (rPtsP O C Pτ pts)).isSome then
      some (Uτ.filter (fun w => Pτ.contains w ||
        O.eqb (rEval O ((rr (r - Pτ.length) (rPtsP O C Pτ pts)).getD []) (C.pole w)) O.zero))
    else none
theorem rReconM_eq {R : Type} (O : FOps R) (rr : ℕ → List (R × R) → Option (List R)) (C : CRd R)
    (r : ℕ) (Pτ Uτ : List ℕ) (pts : List (R × R)) :
    rReconM O rr C r Pτ Uτ pts = rRecon O rr C r Pτ Uτ pts := by
  unfold rReconM rRecon
  by_cases h : Uτ.length - r ≤ r - Pτ.length
  · rw [if_pos h, if_pos h, min_eq_left (h.trans (Nat.sub_le _ _))]
  · rw [if_neg h, if_neg h]
theorem spansB_eq (P e : List ℕ) : spansB P e = spansL P e := by
  unfold spansB spansL
  simp only [bne_eq_not_decide, decide_not]
theorem rCarTake_len {R : Type} (O : FOps R) (c : CRd R) (n k : ℕ) (Dl : List (List ℕ)) (t : R)
    (m : ℕ) : (rCarTake O c n k Dl t m).length ≤ m := by
  unfold rCarTake
  exact foldl_inv (fun acc : List (ℕ × ℕ) => acc.length ≤ m) _ _ [] (by simp)
    (fun acc u _ hacc => by
      obtain ⟨t', ht, -, -, h6⟩ := carRow_inv O c k Dl t m n u acc (List.range n)
        (fun v hv => by simpa using hv)
      unfold rCarRow; rw [ht]; omega)
section F
variable {U : UFam} {par : Y → U.Par} {C : Y → CRd U.R}
  {rr : U.Par → ℕ → List (U.R × U.R) → Option (List U.R)}
theorem len_pts_le' {p : U.Par} {l : List (U.R × U.R)} (hv : ∀ x ∈ l, U.valid p x.1 ∧ U.valid p x.2)
    {s : ℕ} (hl : l.length * U.w p ≤ s) : (encList (eP2 U) l).length ≤ 9 * s := by
  have h1 := len_pts_le hv
  have h2 := U.w_pos p
  have h3 : l.length * (6 * U.w p + 3) ≤ 9 * (l.length * U.w p) := by nlinarith
  omega
theorem PL.rPtsUW (hC : CCert U sz encY par C) {Uτ : Y → List ℕ} {pts : Y → List (U.R × U.R)}
    (hU : PL sz Uτ encY eNL) (hpts : PL sz pts encY (encList (eP2 U)))
    (hv : ∀ y, ∀ p ∈ pts y, U.valid (par y) p.1 ∧ U.valid (par y) p.2)
    (hlen : ∀ y, (pts y).length * U.w (par y) ≤ sz y) :
    PL sz (fun y => rPtsU (U.ops (par y)) (C y) (Uτ y) (pts y)) encY (encList (eP2 U)) := by
  have h1 := hC.comp (Y' := Y × (U.R × U.R)) (encY' := encPair encY (eP2 U)) (fun q => q.1) pl1
  have hc : PL (fun q : Y × (U.R × U.R) => sz q.1)
      (fun q => rCauchy (U.ops (par q.1)) (C q.1) ((U.ops (par q.1)).norm q.2.1) (Uτ q.1))
      (encPair encY (eP2 U)) U.encR :=
    PL.rCauchyNW h1 (a := fun q => q.2.1) (S := fun q => Uτ q.1) (PL.fst' pl2) (pull pl1 hU)
  have hf : PL (fun q : Y × (U.R × U.R) => sz q.1)
      (fun q => (q.2.1, (U.ops (par q.1)).sub
        (rCauchy (U.ops (par q.1)) (C q.1) ((U.ops (par q.1)).norm q.2.1) (Uτ q.1)) q.2.2))
      (encPair encY (eP2 U)) (eP2 U) :=
    (PL.fst' pl2).prod (UFam.subC h1.hpar hc (PL.snd' pl2) (fun q => hC.hw q.1))
  have hout : ∃ c, ∀ y, (encList (eP2 U) ((pts y).map (fun p => (p.1, (U.ops (par y)).sub
      (rCauchy (U.ops (par y)) (C y) ((U.ops (par y)).norm p.1) (Uτ y)) p.2)))).length ≤
      c * (sz y + (encY y).length + 1) := ⟨9, fun y => by
    have := len_pts_le' (p := par y) (s := sz y) (l := (pts y).map (fun p => (p.1, (U.ops (par y)).sub
      (rCauchy (U.ops (par y)) (C y) ((U.ops (par y)).norm p.1) (Uτ y)) p.2))) (fun x hx => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
      exact ⟨(hv y p hp).1, (U.closed _).sub _ _ (rCauchy_valid (U.closed _) _ (hC.vpole y)
        ((U.closed _).norm _) _) (hv y p hp).2⟩) (by rw [List.length_map]; exact hlen y)
    omega⟩
  refine (PL.mapW (f := fun y p => (p.1, (U.ops (par y)).sub
      (rCauchy (U.ops (par y)) (C y) ((U.ops (par y)).norm p.1) (Uτ y)) p.2)) hpts hf hout).congr
    fun y => ?_
  unfold rPtsU
  exact List.map_congr_left fun p hp => by rw [(U.closed _).norm_id _ (hv y p hp).1]
theorem PL.rPtsPW (hC : CCert U sz encY par C) {Pτ : Y → List ℕ} {pts : Y → List (U.R × U.R)}
    (hP : PL sz Pτ encY eNL) (hpts : PL sz pts encY (encList (eP2 U)))
    (hv : ∀ y, ∀ p ∈ pts y, U.valid (par y) p.1 ∧ U.valid (par y) p.2)
    (hlen : ∀ y, (pts y).length * U.w (par y) ≤ sz y) :
    PL sz (fun y => rPtsP (U.ops (par y)) (C y) (Pτ y) (pts y)) encY (encList (eP2 U)) := by
  have h1 := hC.comp (Y' := Y × (U.R × U.R)) (encY' := encPair encY (eP2 U)) (fun q => q.1) pl1
  have hc : PL (fun q : Y × (U.R × U.R) => sz q.1)
      (fun q => rCauchy (U.ops (par q.1)) (C q.1) ((U.ops (par q.1)).norm q.2.1) (Pτ q.1))
      (encPair encY (eP2 U)) U.encR :=
    PL.rCauchyNW h1 (a := fun q => q.2.1) (S := fun q => Pτ q.1) (PL.fst' pl2) (pull pl1 hP)
  have hf : PL (fun q : Y × (U.R × U.R) => sz q.1)
      (fun q => (q.2.1, (U.ops (par q.1)).sub q.2.2
        (rCauchy (U.ops (par q.1)) (C q.1) ((U.ops (par q.1)).norm q.2.1) (Pτ q.1))))
      (encPair encY (eP2 U)) (eP2 U) :=
    (PL.fst' pl2).prod (UFam.subC h1.hpar (PL.snd' pl2) hc (fun q => hC.hw q.1))
  have hout : ∃ c, ∀ y, (encList (eP2 U) ((pts y).map (fun p => (p.1, (U.ops (par y)).sub p.2
      (rCauchy (U.ops (par y)) (C y) ((U.ops (par y)).norm p.1) (Pτ y)))))).length ≤
      c * (sz y + (encY y).length + 1) := ⟨9, fun y => by
    have := len_pts_le' (p := par y) (s := sz y) (l := (pts y).map (fun p => (p.1, (U.ops (par y)).sub p.2
      (rCauchy (U.ops (par y)) (C y) ((U.ops (par y)).norm p.1) (Pτ y))))) (fun x hx => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
      exact ⟨(hv y p hp).1, (U.closed _).sub _ _ (hv y p hp).2 (rCauchy_valid (U.closed _) _
        (hC.vpole y) ((U.closed _).norm _) _)⟩) (by rw [List.length_map]; exact hlen y)
    omega⟩
  refine (PL.mapW (f := fun y p => (p.1, (U.ops (par y)).sub p.2
      (rCauchy (U.ops (par y)) (C y) ((U.ops (par y)).norm p.1) (Pτ y)))) hpts hf hout).congr
    fun y => ?_
  unfold rPtsP
  exact List.map_congr_left fun p hp => by rw [(U.closed _).norm_id _ (hv y p hp).1]
theorem PL.rrCallW (hC : CCert U sz encY par C) (hrr : RRCert U rr) {u : Y → ℕ}
    {pts : Y → List (U.R × U.R)} (hu : PL sz u encY Turing.MultiTapeTM.encNat) (hpts : PL sz pts encY (encList (eP2 U)))
    (hΦ : ∀ y, U.w (par y) * ((u y + 2) * (u y + 2)) ≤ sz y) :
    PL sz (fun y => rr (par y) (u y) (pts y)) encY (encOption U.eL) :=
  PL.comp_le (sz' := fun q : U.Par × ℕ × List (U.R × U.R) => U.w q.1 * ((q.2.1 + 1) * (q.2.1 + 1)))
    (f := fun q => rr q.1 q.2.1 q.2.2) hrr.pl (g := fun y => (par y, u y, pts y))
    (hC.hpar.prod (hu.prod hpts))
    (fun y => le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul (by dsimp only; omega)
      (by dsimp only; omega))) (hΦ y))
theorem RRCert.getD_len (hrr : RRCert U rr) (p : U.Par) (u : ℕ) (pts : List (U.R × U.R)) :
    ((rr p u pts).getD []).length ≤ u + 1 := by
  rcases h : rr p u pts with _ | Q
  · simp
  · exact hrr.len _ _ _ _ h
theorem PL.zeroAtW (hC : CCert U sz encY par C) (hrr : RRCert U rr) {u : Y → ℕ}
    {pts : Y → List (U.R × U.R)} (hu : PL sz u encY Turing.MultiTapeTM.encNat) (hpts : PL sz pts encY (encList (eP2 U)))
    (hΦ : ∀ y, U.w (par y) * ((u y + 2) * (u y + 2)) ≤ sz y) :
    PL (fun q : Y × ℕ => sz q.1) (fun q => (U.ops (par q.1)).eqb (rEval (U.ops (par q.1))
      ((rr (par q.1) (u q.1) (pts q.1)).getD []) ((C q.1).pole q.2)) (U.ops (par q.1)).zero)
      (encPair encY Turing.MultiTapeTM.encNat) encBool := by
  have hQ : PL sz (fun y => (rr (par y) (u y) (pts y)).getD []) encY U.eL :=
    PL.getD' [] (PL.rrCallW hC hrr hu hpts hΦ)
  have hp1 : PL (fun q : Y × ℕ => sz q.1) (fun q => par q.1) (encPair encY Turing.MultiTapeTM.encNat) U.encPar :=
    pull pl1 hC.hpar
  have hw1 : ∀ q : Y × ℕ, U.w (par q.1) ≤ sz q.1 := fun q => hC.hw q.1
  have hev := rEval_pl (par := fun q : Y × ℕ => par q.1) hp1 (pull pl1 hQ) hC.pole (fun q => by
    have h1 := hrr.getD_len (par q.1) (u q.1) (pts q.1)
    have h2 := hΦ q.1
    have h3 : U.w (par q.1) * (((rr (par q.1) (u q.1) (pts q.1)).getD []).length + 1) ≤
        U.w (par q.1) * ((u q.1 + 2) * (u q.1 + 2)) := Nat.mul_le_mul_left _ (by nlinarith)
    exact h3.trans h2)
  exact UFam.eqbC hp1 hev (UFam.zeroC hp1 hw1) hw1
theorem PL.rReconW (hC : CCert U sz encY par C) (hrr : RRCert U rr) {rF : Y → ℕ}
    {Pτ Uτ : Y → List ℕ} {pts : Y → List (U.R × U.R)} (hr : PL sz rF encY Turing.MultiTapeTM.encNat)
    (hP : PL sz Pτ encY eNL) (hU : PL sz Uτ encY eNL) (hpts : PL sz pts encY (encList (eP2 U)))
    (hv : ∀ y, ∀ p ∈ pts y, U.valid (par y) p.1 ∧ U.valid (par y) p.2)
    (hlen : ∀ y, (pts y).length * U.w (par y) ≤ sz y)
    (hΦw : ∀ y, U.w (par y) * ((rF y + 2) * (rF y + 2)) ≤ sz y) :
    PL sz (fun y => rRecon (U.ops (par y)) (rr (par y)) (C y) (rF y) (Pτ y) (Uτ y) (pts y))
      encY (encOption eNL) := by
  have hu1 : PL sz (fun y => min ((Uτ y).length - rF y) (rF y)) encY Turing.MultiTapeTM.encNat :=
    PL.min' (PL.natSub' (PL.length' hU) hr) hr
  have hu2 : PL sz (fun y => rF y - (Pτ y).length) encY Turing.MultiTapeTM.encNat := PL.natSub' hr (PL.length' hP)
  have hΦ1 : ∀ y, U.w (par y) * ((min ((Uτ y).length - rF y) (rF y) + 2) *
      (min ((Uτ y).length - rF y) (rF y) + 2)) ≤ sz y := fun y =>
    le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))) (hΦw y)
  have hΦ2 : ∀ y, U.w (par y) * ((rF y - (Pτ y).length + 2) * (rF y - (Pτ y).length + 2)) ≤ sz y :=
    fun y => le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))) (hΦw y)
  have hpU := PL.rPtsUW hC hU hpts hv hlen
  have hpP := PL.rPtsPW hC hP hpts hv hlen
  have hc1 := PL.rrCallW hC hrr hu1 hpU hΦ1
  have hc2 := PL.rrCallW hC hrr hu2 hpP hΦ2
  have hz1 := PL.zeroAtW hC hrr hu1 hpU hΦ1
  have hz2 := PL.zeroAtW hC hrr hu2 hpP hΦ2
  have hb1 : PL sz (fun y => if (rr (par y) (min ((Uτ y).length - rF y) (rF y))
      (rPtsU (U.ops (par y)) (C y) (Uτ y) (pts y))).isSome then
      some ((Uτ y).filter (fun w => !((U.ops (par y)).eqb (rEval (U.ops (par y))
        ((rr (par y) (min ((Uτ y).length - rF y) (rF y)) (rPtsU (U.ops (par y)) (C y) (Uτ y) (pts y))).getD [])
        ((C y).pole w)) (U.ops (par y)).zero))) else none) encY (encOption eNL) :=
    PL.ite (PL.isSome' hc1) (PL.some' (PL.filterW (t := fun y w => !((U.ops (par y)).eqb
      (rEval (U.ops (par y)) ((rr (par y) (min ((Uτ y).length - rF y) (rF y))
        (rPtsU (U.ops (par y)) (C y) (Uτ y) (pts y))).getD []) ((C y).pole w)) (U.ops (par y)).zero))
      hU (PL.not' hz1))) (PL.const none)
  have hb2 : PL sz (fun y => if (rr (par y) (rF y - (Pτ y).length)
      (rPtsP (U.ops (par y)) (C y) (Pτ y) (pts y))).isSome then
      some ((Uτ y).filter (fun w => (Pτ y).contains w || (U.ops (par y)).eqb (rEval (U.ops (par y))
        ((rr (par y) (rF y - (Pτ y).length) (rPtsP (U.ops (par y)) (C y) (Pτ y) (pts y))).getD [])
        ((C y).pole w)) (U.ops (par y)).zero)) else none) encY (encOption eNL) :=
    PL.ite (PL.isSome' hc2) (PL.some' (PL.filterW (t := fun y w => (Pτ y).contains w ||
      (U.ops (par y)).eqb (rEval (U.ops (par y)) ((rr (par y) (rF y - (Pτ y).length)
        (rPtsP (U.ops (par y)) (C y) (Pτ y) (pts y))).getD []) ((C y).pole w)) (U.ops (par y)).zero)
      hU (PL.or' (PL.contains' (pull pl1 hP) pl2) hz2))) (PL.const none)
  refine (PL.ite (PL.natLe' (PL.natSub' (PL.length' hU) hr) hu2) hb1 hb2).congr fun y => ?_
  rw [← rReconM_eq]
  unfold rReconM
  simp only [decide_eq_true_eq]
end F
end HypRecov.IMPL.ALG

end
section
set_option linter.dupNamespace false
set_option linter.unusedSectionVars false
namespace HypRecov.IMPL.RR
open Turing.MultiTapeTM HypRecov.LS HypRecov.IMPL UFam HypRecov.IMPL.ALG
variable {U : UFam}
abbrev ER (U : UFam) : U.Par × ℕ × List (U.R × U.R) ↪ List Bool :=
  encPair U.encPar (encPair Turing.MultiTapeTM.encNat (encList (eP2 U)))
def SR (U : UFam) (q : U.Par × ℕ × List (U.R × U.R)) : ℕ := U.w q.1 * ((q.2.1 + 1) * (q.2.1 + 1))
theorem w_u_le_SR (q : U.Par × ℕ × List (U.R × U.R)) : U.w q.1 * (q.2.1 + 1) ≤ SR U q :=
  Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by omega))
theorem u_le_SR (q : U.Par × ℕ × List (U.R × U.R)) : q.2.1 + 1 ≤ SR U q :=
  (Nat.le_mul_of_pos_left _ (U.w_pos q.1)).trans (w_u_le_SR q)
theorem maxLen_le' {R : Type} {A : List (List R)} {L : ℕ} (h : ∀ r ∈ A, r.length ≤ L) :
    maxLen A ≤ L := by
  induction A with
  | nil => simp [maxLen]
  | cons a A ih =>
    simp only [maxLen, List.map_cons, List.foldr_cons] at ih ⊢
    exact max_le (h a (by simp)) (ih fun r hr => h r (by simp [hr]))
theorem arith_A {w u : ℕ} (hw : 1 ≤ w) :
    2 * u * (2 * (2 * u * (2 * w + 1)) + 1) ≤ 30 * (w * ((u + 1) * (u + 1))) := by
  have h1 : u * u ≤ w * (u * u) := Nat.le_mul_of_pos_left _ hw
  have h2 : u ≤ w * u := Nat.le_mul_of_pos_left _ hw
  nlinarith
theorem arith_G {w u a m : ℕ} (ha : a ≤ 2 * u) (hm : m ≤ 2 * u) :
    w * ((a + 1) * (m + 1)) ≤ 4 * (w * ((u + 1) * (u + 1))) := by
  have : (a + 1) * (m + 1) ≤ 4 * ((u + 1) * (u + 1)) := by nlinarith
  calc w * ((a + 1) * (m + 1)) ≤ w * (4 * ((u + 1) * (u + 1))) := Nat.mul_le_mul_left _ this
    _ = 4 * (w * ((u + 1) * (u + 1))) := by ring
section Comp
theorem hp_SR : PL (SR U) (fun q : (U.Par × ℕ × List (U.R × U.R)) => q.1) (ER U) U.encPar := PL.fst' PL.id
theorem hun_SR : PL (SR U) (fun q : (U.Par × ℕ × List (U.R × U.R)) => q.2.1) (ER U) Turing.MultiTapeTM.encNat := PL.fst' (PL.snd' PL.id)
theorem hpts_SR : PL (SR U) (fun q : (U.Par × ℕ × List (U.R × U.R)) => q.2.2) (ER U) (encList (eP2 U)) := PL.snd' (PL.snd' PL.id)
theorem huU_SR : PL (SR U) (fun q : (U.Par × ℕ × List (U.R × U.R)) => q.2.1) (ER U) encUnary :=
  PL.natToUnary.comp hun_SR ⟨1, fun q => by have := u_le_SR q; dsimp only; omega⟩
theorem h2n_SR : PL (SR U) (fun q : (U.Par × ℕ × List (U.R × U.R)) => 2 * q.2.1) (ER U) Turing.MultiTapeTM.encNat :=
  PL.natMul' (PL.const 2) hun_SR
theorem h2U_SR : PL (SR U) (fun q : (U.Par × ℕ × List (U.R × U.R)) => 2 * q.2.1) (ER U) encUnary :=
  PL.natToUnary.comp h2n_SR ⟨2, fun q => by have := u_le_SR q; dsimp only; omega⟩
theorem htake_SR : PL (SR U) (fun q : (U.Par × ℕ × List (U.R × U.R)) => q.2.2.take (2 * q.2.1)) (ER U) (encList (eP2 U)) :=
  PL.ls₂ LS.take hpts_SR h2U_SR
theorem hrow_SR : PL (fun y : (U.Par × ℕ × List (U.R × U.R)) × (U.R × U.R) => SR U y.1)
    (fun y => rRatRow (U.ops y.1.1) y.1.2.1 y.2) (encPair (ER U) (eP2 U)) (eRow U) :=
  rRatRow_pl (par := fun y : (U.Par × ℕ × List (U.R × U.R)) × (U.R × U.R) => y.1.1) (pull pl1 hp_SR) (pull pl1 huU_SR) pl2
    fun y => w_u_le_SR y.1
theorem rows_ok (q : (U.Par × ℕ × List (U.R × U.R))) : ∀ r ∈ (q.2.2.take (2 * q.2.1)).map (rRatRow (U.ops q.1) q.2.1),
    (∀ e ∈ r.1, U.valid q.1 e) ∧ U.valid q.1 r.2 ∧ r.1.length = 2 * q.2.1 := by
  intro r hr
  obtain ⟨pt, -, rfl⟩ := List.mem_map.1 hr
  exact rRatRow_ok (U.closed q.1) _ pt
theorem rows_len (q : (U.Par × ℕ × List (U.R × U.R))) : ((q.2.2.take (2 * q.2.1)).map (rRatRow (U.ops q.1) q.2.1)).length ≤
    2 * q.2.1 := by
  rw [List.length_map, List.length_take]; omega
theorem hA_SR : PL (SR U)
    (fun q : (U.Par × ℕ × List (U.R × U.R)) => (q.2.2.take (2 * q.2.1)).map (fun pt => (rRatRow (U.ops q.1) q.2.1 pt).1))
    (ER U) (encList U.eL) := by
  refine PL.mapW (f := fun (q : (U.Par × ℕ × List (U.R × U.R))) (pt : U.R × U.R) => (rRatRow (U.ops q.1) q.2.1 pt).1)
    htake_SR (PL.fst' hrow_SR) ⟨30, fun q => ?_⟩
  have hb := length_encList_le U.eL ((q.2.2.take (2 * q.2.1)).map
    (fun pt => (rRatRow (U.ops q.1) q.2.1 pt).1)) (b := 2 * q.2.1 * (2 * U.w q.1 + 1))
    (fun r hr => by
      obtain ⟨pt, -, rfl⟩ := List.mem_map.1 hr
      have h := rRatRow_ok (U.closed q.1) q.2.1 pt
      have := encL_le h.1
      rw [h.2.2] at this
      exact this)
  have hl : ((q.2.2.take (2 * q.2.1)).map (fun pt => (rRatRow (U.ops q.1) q.2.1 pt).1)).length ≤
      2 * q.2.1 := by rw [List.length_map, List.length_take]; omega
  have h3 := Nat.mul_le_mul_right (2 * (2 * q.2.1 * (2 * U.w q.1 + 1)) + 1) hl
  have h4 := arith_A (u := q.2.1) (U.w_pos q.1)
  have h5 : SR U q = U.w q.1 * ((q.2.1 + 1) * (q.2.1 + 1)) := rfl
  omega
theorem hB_SR : PL (SR U)
    (fun q : (U.Par × ℕ × List (U.R × U.R)) => (q.2.2.take (2 * q.2.1)).map (fun pt => (rRatRow (U.ops q.1) q.2.1 pt).2))
    (ER U) U.eL := by
  refine PL.mapW (f := fun (q : (U.Par × ℕ × List (U.R × U.R))) (pt : U.R × U.R) => (rRatRow (U.ops q.1) q.2.1 pt).2)
    htake_SR (PL.snd' hrow_SR) ⟨6, fun q => ?_⟩
  have hb := encL_le (p := q.1) (l := (q.2.2.take (2 * q.2.1)).map
    (fun pt => (rRatRow (U.ops q.1) q.2.1 pt).2)) (fun e he => by
      obtain ⟨pt, -, rfl⟩ := List.mem_map.1 he
      exact (rRatRow_ok (U.closed q.1) q.2.1 pt).2.1)
  have hl : ((q.2.2.take (2 * q.2.1)).map (fun pt => (rRatRow (U.ops q.1) q.2.1 pt).2)).length ≤
      2 * q.2.1 := by rw [List.length_map, List.length_take]; omega
  have h3 := Nat.mul_le_mul_right (2 * U.w q.1 + 1) hl
  have h4 := lin3 (U.w_pos q.1) (w_u_le_SR q)
  have h6 : 2 * q.2.1 * (2 * U.w q.1 + 1) = 2 * (q.2.1 * (2 * U.w q.1 + 1)) := by ring
  simp only [UFam.eL] at hb ⊢
  omega
theorem hG_lin : LinB (fun q : (U.Par × ℕ × List (U.R × U.R)) => SR U q + (ER U q).length)
    (fun q : (U.Par × ℕ × List (U.R × U.R)) => ΦG U (q.1,
      (q.2.2.take (2 * q.2.1)).map (fun pt => (rRatRow (U.ops q.1) q.2.1 pt).1),
      (q.2.2.take (2 * q.2.1)).map (fun pt => (rRatRow (U.ops q.1) q.2.1 pt).2))) := by
  refine ⟨4, fun q => ?_⟩
  have hl : ((q.2.2.take (2 * q.2.1)).map (fun pt => (rRatRow (U.ops q.1) q.2.1 pt).1)).length ≤
      2 * q.2.1 := by rw [List.length_map, List.length_take]; omega
  have hm : maxLen ((q.2.2.take (2 * q.2.1)).map (fun pt => (rRatRow (U.ops q.1) q.2.1 pt).1)) ≤
      2 * q.2.1 := maxLen_le' fun r hr => by
    obtain ⟨pt, -, rfl⟩ := List.mem_map.1 hr
    exact (rRatRow_ok (U.closed q.1) q.2.1 pt).2.2.le
  have h1 := arith_G (w := U.w q.1) hl hm
  have h2 : ΦG U (q.1,
      (q.2.2.take (2 * q.2.1)).map (fun pt => (rRatRow (U.ops q.1) q.2.1 pt).1),
      (q.2.2.take (2 * q.2.1)).map (fun pt => (rRatRow (U.ops q.1) q.2.1 pt).2)) =
      U.w q.1 * ((((q.2.2.take (2 * q.2.1)).map (fun pt => (rRatRow (U.ops q.1) q.2.1 pt).1)).length
        + 1) * (maxLen ((q.2.2.take (2 * q.2.1)).map
          (fun pt => (rRatRow (U.ops q.1) q.2.1 pt).1)) + 1)) := rfl
  have h5 : SR U q = U.w q.1 * ((q.2.1 + 1) * (q.2.1 + 1)) := rfl
  dsimp only
  rw [h2]
  omega
theorem hin_SR : PL (SR U)
    (fun q : (U.Par × ℕ × List (U.R × U.R)) => (q.1,
      (q.2.2.take (2 * q.2.1)).map (fun pt => (rRatRow (U.ops q.1) q.2.1 pt).1),
      (q.2.2.take (2 * q.2.1)).map (fun pt => (rRatRow (U.ops q.1) q.2.1 pt).2)))
    (ER U) (EG U) :=
  hp_SR.prod (hA_SR.prod hB_SR)
theorem hG_SR : PL (SR U)
    (fun q : (U.Par × ℕ × List (U.R × U.R)) => rGauss (U.ops q.1)
      ((q.2.2.take (2 * q.2.1)).map (fun pt => (rRatRow (U.ops q.1) q.2.1 pt).1))
      ((q.2.2.take (2 * q.2.1)).map (fun pt => (rRatRow (U.ops q.1) q.2.1 pt).2)))
    (ER U) (encPair encBool U.eL) := by
  have h := PL.comp (sz' := ΦG U) (f := fun q : U.Par × List (List U.R) × List U.R =>
    rGauss (U.ops q.1) q.2.1 q.2.2) rGauss_inO hin_SR hG_lin
  exact h
theorem rrRaw_SR : PL (SR U) (fun q : (U.Par × ℕ × List (U.R × U.R)) => rrRaw U q.1 q.2.1 q.2.2) (ER U) (encOption U.eL) := by
  have hw0 : ∀ q : (U.Par × ℕ × List (U.R × U.R)), U.w q.1 ≤ SR U q := fun q =>
    (Nat.le_mul_of_pos_right _ (by omega)).trans (w_u_le_SR q)
  refine (PL.ite (PL.natLt' (PL.length' hpts_SR) h2n_SR) (PL.const none)
    (PL.ite (PL.fst' hG_SR)
      (PL.some' (PL.snoc' (PL.ls₂ LS.take (PL.snd' hG_SR) huU_SR) (oneC hp_SR hw0)))
      (PL.const none))).congr fun q => ?_
  unfold rrRaw rrF rrRows
  simp only [List.map_map, Function.comp_def, decide_eq_true_eq]
end Comp
theorem rrCert (U : UFam) : RRCert U (rrRaw U) where
  pl := rrRaw_SR
  len p u pts Q h := by
    unfold rrRaw rrF at h
    split_ifs at h
    cases h
    simp only [List.length_append, List.length_take, List.length_singleton]
    omega
end HypRecov.IMPL.RR

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.ALG
open Turing.MultiTapeTM HypRecov.LS HypRecov.IMPL HypRecov.ALG
variable {Y : Type} {sz : Y → ℕ} {encY : Y ↪ List Bool}
structure CSH (U : UFam) (sz : Y → ℕ) (encY : Y ↪ List Bool) (par : Y → U.Par) (C : Y → CRd U.R)
    (rr : U.Par → ℕ → List (U.R × U.R) → Option (List U.R)) (nF rF kF : Y → ℕ) (P : Y → List ℕ)
    (D : Y → List (List ℕ)) : Prop where
  hC : CCert U sz encY par C
  hrr : RRCert U rr
  hn : PL sz nF encY Turing.MultiTapeTM.encNat
  hr : PL sz rF encY Turing.MultiTapeTM.encNat
  hk : PL sz kF encY Turing.MultiTapeTM.encNat
  hP : PL sz P encY eNL
  hD : PL sz D encY eDL
  hΦn : ∀ y, (nF y + 1) * ((nF y).bits.length + 1) ≤ sz y
  hΦk : ∀ y, (kF y + 1) * ((kF y).bits.length + 1) ≤ sz y
  hΦr : ∀ y, (rF y + 1) * ((nF y).bits.length + 1) ≤ sz y
  hΦw : ∀ y, U.w (par y) * ((rF y + 2) * (rF y + 2)) ≤ sz y
def csInner {R : Type} (O : FOps R) (rr : ℕ → List (R × R) → Option (List R)) (C : CRd R)
    (n r k : ℕ) (P : List ℕ) (D : List (List ℕ)) (u v : ℕ) : Option (List ℕ) :=
  if decide (u < v) && rAvail C k D u v then
    (rLink C D u v).findSome? (fun x => rDecodeTag O rr C n r k P D x.1)
  else none
def csRow {R : Type} (O : FOps R) (rr : ℕ → List (R × R) → Option (List R)) (C : CRd R)
    (n r k : ℕ) (P : List ℕ) (D : List (List ℕ)) (u : ℕ) : Option (List ℕ) :=
  (List.range n).findSome? (csInner O rr C n r k P D u)
theorem rComplStep_eq_row {R : Type} (O : FOps R) (rr : ℕ → List (R × R) → Option (List R))
    (C : CRd R) (n r k : ℕ) (P : List ℕ) (D : List (List ℕ)) :
    rComplStep O rr C n r k P D = (List.range n).findSome? (csRow O rr C n r k P D) := rfl
section F
variable {U : UFam} {par : Y → U.Par} {C : Y → CRd U.R}
  {rr : U.Par → ℕ → List (U.R × U.R) → Option (List U.R)} {nF rF kF : Y → ℕ} {P : Y → List ℕ}
  {D : Y → List (List ℕ)}
theorem CSH.comp (h : CSH U sz encY par C rr nF rF kF P D) {Y' : Type} {encY' : Y' ↪ List Bool}
    (g : Y' → Y) (hg : PL (fun y' => sz (g y')) g encY' encY) :
    CSH U (fun y' => sz (g y')) encY' (fun y' => par (g y')) (fun y' => C (g y')) rr
      (fun y' => nF (g y')) (fun y' => rF (g y')) (fun y' => kF (g y')) (fun y' => P (g y'))
      (fun y' => D (g y')) where
  hC := h.hC.comp g hg
  hrr := h.hrr
  hn := pull hg h.hn
  hr := pull hg h.hr
  hk := pull hg h.hk
  hP := pull hg h.hP
  hD := pull hg h.hD
  hΦn y' := h.hΦn (g y')
  hΦk y' := h.hΦk (g y')
  hΦr y' := h.hΦr (g y')
  hΦw y' := h.hΦw (g y')
theorem CSH.scan (h : CSH U sz encY par C rr nF rF kF P D) {τ : Y → U.R} (hτ : PL sz τ encY U.encR) :
    ScanH U sz encY par C nF kF D τ :=
  ⟨h.hC, h.hn, h.hk, h.hD, hτ, h.hΦn, h.hΦk⟩
theorem PL.rRecTW (h : CSH U sz encY par C rr nF rF kF P D) {τ : Y → U.R} (hτ : PL sz τ encY U.encR) :
    PL sz (fun y => rRecT (U.ops (par y)) (rr (par y)) (C y) (nF y) (rF y) (kF y) (D y) (τ y)) encY
      (encOption eNL) := by
  have hs := h.scan hτ
  have hK := PL.rKnownW hs
  have hE := PL.rEnvW hs hK
  have hpts := PL.rPtsTW hs h.hr h.hΦr h.hΦw
  exact PL.rReconW h.hC h.hrr h.hr hK hE hpts
    (fun y => (rPts_valid _ _ _ _ _ _ (h.hC.vlink y) (h.hC.vpt y)).2)
    (fun y => by
      have h1 := (rPts_valid (U.ops (par y)) (C y) (D y) (τ y)
        (rCarTake (U.ops (par y)) (C y) (nF y) (kF y) (D y) (τ y) (rF y)) _ (h.hC.vlink y)
        (h.hC.vpt y)).1
      have h2 := rCarTake_len (U.ops (par y)) (C y) (nF y) (kF y) (D y) (τ y) (rF y)
      have h3 := h.hΦw y
      have h4 : (rPtsT (U.ops (par y)) (C y) (nF y) (rF y) (kF y) (D y) (τ y)).length * U.w (par y) ≤
          (2 * rF y) * U.w (par y) := Nat.mul_le_mul_right _ (by unfold rPtsT; omega)
      have h5 : (2 * rF y) * U.w (par y) ≤ U.w (par y) * ((rF y + 2) * (rF y + 2)) := by
        rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (by nlinarith)
      omega) h.hΦw
theorem PL.rDecodeTagW (h : CSH U sz encY par C rr nF rF kF P D) {τ : Y → U.R}
    (hτ : PL sz τ encY U.encR) :
    PL sz (fun y => rDecodeTag (U.ops (par y)) (rr (par y)) (C y) (nF y) (rF y) (kF y) (P y) (D y) (τ y))
      encY (encOption eNL) := by
  have hs := h.scan hτ
  have hK := PL.rKnownW hs
  have hE := PL.rEnvW hs hK
  have hcnt := PL.rCountW hs
  have hrec := PL.rRecTW h hτ
  have hg := PL.getD' [] hrec
  have h1 := PL.natLe' (PL.natMul' (PL.const 2) (PL.min' (PL.natSub' h.hr (PL.length' hK))
    (PL.natSub' (PL.length' hE) h.hr))) (PL.natMul' (PL.const 2) hcnt)
  have h2 := PL.and' (PL.isSome' hrec) (PL.and' (PL.spansW h.hP hg) (PL.natEq' (PL.length' hg) h.hr))
  refine (PL.ite h1 (PL.ite h2 hrec (PL.const none)) (PL.const none)).congr fun y => ?_
  unfold rDecodeTag
  simp only [decide_eq_true_eq, spansB_eq]
theorem PL.rComplStepW (h : CSH U sz encY par C rr nF rF kF P D) :
    PL sz (fun y => rComplStep (U.ops (par y)) (rr (par y)) (C y) (nF y) (rF y) (kF y) (P y) (D y))
      encY (encOption eNL) := by
  have h1 := h.comp (Y' := Y × ℕ) (encY' := encPair encY Turing.MultiTapeTM.encNat) (fun q => q.1) pl1
  have h2 := h1.comp (Y' := (Y × ℕ) × ℕ) (encY' := encPair (encPair encY Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat)
    (fun q => q.1) pl1
  have h3 := h2.comp (Y' := ((Y × ℕ) × ℕ) × (U.R × U.R × U.R))
    (encY' := encPair (encPair (encPair encY Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat) (eT U)) (fun q => q.1) pl1
  have hdec : PL (fun q : ((Y × ℕ) × ℕ) × (U.R × U.R × U.R) => sz q.1.1.1)
      (fun q => rDecodeTag (U.ops (par q.1.1.1)) (rr (par q.1.1.1)) (C q.1.1.1) (nF q.1.1.1)
        (rF q.1.1.1) (kF q.1.1.1) (P q.1.1.1) (D q.1.1.1) q.2.1)
      (encPair (encPair (encPair encY Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat) (eT U)) (encOption eNL) :=
    PL.rDecodeTagW h3 (PL.fst' pl2)
  have hlink : PL (fun q : (Y × ℕ) × ℕ => sz q.1.1)
      (fun q => rLink (C q.1.1) (D q.1.1) q.1.2 q.2) (encPair (encPair encY Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat)
      (encList (eT U)) := PL.linkW h2.hC h2.hD (PL.snd' pl1) pl2
  have hin : PL (fun q : (Y × ℕ) × ℕ => sz q.1.1)
      (fun q => (rLink (C q.1.1) (D q.1.1) q.1.2 q.2).findSome? (fun x => rDecodeTag (U.ops (par q.1.1))
        (rr (par q.1.1)) (C q.1.1) (nF q.1.1) (rF q.1.1) (kF q.1.1) (P q.1.1) (D q.1.1) x.1))
      (encPair (encPair encY Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat) (encOption eNL) :=
    PL.findSomeW (list := fun q : (Y × ℕ) × ℕ => rLink (C q.1.1) (D q.1.1) q.1.2 q.2)
      (f := fun (q : (Y × ℕ) × ℕ) x => rDecodeTag (U.ops (par q.1.1))
        (rr (par q.1.1)) (C q.1.1) (nF q.1.1) (rF q.1.1) (kF q.1.1) (P q.1.1) (D q.1.1) x.1) hlink hdec
  have hcond : PL (fun q : (Y × ℕ) × ℕ => sz q.1.1)
      (fun q => decide (q.1.2 < q.2) && rAvail (C q.1.1) (kF q.1.1) (D q.1.1) q.1.2 q.2)
      (encPair (encPair encY Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat) encBool :=
    PL.and' (PL.natLt' (PL.snd' pl1) pl2) (PL.availW h2.hC h2.hk h2.hD (PL.snd' pl1) pl2 h2.hΦk)
  have hv : PL (fun q : (Y × ℕ) × ℕ => sz q.1.1)
      (fun q => csInner (U.ops (par q.1.1)) (rr (par q.1.1)) (C q.1.1) (nF q.1.1) (rF q.1.1)
        (kF q.1.1) (P q.1.1) (D q.1.1) q.1.2 q.2)
      (encPair (encPair encY Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat) (encOption eNL) :=
    (PL.ite hcond hin (PL.const none)).congr fun q => rfl
  have hr1 : PL (fun q : Y × ℕ => sz q.1) (fun q => List.range (nF q.1)) (encPair encY Turing.MultiTapeTM.encNat) eNL :=
    PL.range' h1.hn h1.hΦn
  have hu : PL (fun q : Y × ℕ => sz q.1)
      (fun q => csRow (U.ops (par q.1)) (rr (par q.1)) (C q.1) (nF q.1) (rF q.1) (kF q.1) (P q.1)
        (D q.1) q.2)
      (encPair encY Turing.MultiTapeTM.encNat) (encOption eNL) :=
    PL.findSomeW (list := fun q : Y × ℕ => List.range (nF q.1)) (f := fun (q : Y × ℕ) (v : ℕ) =>
      csInner (U.ops (par q.1)) (rr (par q.1)) (C q.1) (nF q.1) (rF q.1) (kF q.1) (P q.1) (D q.1) q.2 v)
      hr1 hv
  have hr0 : PL sz (fun y => List.range (nF y)) encY eNL := PL.range' h.hn h.hΦn
  exact PL.findSomeW (list := fun y => List.range (nF y)) (f := fun y (u : ℕ) =>
    csRow (U.ops (par y)) (rr (par y)) (C y) (nF y) (rF y) (kF y) (P y) (D y) u) hr0 hu
end F
end HypRecov.IMPL.ALG

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.ALG
open Turing.MultiTapeTM HypRecov.LS HypRecov.IMPL HypRecov.ALG
variable {CD OD : Type} {U : UFam}
def loopRd (U : UFam) (par : CD → U.Par) (C : CD → CRd U.R)
    (rr : U.Par → ℕ → List (U.R × U.R) → Option (List U.R))
    (orc : OD → List (List ℕ) → List ℕ → Option (List (List ℕ))) : LoopRd CD OD :=
  ⟨fun c => (C c).P0, fun c => (C c).cnt, orc,
    fun x P D => rComplStep (U.ops (par x.1)) (rr (par x.1)) (C x.1) x.2.2.1 x.2.2.2.1 x.2.2.2.2 P D⟩
def szCS (U : UFam) (par : CD → U.Par) (szC : CD → ℕ) (x : XI CD OD) : ℕ :=
  szC x.1 + (x.2.2.1 + x.2.2.2.1 + 1) * (x.2.2.1.bits.length + 1) +
    (x.2.2.2.2 + 1) * (x.2.2.2.2.bits.length + 1) +
    U.w (par x.1) * ((x.2.2.2.1 + 2) * (x.2.2.2.1 + 2))
section Main
variable {encCD : CD ↪ List Bool} {encOD : OD ↪ List Bool} {szC : CD → ℕ} {szO : OD → ℕ}
  {par : CD → U.Par} {C : CD → CRd U.R} {rr : U.Par → ℕ → List (U.R × U.R) → Option (List U.R)}
  {orc : OD → List (List ℕ) → List ℕ → Option (List (List ℕ))}
theorem PL.mono' {α β : Type} {sz sz' : α → ℕ} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {f : α → β} (h : PL sz f encIn encOut) (hle : ∀ a, sz a ≤ sz' a) : PL sz' f encIn encOut :=
  h.comp_le (g := fun a => a) PL.id hle
theorem CCert.mono {Y : Type} {sz sz' : Y → ℕ} {encY : Y ↪ List Bool} {par : Y → U.Par}
    {C : Y → CRd U.R} (h : CCert U sz encY par C) (hle : ∀ y, sz y ≤ sz' y) :
    CCert U sz' encY par C where
  hpar := PL.mono' h.hpar hle
  P0 := PL.mono' h.P0 hle
  cnt := PL.mono' h.cnt fun q => hle q.1
  link := PL.mono' h.link fun q => hle q.1
  pole := PL.mono' h.pole fun q => hle q.1
  pt := PL.mono' h.pt fun q => hle q.1
  vlink := h.vlink
  vpole := h.vpole
  vpt := h.vpt
  hw y := (h.hw y).trans (hle y)
theorem csh_of (hC : CCert U szC encCD par C) (hrr : RRCert U rr) :
    CSH U (fun q : XI CD OD × List ℕ × List (List ℕ) => szCS U par szC q.1)
      (encPair (encXI encCD encOD) (encPair eNL eDL)) (fun q => par q.1.1) (fun q => C q.1.1) rr
      (fun q => q.1.2.2.1) (fun q => q.1.2.2.2.1) (fun q => q.1.2.2.2.2) (fun q => q.2.1)
      (fun q => q.2.2) where
  hC := (hC.comp (Y' := XI CD OD × List ℕ × List (List ℕ))
    (encY' := encPair (encXI encCD encOD) (encPair eNL eDL)) (fun q => q.1.1) (PL.fst' pl1)).mono
    fun q => by unfold szCS; omega
  hrr := hrr
  hn := PL.fst' (PL.snd' (PL.snd' pl1))
  hr := PL.fst' (PL.snd' (PL.snd' (PL.snd' pl1)))
  hk := PL.snd' (PL.snd' (PL.snd' (PL.snd' pl1)))
  hP := PL.fst' pl2
  hD := PL.snd' pl2
  hΦn q := by
    unfold szCS
    have : (q.1.2.2.1 + 1) * (q.1.2.2.1.bits.length + 1) ≤
        (q.1.2.2.1 + q.1.2.2.2.1 + 1) * (q.1.2.2.1.bits.length + 1) := Nat.mul_le_mul_right _ (by omega)
    omega
  hΦk q := by unfold szCS; omega
  hΦr q := by
    unfold szCS
    have : (q.1.2.2.2.1 + 1) * (q.1.2.2.1.bits.length + 1) ≤
        (q.1.2.2.1 + q.1.2.2.2.1 + 1) * (q.1.2.2.1.bits.length + 1) := Nat.mul_le_mul_right _ (by omega)
    omega
  hΦw q := by unfold szCS; omega
theorem loopCert (hC : CCert U szC encCD par C) (hrr : RRCert U rr)
    (horc : PL (fun q : OD × List (List ℕ) × List ℕ => szO q.1) (fun q => orc q.1 q.2.1 q.2.2)
      (encPair encOD (encPair eDL eNL)) (encOption eDL)) :
    LoopCert encCD encOD szC szO (szCS U par szC) (loopRd U par C rr orc) where
  P0 := hC.P0
  cnt := hC.cnt
  orc := horc
  cs := PL.rComplStepW (csh_of hC hrr)
  cs_out x _ _ _ h := rComplStep_out (U.ops (par x.1)) (rr (par x.1)) (C x.1) h
theorem alg1_pl (hC : CCert U szC encCD par C) (hrr : RRCert U rr)
    (horc : PL (fun q : OD × List (List ℕ) × List ℕ => szO q.1) (fun q => orc q.1 q.2.1 q.2.2)
      (encPair encOD (encPair eDL eNL)) (encOption eDL)) :
    PL (ΦL szC szO (szCS U par szC) (loopRd U par C rr orc)) (alg1P (loopRd U par C rr orc))
      (encXI encCD encOD) (encOption eDL) :=
  alg1P_pl (loopCert hC hrr horc)
theorem alg1_inO (hC : CCert U szC encCD par C) (hrr : RRCert U rr)
    (horc : PL (fun q : OD × List (List ℕ) × List ℕ => szO q.1) (fun q => orc q.1 q.2.1 q.2.2)
      (encPair encOD (encPair eDL eNL)) (encOption eDL)) :
    ∃ c d, ComputableInO (alg1P (loopRd U par C rr orc)) (encXI encCD encOD) (encOption eDL)
      (fun x => c * (ΦL szC szO (szCS U par szC) (loopRd U par C rr orc) x +
        (encXI encCD encOD x).length + 1) ^ d)
      (fun x => c * (ΦL szC szO (szCS U par szC) (loopRd U par C rr orc) x +
        (encXI encCD encOD x).length + 1)) :=
  alg1P_inO (loopCert hC hrr horc)
theorem alg1Dec_eq {F : Type} [Field F] [DecidableEq F] (x : XI CD OD) (I : Iface F) (v : F → U.R)
    (hh : (fieldOps F).Hom (U.ops (par x.1)) v) (hI : (CRd.ofIface I).map v = C x.1)
    (hrr_sem : ∀ u (pts : List (F × F)), rr (par x.1) u (pts.map (fun p => (v p.1, v p.2))) =
      (LA.ratRecon u pts).map (List.map v)) :
    alg1Dec x.2.2.1 x.2.2.2.1 x.2.2.2.2 I (orc x.2.1) = alg1P (loopRd U par C rr orc) x := by
  refine alg1Dec_eq_alg1P (R := loopRd U par C rr orc) x I ?_ ?_ ?_
  · exact congrArg CRd.cnt hI
  · exact congrArg CRd.P0 hI
  · funext P D
    show rComplStep (U.ops (par x.1)) (rr (par x.1)) (C x.1) x.2.2.1 x.2.2.2.1 x.2.2.2.2 P D = _
    rw [← hI, rComplStep_hom hh (CRd.ofIface I) LA.ratRecon (rr (par x.1)) hrr_sem,
      rComplStep_field]
theorem alg1Dec_inO (hC : CCert U szC encCD par C) (hrr : RRCert U rr)
    (horc : PL (fun q : OD × List (List ℕ) × List ℕ => szO q.1) (fun q => orc q.1 q.2.1 q.2.2)
      (encPair encOD (encPair eDL eNL)) (encOption eDL))
    (f : XI CD OD → Option (List (List ℕ)))
    (hf : ∀ x, ∃ (F : Type) (_ : Field F) (_ : DecidableEq F) (I : Iface F) (v : F → U.R),
      (fieldOps F).Hom (U.ops (par x.1)) v ∧ (CRd.ofIface I).map v = C x.1 ∧
      (∀ u (pts : List (F × F)), rr (par x.1) u (pts.map (fun p => (v p.1, v p.2))) =
        (LA.ratRecon u pts).map (List.map v)) ∧
      f x = alg1Dec x.2.2.1 x.2.2.2.1 x.2.2.2.2 I (orc x.2.1)) :
    ∃ c d, ComputableInO f (encXI encCD encOD) (encOption eDL)
      (fun x => c * (ΦL szC szO (szCS U par szC) (loopRd U par C rr orc) x +
        (encXI encCD encOD x).length + 1) ^ d)
      (fun x => c * (ΦL szC szO (szCS U par szC) (loopRd U par C rr orc) x +
        (encXI encCD encOD x).length + 1)) := by
  have hfe : alg1P (loopRd U par C rr orc) = f := funext fun x => by
    obtain ⟨F, _, _, I, v, hh, hI, hs, hfx⟩ := hf x
    rw [hfx, alg1Dec_eq x I v hh hI hs]
  rw [← hfe]
  exact alg1_inO hC hrr horc
end Main
end HypRecov.IMPL.ALG

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.CACHE
open Turing.MultiTapeTM HypRecov.LS HypRecov.IMPL HypRecov.GF HypRecov.AGM HypRecov.IMPL.AGM
section Gen
variable {R : Type} (O : FOps R)
def vEntry (j : ℕ) (xs : List (List R)) : R := xs.foldl (fun s x => O.add s (x.getD j O.zero)) O.zero
theorem getD_foldl_vAdd' (m j : ℕ) (hj : j < m) (xs : List (List R)) (acc : List R) :
    (xs.foldl (vAdd O m) acc).getD j O.zero =
      xs.foldl (fun s x => O.add s (x.getD j O.zero)) (acc.getD j O.zero) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [ih]
    congr 1
    unfold vAdd
    rw [List.getD_eq_getElem _ _ (by simpa using hj)]
    simp
theorem vSum_eq_map (m : ℕ) (xs : List (List R)) :
    vSum O m xs = (List.range m).map (fun j => vEntry O j xs) := by
  have hlen : (vSum O m xs).length = m := by
    unfold vSum
    suffices ∀ (xs : List (List R)) (acc : List R), acc.length = m →
        (xs.foldl (vAdd O m) acc).length = m from this xs _ (by simp)
    intro xs; induction xs with
    | nil => intro acc h; exact h
    | cons x xs ih => intro acc _; exact ih _ (by simp [vAdd])
  apply List.ext_getElem (by simp [hlen])
  intro j h1 h2
  rw [← List.getD_eq_getElem _ O.zero h1]
  simp only [List.getElem_map, List.getElem_range]
  unfold vSum
  rw [getD_foldl_vAdd' O m j (by omega)]
  unfold vEntry
  congr 1
  rw [List.getD_eq_getElem _ _ (by simp; omega)]
  simp
theorem length_vSum' (m : ℕ) (xs : List (List R)) : (vSum O m xs).length = m := by
  rw [vSum_eq_map]; simp
end Gen
section Valid
variable (Fm : UFam)
def PV (par : Fm.Par) (pregs : List (PRegsN Fm.R)) : Prop :=
  ∀ r ∈ pregs, ∀ a ∈ r, ∀ b ∈ a, ∀ c ∈ b, ∀ e ∈ c, Fm.valid par e
variable {Fm}
theorem valid_getD {par : Fm.Par} {x : List Fm.R} (hx : ∀ e ∈ x, Fm.valid par e) (j : ℕ) :
    Fm.valid par (x.getD j (Fm.ops par).zero) := by
  by_cases h : j < x.length
  · rw [List.getD_eq_getElem _ _ h]; exact hx _ (List.getElem_mem h)
  · rw [List.getD_eq_default _ _ (by omega)]; exact (Fm.closed par).zero
theorem valid_vEntry {par : Fm.Par} (j : ℕ) (xs : List (List Fm.R))
    (hv : ∀ x ∈ xs, ∀ e ∈ x, Fm.valid par e) : Fm.valid par (vEntry (Fm.ops par) j xs) := by
  unfold vEntry
  suffices ∀ s, Fm.valid par s → Fm.valid par
      (xs.foldl (fun s x => (Fm.ops par).add s (x.getD j (Fm.ops par).zero)) s) from
    this _ (Fm.closed par).zero
  induction xs with
  | nil => intro s hs; exact hs
  | cons x xs ih =>
    intro s hs
    rw [List.foldl_cons]
    exact ih (fun x' hx' => hv x' (List.mem_cons_of_mem _ hx'))
      _ ((Fm.closed par).add _ _ hs (valid_getD (hv x List.mem_cons_self) j))
theorem valid_vSum {par : Fm.Par} (m : ℕ) (xs : List (List Fm.R))
    (hv : ∀ x ∈ xs, ∀ e ∈ x, Fm.valid par e) : ∀ e ∈ vSum (Fm.ops par) m xs, Fm.valid par e := by
  rw [vSum_eq_map]
  intro e he
  simp only [List.mem_map] at he
  obtain ⟨j, -, rfl⟩ := he
  exact valid_vEntry j xs hv
theorem valid_vNeg {par : Fm.Par} (x : List Fm.R) (hv : ∀ e ∈ x, Fm.valid par e) :
    ∀ e ∈ vNeg (Fm.ops par) x, Fm.valid par e := by
  intro e he
  simp only [vNeg, List.mem_map] at he
  obtain ⟨a, ha, rfl⟩ := he
  exact (Fm.closed par).neg _ (hv a ha)
theorem valid_pregAtN {par : Fm.Par} {r : PRegsN Fm.R}
    (hr : ∀ a ∈ r, ∀ b ∈ a, ∀ c ∈ b, ∀ e ∈ c, Fm.valid par e) (φ ρ j : ℕ) :
    ∀ e ∈ pregAtN r φ ρ j, Fm.valid par e := by
  intro e he
  unfold pregAtN at he
  have g : ∀ {β : Type} (l : List (List β)) (i : ℕ) (x : β), x ∈ l.getD i [] → ∃ c ∈ l, x ∈ c := by
    intro β l i x hx
    by_cases h : i < l.length
    · rw [List.getD_eq_getElem _ _ h] at hx; exact ⟨_, List.getElem_mem h, hx⟩
    · rw [List.getD_eq_default _ _ (by omega)] at hx; simp at hx
  obtain ⟨c, hc, hec⟩ := g _ _ _ he
  obtain ⟨b, hb, hcb⟩ := g _ _ _ hc
  obtain ⟨a, ha, hba⟩ := g _ _ _ hb
  exact hr a ha b hba c hcb e hec
end Valid
variable {Fm : UFam} {Y : Type} {sz : Y → ℕ} {encY : Y ↪ List Bool}
abbrev encPR (Fm : UFam) : PRegsN Fm.R ↪ List Bool := encList (encList (encList Fm.eL))
open HypRecov.IMPL.ALG in
theorem PL.getDZW {par : Y → Fm.Par} {x : Y → List Fm.R} {j : Y → ℕ}
    (hpar : PL sz par encY Fm.encPar) (hx : PL sz x encY Fm.eL) (hj : PL sz j encY Turing.MultiTapeTM.encNat)
    (hw : ∀ y, Fm.w (par y) ≤ sz y) :
    PL sz (fun y => (x y).getD (j y) (Fm.ops (par y)).zero) encY Fm.encR := by
  have h1 : PL sz (fun y => (x y).getD (j y) Fm.r0) encY Fm.encR :=
    PL.ls (f := fun r : List Fm.R × ℕ => r.1.getD r.2 Fm.r0) (g := fun y => (x y, j y))
      (K2.getD_ls Fm.r0) (hx.prod hj)
  refine (PL.ite (PL.natLt' hj (PL.length' hx)) h1 (UFam.zeroC hpar hw)).congr fun y => ?_
  by_cases h : j y < (x y).length
  · simp [h, List.getD_eq_getElem _ _ h]
  · simp [h, List.getD_eq_default _ _ (show (x y).length ≤ j y by omega)]
open HypRecov.IMPL.ALG in
theorem PL.vSumW {par : Y → Fm.Par} {m : Y → ℕ} {xs : Y → List (List Fm.R)}
    (hpar : PL sz par encY Fm.encPar) (hm : PL sz m encY Turing.MultiTapeTM.encNat)
    (hxs : PL sz xs encY (encList Fm.eL))
    (hv : ∀ y, ∀ x ∈ xs y, ∀ e ∈ x, Fm.valid (par y) e)
    (hsz : ∀ y, (m y + 1) * ((m y).bits.length + Fm.w (par y) + 1) ≤ sz y) :
    PL sz (fun y => vSum (Fm.ops (par y)) (m y) (xs y)) encY Fm.eL := by
  have hw : ∀ y, Fm.w (par y) ≤ sz y := fun y => by have := hsz y; nlinarith
  let S2 : Y × ℕ → ℕ := fun q => sz q.1
  have hY : PL S2 (fun q : Y × ℕ => q.1) (encPair encY Turing.MultiTapeTM.encNat) encY := pl1
  have hparq : PL S2 (fun q : Y × ℕ => par q.1) (encPair encY Turing.MultiTapeTM.encNat) Fm.encPar :=
    hpar.comp_le hY fun _ => le_rfl
  have hstep : PL (fun z : ((Y × ℕ) × Fm.R) × List Fm.R => S2 z.1.1)
      (fun z => (Fm.ops (par z.1.1.1)).add z.1.2 (z.2.getD z.1.1.2 (Fm.ops (par z.1.1.1)).zero))
      (encPair (encPair (encPair encY Turing.MultiTapeTM.encNat) Fm.encR) Fm.eL) Fm.encR := by
    have hp' : PL (fun z : ((Y × ℕ) × Fm.R) × List Fm.R => S2 z.1.1) (fun z => par z.1.1.1)
        (encPair (encPair (encPair encY Turing.MultiTapeTM.encNat) Fm.encR) Fm.eL) Fm.encPar :=
      hparq.comp_le (PL.fst' pl1) fun _ => le_rfl
    exact UFam.addC hp' (PL.snd' pl1)
      (PL.getDZW hp' pl2 (PL.snd' (PL.fst' pl1)) fun z => hw z.1.1.1) fun z => hw z.1.1.1
  have hentry : PL S2 (fun q : Y × ℕ => vEntry (Fm.ops (par q.1)) q.2 (xs q.1)) (encPair encY Turing.MultiTapeTM.encNat)
      Fm.encR := by
    have h := PL.foldW (encS := Fm.encR) (list := fun q : Y × ℕ => xs q.1)
      (init := fun q => (Fm.ops (par q.1)).zero)
      (step := fun q s x => (Fm.ops (par q.1)).add s (x.getD q.2 (Fm.ops (par q.1)).zero))
      (hxs.comp_le hY fun _ => le_rfl) (UFam.zeroC hparq fun q => hw q.1) hstep
      ⟨1, fun q i _ => by
        have hval : Fm.valid (par q.1) (((xs q.1).take i).foldl
            (fun s x => (Fm.ops (par q.1)).add s (x.getD q.2 (Fm.ops (par q.1)).zero))
            (Fm.ops (par q.1)).zero) :=
          valid_vEntry q.2 _ fun x hx => hv q.1 x (List.mem_of_mem_take hx)
        have := Fm.len_valid _ _ hval
        have := hw q.1
        dsimp only [S2] at *
        omega⟩
    exact h.congr fun q => rfl
  have hrange : PL sz (fun y => List.range (m y)) encY (encList Turing.MultiTapeTM.encNat) :=
    PL.range' hm fun y => by have := hsz y; nlinarith
  refine (PL.mapW (f := fun y j => vEntry (Fm.ops (par y)) j (xs y)) hrange hentry
    ⟨2, fun y => ?_⟩).congr fun y => (vSum_eq_map _ _ _).symm
  have h1 := UFam.encL_le (p := par y) (l := (List.range (m y)).map fun j => vEntry (Fm.ops (par y)) j (xs y))
    (fun e he => by
      simp only [List.mem_map] at he
      obtain ⟨j, -, rfl⟩ := he
      exact valid_vEntry j _ (hv y))
  simp only [List.length_map, List.length_range] at h1
  have := hsz y
  simp only [UFam.eL] at h1 ⊢
  nlinarith
theorem pregAtN_ls : LS (fun q : PRegsN Fm.R × ℕ × ℕ × ℕ => pregAtN q.1 q.2.1 q.2.2.1 q.2.2.2)
    (encPair (encPR Fm) (encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat))) Fm.eL := by
  have h1 : LS (fun q : PRegsN Fm.R × ℕ × ℕ × ℕ => q.1.getD q.2.1 [])
      (encPair (encPR Fm) (encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat))) (encList (encList Fm.eL)) :=
    (K2.getD_ls []).comp (LS.fst.prod (LS.fst.comp LS.snd))
  have h2 : LS (fun q : PRegsN Fm.R × ℕ × ℕ × ℕ => (q.1.getD q.2.1 []).getD q.2.2.1 [])
      (encPair (encPR Fm) (encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat))) (encList Fm.eL) :=
    (K2.getD_ls []).comp (h1.prod (LS.fst.comp (LS.snd.comp LS.snd)))
  exact ((K2.getD_ls []).comp (h2.prod (LS.snd.comp (LS.snd.comp LS.snd)))).congr fun q => rfl
theorem length_pregAtN_le (r : PRegsN Fm.R) (φ ρ j : ℕ) :
    (Fm.eL (pregAtN r φ ρ j)).length ≤ (encPR Fm r).length := by
  unfold pregAtN
  have h1 := length_getD_le Fm.eL ((r.getD φ []).getD ρ []) j []
  have h2 := length_getD_le (encList Fm.eL) (r.getD φ []) ρ []
  have h3 := length_getD_le (encList (encList Fm.eL)) r φ []
  simp only [encList_nil, List.length_nil, add_zero, UFam.eL, encPR] at h1 h2 h3 ⊢
  omega
open HypRecov.IMPL.ALG in
theorem PL.payRowsW {par : Y → Fm.Par} {l m φ ρ : Y → ℕ} {Us C : Y → List ℕ}
    {pregs : Y → List (PRegsN Fm.R)}
    (hpar : PL sz par encY Fm.encPar) (hl : PL sz l encY Turing.MultiTapeTM.encNat) (hm : PL sz m encY Turing.MultiTapeTM.encNat)
    (hU : PL sz Us encY (encList Turing.MultiTapeTM.encNat)) (hpregs : PL sz pregs encY (encList (encPR Fm)))
    (hC : PL sz C encY (encList Turing.MultiTapeTM.encNat)) (hφ : PL sz φ encY Turing.MultiTapeTM.encNat) (hρ : PL sz ρ encY Turing.MultiTapeTM.encNat)
    (hval : ∀ y, PV Fm (par y) (pregs y)) (hw : ∀ y, wG (l y) ≤ sz y)
    (hr : ∀ y, (d (l y) + 2) * ((d (l y) + 1).bits.length + 2) ≤ sz y)
    (hsz : ∀ y, (d (l y) + 2) * ((m y + 1) * ((m y).bits.length + Fm.w (par y) + 1)) ≤ sz y) :
    PL sz (fun y => (List.range (d (l y) + 1)).map fun j => vSum (Fm.ops (par y)) (m y)
      ((((Us y).zip (pregs y)).filter (fun q => (C y).contains q.1)).map
        (fun q => pregAtN q.2 (φ y) (ρ y) j))) encY (encList Fm.eL) := by
  have hd : PL sz (fun y => d (l y) + 1) encY Turing.MultiTapeTM.encNat :=
    PL.ls (f := fun n : ℕ => n + 1) (LS.add' LS.natOfUnary (LS.const 1)) (PL.dU.comp_le hl hw)
  have hrange : PL sz (fun y => List.range (d (l y) + 1)) encY (encList Turing.MultiTapeTM.encNat) :=
    PL.range' hd fun y => by
      have h := hr y
      have : (d (l y) + 1 + 1) * ((d (l y) + 1).bits.length + 1) ≤
          (d (l y) + 2) * ((d (l y) + 1).bits.length + 2) := Nat.mul_le_mul le_rfl (by omega)
      omega
  let S2 : Y × ℕ → ℕ := fun q => sz q.1
  let E2 := encPair encY Turing.MultiTapeTM.encNat
  have hY : PL S2 (fun q : Y × ℕ => q.1) E2 encY := pl1
  have hzip : PL S2 (fun q : Y × ℕ => (Us q.1).zip (pregs q.1)) E2 (encList (encPair Turing.MultiTapeTM.encNat (encPR Fm))) :=
    PL.ls₂ (f := fun r : List ℕ × List (PRegsN Fm.R) => r.1.zip r.2) LS.zip
      (hU.comp_le hY fun _ => le_rfl) (hpregs.comp_le hY fun _ => le_rfl)
  have hfilt : PL S2 (fun q : Y × ℕ => ((Us q.1).zip (pregs q.1)).filter (fun r => (C q.1).contains r.1))
      E2 (encList (encPair Turing.MultiTapeTM.encNat (encPR Fm))) := by
    have ht : PL (fun r : (Y × ℕ) × (ℕ × PRegsN Fm.R) => S2 r.1) (fun r => (C r.1.1).contains r.2.1)
        (encPair E2 (encPair Turing.MultiTapeTM.encNat (encPR Fm))) encBool :=
      PL.contains' (hC.comp_le (PL.fst' (PL.fst' PL.id)) fun _ => le_rfl) (PL.fst' (PL.snd' PL.id))
    exact PL.filterW hzip ht
  have hmap : PL S2 (fun q : Y × ℕ => (((Us q.1).zip (pregs q.1)).filter
      (fun r => (C q.1).contains r.1)).map (fun r => pregAtN r.2 (φ q.1) (ρ q.1) q.2)) E2
      (encList Fm.eL) := by
    have hf : PL (fun r : (Y × ℕ) × (ℕ × PRegsN Fm.R) => S2 r.1)
        (fun r => pregAtN r.2.2 (φ r.1.1) (ρ r.1.1) r.1.2) (encPair E2 (encPair Turing.MultiTapeTM.encNat (encPR Fm))) Fm.eL :=
      PL.ls (f := fun q : PRegsN Fm.R × ℕ × ℕ × ℕ => pregAtN q.1 q.2.1 q.2.2.1 q.2.2.2)
        (g := fun r : (Y × ℕ) × (ℕ × PRegsN Fm.R) => (r.2.2, φ r.1.1, ρ r.1.1, r.1.2)) pregAtN_ls
        ((PL.snd' (PL.snd' PL.id)).prod (((hφ.comp_le (PL.fst' (PL.fst' PL.id)) fun _ => le_rfl)).prod
          (((hρ.comp_le (PL.fst' (PL.fst' PL.id)) fun _ => le_rfl)).prod (PL.snd' (PL.fst' PL.id)))))
    refine PL.mapW hfilt hf ?_
    obtain ⟨c, hc⟩ := hfilt.length_le
    refine ⟨2 * c, fun q => ?_⟩
    have h1 := length_encList_map_le2 (encPair Turing.MultiTapeTM.encNat (encPR Fm)) Fm.eL
      (fun r => pregAtN r.2 (φ q.1) (ρ q.1) q.2)
      (((Us q.1).zip (pregs q.1)).filter (fun r => (C q.1).contains r.1)) (fun r _ => by
        rw [length_encPair]
        have := length_pregAtN_le r.2 (φ q.1) (ρ q.1) q.2
        omega)
    have := hc q
    dsimp only at this ⊢
    nlinarith
  have hvalid : ∀ q : Y × ℕ, ∀ x ∈ (((Us q.1).zip (pregs q.1)).filter
      (fun r => (C q.1).contains r.1)).map (fun r => pregAtN r.2 (φ q.1) (ρ q.1) q.2),
      ∀ e ∈ x, Fm.valid (par q.1) e := by
    intro q x hx
    simp only [List.mem_map, List.mem_filter] at hx
    obtain ⟨r, ⟨hr, -⟩, rfl⟩ := hx
    exact valid_pregAtN (hval q.1 r.2 (List.of_mem_zip hr).2) _ _ _
  have hsum : PL S2 (fun q : Y × ℕ => vSum (Fm.ops (par q.1)) (m q.1) ((((Us q.1).zip (pregs q.1)).filter
      (fun r => (C q.1).contains r.1)).map (fun r => pregAtN r.2 (φ q.1) (ρ q.1) q.2))) E2 Fm.eL :=
    PL.vSumW (hpar.comp_le hY fun _ => le_rfl) (hm.comp_le hY fun _ => le_rfl) hmap hvalid
      fun q => by
        have := hsz q.1
        dsimp only [S2]
        nlinarith
  refine (PL.mapW hrange hsum ⟨4, fun y => ?_⟩).congr fun y => rfl
  have hb : ∀ x ∈ (List.range (d (l y) + 1)).map (fun j => vSum (Fm.ops (par y)) (m y)
      ((((Us y).zip (pregs y)).filter (fun r => (C y).contains r.1)).map
        (fun r => pregAtN r.2 (φ y) (ρ y) j))),
      (Fm.eL x).length ≤ m y * (2 * Fm.w (par y) + 1) := by
    intro x hx
    simp only [List.mem_map] at hx
    obtain ⟨j, -, rfl⟩ := hx
    have := UFam.encL_le (valid_vSum (Fm := Fm) (par := par y) (m y) _ (hvalid (y, j)))
    rwa [length_vSum'] at this
  have h1 := length_encList_le Fm.eL _ hb
  simp only [List.length_map, List.length_range] at h1
  have h2 := hsz y
  have k1 : 2 * (m y * (2 * Fm.w (par y) + 1)) + 1 ≤
      4 * ((m y + 1) * ((m y).bits.length + Fm.w (par y) + 1)) := by nlinarith
  have k2 : (d (l y) + 1) * (2 * (m y * (2 * Fm.w (par y) + 1)) + 1) ≤
      (d (l y) + 2) * (4 * ((m y + 1) * ((m y).bits.length + Fm.w (par y) + 1))) :=
    Nat.mul_le_mul (by omega) k1
  have k3 : (d (l y) + 2) * (4 * ((m y + 1) * ((m y).bits.length + Fm.w (par y) + 1))) =
      4 * ((d (l y) + 2) * ((m y + 1) * ((m y).bits.length + Fm.w (par y) + 1))) := by ring
  omega
end HypRecov.IMPL.CACHE

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.CACHE
open Turing.MultiTapeTM HypRecov.LS HypRecov.IMPL HypRecov.GF HypRecov.AGM HypRecov.IMPL.AGM
section Facts
variable {R : Type} (O : FOps R)
theorem compRowsPN_eq_zip (p l m : ℕ) (U : List ℕ) (regs : List RegsN) (pregs : List (PRegsN R))
    (C : List ℕ) (φ ρ : ℕ) :
    compRowsPN O p l m U regs pregs C φ ρ = (compRowsN p l U regs C φ ρ).zip
      ((List.range (d l + 1)).map fun j => vSum O m (((U.zip pregs).filter (fun q => C.contains q.1)).map
        (fun q => pregAtN q.2 φ ρ j))) := by
  unfold compRowsPN compRowsN
  rw [List.zip_map']
theorem decLevelN_lt {p N z : ℕ} {r : T3} {i : ℕ} (h : decLevelN p N z r = some i) : i < N := by
  unfold decLevelN at h
  split_ifs at h with h1 h2
  · cases h; exact h2.1
theorem sampDecodePN_some {p N l : ℕ} {s : List Bool} {rows : List (T3 × List R)}
    {r : ℕ × ℕ × List R} (h : sampDecodePN p N l s rows = some r) :
    r.1 < N ∧ r.2.1 < pm p ∧ ∃ x ∈ rows, r.2.2 = x.2 := by
  unfold sampDecodePN at h
  obtain ⟨x, hx, hr⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.mp hr
  exact ⟨decLevelN_lt hi, Nat.mod_lt _ (pm_pos p), x, hx, rfl⟩
theorem repDecodePN_some {p N l B : ℕ} {seeds : List (List Bool)} {rows : ℕ → List (T3 × List R)}
    {r : ℕ × ℕ × List R} (h : repDecodePN p N l B seeds rows = some r) :
    r.1 < N ∧ r.2.1 < pm p ∧ ∃ ρ, ∃ x ∈ rows ρ, r.2.2 = x.2 := by
  unfold repDecodePN at h
  obtain ⟨ρ, -, hr⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨h1, h2, x, hx, h3⟩ := sampDecodePN_some hr
  exact ⟨h1, h2, ρ, x, hx, h3⟩
theorem compRowsPN_pay_len {p l m : ℕ} {U : List ℕ} {regs : List RegsN} {pregs : List (PRegsN R)}
    {C : List ℕ} {φ ρ : ℕ} {x : T3 × List R} (hx : x ∈ compRowsPN O p l m U regs pregs C φ ρ) :
    x.2.length = m := by
  rw [compRowsPN_eq_zip] at hx
  have := (List.of_mem_zip hx).2
  simp only [List.mem_map] at this
  obtain ⟨j, -, hj⟩ := this
  rw [← hj, length_vSum']
theorem compQueryPN_some {p n l B m : ℕ} {U : List ℕ} {seeds : List (List (List Bool))}
    {regs : List RegsN} {pregs : List (PRegsN R)} {φ : ℕ} {C : List ℕ} {e : (ℕ × ℕ) × ℕ × List R}
    (h : compQueryPN O p n l B m U seeds regs pregs φ C = some e) :
    e.1.1 < n ∧ e.1.2 < n ∧ e.2.1 < pm p ∧ ∃ ρ, ∃ x ∈ compRowsPN O p l m U regs pregs C φ ρ,
      e.2.2 = x.2 ∨ e.2.2 = vNeg O x.2 := by
  unfold compQueryPN at h
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨h1, h2, ρ, x, hx, h3⟩ := repDecodePN_some hr
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; simp at h1
    · exact h0
  have hdiv : r.1 / n < n := Nat.div_lt_of_lt_mul (by simpa using h1)
  refine ⟨hdiv, Nat.mod_lt _ hn, ?_, ρ, x, hx, ?_⟩
  · dsimp only
    split_ifs
    · exact h2
    · exact Nat.mod_lt _ (pm_pos p)
  · dsimp only
    split_ifs
    · exact Or.inl h3
    · exact Or.inr (by rw [h3])
theorem compQueryPN_len {p n l B m : ℕ} {U : List ℕ} {seeds : List (List (List Bool))}
    {regs : List RegsN} {pregs : List (PRegsN R)} {φ : ℕ} {C : List ℕ} {e : (ℕ × ℕ) × ℕ × List R}
    (h : compQueryPN O p n l B m U seeds regs pregs φ C = some e) : e.2.2.length = m := by
  obtain ⟨-, -, -, ρ, x, hx, h3⟩ := compQueryPN_some O h
  have hx' : x.2.length = m := compRowsPN_pay_len O hx
  rcases h3 with h3 | h3
  · rw [h3, hx']
  · rw [h3, vNeg, List.length_map, hx']
end Facts
theorem compRowsPN_pay_valid {Fm : UFam} {par : Fm.Par} {p l m : ℕ} {U : List ℕ}
    {regs : List RegsN} {pregs : List (PRegsN Fm.R)} {C : List ℕ} {φ ρ : ℕ} {x : T3 × List Fm.R}
    (hv : PV Fm par pregs) (hx : x ∈ compRowsPN (Fm.ops par) p l m U regs pregs C φ ρ) :
    ∀ a ∈ x.2, Fm.valid par a := by
  rw [compRowsPN_eq_zip] at hx
  have := (List.of_mem_zip hx).2
  simp only [List.mem_map] at this
  obtain ⟨j, -, hj⟩ := this
  rw [← hj]
  refine valid_vSum _ _ fun y hy => ?_
  simp only [List.mem_map, List.mem_filter] at hy
  obtain ⟨r, ⟨hr, -⟩, rfl⟩ := hy
  exact valid_pregAtN (hv r.2 (List.of_mem_zip hr).2) _ _ _
theorem compQueryPN_valid {Fm : UFam} {par : Fm.Par} {p n l B m : ℕ} {U : List ℕ}
    {seeds : List (List (List Bool))} {regs : List RegsN} {pregs : List (PRegsN Fm.R)} {φ : ℕ}
    {C : List ℕ} {e : (ℕ × ℕ) × ℕ × List Fm.R} (hv : PV Fm par pregs)
    (h : compQueryPN (Fm.ops par) p n l B m U seeds regs pregs φ C = some e) :
    ∀ a ∈ e.2.2, Fm.valid par a := by
  obtain ⟨-, -, -, ρ, x, hx, h3⟩ := compQueryPN_some _ h
  have hx' : ∀ a ∈ x.2, Fm.valid par a := compRowsPN_pay_valid hv hx
  rcases h3 with h3 | h3
  · rw [h3]; exact hx'
  · rw [h3]; exact valid_vNeg _ hx'
variable {Fm : UFam} {Y : Type} {sz : Y → ℕ} {encY : Y ↪ List Bool}
abbrev encRow (Fm : UFam) : T3 × List Fm.R ↪ List Bool := encPair encT3 Fm.eL
abbrev encAns (Fm : UFam) : ℕ × ℕ × List Fm.R ↪ List Bool := encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat Fm.eL)
abbrev encRec (Fm : UFam) : (ℕ × ℕ) × ℕ × List Fm.R ↪ List Bool :=
  encPair (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat) (encPair Turing.MultiTapeTM.encNat Fm.eL)
open HypRecov.IMPL.ALG in
theorem PL.compRowsPNW {par : Y → Fm.Par} {p l m φ ρ : Y → ℕ} {Us C : Y → List ℕ}
    {regs : Y → List RegsN} {pregs : Y → List (PRegsN Fm.R)}
    (hpar : PL sz par encY Fm.encPar) (hp : PL sz p encY Turing.MultiTapeTM.encNat) (hl : PL sz l encY Turing.MultiTapeTM.encNat)
    (hm : PL sz m encY Turing.MultiTapeTM.encNat) (hU : PL sz Us encY (encList Turing.MultiTapeTM.encNat))
    (hregs : PL sz regs encY (encList encRegs)) (hpregs : PL sz pregs encY (encList (encPR Fm)))
    (hC : PL sz C encY (encList Turing.MultiTapeTM.encNat)) (hφ : PL sz φ encY Turing.MultiTapeTM.encNat) (hρ : PL sz ρ encY Turing.MultiTapeTM.encNat)
    (hval : ∀ y, PV Fm (par y) (pregs y)) (hw : ∀ y, wG (l y) ≤ sz y)
    (hr : ∀ y, (d (l y) + 2) * ((d (l y) + 1).bits.length + (Turing.MultiTapeTM.encNat (p y)).length + 2) ≤ sz y)
    (hsz : ∀ y, (d (l y) + 2) * ((m y + 1) * ((m y).bits.length + Fm.w (par y) + 1)) ≤ sz y) :
    PL sz (fun y => compRowsPN (Fm.ops (par y)) (p y) (l y) (m y) (Us y) (regs y) (pregs y) (C y) (φ y)
      (ρ y)) encY (encList (encRow Fm)) := by
  have h1 := compRowsN_w hp hl hU hregs hC hφ hρ hw hr
  have h2 := PL.payRowsW hpar hl hm hU hpregs hC hφ hρ hval hw
    (fun y => by have := hr y; nlinarith) hsz
  exact (PL.ls₂ (f := fun r : List T3 × List (List Fm.R) => r.1.zip r.2) LS.zip h1 h2).congr
    fun y => (compRowsPN_eq_zip _ _ _ _ _ _ _ _ _ _).symm
open HypRecov.IMPL.ALG in
theorem PL.sampDecodePNW {p N l : Y → ℕ} {s : Y → List Bool} {rows : Y → List (T3 × List Fm.R)}
    (hp : PL sz p encY Turing.MultiTapeTM.encNat) (hN : PL sz N encY Turing.MultiTapeTM.encNat) (hl : PL sz l encY Turing.MultiTapeTM.encNat)
    (hs : PL sz s encY eB) (hrows : PL sz rows encY (encList (encRow Fm)))
    (hw : ∀ y, wG (l y) ≤ sz y) :
    PL sz (fun y => sampDecodePN (p y) (N y) (l y) (s y) (rows y)) encY (encOption (encAns Fm)) := by
  have hz := seedZ_w hl hs hw
  let S2 : Y × (T3 × List Fm.R) → ℕ := fun q => sz q.1
  let E2 := encPair encY (encRow Fm)
  have hY : PL S2 (fun q : Y × (T3 × List Fm.R) => q.1) E2 encY := pl1
  have hdl : PL S2 (fun q : Y × (T3 × List Fm.R) => decLevelN (p q.1) (N q.1) (seedZ (l q.1) (s q.1)) q.2.1)
      E2 (encOption Turing.MultiTapeTM.encNat) :=
    PL.ls (f := fun q : ℕ × ℕ × ℕ × T3 => decLevelN q.1 q.2.1 q.2.2.1 q.2.2.2)
      (g := fun q : Y × (T3 × List Fm.R) => (p q.1, N q.1, seedZ (l q.1) (s q.1), q.2.1)) decLevelN_ls
      ((hp.comp_le hY fun _ => le_rfl).prod ((hN.comp_le hY fun _ => le_rfl).prod
        ((hz.comp_le hY fun _ => le_rfl).prod (PL.fst' pl2))))
  have hmod : PL S2 (fun q : Y × (T3 × List Fm.R) => q.2.1.1 % pm (p q.1)) E2 Turing.MultiTapeTM.encNat :=
    PL.ls (f := fun r : ℕ × ℕ => r.2 % pm r.1) ls_pmMod
      ((hp.comp_le hY fun _ => le_rfl).prod (PL.fst' (PL.fst' pl2)))
  have hf : PL S2 (fun q : Y × (T3 × List Fm.R) =>
      (decLevelN (p q.1) (N q.1) (seedZ (l q.1) (s q.1)) q.2.1).map
        (fun i => (i, q.2.1.1 % pm (p q.1), q.2.2))) E2 (encOption (encAns Fm)) :=
    (PL.ite (PL.isSome' hdl) (PL.some' ((PL.getD' 0 hdl).prod (hmod.prod (PL.snd' pl2))))
      (PL.const none)).congr fun q => by rw [optionMap_eq _ _ 0]
  exact (PL.findSomeW (f := fun y (r : T3 × List Fm.R) =>
    (decLevelN (p y) (N y) (seedZ (l y) (s y)) r.1).map (fun i => (i, r.1.1 % pm (p y), r.2)))
    hrows hf).congr fun y => rfl
open HypRecov.IMPL.ALG in
theorem PL.repDecodePNW {p N l B : Y → ℕ} {seeds : Y → List (List Bool)}
    {rows : Y → ℕ → List (T3 × List Fm.R)}
    (hp : PL sz p encY Turing.MultiTapeTM.encNat) (hN : PL sz N encY Turing.MultiTapeTM.encNat) (hl : PL sz l encY Turing.MultiTapeTM.encNat)
    (hB : PL sz B encY Turing.MultiTapeTM.encNat) (hseeds : PL sz seeds encY (encList eB))
    (hrows : PL (fun q : Y × ℕ => sz q.1) (fun q => rows q.1 q.2) (encPair encY Turing.MultiTapeTM.encNat)
      (encList (encRow Fm)))
    (hw : ∀ y, wG (l y) ≤ sz y) (hBr : ∀ y, (B y + 1) * ((B y).bits.length + 1) ≤ sz y) :
    PL sz (fun y => repDecodePN (p y) (N y) (l y) (B y) (seeds y) (rows y)) encY
      (encOption (encAns Fm)) := by
  have hrange : PL sz (fun y => List.range (B y)) encY (encList Turing.MultiTapeTM.encNat) := PL.range' hB hBr
  let S2 : Y × ℕ → ℕ := fun q => sz q.1
  have hY : PL S2 (fun q : Y × ℕ => q.1) (encPair encY Turing.MultiTapeTM.encNat) encY := pl1
  have hsd : PL S2 (fun q : Y × ℕ => (seeds q.1).getD q.2 []) (encPair encY Turing.MultiTapeTM.encNat) eB :=
    PL.ls (f := fun r : List (List Bool) × ℕ => r.1.getD r.2 [])
      (g := fun q : Y × ℕ => (seeds q.1, q.2)) (K2.getD_ls [])
      ((hseeds.comp_le hY fun _ => le_rfl).prod pl2)
  have hf : PL S2 (fun q : Y × ℕ => sampDecodePN (p q.1) (N q.1) (l q.1) ((seeds q.1).getD q.2 [])
      (rows q.1 q.2)) (encPair encY Turing.MultiTapeTM.encNat) (encOption (encAns Fm)) :=
    PL.sampDecodePNW (hp.comp_le hY fun _ => le_rfl) (hN.comp_le hY fun _ => le_rfl)
      (hl.comp_le hY fun _ => le_rfl) hsd hrows fun q => hw q.1
  exact PL.findSomeW (f := fun y ρ => sampDecodePN (p y) (N y) (l y) ((seeds y).getD ρ []) (rows y ρ))
    hrange hf
def qBud (Fm : UFam) (par : Fm.Par) (l m : ℕ) : ℕ :=
  (d l + 2) * ((m + 1) * (m.bits.length + Fm.w par + (Fm.encPar par).length + 1))
open HypRecov.IMPL.ALG in
theorem PL.compQueryPNW {par : Y → Fm.Par} {p n l B m φ : Y → ℕ} {Us C : Y → List ℕ}
    {seeds : Y → List (List (List Bool))} {regs : Y → List RegsN} {pregs : Y → List (PRegsN Fm.R)}
    (hpar : PL sz par encY Fm.encPar) (hp : PL sz p encY Turing.MultiTapeTM.encNat) (hn : PL sz n encY Turing.MultiTapeTM.encNat)
    (hl : PL sz l encY Turing.MultiTapeTM.encNat) (hB : PL sz B encY Turing.MultiTapeTM.encNat) (hm : PL sz m encY Turing.MultiTapeTM.encNat)
    (hU : PL sz Us encY (encList Turing.MultiTapeTM.encNat)) (hseeds : PL sz seeds encY encSeeds)
    (hregs : PL sz regs encY (encList encRegs)) (hpregs : PL sz pregs encY (encList (encPR Fm)))
    (hφ : PL sz φ encY Turing.MultiTapeTM.encNat) (hC : PL sz C encY (encList Turing.MultiTapeTM.encNat))
    (hval : ∀ y, PV Fm (par y) (pregs y)) (hw : ∀ y, wG (l y) ≤ sz y)
    (hBr : ∀ y, (B y + 1) * ((B y).bits.length + 1) ≤ sz y)
    (hr : ∀ y, (d (l y) + 2) * ((d (l y) + 1).bits.length + (Turing.MultiTapeTM.encNat (p y)).length + 2) ≤ sz y)
    (hsz : ∀ y, qBud Fm (par y) (l y) (m y) ≤ sz y) :
    PL sz (fun y => compQueryPN (Fm.ops (par y)) (p y) (n y) (l y) (B y) (m y) (Us y) (seeds y)
      (regs y) (pregs y) (φ y) (C y)) encY (encOption (encRec Fm)) := by
  have hsz' : ∀ y, (d (l y) + 2) * ((m y + 1) * ((m y).bits.length + Fm.w (par y) + 1)) ≤ sz y :=
    fun y => by
      have := hsz y; unfold qBud at this
      have : (m y + 1) * ((m y).bits.length + Fm.w (par y) + 1) ≤
          (m y + 1) * ((m y).bits.length + Fm.w (par y) + (Fm.encPar (par y)).length + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      have := Nat.mul_le_mul_left (d (l y) + 2) this
      omega
  have hwF : ∀ y, Fm.w (par y) ≤ sz y := fun y => by
    have a2 : (m y).bits.length + Fm.w (par y) + 1 ≤ (m y + 1) * ((m y).bits.length + Fm.w (par y) + 1) :=
      Nat.le_mul_of_pos_left _ (by omega)
    have a3 : (m y + 1) * ((m y).bits.length + Fm.w (par y) + 1) ≤
        (d (l y) + 2) * ((m y + 1) * ((m y).bits.length + Fm.w (par y) + 1)) :=
      Nat.le_mul_of_pos_left _ (by omega)
    have := hsz' y
    omega
  let S2 : Y × ℕ → ℕ := fun q => sz q.1
  have hY : PL S2 (fun q : Y × ℕ => q.1) (encPair encY Turing.MultiTapeTM.encNat) encY := pl1
  have hrows : PL S2 (fun q : Y × ℕ => compRowsPN (Fm.ops (par q.1)) (p q.1) (l q.1) (m q.1) (Us q.1)
      (regs q.1) (pregs q.1) (C q.1) (φ q.1) q.2) (encPair encY Turing.MultiTapeTM.encNat) (encList (encRow Fm)) :=
    PL.compRowsPNW (hpar.comp_le hY fun _ => le_rfl) (hp.comp_le hY fun _ => le_rfl)
      (hl.comp_le hY fun _ => le_rfl) (hm.comp_le hY fun _ => le_rfl) (hU.comp_le hY fun _ => le_rfl)
      (hregs.comp_le hY fun _ => le_rfl) (hpregs.comp_le hY fun _ => le_rfl)
      (hC.comp_le hY fun _ => le_rfl) (hφ.comp_le hY fun _ => le_rfl) pl2
      (fun q => hval q.1) (fun q => hw q.1) (fun q => hr q.1) (fun q => hsz' q.1)
  have hsd : PL sz (fun y => (seeds y).getD (φ y) []) encY (encList eB) :=
    PL.ls (f := fun r : List (List (List Bool)) × ℕ => r.1.getD r.2 [])
      (g := fun y => (seeds y, φ y)) (K2.getD_ls []) (hseeds.prod hφ)
  have hrep := PL.repDecodePNW
    (rows := fun y ρ => compRowsPN (Fm.ops (par y)) (p y) (l y) (m y) (Us y) (regs y) (pregs y) (C y)
      (φ y) ρ) hp (PL.natMul' hn hn) hl hB hsd hrows hw hBr
  have hget := PL.getD' ((0 : ℕ), (0 : ℕ), ([] : List Fm.R)) hrep
  set g := fun y => (repDecodePN (p y) (n y * n y) (l y) (B y) ((seeds y).getD (φ y) [])
    (fun ρ => compRowsPN (Fm.ops (par y)) (p y) (l y) (m y) (Us y) (regs y) (pregs y) (C y) (φ y) ρ)).getD
    ((0 : ℕ), (0 : ℕ), ([] : List Fm.R)) with hg
  have hgv : ∀ y, (∀ a ∈ (g y).2.2, Fm.valid (par y) a) ∧ (g y).2.2.length ≤ m y := by
    intro y
    simp only [hg]
    cases hr' : repDecodePN (p y) (n y * n y) (l y) (B y) ((seeds y).getD (φ y) [])
      (fun ρ => compRowsPN (Fm.ops (par y)) (p y) (l y) (m y) (Us y) (regs y) (pregs y) (C y) (φ y) ρ) with
    | none => simp
    | some r =>
      obtain ⟨-, -, ρ, x, hx, h3⟩ := repDecodePN_some hr'
      simp only [Option.getD_some, h3]
      exact ⟨compRowsPN_pay_valid (hval y) hx, (compRowsPN_pay_len _ hx).le⟩
  have hdm : PL sz (fun y => ((g y).1 / n y, (g y).1 % n y)) encY (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat) :=
    PL.ls (f := fun q : ℕ × ℕ => (q.1 / q.2, q.1 % q.2)) (g := fun y => ((g y).1, n y)) LS.natDivMod
      ((PL.fst' hget).prod hn)
  have hneg : PL sz (fun y => vNeg (Fm.ops (par y)) (g y).2.2) encY Fm.eL := by
    have hv := PL.snd' (PL.snd' hget)
    refine (PL.mapW (f := fun y a => (Fm.ops (par y)).neg a) hv
      (UFam.negC (hpar.comp_le pl1 fun _ => le_rfl) pl2 fun q => hwF q.1) ⟨3, fun y => ?_⟩).congr
      fun y => rfl
    have h1 := UFam.encL_le (valid_vNeg (Fm := Fm) (par := par y) _ (hgv y).1)
    rw [vNeg, List.length_map] at h1
    have h2 := Nat.mul_le_mul_right (2 * Fm.w (par y) + 1) (hgv y).2
    have h3 := hsz' y
    have b1 : m y * (2 * Fm.w (par y) + 1) ≤ 2 * ((m y + 1) * ((m y).bits.length + Fm.w (par y) + 1)) := by
      nlinarith
    have a3 : (m y + 1) * ((m y).bits.length + Fm.w (par y) + 1) ≤
        (d (l y) + 2) * ((m y + 1) * ((m y).bits.length + Fm.w (par y) + 1)) :=
      Nat.le_mul_of_pos_left _ (by omega)
    simp only [UFam.eL] at h1 ⊢
    show (encList Fm.encR (List.map (Fm.ops (par y)).neg (g y).2.2)).length ≤ _
    omega
  have hpm : PL sz (fun y => (pm (p y) - (g y).2.1) % pm (p y)) encY Turing.MultiTapeTM.encNat :=
    PL.ls (f := fun r : ℕ × ℕ => r.2 % pm r.1) ls_pmMod
      (hp.prod (PL.natSub' (PL.ls ls_pm hp) (PL.fst' (PL.snd' hget))))
  have hval' : PL sz (fun y => if (C y).contains ((g y).1 / n y) then ((g y).2.1, (g y).2.2)
      else ((pm (p y) - (g y).2.1) % pm (p y), vNeg (Fm.ops (par y)) (g y).2.2)) encY
      (encPair Turing.MultiTapeTM.encNat Fm.eL) :=
    PL.ite (PL.contains' hC (PL.fst' hdm)) (PL.snd' hget) (hpm.prod hneg)
  refine (PL.ite (PL.isSome' hrep) (PL.some' (hdm.prod hval')) (PL.const none)).congr fun y => ?_
  unfold compQueryPN
  rw [optionMap_eq _ _ ((0 : ℕ), (0 : ℕ), ([] : List Fm.R))]
end HypRecov.IMPL.CACHE

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.CACHE
open Turing.MultiTapeTM HypRecov.LS HypRecov.IMPL HypRecov.GF HypRecov.AGM HypRecov.IMPL.AGM
theorem length_forestDecodePN_le {R : Type} (O : FOps R) (p n l L B m : ℕ) (U : List ℕ)
    (seeds : List (List (List Bool))) (regs : List RegsN) (pregs : List (PRegsN R)) :
    (forestDecodePN O p n l L B m U seeds regs pregs).length ≤ L * U.length :=
  length_forestG_le U L _
theorem forestDecodePN_facts {R : Type} (O : FOps R) (p n l L B m : ℕ) (U : List ℕ)
    (seeds : List (List (List Bool))) (regs : List RegsN) (pregs : List (PRegsN R))
    (e : (ℕ × ℕ) × ℕ × List R) (he : e ∈ forestDecodePN O p n l L B m U seeds regs pregs) :
    e.1.1 < n ∧ e.1.2 < n ∧ e.2.1 < pm p ∧ e.2.2.length = m := by
  obtain ⟨φ, C, hC⟩ := mem_forestG he
  obtain ⟨h1, h2, h3, -⟩ := compQueryPN_some O hC
  exact ⟨h1, h2, h3, compQueryPN_len O hC⟩
theorem forestDecodePN_valid {Fm : UFam} {par : Fm.Par} (p n l L B m : ℕ) (U : List ℕ)
    (seeds : List (List (List Bool))) (regs : List RegsN) (pregs : List (PRegsN Fm.R))
    (hv : PV Fm par pregs) (e : (ℕ × ℕ) × ℕ × List Fm.R)
    (he : e ∈ forestDecodePN (Fm.ops par) p n l L B m U seeds regs pregs) :
    ∀ a ∈ e.2.2, Fm.valid par a := by
  obtain ⟨φ, C, hC⟩ := mem_forestG he
  exact compQueryPN_valid hv hC
def fdBud (Fm : UFam) (par : Fm.Par) (p n l L B m : ℕ) (U : List ℕ) : ℕ :=
  wG l + (B + 1) * (B.bits.length + 1) + (d l + 2) * ((d l + 1).bits.length + (Turing.MultiTapeTM.encNat p).length + 2) +
    qBud Fm par l m + (L + 1) * (L.bits.length + 1) +
    (L + 1) * (U.length + 1) * ((Turing.MultiTapeTM.encNat n).length + 2 * (Turing.MultiTapeTM.encNat p).length + m * (2 * Fm.w par + 1) + 2)
variable {Fm : UFam} {Y : Type} {sz : Y → ℕ} {encY : Y ↪ List Bool}
open HypRecov.IMPL.ALG in
theorem PL.forestDecodePNW {par : Y → Fm.Par} {p n l L B m : Y → ℕ} {Us : Y → List ℕ}
    {seeds : Y → List (List (List Bool))} {regs : Y → List RegsN} {pregs : Y → List (PRegsN Fm.R)}
    (hpar : PL sz par encY Fm.encPar) (hp : PL sz p encY Turing.MultiTapeTM.encNat) (hn : PL sz n encY Turing.MultiTapeTM.encNat)
    (hl : PL sz l encY Turing.MultiTapeTM.encNat) (hL : PL sz L encY Turing.MultiTapeTM.encNat) (hB : PL sz B encY Turing.MultiTapeTM.encNat)
    (hm : PL sz m encY Turing.MultiTapeTM.encNat) (hU : PL sz Us encY (encList Turing.MultiTapeTM.encNat))
    (hseeds : PL sz seeds encY encSeeds) (hregs : PL sz regs encY (encList encRegs))
    (hpregs : PL sz pregs encY (encList (encPR Fm)))
    (hval : ∀ y, PV Fm (par y) (pregs y)) (hUn : ∀ y, ∀ u ∈ Us y, u ≤ n y)
    (hsz : ∀ y, fdBud Fm (par y) (p y) (n y) (l y) (L y) (B y) (m y) (Us y) ≤ sz y) :
    PL sz (fun y => forestDecodePN (Fm.ops (par y)) (p y) (n y) (l y) (L y) (B y) (m y) (Us y)
      (seeds y) (regs y) (pregs y)) encY (encList (encRec Fm)) := by
  let Z := Y × ℕ × List ℕ
  have hY : PL (fun z : Z => sz z.1) (fun z : Z => z.1) (encPair encY (encPair Turing.MultiTapeTM.encNat (encList Turing.MultiTapeTM.encNat)))
      encY := pl1
  have pb : ∀ {β : Type} {e : β ↪ List Bool} {f : Y → β}, PL sz f encY e →
      PL (fun z : Z => sz z.1) (fun z : Z => f z.1) (encPair encY (encPair Turing.MultiTapeTM.encNat (encList Turing.MultiTapeTM.encNat))) e :=
    fun h => h.comp_le hY fun _ => le_rfl
  have hq : PL (fun z : Z => sz z.1) (fun z : Z => compQueryPN (Fm.ops (par z.1)) (p z.1) (n z.1) (l z.1)
      (B z.1) (m z.1) (Us z.1) (seeds z.1) (regs z.1) (pregs z.1) z.2.1 z.2.2)
      (encPair encY (encPair Turing.MultiTapeTM.encNat (encList Turing.MultiTapeTM.encNat))) (encOption (encRec Fm)) :=
    PL.compQueryPNW (pb hpar) (pb hp) (pb hn) (pb hl) (pb hB) (pb hm) (pb hU) (pb hseeds) (pb hregs)
      (pb hpregs) (PL.fst' pl2) (PL.snd' pl2) (fun z => hval z.1)
      (fun z => by have := hsz z.1; unfold fdBud at this; omega)
      (fun z => by have := hsz z.1; unfold fdBud at this; omega)
      (fun z => by have := hsz z.1; unfold fdBud at this; omega)
      (fun z => by have := hsz z.1; unfold fdBud at this; omega)
  refine (PL.forestGW (encA := encPair Turing.MultiTapeTM.encNat Fm.eL) (M := n)
    (Rb := fun y => 2 * (Turing.MultiTapeTM.encNat (p y)).length + m y * (2 * Fm.w (par y) + 1) + 1)
    (q := fun y φ C => compQueryPN (Fm.ops (par y)) (p y) (n y) (l y) (B y) (m y) (Us y) (seeds y)
      (regs y) (pregs y) φ C) hU hL hq hUn ?_ ?_ ?_).congr fun y => rfl
  · intro y φ C o ho
    obtain ⟨h1, h2, h3, -⟩ := compQueryPN_some _ ho
    have h4 := compQueryPN_len _ ho
    have h5 := UFam.encL_le (compQueryPN_valid (hval y) ho)
    have h6 := FLOW.length_bits_le_of_le' (le_of_lt_pm h3)
    refine ⟨h1.le, h2.le, ?_⟩
    rw [length_encPair]
    rw [h4] at h5
    simp only [encNat_apply, UFam.eL] at *
    omega
  · intro y
    have := hsz y
    unfold fdBud at this
    have e1 : (L y + 1) * ((Us y).length + 1) * ((Turing.MultiTapeTM.encNat (n y)).length +
        (2 * (Turing.MultiTapeTM.encNat (p y)).length + m y * (2 * Fm.w (par y) + 1) + 1) + 1) =
        (L y + 1) * ((Us y).length + 1) * ((Turing.MultiTapeTM.encNat (n y)).length + 2 * (Turing.MultiTapeTM.encNat (p y)).length +
          m y * (2 * Fm.w (par y) + 1) + 2) := by ring
    omega
  · intro y
    have := hsz y
    unfold fdBud at this
    omega
end HypRecov.IMPL.CACHE

end



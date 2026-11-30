-- Prove2me | Definitions.hex_e6.hex_0c.Def_HRC_IMPL3
-- name    : HRC_IMPL3
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T19:32:49.384131+00:00
-- url     : https://prove2.me/theorems/e60c799f-63cc-5ac1-8725-3ff1c658deb4
-- title:
--   Hypergraph recovery library, part IMPL3 (IMPL)
-- statement:
--   Part `HRC_IMPL3` of the Lean library behind the formalization of the main theorem (Theorem 1.1) of *Hypergraph Recovery from Anonymous Projection Streams* (Zhang, Chen, Shen; STOC 2027). The library implements the paper's linear sketches and decoders as explicit, computable algorithms on lists, bits and naturals, and proves their correctness, resource bounds and success probabilities. This file contains only definitions and fully proved lemmas (no axioms, no `sorry`).
--
--   Modules contained in this part, in dependency order (each in its own `section`):
--
--   - `Solutions.IMPL.FLOW.CS`: Sized calculus `CS`: polynomial time, space linear in `Φ a + |encIn a|`
--
--   - `Solutions.IMPL.Calc`: IMPL calculus: polynomial time, space linear in an explicit measure
--
--   It builds on the parts `HRC_LS4`.
-- source:
--   Zhang–Chen–Shen, Hypergraph Recovery from Anonymous Projection Streams, STOC 2027 #167, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/167.pdf;

import Definitions.hex_b0.hex_a7.Def_HRC_LS4

section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.FLOW
open Turing.MultiTapeTM HypRecov.LS
variable {α β γ δ π α' β' : Type}
def CS (Φ : α → ℕ) (f : α → β) (encIn : α ↪ List Bool) (encOut : β ↪ List Bool) : Prop :=
  ∃ d, ComputableInO f encIn encOut (fun a => (Φ a + (encIn a).length + 1) ^ d)
    (fun a => Φ a + (encIn a).length + 1)
theorem CS.contract {Φ : α → ℕ} {f : α → β} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    (h : CS Φ f encIn encOut) : ∃ c d, ComputableInO f encIn encOut
      (fun a => c * (Φ a + (encIn a).length + 1) ^ d) (fun a => c * (Φ a + (encIn a).length + 1)) := by
  obtain ⟨d, h⟩ := h
  exact ⟨1, d, by simpa using h⟩
section
variable {Φ : α → ℕ} {encIn : α ↪ List Bool}
theorem polyB_tot_pow (Φ : α → ℕ) (encIn : α ↪ List Bool) (d : ℕ) :
    PolyBounded (fun a => Φ a + (encIn a).length) (fun a => (Φ a + (encIn a).length + 1) ^ d) :=
  PolyBounded.of_forall_le 1 d (fun _ => by simp)
theorem linB_tot_succ : LinB (fun a => Φ a + (encIn a).length) (fun a => Φ a + (encIn a).length + 1) :=
  ⟨1, fun _ => by dsimp only; omega⟩
theorem linB_tot_len : LinB (fun a => Φ a + (encIn a).length) (fun a => (encIn a).length) :=
  ⟨1, fun _ => by dsimp only; omega⟩
theorem linB_tot_Φ : LinB (fun a => Φ a + (encIn a).length) Φ :=
  ⟨1, fun _ => by dsimp only; omega⟩
variable {encOut : β ↪ List Bool} {f : α → β}
theorem CS.of_poly {T S : α → ℕ} (h : ComputableInO f encIn encOut T S)
    (hT : PolyBounded (fun a => Φ a + (encIn a).length) T)
    (hS : LinB (fun a => Φ a + (encIn a).length) S) : CS Φ f encIn encOut := by
  obtain ⟨c, d, hc⟩ := hT.exists_le
  obtain ⟨k, hk⟩ := hS
  exact ⟨d, h.mono (c + k)
    (fun a => (hc a).trans (Nat.mul_le_mul (by omega) (by omega)))
    (fun a => (hk a).trans (Nat.mul_le_mul (by omega) (by dsimp only; omega)))⟩
theorem CS.length_le (h : CS Φ f encIn encOut) :
    LinB (fun a => Φ a + (encIn a).length) (fun a => (encOut (f a)).length) := by
  obtain ⟨d, c, -, hl⟩ := h
  exact ⟨2 * c, fun a => by have := hl a; nlinarith⟩
theorem CS.mono {Φ' : α → ℕ} (h : CS Φ f encIn encOut)
    (hΦ : LinB (fun a => Φ' a + (encIn a).length) Φ) : CS Φ' f encIn encOut := by
  obtain ⟨d, h⟩ := h
  have hl : LinB (fun a => Φ' a + (encIn a).length) (fun a => Φ a + (encIn a).length + 1) :=
    (hΦ.add linB_tot_len).add (LinB.const 1)
  exact CS.of_poly h (hl.poly.pow d) hl
theorem CS.of_LS (h : LS f encIn encOut) : CS Φ f encIn encOut := by
  obtain ⟨d, h⟩ := h
  exact CS.of_poly h ((linB_tot_len.add (LinB.const 1)).poly.pow d) (linB_tot_len.add (LinB.const 1))
theorem CS.toLS (h : CS (fun _ => 0) f encIn encOut) : LS f encIn encOut := by
  obtain ⟨d, h⟩ := h
  exact ⟨d, by simpa using h⟩
theorem CS.comp {g : δ → α} {encD : δ ↪ List Bool}
    {Ψ : δ → ℕ} (hf : CS Φ f encIn encOut) (hg : CS Ψ g encD encIn)
    (hΦ : LinB (fun a => Ψ a + (encD a).length) (fun a => Φ (g a))) :
    CS Ψ (fun a => f (g a)) encD encOut := by
  have hl := hg.length_le
  obtain ⟨d₁, hg'⟩ := hg
  obtain ⟨d₂, hf'⟩ := hf
  have hm : LinB (fun a => Ψ a + (encD a).length) (fun a => Φ (g a) + (encIn (g a)).length + 1) :=
    (hΦ.add hl).add (LinB.const 1)
  exact CS.of_poly (hf'.comp hg') ((polyB_tot_pow Ψ encD d₁).add (hm.poly.pow d₂))
    (linB_tot_succ.add hm)
theorem LS.compCS {g : δ → α} {encD : δ ↪ List Bool} {Ψ : δ → ℕ}
    (hf : LS f encIn encOut) (hg : CS Ψ g encD encIn) : CS Ψ (fun a => f (g a)) encD encOut :=
  CS.comp (Φ := fun _ => 0) (CS.of_LS hf) hg (LinB.const 0)
theorem CS.prod {enc₂ : γ ↪ List Bool} {g : α → γ} (hf : CS Φ f encIn encOut)
    (hg : CS Φ g encIn enc₂) : CS Φ (fun a => (f a, g a)) encIn (encPair encOut enc₂) := by
  obtain ⟨d₁, hf'⟩ := hf
  obtain ⟨d₂, hg'⟩ := hg
  exact CS.of_poly (hf'.prod hg') ((polyB_tot_pow Φ encIn d₁).add (polyB_tot_pow Φ encIn d₂))
    (linB_tot_succ.add linB_tot_succ)
theorem CS.ite {c : α → Bool} {g : α → β} (hc : CS Φ c encIn encBool) (hf : CS Φ f encIn encOut)
    (hg : CS Φ g encIn encOut) : CS Φ (fun a => if c a then f a else g a) encIn encOut := by
  obtain ⟨d₀, hc'⟩ := hc
  obtain ⟨d₁, hf'⟩ := hf
  obtain ⟨d₂, hg'⟩ := hg
  refine CS.of_poly (hc'.ite hf' hg') ?_ ?_
  · refine ((polyB_tot_pow Φ encIn d₀).add ((polyB_tot_pow Φ encIn d₁).add
      (polyB_tot_pow Φ encIn d₂))).mono (fun a => ?_)
    split_ifs <;> omega
  · refine (linB_tot_succ.add (linB_tot_succ.add linB_tot_succ)).mono (fun a => ?_)
    split_ifs <;> omega
theorem CS.const (b : β) : CS Φ (fun _ => b) encIn encOut := CS.of_LS (LS.const b)
theorem CS.id : CS Φ (fun a => a) encIn encIn := CS.of_LS LS.id
theorem CS.congr {g : α → β} (hf : CS Φ f encIn encOut) (h : ∀ a, f a = g a) :
    CS Φ g encIn encOut := by
  have : f = g := funext h
  exact this ▸ hf
theorem CS.of_enc_eq {encC : γ ↪ List Bool} {g : α → γ} (hf : CS Φ f encIn encOut)
    (h : ∀ a, encC (g a) = encOut (f a)) : CS Φ g encIn encC :=
  let ⟨d, hf'⟩ := hf
  ⟨d, hf'.of_enc_eq h⟩
theorem CS.fst' {enc₁ : β ↪ List Bool} {enc₂ : γ ↪ List Bool} {f : α → β × γ}
    (h : CS Φ f encIn (encPair enc₁ enc₂)) : CS Φ (fun a => (f a).1) encIn enc₁ :=
  LS.compCS LS.fst h
theorem CS.snd' {enc₁ : β ↪ List Bool} {enc₂ : γ ↪ List Bool} {f : α → β × γ}
    (h : CS Φ f encIn (encPair enc₁ enc₂)) : CS Φ (fun a => (f a).2) encIn enc₂ :=
  LS.compCS LS.snd h
theorem CS.foldl {encA : α' ↪ List Bool} {encL : List α' ↪ List Bool} {encB : β' ↪ List Bool}
    [ListEncoding encA encL] [hSz : SizedListEncoding encA encL]
    {list : α → List α'} {init : α → β'} {step : β' → α' → β'} {Φs : β' × α' → ℕ}
    (hlist : CS Φ list encIn encL) (hinit : CS Φ init encIn encB)
    (hstep : CS Φs (fun p : β' × α' => step p.1 p.2) (encPair encB encA) encB)
    (hstate : ∃ k, ∀ x, ∀ i ≤ (list x).length,
      (encB (((list x).take i).foldl step (init x))).length ≤ k * (Φ x + (encIn x).length + 1))
    (hsize : ∃ k, ∀ x i (hi : i < (list x).length),
      Φs (((list x).take i).foldl step (init x), (list x)[i]) ≤ k * (Φ x + (encIn x).length + 1)) :
    CS Φ (fun x => (list x).foldl step (init x)) encIn encB := by
  have hclB := hlist.length_le
  obtain ⟨cl, hcl⟩ := _root_.id hclB
  obtain ⟨k, hk⟩ := hstate
  obtain ⟨k', hk'⟩ := hsize
  obtain ⟨dl, hl'⟩ := hlist
  obtain ⟨di, hi'⟩ := hinit
  obtain ⟨ds, hs'⟩ := hstep
  set K := 2 * k + cl + k' + 1 with hK
  have hpair : ∀ x i (hi : i < (list x).length),
      Φs (((list x).take i).foldl step (init x), (list x)[i]) +
        (encPair encB encA (((list x).take i).foldl step (init x), (list x)[i])).length ≤
        K * (Φ x + (encIn x).length + 1) := by
    intro x i hi
    rw [length_encPair]
    have h1 := hk x i hi.le
    have h2 := hSz.length_elem_le (list x) _ (List.getElem_mem hi)
    have h3 := hcl x
    have h4 := hk' x i hi
    rw [hK]
    nlinarith
  have h := ComputableInO.foldl hl' hi' hs'
    (R := fun x => (K * (Φ x + (encIn x).length + 1) + 1) ^ ds)
    (Q := fun x => K * (Φ x + (encIn x).length + 1) + 1)
    (B := fun x => k * (Φ x + (encIn x).length + 1))
    (fun x i hi => Nat.pow_le_pow_left (by have := hpair x i hi; omega) ds)
    (fun x i hi => by have := hpair x i hi; omega)
    (fun x i hi => hk x i hi)
  have hlen : LinB (fun x => Φ x + (encIn x).length) (fun x => (list x).length + 1) :=
    (hclB.add (LinB.const 1)).mono
      (fun x => by have := hSz.length_le (list x); omega)
  have hR : LinB (fun x => Φ x + (encIn x).length) (fun x => K * (Φ x + (encIn x).length + 1) + 1) :=
    (LinB.const_mul K linB_tot_succ).add (LinB.const 1)
  have hB : LinB (fun x => Φ x + (encIn x).length) (fun x => k * (Φ x + (encIn x).length + 1)) :=
    LinB.const_mul k linB_tot_succ
  refine CS.of_poly h ?_ ?_
  · exact ((polyB_tot_pow Φ encIn dl).add (polyB_tot_pow Φ encIn di)).add
      (hlen.poly.mul (((hR.poly.pow ds).add hB.poly).add hclB.poly))
  · exact (((linB_tot_succ.add linB_tot_succ).add hR).add hB).add hclB
theorem CS.mapWith {encP : π ↪ List Bool} {enc : α' ↪ List Bool} {encB : β' ↪ List Bool}
    {g : π × α' → β'} {Φg : π × α' → ℕ} {par : α → π} {list : α → List α'}
    (hg : CS Φg g (encPair encP enc) encB) (hpar : CS Φ par encIn encP)
    (hlist : CS Φ list encIn (encList enc))
    (hsize : ∃ k, ∀ x, ∀ a ∈ list x, Φg (par x, a) ≤ k * (Φ x + (encIn x).length + 1))
    (hout : LinB (fun x => Φ x + (encIn x).length)
      (fun x => (encList encB ((list x).map fun a => g (par x, a))).length)) :
    CS Φ (fun x => (list x).map fun a => g (par x, a)) encIn (encList encB) := by
  have hpB := hpar.length_le
  have hlB := hlist.length_le
  obtain ⟨cp, hcp⟩ := _root_.id hpB
  obtain ⟨cl, hcl⟩ := _root_.id hlB
  obtain ⟨k', hk'⟩ := hsize
  obtain ⟨df, hf'⟩ := hg
  obtain ⟨dp, hp'⟩ := hpar
  obtain ⟨dl, hl'⟩ := hlist
  have h := ComputableInO.mapWith hf' hp' hl'
  set K := 2 * cp + cl + k' + 2 with hK
  have hpair : ∀ x, ∀ a ∈ list x, Φg (par x, a) + (encPair encP enc (par x, a)).length ≤
      K * (Φ x + (encIn x).length + 1) := by
    intro x a ha
    rw [length_encPair]
    have := hcp x
    have := hcl x
    have := length_le_encList_of_mem enc ha
    have := hk' x a ha
    rw [hK]
    nlinarith
  have hTf : ∀ x, listMax (fun a => (Φg (par x, a) + (encPair encP enc (par x, a)).length + 1) ^ df)
      (list x) ≤ (K * (Φ x + (encIn x).length + 1) + 1) ^ df := fun x =>
    listMax_le fun a ha => Nat.pow_le_pow_left (by have := hpair x a ha; omega) df
  have hSf : ∀ x, listMax (fun a => Φg (par x, a) + (encPair encP enc (par x, a)).length + 1)
      (list x) ≤ K * (Φ x + (encIn x).length + 1) + 1 := fun x =>
    listMax_le fun a ha => by have := hpair x a ha; omega
  have hlen : LinB (fun x => Φ x + (encIn x).length) (fun x => (list x).length + 1) :=
    (hlB.add (LinB.const 1)).mono
      (fun x => by have := length_le_length_encList enc (list x); omega)
  have hR : LinB (fun x => Φ x + (encIn x).length) (fun x => K * (Φ x + (encIn x).length + 1) + 1) :=
    (LinB.const_mul K linB_tot_succ).add (LinB.const 1)
  refine CS.of_poly h ?_ ?_
  · refine ((((linB_tot_len.poly.add (polyB_tot_pow Φ encIn dp)).add (polyB_tot_pow Φ encIn dl)).add
      (hlen.poly.mul (((hpB.poly.add hlB.poly).add hout.poly).add (hR.poly.pow df))))).mono ?_
    intro x
    have := hTf x
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_left this _)) _
  · refine (((((linB_tot_len.add linB_tot_succ).add linB_tot_succ).add hpB).add hlB).add hout).add hR
      |>.mono ?_
    intro x
    have := hSf x
    exact Nat.add_le_add_left this _
end
end HypRecov.IMPL.FLOW

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL
open Turing.MultiTapeTM HypRecov.LS
variable {α β γ δ π : Type}
def PL (sz : α → ℕ) (f : α → β) (encIn : α ↪ List Bool) (encOut : β ↪ List Bool) : Prop :=
  ∃ d, ComputableInO f encIn encOut (fun a => (sz a + (encIn a).length + 1) ^ d)
    (fun a => sz a + (encIn a).length + 1)
section Calc
variable {sz : α → ℕ} {encIn : α ↪ List Bool}
theorem pb_succ_pow (d : ℕ) :
    PolyBounded (fun a => sz a + (encIn a).length) (fun a => (sz a + (encIn a).length + 1) ^ d) :=
  PolyBounded.of_forall_le 1 d (fun _ => by simp)
theorem linB_succ' :
    LinB (fun a => sz a + (encIn a).length) (fun a => sz a + (encIn a).length + 1) :=
  ⟨1, fun _ => by dsimp only; omega⟩
theorem linB_len : LinB (fun a => sz a + (encIn a).length) (fun a => (encIn a).length) :=
  ⟨1, fun _ => by dsimp only; omega⟩
theorem linB_sz : LinB (fun a => sz a + (encIn a).length) sz :=
  ⟨1, fun _ => by dsimp only; omega⟩
theorem PL.of_poly {f : α → β} {encOut : β ↪ List Bool} {T S : α → ℕ}
    (h : ComputableInO f encIn encOut T S)
    (hT : PolyBounded (fun a => sz a + (encIn a).length) T)
    (hS : LinB (fun a => sz a + (encIn a).length) S) : PL sz f encIn encOut := by
  obtain ⟨c, d, hc⟩ := hT.exists_le
  obtain ⟨k, hk⟩ := hS
  exact ⟨d, h.mono (c + k)
    (fun a => (hc a).trans (Nat.mul_le_mul (by omega) (by omega)))
    (fun a => (hk a).trans (Nat.mul_le_mul (by omega) (by dsimp only; omega)))⟩
theorem PL.length_le {f : α → β} {encOut : β ↪ List Bool} (h : PL sz f encIn encOut) :
    LinB (fun a => sz a + (encIn a).length) (fun a => (encOut (f a)).length) := by
  obtain ⟨d, c, -, hl⟩ := h
  exact ⟨2 * c, fun a => by have := hl a; nlinarith⟩
theorem PL.of_LS {f : α → β} {encOut : β ↪ List Bool} (h : LS f encIn encOut) :
    PL sz f encIn encOut := by
  obtain ⟨d, h⟩ := h
  refine PL.of_poly h ?_ (linB_len.add (LinB.const 1))
  exact PolyBounded.of_forall_le 1 d (fun a => by
    simp only [one_mul]; exact Nat.pow_le_pow_left (by omega) d)
theorem PL.mono_sz {sz' : α → ℕ} {f : α → β} {encOut : β ↪ List Bool}
    (h : PL sz f encIn encOut) (hsz : LinB (fun a => sz' a + (encIn a).length) sz) :
    PL sz' f encIn encOut := by
  obtain ⟨d, h⟩ := h
  have hN : LinB (fun a => sz' a + (encIn a).length) (fun a => sz a + (encIn a).length + 1) :=
    (hsz.add linB_len).add (LinB.const 1)
  have hN' : LinB (fun a => sz' a + (encIn a).length) (fun a => sz a + (encIn a).length) :=
    hsz.add linB_len
  exact PL.of_poly h ((pb_succ_pow (sz := sz) d).comp hN'.poly) hN
theorem PL.comp {sz' : β → ℕ} {f : β → γ} {g : α → β} {encMid : β ↪ List Bool}
    {encOut : γ ↪ List Bool} (hf : PL sz' f encMid encOut) (hg : PL sz g encIn encMid)
    (hsz : LinB (fun a => sz a + (encIn a).length) (fun a => sz' (g a))) :
    PL sz (fun a => f (g a)) encIn encOut := by
  have hl := hg.length_le
  have hN : LinB (fun a => sz a + (encIn a).length)
      (fun a => sz' (g a) + (encMid (g a)).length) := hsz.add hl
  obtain ⟨d₁, hg'⟩ := hg
  obtain ⟨d₂, hf'⟩ := hf
  refine PL.of_poly (hf'.comp hg') ((pb_succ_pow d₁).add ?_) (linB_succ'.add ?_)
  · exact PolyBounded.comp_linB (pb_succ_pow (sz := sz') (encIn := encMid) d₂) hN
  · exact LinB.comp (size' := fun b => sz' b + (encMid b).length) linB_succ' hN
theorem PL.comp_le {sz' : β → ℕ} {f : β → γ} {g : α → β} {encMid : β ↪ List Bool}
    {encOut : γ ↪ List Bool} (hf : PL sz' f encMid encOut) (hg : PL sz g encIn encMid)
    (hsz : ∀ a, sz' (g a) ≤ sz a) : PL sz (fun a => f (g a)) encIn encOut :=
  hf.comp hg (linB_sz.mono hsz)
theorem PL.prod {f : α → β} {g : α → γ} {enc₁ : β ↪ List Bool} {enc₂ : γ ↪ List Bool}
    (hf : PL sz f encIn enc₁) (hg : PL sz g encIn enc₂) :
    PL sz (fun a => (f a, g a)) encIn (encPair enc₁ enc₂) := by
  obtain ⟨d₁, hf'⟩ := hf
  obtain ⟨d₂, hg'⟩ := hg
  exact PL.of_poly (hf'.prod hg') ((pb_succ_pow d₁).add (pb_succ_pow d₂))
    (linB_succ'.add linB_succ')
theorem PL.ite {c : α → Bool} {f g : α → β} {encOut : β ↪ List Bool}
    (hc : PL sz c encIn encBool) (hf : PL sz f encIn encOut) (hg : PL sz g encIn encOut) :
    PL sz (fun a => if c a then f a else g a) encIn encOut := by
  obtain ⟨d₀, hc'⟩ := hc
  obtain ⟨d₁, hf'⟩ := hf
  obtain ⟨d₂, hg'⟩ := hg
  refine PL.of_poly (hc'.ite hf' hg') ?_ ?_
  · refine ((pb_succ_pow d₀).add ((pb_succ_pow d₁).add (pb_succ_pow d₂))).mono (fun a => ?_)
    split_ifs <;> omega
  · refine (linB_succ'.add (linB_succ'.add linB_succ')).mono (fun a => ?_)
    split_ifs <;> omega
theorem PL.id : PL sz (fun a => a) encIn encIn := PL.of_LS LS.id
theorem PL.const {encOut : β ↪ List Bool} (b : β) : PL sz (fun _ => b) encIn encOut :=
  PL.of_LS (LS.const b)
theorem PL.congr {f g : α → β} {encOut : β ↪ List Bool}
    (hf : PL sz f encIn encOut) (h : ∀ a, f a = g a) : PL sz g encIn encOut := by
  have : f = g := funext h
  exact this ▸ hf
theorem PL.of_enc_eq {f : α → β} {g : α → γ} {encMid : β ↪ List Bool} {encOut : γ ↪ List Bool}
    (hf : PL sz f encIn encMid) (h : ∀ a, encOut (g a) = encMid (f a)) : PL sz g encIn encOut :=
  let ⟨d, hf'⟩ := hf
  ⟨d, hf'.of_enc_eq h⟩
theorem PL.fst' {f : α → β × γ} {enc₁ : β ↪ List Bool} {enc₂ : γ ↪ List Bool}
    (h : PL sz f encIn (encPair enc₁ enc₂)) : PL sz (fun a => (f a).1) encIn enc₁ :=
  (PL.of_LS (sz := fun _ => 0) LS.fst).comp h (LinB.const 0)
theorem PL.snd' {f : α → β × γ} {enc₁ : β ↪ List Bool} {enc₂ : γ ↪ List Bool}
    (h : PL sz f encIn (encPair enc₁ enc₂)) : PL sz (fun a => (f a).2) encIn enc₂ :=
  (PL.of_LS (sz := fun _ => 0) LS.snd).comp h (LinB.const 0)
theorem PL.ls {f : β → γ} {g : α → β} {encMid : β ↪ List Bool} {encOut : γ ↪ List Bool}
    (hf : LS f encMid encOut) (hg : PL sz g encIn encMid) :
    PL sz (fun a => f (g a)) encIn encOut :=
  (PL.of_LS (sz := fun _ => 0) hf).comp hg (LinB.const 0)
theorem PL.ls₂ {f : β × γ → δ} {g₁ : α → β} {g₂ : α → γ} {enc₁ : β ↪ List Bool}
    {enc₂ : γ ↪ List Bool} {encOut : δ ↪ List Bool}
    (hf : LS f (encPair enc₁ enc₂) encOut) (h₁ : PL sz g₁ encIn enc₁) (h₂ : PL sz g₂ encIn enc₂) :
    PL sz (fun a => f (g₁ a, g₂ a)) encIn encOut :=
  PL.ls hf (h₁.prod h₂)
theorem PL.foldl {encA : β ↪ List Bool} {encL : List β ↪ List Bool} {encB : γ ↪ List Bool}
    [ListEncoding encA encL] [hSz : SizedListEncoding encA encL]
    {szs : γ × β → ℕ} {list : α → List β} {init : α → γ} {step : γ → β → γ}
    (hlist : PL sz list encIn encL) (hinit : PL sz init encIn encB)
    (hstep : PL szs (fun p : γ × β => step p.1 p.2) (encPair encB encA) encB)
    (hstate : ∃ k, ∀ x, ∀ i ≤ (list x).length,
      (encB (((list x).take i).foldl step (init x))).length ≤ k * (sz x + (encIn x).length + 1))
    (hszs : ∃ k, ∀ x, ∀ i (hi : i < (list x).length),
      szs (((list x).take i).foldl step (init x), (list x)[i]) ≤
        k * (sz x + (encIn x).length + 1)) :
    PL sz (fun x => (list x).foldl step (init x)) encIn encB := by
  have hclB := hlist.length_le
  obtain ⟨cl, hcl⟩ := _root_.id hclB
  obtain ⟨k, hk⟩ := hstate
  obtain ⟨k', hk'⟩ := hszs
  obtain ⟨dl, hl'⟩ := hlist
  obtain ⟨di, hi'⟩ := hinit
  obtain ⟨ds, hs'⟩ := hstep
  set N : α → ℕ := fun x => sz x + (encIn x).length with hN
  set K := 2 * k + cl + k' + 1 with hK
  have hpair : ∀ x i (hi : i < (list x).length),
      szs (((list x).take i).foldl step (init x), (list x)[i]) +
        (encPair encB encA (((list x).take i).foldl step (init x), (list x)[i])).length ≤
        K * (N x + 1) := by
    intro x i hi
    rw [length_encPair]
    have h1 := hk x i hi.le
    have h2 := hSz.length_elem_le (list x) _ (List.getElem_mem hi)
    have h3 := hcl x
    have h4 := hk' x i hi
    rw [hK]
    simp only [hN] at *
    nlinarith
  have h := ComputableInO.foldl hl' hi' hs'
    (R := fun x => (K * (N x + 1) + 1) ^ ds)
    (Q := fun x => K * (N x + 1) + 1)
    (B := fun x => k * (N x + 1))
    (fun x i hi => Nat.pow_le_pow_left (by have := hpair x i hi; omega) ds)
    (fun x i hi => by have := hpair x i hi; omega)
    (fun x i hi => hk x i hi)
  have hlen : LinB N (fun x => (list x).length + 1) :=
    (hclB.add (LinB.const 1)).mono
      (fun x => by have := hSz.length_le (list x); omega)
  have hR : LinB N (fun x => K * (N x + 1) + 1) :=
    (LinB.const_mul K linB_succ').add (LinB.const 1)
  have hB : LinB N (fun x => k * (N x + 1)) := LinB.const_mul k linB_succ'
  refine PL.of_poly h ?_ ?_
  · exact ((pb_succ_pow dl).add (pb_succ_pow di)).add
      (hlen.poly.mul (((hR.poly.pow ds).add hB.poly).add hclB.poly))
  · exact (((linB_succ'.add linB_succ').add hR).add hB).add hclB
theorem PL.mapWith {encP : π ↪ List Bool} {enc : β ↪ List Bool} {encB : γ ↪ List Bool}
    {szf : π × β → ℕ} {f : π × β → γ} {par : α → π} {list : α → List β}
    (hf : PL szf f (encPair encP enc) encB) (hpar : PL sz par encIn encP)
    (hlist : PL sz list encIn (encList enc))
    (hszf : ∃ k, ∀ x, ∀ a ∈ list x, szf (par x, a) ≤ k * (sz x + (encIn x).length + 1))
    (hout : LinB (fun x => sz x + (encIn x).length)
      (fun x => (encList encB ((list x).map fun a => f (par x, a))).length)) :
    PL sz (fun x => (list x).map fun a => f (par x, a)) encIn (encList encB) := by
  have hpB := hpar.length_le
  have hlB := hlist.length_le
  obtain ⟨cp, hcp⟩ := _root_.id hpB
  obtain ⟨cl, hcl⟩ := _root_.id hlB
  obtain ⟨k', hk'⟩ := hszf
  obtain ⟨df, hf'⟩ := hf
  obtain ⟨dp, hp'⟩ := hpar
  obtain ⟨dl, hl'⟩ := hlist
  have h := ComputableInO.mapWith hf' hp' hl'
  set N : α → ℕ := fun x => sz x + (encIn x).length with hN
  set K := 2 * cp + cl + k' + 2 with hK
  have hpair : ∀ x, ∀ a ∈ list x, szf (par x, a) + (encPair encP enc (par x, a)).length ≤
      K * (N x + 1) := by
    intro x a ha
    rw [length_encPair]
    have := hcp x
    have := hcl x
    have := length_le_encList_of_mem enc ha
    have := hk' x a ha
    rw [hK]
    simp only [hN] at *
    nlinarith
  have hTf : ∀ x, listMax (fun a => (szf (par x, a) + (encPair encP enc (par x, a)).length + 1)
      ^ df) (list x) ≤ (K * (N x + 1) + 1) ^ df := fun x =>
    listMax_le fun a ha => Nat.pow_le_pow_left (by have := hpair x a ha; omega) df
  have hSf : ∀ x, listMax (fun a => szf (par x, a) + (encPair encP enc (par x, a)).length + 1)
      (list x) ≤ K * (N x + 1) + 1 := fun x =>
    listMax_le fun a ha => by have := hpair x a ha; omega
  have hlen : LinB N (fun x => (list x).length + 1) :=
    (hlB.add (LinB.const 1)).mono
      (fun x => by have := length_le_length_encList enc (list x); omega)
  have hR : LinB N (fun x => K * (N x + 1) + 1) :=
    (LinB.const_mul K linB_succ').add (LinB.const 1)
  refine PL.of_poly h ?_ ?_
  · refine ((((linB_len.poly.add (pb_succ_pow dp)).add (pb_succ_pow dl)).add
      (hlen.poly.mul (((hpB.poly.add hlB.poly).add hout.poly).add (hR.poly.pow df))))).mono ?_
    intro x
    have := hTf x
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_left this _)) _
  · refine (((((linB_len.add linB_succ').add linB_succ').add hpB).add hlB).add hout).add hR
      |>.mono ?_
    intro x
    have := hSf x
    exact Nat.add_le_add_left this _
end Calc
end HypRecov.IMPL

end



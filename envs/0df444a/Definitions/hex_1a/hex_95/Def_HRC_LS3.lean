-- Prove2me | Definitions.hex_1a.hex_95.Def_HRC_LS3
-- name    : HRC_LS3
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T16:07:20.00995+00:00
-- url     : https://prove2.me/theorems/1a95fde2-2fd5-58f6-ab94-5d56824c00f1
-- title:
--   Hypergraph recovery library, part LS3 (linear-space machines)
-- statement:
--   Part `HRC_LS3` of the Lean library behind the formalization of the main theorem (Theorem 1.1) of *Hypergraph Recovery from Anonymous Projection Streams* (Zhang, Chen, Shen; STOC 2027). The library implements the paper's linear sketches and decoders as explicit, computable algorithms on lists, bits and naturals, and proves their correctness, resource bounds and success probabilities. This file contains only definitions and fully proved lemmas (no axioms, no `sorry`).
--
--   **Component LS (linear-space machines).** This part contains modules of a component that, as a whole (possibly spread over several parts), provides the following. Machine-level infrastructure: a time/space-aware compilation of Complexitylib multi-tape Turing machines into TM2 machines, a calculus of functions computable in polynomial time and linear space, binary arithmetic, streaming bit folds, and the streaming update machine with its parsers.
--
--   Modules contained in this part, in dependency order (each in its own `section`):
--
--   - `Solutions.LS.Bridge`: LS: from multi-tape machines (Cslib/Complexitylib) to the TM2 machines of `SketchGuarantee`
--
--   - `Solutions.LS.Calc`: LS calculus: polynomial time, linear space (output included)
--
--   It builds on the parts `HRC_LS1`, `HRC_LS2`.
-- source:
--   Zhang–Chen–Shen, Hypergraph Recovery from Anonymous Projection Streams, STOC 2027 #167, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/167.pdf; the streaming model of Section 2 (update machine)

import Definitions.hex_e2.hex_c7.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_List
import Definitions.hex_3b.hex_96.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Plumbing_Tidy_Basic
import Definitions.hex_50.hex_12.Def_HypRecov_SpaceWithin
import Definitions.hex_70.hex_e0.Def_SpikyCVP_RunsWithin
import Definitions.hex_e1.hex_a0.Def_HRC_LS1
import Definitions.hex_d8.hex_de.Def_HRC_LS2

section
namespace HypRecov.LS
open Turing Turing.MultiTapeTM
theorem reflTransGen_iterate_hrStepTotal {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (M : Λ → Turing.TM2.Stmt Γ Λ σ) {a b : Turing.TM2.Cfg Γ Λ σ}
    (h : Relation.ReflTransGen (fun x y => Turing.TM2.step M x = some y) a b) :
    ∃ i, b = (Turing.TM2.hrStepTotal M)^[i] a := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | tail _ hbc ih =>
    obtain ⟨i, rfl⟩ := ih
    refine ⟨i + 1, ?_⟩
    rw [Function.iterate_succ_apply']
    revert hbc
    generalize (Turing.TM2.hrStepTotal M)^[i] a = c
    rcases c with ⟨_ | l, v, S⟩ <;> intro hbc
    · simp [Turing.TM2.step] at hbc
    · simp only [Turing.TM2.step, Option.some.injEq] at hbc
      rw [← hbc]
      rfl
theorem bridge_of_computableInTimeAndSpace {α β : Type} {encIn : α ↪ List Bool}
    {encOut : β ↪ List Bool} {f : α → β} {t s : α → ℕ}
    (h : ComputableInTimeAndSpace f encIn encOut t s) :
    ∃ (M : Turing.TM2ComputableAux Bool Bool) (k : ℕ), ∀ a,
      SpikyCVP.RunsWithin M (encIn a) (encOut (f a))
        ((encIn a).length + (k + 1) * (t a + 1) + (encOut (f a)).length + 3) ∧
      HypRecov.SpaceWithin M (encIn a) ((encIn a).length + s a + (encOut (f a)).length) := by
  obtain ⟨k, State, hfinite, tm, htm⟩ := h
  let : Fintype State := Fintype.ofFinite State
  let M : Turing.TM2ComputableAux Bool Bool :=
    { tm := HRToTM2.machine tm.q₀ tm.tr
      inputAlphabet := Equiv.refl Bool
      outputAlphabet := Equiv.refl Bool }
  refine ⟨M, k, fun a => ⟨?_, ?_⟩⟩
  · have hmap : ∀ l : List Bool, List.map (Equiv.refl Bool).invFun l = l := fun l => List.map_id _
    refine ⟨?_⟩
    change Turing.TM2OutputsInTime (HRToTM2.machine tm.q₀ tm.tr)
      (List.map (Equiv.refl Bool).invFun (encIn a))
      (some (List.map (Equiv.refl Bool).invFun (encOut (f a)))) _
    rw [hmap, hmap]
    exact HRToTM2.outputsInTime tm (htm a).1 (htm a).2.1
  · intro cfg hreach
    have hmap : List.map M.inputAlphabet.invFun (encIn a) = encIn a := List.map_id _
    rw [hmap] at hreach
    obtain ⟨i, rfl⟩ := reflTransGen_iterate_hrStepTotal _ hreach
    exact le_of_eq_of_le rfl (HRToTM2.reachable_stack_bound tm (htm a).1 (htm a).2.2 i)
theorem bridge {α β : Type} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool} {f : α → β}
    {t s : α → ℕ} (h : ComputableTidilyInTimeAndSpace f encIn encOut t s) :
    ∃ (M : Turing.TM2ComputableAux Bool Bool) (k : ℕ), ∀ a,
      SpikyCVP.RunsWithin M (encIn a) (encOut (f a))
        ((encIn a).length + (k + 1) * (t a + 1) + (encOut (f a)).length + 3) ∧
      HypRecov.SpaceWithin M (encIn a) ((encIn a).length + s a + (encOut (f a)).length) :=
  bridge_of_computableInTimeAndSpace h.computableInTimeAndSpace
theorem bridge_bits {f : List Bool → List Bool} {t s : List Bool → ℕ}
    (h : ComputableTidilyInTimeAndSpace f Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits t s) :
    ∃ (M : Turing.TM2ComputableAux Bool Bool) (k : ℕ), ∀ x,
      SpikyCVP.RunsWithin M x (f x) (x.length + (k + 1) * (t x + 1) + (f x).length + 3) ∧
      HypRecov.SpaceWithin M x (x.length + s x + (f x).length) :=
  bridge h
theorem runsWithin_mono {M : Turing.TM2ComputableAux Bool Bool} {x y : List Bool} {T T' : ℕ}
    (h : SpikyCVP.RunsWithin M x y T) (hT : T ≤ T') : SpikyCVP.RunsWithin M x y T' :=
  let ⟨h⟩ := h
  ⟨⟨h.toEvalsTo, h.steps_le_m.trans hT⟩⟩
theorem spaceWithin_mono {M : Turing.TM2ComputableAux Bool Bool} {x : List Bool} {S S' : ℕ}
    (h : HypRecov.SpaceWithin M x S) (hS : S ≤ S') : HypRecov.SpaceWithin M x S' :=
  fun c hc => (h c hc).trans hS
end HypRecov.LS

end
section
set_option linter.dupNamespace false
namespace HypRecov.LS
open Turing.MultiTapeTM
section Calc
variable {α β γ δ π : Type}
def LS (f : α → β) (encIn : α ↪ List Bool) (encOut : β ↪ List Bool) : Prop :=
  ∃ d, ComputableInO f encIn encOut (fun a => ((encIn a).length + 1) ^ d)
    (fun a => (encIn a).length + 1)
def LinB (size u : α → ℕ) : Prop := ∃ k, ∀ a, u a ≤ k * (size a + 1)
theorem LinB.mono {size u v : α → ℕ} (h : LinB size v) (huv : ∀ a, u a ≤ v a) : LinB size u :=
  let ⟨k, hk⟩ := h
  ⟨k, fun a => (huv a).trans (hk a)⟩
theorem LinB.self {size : α → ℕ} : LinB size size := ⟨1, fun a => by omega⟩
theorem LinB.const {size : α → ℕ} (c : ℕ) : LinB size (fun _ => c) := ⟨c, fun a => by nlinarith⟩
theorem LinB.add {size u v : α → ℕ} (hu : LinB size u) (hv : LinB size v) :
    LinB size (fun a => u a + v a) :=
  let ⟨k, hk⟩ := hu
  let ⟨l, hl⟩ := hv
  ⟨k + l, fun a => by have := hk a; have := hl a; dsimp only; rw [Nat.add_mul]; omega⟩
theorem LinB.const_mul {size u : α → ℕ} (c : ℕ) (hu : LinB size u) :
    LinB size (fun a => c * u a) :=
  let ⟨k, hk⟩ := hu
  ⟨c * k, fun a => by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left c (hk a)⟩
theorem LinB.comp {size : α → ℕ} {size' : β → ℕ} {g : α → β} {v : β → ℕ} (hv : LinB size' v)
    (hg : LinB size (fun a => size' (g a))) : LinB size (fun a => v (g a)) :=
  let ⟨k, hk⟩ := hv
  let ⟨l, hl⟩ := hg
  ⟨k * (l + 1), fun a => by
    have h1 := hk (g a)
    have h2 := hl a
    calc v (g a) ≤ k * (size' (g a) + 1) := h1
      _ ≤ k * ((l + 1) * (size a + 1)) := Nat.mul_le_mul_left k (by nlinarith)
      _ = k * (l + 1) * (size a + 1) := by ring⟩
theorem LinB.poly {size u : α → ℕ} (h : LinB size u) : PolyBounded size u :=
  let ⟨k, hk⟩ := h
  PolyBounded.of_forall_le k 1 (fun a => by simpa using hk a)
theorem PolyBounded.of_linB {size u : α → ℕ} (h : LinB size u) : PolyBounded size u := h.poly
theorem LS.of_poly {f : α → β} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {T S : α → ℕ} (h : ComputableInO f encIn encOut T S)
    (hT : PolyBounded (fun a => (encIn a).length) T)
    (hS : LinB (fun a => (encIn a).length) S) : LS f encIn encOut := by
  obtain ⟨c, d, hc⟩ := hT.exists_le
  obtain ⟨k, hk⟩ := hS
  exact ⟨d, h.mono (c + k)
    (fun a => (hc a).trans (Nat.mul_le_mul (by omega) (by omega)))
    (fun a => (hk a).trans (Nat.mul_le_mul (by omega) (by dsimp only; omega)))⟩
theorem LS.computableInO {f : α → β} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    (h : LS f encIn encOut) : ∃ d, ComputableInO f encIn encOut
      (fun a => ((encIn a).length + 1) ^ d) (fun a => (encIn a).length + 1) := h
theorem LS.time_poly (n d : ℕ) : PolyBounded (fun (_ : Unit) => n) (fun _ => (n + 1) ^ d) :=
  PolyBounded.of_forall_le 1 d (fun _ => by simp)
theorem polyBounded_succ_pow {encIn : α ↪ List Bool} (d : ℕ) :
    PolyBounded (fun a => (encIn a).length) (fun a => ((encIn a).length + 1) ^ d) :=
  PolyBounded.of_forall_le 1 d (fun _ => by simp)
theorem linB_succ {encIn : α ↪ List Bool} :
    LinB (fun a => (encIn a).length) (fun a => (encIn a).length + 1) :=
  ⟨1, fun _ => by dsimp only; omega⟩
theorem LS.length_le {f : α → β} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    (h : LS f encIn encOut) : LinB (fun a => (encIn a).length) (fun a => (encOut (f a)).length) := by
  obtain ⟨d, c, -, hl⟩ := h
  exact ⟨2 * c, fun a => by have := hl a; nlinarith⟩
theorem PolyBounded.comp_linB {size : α → ℕ} {size' : β → ℕ} {g : α → β} {v : β → ℕ}
    (hv : PolyBounded size' v) (hg : LinB size (fun a => size' (g a))) :
    PolyBounded size (fun a => v (g a)) :=
  hv.comp hg.poly
theorem LS.comp {f : β → γ} {g : α → β} {encIn : α ↪ List Bool} {encMid : β ↪ List Bool}
    {encOut : γ ↪ List Bool} (hf : LS f encMid encOut) (hg : LS g encIn encMid) :
    LS (fun a => f (g a)) encIn encOut := by
  have hl := hg.length_le
  obtain ⟨d₁, hg'⟩ := hg
  obtain ⟨d₂, hf'⟩ := hf
  refine LS.of_poly (hf'.comp hg') ((polyBounded_succ_pow d₁).add ?_) (linB_succ.add ?_)
  · exact PolyBounded.comp_linB (polyBounded_succ_pow (encIn := encMid) d₂) hl
  · exact LinB.comp (size' := fun b => (encMid b).length) linB_succ hl
theorem LS.prod {f : α → β} {g : α → γ} {encIn : α ↪ List Bool} {enc₁ : β ↪ List Bool}
    {enc₂ : γ ↪ List Bool} (hf : LS f encIn enc₁) (hg : LS g encIn enc₂) :
    LS (fun a => (f a, g a)) encIn (encPair enc₁ enc₂) := by
  obtain ⟨d₁, hf'⟩ := hf
  obtain ⟨d₂, hg'⟩ := hg
  exact LS.of_poly (hf'.prod hg') ((polyBounded_succ_pow d₁).add (polyBounded_succ_pow d₂))
    (linB_succ.add linB_succ)
theorem LS.ite {c : α → Bool} {f g : α → β} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    (hc : LS c encIn encBool) (hf : LS f encIn encOut) (hg : LS g encIn encOut) :
    LS (fun a => if c a then f a else g a) encIn encOut := by
  obtain ⟨d₀, hc'⟩ := hc
  obtain ⟨d₁, hf'⟩ := hf
  obtain ⟨d₂, hg'⟩ := hg
  refine LS.of_poly (hc'.ite hf' hg') ?_ ?_
  · refine ((polyBounded_succ_pow d₀).add ((polyBounded_succ_pow d₁).add
      (polyBounded_succ_pow d₂))).mono (fun a => ?_)
    split_ifs <;> omega
  · refine (linB_succ.add (linB_succ.add linB_succ)).mono (fun a => ?_)
    split_ifs <;> omega
theorem LS.id {enc : α ↪ List Bool} : LS (fun a => a) enc enc :=
  LS.of_poly ComputableInO.id' LinB.self.poly LinB.self
theorem LS.const {encIn : α ↪ List Bool} {encOut : β ↪ List Bool} (b : β) :
    LS (fun _ => b) encIn encOut :=
  LS.of_poly (ComputableInO.const b) LinB.self.poly LinB.self
theorem LS.of_eq {f : α → β} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    (h : ∀ a, encOut (f a) = encIn a) : LS f encIn encOut :=
  LS.of_poly (ComputableInO.of_eq h) LinB.self.poly LinB.self
theorem LS.of_linear {f : α → β} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool} {e : ℕ}
    (h : ComputableInDegree f encIn encOut 1 e) : LS f encIn encOut :=
  LS.of_poly (ComputableInO.of_linear h) LinB.self.poly LinB.self
theorem LS.of_finite [Finite α] (f : α → β) {encIn : α ↪ List Bool} {encOut : β ↪ List Bool} :
    LS f encIn encOut :=
  LS.of_linear (ComputableInDegree.of_finite f)
theorem LS.fst {enc₁ : β ↪ List Bool} {enc₂ : γ ↪ List Bool} :
    LS (fun p : β × γ => p.1) (encPair enc₁ enc₂) enc₁ :=
  LS.of_poly (ComputableInO.fst enc₁ enc₂) LinB.self.poly LinB.self
theorem LS.snd {enc₁ : β ↪ List Bool} {enc₂ : γ ↪ List Bool} :
    LS (fun p : β × γ => p.2) (encPair enc₁ enc₂) enc₂ :=
  LS.of_poly (ComputableInO.snd enc₁ enc₂) LinB.self.poly LinB.self
theorem LS.fst' {f : α → β × γ} {encIn : α ↪ List Bool} {enc₁ : β ↪ List Bool}
    {enc₂ : γ ↪ List Bool} (h : LS f encIn (encPair enc₁ enc₂)) :
    LS (fun a => (f a).1) encIn enc₁ :=
  LS.fst.comp h
theorem LS.snd' {f : α → β × γ} {encIn : α ↪ List Bool} {enc₁ : β ↪ List Bool}
    {enc₂ : γ ↪ List Bool} (h : LS f encIn (encPair enc₁ enc₂)) :
    LS (fun a => (f a).2) encIn enc₂ :=
  LS.snd.comp h
theorem LS.of_enc_eq {f : α → β} {g : α → γ} {encIn : α ↪ List Bool} {encMid : β ↪ List Bool}
    {encOut : γ ↪ List Bool} (hf : LS f encIn encMid) (h : ∀ a, encOut (g a) = encMid (f a)) :
    LS g encIn encOut :=
  let ⟨d, hf'⟩ := hf
  ⟨d, hf'.of_enc_eq h⟩
theorem LS.of_encIn_eq {f : α → β} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {encD : δ ↪ List Bool} (hf : LS f encIn encOut) (g : δ → α)
    (hg : ∀ a, encIn (g a) = encD a) : LS (fun a => f (g a)) encD encOut := by
  obtain ⟨d, hf'⟩ := hf
  refine ⟨d, (hf'.of_encIn_eq g hg).mono_le (fun a => ?_) (fun a => ?_)⟩ <;>
    simp only [Function.comp_apply, hg a, le_refl]
theorem LS.congr {f g : α → β} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    (hf : LS f encIn encOut) (h : ∀ a, f a = g a) : LS g encIn encOut := by
  have : f = g := funext h
  exact this ▸ hf
theorem LS.foldl {encA : α ↪ List Bool} {encL : List α ↪ List Bool} {encB : β ↪ List Bool}
    [ListEncoding encA encL] [hSz : SizedListEncoding encA encL] {encIn : γ ↪ List Bool}
    {list : γ → List α} {init : γ → β} {step : β → α → β}
    (hlist : LS list encIn encL) (hinit : LS init encIn encB)
    (hstep : LS (fun p : β × α => step p.1 p.2) (encPair encB encA) encB)
    (hstate : ∃ k, ∀ x, ∀ i ≤ (list x).length,
      (encB (((list x).take i).foldl step (init x))).length ≤ k * ((encIn x).length + 1)) :
    LS (fun x => (list x).foldl step (init x)) encIn encB := by
  have hclB := hlist.length_le
  obtain ⟨cl, hcl⟩ := _root_.id hclB
  obtain ⟨k, hk⟩ := hstate
  obtain ⟨dl, hl'⟩ := hlist
  obtain ⟨di, hi'⟩ := hinit
  obtain ⟨ds, hs'⟩ := hstep
  set K := 2 * k + cl + 1 with hK
  have hpair : ∀ x i (hi : i < (list x).length),
      (encPair encB encA (((list x).take i).foldl step (init x), (list x)[i])).length ≤
        K * ((encIn x).length + 1) := by
    intro x i hi
    rw [length_encPair]
    have h1 := hk x i hi.le
    have h2 := hSz.length_elem_le (list x) _ (List.getElem_mem hi)
    have h3 := hcl x
    rw [hK]
    nlinarith
  have h := ComputableInO.foldl hl' hi' hs'
    (R := fun x => (K * ((encIn x).length + 1) + 1) ^ ds)
    (Q := fun x => K * ((encIn x).length + 1) + 1)
    (B := fun x => k * ((encIn x).length + 1))
    (fun x i hi => Nat.pow_le_pow_left (by have := hpair x i hi; omega) ds)
    (fun x i hi => by have := hpair x i hi; omega)
    (fun x i hi => hk x i hi)
  have hlen : LinB (fun x => (encIn x).length) (fun x => (list x).length + 1) :=
    (hclB.add (LinB.const 1)).mono
      (fun x => by have := hSz.length_le (list x); omega)
  have hR : LinB (fun x => (encIn x).length) (fun x => K * ((encIn x).length + 1) + 1) :=
    (LinB.const_mul K linB_succ).add (LinB.const 1)
  have hB : LinB (fun x => (encIn x).length) (fun x => k * ((encIn x).length + 1)) :=
    LinB.const_mul k linB_succ
  refine LS.of_poly h ?_ ?_
  · exact ((polyBounded_succ_pow dl).add (polyBounded_succ_pow di)).add
      (hlen.poly.mul (((hR.poly.pow ds).add hB.poly).add hclB.poly))
  · exact (((linB_succ.add linB_succ).add hR).add hB).add hclB
end Calc
end HypRecov.LS

end



-- Prove2me | Definitions.hex_b0.hex_a7.Def_HRC_LS4
-- name    : HRC_LS4
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T16:15:26.468556+00:00
-- url     : https://prove2.me/theorems/b0a74932-7dd2-5f4d-a447-6e6c51e0a890
-- title:
--   Hypergraph recovery library, part LS4 (linear-space machines)
-- statement:
--   Part `HRC_LS4` of the Lean library behind the formalization of the main theorem (Theorem 1.1) of *Hypergraph Recovery from Anonymous Projection Streams* (Zhang, Chen, Shen; STOC 2027). The library implements the paper's linear sketches and decoders as explicit, computable algorithms on lists, bits and naturals, and proves their correctness, resource bounds and success probabilities. This file contains only definitions and fully proved lemmas (no axioms, no `sorry`).
--
--   **Component LS (linear-space machines).** This part contains modules of a component that, as a whole (possibly spread over several parts), provides the following. Machine-level infrastructure: a time/space-aware compilation of Complexitylib multi-tape Turing machines into TM2 machines, a calculus of functions computable in polynomial time and linear space, binary arithmetic, streaming bit folds, and the streaming update machine with its parsers.
--
--   Modules contained in this part, in dependency order (each in its own `section`):
--
--   - `Solutions.LS.Arith`: LS: TM2 machines for LS functions, maps, binary arithmetic and examples
--
--   - `Solutions.LS.Nat`: LS: binary arithmetic on `encNat` (add, sub, lt, le, eq, mul, mod) and examples
--
--   - `Solutions.LS.UpdLS`: The streaming update: LS certificates of the step and of the finisher
--
--   - `Solutions.LS.UpdRun`: The streaming update on well-formed inputs: trajectory, state sizes, output
--
--   - `Solutions.LS.Stream`: LS: streaming bit folds with an LS finisher, as TM2 machines
--
--   - `Solutions.LS.UpdMain`: The streaming update machine (deliverable 3)
--
--   - `Solutions.LS.Parse`: LS parsers for the raw prefix of an update input
--
--   It builds on the parts `HRC_LS3`.
-- source:
--   Zhang–Chen–Shen, Hypergraph Recovery from Anonymous Projection Streams, STOC 2027 #167, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/167.pdf; the streaming model of Section 2 (update machine)

import Definitions.hex_5f.hex_48.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Basic
import Definitions.hex_7c.hex_b3.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Internal_BinaryNormalization
import Definitions.hex_2f.hex_78.Def_HypRecov_encInit
import Definitions.hex_1a.hex_95.Def_HRC_LS3

section
set_option linter.dupNamespace false
namespace HypRecov.LS
open Turing.MultiTapeTM
variable {α β γ δ π : Type}
theorem LS.tm2 {f : α → β} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    (h : LS f encIn encOut) :
    ∃ (M : Turing.TM2ComputableAux Bool Bool) (C d : ℕ), ∀ a,
      SpikyCVP.RunsWithin M (encIn a) (encOut (f a)) (C * ((encIn a).length + 1) ^ d) ∧
      HypRecov.SpaceWithin M (encIn a) (C * ((encIn a).length + 1)) := by
  obtain ⟨d, c, hc, hl⟩ := h
  beta_reduce at hc hl
  obtain ⟨M, k, hM⟩ := bridge_of_computableInTimeAndSpace hc
  refine ⟨M, (k + 1) * (2 * c + 1) + 4 * c + 5, d + 1, fun a => ⟨?_, ?_⟩⟩
  · refine runsWithin_mono (hM a).1 ?_
    have hout := hl a
    generalize (encOut (f a)).length = o at hout ⊢
    generalize hn : (encIn a).length = n
    have hP : 1 ≤ (n + 1) ^ d := Nat.one_le_pow _ _ (Nat.succ_pos n)
    have hQ : (n + 1) ^ (d + 1) = (n + 1) ^ d * (n + 1) := pow_succ _ _
    have hQP : (n + 1) ^ d ≤ (n + 1) ^ (d + 1) := by rw [hQ]; exact Nat.le_mul_of_pos_right _ (by omega)
    have hQN : n + 1 ≤ (n + 1) ^ (d + 1) := by rw [hQ]; exact Nat.le_mul_of_pos_left _ hP
    rw [hn] at hout
    generalize (n + 1) ^ d = P at hP hQP
    generalize (n + 1) ^ (d + 1) = Q at hQP hQN
    have h1 : c * (P + 1) + 1 ≤ (2 * c + 1) * Q := by nlinarith
    have h2 : (k + 1) * (c * (P + 1) + 1) ≤ (k + 1) * ((2 * c + 1) * Q) :=
      Nat.mul_le_mul_left _ h1
    have h3 : o ≤ 2 * c * Q := by nlinarith
    nlinarith
  · refine spaceWithin_mono (hM a).2 ?_
    have hout := hl a
    generalize (encOut (f a)).length = o at hout ⊢
    generalize (encIn a).length = n at hout ⊢
    have : 0 ≤ (k + 1) * (2 * c + 1) * (n + 1) := Nat.zero_le _
    nlinarith
def LSFun (f : List Bool → List Bool) : Prop :=
  ∃ c, ComputableTidilyInO f Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits (fun x => (x.length + 1) ^ c) (fun x => x.length + 1)
theorem lsFun_iff (f : List Bool → List Bool) : LSFun f ↔ LS f Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits :=
  ⟨fun ⟨c, h⟩ => ⟨c, h.computableInO⟩, fun ⟨c, h⟩ => ⟨c, h.tidy⟩⟩
theorem LSFun.tm2 {f : List Bool → List Bool} (h : LSFun f) :
    ∃ (M : Turing.TM2ComputableAux Bool Bool) (C d : ℕ), ∀ x,
      SpikyCVP.RunsWithin M x (f x) (C * (x.length + 1) ^ d) ∧
      HypRecov.SpaceWithin M x (C * (x.length + 1)) :=
  ((lsFun_iff f).1 h).tm2
theorem LS.mapWith {encP : π ↪ List Bool} {enc : α ↪ List Bool} {encB : β ↪ List Bool}
    {encIn : γ ↪ List Bool} {f : π × α → β} {par : γ → π} {list : γ → List α}
    (hf : LS f (encPair encP enc) encB) (hpar : LS par encIn encP)
    (hlist : LS list encIn (encList enc))
    (hout : LinB (fun x => (encIn x).length)
      (fun x => (encList encB ((list x).map fun a => f (par x, a))).length)) :
    LS (fun x => (list x).map fun a => f (par x, a)) encIn (encList encB) := by
  have hpB := hpar.length_le
  have hlB := hlist.length_le
  obtain ⟨cp, hcp⟩ := _root_.id hpB
  obtain ⟨cl, hcl⟩ := _root_.id hlB
  obtain ⟨df, hf'⟩ := hf
  obtain ⟨dp, hp'⟩ := hpar
  obtain ⟨dl, hl'⟩ := hlist
  have h := ComputableInO.mapWith hf' hp' hl'
  set K := 2 * cp + cl + 2 with hK
  have hpair : ∀ x, ∀ a ∈ list x, (encPair encP enc (par x, a)).length ≤
      K * ((encIn x).length + 1) := by
    intro x a ha
    rw [length_encPair]
    have := hcp x
    have := hcl x
    have := length_le_encList_of_mem enc ha
    rw [hK]
    nlinarith
  have hTf : ∀ x, listMax (fun a => ((encPair encP enc (par x, a)).length + 1) ^ df) (list x) ≤
      (K * ((encIn x).length + 1) + 1) ^ df := fun x =>
    listMax_le fun a ha => Nat.pow_le_pow_left (by have := hpair x a ha; omega) df
  have hSf : ∀ x, listMax (fun a => (encPair encP enc (par x, a)).length + 1) (list x) ≤
      K * ((encIn x).length + 1) + 1 := fun x =>
    listMax_le fun a ha => by have := hpair x a ha; omega
  have hlen : LinB (fun x => (encIn x).length) (fun x => (list x).length + 1) :=
    (hlB.add (LinB.const 1)).mono
      (fun x => by have := length_le_length_encList enc (list x); omega)
  have hR : LinB (fun x => (encIn x).length) (fun x => K * ((encIn x).length + 1) + 1) :=
    (LinB.const_mul K linB_succ).add (LinB.const 1)
  refine LS.of_poly h ?_ ?_
  · refine ((((LinB.self.poly.add (polyBounded_succ_pow dp)).add (polyBounded_succ_pow dl)).add
      (hlen.poly.mul (((hpB.poly.add hlB.poly).add hout.poly).add (hR.poly.pow df))))).mono ?_
    intro x
    have := hTf x
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_left this _)) _
  · refine (((((LinB.self.add linB_succ).add linB_succ).add hpB).add hlB).add hout).add hR
      |>.mono ?_
    intro x
    have := hSf x
    exact Nat.add_le_add_left this _
end HypRecov.LS

end
section
set_option linter.dupNamespace false
namespace HypRecov.LS
open Turing.MultiTapeTM
variable {α β γ δ π : Type}
theorem length_encList_map_le {encA : α ↪ List Bool} {encB : β ↪ List Bool} (f : α → β)
    (c : ℕ) (hf : ∀ a, (encB (f a)).length ≤ c * ((encA a).length + 1)) (l : List α) :
    (encList encB (l.map f)).length ≤ (2 * c + 1) * (encList encA l).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, encList_cons, List.length_append, length_frame]
    have := hf a
    nlinarith
theorem LS.map {enc : α ↪ List Bool} {encB : β ↪ List Bool} {encIn : γ ↪ List Bool}
    {f : α → β} {list : γ → List α} (hf : LS f enc encB) (hlist : LS list encIn (encList enc)) :
    LS (fun x => (list x).map f) encIn (encList encB) := by
  have hf2 : LS (fun p : Unit × α => f p.2) (encPair encUnit enc) encB := hf.comp LS.snd
  obtain ⟨c, hc⟩ := hf.length_le
  have h := LS.mapWith (par := fun _ => ()) hf2 (LS.const ()) hlist
    (((hlist.length_le).const_mul (2 * c + 1)).mono fun x =>
      length_encList_map_le f c hc (list x))
  exact h
theorem LS.natAdd : LS (fun p : ℕ × ℕ => p.1 + p.2) (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat :=
  ⟨2, ComputableInO.natAdd⟩
theorem LS.natMul : LS (fun p : ℕ × ℕ => p.1 * p.2) (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat :=
  ⟨3, ComputableInO.natMul⟩
theorem LS.natSub : LS (fun p : ℕ × ℕ => p.2 - p.1) (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat :=
  ⟨2, ComputableInO.natSub⟩
theorem LS.natLt : LS (fun p : ℕ × ℕ => decide (p.1 < p.2)) (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat) encBool :=
  LS.of_linear ComputableInDegree.natLt
theorem LS.natLe : LS (fun p : ℕ × ℕ => decide (p.1 ≤ p.2)) (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat) encBool :=
  LS.of_linear ComputableInDegree.natLe
theorem LS.natEq : LS (fun p : ℕ × ℕ => decide (p.1 = p.2)) (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat) encBool :=
  LS.of_linear ComputableInDegree.natEq
section Compose
variable {encIn : γ ↪ List Bool} {f g : γ → ℕ}
theorem LS.add' (hf : LS f encIn Turing.MultiTapeTM.encNat) (hg : LS g encIn Turing.MultiTapeTM.encNat) :
    LS (fun x => f x + g x) encIn Turing.MultiTapeTM.encNat := LS.natAdd.comp (hf.prod hg)
theorem LS.mul' (hf : LS f encIn Turing.MultiTapeTM.encNat) (hg : LS g encIn Turing.MultiTapeTM.encNat) :
    LS (fun x => f x * g x) encIn Turing.MultiTapeTM.encNat := LS.natMul.comp (hf.prod hg)
theorem LS.sub' (hf : LS f encIn Turing.MultiTapeTM.encNat) (hg : LS g encIn Turing.MultiTapeTM.encNat) :
    LS (fun x => f x - g x) encIn Turing.MultiTapeTM.encNat := LS.natSub.comp (hg.prod hf)
theorem LS.lt' (hf : LS f encIn Turing.MultiTapeTM.encNat) (hg : LS g encIn Turing.MultiTapeTM.encNat) :
    LS (fun x => decide (f x < g x)) encIn encBool := LS.natLt.comp (hf.prod hg)
theorem LS.le' (hf : LS f encIn Turing.MultiTapeTM.encNat) (hg : LS g encIn Turing.MultiTapeTM.encNat) :
    LS (fun x => decide (f x ≤ g x)) encIn encBool := LS.natLe.comp (hf.prod hg)
theorem LS.eq' (hf : LS f encIn Turing.MultiTapeTM.encNat) (hg : LS g encIn Turing.MultiTapeTM.encNat) :
    LS (fun x => decide (f x = g x)) encIn encBool := LS.natEq.comp (hf.prod hg)
end Compose
def modStep (m r : ℕ) (b : Bool) : ℕ :=
  if Nat.bit b r < m then Nat.bit b r
  else if Nat.bit b r - m < m then Nat.bit b r - m else 0
def modFold (a m : ℕ) : ℕ := a.bits.reverse.foldl (modStep m) 0
def natMod (p : ℕ × ℕ) : ℕ := if p.2 = 0 then p.1 else modFold p.1 p.2
theorem modStep_eq {m r : ℕ} (b : Bool) (hr : r < m) : modStep m r b = Nat.bit b r % m := by
  have hb : Nat.bit b r = 2 * r + b.toNat := Nat.bit_val b r
  have hbt : b.toNat ≤ 1 := Bool.toNat_le b
  unfold modStep
  split_ifs with h1 h2
  · exact (Nat.mod_eq_of_lt h1).symm
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt h2]
  · omega
theorem modStep_lt {m r : ℕ} (b : Bool) (hm : 0 < m) : modStep m r b < m := by
  unfold modStep
  split_ifs <;> omega
theorem foldl_bit_eq (l : List Bool) (x : ℕ) :
    l.foldl (fun acc b => Nat.bit b acc) x = x * 2 ^ l.length +
      l.foldl (fun acc b => Nat.bit b acc) 0 := by
  induction l generalizing x with
  | nil => simp
  | cons b l ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih, ih (Nat.bit b 0), Nat.bit_val, Nat.bit_val]
    ring
theorem foldl_modStep {m : ℕ} (hm : 0 < m) (l : List Bool) {r : ℕ} (hr : r < m) :
    l.foldl (modStep m) r = (l.foldl (fun acc b => Nat.bit b acc) r) % m := by
  induction l generalizing r with
  | nil => simp [Nat.mod_eq_of_lt hr]
  | cons b l ih =>
    simp only [List.foldl_cons]
    rw [ih (modStep_lt b hm), modStep_eq b hr, foldl_bit_eq, foldl_bit_eq l (Nat.bit b r),
      Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
theorem foldl_bit_bits_reverse (a : ℕ) :
    a.bits.reverse.foldl (fun acc b => Nat.bit b acc) 0 = a := by
  rw [List.foldl_reverse]
  exact Nat.foldr_bit_bits a
theorem modFold_eq {a m : ℕ} (hm : 0 < m) : modFold a m = a % m := by
  unfold modFold
  rw [foldl_modStep hm _ hm, foldl_bit_bits_reverse]
theorem natMod_eq (p : ℕ × ℕ) : natMod p = p.1 % p.2 := by
  unfold natMod
  split_ifs with h
  · simp [h]
  · exact modFold_eq (Nat.pos_of_ne_zero h)
theorem modFold_le (m : ℕ) (l : List Bool) : l.foldl (modStep m) 0 ≤ m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · suffices ∀ r, r = 0 → l.foldl (modStep 0) r = 0 by simp [this 0 rfl]
    intro r hr
    induction l generalizing r with
    | nil => simpa using hr
    | cons b l ih =>
      simp only [List.foldl_cons]
      exact ih _ (by subst hr; unfold modStep; split_ifs <;> simp_all [Nat.bit_val])
  · suffices ∀ r, r < m → l.foldl (modStep m) r < m from (this 0 hm).le
    intro r hr
    induction l generalizing r with
    | nil => simpa using hr
    | cons b l ih => exact ih _ (modStep_lt b hm)
theorem length_bits_le_of_le {a b : ℕ} (h : a ≤ b) : a.bits.length ≤ b.bits.length := by
  rw [Nat.size_eq_bits_len, Nat.size_eq_bits_len]
  exact Nat.size_le_size h
theorem foldl_pairStep {σ : Type} (g : ℕ → σ → Bool → σ) (m : ℕ) (r : σ) (l : List Bool) :
    l.foldl (fun q b => (q.1, g q.1 q.2 b)) (m, r) = (m, l.foldl (g m) r) := by
  induction l generalizing r with
  | nil => rfl
  | cons b l ih => exact ih _
theorem LS.bits : LS Nat.bits Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encBits := LS.of_eq fun _ => rfl
theorem LS.bitsReverse : LS List.reverse Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits :=
  LS.of_linear ComputableInDegree.bitsReverse
theorem LS.natBit : LS (fun p : ℕ × Bool => Nat.bit p.2 p.1) (encPair Turing.MultiTapeTM.encNat encBool) Turing.MultiTapeTM.encNat := by
  have hr : LS (fun p : ℕ × Bool => p.1) (encPair Turing.MultiTapeTM.encNat encBool) Turing.MultiTapeTM.encNat := LS.fst
  have hb : LS (fun p : ℕ × Bool => p.2) (encPair Turing.MultiTapeTM.encNat encBool) encBool := LS.snd
  have h := (hr.add' hr).add' (LS.ite hb (LS.const 1) (LS.const 0))
  refine h.congr fun p => ?_
  rw [Nat.bit_val]
  cases p.2 <;> simp <;> ring
theorem LS.modStep :
    LS (fun q : (ℕ × ℕ) × Bool => modStep q.1.1 q.1.2 q.2)
      (encPair (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat) encBool) Turing.MultiTapeTM.encNat := by
  have hm : LS (fun q : (ℕ × ℕ) × Bool => q.1.1) (encPair (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat) encBool)
      Turing.MultiTapeTM.encNat := LS.fst.comp LS.fst
  have hr : LS (fun q : (ℕ × ℕ) × Bool => q.1.2) (encPair (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat) encBool)
      Turing.MultiTapeTM.encNat := LS.snd.comp LS.fst
  have hb : LS (fun q : (ℕ × ℕ) × Bool => q.2) (encPair (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat) encBool)
      encBool := LS.snd
  have ht := LS.natBit.comp (hr.prod hb)
  have h := LS.ite (ht.lt' hm) ht (LS.ite ((ht.sub' hm).lt' hm) (ht.sub' hm) (LS.const 0))
  refine h.congr fun q => ?_
  simp only [HypRecov.LS.modStep, decide_eq_true_eq]
theorem LS.modFold : LS (fun p : ℕ × ℕ => modFold p.1 p.2) (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat := by
  have hlist : LS (fun p : ℕ × ℕ => p.1.bits.reverse) (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encBits :=
    LS.bitsReverse.comp (LS.bits.comp LS.fst)
  have hinit : LS (fun p : ℕ × ℕ => (p.2, 0)) (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat) (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat) :=
    LS.snd.prod (LS.const 0)
  have hstep : LS (fun q : (ℕ × ℕ) × Bool => (q.1.1, HypRecov.LS.modStep q.1.1 q.1.2 q.2))
      (encPair (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat) encBool) (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat) :=
    (LS.fst.comp LS.fst).prod LS.modStep
  have h := LS.foldl (encA := encBool) (encL := Turing.MultiTapeTM.encBits)
    (list := fun p : ℕ × ℕ => p.1.bits.reverse) (init := fun p : ℕ × ℕ => (p.2, 0))
    (step := fun s b => (s.1, HypRecov.LS.modStep s.1 s.2 b)) hlist hinit hstep ⟨3, fun p i _ => by
    rw [foldl_pairStep HypRecov.LS.modStep]
    have h1 := length_bits_le_of_le (modFold_le p.2 (p.1.bits.reverse.take i))
    simp only [length_encPair, encNat_apply] at h1 ⊢
    omega⟩
  refine (LS.snd.comp h).congr fun p => ?_
  rw [foldl_pairStep HypRecov.LS.modStep]
  rfl
theorem LS.natMod : LS (fun p : ℕ × ℕ => p.1 % p.2) (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat := by
  have h := LS.ite ((LS.snd).eq' (LS.const 0)) LS.fst LS.modFold
  refine h.congr fun p => ?_
  rw [← natMod_eq]
  simp only [HypRecov.LS.natMod, decide_eq_true_eq]
theorem LS.mod' {encIn : γ ↪ List Bool} {f g : γ → ℕ} (hf : LS f encIn Turing.MultiTapeTM.encNat)
    (hg : LS g encIn Turing.MultiTapeTM.encNat) : LS (fun x => f x % g x) encIn Turing.MultiTapeTM.encNat := LS.natMod.comp (hf.prod hg)
theorem example_reverse : LSFun List.reverse := (lsFun_iff _).2 LS.bitsReverse
theorem example_addMod :
    LS (fun p : ℕ × ℕ × ℕ => (p.1 + p.2.1) % p.2.2) (encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat))
      Turing.MultiTapeTM.encNat :=
  (LS.fst.add' (LS.fst.comp LS.snd)).mod' (LS.snd.comp LS.snd)
theorem example_mulMod :
    LS (fun p : ℕ × ℕ × ℕ => (p.1 * p.2.1) % p.2.2) (encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat))
      Turing.MultiTapeTM.encNat :=
  (LS.fst.mul' (LS.fst.comp LS.snd)).mod' (LS.snd.comp LS.snd)
theorem example_xorFold :
    LS (fun x : List Bool => x.foldl (fun acc b => xor acc b) false) Turing.MultiTapeTM.encBits encBool :=
  LS.foldl (encA := encBool) (encL := Turing.MultiTapeTM.encBits) LS.id (LS.const false)
    (LS.of_finite (fun p : Bool × Bool => xor p.1 p.2)) ⟨1, fun x i _ => by simp⟩
theorem example_xorFold_tm2 :
    ∃ (M : Turing.TM2ComputableAux Bool Bool) (C d : ℕ), ∀ x : List Bool,
      SpikyCVP.RunsWithin M x [x.foldl (fun acc b => xor acc b) false] (C * (x.length + 1) ^ d) ∧
      HypRecov.SpaceWithin M x (C * (x.length + 1)) :=
  example_xorFold.tm2
end HypRecov.LS

end
section
set_option linter.dupNamespace false
namespace HypRecov.LS
open Turing.MultiTapeTM
variable {α β γ : Type}
def encCtrl : Fin 17 ↪ List Bool :=
  ⟨fun c => List.replicate c.val true, fun a b h => Fin.ext (by simpa using congrArg List.length h)⟩
abbrev encReg : ℕ × ℕ × ℕ ↪ List Bool := encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat)
abbrev encUS : (Fin 17 × List Bool) × List (ℕ × ℕ × ℕ) ↪ List Bool :=
  encPair (encPair encCtrl Turing.MultiTapeTM.encBits) (encList encReg)
theorem LS.append {encIn : γ ↪ List Bool} {f g : γ → List Bool} (hf : LS f encIn Turing.MultiTapeTM.encBits)
    (hg : LS g encIn Turing.MultiTapeTM.encBits) : LS (fun x => f x ++ g x) encIn Turing.MultiTapeTM.encBits := by
  obtain ⟨d₁, hf'⟩ := hf
  obtain ⟨d₂, hg'⟩ := hg
  exact LS.of_poly (ComputableInO.append hf' hg' (g := fun x => f x ++ g x) fun _ => rfl)
    ((polyBounded_succ_pow d₁).add (polyBounded_succ_pow d₂)) (linB_succ.add linB_succ)
theorem LS.singleton : LS (fun b : Bool => [b]) encBool Turing.MultiTapeTM.encBits := LS.of_eq fun _ => rfl
theorem LS.getLastD : LS (fun l : List Bool => l.getLast?.getD false) Turing.MultiTapeTM.encBits encBool :=
  LS.of_poly (ComputableInO.optionGetD false (ComputableInO.of_linear ComputableInDegree.bitsGetLast?))
    LinB.self.poly LinB.self
theorem length_bits_add_le (a b : ℕ) :
    (a + b).bits.length ≤ a.bits.length + b.bits.length + 1 := by
  rw [Nat.size_eq_bits_len, Nat.size_eq_bits_len, Nat.size_eq_bits_len, Nat.size_le]
  have ha := Nat.lt_size_self a
  have hb := Nat.lt_size_self b
  have h1 : 2 ^ a.size ≤ 2 ^ (a.size + b.size) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 2 ^ b.size ≤ 2 ^ (a.size + b.size) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [pow_succ]
  omega
theorem length_encReg_regStep (b : Bool) (t : ℕ × ℕ × ℕ) :
    (encReg (regStep b t)).length ≤ 5 * ((encReg t).length + 1) := by
  obtain ⟨m, r, p⟩ := t
  simp only [regStep, length_encPair, encNat_apply]
  have h1 := length_bits_le_of_le (Nat.mod_le (r + (if b then p else 0)) m)
  have h2 := length_bits_le_of_le (Nat.mod_le (p + p) m)
  have h3 := length_bits_add_le r (if b then p else 0)
  have h4 := length_bits_add_le p p
  have h5 : (if b then p else 0).bits.length ≤ p.bits.length := by
    split_ifs <;> simp
  omega
theorem length_regResidue (sgn : Bool) (t : ℕ × ℕ × ℕ) :
    (Turing.MultiTapeTM.encNat (regResidue sgn t)).length ≤ 1 * ((encReg t).length + 1) := by
  obtain ⟨m, r, p⟩ := t
  simp only [regResidue, length_encPair, encNat_apply]
  split_ifs
  · have := length_bits_le_of_le ((Nat.mod_le (m - r) m).trans (Nat.sub_le m r))
    omega
  · omega
section Step
variable (mods : List Bool → List ℕ)
theorem LS.initReg : LS HypRecov.LS.initReg Turing.MultiTapeTM.encNat encReg :=
  (LS.id.prod ((LS.const 0).prod ((LS.const 1).mod' LS.id))).congr fun _ => rfl
theorem LS.regStep :
    LS (fun q : Bool × (ℕ × ℕ × ℕ) => HypRecov.LS.regStep q.1 q.2) (encPair encBool encReg)
      encReg := by
  have hb : LS (fun q : Bool × (ℕ × ℕ × ℕ) => q.1) (encPair encBool encReg) encBool := LS.fst
  have hm : LS (fun q : Bool × (ℕ × ℕ × ℕ) => q.2.1) (encPair encBool encReg) Turing.MultiTapeTM.encNat :=
    LS.fst.comp LS.snd
  have hr : LS (fun q : Bool × (ℕ × ℕ × ℕ) => q.2.2.1) (encPair encBool encReg) Turing.MultiTapeTM.encNat :=
    LS.fst.comp (LS.snd.comp LS.snd)
  have hp : LS (fun q : Bool × (ℕ × ℕ × ℕ) => q.2.2.2) (encPair encBool encReg) Turing.MultiTapeTM.encNat :=
    LS.snd.comp (LS.snd.comp LS.snd)
  exact (hm.prod (((hr.add' (LS.ite hb hp (LS.const 0))).mod' hm).prod
    ((hp.add' hp).mod' hm))).congr fun _ => rfl
theorem LS.regResidue :
    LS (fun q : Bool × (ℕ × ℕ × ℕ) => HypRecov.LS.regResidue q.1 q.2) (encPair encBool encReg)
      Turing.MultiTapeTM.encNat := by
  have hb : LS (fun q : Bool × (ℕ × ℕ × ℕ) => q.1) (encPair encBool encReg) encBool := LS.fst
  have hm : LS (fun q : Bool × (ℕ × ℕ × ℕ) => q.2.1) (encPair encBool encReg) Turing.MultiTapeTM.encNat :=
    LS.fst.comp LS.snd
  have hr : LS (fun q : Bool × (ℕ × ℕ × ℕ) => q.2.2.1) (encPair encBool encReg) Turing.MultiTapeTM.encNat :=
    LS.fst.comp (LS.snd.comp LS.snd)
  exact (LS.ite hb ((hm.sub' hr).mod' hm) hr).congr fun _ => rfl
theorem LS.updStep (hmods : LS mods Turing.MultiTapeTM.encBits (encList Turing.MultiTapeTM.encNat)) :
    LS (fun p : ((Fin 17 × List Bool) × List (ℕ × ℕ × ℕ)) × Bool =>
      HypRecov.LS.updStep mods p.1 p.2) (encPair encUS encBool) encUS := by
  have hc : LS (fun p : ((Fin 17 × List Bool) × List (ℕ × ℕ × ℕ)) × Bool => p.1.1.1)
      (encPair encUS encBool) encCtrl := LS.fst.comp (LS.fst.comp LS.fst)
  have hbuf : LS (fun p : ((Fin 17 × List Bool) × List (ℕ × ℕ × ℕ)) × Bool => p.1.1.2)
      (encPair encUS encBool) Turing.MultiTapeTM.encBits := LS.snd.comp (LS.fst.comp LS.fst)
  have hregs : LS (fun p : ((Fin 17 × List Bool) × List (ℕ × ℕ × ℕ)) × Bool => p.1.2)
      (encPair encUS encBool) (encList encReg) := LS.snd.comp LS.fst
  have hb : LS (fun p : ((Fin 17 × List Bool) × List (ℕ × ℕ × ℕ)) × Bool => p.2)
      (encPair encUS encBool) encBool := LS.snd
  have hctrl := (LS.of_finite (fun q : Fin 17 × Bool => ctrlNext q.1 q.2)
    (encIn := encPair encCtrl encBool) (encOut := encCtrl)).comp (hc.prod hb)
  have hsnoc := hbuf.append (LS.singleton.comp hb)
  have hle := (LS.of_finite (fun c : Fin 17 => decide (c.val ≤ 13)) (encIn := encCtrl)
    (encOut := encBool)).comp hc
  have he13 := (LS.of_finite (fun c : Fin 17 => decide (c.val = 13)) (encIn := encCtrl)
    (encOut := encBool)).comp hc
  have he15 := (LS.of_finite (fun c : Fin 17 => decide (c.val = 15)) (encIn := encCtrl)
    (encOut := encBool)).comp hc
  have hinit := LS.map LS.initReg (hmods.comp hsnoc)
  have hupd := LS.mapWith (par := fun p : ((Fin 17 × List Bool) × List (ℕ × ℕ × ℕ)) × Bool => p.2)
    (list := fun p => p.1.2) LS.regStep hb hregs
    ((hregs.length_le.const_mul 11).mono fun p =>
      length_encList_map_le (encA := encReg) (encB := encReg) _ 5
        (fun t => length_encReg_regStep p.2 t) p.1.2)
  have h := (hctrl.prod (LS.ite hle hsnoc hbuf)).prod
    (LS.ite he13 hinit (LS.ite he15 hupd hregs))
  refine h.congr fun p => ?_
  simp only [HypRecov.LS.updStep, decide_eq_true_eq]
theorem LS.updFinish (h : List Bool × List ℕ → List Bool)
    (hh : LS h (encPair Turing.MultiTapeTM.encBits (encList Turing.MultiTapeTM.encNat)) Turing.MultiTapeTM.encBits) :
    LS (HypRecov.LS.updFinish h) encUS Turing.MultiTapeTM.encBits := by
  have hbuf : LS (fun st : (Fin 17 × List Bool) × List (ℕ × ℕ × ℕ) => st.1.2) encUS Turing.MultiTapeTM.encBits :=
    LS.snd.comp LS.fst
  have hregs : LS (fun st : (Fin 17 × List Bool) × List (ℕ × ℕ × ℕ) => st.2) encUS
      (encList encReg) := LS.snd
  have hsgn := LS.getLastD.comp hbuf
  have hres := LS.mapWith (par := fun st : (Fin 17 × List Bool) × List (ℕ × ℕ × ℕ) =>
      st.1.2.getLast?.getD false) (list := fun st => st.2) LS.regResidue hsgn hregs
    ((hregs.length_le.const_mul 3).mono fun st =>
      length_encList_map_le (encA := encReg) (encB := Turing.MultiTapeTM.encNat) _ 1
        (fun t => length_regResidue _ t) st.2)
  exact (hh.comp (hbuf.prod hres)).congr fun _ => rfl
end Step
end HypRecov.LS

end
section
set_option linter.dupNamespace false
namespace HypRecov.LS
open Turing.MultiTapeTM (frame encPair encList encBool length_encPair encList_cons length_frame
  encNat_apply encList_nil)
def below : Fin 17 → List Bool → Prop
  | _, [] => True
  | c, b :: w => c.val < 13 ∧ below (ctrlNext c b) w
theorem below_append (c : Fin 17) (u v : List Bool) :
    below c (u ++ v) ↔ below c u ∧ below (u.foldl ctrlNext c) v := by
  induction u generalizing c with
  | nil => simp [below]
  | cons b u ih => simp [below, ih, and_assoc]
theorem frame_cons' (b : Bool) (w : List Bool) : frame (b :: w) = true :: b :: frame w := rfl
theorem frame_nil' : frame [] = [false] := rfl
theorem frame_loop (c d e : Fin 17) (hc : c.val < 13) (hd : d.val < 13)
    (h1 : ctrlNext c true = d) (h2 : ∀ b, ctrlNext d b = c) (h3 : ctrlNext c false = e)
    (w : List Bool) : below c (frame w) ∧ (frame w).foldl ctrlNext c = e := by
  induction w with
  | nil => simp [below, hc, h3]
  | cons b w ih =>
    rw [frame_cons']
    simp only [below, List.foldl_cons, h1, h2]
    exact ⟨⟨hc, hd, ih.1⟩, ih.2⟩
theorem encNat_eq_frame (x : ℕ) : HypRecov.encNat x = frame x.bits := rfl
theorem encBits_eq_frame (l : List Bool) : HypRecov.encBits l = frame l := rfl
theorem set_loop {n : ℕ} (l : List (Fin n)) :
    below 10 (l.flatMap fun v => true :: frame v.val.bits) ∧
      (l.flatMap fun v => true :: frame v.val.bits).foldl ctrlNext 10 = 10 := by
  induction l with
  | nil => simp [below]
  | cons v l ih =>
    rw [List.flatMap_cons, below_append, List.foldl_append]
    have hf := frame_loop 11 12 10 (by decide) (by decide) (by decide) (by decide) (by decide)
      (v.val.bits)
    simp only [below, List.foldl_cons, show ctrlNext 10 true = 11 by decide]
    refine ⟨⟨⟨by decide, hf.1⟩, ?_⟩, ?_⟩
    · rw [hf.2]; exact ih.1
    · rw [hf.2]; exact ih.2
def updPre0 {n : ℕ} (r k m : ℕ) (s : List Bool) (A : Finset (Fin n)) : List Bool :=
  encParams n r k m ++ HypRecov.encBits s ++ encSet A
def updPrefix {n : ℕ} (r k m : ℕ) (s : List Bool) (A : Finset (Fin n)) (Δ : ℤ) : List Bool :=
  updPre0 r k m s A ++ [decide (Δ < 0)]
theorem encUpd_eq {n : ℕ} (r k m : ℕ) (s : List Bool) (A : Finset (Fin n)) (Δ : ℤ) :
    encUpd r k m s A Δ = updPrefix r k m s A Δ ++ frame Δ.natAbs.bits := by
  simp only [encUpd, updPrefix, updPre0, encInt, encNat_eq_frame, List.append_assoc,
    List.singleton_append]
theorem pre0_ctrl {n : ℕ} (r k m : ℕ) (s : List Bool) (A : Finset (Fin n)) :
    below 0 (updPre0 r k m s A) ∧ (updPre0 r k m s A).foldl ctrlNext 0 = 13 := by
  have w0 := frame_loop 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)
  have w1 := frame_loop 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  have w2 := frame_loop 4 5 6 (by decide) (by decide) (by decide) (by decide) (by decide)
  have w3 := frame_loop 6 7 8 (by decide) (by decide) (by decide) (by decide) (by decide)
  have w4 := frame_loop 8 9 10 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hs := set_loop ((List.finRange n).filter fun v => decide (v ∈ A))
  simp only [updPre0, encParams, encSet, encNat_eq_frame, encBits_eq_frame, below_append,
    List.foldl_append, (w0 _).2, (w1 _).2, (w2 _).2, (w3 _).2, (w4 _).2, hs.2]
  refine ⟨?_, by decide⟩
  simp [below, hs.1, (w0 _).1, (w1 _).1, (w2 _).1, (w3 _).1, (w4 _).1]
section Run
variable (mods : List Bool → List ℕ)
theorem run_below (c : Fin 17) (buf : List Bool) (regs : List (ℕ × ℕ × ℕ)) (w : List Bool)
    (hb : below c w) :
    w.foldl (updStep mods) ((c, buf), regs) = ((w.foldl ctrlNext c, buf ++ w), regs) := by
  induction w generalizing c buf with
  | nil => simp
  | cons b w ih =>
    obtain ⟨hc, hw⟩ := hb
    simp only [List.foldl_cons]
    have : updStep mods ((c, buf), regs) b = ((ctrlNext c b, buf ++ [b]), regs) := by
      simp only [updStep, show c.val ≤ 13 by omega, show c.val ≠ 13 by omega,
        show c.val ≠ 15 by omega, if_true, if_false]
    rw [this, ih _ _ hw]
    simp
def regsOf (l : List ℕ) (R P : ℕ) : List (ℕ × ℕ × ℕ) := l.map fun q => (q, R % q, P % q)
def DInv (pre : List Bool) (st : (Fin 17 × List Bool) × List (ℕ × ℕ × ℕ)) : Prop :=
  14 ≤ st.1.1.val ∧ st.1.2 = pre ∧ ∃ R P, st.2 = regsOf (mods pre) R P
theorem ctrlNext_ge14 : ∀ c : Fin 17, 14 ≤ c.val → ∀ b, 14 ≤ (ctrlNext c b).val := by decide
theorem regStep_regsOf (l : List ℕ) (R P : ℕ) (b : Bool) :
    (regsOf l R P).map (regStep b) = regsOf l (R + if b then P else 0) (P + P) := by
  simp only [regsOf, List.map_map]
  refine List.map_congr_left fun q _ => ?_
  simp only [Function.comp_apply, regStep, Prod.mk.injEq, true_and]
  constructor
  · cases b <;> simp [Nat.add_mod]
  · exact (Nat.add_mod P P q).symm
theorem dinv_step (pre : List Bool) (st : (Fin 17 × List Bool) × List (ℕ × ℕ × ℕ)) (b : Bool)
    (h : DInv mods pre st) : DInv mods pre (updStep mods st b) := by
  obtain ⟨hc, hbuf, R, P, hregs⟩ := h
  refine ⟨ctrlNext_ge14 _ hc b, ?_, ?_⟩
  · simp only [updStep, show ¬ st.1.1.val ≤ 13 by omega, if_false, hbuf]
  · simp only [updStep, show st.1.1.val ≠ 13 by omega, if_false]
    split_ifs
    · exact ⟨_, _, by rw [hregs, regStep_regsOf]⟩
    · exact ⟨R, P, hregs⟩
theorem dinv_foldl (pre : List Bool) (w : List Bool)
    (st : (Fin 17 × List Bool) × List (ℕ × ℕ × ℕ)) (h : DInv mods pre st) :
    DInv mods pre (w.foldl (updStep mods) st) := by
  induction w generalizing st with
  | nil => exact h
  | cons b w ih => exact ih _ (dinv_step mods pre st b h)
def bitsVal (l : List Bool) : ℕ := l.foldr Nat.bit 0
theorem bitsVal_bits (a : ℕ) : bitsVal a.bits = a := Nat.foldr_bit_bits a
theorem delta_run (pre : List Bool) (L : List Bool) (R P : ℕ) :
    (frame L).foldl (updStep mods) ((14, pre), regsOf (mods pre) R P) =
      ((16, pre), regsOf (mods pre) (R + P * bitsVal L) (P * 2 ^ L.length)) := by
  induction L generalizing R P with
  | nil =>
    rw [frame_nil']
    simp [updStep, ctrlNext, bitsVal]
  | cons b L ih =>
    rw [frame_cons']
    simp only [List.foldl_cons]
    have e1 : updStep mods ((14, pre), regsOf (mods pre) R P) true =
        ((15, pre), regsOf (mods pre) R P) := by
      simp [updStep, ctrlNext]
    have e2 : updStep mods ((15, pre), regsOf (mods pre) R P) b =
        ((14, pre), regsOf (mods pre) (R + if b then P else 0) (P + P)) := by
      rw [← regStep_regsOf]
      simp [updStep, ctrlNext]
    rw [e1, e2, ih]
    have h1 : R + (if b then P else 0) + (P + P) * bitsVal L = R + P * bitsVal (b :: L) := by
      simp only [bitsVal, List.foldr_cons, Nat.bit_val]
      cases b <;> simp <;> ring
    have h2 : (P + P) * 2 ^ L.length = P * 2 ^ (b :: L).length := by
      simp only [List.length_cons, pow_succ]; ring
    rw [h1, h2]
end Run
end HypRecov.LS

end
section
set_option linter.dupNamespace false
namespace HypRecov.LS
open Turing.MultiTapeTM
variable {σ ω : Type}
theorem take_succ_foldl {step : σ → Bool → σ} {init : σ} {l : List Bool} {i : ℕ}
    (hi : i < l.length) :
    (l.take (i + 1)).foldl step init = step ((l.take i).foldl step init) (l.getD i false) := by
  rw [List.take_succ_eq_append_getElem hi, List.foldl_append, List.getD_eq_getElem _ _ hi]
  rfl
theorem arith_time {n SR b g o L Y A c1 cf k df : ℕ} (hY1 : 1 ≤ Y) (hYL : L + 1 ≤ Y)
    (hsum : SR ≤ n * (A * Y)) (hB : b ≤ L) (hg : g ≤ L) (hT2 : cf * (g + 1) ^ df ≤ cf * Y)
    (hout : o ≤ cf * (g + 1 + 1)) :
    n + (k + 1) * (c1 * (SR + b + 1) + cf * ((g + 1) ^ df + 1) + 4 * g + 9 + 1) + o + 3 ≤
      (1 + (k + 1) * (c1 * (A + 1) + 2 * cf + 14) + 3 * cf + 3) * (n + 1) * Y := by
  generalize hP : (g + 1) ^ df = P at hT2 ⊢
  have hW : (1 + (k + 1) * (c1 * (A + 1) + 2 * cf + 14) + 3 * cf + 3) * (n + 1) * Y =
      (1 + (k + 1) * (c1 * (A + 1) + 2 * cf + 14) + 3 * cf + 3) * ((n + 1) * Y) := by ring
  rw [hW]
  generalize hWd : (n + 1) * Y = W
  have hWY : Y ≤ W := by rw [← hWd]; nlinarith
  have hWn : n + 1 ≤ W := by rw [← hWd]; nlinarith
  have h1 : SR + b + 1 ≤ (A + 1) * W := by
    have : n * (A * Y) + Y ≤ (A + 1) * W := by rw [← hWd]; nlinarith
    omega
  have h2 : c1 * (SR + b + 1) ≤ c1 * (A + 1) * W := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ h1
  have h3 : cf * (P + 1) ≤ 2 * cf * W := by
    have : cf ≤ cf * Y := Nat.le_mul_of_pos_right _ hY1
    have : cf * Y ≤ cf * W := Nat.mul_le_mul_left _ hWY
    rw [Nat.mul_add, Nat.mul_one]; nlinarith
  have h4 : 4 * g + 9 + 1 ≤ 14 * W := by omega
  have h5 : c1 * (SR + b + 1) + cf * (P + 1) + 4 * g + 9 + 1 ≤
      (c1 * (A + 1) + 2 * cf + 14) * W := by
    rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc 2 cf W]; nlinarith
  have h6 := Nat.mul_le_mul_left (k + 1) h5
  have h7 : o ≤ 2 * cf * W := by
    have : cf * (g + 1 + 1) ≤ cf * (2 * W) := Nat.mul_le_mul_left _ (by omega)
    nlinarith
  have h8 : (k + 1) * ((c1 * (A + 1) + 2 * cf + 14) * W) =
      (k + 1) * (c1 * (A + 1) + 2 * cf + 14) * W := by ring
  rw [h8] at h6
  have h9 : (1 + (k + 1) * (c1 * (A + 1) + 2 * cf + 14) + 3 * cf + 3) * W =
      W + (k + 1) * (c1 * (A + 1) + 2 * cf + 14) * W + 3 * cf * W + 3 * W := by ring
  rw [h9]
  have : 2 * cf * W ≤ 3 * cf * W := Nat.mul_le_mul_right _ (by omega)
  omega
theorem arith_space {q b g o L c1 cs cf c2 : ℕ} (hQ : q ≤ cs * (2 * L + 4)) (hB : b ≤ L)
    (hg : g ≤ L) (hout : o ≤ cf * (g + 1 + 1)) :
    c1 * (q + b + 1) + cf * (g + 1 + 1) + 5 * g + c2 + o ≤
      (c1 * (4 * cs + 2) + 4 * cf + 5 + c2) * (L + 1) := by
  have h1 : q + b + 1 ≤ (4 * cs + 2) * (L + 1) := by nlinarith
  have h2 : c1 * (q + b + 1) ≤ c1 * (4 * cs + 2) * (L + 1) := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ h1
  have h3 : cf * (g + 1 + 1) ≤ 2 * cf * (L + 1) := by nlinarith
  have h4 : o ≤ 2 * cf * (L + 1) := by nlinarith
  have h5 : c2 ≤ c2 * (L + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have h6 : (c1 * (4 * cs + 2) + 4 * cf + 5 + c2) * (L + 1) =
      c1 * (4 * cs + 2) * (L + 1) + 2 * cf * (L + 1) + 2 * cf * (L + 1) + 5 * (L + 1) +
        c2 * (L + 1) := by ring
  rw [h6]
  omega
theorem stream_tm2 {encS : σ ↪ List Bool} {encOut : ω ↪ List Bool}
    (init : σ) (step : σ → Bool → σ) (finish : σ → ω)
    (hstep : LS (fun p : σ × Bool => step p.1 p.2) (encPair encS encBool) encS)
    (hfin : LS finish encS encOut) :
    ∃ (M : Turing.TM2ComputableAux Bool Bool) (C d : ℕ), ∀ (x : List Bool) (L : ℕ),
      (∀ i ≤ x.length, (encS ((x.take i).foldl step init)).length ≤ L) →
      SpikyCVP.RunsWithin M x (encOut (finish (x.foldl step init)))
          (C * (x.length + 1) * (L + 1) ^ d) ∧
        HypRecov.SpaceWithin M x (x.length + C * (L + 1)) := by
  obtain ⟨ds, hs'⟩ := hstep
  obtain ⟨cs, hcs, -⟩ := hs'.tidy
  obtain ⟨df, hf'⟩ := hfin
  obtain ⟨cf, hcf, hlf⟩ := hf'.tidy
  beta_reduce at hcs hcf hlf
  let st : List Bool → ℕ → σ := fun l i => (l.take i).foldl step init
  let t : σ × Bool → ℕ := fun p => cs * (((encPair encS encBool p).length + 1) ^ ds + 1)
  let s : σ × Bool → ℕ := fun p => cs * ((encPair encS encBool p).length + 1 + 1)
  let B : List Bool → ℕ := fun l => (Finset.range (l.length + 1)).sup fun i => (encS (st l i)).length
  let Q : List Bool → ℕ := fun l => (Finset.range l.length).sup fun i => s (st l i, l.getD i false)
  let R : List Bool → ℕ → ℕ := fun l i => t (st l i, l.getD i false) + (encS (st l i)).length +
    (encS (st l (i + 1))).length + 1
  obtain ⟨c1, hfold⟩ := ComputableTidilyInTimeAndSpace.foldl_bits_stream_sum (step := step)
    (t := t) (s := s) init hcs (R := R) (Q := Q) (B := B)
    (fun l i hi => by
      simp only [R, st, List.getD_eq_getElem _ _ hi]
      exact le_rfl)
    (fun l i hi => by
      have := Finset.le_sup (f := fun i => s (st l i, l.getD i false)) (Finset.mem_range.2 hi)
      simpa only [st, List.getD_eq_getElem _ _ hi] using this)
    (fun l i hi => Finset.le_sup (f := fun i => (encS (st l i)).length)
      (Finset.mem_range.2 (by omega)))
  obtain ⟨c2, hcomp⟩ := ComputableTidilyInTimeAndSpace.comp hcf hfold
  obtain ⟨M, k, hM⟩ := bridge hcomp
  set A := cs * (3 ^ ds + 1) + 3 with hA
  set Ct := 1 + (k + 1) * (c1 * (A + 1) + 2 * cf + 14) + 3 * cf + 3 with hCt
  set Cs := c1 * (4 * cs + 2) + 4 * cf + 5 + c2 with hCs
  refine ⟨M, Ct + Cs, ds + df + 1, fun x L hL => ?_⟩
  obtain ⟨hrun, hspace⟩ := hM x
  simp only [Function.comp_apply, encBits_apply] at hrun hspace
  have hB : B x ≤ L := Finset.sup_le fun i hi => hL i (by simp at hi; omega)
  have hfinal : (encS (x.foldl step init)).length ≤ L := by
    simpa using hL x.length le_rfl
  have hpair : ∀ i < x.length,
      (encPair encS encBool (st x i, x.getD i false)).length ≤ 2 * L + 2 := by
    intro i hi
    rw [length_encPair]
    have : (encS (st x i)).length ≤ L := hL i hi.le
    simp only [encBool_apply, List.length_singleton]
    omega
  have hQ : Q x ≤ cs * (2 * L + 4) := Finset.sup_le fun i hi => by
    have := hpair i (Finset.mem_range.1 hi)
    exact Nat.mul_le_mul_left _ (by omega)
  have hout := hlf (x.foldl step init)
  refine ⟨runsWithin_mono hrun ?_, spaceWithin_mono hspace ?_⟩
  ·
    have hY1 : 1 ≤ (L + 1) ^ (ds + df + 1) := Nat.one_le_pow _ _ (Nat.succ_pos L)
    have hYL : L + 1 ≤ (L + 1) ^ (ds + df + 1) := by
      calc L + 1 = (L + 1) ^ 1 := (pow_one _).symm
        _ ≤ _ := Nat.pow_le_pow_right (Nat.succ_pos L) (by omega)
    have hYf : (L + 1) ^ df ≤ (L + 1) ^ (ds + df + 1) :=
      Nat.pow_le_pow_right (Nat.succ_pos L) (by omega)
    have hYs : (2 * L + 3) ^ ds ≤ 3 ^ ds * (L + 1) ^ (ds + df + 1) := by
      calc (2 * L + 3) ^ ds ≤ (3 * (L + 1)) ^ ds := Nat.pow_le_pow_left (by omega) ds
        _ = 3 ^ ds * (L + 1) ^ ds := mul_pow _ _ _
        _ ≤ 3 ^ ds * (L + 1) ^ (ds + df + 1) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos L) (by omega))
    have hle : Ct * (x.length + 1) * (L + 1) ^ (ds + df + 1) ≤
        (Ct + Cs) * (x.length + 1) * (L + 1) ^ (ds + df + 1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
    refine le_trans ?_ hle
    generalize (L + 1) ^ (ds + df + 1) = Y at hY1 hYL hYf hYs ⊢
    have hR : ∀ i < x.length, R x i ≤ A * Y := by
      intro i hi
      have h1 := hpair i hi
      have h2 : (encS (st x i)).length ≤ L := hL i hi.le
      have h3 : (encS (st x (i + 1))).length ≤ L := hL (i + 1) hi
      have h4 : t (st x i, x.getD i false) ≤ cs * (3 ^ ds * Y + 1) := by
        simp only [t]
        refine Nat.mul_le_mul_left _ (Nat.add_le_add_right ?_ 1)
        exact (Nat.pow_le_pow_left (by omega) ds).trans hYs
      have e1 : cs * (3 ^ ds * Y + 1) ≤ cs * (3 ^ ds + 1) * Y := by
        rw [Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ (by rw [Nat.add_mul, one_mul]; omega)
      simp only [R]
      rw [hA, Nat.add_mul]
      omega
    have hsum : (∑ i ∈ Finset.range x.length, R x i) ≤ x.length * (A * Y) := by
      calc (∑ i ∈ Finset.range x.length, R x i) ≤ ∑ _i ∈ Finset.range x.length, A * Y :=
            Finset.sum_le_sum fun i hi => hR i (Finset.mem_range.1 hi)
        _ = _ := by simp
    have hT2 : cf * ((encS (x.foldl step init)).length + 1) ^ df ≤ cf * Y :=
      Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (by omega) df).trans hYf)
    exact arith_time hY1 hYL hsum hB hfinal hT2 hout
  · have := arith_space (c1 := c1) (c2 := c2) hQ hB hfinal hout
    rw [hCs]
    have h2 : (c1 * (4 * cs + 2) + 4 * cf + 5 + c2) * (L + 1) ≤
        (Ct + (c1 * (4 * cs + 2) + 4 * cf + 5 + c2)) * (L + 1) :=
      Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
    omega
end HypRecov.LS

end
section
set_option linter.dupNamespace false
namespace HypRecov.LS
open Turing.MultiTapeTM (frame encPair encList encBool length_encPair encList_cons length_frame
  encNat_apply encList_nil)
theorem traj_append {σ : Type} (enc : σ ↪ List Bool) (step : σ → Bool → σ) (st0 : σ)
    (u v : List Bool) (L : ℕ)
    (hu : ∀ i ≤ u.length, (enc ((u.take i).foldl step st0)).length ≤ L)
    (hv : ∀ i ≤ v.length, (enc ((v.take i).foldl step (u.foldl step st0))).length ≤ L) :
    ∀ i ≤ (u ++ v).length, (enc (((u ++ v).take i).foldl step st0)).length ≤ L := by
  intro i hi
  rw [List.take_append, List.foldl_append]
  by_cases h : i ≤ u.length
  · rw [show i - u.length = 0 by omega, List.take_zero, List.foldl_nil]
    exact hu i h
  · rw [List.take_of_length_le (by omega)]
    simp only [List.length_append] at hi
    exact hv _ (by omega)
theorem encCtrl_apply (c : Fin 17) : encCtrl c = List.replicate c.val true := rfl
theorem length_encUS (c : Fin 17) (buf : List Bool) (regs : List (ℕ × ℕ × ℕ)) :
    (encUS ((c, buf), regs)).length =
      2 * (2 * c.val + 1 + buf.length) + 1 + (encList encReg regs).length := by
  simp [encUS, encCtrl_apply]
theorem length_regsOf (l : List ℕ) (hl : ∀ q ∈ l, 0 < q) (R P : ℕ) :
    (encList encReg (regsOf l R P)).length ≤
      5 * (encList Turing.MultiTapeTM.encNat l).length := by
  induction l with
  | nil => simp [regsOf]
  | cons q l ih =>
    have hq := hl q (List.mem_cons_self ..)
    have ih' := ih fun q' h' => hl q' (List.mem_cons_of_mem _ h')
    simp only [regsOf, List.map_cons, encList_cons, List.length_append, length_frame,
      length_encPair, encNat_apply] at ih' ⊢
    have h1 := length_bits_le_of_le (Nat.mod_lt R hq).le
    have h2 := length_bits_le_of_le (Nat.mod_lt P hq).le
    omega
theorem neg_emod_toNat (a q : ℕ) (hq : 0 < q) :
    (q - a % q) % q = ((-(a : ℤ)) % (q : ℤ)).toNat := by
  have hr : a % q ≤ q := (Nat.mod_lt _ hq).le
  have hz : (((q - a % q) % q : ℕ) : ℤ) = (-(a : ℤ)) % (q : ℤ) := by
    push_cast [Nat.cast_sub hr]
    have e : ((q : ℤ) - (a : ℤ) % q) - (-(a : ℤ)) = (q : ℤ) * (1 + (a : ℤ) / q) := by
      rw [Int.emod_def]; ring
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, e,
      Int.mul_emod_right]
  rw [← hz, Int.toNat_natCast]
theorem regResidue_eq (Δ : ℤ) (q : ℕ) (hq : 0 < q) (P : ℕ) :
    regResidue (decide (Δ < 0)) (q, Δ.natAbs % q, P) = (Δ % (q : ℤ)).toNat := by
  unfold regResidue
  by_cases hΔ : Δ < 0
  · simp only [hΔ, decide_true, if_true]
    have hneg : Δ = -(Δ.natAbs : ℤ) := by omega
    generalize Δ.natAbs = a at hneg ⊢
    subst hneg
    exact neg_emod_toNat a q hq
  · simp only [hΔ, decide_false]
    have hpos : Δ = (Δ.natAbs : ℤ) := by omega
    rw [hpos, ← Int.natCast_mod, Int.toNat_natCast, Int.natAbs_natCast]
    simp
theorem streamUpdate (mods : List Bool → List ℕ)
    (hmods : LS mods Turing.MultiTapeTM.encBits (encList Turing.MultiTapeTM.encNat))
    (h : List Bool × List ℕ → List Bool)
    (hh : LS h (encPair Turing.MultiTapeTM.encBits (encList Turing.MultiTapeTM.encNat))
      Turing.MultiTapeTM.encBits) :
    ∃ (M : Turing.TM2ComputableAux Bool Bool) (C d : ℕ), ∀ {n : ℕ} (r k m : ℕ) (s : List Bool)
      (A : Finset (Fin n)) (Δ : ℤ), (∀ q ∈ mods (updPrefix r k m s A Δ), 0 < q) →
      SpikyCVP.RunsWithin M (encUpd r k m s A Δ)
          (h (updPrefix r k m s A Δ,
            (mods (updPrefix r k m s A Δ)).map fun q : ℕ => (Δ % (q : ℤ)).toNat))
          (C * ((encUpd r k m s A Δ).length + 1) ^ d) ∧
        HypRecov.SpaceWithin M (encUpd r k m s A Δ)
          ((encUpd r k m s A Δ).length + C * ((updPrefix r k m s A Δ).length + 1)) := by
  obtain ⟨M, C, d, hM⟩ := stream_tm2 (encS := encUS) (encOut := Turing.MultiTapeTM.encBits)
    updInit (updStep mods) (updFinish h) (LS.updStep mods hmods) (LS.updFinish h hh)
  obtain ⟨cm, hcm⟩ := hmods.length_le
  refine ⟨M, C * (68 + 5 * cm) ^ d + C * (68 + 5 * cm), d + 1, ?_⟩
  intro n r k m s A Δ hpos
  set P0 := updPre0 r k m s A with hP0
  set sgn := decide (Δ < 0) with hsgn
  set pre := updPrefix r k m s A Δ with hpre
  have hpreeq : pre = P0 ++ [sgn] := rfl
  have hx : encUpd r k m s A Δ = P0 ++ [sgn] ++ frame Δ.natAbs.bits := by
    rw [encUpd_eq]; rfl
  set x := encUpd r k m s A Δ with hxdef
  have hmodsB : (encList Turing.MultiTapeTM.encNat (mods pre)).length ≤ cm * (pre.length + 1) :=
    hcm pre
  set L0 := 2 * (33 + pre.length) + 1 + 5 * (cm * (pre.length + 1)) with hL0
  have hctrl := pre0_ctrl r k m s A
  have hP0run : P0.foldl (updStep mods) updInit = ((13, P0), []) := by
    rw [updInit, run_below mods 0 [] [] P0 hctrl.1, hctrl.2, List.nil_append]
  have hsign : [sgn].foldl (updStep mods) ((13, P0), []) = ((14, pre), regsOf (mods pre) 0 1) := by
    simp only [List.foldl_cons, List.foldl_nil, updStep, show ctrlNext 13 sgn = 14 by
      cases sgn <;> decide]
    simp only [show ((13 : Fin 17).val ≤ 13) = True by decide, if_true]
    refine Prod.ext rfl ?_
    simp only [show ((13 : Fin 17).val = 13) = True by decide, if_true, regsOf,
      Nat.zero_mod, hpreeq]
    rfl
  have hdinv0 : DInv mods pre ((14, pre), regsOf (mods pre) 0 1) :=
    ⟨(by decide : (14 : ℕ) ≤ ((14 : Fin 17) : ℕ)), rfl, 0, 1, rfl⟩
  have hsizeD : ∀ st, DInv mods pre st → (encUS st).length ≤ L0 := by
    rintro ⟨⟨c, buf⟩, regs⟩ ⟨_, hbuf, R, P, hregs⟩
    simp only at hbuf hregs
    subst hbuf hregs
    rw [length_encUS]
    have := length_regsOf (mods pre) hpos R P
    have := c.isLt
    omega
  have htraj : ∀ i ≤ x.length,
      (encUS ((x.take i).foldl (updStep mods) updInit)).length ≤ L0 := by
    rw [hx]
    refine traj_append _ _ _ _ _ _ (traj_append _ _ _ _ _ _ ?_ ?_) ?_
    · intro i hi
      have hb : below 0 (P0.take i) := by
        have := hctrl.1
        rw [← hP0, ← List.take_append_drop i P0, below_append] at this
        exact this.1
      rw [updInit, run_below mods 0 [] [] _ hb, length_encUS]
      have h2 : (P0.take i).length ≤ pre.length := by
        rw [hpreeq, List.length_append]; have := List.length_take_le i P0; omega
      have := (List.foldl ctrlNext (0 : Fin 17) (P0.take i)).isLt
      simp only [List.nil_append, encList_nil, List.length_nil]
      omega
    · intro i hi
      rw [hP0run]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (by simpa using hi) with rfl | rfl
      · simp only [List.take_zero, List.foldl_nil, length_encUS, encList_nil, List.length_nil]
        have : P0.length ≤ pre.length := by rw [hpreeq, List.length_append]; omega
        have : ((13 : Fin 17) : ℕ) = 13 := rfl
        omega
      · rw [List.take_of_length_le (by simp), hsign]
        exact hsizeD _ hdinv0
    · intro i _
      rw [List.foldl_append, hP0run, hsign]
      exact hsizeD _ (dinv_foldl mods pre _ _ hdinv0)
  obtain ⟨hrun, hspace⟩ := hM x L0 htraj
  have hfinal : x.foldl (updStep mods) updInit =
      ((16, pre), regsOf (mods pre) Δ.natAbs (2 ^ Δ.natAbs.bits.length)) := by
    rw [hx, List.foldl_append, List.foldl_append, hP0run, hsign, delta_run, bitsVal_bits]
    simp
  have hlast : pre.getLast?.getD false = sgn := by
    rw [hpreeq, List.getLast?_append]; simp
  have hout : Turing.MultiTapeTM.encBits (updFinish h (x.foldl (updStep mods) updInit)) =
      h (pre, (mods pre).map fun q : ℕ => (Δ % (q : ℤ)).toNat) := by
    rw [hfinal]
    simp only [Turing.MultiTapeTM.encBits_apply, updFinish, hlast]
    congr 2
    rw [regsOf, List.map_map]
    refine List.map_congr_left fun q hq => ?_
    exact regResidue_eq Δ q (hpos q hq) _
  rw [hout] at hrun
  have hpx : pre.length ≤ x.length := by
    rw [hx, hpreeq]; simp
  have hLK : L0 + 1 ≤ (68 + 5 * cm) * (pre.length + 1) := by
    rw [hL0]; nlinarith
  constructor
  · refine runsWithin_mono hrun ?_
    have h1 : L0 + 1 ≤ (68 + 5 * cm) * (x.length + 1) :=
      hLK.trans (Nat.mul_le_mul_left _ (by omega))
    have h2 : (L0 + 1) ^ d ≤ (68 + 5 * cm) ^ d * (x.length + 1) ^ d := by
      rw [← mul_pow]; exact Nat.pow_le_pow_left h1 d
    calc C * (x.length + 1) * (L0 + 1) ^ d
        ≤ C * (x.length + 1) * ((68 + 5 * cm) ^ d * (x.length + 1) ^ d) :=
          Nat.mul_le_mul_left _ h2
      _ = C * (68 + 5 * cm) ^ d * (x.length + 1) ^ (d + 1) := by ring
      _ ≤ (C * (68 + 5 * cm) ^ d + C * (68 + 5 * cm)) * (x.length + 1) ^ (d + 1) :=
          Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  · refine spaceWithin_mono hspace (Nat.add_le_add_left ?_ _)
    calc C * (L0 + 1) ≤ C * ((68 + 5 * cm) * (pre.length + 1)) := Nat.mul_le_mul_left _ hLK
      _ = C * (68 + 5 * cm) * (pre.length + 1) := by ring
      _ ≤ (C * (68 + 5 * cm) ^ d + C * (68 + 5 * cm)) * (pre.length + 1) :=
          Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
end HypRecov.LS

end
section
set_option linter.dupNamespace false
namespace HypRecov.LS
open Turing.MultiTapeTM (frame encPair encList encBool unframe dropFrame ofBits
  dropFrame_frame_append unframe_frame_append)
theorem LS.of_tidyLinear {α β : Type} {f : α → β} {encIn : α ↪ List Bool}
    {encOut : β ↪ List Bool}
    (h : Turing.MultiTapeTM.ComputableTidilyInLinearTimeAndSpace f encIn encOut) :
    LS f encIn encOut :=
  LS.of_poly (Turing.MultiTapeTM.ComputableTidilyInO.of_linear h).computableInO
    LinB.self.poly LinB.self
theorem LS.unframe :
    LS unframe Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits :=
  LS.of_tidyLinear
    (Turing.MultiTapeTM.ComputableTidilyInLinearTimeAndSpace.of_unframe fun _ => rfl)
theorem LS.dropFrame :
    LS dropFrame Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits :=
  LS.of_tidyLinear
    (Turing.MultiTapeTM.ComputableTidilyInLinearTimeAndSpace.of_dropFrame fun _ => rfl)
theorem LS.dropFrames (i : ℕ) :
    LS (Turing.MultiTapeTM.dropFrame^[i]) Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits := by
  induction i with
  | zero => exact LS.id
  | succ i ih =>
    refine LS.congr (LS.comp ih LS.dropFrame) fun a => ?_
    rw [Function.iterate_succ_apply]
theorem LS.ofBits :
    LS ofBits Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encNat :=
  LS.of_poly Turing.MultiTapeTM.ComputableInO.bitsToNat LinB.self.poly LinB.self
def field (i : ℕ) (w : List Bool) : List Bool := unframe (dropFrame^[i] w)
def natField (i : ℕ) (w : List Bool) : ℕ := ofBits (field i w)
theorem LS.field (i : ℕ) :
    LS (field i) Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits :=
  show LS (fun w => Turing.MultiTapeTM.unframe (Turing.MultiTapeTM.dropFrame^[i] w)) _ _ from
    LS.comp LS.unframe (LS.dropFrames i)
theorem LS.natField (i : ℕ) :
    LS (natField i) Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encNat :=
  show LS (fun w => Turing.MultiTapeTM.ofBits (HypRecov.LS.field i w)) _ _ from LS.comp LS.ofBits (LS.field i)
theorem field_flatMap (ws : List (List Bool)) (u : List Bool) (j : ℕ) (hj : j < ws.length) :
    field j (ws.flatMap frame ++ u) = ws[j] := by
  induction ws generalizing j with
  | nil => simp at hj
  | cons w ws ih =>
    cases j with
    | zero => simp [field, List.append_assoc, unframe_frame_append]
    | succ j =>
      have := ih j (by simpa using hj)
      simpa [field, Function.iterate_succ_apply, List.append_assoc, dropFrame_frame_append]
        using this
theorem ofBits_bits (a : ℕ) : ofBits a.bits = a := Nat.foldr_bit_bits a
theorem updPrefix_fields {n : ℕ} (r k m : ℕ) (s : List Bool) (A : Finset (Fin n)) (Δ : ℤ) :
    natField 0 (updPrefix r k m s A Δ) = n ∧ natField 1 (updPrefix r k m s A Δ) = r ∧
      natField 2 (updPrefix r k m s A Δ) = k ∧ natField 3 (updPrefix r k m s A Δ) = m ∧
      field 4 (updPrefix r k m s A Δ) = s ∧
      (updPrefix r k m s A Δ).getLast?.getD false = decide (Δ < 0) := by
  have e : updPrefix r k m s A Δ =
      [n.bits, r.bits, k.bits, m.bits, s].flatMap frame ++ (encSet A ++ [decide (Δ < 0)]) := by
    simp only [updPrefix, updPre0, encParams, encNat_eq_frame, encBits_eq_frame, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.append_assoc]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e, natField, field_flatMap _ _ 0 (by simp)]; exact ofBits_bits n
  · rw [e, natField, field_flatMap _ _ 1 (by simp)]; exact ofBits_bits r
  · rw [e, natField, field_flatMap _ _ 2 (by simp)]; exact ofBits_bits k
  · rw [e, natField, field_flatMap _ _ 3 (by simp)]; exact ofBits_bits m
  · rw [e, field_flatMap _ _ 4 (by simp)]; rfl
  · rw [updPrefix, List.getLast?_append]; simp
end HypRecov.LS

end



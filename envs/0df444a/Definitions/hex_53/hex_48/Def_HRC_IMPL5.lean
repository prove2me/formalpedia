-- Prove2me | Definitions.hex_53.hex_48.Def_HRC_IMPL5
-- name    : HRC_IMPL5
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T19:47:12.100799+00:00
-- url     : https://prove2.me/theorems/5348bf43-5e88-5d5c-ab4b-c82f6e21bba3
-- title:
--   Hypergraph recovery library, part IMPL5 (IMPL)
-- statement:
--   Part `HRC_IMPL5` of the Lean library behind the formalization of the main theorem (Theorem 1.1) of *Hypergraph Recovery from Anonymous Projection Streams* (Zhang, Chen, Shen; STOC 2027). The library implements the paper's linear sketches and decoders as explicit, computable algorithms on lists, bits and naturals, and proves their correctness, resource bounds and success probabilities. This file contains only definitions and fully proved lemmas (no axioms, no `sorry`).
--
--   Modules contained in this part, in dependency order (each in its own `section`):
--
--   - `Solutions.IMPL.Lists`: IMPL/Lists — `LS`/`PL` certificates for list primitives on `encList enc`
--
--   - `Solutions.IMPL.LA.UFam`: IMPL/LA/UFam — uniform field families and the first generic certificates
--
--   - `Solutions.IMPL.GF.ZMod`: IMPL/GF/ZMod — the computable `ZMod p` route (`zFam`)
--
--   - `Solutions.IMPL.AGM.Defs`: IMPL-AGM / Defs — first-order `ℕ`-level versions of the AGM algorithms and their semantics
--
--   - `Solutions.IMPL.GF.Ops`: IMPL/GF/Ops — certificates for the GF bit-list algorithms
--
--   - `Solutions.IMPL.GF.Fam`: IMPL/GF/Fam — the GF uniform field family `gfFam`
--
--   - `Solutions.IMPL.SYN.MeasA`: IMPL-SYN / MeasA — first-order (ℕ-valued) forms of the MEAS fragment functionals
--
--   - `Solutions.IMPL.LA.CertA`: IMPL/LA/CertA — generic certificates: rEval, rAdd, rNeg, rScale, rSub, rMul, rTrim, rDeg
--
--   - `Solutions.IMPL.LA.CertB`: IMPL/LA/CertB — generic certificates: rDivMod/rDiv/rMod, rMonic, rGcd, rDeriv, rFromRoots
--
--   - `Solutions.IMPL.LA.CertC`: IMPL/LA/CertC — generic certificates: rMonic, rGcd, rDeriv, rFromRoots, rPowMod
--
--   - `Solutions.IMPL.LA.Alg`: IMPL/LA/Alg — canonical contract forms and semantics for every UFam
--
--   - `Solutions.IMPL.SYN.PadeRaw`: IMPL/SYN/PadeRaw — fold forms of PADE's `padeLam`, `padeOmega`, `padeCoef`
--
--   - `Solutions.IMPL.SYN.TrRaw`: IMPL/SYN/TrRaw — raw (operation-record) form of SYN's trace-splitting root finder
--
--   - `Solutions.IMPL.SYN.TrField`: IMPL/SYN/TrField — the raw root finder over a field is SYN's `rootsTr`
--
--   - `Solutions.IMPL.LA.GaussCert1`: IMPL/LA/GaussCert1 — certificates for `rDot`, `rPivot`, `rElim` (compositional form)
--
--   It builds on the parts `HRC_IMPL2`, `HRC_IMPL3`, `HRC_MEAS1`, `HRC_PADE1`.
-- source:
--   Zhang–Chen–Shen, Hypergraph Recovery from Anonymous Projection Streams, STOC 2027 #167, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/167.pdf;

import Mathlib
import Definitions.hex_7a.hex_6d.Def_HRC_IMPL2
import Definitions.hex_e6.hex_0c.Def_HRC_IMPL3
import Definitions.hex_33.hex_7e.Def_HRC_MEAS1
import Definitions.hex_c9.hex_83.Def_HRC_PADE1

section
set_option linter.dupNamespace false
namespace HypRecov.IMPL
open Turing.MultiTapeTM HypRecov.LS
variable {α β γ δ π : Type} {enc : α ↪ List Bool}
theorem foldl_inv {σ : Type} (P : σ → Prop) (step : σ → α → σ) (l : List α) (s : σ)
    (h0 : P s) (hs : ∀ s a, a ∈ l → P s → P (step s a)) : P (l.foldl step s) := by
  induction l generalizing s with
  | nil => exact h0
  | cons a l ih =>
    exact ih _ (hs s a (List.mem_cons_self ..) h0) (fun s b hb => hs s b (List.mem_cons_of_mem _ hb))
theorem foldl_take_inv {σ : Type} (P : σ → Prop) (step : σ → α → σ) (l : List α) (s : σ)
    (h0 : P s) (hs : ∀ s a, a ∈ l → P s → P (step s a)) (i : ℕ) :
    P ((l.take i).foldl step s) :=
  foldl_inv P step _ s h0 (fun s a ha => hs s a (List.mem_of_mem_take ha))
theorem foldl_keep {σ : Type} (g : π → σ → α → σ) (p : π) (s : σ) (l : List α) :
    l.foldl (fun q a => (q.1, g q.1 q.2 a)) (p, s) = (p, l.foldl (g p) s) := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih => exact ih _
theorem LS.cons : LS (fun p : α × List α => p.1 :: p.2) (encPair enc (encList enc)) (encList enc) :=
  LS.of_poly ComputableInO.cons' LinB.self.poly LinB.self
theorem LS.snoc : LS (fun p : List α × α => p.1 ++ [p.2]) (encPair (encList enc) enc) (encList enc) :=
  LS.of_poly ComputableInO.snoc' LinB.self.poly LinB.self
theorem LS.append :
    LS (fun p : List α × List α => p.1 ++ p.2) (encPair (encList enc) (encList enc)) (encList enc) :=
  LS.of_poly ComputableInO.append' LinB.self.poly LinB.self
theorem LS.tail : LS (fun l : List α => l.tail) (encList enc) (encList enc) :=
  LS.of_poly ComputableInO.tail' LinB.self.poly LinB.self
theorem LS.headD (d : α) : LS (fun l : List α => l.headD d) (encList enc) enc :=
  LS.of_poly (ComputableInO.headD' d) LinB.self.poly LinB.self
theorem LS.isEmpty : LS (fun l : List α => l.isEmpty) (encList enc) encBool :=
  LS.of_poly (ComputableInO.isEmpty' (ComputableInO.id' (encMid := encList enc)))
    (LinB.poly ⟨2, fun _ => by dsimp only; omega⟩) ⟨2, fun _ => by dsimp only; omega⟩
theorem LS.take : LS (fun p : List α × ℕ => p.1.take p.2) (encPair (encList enc) encUnary)
    (encList enc) :=
  LS.of_poly (ComputableInO.take' (ComputableInO.fst _ _) (ComputableInO.snd _ _))
    (LinB.poly ⟨3, fun _ => by simp only [Prod.mk.eta]; omega⟩)
    ⟨3, fun _ => by simp only [Prod.mk.eta]; omega⟩
theorem LS.drop : LS (fun p : List α × ℕ => p.1.drop p.2) (encPair (encList enc) encUnary)
    (encList enc) :=
  LS.of_poly (ComputableInO.drop' (ComputableInO.fst _ _) (ComputableInO.snd _ _))
    (LinB.poly ⟨3, fun _ => by simp only [Prod.mk.eta]; omega⟩)
    ⟨3, fun _ => by simp only [Prod.mk.eta]; omega⟩
theorem getD_eq_headD_drop (l : List α) (i : ℕ) (d : α) : l.getD i d = (l.drop i).headD d := by
  induction l generalizing i with
  | nil => simp
  | cons a l ih => cases i with
    | zero => simp
    | succ i => simp [ih]
theorem LS.getD (d : α) : LS (fun p : List α × ℕ => p.1.getD p.2 d) (encPair (encList enc) encUnary)
    enc :=
  ((LS.headD d).comp LS.drop).congr fun p => (getD_eq_headD_drop _ _ _).symm
theorem LS.eq [DecidableEq α] : LS (fun p : α × α => decide (p.1 = p.2)) (encPair enc enc) encBool :=
  LS.of_poly (ComputableInO.eq' (ComputableInO.fst enc enc) (ComputableInO.snd enc enc))
    (PolyBounded.of_forall_le 4 2 fun p => by
      simp only [length_encPair]
      nlinarith)
    ⟨4, fun p => by simp only [length_encPair]; omega⟩
theorem LS.not : LS (fun b : Bool => !b) encBool encBool := LS.of_finite _
theorem LS.and : LS (fun p : Bool × Bool => p.1 && p.2) (encPair encBool encBool) encBool :=
  LS.of_finite _
theorem LS.or : LS (fun p : Bool × Bool => p.1 || p.2) (encPair encBool encBool) encBool :=
  LS.of_finite _
theorem LS.unarySucc : LS (fun n : ℕ => n + 1) encUnary encUnary :=
  LS.of_poly ComputableInO.unarySucc' LinB.self.poly LinB.self
theorem LS.unaryPred : LS (fun n : ℕ => n - 1) encUnary encUnary :=
  LS.of_poly ComputableInO.unaryPred' LinB.self.poly LinB.self
theorem LS.unaryBits : LS (fun n : ℕ => List.replicate n true) encUnary Turing.MultiTapeTM.encBits :=
  LS.of_eq fun _ => rfl
theorem LS.lenU : LS (fun l : List α => l.length) (encList enc) encUnary := by
  have h := LS.foldl (encA := enc) (encL := encList enc) (encB := encUnary)
    (list := fun l : List α => l) (init := fun _ => 0) (step := fun n _ => n + 1)
    LS.id (LS.const 0) (LS.unarySucc.comp LS.fst) ⟨1, fun l i hi => by
      have : ((l.take i).foldl (fun n _ => n + 1) 0) = (l.take i).length := by
        simp [List.foldl_const]
      rw [this]
      simp only [encUnary_apply, List.length_replicate, List.length_take]
      have := length_le_length_encList enc l
      omega⟩
  exact h.congr fun l => by simp [List.foldl_const]
theorem LS.natOfUnary : LS (fun n : ℕ => n) encUnary Turing.MultiTapeTM.encNat := by
  have hs : LS (fun p : ℕ × Bool => p.1 + 1) (encPair Turing.MultiTapeTM.encNat encBool) Turing.MultiTapeTM.encNat :=
    LS.fst.add' (LS.const 1)
  have h := LS.foldl (encA := encBool) (encL := Turing.MultiTapeTM.encBits) (encB := Turing.MultiTapeTM.encNat)
    (list := fun n : ℕ => List.replicate n true) (init := fun _ => 0) (step := fun n _ => n + 1)
    LS.unaryBits (LS.const 0) hs ⟨1, fun n i hi => by
      have : (((List.replicate n true).take i).foldl (fun n _ => n + 1) 0) =
          ((List.replicate n true).take i).length := by simp [List.foldl_const]
      rw [this]
      simp only [encNat_apply, encUnary_apply, List.length_replicate, List.length_take]
      have := Nat.size_eq_bits_len (min i n)
      have := Nat.size_le_size (show min i n ≤ n from min_le_right _ _)
      have := Nat.size_le.mpr (show n < 2 ^ n from Nat.lt_two_pow_self)
      omega⟩
  exact h.congr fun n => by simp [List.foldl_const]
theorem PL.natToUnary : PL (fun n : ℕ => n) (fun n => n) Turing.MultiTapeTM.encNat encUnary :=
  PL.of_poly ComputableInO.natToUnary
    (PolyBounded.of_forall_le 1 2 fun n => by simp only [one_mul]; exact Nat.pow_le_pow_left (by omega) 2)
    ⟨1, fun n => by dsimp only; omega⟩
theorem LS.replicateU (b : α) : LS (fun n : ℕ => List.replicate n b) encUnary (encList enc) := by
  have hs : LS (fun p : List α × Bool => p.1 ++ [b]) (encPair (encList enc) encBool) (encList enc) :=
    LS.snoc.comp (LS.fst.prod (LS.const b))
  have hrep (i : ℕ) : (List.replicate i true).foldl (fun acc _ => acc ++ [b]) [] =
      List.replicate i b := by
    suffices ∀ acc : List α, (List.replicate i true).foldl (fun acc _ => acc ++ [b]) acc =
        acc ++ List.replicate i b by simpa using this []
    induction i with
    | zero => simp
    | succ i ih => intro acc; rw [List.replicate_succ, List.foldl_cons, ih]; simp [List.replicate_succ]
  have h := LS.foldl (encA := encBool) (encL := Turing.MultiTapeTM.encBits) (encB := encList enc)
    (list := fun n : ℕ => List.replicate n true) (init := fun _ => []) (step := fun acc _ => acc ++ [b])
    LS.unaryBits (LS.const []) hs ⟨2 * (enc b).length + 1, fun n i hi => by
      rw [List.take_replicate, hrep]
      refine (length_encList_le enc _ (b := (enc b).length) fun a ha => by
        rw [List.eq_of_mem_replicate ha]).trans ?_
      simp only [List.length_replicate, encUnary_apply]
      have : min i n ≤ n := min_le_right _ _
      nlinarith⟩
  exact h.congr fun n => hrep n
theorem length_encList_reverse (l : List α) :
    (encList enc l.reverse).length = (encList enc l).length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.reverse_cons, encList_append, List.length_append, ih, encList_cons, encList_cons,
      encList_nil]
    simp only [List.length_append, List.length_nil]
    omega
theorem LS.reverse : LS (fun l : List α => l.reverse) (encList enc) (encList enc) := by
  have h := LS.foldl (encA := enc) (encL := encList enc) (encB := encList enc)
    (list := fun l : List α => l) (init := fun _ => []) (step := fun acc a => a :: acc)
    LS.id (LS.const []) (LS.cons.comp (LS.snd.prod LS.fst)) ⟨1, fun l i hi => by
      have : (l.take i).foldl (fun acc a => a :: acc) [] = (l.take i).reverse := by
        simp [List.foldl_flip_cons_eq_append]
      rw [this]
      have h1 : (encList enc (l.take i).reverse).length = (encList enc (l.take i)).length := by
        exact length_encList_reverse _
      rw [h1]
      have := length_encList_sublist enc (List.take_sublist i l)
      omega⟩
  exact h.congr fun l => by simp [List.foldl_flip_cons_eq_append]
theorem LS.lenN : LS (fun l : List α => l.length) (encList enc) Turing.MultiTapeTM.encNat :=
  LS.natOfUnary.comp LS.lenU
section FoldWith
variable {sz : γ → ℕ} {encIn : γ ↪ List Bool}
theorem PL.foldlWith {encP : π ↪ List Bool} {encA : α ↪ List Bool} {encL : List α ↪ List Bool}
    {encB : β ↪ List Bool} [ListEncoding encA encL] [SizedListEncoding encA encL]
    {szs : (π × β) × α → ℕ} {par : γ → π} {list : γ → List α} {init : γ → β}
    {step : π → β → α → β}
    (hpar : PL sz par encIn encP) (hlist : PL sz list encIn encL) (hinit : PL sz init encIn encB)
    (hstep : PL szs (fun q : (π × β) × α => step q.1.1 q.1.2 q.2) (encPair (encPair encP encB) encA)
      encB)
    (hstate : ∃ k, ∀ x, ∀ i ≤ (list x).length,
      (encB (((list x).take i).foldl (step (par x)) (init x))).length ≤
        k * (sz x + (encIn x).length + 1))
    (hszs : ∃ k, ∀ x, ∀ i (hi : i < (list x).length),
      szs ((par x, ((list x).take i).foldl (step (par x)) (init x)), (list x)[i]) ≤
        k * (sz x + (encIn x).length + 1)) :
    PL sz (fun x => (list x).foldl (step (par x)) (init x)) encIn encB := by
  have hst : PL szs (fun q : (π × β) × α => (q.1.1, step q.1.1 q.1.2 q.2))
      (encPair (encPair encP encB) encA) (encPair encP encB) :=
    (PL.fst' (PL.fst' PL.id)).prod hstep
  obtain ⟨cp, hcp⟩ := hpar.length_le
  obtain ⟨k, hk⟩ := hstate
  have h := PL.foldl (encA := encA) (encL := encL) (encB := encPair encP encB)
    (list := list) (init := fun x => (par x, init x))
    (step := fun q a => (q.1, step q.1 q.2 a)) hlist (hpar.prod hinit) hst
    ⟨2 * cp + k + 1, fun x i hi => by
      rw [foldl_keep, length_encPair]
      have := hcp x
      have := hk x i hi
      nlinarith⟩
    (by
      obtain ⟨k', hk'⟩ := hszs
      exact ⟨k', fun x i hi => by rw [foldl_keep]; exact hk' x i hi⟩)
  exact (PL.snd' h).congr fun x => by
    show (List.foldl _ (par x, init x) (list x)).2 = _
    rw [foldl_keep]
end FoldWith
end HypRecov.IMPL

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL
open Turing.MultiTapeTM HypRecov.LS
structure UFam where
  Par : Type
  R : Type
  encPar : Par ↪ List Bool
  encR : R ↪ List Bool
  w : Par → ℕ
  w_pos : ∀ p, 1 ≤ w p
  r0 : R
  ops : Par → FOps R
  valid : Par → R → Prop
  closed : ∀ p, (ops p).Closed (valid p)
  len_valid : ∀ p r, valid p r → (encR r).length ≤ w p
  zero_pl : PL w (fun p => (ops p).zero) encPar encR
  one_pl : PL w (fun p => (ops p).one) encPar encR
  add_pl : PL (fun q : Par × R × R => w q.1) (fun q => (ops q.1).add q.2.1 q.2.2)
    (encPair encPar (encPair encR encR)) encR
  sub_pl : PL (fun q : Par × R × R => w q.1) (fun q => (ops q.1).sub q.2.1 q.2.2)
    (encPair encPar (encPair encR encR)) encR
  mul_pl : PL (fun q : Par × R × R => w q.1) (fun q => (ops q.1).mul q.2.1 q.2.2)
    (encPair encPar (encPair encR encR)) encR
  neg_pl : PL (fun q : Par × R => w q.1) (fun q => (ops q.1).neg q.2) (encPair encPar encR) encR
  inv_pl : PL (fun q : Par × R => w q.1) (fun q => (ops q.1).inv q.2) (encPair encPar encR) encR
  norm_pl : PL (fun q : Par × R => w q.1) (fun q => (ops q.1).norm q.2) (encPair encPar encR) encR
  eqb_pl : PL (fun q : Par × R × R => w q.1) (fun q => (ops q.1).eqb q.2.1 q.2.2)
    (encPair encPar (encPair encR encR)) encBool
namespace UFam
variable (U : UFam)
abbrev eL : List U.R ↪ List Bool := encList U.encR
variable {U}
theorem encL_le {p : U.Par} {l : List U.R} (hv : ∀ e ∈ l, U.valid p e) :
    (U.eL l).length ≤ l.length * (2 * U.w p + 1) :=
  length_encList_le _ _ fun a ha => U.len_valid p a (hv a ha)
theorem valid_norm (p : U.Par) (a : U.R) : U.valid p ((U.ops p).norm a) := (U.closed p).norm a
theorem valid_map_norm (p : U.Par) (l : List U.R) : ∀ e ∈ l.map (U.ops p).norm, U.valid p e := by
  intro e he
  obtain ⟨a, -, rfl⟩ := List.mem_map.1 he
  exact U.valid_norm p a
section Comp
variable {γ : Type} {sz : γ → ℕ} {encIn : γ ↪ List Bool} {par : γ → U.Par}
theorem zeroC (hpar : PL sz par encIn U.encPar) (hw : ∀ x, U.w (par x) ≤ sz x) :
    PL sz (fun x => (U.ops (par x)).zero) encIn U.encR :=
  U.zero_pl.comp_le hpar hw
theorem oneC (hpar : PL sz par encIn U.encPar) (hw : ∀ x, U.w (par x) ≤ sz x) :
    PL sz (fun x => (U.ops (par x)).one) encIn U.encR :=
  U.one_pl.comp_le hpar hw
variable {a b : γ → U.R}
theorem addC (hpar : PL sz par encIn U.encPar) (ha : PL sz a encIn U.encR)
    (hb : PL sz b encIn U.encR) (hw : ∀ x, U.w (par x) ≤ sz x) :
    PL sz (fun x => (U.ops (par x)).add (a x) (b x)) encIn U.encR :=
  U.add_pl.comp_le (hpar.prod (ha.prod hb)) hw
theorem subC (hpar : PL sz par encIn U.encPar) (ha : PL sz a encIn U.encR)
    (hb : PL sz b encIn U.encR) (hw : ∀ x, U.w (par x) ≤ sz x) :
    PL sz (fun x => (U.ops (par x)).sub (a x) (b x)) encIn U.encR :=
  U.sub_pl.comp_le (hpar.prod (ha.prod hb)) hw
theorem mulC (hpar : PL sz par encIn U.encPar) (ha : PL sz a encIn U.encR)
    (hb : PL sz b encIn U.encR) (hw : ∀ x, U.w (par x) ≤ sz x) :
    PL sz (fun x => (U.ops (par x)).mul (a x) (b x)) encIn U.encR :=
  U.mul_pl.comp_le (hpar.prod (ha.prod hb)) hw
theorem eqbC (hpar : PL sz par encIn U.encPar) (ha : PL sz a encIn U.encR)
    (hb : PL sz b encIn U.encR) (hw : ∀ x, U.w (par x) ≤ sz x) :
    PL sz (fun x => (U.ops (par x)).eqb (a x) (b x)) encIn encBool :=
  U.eqb_pl.comp_le (hpar.prod (ha.prod hb)) hw
theorem negC (hpar : PL sz par encIn U.encPar) (ha : PL sz a encIn U.encR)
    (hw : ∀ x, U.w (par x) ≤ sz x) : PL sz (fun x => (U.ops (par x)).neg (a x)) encIn U.encR :=
  U.neg_pl.comp_le (hpar.prod ha) hw
theorem invC (hpar : PL sz par encIn U.encPar) (ha : PL sz a encIn U.encR)
    (hw : ∀ x, U.w (par x) ≤ sz x) : PL sz (fun x => (U.ops (par x)).inv (a x)) encIn U.encR :=
  U.inv_pl.comp_le (hpar.prod ha) hw
theorem normC (hpar : PL sz par encIn U.encPar) (ha : PL sz a encIn U.encR)
    (hw : ∀ x, U.w (par x) ≤ sz x) : PL sz (fun x => (U.ops (par x)).norm (a x)) encIn U.encR :=
  U.norm_pl.comp_le (hpar.prod ha) hw
theorem mapC {g : U.Par → U.R → U.R} {l : γ → List U.R}
    (hg : PL (fun q : U.Par × U.R => U.w q.1) (fun q => g q.1 q.2) (encPair U.encPar U.encR) U.encR)
    (hgv : ∀ p a, U.valid p (g p a))
    (hpar : PL sz par encIn U.encPar) (hl : PL sz l encIn U.eL)
    (hw : ∀ x, U.w (par x) * ((l x).length + 1) ≤ sz x) :
    PL sz (fun x => (l x).map (g (par x))) encIn U.eL := by
  refine PL.mapWith (f := fun q : U.Par × U.R => g q.1 q.2) hg hpar hl
    ⟨1, fun x a _ => by have := hw x; nlinarith⟩ ⟨3, fun x => ?_⟩
  have h1 : (U.eL ((l x).map (g (par x)))).length ≤ (l x).length * (2 * U.w (par x) + 1) := by
    simpa using encL_le (p := par x) (l := (l x).map (g (par x)))
      (fun e he => by obtain ⟨a, -, rfl⟩ := List.mem_map.1 he; exact hgv _ a)
  have h2 := hw x
  have h3 := U.w_pos (par x)
  show (U.eL ((l x).map fun a => g (par x) a)).length ≤ _
  nlinarith
theorem mapNormC {l : γ → List U.R} (hpar : PL sz par encIn U.encPar) (hl : PL sz l encIn U.eL)
    (hw : ∀ x, U.w (par x) * ((l x).length + 1) ≤ sz x) :
    PL sz (fun x => (l x).map (U.ops (par x)).norm) encIn U.eL :=
  mapC U.norm_pl U.valid_norm hpar hl hw
end Comp
section Proj
variable {α β γ : Type} {sz : α × β → ℕ} {e₁ : α ↪ List Bool} {e₂ : β ↪ List Bool}
theorem pl_fst : PL sz (fun x : α × β => x.1) (encPair e₁ e₂) e₁ := PL.fst' PL.id
theorem pl_snd : PL sz (fun x : α × β => x.2) (encPair e₁ e₂) e₂ := PL.snd' PL.id
end Proj
end UFam
end HypRecov.IMPL

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL
open Turing.MultiTapeTM HypRecov.LS
def pm (p : ℕ) : ℕ := max p 1
theorem pm_pos (p : ℕ) : 0 < pm p := by unfold pm; omega
theorem pm_of_pos {p : ℕ} (hp : 0 < p) : pm p = p := by unfold pm; omega
def powStep (b M acc : ℕ) (bit : Bool) : ℕ := (acc * acc * (if bit then b else 1)) % M
def powMod (b e M : ℕ) : ℕ := e.bits.reverse.foldl (powStep b (pm M)) (1 % pm M)
theorem mod_mul_mod3 (X s M : ℕ) : (X % M * (X % M) * s) % M = (X * X * s) % M := by
  rw [Nat.mul_mod (X % M * (X % M)), Nat.mul_mod (X * X), Nat.mul_mod (X % M), Nat.mod_mod,
    Nat.mul_mod X X]
theorem powStep_pow (b M v : ℕ) (c : Bool) :
    powStep b M (b ^ v % M) c = b ^ (Nat.bit c v) % M := by
  have : b ^ Nat.bit c v = b ^ v * b ^ v * (if c then b else 1) := by
    cases c <;> simp [Nat.bit_val, pow_add, two_mul]
  rw [this, powStep, mod_mul_mod3]
theorem foldl_powStep (b M : ℕ) (l : List Bool) (v : ℕ) :
    l.foldl (powStep b M) (b ^ v % M) = b ^ (l.foldl (fun acc c => Nat.bit c acc) v) % M := by
  induction l generalizing v with
  | nil => rfl
  | cons c l ih => rw [List.foldl_cons, powStep_pow, ih]; rfl
theorem powMod_eq (b e M : ℕ) : powMod b e M = b ^ e % pm M := by
  unfold powMod
  have h1 : 1 % pm M = b ^ 0 % pm M := by rw [pow_zero]
  rw [h1, foldl_powStep, foldl_bit_bits_reverse]
theorem powMod_lt (b e M : ℕ) : powMod b e M < pm M := by
  rw [powMod_eq]; exact Nat.mod_lt _ (pm_pos M)
def zOps (p : ℕ) : FOps ℕ where
  zero := 0
  one := 1 % pm p
  add a b := (a + b) % pm p
  sub a b := (a + (pm p - b % pm p) % pm p) % pm p
  mul a b := (a * b) % pm p
  neg a := (pm p - a % pm p) % pm p
  inv a := if a % pm p = 0 then 0 else powMod (a % pm p) (p - 2) p
  eqb a b := decide (a = b)
  norm a := a % pm p
def zValid (p a : ℕ) : Prop := a < pm p
theorem zOps_closed (p : ℕ) : (zOps p).Closed (zValid p) where
  zero := pm_pos p
  one := Nat.mod_lt _ (pm_pos p)
  add _ _ _ _ := Nat.mod_lt _ (pm_pos p)
  sub _ _ _ _ := Nat.mod_lt _ (pm_pos p)
  mul _ _ _ _ := Nat.mod_lt _ (pm_pos p)
  neg _ _ := Nat.mod_lt _ (pm_pos p)
  inv a _ := by
    show (if a % pm p = 0 then 0 else powMod (a % pm p) (p - 2) p) < pm p
    split_ifs
    · exact pm_pos p
    · exact powMod_lt _ _ _
  norm _ := Nat.mod_lt _ (pm_pos p)
  norm_id _ h := Nat.mod_eq_of_lt h
def wZ (p : ℕ) : ℕ := (Turing.MultiTapeTM.encNat (pm p)).length + 1
theorem ls_pm : LS pm Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat :=
  (LS.ite (LS.le' (LS.const 1) LS.id) LS.id (LS.const 1)).congr fun p => by
    unfold pm; split_ifs with h <;> simp at h <;> omega
theorem ls_powMod : LS (fun q : ℕ × ℕ × ℕ => powMod q.1 q.2.1 q.2.2)
    (encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat)) Turing.MultiTapeTM.encNat := by
  have hstep : LS (fun s : ((ℕ × ℕ) × ℕ) × Bool => (s.1.1, powStep s.1.1.1 s.1.1.2 s.1.2 s.2))
      (encPair (encPair (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat) encBool)
      (encPair (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat) := by
    have hb : LS (fun s : ((ℕ × ℕ) × ℕ) × Bool => s.1.1.1)
        (encPair (encPair (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat) encBool) Turing.MultiTapeTM.encNat :=
      LS.fst.comp (LS.fst.comp LS.fst)
    have hM : LS (fun s : ((ℕ × ℕ) × ℕ) × Bool => s.1.1.2)
        (encPair (encPair (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat) encBool) Turing.MultiTapeTM.encNat :=
      LS.snd.comp (LS.fst.comp LS.fst)
    have hacc : LS (fun s : ((ℕ × ℕ) × ℕ) × Bool => s.1.2)
        (encPair (encPair (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat) encBool) Turing.MultiTapeTM.encNat :=
      LS.snd.comp LS.fst
    have hsel : LS (fun s : ((ℕ × ℕ) × ℕ) × Bool => if s.2 then s.1.1.1 else 1)
        (encPair (encPair (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat) encBool) Turing.MultiTapeTM.encNat :=
      LS.ite LS.snd hb (LS.const 1)
    exact (LS.fst.comp LS.fst).prod (LS.mod' (LS.mul' (LS.mul' hacc hacc) hsel) hM)
  have hpm : LS (fun q : ℕ × ℕ × ℕ => pm q.2.2) (encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat)) Turing.MultiTapeTM.encNat :=
    ls_pm.comp (LS.snd.comp LS.snd)
  have h := LS.foldl (encA := encBool) (encL := Turing.MultiTapeTM.encBits)
    (encB := encPair (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat)
    (list := fun q : ℕ × ℕ × ℕ => q.2.1.bits.reverse)
    (init := fun q => ((q.1, pm q.2.2), 1 % pm q.2.2))
    (step := fun s bit => (s.1, powStep s.1.1 s.1.2 s.2 bit))
    (LS.bitsReverse.comp (LS.bits.comp (LS.fst.comp LS.snd)))
    ((LS.fst.prod hpm).prod (LS.mod' (LS.const 1) hpm)) hstep ⟨8, fun q i _ => by
      rw [foldl_keep (fun (bm : ℕ × ℕ) acc bit => powStep bm.1 bm.2 acc bit)]
      have hlt : ((q.2.1.bits.reverse.take i).foldl (fun acc bit => powStep q.1 (pm q.2.2) acc bit)
          (1 % pm q.2.2)) < pm q.2.2 := by
        have := foldl_inv (fun a => a < pm q.2.2) (fun acc bit => powStep q.1 (pm q.2.2) acc bit)
          (q.2.1.bits.reverse.take i) (1 % pm q.2.2) (Nat.mod_lt _ (pm_pos _))
          (fun s c _ _ => Nat.mod_lt _ (pm_pos _))
        exact this
      have h1 := length_bits_le_of_le hlt.le
      have h2 : (pm q.2.2).bits.length ≤ q.2.2.bits.length + 1 := by
        unfold pm
        rcases Nat.eq_zero_or_pos q.2.2 with h | h
        · simp [h]
        · rw [show max q.2.2 1 = q.2.2 by omega]; omega
      simp only [length_encPair, encNat_apply] at h1 h2 ⊢
      omega⟩
  refine (LS.snd.comp h).congr fun q => ?_
  rw [foldl_keep (fun (bm : ℕ × ℕ) acc bit => powStep bm.1 bm.2 acc bit)]
  rfl
theorem ls_zInv : LS (fun q : ℕ × ℕ => (zOps q.1).inv q.2) (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat := by
  have hp : LS (fun q : ℕ × ℕ => pm q.1) (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat := ls_pm.comp LS.fst
  have hr : LS (fun q : ℕ × ℕ => q.2 % pm q.1) (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat := LS.mod' LS.snd hp
  exact (LS.ite (LS.eq' hr (LS.const 0)) (LS.const 0)
    (ls_powMod.comp (hr.prod ((LS.sub' LS.fst (LS.const 2)).prod LS.fst)))).congr fun q => by
      show _ = (if q.2 % pm q.1 = 0 then 0 else powMod (q.2 % pm q.1) (q.1 - 2) q.1)
      simp only [decide_eq_true_eq]
section Fam
variable {sz : ℕ × ℕ × ℕ → ℕ}
def zFam : UFam where
  Par := ℕ
  R := ℕ
  encPar := Turing.MultiTapeTM.encNat
  encR := Turing.MultiTapeTM.encNat
  w := wZ
  w_pos _ := by unfold wZ; omega
  r0 := 0
  ops := zOps
  valid := zValid
  closed := zOps_closed
  len_valid p r h := by
    have := length_bits_le_of_le (le_of_lt h)
    simp only [wZ, encNat_apply] at this ⊢
    omega
  zero_pl := PL.of_LS (LS.const 0)
  one_pl := PL.of_LS (LS.mod' (LS.const 1) ls_pm)
  add_pl := PL.of_LS (LS.mod' (LS.add' (LS.fst.comp LS.snd) (LS.snd.comp LS.snd))
    (ls_pm.comp LS.fst))
  sub_pl := PL.of_LS (LS.mod' (LS.add' (LS.fst.comp LS.snd)
    (LS.mod' (LS.sub' (ls_pm.comp LS.fst) (LS.mod' (LS.snd.comp LS.snd) (ls_pm.comp LS.fst)))
      (ls_pm.comp LS.fst))) (ls_pm.comp LS.fst))
  mul_pl := PL.of_LS (LS.mod' (LS.mul' (LS.fst.comp LS.snd) (LS.snd.comp LS.snd))
    (ls_pm.comp LS.fst))
  neg_pl := PL.of_LS (LS.mod' (LS.sub' (ls_pm.comp LS.fst) (LS.mod' LS.snd (ls_pm.comp LS.fst)))
    (ls_pm.comp LS.fst))
  inv_pl := PL.of_LS ls_zInv
  norm_pl := PL.of_LS (LS.mod' LS.snd (ls_pm.comp LS.fst))
  eqb_pl := PL.of_LS (LS.eq' (LS.fst.comp LS.snd) (LS.snd.comp LS.snd))
end Fam
@[simp] theorem zFam_ops (p : ℕ) : zFam.ops p = zOps p := rfl
section Hom
variable (p : ℕ) [hp : Fact p.Prime]
theorem pm_prime : pm p = p := pm_of_pos hp.out.pos
theorem val_mod (x : ZMod p) : x.val % p = x.val := Nat.mod_eq_of_lt (ZMod.val_lt x)
theorem val_neg' (x : ZMod p) : (-x).val = (p - x.val % p) % p := by
  rw [val_mod, ZMod.neg_val]
  split_ifs with h
  · subst h; simp
  · have : 0 < x.val := by
      rcases Nat.eq_zero_or_pos x.val with h0 | h0
      · exact absurd ((ZMod.val_eq_zero x).1 h0) h
      · exact h0
    have := hp.out.pos
    rw [Nat.mod_eq_of_lt (by omega)]
theorem val_inv' (x : ZMod p) :
    (x⁻¹).val = if x.val % p = 0 then 0 else powMod (x.val % p) (p - 2) p := by
  rw [val_mod]
  split_ifs with h
  · rw [(ZMod.val_eq_zero x).1 h, inv_zero, ZMod.val_zero]
  · have hx : x ≠ 0 := fun h' => h (by rw [h', ZMod.val_zero])
    have h2 : 2 ≤ p := hp.out.two_le
    have hinv : x⁻¹ = x ^ (p - 2) := by
      apply inv_eq_of_mul_eq_one_right
      rw [← pow_succ', show p - 2 + 1 = p - 1 by omega, ZMod.pow_card_sub_one_eq_one hx]
    rw [hinv, powMod_eq, pm_prime]
    have : x ^ (p - 2) = ((x.val ^ (p - 2) : ℕ) : ZMod p) := by
      rw [Nat.cast_pow, ZMod.natCast_zmod_val]
    rw [this, ZMod.val_natCast]
theorem zHom : (fieldOps (ZMod p)).Hom (zOps p) ZMod.val where
  zero := ZMod.val_zero
  one := by
    show (1 : ZMod p).val = 1 % pm p
    rw [pm_prime, ZMod.val_one_eq_one_mod]
  add a b := by show (a + b).val = (a.val + b.val) % pm p; rw [pm_prime, ZMod.val_add]
  sub a b := by
    show (a - b).val = (a.val + (pm p - b.val % pm p) % pm p) % pm p
    rw [pm_prime, sub_eq_add_neg, ZMod.val_add, val_neg']
  mul a b := by show (a * b).val = (a.val * b.val) % pm p; rw [pm_prime, ZMod.val_mul]
  neg a := by show (-a).val = (pm p - a.val % pm p) % pm p; rw [pm_prime, val_neg']
  inv a := by
    show (a⁻¹).val = if a.val % pm p = 0 then 0 else powMod (a.val % pm p) (p - 2) p
    rw [pm_prime, val_inv']
  eqb a b := by
    show decide (a.val = b.val) = decide (a = b)
    simp only [decide_eq_decide]
    exact ⟨fun h => ZMod.val_injective p h, fun h => h ▸ rfl⟩
  norm a := by show (id a).val = a.val % pm p; rw [pm_prime, val_mod]; rfl
theorem z_val_mk (r : ℕ) : ((r : ZMod p)).val = (zOps p).norm r := by
  show _ = r % pm p
  rw [pm_prime, ZMod.val_natCast]
end Hom
end HypRecov.IMPL

end
section
namespace HypRecov.IMPL.AGM
open HypRecov.AGM HypRecov.GF HypRecov.IMPL
abbrev T3 := ℕ × ℕ × ℕ
abbrev RegsN := List (List (List T3))
def t3Add (p : ℕ) (x y : T3) : T3 := ((x.1 + y.1) % pm p, (x.2.1 + y.2.1) % pm p, (x.2.2 + y.2.2) % pm p)
def t3Scale (p c : ℕ) (x : T3) : T3 := ((c * x.1) % pm p, (c * x.2.1) % pm p, (c * x.2.2) % pm p)
def castT (p : ℕ) (x : T3) : Tri p := ((x.1 : ZMod p), (x.2.1 : ZMod p), (x.2.2 : ZMod p))
def castRegs (p : ℕ) (r : RegsN) : Regs p := r.map (·.map (·.map (castT p)))
def coefN (p l : ℕ) (s : List Bool) (i j : ℕ) : T3 :=
  if keep l (seedA l s) (seedB l s) i j then (1 % pm p, i % pm p, powMod (seedZ l s) i p) else (0, 0, 0)
def measTerm (p l : ℕ) (s : List Bool) (x : ℕ → ℕ) (j : ℕ) (acc : T3) (i : ℕ) : T3 :=
  t3Add p acc (t3Scale p (x i) (coefN p l s i j))
def measN (p l N : ℕ) (s : List Bool) (x : ℕ → ℕ) (j : ℕ) : T3 :=
  (List.range N).foldl (measTerm p l s x j) (0, 0, 0)
def incN (p n : ℕ) (U : List ℕ) (w : ℕ → ℕ → ℕ) (a i : ℕ) : ℕ :=
  if i / n < i % n ∧ i / n ∈ U ∧ i % n ∈ U then
    (if a = i / n then w (i / n) (i % n) % pm p
      else if a = i % n then (pm p - w (i / n) (i % n) % pm p) % pm p else 0)
  else 0
def vertexRegsN (p n l L B : ℕ) (U : List ℕ) (w : ℕ → ℕ → ℕ) (seeds : List (List (List Bool)))
    (a : ℕ) : RegsN :=
  (List.range L).map fun φ => (List.range B).map fun ρ =>
    (List.range (d l + 1)).map fun j => measN p l (n * n) (seedAt seeds φ ρ) (incN p n U w a) j
def decLevelN (p N z : ℕ) (r : T3) : Option ℕ :=
  if r.1 % pm p = 0 then none else
    if (r.2.1 % pm p * (zOps p).inv (r.1 % pm p)) % pm p < N ∧
        r.2.2 % pm p = (r.1 % pm p * powMod z ((r.2.1 % pm p * (zOps p).inv (r.1 % pm p)) % pm p) p) % pm p then
      some ((r.2.1 % pm p * (zOps p).inv (r.1 % pm p)) % pm p) else none
def sampDecodeN (p N l : ℕ) (s : List Bool) (rows : List T3) : Option ℕ :=
  rows.findSome? (decLevelN p N (seedZ l s))
def repDecodeN (p N l B : ℕ) (seeds : List (List Bool)) (rows : ℕ → List T3) : Option ℕ :=
  (List.range B).findSome? (fun ρ => sampDecodeN p N l (seeds.getD ρ []) (rows ρ))
def regAtN (r : RegsN) (φ ρ j : ℕ) : T3 := ((r.getD φ []).getD ρ []).getD j (0, 0, 0)
def t3Sum (p : ℕ) (xs : List T3) : T3 := xs.foldl (t3Add p) (0, 0, 0)
def compRowsN (p l : ℕ) (U : List ℕ) (regs : List RegsN) (C : List ℕ) (φ ρ : ℕ) : List T3 :=
  (List.range (d l + 1)).map fun j =>
    t3Sum p (((U.zip regs).filter (fun q => C.contains q.1)).map (fun q => regAtN q.2 φ ρ j))
def compQueryN (p n l B : ℕ) (U : List ℕ) (seeds : List (List (List Bool))) (regs : List RegsN)
    (φ : ℕ) (C : List ℕ) : Option (ℕ × ℕ) :=
  (repDecodeN p (n * n) l B (seeds.getD φ []) (compRowsN p l U regs C φ)).map (fun i => (i / n, i % n))
def forestDecodeN (p n l L B : ℕ) (U : List ℕ) (seeds : List (List (List Bool)))
    (regs : List RegsN) : List (ℕ × ℕ) :=
  (boruvka U L (compQueryN p n l B U seeds regs)).2
section Sem
variable {p : ℕ}
theorem castT_add (hp : 0 < p) (x y : T3) : castT p (t3Add p x y) = castT p x + castT p y := by
  simp [castT, t3Add, pm_of_pos hp]
theorem castT_scale (hp : 0 < p) (c : ℕ) (x : T3) :
    castT p (t3Scale p c x) = (c : ZMod p) • castT p x := by
  simp [castT, t3Scale, pm_of_pos hp]
theorem castT_zero : castT p (0, 0, 0) = 0 := by simp [castT]
theorem castT_coefN (hp : 0 < p) (l : ℕ) (s : List Bool) (i j : ℕ) :
    castT p (coefN p l s i j) = coef p l s i j := by
  unfold coefN coef
  rw [pm_of_pos hp]
  split_ifs
  · simp only [castT, ZMod.natCast_mod, Nat.cast_one, Prod.mk.injEq, true_and]
    rw [powMod_eq, pm_of_pos hp, ZMod.natCast_mod, Nat.cast_pow]
  · exact castT_zero
theorem foldl_measTerm (l : ℕ) (s : List Bool) (x : ℕ → ℕ) (j : ℕ) (hp : 0 < p) (N : ℕ) :
    castT p ((List.range N).foldl (measTerm p l s x j) (0, 0, 0)) =
      ∑ i ∈ Finset.range N, ((x i : ℕ) : ZMod p) • coef p l s i j := by
  induction N with
  | zero => simp [castT_zero]
  | succ N ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Finset.sum_range_succ,
      ← ih, measTerm, castT_add hp, castT_scale hp, castT_coefN hp]
theorem castT_measN (hp : 0 < p) (l N : ℕ) (s : List Bool) (x : ℕ → ℕ) (j : ℕ) :
    castT p (measN p l N s x j) = meas p l N s (fun i => (x i : ZMod p)) j := by
  unfold measN meas; exact foldl_measTerm l s x j hp N
theorem cast_incN (hp : 0 < p) (n : ℕ) (U : List ℕ) (w : ℕ → ℕ → ℕ) (a i : ℕ) :
    ((incN p n U w a i : ℕ) : ZMod p) = inc n U (fun u v => (w u v : ZMod p)) a i := by
  unfold incN inc
  rw [pm_of_pos hp]
  split_ifs <;> simp only [ZMod.natCast_mod, Nat.cast_zero]
  rw [Nat.cast_sub (Nat.mod_lt _ hp).le, ZMod.natCast_self, ZMod.natCast_mod, zero_sub]
theorem castRegs_vertexRegsN (hp : 0 < p) (n l L B : ℕ) (U : List ℕ) (w : ℕ → ℕ → ℕ)
    (seeds : List (List (List Bool))) (a : ℕ) :
    castRegs p (vertexRegsN p n l L B U w seeds a) =
      vertexRegs p n l L B U (fun u v => (w u v : ZMod p)) seeds a := by
  unfold castRegs vertexRegsN vertexRegs measRows
  simp only [List.map_map]
  refine List.map_congr_left fun φ _ => ?_
  simp only [Function.comp_apply, List.map_map]
  refine List.map_congr_left fun ρ _ => ?_
  simp only [Function.comp_apply, List.map_map]
  refine List.map_congr_left fun j _ => ?_
  simp only [Function.comp_apply]
  rw [castT_measN hp]
  congr 1
  funext i
  exact cast_incN hp n U w a i
theorem castT_foldl_add (hp : 0 < p) (xs : List T3) (acc : T3) :
    castT p (xs.foldl (t3Add p) acc) = castT p acc + (xs.map (castT p)).sum := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih => rw [List.foldl_cons, ih, castT_add hp]; simp [add_assoc]
theorem castT_t3Sum (hp : 0 < p) (xs : List T3) :
    castT p (t3Sum p xs) = (xs.map (castT p)).sum := by
  unfold t3Sum; rw [castT_foldl_add hp, castT_zero, zero_add]
theorem regAt_castRegs (r : RegsN) (φ ρ j : ℕ) :
    regAt (castRegs p r) φ ρ j = castT p (regAtN r φ ρ j) := by
  unfold regAt regAtN castRegs
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases h1 : r[φ]? <;> simp
  · rw [castT_zero]
  · rename_i a
    cases h2 : a[ρ]? <;> simp
    · rw [castT_zero]
    · rename_i b
      cases h3 : b[j]? <;> simp [castT_zero]
theorem compRows_castRegs (hp : 0 < p) (l : ℕ) (U : List ℕ) (regs : List RegsN) (C : List ℕ) (φ ρ : ℕ) :
    compRows p l U (regs.map (castRegs p)) C φ ρ = (compRowsN p l U regs C φ ρ).map (castT p) := by
  unfold compRows compRowsN
  rw [List.map_map]
  refine List.map_congr_left fun j _ => ?_
  simp only [Function.comp_apply, castT_t3Sum hp, List.zip_map_right, List.filter_map, List.map_map]
  congr 1
  refine List.map_congr_left fun q _ => ?_
  simp only [Function.comp_apply, Prod.map_snd, regAt_castRegs]
theorem findSome_map_opt {α β γ : Type*} (l : List α) (f : α → Option β) (g : β → γ) :
    l.findSome? (fun a => (f a).map g) = (l.findSome? f).map g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.findSome?_cons]
    cases f a <;> simp [ih]
section Prime
variable [hp : Fact p.Prime]
theorem decLevel_castT (N z : ℕ) (r : T3) :
    (decLevel p N ((z : ℕ) : ZMod p) (castT p r)).map Prod.fst = decLevelN p N z r := by
  have hp0 : 0 < p := hp.out.pos
  have hpm : pm p = p := pm_prime p
  have h1 : ((r.1 : ℕ) : ZMod p).val = r.1 % p := ZMod.val_natCast p r.1
  have h2 : ((r.2.1 : ℕ) : ZMod p).val = r.2.1 % p := ZMod.val_natCast p r.2.1
  have h3 : ((r.2.2 : ℕ) : ZMod p).val = r.2.2 % p := ZMod.val_natCast p r.2.2
  have hinv : (((r.1 : ℕ) : ZMod p)⁻¹).val = (zOps p).inv (r.1 % p) := by
    have := (zHom p).inv ((r.1 : ℕ) : ZMod p)
    rw [h1] at this; exact this
  have hK : (((r.2.1 : ℕ) : ZMod p) * ((r.1 : ℕ) : ZMod p)⁻¹).val =
      (r.2.1 % p * (zOps p).inv (r.1 % p)) % p := by
    rw [ZMod.val_mul, h2, hinv]
  have hz : ∀ K : ℕ, ((((z : ℕ) : ZMod p)) ^ K).val = powMod z K p := by
    intro K
    rw [← Nat.cast_pow, ZMod.val_natCast, powMod_eq, hpm]
  have h0 : ((r.1 : ℕ) : ZMod p) = 0 ↔ r.1 % p = 0 := by
    rw [← h1, ZMod.val_eq_zero]
  unfold decLevel decLevelN castT
  simp only [hpm]
  rw [hK]
  by_cases ha : r.1 % p = 0
  · rw [if_pos (h0.2 ha), if_pos ha]; rfl
  · rw [if_neg (fun h => ha (h0.1 h)), if_neg ha]
    have heq : (((r.2.2 : ℕ) : ZMod p) = ((r.1 : ℕ) : ZMod p) *
        ((z : ℕ) : ZMod p) ^ ((r.2.1 % p * (zOps p).inv (r.1 % p)) % p)) ↔
        r.2.2 % p = (r.1 % p * powMod z ((r.2.1 % p * (zOps p).inv (r.1 % p)) % p) p) % p := by
      rw [← ZMod.val_injective p |>.eq_iff, ZMod.val_mul, h1, h3, hz]
    by_cases hc : (r.2.1 % p * (zOps p).inv (r.1 % p)) % p < N ∧
        r.2.2 % p = (r.1 % p * powMod z ((r.2.1 % p * (zOps p).inv (r.1 % p)) % p) p) % p
    · rw [if_pos ⟨hc.1, heq.2 hc.2⟩, if_pos hc]; rfl
    · rw [if_neg (fun h => hc ⟨h.1, heq.1 h.2⟩), if_neg hc]; rfl
theorem sampDecode_castT (N l : ℕ) (s : List Bool) (rows : List T3) :
    (sampDecode p N l s (rows.map (castT p))).map Prod.fst = sampDecodeN p N l s rows := by
  unfold sampDecode sampDecodeN
  rw [List.findSome?_map, ← findSome_map_opt]
  congr 1
  funext r
  exact decLevel_castT (p := p) N (seedZ l s) r
theorem repDecode_castT (N l B : ℕ) (seeds : List (List Bool)) (rows : ℕ → List T3) :
    (repDecode p N l B seeds (fun ρ => (rows ρ).map (castT p))).map Prod.fst =
      repDecodeN p N l B seeds rows := by
  unfold repDecode repDecodeN
  rw [← findSome_map_opt]
  congr 1
  funext ρ
  exact sampDecode_castT (p := p) N l _ (rows ρ)
theorem compQuery_castRegs (n l B : ℕ) (U : List ℕ) (seeds : List (List (List Bool)))
    (regs : List RegsN) (φ : ℕ) (C : List ℕ) :
    compQuery p n l B U seeds (regs.map (castRegs p)) φ C = compQueryN p n l B U seeds regs φ C := by
  unfold compQuery compQueryN
  have : compRows p l U (regs.map (castRegs p)) C φ =
      fun ρ => (compRowsN p l U regs C φ ρ).map (castT p) :=
    funext fun ρ => compRows_castRegs hp.out.pos l U regs C φ ρ
  rw [this, ← repDecode_castT, Option.map_map]
  rfl
theorem forestDecode_castRegs (n l L B : ℕ) (U : List ℕ) (seeds : List (List (List Bool)))
    (regs : List RegsN) :
    forestDecode p n l L B U seeds (regs.map (castRegs p)) = forestDecodeN p n l L B U seeds regs := by
  unfold forestDecode forestDecodeN
  have : compQuery p n l B U seeds (regs.map (castRegs p)) = compQueryN p n l B U seeds regs :=
    funext fun φ => funext fun C => compQuery_castRegs n l B U seeds regs φ C
  rw [this]
end Prime
end Sem
end HypRecov.IMPL.AGM

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL
open Turing.MultiTapeTM HypRecov.LS HypRecov.GF
abbrev eB : List Bool ↪ List Bool := encList encBool
theorem length_eB (a : List Bool) : (eB a).length = 3 * a.length := by
  induction a with
  | nil => rfl
  | cons b a ih =>
    rw [encList_cons, List.length_append, ih]
    simp [frame]
    omega
def wG (l : ℕ) : ℕ := 3 * d l + 1
theorem d_le_wG (l : ℕ) : d l ≤ wG l := by unfold wG; omega
theorem one_le_wG (l : ℕ) : 1 ≤ wG l := by unfold wG; omega
theorem l_le_wG (l : ℕ) : l ≤ wG l := by
  have := Nat.lt_pow_self (n := l) (show 1 < 3 by norm_num)
  unfold wG d; omega
theorem foldl_mul_replicate (c n acc : ℕ) :
    (List.replicate n true).foldl (fun a _ => c * a) acc = c ^ n * acc := by
  induction n generalizing acc with
  | zero => simp
  | succ n ih => rw [List.replicate_succ, List.foldl_cons, ih]; ring
theorem size_pow_le (c m : ℕ) : (c ^ m).size ≤ c * m + 1 := by
  rw [Nat.size_le]
  calc c ^ m ≤ (2 ^ c) ^ m := Nat.pow_le_pow_left (Nat.lt_two_pow_self).le m
    _ = 2 ^ (c * m) := by rw [← pow_mul]
    _ < 2 ^ (c * m + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
theorem LS.powU (c : ℕ) : LS (fun n : ℕ => c ^ n) encUnary Turing.MultiTapeTM.encNat := by
  have h := LS.foldl (encA := encBool) (encL := Turing.MultiTapeTM.encBits) (encB := Turing.MultiTapeTM.encNat)
    (list := fun n : ℕ => List.replicate n true) (init := fun _ => 1) (step := fun a _ => c * a)
    LS.unaryBits (LS.const 1) (LS.mul' (LS.const c) LS.fst) ⟨c + 1, fun n i hi => by
      rw [List.take_replicate, foldl_mul_replicate, mul_one, encNat_apply]
      have := size_pow_le c (min i n)
      have := Nat.size_eq_bits_len (c ^ min i n)
      have : min i n ≤ n := min_le_right _ _
      simp only [encUnary_apply, List.length_replicate]
      nlinarith⟩
  exact h.congr fun n => by simp only [foldl_mul_replicate, mul_one]
theorem PL.lU : PL wG (fun l => l) Turing.MultiTapeTM.encNat encUnary :=
  PL.natToUnary.mono_sz ⟨1, fun l => by have := l_le_wG l; dsimp only; omega⟩
theorem PL.t3U : PL wG (fun l => 3 ^ l) Turing.MultiTapeTM.encNat encUnary := by
  have h := PL.natToUnary.comp (PL.ls (LS.powU 3) PL.lU) (sz' := fun n => n)
    ⟨1, fun l => by have := d_le_wG l; unfold d at this; dsimp only; omega⟩
  exact h
theorem PL.dU : PL wG (fun l => d l) Turing.MultiTapeTM.encNat encUnary := by
  have h3 : LS (fun n : ℕ => 2 * 3 ^ n) encUnary Turing.MultiTapeTM.encNat := LS.mul' (LS.const 2) (LS.powU 3)
  exact PL.natToUnary.comp (PL.ls h3 PL.lU) (sz' := fun n => n)
    ⟨1, fun l => by have := d_le_wG l; have h2 : d l = 2 * 3 ^ l := rfl; dsimp only; omega⟩
theorem gfZero_pl : PL wG (fun l => gfZero l) Turing.MultiTapeTM.encNat eB :=
  (PL.ls (LS.replicateU (enc := encBool) false) PL.dU).congr fun _ => rfl
theorem gfOne_pl : PL wG (fun l => gfOne l) Turing.MultiTapeTM.encNat eB :=
  (PL.ls₂ LS.cons (PL.const true)
    (PL.ls (LS.replicateU (enc := encBool) false) (PL.ls LS.unaryPred PL.dU))).congr fun _ => rfl
theorem getElem_blk (k i : ℕ) (h : i < (true :: List.replicate (k - 1) false).length) :
    (true :: List.replicate (k - 1) false)[i] = (i == 0) := by
  cases i <;> simp
theorem gfMask_eq (l : ℕ) : gfMask l =
    (true :: List.replicate (3 ^ l - 1) false) ++ (true :: List.replicate (3 ^ l - 1) false) := by
  have hk : 1 ≤ 3 ^ l := Nat.one_le_pow _ _ (by norm_num)
  apply List.ext_getElem
  · simp [gfMask, d]; omega
  · intro i h1 h2
    simp only [gfMask, List.getElem_map, List.getElem_range]
    have hlen : (true :: List.replicate (3 ^ l - 1) false).length = 3 ^ l := by simp; omega
    by_cases h : i < 3 ^ l
    · rw [List.getElem_append_left (by omega), getElem_blk]
      rw [Bool.eq_iff_iff]; simp only [Bool.or_eq_true, beq_iff_eq]; omega
    · rw [List.getElem_append_right (by omega), getElem_blk, hlen]
      rw [Bool.eq_iff_iff]; simp only [Bool.or_eq_true, beq_iff_eq]; omega
theorem gfMask_pl : PL wG (fun l => gfMask l) Turing.MultiTapeTM.encNat eB := by
  have hb : PL wG (fun l => true :: List.replicate (3 ^ l - 1) false) Turing.MultiTapeTM.encNat eB :=
    PL.ls₂ LS.cons (PL.const true) (PL.ls (LS.replicateU false) (PL.ls LS.unaryPred PL.t3U))
  exact (PL.ls₂ LS.append hb hb).congr fun l => (gfMask_eq l).symm
def gfAddStep (s : List Bool × List Bool) (x : Bool) : List Bool × List Bool :=
  (s.1.tail, s.2 ++ [xor x (s.1.headD false)])
theorem gfAdd_fold (a b acc : List Bool) (N : ℕ) (hN : a.length ≤ N) :
    a.foldl gfAddStep (b, acc) =
      (b.drop a.length, acc ++ List.zipWith xor a (b ++ List.replicate N false)) := by
  induction a generalizing b acc N with
  | nil => simp
  | cons x a ih =>
    simp only [List.length_cons] at hN
    rw [List.foldl_cons, gfAddStep]
    cases b with
    | nil =>
      obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
      rw [ih _ _ M (by omega)]
      simp [List.replicate_succ]
    | cons c b =>
      rw [ih _ _ N (by omega)]
      simp
theorem zipWith_pad_take (a b : List Bool) (k : ℕ) :
    (List.zipWith xor a (b ++ List.replicate k false)).take b.length = List.zipWith xor a b := by
  induction a generalizing b with
  | nil => simp
  | cons x a ih =>
    cases b with
    | nil => simp
    | cons c b => simp [ih]
theorem gfAdd_eq (a b : List Bool) :
    gfAdd a b = ((a.foldl gfAddStep (b, [])).2).take b.length := by
  rw [gfAdd_fold a b [] a.length le_rfl, List.nil_append, zipWith_pad_take]; rfl
theorem LS.gfAdd : LS (fun p : List Bool × List Bool => gfAdd p.1 p.2) (encPair eB eB) eB := by
  have hxor : LS (fun p : Bool × Bool => xor p.1 p.2) (encPair encBool encBool) encBool :=
    LS.of_finite _
  have hstep : LS (fun q : (List Bool × List Bool) × Bool => gfAddStep q.1 q.2)
      (encPair (encPair eB eB) encBool) (encPair eB eB) :=
    (LS.tail.comp (LS.fst.comp LS.fst)).prod (LS.snoc.comp ((LS.snd.comp LS.fst).prod
      (hxor.comp (LS.snd.prod ((LS.headD false).comp (LS.fst.comp LS.fst))))))
  have h := LS.foldl (encA := encBool) (encL := eB) (encB := encPair eB eB)
    (list := fun p : List Bool × List Bool => p.1) (init := fun p => (p.2, []))
    (step := gfAddStep) LS.fst (LS.snd.prod (LS.const [])) hstep ⟨3, fun p i _ => by
      rw [gfAdd_fold _ _ _ (p.1.take i).length le_rfl, length_encPair, length_eB, length_eB, length_encPair, length_eB, length_eB]
      simp only [List.nil_append, List.length_drop, List.length_zipWith, List.length_append,
        List.length_replicate, List.length_take]
      have : min i p.1.length ≤ p.1.length := min_le_right _ _
      have : min (min i p.1.length) (p.2.length + min i p.1.length) ≤ p.1.length := by omega
      omega⟩
  exact (LS.take.comp ((LS.snd.comp h).prod (LS.lenU.comp LS.snd))).congr fun p =>
    (gfAdd_eq p.1 p.2).symm
theorem length_gfAdd_le (a b : List Bool) : (gfAdd a b).length ≤ b.length := by
  simp [gfAdd]
theorem LS.gfEq : LS (fun p : List Bool × List Bool => gfEq p.1 p.2) (encPair eB eB) encBool :=
  LS.eq.congr fun p => by
    unfold HypRecov.GF.gfEq
    by_cases h : p.1 = p.2 <;> simp [h]
theorem gfFit_pl : PL (fun q : ℕ × List Bool => wG q.1) (fun q => gfFit q.1 q.2)
    (encPair Turing.MultiTapeTM.encNat eB) eB := by
  have hl : PL (fun q : ℕ × List Bool => wG q.1) (fun q => q.1) (encPair Turing.MultiTapeTM.encNat eB) Turing.MultiTapeTM.encNat :=
    PL.fst' PL.id
  have hd : PL (fun q : ℕ × List Bool => wG q.1) (fun q => d q.1) (encPair Turing.MultiTapeTM.encNat eB) encUnary :=
    PL.dU.comp_le hl fun _ => le_rfl
  have ha : PL (fun q : ℕ × List Bool => wG q.1) (fun q => q.2) (encPair Turing.MultiTapeTM.encNat eB) eB :=
    PL.snd' PL.id
  exact PL.ls₂ LS.take (PL.ls₂ LS.append ha (PL.ls (LS.replicateU false) hd)) hd
theorem foldl_snoc (l acc : List Bool) : l.foldl (fun acc b => acc ++ [b]) acc = acc ++ l := by
  induction l generalizing acc with
  | nil => simp
  | cons b l ih => rw [List.foldl_cons, ih]; simp
theorem LS.bitsToList : LS (fun l : List Bool => l) Turing.MultiTapeTM.encBits eB := by
  have h := LS.foldl (encA := encBool) (encL := Turing.MultiTapeTM.encBits) (encB := eB)
    (list := fun l : List Bool => l) (init := fun _ => []) (step := fun acc b => acc ++ [b])
    LS.id (LS.const []) (LS.snoc.comp (LS.fst.prod LS.snd)) ⟨3, fun l i _ => by
      rw [foldl_snoc, List.nil_append, length_eB, List.length_take]
      have : min i l.length ≤ l.length := min_le_right _ _
      show _ ≤ 3 * (l.length + 1)
      omega⟩
  exact h.congr fun l => by rw [foldl_snoc, List.nil_append]
theorem testBit_eq_getD_bits (x i : ℕ) : x.testBit i = x.bits.getD i false := by
  conv_lhs => rw [← gfToNat_bits x]
  exact testBit_gfToNat _ i
theorem gfOfNat_eq (l x : ℕ) : gfOfNat l x = gfFit l x.bits := by
  apply List.ext_getElem
  · simp [gfOfNat, length_gfFit]
  · intro i h1 h2
    simp only [gfOfNat, List.getElem_map, List.getElem_range, gfFit, List.getElem_take,
      testBit_eq_getD_bits, List.getD_eq_getElem?_getD]
    rw [List.getElem_append]
    split_ifs with h
    · simp [List.getElem?_eq_getElem h]
    · simp [List.getElem?_eq_none (by omega : x.bits.length ≤ i)]
theorem gfOfNat_pl : PL (fun q : ℕ × ℕ => wG q.1) (fun q => gfOfNat q.1 q.2)
    (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat) eB := by
  have h := gfFit_pl.comp_le ((PL.fst' PL.id).prod (PL.ls (LS.bitsToList.comp LS.bits) (PL.snd' PL.id)))
    (g := fun q : ℕ × ℕ => (q.1, q.2.bits)) fun _ => le_rfl
  exact h.congr fun q => (gfOfNat_eq q.1 q.2).symm
theorem gfToNat_eq (a : List Bool) : gfToNat a = a.reverse.foldl (fun n b => Nat.bit b n) 0 := by
  rw [List.foldl_reverse]
  induction a with
  | nil => rfl
  | cons b a ih => rw [gfToNat_cons_eq_bit, ih]; rfl
theorem LS.gfToNat : LS gfToNat eB Turing.MultiTapeTM.encNat := by
  have h := LS.foldl (encA := encBool) (encL := eB) (encB := Turing.MultiTapeTM.encNat)
    (list := fun a : List Bool => a.reverse) (init := fun _ => 0)
    (step := fun n b => Nat.bit b n) LS.reverse (LS.const 0) LS.natBit ⟨1, fun a i hi => by
      have hv : (a.reverse.take i).foldl (fun n b => Nat.bit b n) 0 =
          HypRecov.GF.gfToNat (a.reverse.take i).reverse := by
        rw [gfToNat_eq, List.reverse_reverse]
      rw [hv, encNat_apply, Nat.size_eq_bits_len] at *
      have := gfToNat_lt (a.reverse.take i).reverse
      have hs : (HypRecov.GF.gfToNat (a.reverse.take i).reverse).size ≤ (a.reverse.take i).reverse.length :=
        Nat.size_le.2 this
      simp only [List.length_reverse, List.length_take] at hs hi
      rw [length_eB]
      omega⟩
  exact h.congr fun a => (gfToNat_eq a).symm
theorem gfMulX_pl : PL (fun q : ℕ × List Bool => wG q.1) (fun q => gfMulX q.1 q.2)
    (encPair Turing.MultiTapeTM.encNat eB) eB := by
  let S := fun q : ℕ × List Bool => wG q.1
  let E := encPair Turing.MultiTapeTM.encNat eB
  have hl : PL S (fun q => q.1) E Turing.MultiTapeTM.encNat := PL.fst' PL.id
  have ha : PL S (fun q => q.2) E eB := PL.snd' PL.id
  have hd1 : PL S (fun q => d q.1 - 1) E encUnary :=
    PL.ls LS.unaryPred (PL.dU.comp_le hl fun _ => le_rfl)
  have hc : PL S (fun q => q.2.getD (d q.1 - 1) false) E encBool :=
    PL.ls₂ (LS.getD (enc := encBool) false) ha hd1
  have ht : PL S (fun q => false :: q.2.take (d q.1 - 1)) E eB :=
    PL.ls₂ LS.cons (PL.const false) (PL.ls₂ LS.take ha hd1)
  have hm : PL S (fun q => gfMask q.1) E eB := gfMask_pl.comp_le hl fun _ => le_rfl
  exact (PL.ite hc (PL.ls₂ LS.gfAdd ht hm) ht).congr fun q => rfl
theorem length_gfMulX_le (l : ℕ) (a : List Bool) : (gfMulX l a).length ≤ d l := by
  have := two_le_d l
  unfold gfMulX
  split_ifs
  · exact (length_gfAdd_le _ _).trans (length_gfMask l).le
  · simp; omega
def gfMulStep (pa : ℕ × List Bool) (acc : List Bool) (bit : Bool) : List Bool :=
  gfAdd (if bit then pa.2 else gfZero pa.1) (gfMulX pa.1 acc)
theorem gfMul_eq (l : ℕ) (a b : List Bool) :
    gfMul l a b = b.reverse.foldl (gfMulStep (l, a)) (gfZero l) := by
  rw [List.foldl_reverse]; rfl
theorem gfMul_fold_len (l : ℕ) (a : List Bool) (bs acc : List Bool) (h : acc.length ≤ d l) :
    (bs.foldl (gfMulStep (l, a)) acc).length ≤ d l :=
  foldl_inv (fun s : List Bool => s.length ≤ d l) _ bs acc h fun s _ _ _ =>
    (length_gfAdd_le _ _).trans (length_gfMulX_le l s)
theorem length_gfMul_le (l : ℕ) (a b : List Bool) : (gfMul l a b).length ≤ d l := by
  rw [gfMul_eq]; exact gfMul_fold_len l a _ _ (length_gfZero l).le
theorem gfMul_pl : PL (fun q : ℕ × List Bool × List Bool => wG q.1) (fun q => gfMul q.1 q.2.1 q.2.2)
    (encPair Turing.MultiTapeTM.encNat (encPair eB eB)) eB := by
  let S := fun y : ((ℕ × List Bool) × List Bool) × Bool => wG y.1.1.1
  let E := encPair (encPair (encPair Turing.MultiTapeTM.encNat eB) eB) encBool
  have hl : PL S (fun y => y.1.1.1) E Turing.MultiTapeTM.encNat := PL.fst' (PL.fst' (PL.fst' PL.id))
  have ha : PL S (fun y => y.1.1.2) E eB := PL.snd' (PL.fst' (PL.fst' PL.id))
  have hacc : PL S (fun y => y.1.2) E eB := PL.snd' (PL.fst' PL.id)
  have hbit : PL S (fun y => y.2) E encBool := PL.snd' PL.id
  have hstep : PL S (fun y => gfMulStep y.1.1 y.1.2 y.2) E eB :=
    (PL.ls₂ LS.gfAdd (PL.ite hbit ha (gfZero_pl.comp_le hl fun _ => le_rfl))
      (gfMulX_pl.comp_le (hl.prod hacc) fun _ => le_rfl)).congr fun y => rfl
  let S' := fun q : ℕ × List Bool × List Bool => wG q.1
  let E' := encPair Turing.MultiTapeTM.encNat (encPair eB eB)
  have hl' : PL S' (fun q => q.1) E' Turing.MultiTapeTM.encNat := PL.fst' PL.id
  have hfold := PL.foldlWith (encP := encPair Turing.MultiTapeTM.encNat eB) (encA := encBool) (encL := eB) (encB := eB)
    (par := fun q : ℕ × List Bool × List Bool => (q.1, q.2.1)) (list := fun q => q.2.2.reverse)
    (init := fun q => gfZero q.1) (step := gfMulStep)
    (hl'.prod (PL.fst' (PL.snd' PL.id))) (PL.ls LS.reverse (PL.snd' (PL.snd' PL.id)))
    (gfZero_pl.comp_le hl' fun _ => le_rfl) hstep
    ⟨1, fun q i _ => by
      have := gfMul_fold_len q.1 q.2.1 (q.2.2.reverse.take i) _ (length_gfZero q.1).le
      have := d_le_wG q.1
      rw [length_eB]
      simp only [S', E'] at *
      unfold wG at *
      omega⟩
    ⟨1, fun q i _ => by first | omega | (simp only [S, S']; omega)⟩
  exact hfold.congr fun q => (gfMul_eq _ _ _).symm
theorem gfSq_pl : PL (fun q : ℕ × List Bool => wG q.1) (fun q => gfSq q.1 q.2) (encPair Turing.MultiTapeTM.encNat eB)
    eB :=
  gfMul_pl.comp_le ((PL.fst' PL.id).prod ((PL.snd' PL.id).prod (PL.snd' PL.id))) fun _ => le_rfl
theorem length_gfSq_le (l : ℕ) (a : List Bool) : (gfSq l a).length ≤ d l := length_gfMul_le l a a
def gfPowStep (pa : ℕ × List Bool) (acc : List Bool) (bit : Bool) : List Bool :=
  if bit then gfMul pa.1 (gfSq pa.1 acc) pa.2 else gfSq pa.1 acc
theorem gfPow_eq (l : ℕ) (a : List Bool) (e : ℕ) :
    gfPow l a e = e.bits.reverse.foldl (gfPowStep (l, a)) (gfOne l) := by
  rw [List.foldl_reverse]; rfl
theorem gfPow_fold_len (l : ℕ) (a : List Bool) (bs acc : List Bool) (h : acc.length ≤ d l) :
    (bs.foldl (gfPowStep (l, a)) acc).length ≤ d l :=
  foldl_inv (fun s : List Bool => s.length ≤ d l) _ bs acc h fun s bit _ _ => by
    unfold gfPowStep; split_ifs
    · exact length_gfMul_le _ _ _
    · exact length_gfSq_le _ _
theorem gfPow_pl : PL (fun q : ℕ × List Bool × ℕ => wG q.1) (fun q => gfPow q.1 q.2.1 q.2.2)
    (encPair Turing.MultiTapeTM.encNat (encPair eB Turing.MultiTapeTM.encNat)) eB := by
  let S := fun y : ((ℕ × List Bool) × List Bool) × Bool => wG y.1.1.1
  let E := encPair (encPair (encPair Turing.MultiTapeTM.encNat eB) eB) encBool
  have hl : PL S (fun y => y.1.1.1) E Turing.MultiTapeTM.encNat := PL.fst' (PL.fst' (PL.fst' PL.id))
  have ha : PL S (fun y => y.1.1.2) E eB := PL.snd' (PL.fst' (PL.fst' PL.id))
  have hacc : PL S (fun y => y.1.2) E eB := PL.snd' (PL.fst' PL.id)
  have hbit : PL S (fun y => y.2) E encBool := PL.snd' PL.id
  have hsq : PL S (fun y => gfSq y.1.1.1 y.1.2) E eB := gfSq_pl.comp_le (hl.prod hacc) fun _ => le_rfl
  have hstep : PL S (fun y => gfPowStep y.1.1 y.1.2 y.2) E eB :=
    (PL.ite hbit (gfMul_pl.comp_le (hl.prod (hsq.prod ha)) fun _ => le_rfl) hsq).congr fun y => rfl
  let S' := fun q : ℕ × List Bool × ℕ => wG q.1
  let E' := encPair Turing.MultiTapeTM.encNat (encPair eB Turing.MultiTapeTM.encNat)
  have hl' : PL S' (fun q => q.1) E' Turing.MultiTapeTM.encNat := PL.fst' PL.id
  have hfold := PL.foldlWith (encP := encPair Turing.MultiTapeTM.encNat eB) (encA := encBool) (encL := Turing.MultiTapeTM.encBits)
    (encB := eB) (par := fun q : ℕ × List Bool × ℕ => (q.1, q.2.1))
    (list := fun q => q.2.2.bits.reverse)
    (init := fun q => gfOne q.1) (step := gfPowStep)
    (hl'.prod (PL.fst' (PL.snd' PL.id))) (PL.ls (f := fun n : ℕ => n.bits.reverse) (g := fun q : ℕ × List Bool × ℕ => q.2.2)
      (LS.bitsReverse.comp LS.bits)
      (PL.snd' (PL.snd' PL.id)))
    (gfOne_pl.comp_le hl' fun _ => le_rfl) hstep
    ⟨1, fun q i _ => by
      have := gfPow_fold_len q.1 q.2.1 (q.2.2.bits.reverse.take i) _ (length_gfOne q.1).le
      have := d_le_wG q.1
      rw [length_eB]
      simp only [S', E'] at *
      unfold wG at *
      omega⟩
    ⟨1, fun q i _ => by first | omega | (simp only [S, S']; omega)⟩
  exact hfold.congr fun q => (gfPow_eq _ _ _).symm
theorem invExp_pl : PL wG (fun l => 2 ^ d l - 2) Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat :=
  PL.ls (LS.sub' (LS.powU 2) (LS.const 2)) PL.dU
theorem gfInv_pl : PL (fun q : ℕ × List Bool => wG q.1) (fun q => gfInv q.1 q.2) (encPair Turing.MultiTapeTM.encNat eB)
    eB := by
  have hl : PL (fun q : ℕ × List Bool => wG q.1) (fun q => q.1) (encPair Turing.MultiTapeTM.encNat eB) Turing.MultiTapeTM.encNat :=
    PL.fst' PL.id
  exact (gfPow_pl.comp_le (hl.prod ((PL.snd' PL.id).prod (invExp_pl.comp_le hl fun _ => le_rfl)))
    fun _ => le_rfl).congr fun q => rfl
end HypRecov.IMPL

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL
open Turing.MultiTapeTM HypRecov.LS HypRecov.GF
def gfOps (l : ℕ) : FOps (List Bool) where
  zero := gfZero l
  one := gfOne l
  add := gfAdd
  sub := gfAdd
  mul := gfMul l
  neg := id
  inv := gfInv l
  eqb := gfEq
  norm := gfFit l
def gfValid (l : ℕ) (a : List Bool) : Prop := a.length = d l
theorem gfOps_closed (l : ℕ) : (gfOps l).Closed (gfValid l) where
  zero := length_gfZero l
  one := length_gfOne l
  add _ _ ha hb := length_gfAdd ha hb
  sub _ _ ha hb := length_gfAdd ha hb
  mul _ b ha _ := length_gfMul ha b
  neg _ ha := ha
  inv _ ha := length_gfInv ha
  norm a := length_gfFit l a
  norm_id _ ha := gfFit_of_length ha
def gfFam : UFam where
  Par := ℕ
  R := List Bool
  encPar := Turing.MultiTapeTM.encNat
  encR := eB
  w := wG
  w_pos := one_le_wG
  r0 := []
  ops := gfOps
  valid := gfValid
  closed := gfOps_closed
  len_valid l r h := by
    show (eB r).length ≤ wG l
    rw [length_eB]; unfold gfValid at h; unfold wG; omega
  zero_pl := gfZero_pl
  one_pl := gfOne_pl
  add_pl := (PL.ls LS.gfAdd (PL.snd' PL.id)).congr fun _ => rfl
  sub_pl := (PL.ls LS.gfAdd (PL.snd' PL.id)).congr fun _ => rfl
  mul_pl := gfMul_pl
  neg_pl := (PL.snd' PL.id).congr fun _ => rfl
  inv_pl := gfInv_pl
  norm_pl := gfFit_pl
  eqb_pl := (PL.ls LS.gfEq (PL.snd' PL.id)).congr fun _ => rfl
@[simp] theorem gfFam_ops (l : ℕ) : gfFam.ops l = gfOps l := rfl
theorem gfHom (l : ℕ) : (fieldOps (GFB l)).Hom (gfOps l) Subtype.val where
  zero := rfl
  one := rfl
  add _ _ := rfl
  sub _ _ := rfl
  mul _ _ := rfl
  neg _ := rfl
  inv _ := rfl
  eqb a b := (GFB.decide_eq a b).symm
  norm a := (gfFit_of_length a.2).symm
theorem gf_val_mk (l : ℕ) (r : List Bool) : (GFB.mkB l r).1 = (gfOps l).norm r := rfl
end HypRecov.IMPL

end
section
namespace HypRecov.IMPL.SYN
open HypRecov.MEAS HypRecov.IMPL
def chooseStep (m c i : ℕ) : ℕ := c * (m - i) / (i + 1)
def chooseF (m t : ℕ) : ℕ := (List.range t).foldl (chooseStep m) 1
theorem chooseStep_choose (m i : ℕ) : chooseStep m (m.choose i) i = m.choose (i + 1) := by
  unfold chooseStep
  exact Nat.div_eq_of_eq_mul_left (by omega) (Nat.choose_succ_right_eq m i).symm
theorem chooseF_eq (m t : ℕ) : chooseF m t = m.choose t := by
  induction t with
  | zero => simp [chooseF]
  | succ t ih =>
    unfold chooseF at ih ⊢
    rw [List.range_succ, List.foldl_append, ih, List.foldl_cons, List.foldl_nil, chooseStep_choose]
def v2Step (s : ℕ × ℕ) : ℕ × ℕ := if s.1 ≠ 0 ∧ s.1 % 2 = 0 then (s.1 / 2, s.2 + 1) else s
def v2F (m : ℕ) : ℕ × ℕ := m.bits.foldl (fun s _ => v2Step s) (m, 0)
theorem foldl_const_iterate {σ β : Type} (g : σ → σ) (l : List β) (s : σ) :
    l.foldl (fun s _ => g s) s = g^[l.length] s := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih => rw [List.foldl_cons, ih, List.length_cons, Function.iterate_succ_apply]
theorem v2Step_iter {u : ℕ} (hu : u % 2 = 1) :
    ∀ (n j c : ℕ), j ≤ n → v2Step^[n] (2 ^ j * u, c) = (u, c + j) := by
  intro n
  induction n with
  | zero => intro j c hj; obtain rfl : j = 0 := by omega
            simp
  | succ n ih =>
    intro j c hj
    rw [Function.iterate_succ_apply]
    rcases j with _ | j
    · have : v2Step (2 ^ 0 * u, c) = (2 ^ 0 * u, c) := by
        unfold v2Step; rw [if_neg]; simp only [pow_zero, one_mul]; omega
      rw [this, ih 0 c (Nat.zero_le _)]
    · have : v2Step (2 ^ (j + 1) * u, c) = (2 ^ j * u, c + 1) := by
        unfold v2Step
        rw [if_pos]
        · congr 1
          rw [pow_succ]; rw [show 2 ^ j * 2 * u = 2 * (2 ^ j * u) by ring]; omega
        · constructor
          · have : 0 < u := by omega
            positivity
          · rw [pow_succ, show 2 ^ j * 2 * u = 2 * (2 ^ j * u) by ring]; omega
      rw [this, ih j (c + 1) (by omega)]
      congr 1; omega
theorem v2_lt_bits (m : ℕ) (hm : m ≠ 0) : v2 m < m.bits.length := by
  obtain ⟨h1, h2⟩ := v2_spec m hm
  have hu : 1 ≤ oddPart m := by omega
  have hlt : m < 2 ^ m.bits.length := by
    rw [Nat.size_eq_bits_len]; exact Nat.lt_size_self m
  have : 2 ^ v2 m ≤ m := by
    calc 2 ^ v2 m = 2 ^ v2 m * 1 := by ring
      _ ≤ 2 ^ v2 m * oddPart m := Nat.mul_le_mul_left _ hu
      _ = m := h1.symm
  exact (Nat.pow_lt_pow_iff_right (by norm_num)).1 (lt_of_le_of_lt this hlt)
theorem v2F_eq (m : ℕ) : v2F m = (oddPart m, v2 m) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rfl
  obtain ⟨h1, h2⟩ := v2_spec m hm.ne'
  unfold v2F
  rw [foldl_const_iterate]
  have := v2Step_iter h2 m.bits.length (v2 m) 0 (v2_lt_bits m hm.ne').le
  rw [← h1, zero_add] at this
  exact this
def aSN (r q s : ℕ) : ℕ := (v2F (chooseF (r - s) (q - s))).2
def uSN (r q s : ℕ) : ℕ := (v2F (chooseF (r - s) (q - s))).1
theorem aSN_eq (r q s : ℕ) : aSN r q s = aS r q s := by
  rw [aSN, v2F_eq, chooseF_eq]; rfl
theorem uSN_eq (r q s : ℕ) : uSN r q s = uS r q s := by
  rw [uSN, v2F_eq, chooseF_eq]; rfl
def liftAN (r q : ℕ) : ℕ := (List.range (q + 1)).foldl (fun m s => max m (aSN r q s)) 0
theorem foldl_max_eq (g : ℕ → ℕ) (l : List ℕ) (c : ℕ) :
    l.foldl (fun m s => max m (g s)) c = max c (l.foldr (fun s m => max (g s) m) 0) := by
  induction l generalizing c with
  | nil => simp
  | cons a l ih => rw [List.foldl_cons, ih, List.foldr_cons]; omega
theorem liftAN_eq (r q : ℕ) : liftAN r q = liftA r q := by
  unfold liftAN liftA
  rw [foldl_max_eq]
  simp only [aSN_eq, Nat.zero_max]
theorem aS_le_log (r q s : ℕ) : aS r q s ≤ Nat.log 2 r := by
  unfold aS
  by_cases h : q - s ≤ r - s
  · exact (v2_choose_le_log _ _ h).trans (Nat.log_mono_right (by omega))
  · rw [Nat.choose_eq_zero_of_lt (by omega)]; exact Nat.zero_le _
theorem liftA_le_log' (r q : ℕ) : liftA r q ≤ Nat.log 2 r :=
  foldr_max_le _ _ _ fun s _ => aS_le_log r q s
theorem two_pow_liftA_le (r q : ℕ) : 2 ^ liftA r q ≤ r + 1 := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have := liftA_le_log' 0 q; simp at this; simp [this]
  · exact ((Nat.pow_le_pow_right (by norm_num) (liftA_le_log' r q)).trans
      (Nat.pow_log_le_self 2 hr.ne')).trans (Nat.le_succ r)
def invN (a u : ℕ) : ℕ := if u = 0 then 0 else powMod u (2 ^ a - 1) (2 ^ (a + 1))
theorem invN_eq (a u : ℕ) (hu : u = 0 ∨ u % 2 = 1) :
    ((u : ZMod (2 ^ (a + 1)))⁻¹).val = invN a u := by
  unfold invN
  rcases hu with rfl | hu
  · simp [ZMod.inv_zero]
  rw [if_neg (by omega), powMod_eq, pm_of_pos (by positivity)]
  set M := 2 ^ (a + 1) with hM
  have hcop : Nat.Coprime u M := by
    rw [hM]; apply Nat.Coprime.pow_right; rw [Nat.coprime_two_right]; exact Nat.odd_iff.mpr hu
  have htot : Nat.totient M = 2 ^ a := by
    rw [hM, Nat.totient_prime_pow Nat.prime_two (by omega)]; simp
  have he : u ^ (2 ^ a - 1) * u = u ^ Nat.totient M := by
    rw [htot, ← pow_succ, Nat.sub_add_cancel (Nat.one_le_two_pow)]
  have h1 : ((u ^ (2 ^ a - 1) : ℕ) : ZMod M) * (u : ZMod M) = 1 := by
    rw [← Nat.cast_mul, he, (ZMod.natCast_eq_natCast_iff _ _ _).2 (Nat.ModEq.pow_totient hcop),
      Nat.cast_one]
  have hinv := ZMod.coe_mul_inv_eq_one u hcop
  have : (u : ZMod M)⁻¹ = ((u ^ (2 ^ a - 1) : ℕ) : ZMod M) := by
    calc (u : ZMod M)⁻¹ = (((u ^ (2 ^ a - 1) : ℕ) : ZMod M) * (u : ZMod M)) * (u : ZMod M)⁻¹ := by
          rw [h1, one_mul]
      _ = ((u ^ (2 ^ a - 1) : ℕ) : ZMod M) * ((u : ZMod M) * (u : ZMod M)⁻¹) := by ring
      _ = _ := by rw [hinv, mul_one]
  rw [this, ZMod.val_natCast]
theorem uS_cases (r q s : ℕ) : uS r q s = 0 ∨ uS r q s % 2 = 1 := by
  unfold uS
  rcases Nat.eq_zero_or_pos ((r - s).choose (q - s)) with h | h
  · left; rw [h]; rfl
  · right; exact (v2_spec _ h.ne').2
def wN (r q s : ℕ) : ℕ :=
  (2 ^ (liftAN r q - aSN r q s) * invN (liftAN r q) (uSN r q s)) % 2 ^ (liftAN r q + 1)
theorem wS_val (r q s : ℕ) : (wS r q s).val = wN r q s := by
  unfold wS wN
  rw [liftAN_eq, aSN_eq, uSN_eq, ZMod.val_mul, ← invN_eq _ _ (uS_cases r q s)]
  have : ((2 : ZMod (2 ^ (liftA r q + 1))) ^ (liftA r q - aS r q s)).val =
      2 ^ (liftA r q - aS r q s) % 2 ^ (liftA r q + 1) := by
    rw [← ZMod.val_natCast, Nat.cast_pow, Nat.cast_ofNat]
  rw [this, Nat.mod_mul_mod]
theorem wN_lt (r q s : ℕ) : wN r q s < 2 ^ (liftAN r q + 1) := Nat.mod_lt _ (by positivity)
def xorL {α : Type} (bit : List α → Bool) (B : List α) : Bool :=
  (B.sublists').foldl (fun b C => xor b (bit C)) false
def liftTerm {α : Type} (r q : ℕ) (bit : List α → Bool) (B : List α) : ℕ :=
  wN r q B.length * (if xorL bit B then 1 else 0)
def liftValN {α : Type} (r q : ℕ) (bit : List α → Bool) (A : List α) : ℕ :=
  ((A.sublists').map (liftTerm r q bit)).sum % 2 ^ (liftAN r q + 1)
theorem list_sum_apply {ι' M : Type*} [AddCommMonoid M] (l : List (ι' → M)) (t : ι') :
    l.sum t = (l.map fun g => g t).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]
theorem zmod2_bit_sum (l : List Bool) (c : Bool) :
    (if c then (1 : ZMod 2) else 0) + (l.map fun b => if b then (1 : ZMod 2) else 0).sum =
      if l.foldl xor c then 1 else 0 := by
  induction l generalizing c with
  | nil => cases c <;> simp
  | cons b l ih =>
    rw [List.map_cons, List.sum_cons, List.foldl_cons, ← ih (xor c b), ← add_assoc]
    congr 1
    cases c <;> cases b <;> decide
theorem zmod2_eq_bit (x : ZMod 2) : x = if decide (x ≠ 0) then 1 else 0 := by
  fin_cases x <;> rfl
section Lift
variable {α : Type} [DecidableEq α]
theorem iota_mobL {F : Type*} [AddCommGroup F] {ℓ : ℕ} (ι : F →+ (Fin ℓ → ZMod 2))
    (f : List α → F) (B : List α) (t : Fin ℓ) :
    ι (mobL f B) t = if xorL (fun C => decide (ι (f C) t ≠ 0)) B then 1 else 0 := by
  have key : ∀ C : List α, ι (((-1 : ℤ) ^ (B.length - C.length)) • f C) t =
      (fun b : Bool => if b then (1 : ZMod 2) else 0) (decide (ι (f C) t ≠ 0)) := by
    intro C
    simp only [map_zsmul, Pi.smul_apply, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
    rw [show (-1 : ZMod 2) = 1 by decide, one_pow, one_mul]
    exact zmod2_eq_bit _
  have e1 : ι (mobL f B) t =
      ((B.sublists').map fun C => ι (((-1 : ℤ) ^ (B.length - C.length)) • f C) t).sum := by
    unfold mobL; rw [map_list_sum, list_sum_apply, List.map_map, List.map_map]; rfl
  rw [e1, List.map_congr_left (fun C _ => key C)]
  have := zmod2_bit_sum ((B.sublists').map fun C => decide (ι (f C) t ≠ 0)) false
  rw [List.foldl_map, List.map_map] at this
  unfold xorL
  simpa [Function.comp_def] using this
theorem gLiftL_val {F : Type*} [AddCommGroup F] {ℓ : ℕ} (r q : ℕ) (ι : F →+ (Fin ℓ → ZMod 2))
    (f : List α → F) (A : List α) (t : Fin ℓ) :
    (gLiftL r q ι f A t).val = liftValN r q (fun C => decide (ι (f C) t ≠ 0)) A := by
  unfold gLiftL liftValN
  rw [list_sum_apply, List.map_map]
  have hterm : ∀ B : List α, ((fun g : Fin ℓ → ZMod (2 ^ (liftA r q + 1)) => g t) ∘
      fun B => fun t => wS r q B.length * lft (liftA r q) (ι (mobL f B) t)) B =
      ((liftTerm r q (fun C => decide (ι (f C) t ≠ 0)) B : ℕ) : ZMod (2 ^ (liftA r q + 1))) := by
    intro B
    simp only [Function.comp_apply, liftTerm, Nat.cast_mul]
    rw [iota_mobL, ← wS_val, ZMod.natCast_zmod_val]
    congr 1
    have h1 : (1 : ZMod 2).val = 1 := rfl
    split_ifs
    · rw [lft, h1, Nat.cast_one]
    · rw [lft, ZMod.val_zero, Nat.cast_zero]
  rw [List.map_congr_left (fun B _ => hterm B), liftAN_eq, ← ZMod.val_natCast,
    Nat.cast_list_sum, List.map_map]
  rfl
end Lift
theorem liftValN_map {α β : Type} (r q : ℕ) (g : α → β) (bit : List β → Bool) (l : List α) :
    liftValN r q bit (l.map g) = liftValN r q (fun C => bit (C.map g)) l := by
  unfold liftValN liftTerm xorL
  rw [List.sublists'_map, List.map_map]
  congr 2
  refine List.map_congr_left fun B _ => ?_
  simp only [Function.comp_apply, List.length_map, List.sublists'_map, List.foldl_map]
def sgnN (p k x : ℕ) : ℕ := if k % 2 = 0 then x % pm p else (pm p - x % pm p) % pm p
def mobN {α : Type} (p : ℕ) (fv : List α → ℕ) (B : List α) : ℕ :=
  ((B.sublists').map fun C => sgnN p (B.length - C.length) (fv C)).sum % pm p
def cinvN (p r q s : ℕ) : ℕ := (zOps p).inv (chooseF (r - s) (q - s))
def oddTerm {α : Type} (p r q : ℕ) (fv : List α → ℕ) (B : List α) : ℕ :=
  mobN p fv B * cinvN p r q B.length
def oddValN {α : Type} (p r q : ℕ) (fv : List α → ℕ) (A : List α) : ℕ :=
  ((A.sublists').map (oddTerm p r q fv)).sum % p
section Odd
variable {α : Type} [DecidableEq α] (p : ℕ) [hp : Fact p.Prime]
omit [DecidableEq α] in
theorem sgnN_cast (k : ℕ) (x : ZMod p) :
    ((sgnN p k x.val : ℕ) : ZMod p) = ((-1 : ℤ) ^ k) • x := by
  unfold sgnN
  rw [pm_prime]
  have hx : x.val % p = x.val := val_mod p x
  rw [hx]
  split_ifs with hk
  · rw [ZMod.natCast_zmod_val, (Nat.even_iff.2 hk).neg_one_pow, one_smul]
  · rw [(Nat.odd_iff.2 (by omega)).neg_one_pow, neg_one_smul, ZMod.natCast_mod,
      Nat.cast_sub (ZMod.val_lt x).le, ZMod.natCast_self, ZMod.natCast_zmod_val, zero_sub]
omit [DecidableEq α] in
theorem mobN_cast (f : List α → ZMod p) (B : List α) :
    ((mobN p (fun C => (f C).val) B : ℕ) : ZMod p) = mobL f B := by
  unfold mobN mobL
  rw [pm_prime, ZMod.natCast_mod, Nat.cast_list_sum, List.map_map]
  congr 1
  exact List.map_congr_left fun C _ => sgnN_cast p _ _
theorem cinvN_cast (r q s : ℕ) :
    ((cinvN p r q s : ℕ) : ZMod p) = ((((r - s).choose (q - s) : ℕ) : ZMod p))⁻¹ := by
  set c := (r - s).choose (q - s)
  have h1 : (zOps p).inv c = (zOps p).inv ((c : ZMod p).val) := by
    rw [ZMod.val_natCast]
    show (if c % pm p = 0 then 0 else powMod (c % pm p) (p - 2) p) =
      (if c % p % pm p = 0 then 0 else powMod (c % p % pm p) (p - 2) p)
    rw [pm_prime, Nat.mod_mod]
  rw [cinvN, chooseF_eq, h1, ← (zHom p).inv, ZMod.natCast_zmod_val]
  rfl
omit [DecidableEq α] in
theorem gOddL_val (r q : ℕ) (f : List α → ZMod p) (A : List α) :
    (gOddL r q f A).val = oddValN p r q (fun C => (f C).val) A := by
  unfold gOddL oddValN
  have hterm : ∀ B : List α, mobL f B / ((((r - B.length).choose (q - B.length)) : ℕ) : ZMod p) =
      ((oddTerm p r q (fun C => (f C).val) B : ℕ) : ZMod p) := by
    intro B
    rw [oddTerm, Nat.cast_mul, mobN_cast, cinvN_cast, div_eq_mul_inv]
  rw [List.map_congr_left (fun B _ => hterm B), ← ZMod.val_natCast, Nat.cast_list_sum,
    List.map_map]
  rfl
end Odd
end HypRecov.IMPL.SYN

end
section
set_option linter.dupNamespace false
set_option linter.unusedSectionVars false
namespace HypRecov.IMPL
open Turing.MultiTapeTM HypRecov.LS UFam
variable {U : UFam} {γ : Type} {sz : γ → ℕ} {encIn : γ ↪ List Bool} {par : γ → U.Par}
section Facts
variable {R : Type} (O : FOps R)
theorem rAddStep_fold (l q acc : List R) :
    (l.foldl (rAddStep O) (q, acc)).1 = q.drop l.length ∧
      (l.foldl (rAddStep O) (q, acc)).2.length = acc.length + l.length := by
  induction l generalizing q acc with
  | nil => simp
  | cons a l ih =>
    rw [List.foldl_cons, rAddStep]
    obtain ⟨h1, h2⟩ := ih q.tail (acc ++ [O.add a (q.headD O.zero)])
    refine ⟨by rw [h1, List.length_cons, List.drop_tail, Nat.add_comm], ?_⟩
    rw [h2]; simp; omega
theorem length_rAdd (p q : List R) : (rAdd O p q).length = max p.length q.length := by
  unfold rAdd rAdd'
  obtain ⟨h1, h2⟩ := rAddStep_fold O (p.map O.norm) (q.map O.norm) []
  simp only [List.length_append, h1, h2, List.length_drop, List.length_map, List.length_nil]
  omega
theorem length_rNeg (p : List R) : (rNeg O p).length = p.length := by simp [rNeg]
theorem length_rScale (c : R) (p : List R) : (rScale O c p).length = p.length := by simp [rScale]
theorem length_rSub (p q : List R) : (rSub O p q).length = max p.length q.length := by
  rw [rSub, length_rAdd, length_rNeg]
theorem rMul_fold_len (q : List R) (l acc : List R) :
    (l.foldl (rMulStep O q) acc).length ≤ max acc.length q.length + l.length := by
  induction l generalizing acc with
  | nil => simp
  | cons a l ih =>
    rw [List.foldl_cons]
    refine (ih _).trans ?_
    simp only [rMulStep, length_rAdd, length_rScale, List.length_cons]
    omega
theorem length_rMul_le (p q : List R) : (rMul O p q).length ≤ p.length + q.length := by
  have := rMul_fold_len O q ((p.map O.norm).reverse) []
  simp only [List.length_reverse, List.length_map, List.length_nil] at this
  unfold rMul; omega
theorem rTrim_fold_len (l acc : List R) : (l.foldl (rTrimStep O) acc).length ≤ acc.length + l.length := by
  induction l generalizing acc with
  | nil => simp
  | cons a l ih =>
    rw [List.foldl_cons]
    refine (ih _).trans ?_
    simp only [rTrimStep, List.length_cons]
    split_ifs <;> simp <;> omega
theorem length_rTrim_le (l : List R) : (rTrim O l).length ≤ l.length := by
  have := rTrim_fold_len O ((l.map O.norm).reverse) []
  simp only [List.length_reverse, List.length_map, List.length_nil] at this
  unfold rTrim; omega
end Facts
theorem le_of_mul_le {w n s : ℕ} (hw : 1 ≤ w) (h : w * (n + 1) ≤ s) : n + 1 ≤ s := by nlinarith
theorem lin3 {w n s : ℕ} (hw : 1 ≤ w) (h : w * (n + 1) ≤ s) : n * (2 * w + 1) ≤ 3 * s := by
  nlinarith
theorem negNorm_pl : PL (fun q : U.Par × U.R => U.w q.1)
    (fun q => (U.ops q.1).neg ((U.ops q.1).norm q.2)) (encPair U.encPar U.encR) U.encR :=
  negC pl_fst (normC pl_fst pl_snd fun _ => le_rfl) fun _ => le_rfl
theorem rNeg_pl {l : γ → List U.R} (hpar : PL sz par encIn U.encPar) (hl : PL sz l encIn U.eL)
    (hw : ∀ x, U.w (par x) * ((l x).length + 1) ≤ sz x) :
    PL sz (fun x => rNeg (U.ops (par x)) (l x)) encIn U.eL :=
  mapC (g := fun p a => (U.ops p).neg ((U.ops p).norm a)) negNorm_pl
    (fun p a => (U.closed p).neg _ (U.valid_norm p a)) hpar hl hw
theorem rScale_pl {c : γ → U.R} {l : γ → List U.R} (hpar : PL sz par encIn U.encPar)
    (hc : PL sz c encIn U.encR) (hl : PL sz l encIn U.eL)
    (hw : ∀ x, U.w (par x) * ((l x).length + 1) ≤ sz x) :
    PL sz (fun x => rScale (U.ops (par x)) (c x) (l x)) encIn U.eL := by
  have hf : PL (fun q : (U.Par × U.R) × U.R => U.w q.1.1)
      (fun q => (U.ops q.1.1).mul ((U.ops q.1.1).norm q.1.2) ((U.ops q.1.1).norm q.2))
      (encPair (encPair U.encPar U.encR) U.encR) U.encR := by
    have hp : PL (fun q : (U.Par × U.R) × U.R => U.w q.1.1) (fun q => q.1.1) (encPair (encPair U.encPar U.encR) U.encR) U.encPar :=
      PL.fst' pl_fst
    exact mulC hp (normC hp (PL.snd' pl_fst) fun _ => le_rfl) (normC hp pl_snd fun _ => le_rfl)
      fun _ => le_rfl
  refine PL.mapWith (f := fun q : (U.Par × U.R) × U.R =>
      (U.ops q.1.1).mul ((U.ops q.1.1).norm q.1.2) ((U.ops q.1.1).norm q.2)) hf (hpar.prod hc) hl
    ⟨1, fun x a _ => by have := hw x; dsimp only; nlinarith⟩ ⟨3, fun x => ?_⟩
  have h1 := encL_le (p := par x) (l := rScale (U.ops (par x)) (c x) (l x))
    (fun e he => by
      obtain ⟨a, -, rfl⟩ := List.mem_map.1 he
      exact (U.closed _).mul _ _ (U.valid_norm _ _) (U.valid_norm _ _))
  rw [length_rScale] at h1
  have h2 := hw x
  have h3 := U.w_pos (par x)
  show (U.eL (rScale (U.ops (par x)) (c x) (l x))).length ≤ _
  nlinarith
theorem rAdd_pl {p q : γ → List U.R} (hpar : PL sz par encIn U.encPar) (hp : PL sz p encIn U.eL)
    (hq : PL sz q encIn U.eL)
    (hw : ∀ x, U.w (par x) * ((p x).length + (q x).length + 1) ≤ sz x) :
    PL sz (fun x => rAdd (U.ops (par x)) (p x) (q x)) encIn U.eL := by
  have hwp : ∀ x, U.w (par x) * ((p x).length + 1) ≤ sz x := fun x =>
    (Nat.mul_le_mul_left _ (by omega)).trans (hw x)
  have hwq : ∀ x, U.w (par x) * ((q x).length + 1) ≤ sz x := fun x =>
    (Nat.mul_le_mul_left _ (by omega)).trans (hw x)
  have hP := mapNormC hpar hp hwp
  have hQ := mapNormC hpar hq hwq
  have hstep : PL (fun y : (U.Par × (List U.R × List U.R)) × U.R => U.w y.1.1)
      (fun y => rAddStep (U.ops y.1.1) y.1.2 y.2)
      (encPair (encPair U.encPar (encPair U.eL U.eL)) U.encR) (encPair U.eL U.eL) := by
    have hpp : PL (fun y : (U.Par × (List U.R × List U.R)) × U.R => U.w y.1.1) (fun y => y.1.1) (encPair (encPair U.encPar (encPair U.eL U.eL)) U.encR)
      U.encPar := PL.fst' pl_fst
    have hqr : PL (fun y : (U.Par × (List U.R × List U.R)) × U.R => U.w y.1.1) (fun y => y.1.2.1)
      (encPair (encPair U.encPar (encPair U.eL U.eL)) U.encR) U.eL := PL.fst' (PL.snd' pl_fst)
    have hacc : PL (fun y : (U.Par × (List U.R × List U.R)) × U.R => U.w y.1.1)
      (fun y => y.1.2.2) (encPair (encPair U.encPar (encPair U.eL U.eL)) U.encR) U.eL := PL.snd' (PL.snd' pl_fst)
    have hhd := PL.ite (PL.ls LS.isEmpty hqr) (zeroC hpp fun _ => le_rfl)
      (PL.ls (LS.headD U.r0) hqr)
    have hnew := PL.ls₂ LS.snoc hacc (addC hpp pl_snd hhd fun _ => le_rfl)
    refine ((PL.ls LS.tail hqr).prod hnew).congr fun y => ?_
    simp only [rAddStep]
    congr 3
    cases y.1.2.1 <;> rfl
  have hfold := PL.foldlWith (encA := U.encR) (encL := U.eL) (encB := encPair U.eL U.eL)
    (par := par) (list := fun x => (p x).map (U.ops (par x)).norm)
    (init := fun x => ((q x).map (U.ops (par x)).norm, []))
    (step := fun pp => rAddStep (U.ops pp)) hpar hP (hQ.prod (PL.const [])) hstep
    ⟨9, fun x i _ => by
      set P := (p x).map (U.ops (par x)).norm
      set Q := (q x).map (U.ops (par x)).norm
      have hinv := foldl_take_inv (fun s : List U.R × List U.R =>
          (∀ e ∈ s.1, U.valid (par x) e) ∧ (∀ e ∈ s.2, U.valid (par x) e))
        (rAddStep (U.ops (par x))) P (Q, []) ⟨valid_map_norm _ _, by simp⟩ (fun s a ha hs => by
          refine ⟨fun e he => hs.1 e (List.mem_of_mem_tail he), fun e he => ?_⟩
          simp only [rAddStep, List.mem_append, List.mem_singleton] at he
          rcases he with he | rfl
          · exact hs.2 e he
          · have ha' : U.valid (par x) a := by
              obtain ⟨b, -, rfl⟩ := List.mem_map.1 ha; exact U.valid_norm _ _
            refine (U.closed _).add _ _ ha' ?_
            cases hs1 : s.1 with
            | nil => exact (U.closed _).zero
            | cons b t => exact hs.1 b (by rw [hs1]; exact List.mem_cons_self ..)) i
      obtain ⟨h1, h2⟩ := rAddStep_fold (U.ops (par x)) (P.take i) Q []
      have e1 := encL_le hinv.1
      have e2 := encL_le hinv.2
      rw [length_encPair]
      have hs1 : (List.foldl (rAddStep (U.ops (par x))) (Q, []) (List.take i P)).1.length ≤
          (q x).length := by rw [h1]; simp [Q]
      have hs2 : (List.foldl (rAddStep (U.ops (par x))) (Q, []) (List.take i P)).2.length ≤
          (p x).length := by rw [h2]; simp [P]
      have hw1 := U.w_pos (par x)
      have e1' := e1.trans (Nat.mul_le_mul_right (2 * U.w (par x) + 1) hs1)
      have e2' := e2.trans (Nat.mul_le_mul_right (2 * U.w (par x) + 1) hs2)
      have l1 := lin3 hw1 (hwq x)
      have l2 := lin3 hw1 (hwp x)
      omega⟩
    ⟨1, fun x i _ => by have := hw x; have := U.w_pos (par x); dsimp only; nlinarith⟩
  exact (PL.ls₂ LS.append (PL.snd' hfold) (PL.fst' hfold)).congr fun x => rfl
theorem rSub_pl {p q : γ → List U.R} (hpar : PL sz par encIn U.encPar) (hp : PL sz p encIn U.eL)
    (hq : PL sz q encIn U.eL)
    (hw : ∀ x, U.w (par x) * ((p x).length + (q x).length + 1) ≤ sz x) :
    PL sz (fun x => rSub (U.ops (par x)) (p x) (q x)) encIn U.eL :=
  rAdd_pl hpar hp (rNeg_pl hpar hq fun x => (Nat.mul_le_mul_left _ (by omega)).trans (hw x))
    fun x => by rw [length_rNeg]; exact hw x
theorem rEval_pl {l : γ → List U.R} {a : γ → U.R} (hpar : PL sz par encIn U.encPar)
    (hl : PL sz l encIn U.eL) (ha : PL sz a encIn U.encR)
    (hw : ∀ x, U.w (par x) * ((l x).length + 1) ≤ sz x) :
    PL sz (fun x => rEval (U.ops (par x)) (l x) (a x)) encIn U.encR := by
  have hP := PL.ls LS.reverse (mapNormC hpar hl hw)
  have hstep : PL (fun y : ((U.Par × U.R) × U.R) × U.R => U.w y.1.1.1)
      (fun y => (U.ops y.1.1.1).add y.2 ((U.ops y.1.1.1).mul ((U.ops y.1.1.1).norm y.1.1.2) y.1.2))
      (encPair (encPair (encPair U.encPar U.encR) U.encR) U.encR) U.encR := by
    have hpp : PL (fun y : ((U.Par × U.R) × U.R) × U.R => U.w y.1.1.1) (fun y => y.1.1.1) (encPair (encPair (encPair U.encPar U.encR) U.encR) U.encR)
      U.encPar := PL.fst' (PL.fst' pl_fst)
    exact addC hpp pl_snd (mulC hpp (normC hpp (PL.snd' (PL.fst' pl_fst)) fun _ => le_rfl)
      (PL.snd' pl_fst) fun _ => le_rfl) fun _ => le_rfl
  have hw1 : ∀ x, U.w (par x) ≤ sz x := fun x => by have := hw x; nlinarith
  have hfold := PL.foldlWith (encA := U.encR) (encL := U.eL) (encB := U.encR)
    (par := fun x => (par x, a x)) (list := fun x => ((l x).map (U.ops (par x)).norm).reverse)
    (init := fun x => (U.ops (par x)).zero)
    (step := fun pp acc b => (U.ops pp.1).add b ((U.ops pp.1).mul ((U.ops pp.1).norm pp.2) acc))
    (hpar.prod ha) hP (zeroC hpar hw1) hstep
    ⟨1, fun x i _ => by
      dsimp only
      have hv := foldl_take_inv (U.valid (par x))
        (fun acc b => (U.ops (par x)).add b ((U.ops (par x)).mul ((U.ops (par x)).norm (a x)) acc))
        ((l x).map (U.ops (par x)).norm).reverse _
        (U.closed _).zero (fun s b hb hs => by
          rw [List.mem_reverse] at hb
          obtain ⟨c, -, rfl⟩ := List.mem_map.1 hb
          exact (U.closed _).add _ _ (U.valid_norm _ _)
            ((U.closed _).mul _ _ (U.valid_norm _ _) hs)) i
      have := U.len_valid _ _ hv
      have := hw1 x
      omega⟩
    ⟨1, fun x i _ => by have := hw1 x; dsimp only; nlinarith⟩
  exact hfold.congr fun x => rfl
theorem rMul_pl {p q : γ → List U.R} (hpar : PL sz par encIn U.encPar) (hp : PL sz p encIn U.eL)
    (hq : PL sz q encIn U.eL)
    (hw : ∀ x, U.w (par x) * ((p x).length + (q x).length + 1) ≤ sz x) :
    PL sz (fun x => rMul (U.ops (par x)) (p x) (q x)) encIn U.eL := by
  have hwp : ∀ x, U.w (par x) * ((p x).length + 1) ≤ sz x := fun x =>
    (Nat.mul_le_mul_left _ (by omega)).trans (hw x)
  have hP := PL.ls LS.reverse (mapNormC hpar hp hwp)
  have hstep : PL (fun y : ((U.Par × List U.R) × List U.R) × U.R =>
        U.w y.1.1.1 * (y.1.1.2.length + y.1.2.length + 2))
      (fun y => rMulStep (U.ops y.1.1.1) y.1.1.2 y.1.2 y.2)
      (encPair (encPair (encPair U.encPar U.eL) U.eL) U.encR) U.eL := by
    have hpp : PL (fun y : ((U.Par × List U.R) × List U.R) × U.R =>
        U.w y.1.1.1 * (y.1.1.2.length + y.1.2.length + 2)) (fun y => y.1.1.1) (encPair (encPair (encPair U.encPar U.eL) U.eL) U.encR) U.encPar :=
      PL.fst' (PL.fst' pl_fst)
    have hq' : PL (fun y : ((U.Par × List U.R) × List U.R) × U.R =>
        U.w y.1.1.1 * (y.1.1.2.length + y.1.2.length + 2)) (fun y => y.1.1.2) (encPair (encPair (encPair U.encPar U.eL) U.eL) U.encR) U.eL :=
      PL.snd' (PL.fst' pl_fst)
    have hacc : PL (fun y : ((U.Par × List U.R) × List U.R) × U.R =>
        U.w y.1.1.1 * (y.1.1.2.length + y.1.2.length + 2)) (fun y => y.1.2) (encPair (encPair (encPair U.encPar U.eL) U.eL) U.encR) U.eL :=
      PL.snd' pl_fst
    have hsc := rScale_pl hpp pl_snd hq' fun y => Nat.mul_le_mul_left _ (by omega)
    have hz := PL.ls₂ LS.cons (zeroC hpp fun y => by have := U.w_pos y.1.1.1; nlinarith) hacc
    exact (rAdd_pl hpp hsc hz fun y => by
      dsimp only
      rw [length_rScale, List.length_cons]; exact Nat.mul_le_mul_left _ (by omega)).congr
      fun y => rfl
  have hfold := PL.foldlWith (encA := U.encR) (encL := U.eL) (encB := U.eL)
    (par := fun x => (par x, q x)) (list := fun x => ((p x).map (U.ops (par x)).norm).reverse)
    (init := fun _ => []) (step := fun pq => rMulStep (U.ops pq.1) pq.2)
    (hpar.prod hq) hP (PL.const []) hstep
    ⟨3, fun x i _ => by
      dsimp only
      have hv := foldl_take_inv (fun s : List U.R => ∀ e ∈ s, U.valid (par x) e)
        (rMulStep (U.ops (par x)) (q x)) (((p x).map (U.ops (par x)).norm).reverse) []
        (by simp) (fun s b _ _ => rAdd_valid (U.closed _) _ _) i
      have hlen := rMul_fold_len (U.ops (par x)) (q x)
        ((((p x).map (U.ops (par x)).norm).reverse).take i) []
      have e := encL_le hv
      simp at hlen
      have h4 : (List.foldl (rMulStep (U.ops (par x)) (q x)) []
          ((((p x).map (U.ops (par x)).norm).reverse).take i)).length ≤
          (p x).length + (q x).length := by omega
      have l3 := lin3 (U.w_pos (par x)) (hw x)
      calc _ ≤ _ := e
        _ ≤ ((p x).length + (q x).length) * (2 * U.w (par x) + 1) := Nat.mul_le_mul_right _ h4
        _ ≤ 3 * (sz x + (encIn x).length + 1) := by omega⟩
    ⟨3, fun x i _ => by
      dsimp only
      have hlen := rMul_fold_len (U.ops (par x)) (q x)
        ((((p x).map (U.ops (par x)).norm).reverse).take i) []
      simp at hlen
      have h4 : (List.foldl (rMulStep (U.ops (par x)) (q x)) []
          ((((p x).map (U.ops (par x)).norm).reverse).take i)).length ≤
          (p x).length + (q x).length := by omega
      have hw' := hw x
      calc U.w (par x) * ((q x).length + _ + 2)
          ≤ U.w (par x) * ((q x).length + ((p x).length + (q x).length) + 2) :=
            Nat.mul_le_mul_left _ (by omega)
        _ ≤ 3 * (sz x + (encIn x).length + 1) := by nlinarith⟩
  exact hfold.congr fun x => rfl
theorem rTrim_pl {l : γ → List U.R} (hpar : PL sz par encIn U.encPar) (hl : PL sz l encIn U.eL)
    (hw : ∀ x, U.w (par x) * ((l x).length + 1) ≤ sz x) :
    PL sz (fun x => rTrim (U.ops (par x)) (l x)) encIn U.eL := by
  have hP := PL.ls LS.reverse (mapNormC hpar hl hw)
  have hstep : PL (fun y : (U.Par × List U.R) × U.R => U.w y.1.1)
      (fun y => rTrimStep (U.ops y.1.1) y.1.2 y.2)
      (encPair (encPair U.encPar U.eL) U.encR) U.eL := by
    have hpp : PL (fun y : (U.Par × List U.R) × U.R => U.w y.1.1) (fun y => y.1.1) (encPair (encPair U.encPar U.eL) U.encR) U.encPar :=
      PL.fst' pl_fst
    have hacc : PL (fun y : (U.Par × List U.R) × U.R => U.w y.1.1) (fun y => y.1.2) (encPair (encPair U.encPar U.eL) U.encR) U.eL :=
      PL.snd' pl_fst
    have hc := PL.ls₂ LS.and (PL.ls LS.isEmpty hacc)
      (eqbC hpp pl_snd (zeroC hpp fun _ => le_rfl) fun _ => le_rfl)
    exact (PL.ite hc (PL.const []) (PL.ls₂ LS.cons pl_snd hacc)).congr fun y => rfl
  have hfold := PL.foldlWith (encA := U.encR) (encL := U.eL) (encB := U.eL)
    (par := par) (list := fun x => ((l x).map (U.ops (par x)).norm).reverse)
    (init := fun _ => []) (step := fun pp => rTrimStep (U.ops pp))
    hpar hP (PL.const []) hstep
    ⟨3, fun x i _ => by
      try dsimp only
      have hv := foldl_take_inv (fun s : List U.R => ∀ e ∈ s, U.valid (par x) e)
        (rTrimStep (U.ops (par x))) (((l x).map (U.ops (par x)).norm).reverse) []
        (by simp) (fun s b hb hs => by
          intro e he
          simp only [rTrimStep] at he
          split_ifs at he
          · simp at he
          · rcases List.mem_cons.1 he with rfl | he
            · rw [List.mem_reverse] at hb
              obtain ⟨c, -, rfl⟩ := List.mem_map.1 hb; exact U.valid_norm _ _
            · exact hs e he) i
      have hlen := rTrim_fold_len (U.ops (par x)) ((((l x).map (U.ops (par x)).norm).reverse).take i) []
      have e := encL_le hv
      simp at hlen
      have h4 : (List.foldl (rTrimStep (U.ops (par x))) []
          ((((l x).map (U.ops (par x)).norm).reverse).take i)).length ≤ (l x).length := by omega
      have l3 := lin3 (U.w_pos (par x)) (hw x)
      calc _ ≤ _ := e
        _ ≤ (l x).length * (2 * U.w (par x) + 1) := Nat.mul_le_mul_right _ h4
        _ ≤ 3 * (sz x + (encIn x).length + 1) := by omega⟩
    ⟨1, fun x i _ => by have := hw x; have := U.w_pos (par x); dsimp only; nlinarith⟩
  exact hfold.congr fun x => rfl
theorem rDeg_pl {l : γ → List U.R} (hpar : PL sz par encIn U.encPar) (hl : PL sz l encIn U.eL)
    (hw : ∀ x, U.w (par x) * ((l x).length + 1) ≤ sz x) :
    PL sz (fun x => rDeg (U.ops (par x)) (l x)) encIn Turing.MultiTapeTM.encNat :=
  (PL.ls (LS.sub' LS.id (LS.const 1)) (PL.ls LS.lenN (rTrim_pl hpar hl hw))).congr fun x => rfl
end HypRecov.IMPL

end
section
set_option linter.dupNamespace false
set_option linter.unusedSectionVars false
namespace HypRecov.IMPL
open Turing.MultiTapeTM HypRecov.LS UFam
variable {U : UFam} {γ : Type} {sz : γ → ℕ} {encIn : γ ↪ List Bool} {par : γ → U.Par}
section Facts
variable {R : Type} (O : FOps R)
theorem getD_eq_ite {α : Type} (l : List α) (i : ℕ) (z d0 : α) :
    l.getD i z = if (l.drop i).isEmpty then z else (l.drop i).headD d0 := by
  rw [getD_eq_headD_drop]
  cases l.drop i <;> rfl
theorem rDivAux_fold (g : List R) (dd : ℕ) (li : R) (f q r : List R) (hr : r.length ≤ dd) :
    (f.foldl (rDivStep O g dd li) (q, r)).1.length = q.length + f.length ∧
      (f.foldl (rDivStep O g dd li) (q, r)).2.length ≤ dd := by
  induction f generalizing q r with
  | nil => simpa using hr
  | cons a f ih =>
    rw [List.foldl_cons]
    have hr' : (rDivStep O g dd li (q, r) a).2.length ≤ dd := by
      simp only [rDivStep, List.length_take]; omega
    have := ih (rDivStep O g dd li (q, r) a).1 (rDivStep O g dd li (q, r) a).2 hr'
    rw [Prod.mk.eta] at this
    refine ⟨?_, this.2⟩
    rw [this.1]
    simp [rDivStep]; omega
theorem rDivMod_loop (f g : List R) :
    ((f.map O.norm).reverse.foldl (rDivStep O (rTrim O g) ((rTrim O g).length - 1)
      (O.inv ((rTrim O g).getD ((rTrim O g).length - 1) O.zero))) ([], [])).1.length = f.length ∧
    ((f.map O.norm).reverse.foldl (rDivStep O (rTrim O g) ((rTrim O g).length - 1)
      (O.inv ((rTrim O g).getD ((rTrim O g).length - 1) O.zero))) ([], [])).2.length ≤
      (rTrim O g).length - 1 := by
  have := rDivAux_fold O (rTrim O g) ((rTrim O g).length - 1)
    (O.inv ((rTrim O g).getD ((rTrim O g).length - 1) O.zero)) ((f.map O.norm).reverse) [] []
    (by simp)
  simpa using this
theorem length_rMod_le (f g : List R) : (rMod O f g).length ≤ max f.length g.length := by
  unfold rMod rDivMod
  split_ifs
  · simp
  · have := (rDivMod_loop O f g).2
    have h2 := length_rTrim_le O g
    unfold rDivAux
    omega
theorem length_rMod_le' (f g : List R) (hg : ¬(rTrim O g).isEmpty) :
    (rMod O f g).length ≤ g.length := by
  unfold rMod rDivMod
  rw [if_neg hg]
  have := (rDivMod_loop O f g).2
  have h2 := length_rTrim_le O g
  unfold rDivAux
  omega
theorem length_rDiv_le (f g : List R) : (rDiv O f g).length ≤ f.length := by
  unfold rDiv rDivMod
  split_ifs
  · simp
  · have := (rDivMod_loop O f g).1
    unfold rDivAux
    omega
theorem length_rMonic_le (a : List R) : (rMonic O a).length ≤ a.length := by
  unfold rMonic
  split_ifs
  · simp
  · rw [length_rScale]; exact length_rTrim_le O a
theorem rGcd_fold_len (L : List R) (M : ℕ) (s : List R × List R) (h1 : s.1.length ≤ M)
    (h2 : s.2.length ≤ M) :
    (L.foldl (fun s _ => rGcdStep O s) s).1.length ≤ M ∧
      (L.foldl (fun s _ => rGcdStep O s) s).2.length ≤ M := by
  induction L generalizing s with
  | nil => exact ⟨h1, h2⟩
  | cons a L ih =>
    rw [List.foldl_cons]
    apply ih
    · unfold rGcdStep; split_ifs <;> simpa
    · unfold rGcdStep; split_ifs
      · exact h2
      · have := length_rMod_le O s.1 s.2; simp only; omega
theorem rDeriv_fold_len (l : List R) (s : R × List R) :
    (l.foldl (rDerivStep O) s).2.length = s.2.length + l.length := by
  induction l generalizing s with
  | nil => simp
  | cons a l ih => rw [List.foldl_cons, ih]; simp [rDerivStep]; omega
theorem rFromRoots_fold_len (l acc : List R) :
    (l.foldl (rFromRootsStep O) acc).length ≤ acc.length + 2 * l.length := by
  induction l generalizing acc with
  | nil => simp
  | cons a l ih =>
    rw [List.foldl_cons]
    refine (ih _).trans ?_
    have := length_rMul_le O [O.neg a, O.one] acc
    simp only [rFromRootsStep, List.length_cons, List.length_nil] at this ⊢
    omega
theorem getD_valid {α : Type} {P : α → Prop} {l : List α} (hl : ∀ e ∈ l, P e) {z : α} (hz : P z)
    (i : ℕ) : P (l.getD i z) := by
  rw [getD_eq_headD_drop]
  cases h : l.drop i with
  | nil => exact hz
  | cons c t => exact hl c (List.mem_of_mem_drop (by rw [h]; exact List.mem_cons_self ..))
end Facts
theorem getDzC {l : γ → List U.R} {i : γ → ℕ} {z : γ → U.R} (hl : PL sz l encIn U.eL)
    (hi : PL sz i encIn encUnary) (hz : PL sz z encIn U.encR) :
    PL sz (fun x => (l x).getD (i x) (z x)) encIn U.encR :=
  (PL.ite (PL.ls LS.isEmpty (PL.ls₂ LS.drop hl hi)) hz
    (PL.ls (LS.headD U.r0) (PL.ls₂ LS.drop hl hi))).congr fun x => (getD_eq_ite _ _ _ _).symm
abbrev ePD (U : UFam) := encPair U.encPar (encPair U.eL (encPair encUnary U.encR))
theorem rDivStep_pl : PL (fun y : ((U.Par × (List U.R × (ℕ × U.R))) × (List U.R × List U.R)) × U.R =>
      U.w y.1.1.1 * (y.1.1.2.1.length + y.1.2.2.length + 2))
    (fun y => rDivStep (U.ops y.1.1.1) y.1.1.2.1 y.1.1.2.2.1 y.1.1.2.2.2 y.1.2 y.2)
    (encPair (encPair (ePD U) (encPair U.eL U.eL)) U.encR) (encPair U.eL U.eL) := by
  let S := fun y : ((U.Par × (List U.R × (ℕ × U.R))) × (List U.R × List U.R)) × U.R =>
      U.w y.1.1.1 * (y.1.1.2.1.length + y.1.2.2.length + 2)
  let E := encPair (encPair (ePD U) (encPair U.eL U.eL)) U.encR
  have hpp : PL S (fun y => y.1.1.1) E U.encPar := PL.fst' (PL.fst' pl_fst)
  have hg : PL S (fun y => y.1.1.2.1) E U.eL := PL.fst' (PL.snd' (PL.fst' pl_fst))
  have hd : PL S (fun y => y.1.1.2.2.1) E encUnary := PL.fst' (PL.snd' (PL.snd' (PL.fst' pl_fst)))
  have hli : PL S (fun y => y.1.1.2.2.2) E U.encR := PL.snd' (PL.snd' (PL.snd' (PL.fst' pl_fst)))
  have hq : PL S (fun y => y.1.2.1) E U.eL := PL.fst' (PL.snd' pl_fst)
  have hr : PL S (fun y => y.1.2.2) E U.eL := PL.snd' (PL.snd' pl_fst)
  have hw0 : ∀ y, U.w y.1.1.1 ≤ S y := fun y => by
    have := U.w_pos y.1.1.1; simp only [S]; nlinarith
  have ht : PL S (fun y => y.2 :: y.1.2.2) E U.eL := PL.ls₂ LS.cons pl_snd hr
  have hc : PL S (fun y => (U.ops y.1.1.1).mul ((y.2 :: y.1.2.2).getD y.1.1.2.2.1 (U.ops y.1.1.1).zero)
      y.1.1.2.2.2) E U.encR :=
    mulC hpp (getDzC ht hd (zeroC hpp hw0)) hli hw0
  have hsc := rScale_pl hpp hc hg fun y => Nat.mul_le_mul_left _ (by omega)
  have hsub := rSub_pl hpp ht hsc fun y => by
    simp only [List.length_cons, length_rScale, S]
    exact Nat.mul_le_mul_left _ (by omega)
  exact ((PL.ls₂ LS.cons hc hq).prod (PL.ls₂ LS.take hsub hd)).congr fun y => rfl
theorem rDivMod_pl {f g : γ → List U.R} (hpar : PL sz par encIn U.encPar)
    (hf : PL sz f encIn U.eL) (hg : PL sz g encIn U.eL)
    (hw : ∀ x, U.w (par x) * ((f x).length + (g x).length + 1) ≤ sz x) :
    PL sz (fun x => rDivMod (U.ops (par x)) (f x) (g x)) encIn (encPair U.eL U.eL) := by
  have hwf : ∀ x, U.w (par x) * ((f x).length + 1) ≤ sz x := fun x =>
    (Nat.mul_le_mul_left _ (by omega)).trans (hw x)
  have hwg : ∀ x, U.w (par x) * ((g x).length + 1) ≤ sz x := fun x =>
    (Nat.mul_le_mul_left _ (by omega)).trans (hw x)
  have hw0 : ∀ x, U.w (par x) ≤ sz x := fun x => by have := hwf x; nlinarith
  have hT := rTrim_pl hpar hg hwg
  have hF := mapNormC hpar hf hwf
  have hd : PL sz (fun x => (rTrim (U.ops (par x)) (g x)).length - 1) encIn encUnary :=
    PL.ls LS.unaryPred (PL.ls LS.lenU hT)
  have hli := invC hpar (getDzC hT hd (zeroC hpar hw0)) hw0
  have hP := (hpar.prod (hT.prod (hd.prod hli)))
  have hfold := PL.foldlWith (encA := U.encR) (encL := U.eL) (encB := encPair U.eL U.eL)
    (par := fun x => (par x, (rTrim (U.ops (par x)) (g x), ((rTrim (U.ops (par x)) (g x)).length - 1,
      (U.ops (par x)).inv ((rTrim (U.ops (par x)) (g x)).getD
        ((rTrim (U.ops (par x)) (g x)).length - 1) (U.ops (par x)).zero)))))
    (list := fun x => ((f x).map (U.ops (par x)).norm).reverse) (init := fun _ => ([], []))
    (step := fun q => rDivStep (U.ops q.1) q.2.1 q.2.2.1 q.2.2.2)
    hP (PL.ls LS.reverse hF) (PL.const ([], [])) rDivStep_pl
    ⟨10, fun x i _ => by
      dsimp only
      set T := rTrim (U.ops (par x)) (g x)
      set L := ((f x).map (U.ops (par x)).norm).reverse
      have hTv := rTrim_valid (U.closed (par x)) (g x)
      have hv := foldl_take_inv (fun s : List U.R × List U.R =>
          (∀ e ∈ s.1, U.valid (par x) e) ∧ (∀ e ∈ s.2, U.valid (par x) e))
        (rDivStep (U.ops (par x)) T (T.length - 1)
          ((U.ops (par x)).inv (T.getD (T.length - 1) (U.ops (par x)).zero))) L ([], [])
        (by simp) (fun s b hb hs => by
          have hbv : U.valid (par x) b := by
            rw [List.mem_reverse] at hb
            obtain ⟨c, -, rfl⟩ := List.mem_map.1 hb; exact U.valid_norm _ _
          refine ⟨fun e he => ?_, fun e he => ?_⟩
          · simp only [rDivStep, List.mem_cons] at he
            rcases he with rfl | he
            · exact (U.closed _).mul _ _
                (getD_valid (by
                  intro e he; rcases List.mem_cons.1 he with rfl | he
                  · exact hbv
                  · exact hs.2 e he) (U.closed _).zero _)
                ((U.closed _).inv _ (getD_valid hTv (U.closed _).zero _))
            · exact hs.1 e he
          · exact rSub_valid (U.closed _) _ _ e (List.mem_of_mem_take he)) i
      obtain ⟨h1, h2⟩ := rDivAux_fold (U.ops (par x)) T (T.length - 1)
        ((U.ops (par x)).inv (T.getD (T.length - 1) (U.ops (par x)).zero)) (L.take i) [] []
        (by simp)
      have hTl : T.length ≤ (g x).length := length_rTrim_le (U.ops (par x)) (g x)
      have hLl : (L.take i).length ≤ (f x).length := by simp [L]
      have e1 := (encL_le hv.1).trans (Nat.mul_le_mul_right (2 * U.w (par x) + 1)
        (show _ ≤ (f x).length by rw [h1]; simpa using hLl))
      have e2 := (encL_le hv.2).trans (Nat.mul_le_mul_right (2 * U.w (par x) + 1)
        (show _ ≤ (g x).length by omega))
      have l1 := lin3 (U.w_pos (par x)) (hwf x)
      have l2 := lin3 (U.w_pos (par x)) (hwg x)
      rw [length_encPair]
      omega⟩
    ⟨2, fun x i _ => by
      dsimp only
      obtain ⟨-, h2⟩ := rDivAux_fold (U.ops (par x)) (rTrim (U.ops (par x)) (g x))
        ((rTrim (U.ops (par x)) (g x)).length - 1)
        ((U.ops (par x)).inv ((rTrim (U.ops (par x)) (g x)).getD
          ((rTrim (U.ops (par x)) (g x)).length - 1) (U.ops (par x)).zero))
        ((((f x).map (U.ops (par x)).norm).reverse).take i) [] [] (by simp)
      have hTl := length_rTrim_le (U.ops (par x)) (g x)
      have hw' := hwg x
      calc U.w (par x) * ((rTrim (U.ops (par x)) (g x)).length + _ + 2)
          ≤ U.w (par x) * ((g x).length + 1) * 2 := by
            rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (by omega)
        _ ≤ 2 * (sz x + (encIn x).length + 1) := by nlinarith⟩
  have hthen : PL sz (fun x => (([] : List U.R), (f x).map (U.ops (par x)).norm)) encIn
      (encPair U.eL U.eL) := (PL.const []).prod hF
  exact (PL.ite (PL.ls LS.isEmpty hT) hthen hfold).congr fun x => rfl
theorem rMod_pl {f g : γ → List U.R} (hpar : PL sz par encIn U.encPar)
    (hf : PL sz f encIn U.eL) (hg : PL sz g encIn U.eL)
    (hw : ∀ x, U.w (par x) * ((f x).length + (g x).length + 1) ≤ sz x) :
    PL sz (fun x => rMod (U.ops (par x)) (f x) (g x)) encIn U.eL :=
  PL.snd' (rDivMod_pl hpar hf hg hw)
theorem rDiv_pl {f g : γ → List U.R} (hpar : PL sz par encIn U.encPar)
    (hf : PL sz f encIn U.eL) (hg : PL sz g encIn U.eL)
    (hw : ∀ x, U.w (par x) * ((f x).length + (g x).length + 1) ≤ sz x) :
    PL sz (fun x => rDiv (U.ops (par x)) (f x) (g x)) encIn U.eL :=
  PL.fst' (rDivMod_pl hpar hf hg hw)
end HypRecov.IMPL

end
section
set_option linter.dupNamespace false
set_option linter.unusedSectionVars false
namespace HypRecov.IMPL
open Turing.MultiTapeTM HypRecov.LS UFam
variable {U : UFam} {γ : Type} {sz : γ → ℕ} {encIn : γ ↪ List Bool} {par : γ → U.Par}
theorem LS.bitsHeadD (d : Bool) : LS (fun l : List Bool => l.headD d) Turing.MultiTapeTM.encBits encBool :=
  LS.of_poly (ComputableTidilyInDegree.headD (enc₁ := encBool) (enc := Turing.MultiTapeTM.encBits) d).inO_one.computableInO
    LinB.self.poly LinB.self
theorem LS.bitsTail : LS (fun l : List Bool => l.tail) Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits :=
  LS.of_poly (ComputableTidilyInDegree.tail (enc₁ := encBool) (enc := Turing.MultiTapeTM.encBits)).inO_one.computableInO
    LinB.self.poly LinB.self
theorem rMonic_pl {a : γ → List U.R} (hpar : PL sz par encIn U.encPar) (ha : PL sz a encIn U.eL)
    (hw : ∀ x, U.w (par x) * ((a x).length + 1) ≤ sz x) :
    PL sz (fun x => rMonic (U.ops (par x)) (a x)) encIn U.eL := by
  have hw0 : ∀ x, U.w (par x) ≤ sz x := fun x => by have := hw x; nlinarith
  have hT := rTrim_pl hpar ha hw
  have hwT : ∀ x, U.w (par x) * ((rTrim (U.ops (par x)) (a x)).length + 1) ≤ sz x := fun x =>
    (Nat.mul_le_mul_left _ (by have := length_rTrim_le (U.ops (par x)) (a x); omega)).trans (hw x)
  have hd : PL sz (fun x => (rTrim (U.ops (par x)) (a x)).length - 1) encIn encUnary :=
    PL.ls LS.unaryPred (PL.ls LS.lenU hT)
  have hli := invC hpar (getDzC hT hd (zeroC hpar hw0)) hw0
  exact (PL.ite (PL.ls LS.isEmpty hT) (PL.const []) (rScale_pl hpar hli hT hwT)).congr fun x => rfl
theorem rGcdStep_pl : PL (fun y : (U.Par × (List U.R × List U.R)) × U.R =>
      U.w y.1.1 * (y.1.2.1.length + y.1.2.2.length + 1))
    (fun y => rGcdStep (U.ops y.1.1) y.1.2) (encPair (encPair U.encPar (encPair U.eL U.eL)) U.encR)
    (encPair U.eL U.eL) := by
  let S := fun y : (U.Par × (List U.R × List U.R)) × U.R =>
      U.w y.1.1 * (y.1.2.1.length + y.1.2.2.length + 1)
  let E := encPair (encPair U.encPar (encPair U.eL U.eL)) U.encR
  have hpp : PL S (fun y => y.1.1) E U.encPar := PL.fst' pl_fst
  have hs : PL S (fun y => y.1.2) E (encPair U.eL U.eL) := PL.snd' pl_fst
  have h1 : PL S (fun y => y.1.2.1) E U.eL := PL.fst' hs
  have h2 : PL S (fun y => y.1.2.2) E U.eL := PL.snd' hs
  have hT := rTrim_pl hpp h2 fun y => Nat.mul_le_mul_left _ (by omega)
  have hM := rMod_pl hpp h1 h2 fun y => le_rfl
  exact (PL.ite (PL.ls LS.isEmpty hT) hs (h2.prod hM)).congr fun y => rfl
theorem rGcd_pl {a b : γ → List U.R} (hpar : PL sz par encIn U.encPar) (ha : PL sz a encIn U.eL)
    (hb : PL sz b encIn U.eL)
    (hw : ∀ x, U.w (par x) * ((a x).length + (b x).length + 1) ≤ sz x) :
    PL sz (fun x => rGcd (U.ops (par x)) (a x) (b x)) encIn U.eL := by
  have hwa : ∀ x, U.w (par x) * ((a x).length + 1) ≤ sz x := fun x =>
    (Nat.mul_le_mul_left _ (by omega)).trans (hw x)
  have hwb : ∀ x, U.w (par x) * ((b x).length + 1) ≤ sz x := fun x =>
    (Nat.mul_le_mul_left _ (by omega)).trans (hw x)
  have hw0 : ∀ x, U.w (par x) ≤ sz x := fun x => by have := hwa x; nlinarith
  have hlist : PL sz (fun x => (U.ops (par x)).zero :: b x) encIn U.eL :=
    PL.ls₂ LS.cons (zeroC hpar hw0) hb
  have hlen : ∀ x i, ((((U.ops (par x)).zero :: b x).take i).foldl (fun s _ => rGcdStep (U.ops (par x)) s)
      ((a x).map (U.ops (par x)).norm, (b x).map (U.ops (par x)).norm)).1.length ≤
        (a x).length + (b x).length ∧
      ((((U.ops (par x)).zero :: b x).take i).foldl (fun s _ => rGcdStep (U.ops (par x)) s)
      ((a x).map (U.ops (par x)).norm, (b x).map (U.ops (par x)).norm)).2.length ≤
        (a x).length + (b x).length := fun x i =>
    rGcd_fold_len _ _ _ _ (by simp) (by simp)
  have hfold := PL.foldlWith (encA := U.encR) (encL := U.eL) (encB := encPair U.eL U.eL)
    (par := par) (list := fun x => (U.ops (par x)).zero :: b x)
    (init := fun x => ((a x).map (U.ops (par x)).norm, (b x).map (U.ops (par x)).norm))
    (step := fun pp s _ => rGcdStep (U.ops pp) s)
    hpar hlist ((mapNormC hpar ha hwa).prod (mapNormC hpar hb hwb)) rGcdStep_pl
    ⟨12, fun x i _ => by
      have hv := foldl_take_inv (fun s : List U.R × List U.R =>
          (∀ e ∈ s.1, U.valid (par x) e) ∧ (∀ e ∈ s.2, U.valid (par x) e))
        (fun s _ => rGcdStep (U.ops (par x)) s) ((U.ops (par x)).zero :: b x)
        ((a x).map (U.ops (par x)).norm, (b x).map (U.ops (par x)).norm)
        ⟨valid_map_norm _ _, valid_map_norm _ _⟩ (fun s _ _ hs => by
          unfold rGcdStep; split_ifs
          · exact hs
          · exact ⟨hs.2, rMod_valid (U.closed _) _ _⟩) i
      obtain ⟨l1, l2⟩ := hlen x i
      have e1 := (encL_le hv.1).trans (Nat.mul_le_mul_right (2 * U.w (par x) + 1) l1)
      have e2 := (encL_le hv.2).trans (Nat.mul_le_mul_right (2 * U.w (par x) + 1) l2)
      have l3 := lin3 (U.w_pos (par x)) (hw x)
      rw [length_encPair]
      omega⟩
    ⟨2, fun x i _ => by
      obtain ⟨l1, l2⟩ := hlen x i
      have hw' := hw x
      dsimp only
      calc U.w (par x) * (_ + _ + 1)
          ≤ U.w (par x) * ((a x).length + (b x).length + 1) * 2 := by
            rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (by omega)
        _ ≤ 2 * (sz x + (encIn x).length + 1) := by nlinarith⟩
  have hM := rMonic_pl hpar (PL.fst' hfold) fun x => by
    have := (hlen x ((b x).length + 1)).1
    rw [List.take_of_length_le (by simp)] at this
    exact (Nat.mul_le_mul_left _ (by omega)).trans (hw x)
  exact hM.congr fun x => rfl
theorem rDeriv_pl {l : γ → List U.R} (hpar : PL sz par encIn U.encPar) (hl : PL sz l encIn U.eL)
    (hw : ∀ x, U.w (par x) * ((l x).length + 1) ≤ sz x) :
    PL sz (fun x => rDeriv (U.ops (par x)) (l x)) encIn U.eL := by
  have hw0 : ∀ x, U.w (par x) ≤ sz x := fun x => by have := hw x; nlinarith
  have hstep : PL (fun y : (U.Par × (U.R × List U.R)) × U.R => U.w y.1.1)
      (fun y => rDerivStep (U.ops y.1.1) y.1.2 y.2)
      (encPair (encPair U.encPar (encPair U.encR U.eL)) U.encR) (encPair U.encR U.eL) := by
    let E := encPair (encPair U.encPar (encPair U.encR U.eL)) U.encR
    have hpp : PL (fun y : (U.Par × (U.R × List U.R)) × U.R => U.w y.1.1) (fun y => y.1.1) E
      U.encPar := PL.fst' pl_fst
    have hm : PL (fun y : (U.Par × (U.R × List U.R)) × U.R => U.w y.1.1) (fun y => y.1.2.1) E
      U.encR := PL.fst' (PL.snd' pl_fst)
    have hacc : PL (fun y : (U.Par × (U.R × List U.R)) × U.R => U.w y.1.1) (fun y => y.1.2.2) E
      U.eL := PL.snd' (PL.snd' pl_fst)
    exact ((addC hpp hm (oneC hpp fun _ => le_rfl) fun _ => le_rfl).prod
      (PL.ls₂ LS.snoc hacc (mulC hpp hm pl_snd fun _ => le_rfl))).congr fun y => rfl
  have hfold := PL.foldlWith (encA := U.encR) (encL := U.eL) (encB := encPair U.encR U.eL)
    (par := par) (list := fun x => ((l x).map (U.ops (par x)).norm).tail)
    (init := fun x => ((U.ops (par x)).one, [])) (step := fun pp => rDerivStep (U.ops pp))
    hpar (PL.ls LS.tail (mapNormC hpar hl hw)) ((oneC hpar hw0).prod (PL.const [])) hstep
    ⟨8, fun x i _ => by
      try dsimp only
      have hv := foldl_take_inv (fun s : U.R × List U.R =>
          U.valid (par x) s.1 ∧ (∀ e ∈ s.2, U.valid (par x) e))
        (rDerivStep (U.ops (par x))) (((l x).map (U.ops (par x)).norm).tail)
        ((U.ops (par x)).one, []) ⟨(U.closed _).one, fun e he => by simp at he⟩ (fun s b hb hs => by
          have hbv : U.valid (par x) b := valid_map_norm _ _ b (List.mem_of_mem_tail hb)
          refine ⟨(U.closed _).add _ _ hs.1 (U.closed _).one, fun e he => ?_⟩
          simp only [rDerivStep, List.mem_append, List.mem_singleton] at he
          rcases he with he | rfl
          · exact hs.2 e he
          · exact (U.closed _).mul _ _ hs.1 hbv) i
      have hlen := rDeriv_fold_len (U.ops (par x)) ((((l x).map (U.ops (par x)).norm).tail).take i)
        ((U.ops (par x)).one, [])
      simp at hlen
      have e1 := U.len_valid _ _ hv.1
      have e2 := (encL_le hv.2).trans (Nat.mul_le_mul_right (2 * U.w (par x) + 1)
        (show _ ≤ (l x).length by omega))
      have l3 := lin3 (U.w_pos (par x)) (hw x)
      have := hw0 x
      rw [length_encPair]
      omega⟩
    ⟨1, fun x i _ => by have := hw0 x; dsimp only; omega⟩
  exact (PL.snd' hfold).congr fun x => rfl
theorem rFromRoots_pl {zs : γ → List U.R} (hpar : PL sz par encIn U.encPar)
    (hz : PL sz zs encIn U.eL) (hw : ∀ x, U.w (par x) * ((zs x).length + 1) ≤ sz x) :
    PL sz (fun x => rFromRoots (U.ops (par x)) (zs x)) encIn U.eL := by
  have hw0 : ∀ x, U.w (par x) ≤ sz x := fun x => by have := hw x; nlinarith
  have hstep : PL (fun y : (U.Par × List U.R) × U.R => U.w y.1.1 * (y.1.2.length + 3))
      (fun y => rFromRootsStep (U.ops y.1.1) y.1.2 y.2)
      (encPair (encPair U.encPar U.eL) U.encR) U.eL := by
    let S := fun y : (U.Par × List U.R) × U.R => U.w y.1.1 * (y.1.2.length + 3)
    let E := encPair (encPair U.encPar U.eL) U.encR
    have hpp : PL S (fun y => y.1.1) E U.encPar := PL.fst' pl_fst
    have hacc : PL S (fun y => y.1.2) E U.eL := PL.snd' pl_fst
    have hw' : ∀ y, U.w y.1.1 ≤ S y := fun y => by
      have := U.w_pos y.1.1; simp only [S]; nlinarith
    have hlin : PL S (fun y => [(U.ops y.1.1).neg y.2, (U.ops y.1.1).one]) E U.eL :=
      PL.ls₂ LS.cons (negC hpp pl_snd hw') (PL.ls₂ LS.cons (oneC hpp hw') (PL.const []))
    exact (rMul_pl hpp hlin hacc fun y => by
      simp only [List.length_cons, List.length_nil, S]
      exact Nat.mul_le_mul_left _ (by omega)).congr fun y => rfl
  have hlen : ∀ x i, ((((zs x).map (U.ops (par x)).norm).reverse.take i).foldl
      (rFromRootsStep (U.ops (par x))) [(U.ops (par x)).one]).length ≤ 1 + 2 * (zs x).length :=
    fun x i => by
      have := rFromRoots_fold_len (U.ops (par x)) (((zs x).map (U.ops (par x)).norm).reverse.take i)
        [(U.ops (par x)).one]
      simp at this; omega
  have hfold := PL.foldlWith (encA := U.encR) (encL := U.eL) (encB := U.eL)
    (par := par) (list := fun x => ((zs x).map (U.ops (par x)).norm).reverse)
    (init := fun x => [(U.ops (par x)).one]) (step := fun pp => rFromRootsStep (U.ops pp))
    hpar (PL.ls LS.reverse (mapNormC hpar hz hw))
    (PL.ls₂ LS.cons (oneC hpar hw0) (PL.const [])) hstep
    ⟨9, fun x i _ => by
      try dsimp only
      have hv := foldl_take_inv (fun s : List U.R => ∀ e ∈ s, U.valid (par x) e)
        (rFromRootsStep (U.ops (par x))) (((zs x).map (U.ops (par x)).norm).reverse)
        [(U.ops (par x)).one]
        (fun e he => by rw [List.mem_singleton] at he; subst he; exact (U.closed _).one) (fun s b _ _ => rMul_valid (U.closed _) _ _) i
      have e := (encL_le hv).trans (Nat.mul_le_mul_right (2 * U.w (par x) + 1) (hlen x i))
      have l3 := lin3 (U.w_pos (par x)) (hw x)
      have := hw0 x
      nlinarith⟩
    ⟨6, fun x i _ => by
      have := hlen x i
      have hw' := hw x
      dsimp only
      nlinarith⟩
  exact hfold.congr fun x => rfl
section Scale
variable {α β : Type} {sz : α → ℕ} {f : α → β} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
theorem PL.scaleUp (c : ℕ) (hc : 1 ≤ c) (h : PL sz f encIn encOut) :
    PL (fun x => c * sz x) f encIn encOut :=
  h.mono_sz ⟨1, fun a => by nlinarith⟩
theorem PL.scaleDown (c : ℕ) (h : PL (fun x => c * sz x) f encIn encOut) : PL sz f encIn encOut :=
  h.mono_sz ⟨c, fun a => by nlinarith⟩
end Scale
section PowFacts
variable {R : Type} (O : FOps R)
theorem length_rSq_le (m c : List R) : (rSq O m c).length ≤ m.length := by
  unfold rSq; split_ifs with h
  · simp
  · exact length_rMod_le' O _ _ h
theorem length_rPowG_le (m : List R) (bit : Bool) (b r : List R) :
    (rPowG O m bit b r).length ≤ max r.length m.length := by
  unfold rPowG; split_ifs with h1 h2
  · simp
  · exact (length_rMod_le' O _ _ h2).trans (le_max_right _ _)
  · exact le_max_left _ _
theorem rIter_take_len (m b : List R) (rest : List Bool) (i : ℕ) :
    ((rest.take i).foldl (fun c _ => rSq O m c) b).length ≤ b.length + m.length :=
  foldl_take_inv (fun s : List R => s.length ≤ b.length + m.length) (fun c _ => rSq O m c) rest b
    (by omega) (fun s _ _ _ => by have := length_rSq_le O m s; omega) i
theorem length_rIter_le (m b : List R) (rest : List Bool) :
    (rIter O m b rest).length ≤ b.length + m.length := by
  have := rIter_take_len O m b rest rest.length
  rwa [List.take_of_length_le le_rfl] at this
abbrev PowInv (P : R → Prop) (m : List R) (N : ℕ) (s : List R × List Bool) : Prop :=
  (∀ e ∈ s.1, P e) ∧ s.1.length ≤ m.length + 1 ∧ s.2.length ≤ N
variable {P : R → Prop} (hc : O.Closed P)
include hc
theorem rSq_valid (m c : List R) : ∀ e ∈ rSq O m c, P e := by
  unfold rSq; split_ifs
  · simp
  · exact rMod_valid hc _ _
theorem rPowG_valid (m : List R) (bit : Bool) (b r : List R) (hr : ∀ e ∈ r, P e) :
    ∀ e ∈ rPowG O m bit b r, P e := by
  unfold rPowG; split_ifs
  · simp
  · exact rMod_valid hc _ _
  · exact hr
theorem rIter_take_inv (m b : List R) (rest : List Bool) (i : ℕ) :
    (rest.take i).foldl (fun c _ => rSq O m c) b = b ∨
      ((∀ e ∈ (rest.take i).foldl (fun c _ => rSq O m c) b, P e) ∧
        ((rest.take i).foldl (fun c _ => rSq O m c) b).length ≤ m.length) :=
  foldl_take_inv (fun s => s = b ∨ ((∀ e ∈ s, P e) ∧ s.length ≤ m.length))
    (fun c _ => rSq O m c) rest b (Or.inl rfl)
    (fun s _ _ _ => Or.inr ⟨rSq_valid O hc m s, length_rSq_le O m s⟩) i
theorem rPow_take_inv (m b : List R) (l : List Bool) (N : ℕ) (s0 : List R × List Bool)
    (h0 : PowInv P m N s0) (i : ℕ) : PowInv P m N ((l.take i).foldl (rPowStep O m b) s0) :=
  foldl_take_inv (PowInv P m N) (rPowStep O m b) l s0 h0 (fun s _ _ hs => by
    refine ⟨rPowG_valid O hc _ _ _ _ hs.1, ?_, ?_⟩
    · have := length_rPowG_le O m (s.2.headD false) (rIter O m b s.2.tail) s.1
      have := hs.2.1
      simp only [rPowStep]
      omega
    · have := hs.2.2
      simp only [rPowStep, List.length_tail]
      omega) i
end PowFacts
variable {U : UFam} {γ : Type} {sz : γ → ℕ} {encIn : γ ↪ List Bool} {par : γ → U.Par}
theorem rSqStep_pl : PL (fun y : ((U.Par × List U.R) × List U.R) × Bool =>
      U.w y.1.1.1 * (y.1.1.2.length + 2 * y.1.2.length + 1))
    (fun y => rSq (U.ops y.1.1.1) y.1.1.2 y.1.2)
    (encPair (encPair (encPair U.encPar U.eL) U.eL) encBool) U.eL := by
  let S := fun y : ((U.Par × List U.R) × List U.R) × Bool =>
      U.w y.1.1.1 * (y.1.1.2.length + 2 * y.1.2.length + 1)
  let E := encPair (encPair (encPair U.encPar U.eL) U.eL) encBool
  have hpp : PL S (fun y => y.1.1.1) E U.encPar := PL.fst' (PL.fst' pl_fst)
  have hm : PL S (fun y => y.1.1.2) E U.eL := PL.snd' (PL.fst' pl_fst)
  have hc : PL S (fun y => y.1.2) E U.eL := PL.snd' pl_fst
  have hT := rTrim_pl hpp hm fun y => Nat.mul_le_mul_left _ (by omega)
  have hcc := rMul_pl hpp hc hc fun y => Nat.mul_le_mul_left _ (by omega)
  have hM := rMod_pl hpp hcc hm fun y => Nat.mul_le_mul_left _ (by
    have := length_rMul_le (U.ops y.1.1.1) y.1.2 y.1.2; omega)
  exact (PL.ite (PL.ls LS.isEmpty hT) (PL.const []) hM).congr fun y => rfl
theorem rIter_pl {m b : γ → List U.R} {rest : γ → List Bool} (hpar : PL sz par encIn U.encPar)
    (hm : PL sz m encIn U.eL) (hb : PL sz b encIn U.eL) (hrest : PL sz rest encIn Turing.MultiTapeTM.encBits)
    (hw : ∀ x, U.w (par x) * ((m x).length + (b x).length + 1) ≤ sz x) :
    PL sz (fun x => rIter (U.ops (par x)) (m x) (b x) (rest x)) encIn U.eL := by
  obtain ⟨kb, hkb⟩ := hb.length_le
  have hfold := PL.foldlWith (encA := encBool) (encL := Turing.MultiTapeTM.encBits) (encB := U.eL)
    (encP := encPair U.encPar U.eL)
    (par := fun x => (par x, m x)) (list := rest) (init := b)
    (step := fun q c _ => rSq (U.ops q.1) q.2 c)
    (hpar.prod hm) hrest hb rSqStep_pl
    ⟨kb + 3, fun x i _ => by
      have hkb' := hkb x
      dsimp only
      rcases rIter_take_inv (U.ops (par x)) (U.closed (par x)) (m x) (b x) (rest x) i with
        h | ⟨hv, hl⟩
      · rw [h]; nlinarith
      · have e := (encL_le hv).trans (Nat.mul_le_mul_right (2 * U.w (par x) + 1) hl)
        have l3 := lin3 (U.w_pos (par x)) ((Nat.mul_le_mul_left _
          (by omega : (m x).length + 1 ≤ (m x).length + (b x).length + 1)).trans (hw x))
        nlinarith⟩
    ⟨3, fun x i _ => by
      have hl := rIter_take_len (U.ops (par x)) (m x) (b x) (rest x) i
      dsimp only
      refine (Nat.mul_le_mul_left _
        (show _ ≤ 3 * ((m x).length + (b x).length + 1) by omega)).trans ?_
      rw [Nat.mul_left_comm]
      have := hw x
      omega⟩
  exact hfold.congr fun x => rfl
theorem rPowStep_pl : PL (fun y : ((U.Par × (List U.R × List U.R)) × (List U.R × List Bool)) × Bool =>
      U.w y.1.1.1 * (2 * y.1.1.2.1.length + y.1.1.2.2.length + y.1.2.1.length + 1))
    (fun y => rPowStep (U.ops y.1.1.1) y.1.1.2.1 y.1.1.2.2 y.1.2 y.2)
    (encPair (encPair (encPair U.encPar (encPair U.eL U.eL)) (encPair U.eL Turing.MultiTapeTM.encBits)) encBool)
    (encPair U.eL Turing.MultiTapeTM.encBits) := by
  let S := fun y : ((U.Par × (List U.R × List U.R)) × (List U.R × List Bool)) × Bool =>
      U.w y.1.1.1 * (2 * y.1.1.2.1.length + y.1.1.2.2.length + y.1.2.1.length + 1)
  let E := encPair (encPair (encPair U.encPar (encPair U.eL U.eL)) (encPair U.eL Turing.MultiTapeTM.encBits)) encBool
  have hpp : PL S (fun y => y.1.1.1) E U.encPar := PL.fst' (PL.fst' pl_fst)
  have hmb : PL S (fun y => y.1.1.2) E (encPair U.eL U.eL) := PL.snd' (PL.fst' pl_fst)
  have hm : PL S (fun y => y.1.1.2.1) E U.eL := PL.fst' hmb
  have hb : PL S (fun y => y.1.1.2.2) E U.eL := PL.snd' hmb
  have hs : PL S (fun y => y.1.2) E (encPair U.eL Turing.MultiTapeTM.encBits) := PL.snd' pl_fst
  have hr : PL S (fun y => y.1.2.1) E U.eL := PL.fst' hs
  have hrest : PL S (fun y => y.1.2.2) E Turing.MultiTapeTM.encBits := PL.snd' hs
  have htl : PL S (fun y => y.1.2.2.tail) E Turing.MultiTapeTM.encBits := PL.ls LS.bitsTail hrest
  have hbit : PL S (fun y => y.1.2.2.headD false) E encBool := PL.ls (LS.bitsHeadD false) hrest
  have hit := rIter_pl hpp hm hb htl fun y => Nat.mul_le_mul_left _ (by omega)
  have hT := rTrim_pl hpp hm fun y => Nat.mul_le_mul_left _ (by omega)
  have hmul := rMul_pl hpp hit hr fun y => Nat.mul_le_mul_left _ (by
    have := length_rIter_le (U.ops y.1.1.1) y.1.1.2.1 y.1.1.2.2 y.1.2.2.tail; omega)
  have hmod := rMod_pl hpp hmul hm fun y => Nat.mul_le_mul_left _ (by
    have := length_rIter_le (U.ops y.1.1.1) y.1.1.2.1 y.1.1.2.2 y.1.2.2.tail
    have := length_rMul_le (U.ops y.1.1.1)
      (rIter (U.ops y.1.1.1) y.1.1.2.1 y.1.1.2.2 y.1.2.2.tail) y.1.2.1
    omega)
  have hG := PL.ite hbit (PL.ite (PL.ls LS.isEmpty hT) (PL.const []) hmod) hr
  exact (hG.prod htl).congr fun y => rfl
theorem rPowBits_pl {m b : γ → List U.R} {bs : γ → List Bool} (hpar : PL sz par encIn U.encPar)
    (hm : PL sz m encIn U.eL) (hb : PL sz b encIn U.eL) (hbs : PL sz bs encIn Turing.MultiTapeTM.encBits)
    (hw : ∀ x, U.w (par x) * ((m x).length + (b x).length + 1) ≤ sz x) :
    PL sz (fun x => rPowBits (U.ops (par x)) (m x) (b x) (bs x)) encIn U.eL := by
  have hw0 : ∀ x, U.w (par x) ≤ sz x := fun x => by have := hw x; nlinarith
  obtain ⟨kbs, hkbs⟩ := hbs.length_le
  have hpar3 := hpar.scaleUp 3 (by omega)
  have hm3 := hm.scaleUp 3 (by omega)
  have hb3 := hb.scaleUp 3 (by omega)
  have hrev : PL (fun x => 3 * sz x) (fun x => (bs x).reverse) encIn Turing.MultiTapeTM.encBits :=
    PL.ls LS.bitsReverse (hbs.scaleUp 3 (by omega))
  have hone : PL (fun x => 3 * sz x) (fun x => [(U.ops (par x)).one]) encIn U.eL :=
    PL.ls₂ LS.cons (oneC hpar3 fun x => by have := hw0 x; omega) (PL.const [])
  have hinit := rMod_pl hpar3 hone hm3 fun x => by
    have h1 := hw x
    have h2 := hw0 x
    have : U.w (par x) * ((m x).length + 1) ≤ U.w (par x) * ((m x).length + (b x).length + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    simp only [List.length_cons, List.length_nil]
    rw [show 0 + 1 + (m x).length + 1 = ((m x).length + 1) + 1 by omega, Nat.mul_succ]
    omega
  have hfold := PL.foldlWith (encA := encBool) (encL := Turing.MultiTapeTM.encBits) (encB := encPair U.eL Turing.MultiTapeTM.encBits)
    (encP := encPair U.encPar (encPair U.eL U.eL))
    (par := fun x => (par x, (m x, b x))) (list := fun x => (bs x).reverse)
    (init := fun x => (rMod (U.ops (par x)) [(U.ops (par x)).one] (m x), (bs x).reverse))
    (step := fun q => rPowStep (U.ops q.1) q.2.1 q.2.2)
    (hpar3.prod (hm3.prod hb3)) hrev (hinit.prod hrev) rPowStep_pl
    ⟨kbs + 9, fun x i _ => by
      have h0 : PowInv (U.valid (par x)) (m x) (bs x).length
          (rMod (U.ops (par x)) [(U.ops (par x)).one] (m x), (bs x).reverse) := by
        refine ⟨rMod_valid (U.closed _) _ _, ?_, by simp⟩
        have := length_rMod_le (U.ops (par x)) [(U.ops (par x)).one] (m x)
        simp only [List.length_cons, List.length_nil] at this
        dsimp only; omega
      obtain ⟨hv, hl1, hl2⟩ := rPow_take_inv (U.ops (par x)) (U.closed (par x)) (m x) (b x)
        (bs x).reverse _ _ h0 i
      have hkbs' : (bs x).length ≤ kbs * (sz x + (encIn x).length + 1) := hkbs x
      have e := (encL_le hv).trans (Nat.mul_le_mul_right (2 * U.w (par x) + 1) hl1)
      have l3 := lin3 (U.w_pos (par x)) ((Nat.mul_le_mul_left _
          (by omega : (m x).length + 1 ≤ (m x).length + (b x).length + 1)).trans (hw x))
      have hsucc : ((m x).length + 1) * (2 * U.w (par x) + 1) =
          (m x).length * (2 * U.w (par x) + 1) + (2 * U.w (par x) + 1) := Nat.succ_mul _ _
      have hk1 := Nat.mul_le_mul_left kbs (show sz x + (encIn x).length + 1 ≤
        3 * sz x + (encIn x).length + 1 by omega)
      have h0' := hw0 x
      have hbits : ∀ l : List Bool, (Turing.MultiTapeTM.encBits l).length = l.length := fun _ => rfl
      dsimp only at hv hl1 hl2 e ⊢
      rw [length_encPair, hbits, Nat.add_mul]
      omega⟩
    ⟨1, fun x i _ => by
      obtain ⟨-, hl1, -⟩ := rPow_take_inv (U.ops (par x)) (U.closed (par x)) (m x) (b x)
        (bs x).reverse (bs x).length
        (rMod (U.ops (par x)) [(U.ops (par x)).one] (m x), (bs x).reverse) (by
          refine ⟨rMod_valid (U.closed _) _ _, ?_, by simp⟩
          have := length_rMod_le (U.ops (par x)) [(U.ops (par x)).one] (m x)
          simp only [List.length_cons, List.length_nil] at this
          dsimp only; omega) i
      dsimp only at hl1 ⊢
      refine (Nat.mul_le_mul_left _
        (show _ ≤ 3 * ((m x).length + (b x).length + 1) by omega)).trans ?_
      rw [Nat.mul_left_comm]
      have := hw x
      omega⟩
  exact (PL.fst' hfold).scaleDown 3 |>.congr fun x => rfl
theorem rPowMod_pl {f m : γ → List U.R} {e : γ → ℕ} (hpar : PL sz par encIn U.encPar)
    (hf : PL sz f encIn U.eL) (he : PL sz e encIn Turing.MultiTapeTM.encNat) (hm : PL sz m encIn U.eL)
    (hw : ∀ x, U.w (par x) * ((f x).length + (m x).length + 1) ≤ sz x) :
    PL sz (fun x => rPowMod (U.ops (par x)) (f x) (e x) (m x)) encIn U.eL := by
  have hT := rTrim_pl hpar hm fun x => (Nat.mul_le_mul_left _ (by omega)).trans (hw x)
  have hb := rMod_pl hpar hf hm hw
  have hP := rPowBits_pl (sz := fun x => 2 * sz x) (hpar.scaleUp 2 (by omega))
    (hm.scaleUp 2 (by omega)) (hb.scaleUp 2 (by omega)) ((PL.ls LS.bits he).scaleUp 2 (by omega))
    fun x => by
      have := length_rMod_le (U.ops (par x)) (f x) (m x)
      refine (Nat.mul_le_mul_left _
        (show _ ≤ 2 * ((f x).length + (m x).length + 1) by omega)).trans ?_
      rw [Nat.mul_left_comm]
      have := hw x
      omega
  exact (PL.ite (PL.ls LS.isEmpty hT) (PL.const []) (hP.scaleDown 2)).congr fun x => rfl
end HypRecov.IMPL

end
section
set_option linter.dupNamespace false
set_option linter.unusedSectionVars false
namespace HypRecov.IMPL
open Turing.MultiTapeTM HypRecov.LS HypRecov.LA UFam
section Sem
variable {R K : Type} [Field K] [DecidableEq K] {O : FOps R} {v : K → R} {mk : R → K}
  (hh : (fieldOps K).Hom O v) (hvm : ∀ r, v (mk r) = O.norm r)
include hh hvm
omit hh in
theorem lift_map (xs : List R) : (xs.map mk).map v = xs.map O.norm := by
  simp [List.map_map, Function.comp_def, hvm]
theorem sem_pEval (xs : List R) (x : R) :
    v (pEval (xs.map mk) (mk x)) = rEval O (xs.map O.norm) (O.norm x) := by
  rw [← lift_map hvm, ← hvm, rEval_map hh, rEval_field]
theorem sem_pAdd (xs ys : List R) :
    (pAdd (xs.map mk) (ys.map mk)).map v = rAdd O (xs.map O.norm) (ys.map O.norm) := by
  rw [← lift_map hvm xs, ← lift_map hvm ys, rAdd_map hh, rAdd_field]
theorem sem_pSub (xs ys : List R) :
    (pSub (xs.map mk) (ys.map mk)).map v = rSub O (xs.map O.norm) (ys.map O.norm) := by
  rw [← lift_map hvm xs, ← lift_map hvm ys, rSub_map hh, rSub_field]
theorem sem_pScale (c : R) (xs : List R) :
    (pScale (mk c) (xs.map mk)).map v = rScale O (O.norm c) (xs.map O.norm) := by
  rw [← lift_map hvm xs, ← hvm, rScale_map hh, rScale_field]
theorem sem_pMul (xs ys : List R) :
    (pMul (xs.map mk) (ys.map mk)).map v = rMul O (xs.map O.norm) (ys.map O.norm) := by
  rw [← lift_map hvm xs, ← lift_map hvm ys, rMul_map hh, rMul_field]
theorem sem_pTrim (xs : List R) : (pTrim (xs.map mk)).map v = rTrim O (xs.map O.norm) := by
  rw [← lift_map hvm xs, rTrim_map hh, rTrim_field]
theorem sem_pDeg (xs : List R) : pDeg (xs.map mk) = rDeg O (xs.map O.norm) := by
  rw [← lift_map hvm xs, rDeg_map hh, rDeg_field]
theorem sem_pDivMod (xs ys : List R) :
    ((pDivMod (xs.map mk) (ys.map mk)).1.map v, (pDivMod (xs.map mk) (ys.map mk)).2.map v) =
      rDivMod O (xs.map O.norm) (ys.map O.norm) := by
  rw [← lift_map hvm xs, ← lift_map hvm ys, rDivMod_map hh, rDivMod_field]
theorem sem_pDiv (xs ys : List R) :
    (pDiv (xs.map mk) (ys.map mk)).map v = rDiv O (xs.map O.norm) (ys.map O.norm) := by
  rw [← lift_map hvm xs, ← lift_map hvm ys, rDiv_map hh, rDiv_field]
theorem sem_pMod (xs ys : List R) :
    (pMod (xs.map mk) (ys.map mk)).map v = rMod O (xs.map O.norm) (ys.map O.norm) := by
  rw [← lift_map hvm xs, ← lift_map hvm ys, rMod_map hh, rMod_field]
theorem sem_pMonic (xs : List R) : (pMonic (xs.map mk)).map v = rMonic O (xs.map O.norm) := by
  rw [← lift_map hvm xs, rMonic_map hh, rMonic_field]
theorem sem_pGcd (xs ys : List R) :
    (pGcd (xs.map mk) (ys.map mk)).map v = rGcd O (xs.map O.norm) (ys.map O.norm) := by
  rw [← lift_map hvm xs, ← lift_map hvm ys, rGcd_map hh, rGcd_field]
theorem sem_pDeriv (xs : List R) : (pDeriv (xs.map mk)).map v = rDeriv O (xs.map O.norm) := by
  rw [← lift_map hvm xs, rDeriv_map hh, rDeriv_field]
theorem sem_pPowMod (xs : List R) (e : ℕ) (ms : List R) :
    (pPowMod (xs.map mk) e (ms.map mk)).map v = rPowMod O (xs.map O.norm) e (ms.map O.norm) := by
  rw [← lift_map hvm xs, ← lift_map hvm ms, rPowMod_map hh, rPowMod_field]
theorem sem_pFromRoots (zs : List R) :
    (pFromRoots (zs.map mk)).map v = rFromRoots O (zs.map O.norm) := by
  rw [← lift_map hvm zs, rFromRoots_map hh, rFromRoots_field]
end Sem
section Canon
variable (U : UFam)
abbrev E1 : U.Par × List U.R ↪ List Bool := encPair U.encPar U.eL
def Φ1 (q : U.Par × List U.R) : ℕ := U.w q.1 * (q.2.length + 1)
abbrev E2 : U.Par × List U.R × List U.R ↪ List Bool := encPair U.encPar (encPair U.eL U.eL)
def Φ2 (q : U.Par × List U.R × List U.R) : ℕ := U.w q.1 * (q.2.1.length + q.2.2.length + 1)
variable {U}
theorem c1_par : PL (Φ1 U) (fun q => q.1) (E1 U) U.encPar := PL.fst' PL.id
theorem c1_xs : PL (Φ1 U) (fun q => q.2.map (U.ops q.1).norm) (E1 U) U.eL :=
  mapNormC c1_par (PL.snd' PL.id) fun _ => le_rfl
theorem c2_par : PL (Φ2 U) (fun q => q.1) (E2 U) U.encPar := PL.fst' PL.id
theorem c2_xs : PL (Φ2 U) (fun q => q.2.1.map (U.ops q.1).norm) (E2 U) U.eL :=
  mapNormC c2_par (PL.fst' (PL.snd' PL.id)) fun _ => Nat.mul_le_mul_left _ (by omega)
theorem c2_ys : PL (Φ2 U) (fun q => q.2.2.map (U.ops q.1).norm) (E2 U) U.eL :=
  mapNormC c2_par (PL.snd' (PL.snd' PL.id)) fun _ => Nat.mul_le_mul_left _ (by omega)
theorem c1_hw (q : U.Par × List U.R) :
    U.w q.1 * ((q.2.map (U.ops q.1).norm).length + 1) ≤ Φ1 U q := by
  rw [List.length_map]; rfl
theorem c2_hw (q : U.Par × List U.R × List U.R) :
    U.w q.1 * ((q.2.1.map (U.ops q.1).norm).length + (q.2.2.map (U.ops q.1).norm).length + 1) ≤
      Φ2 U q := by
  rw [List.length_map, List.length_map]; rfl
theorem pAdd_inO : PL (Φ2 U) (fun q => rAdd (U.ops q.1) (q.2.1.map (U.ops q.1).norm)
    (q.2.2.map (U.ops q.1).norm)) (E2 U) U.eL := rAdd_pl c2_par c2_xs c2_ys c2_hw
theorem pSub_inO : PL (Φ2 U) (fun q => rSub (U.ops q.1) (q.2.1.map (U.ops q.1).norm)
    (q.2.2.map (U.ops q.1).norm)) (E2 U) U.eL := rSub_pl c2_par c2_xs c2_ys c2_hw
theorem pMul_inO : PL (Φ2 U) (fun q => rMul (U.ops q.1) (q.2.1.map (U.ops q.1).norm)
    (q.2.2.map (U.ops q.1).norm)) (E2 U) U.eL := rMul_pl c2_par c2_xs c2_ys c2_hw
theorem pDivMod_inO : PL (Φ2 U) (fun q => rDivMod (U.ops q.1) (q.2.1.map (U.ops q.1).norm)
    (q.2.2.map (U.ops q.1).norm)) (E2 U) (encPair U.eL U.eL) := rDivMod_pl c2_par c2_xs c2_ys c2_hw
theorem pDiv_inO : PL (Φ2 U) (fun q => rDiv (U.ops q.1) (q.2.1.map (U.ops q.1).norm)
    (q.2.2.map (U.ops q.1).norm)) (E2 U) U.eL := rDiv_pl c2_par c2_xs c2_ys c2_hw
theorem pMod_inO : PL (Φ2 U) (fun q => rMod (U.ops q.1) (q.2.1.map (U.ops q.1).norm)
    (q.2.2.map (U.ops q.1).norm)) (E2 U) U.eL := rMod_pl c2_par c2_xs c2_ys c2_hw
theorem pGcd_inO : PL (Φ2 U) (fun q => rGcd (U.ops q.1) (q.2.1.map (U.ops q.1).norm)
    (q.2.2.map (U.ops q.1).norm)) (E2 U) U.eL := rGcd_pl c2_par c2_xs c2_ys c2_hw
theorem pTrim_inO : PL (Φ1 U) (fun q => rTrim (U.ops q.1) (q.2.map (U.ops q.1).norm)) (E1 U) U.eL :=
  rTrim_pl c1_par c1_xs c1_hw
theorem pDeg_inO : PL (Φ1 U) (fun q => rDeg (U.ops q.1) (q.2.map (U.ops q.1).norm)) (E1 U) Turing.MultiTapeTM.encNat :=
  rDeg_pl c1_par c1_xs c1_hw
theorem pMonic_inO : PL (Φ1 U) (fun q => rMonic (U.ops q.1) (q.2.map (U.ops q.1).norm)) (E1 U)
    U.eL := rMonic_pl c1_par c1_xs c1_hw
theorem pDeriv_inO : PL (Φ1 U) (fun q => rDeriv (U.ops q.1) (q.2.map (U.ops q.1).norm)) (E1 U)
    U.eL := rDeriv_pl c1_par c1_xs c1_hw
theorem pFromRoots_inO : PL (Φ1 U) (fun q => rFromRoots (U.ops q.1) (q.2.map (U.ops q.1).norm))
    (E1 U) U.eL := rFromRoots_pl c1_par c1_xs c1_hw
theorem pEval_inO : PL (fun q : U.Par × List U.R × U.R => U.w q.1 * (q.2.1.length + 1))
    (fun q => rEval (U.ops q.1) (q.2.1.map (U.ops q.1).norm) ((U.ops q.1).norm q.2.2))
    (encPair U.encPar (encPair U.eL U.encR)) U.encR := by
  have hp : PL (fun q : U.Par × List U.R × U.R => U.w q.1 * (q.2.1.length + 1)) (fun q => q.1)
    (encPair U.encPar (encPair U.eL U.encR)) U.encPar := PL.fst' PL.id
  have hw0 : ∀ q : U.Par × List U.R × U.R, U.w q.1 ≤ U.w q.1 * (q.2.1.length + 1) := fun q =>
    Nat.le_mul_of_pos_right _ (by omega)
  exact rEval_pl hp (mapNormC hp (PL.fst' (PL.snd' PL.id)) fun _ => le_rfl)
    (normC hp (PL.snd' (PL.snd' PL.id)) hw0) fun q => by rw [List.length_map]
theorem pScale_inO : PL (fun q : U.Par × U.R × List U.R => U.w q.1 * (q.2.2.length + 1))
    (fun q => rScale (U.ops q.1) ((U.ops q.1).norm q.2.1) (q.2.2.map (U.ops q.1).norm))
    (encPair U.encPar (encPair U.encR U.eL)) U.eL := by
  have hp : PL (fun q : U.Par × U.R × List U.R => U.w q.1 * (q.2.2.length + 1)) (fun q => q.1)
    (encPair U.encPar (encPair U.encR U.eL)) U.encPar := PL.fst' PL.id
  have hw0 : ∀ q : U.Par × U.R × List U.R, U.w q.1 ≤ U.w q.1 * (q.2.2.length + 1) := fun q =>
    Nat.le_mul_of_pos_right _ (by omega)
  exact rScale_pl hp (normC hp (PL.fst' (PL.snd' PL.id)) hw0)
    (mapNormC hp (PL.snd' (PL.snd' PL.id)) fun _ => le_rfl) fun q => by rw [List.length_map]
theorem pPowMod_inO : PL (fun q : U.Par × List U.R × ℕ × List U.R =>
      U.w q.1 * (q.2.1.length + q.2.2.2.length + 1))
    (fun q => rPowMod (U.ops q.1) (q.2.1.map (U.ops q.1).norm) q.2.2.1 (q.2.2.2.map (U.ops q.1).norm))
    (encPair U.encPar (encPair U.eL (encPair Turing.MultiTapeTM.encNat U.eL))) U.eL := by
  let S := fun q : U.Par × List U.R × ℕ × List U.R => U.w q.1 * (q.2.1.length + q.2.2.2.length + 1)
  have hp : PL S (fun q => q.1) (encPair U.encPar (encPair U.eL (encPair Turing.MultiTapeTM.encNat U.eL))) U.encPar :=
    PL.fst' PL.id
  exact rPowMod_pl hp
    (mapNormC hp (PL.fst' (PL.snd' PL.id)) fun _ => Nat.mul_le_mul_left _ (by omega))
    (PL.fst' (PL.snd' (PL.snd' PL.id)))
    (mapNormC hp (PL.snd' (PL.snd' (PL.snd' PL.id))) fun _ => Nat.mul_le_mul_left _ (by omega))
    fun q => by rw [List.length_map, List.length_map]
end Canon
end HypRecov.IMPL

end
section
set_option linter.dupNamespace false
set_option linter.unusedSectionVars false
namespace HypRecov.IMPL.SYN
open HypRecov.IMPL HypRecov.LA HypRecov.PADE FOps Polynomial
abbrev EState (R : Type) := Bool × List R × List R × List R × List R
section Defs
variable {R : Type} (O : FOps R)
def monoR (N : ℕ) : List R := List.replicate N O.zero ++ [O.one]
def rEeaCont (K : ℕ) (r0 r1 t0 t1 : List R) : EState R :=
  (false, r1, rTrim O (rDivMod O r0 r1).2, t1,
    (rTrim O (rSub O t0 (rMul O (rTrim O (rDivMod O r0 r1).1) t1))).take (2 * K + 1))
def rEeaStep (K : ℕ) (s : EState R) (_ : Bool) : EState R :=
  if s.1 then s
  else if (rTrim O s.2.2.1).length ≤ K then (true, s.2)
  else rEeaCont O K s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2
def rEeaInit (K : ℕ) (s : List R) : EState R :=
  (false, monoR O (2 * K), rTrim O (s.take (2 * K)), [], [O.one])
def rEeaFold (K : ℕ) (s : List R) : EState R :=
  (List.replicate (2 * K + 2) true).foldl (rEeaStep O K) (rEeaInit O K s)
def rPadeFin (K : ℕ) (t1 : List R) : Option (List R) :=
  if !(O.eqb (t1.getD 0 O.zero) O.zero) && decide ((rTrim O t1).length ≤ K + 1) then
    some ((rTrim O (rScale O (O.inv (t1.getD 0 O.zero)) t1)).take (K + 1))
  else none
def rPadeLam (K : ℕ) (s : List R) : Option (List R) :=
  if (rEeaFold O K s).1 then rPadeFin O K (rEeaFold O K s).2.2.2.2 else none
def rPadeOmega (K : ℕ) (s lam : List R) : List R := (rMul O lam s).take K
def rPadeCoef (K : ℕ) (s lam : List R) (x : R) : R :=
  O.mul (O.mul (O.neg (O.norm x)) (rEval O (rPadeOmega O K s lam) (O.inv (O.norm x))))
    (O.inv (rEval O (rDeriv O lam) (O.inv (O.norm x))))
end Defs
section Facts
variable {R : Type} (O : FOps R)
theorem rEea_done (K : ℕ) (n : ℕ) (st : List R × List R × List R × List R) :
    (List.replicate n true).foldl (rEeaStep O K) (true, st) = (true, st) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, List.foldl_cons]; exact ih
theorem rPadeLam_length (K : ℕ) (s l : List R) (h : rPadeLam O K s = some l) : l.length ≤ K + 1 := by
  unfold rPadeLam rPadeFin at h
  split_ifs at h with h1 h2
  cases h
  exact List.length_take_le _ _
end Facts
section Field
variable {F : Type} [Field F] [DecidableEq F]
theorem monoR_field (N : ℕ) : monoR (fieldOps F) N = monoList N := rfl
theorem rEeaCont_field (K : ℕ) (r0 r1 t0 t1 : List F) :
    rEeaCont (fieldOps F) K r0 r1 t0 t1 = (false, r1, pTrim (pDivMod r0 r1).2, t1,
      (pTrim (pSub t0 (pMul (pTrim (pDivMod r0 r1).1) t1))).take (2 * K + 1)) := by
  simp only [rEeaCont, rTrim_field, rDivMod_field, rSub_field, rMul_field]
def eeaOut {R : Type} (st : EState R) : Option (List R) := if st.1 then some st.2.2.2.2 else none
theorem rEea_field (K : ℕ) (S : F[X]) : ∀ (n : ℕ) (r0 r1 t0 t1 : List F),
    Inv K (2 * K) S (toPoly r0) (toPoly r1) (toPoly t0) (toPoly t1) →
    eeaOut ((List.replicate n true).foldl (rEeaStep (fieldOps F) K) (false, r0, r1, t0, t1)) =
      (eeaLoop K n r0 r1 t0 t1).map Prod.snd := by
  intro n
  induction n with
  | zero => intro r0 r1 t0 t1 _; rfl
  | succ n ih =>
    intro r0 r1 t0 t1 hI
    rw [List.replicate_succ, List.foldl_cons]
    by_cases hstop : (pTrim r1).length ≤ K
    · have hs : rEeaStep (fieldOps F) K (false, r0, r1, t0, t1) true = (true, r0, r1, t0, t1) := by
        simp only [rEeaStep, rTrim_field, hstop, if_true, Bool.false_eq_true, if_false]
      rw [hs, rEea_done]
      simp [eeaOut, eeaLoop, hstop]
    · have hK : (K : WithBot ℕ) ≤ (toPoly r1).degree := by
        have := (length_pTrim_le_iff r1 K).not.mp hstop
        exact not_lt.mp this
      have hI' := hI.step hK
      set qr := pDivMod r0 r1 with hqr
      have hI'' : Inv K (2 * K) S (toPoly r1) (toPoly (pTrim qr.2)) (toPoly t1)
          (toPoly (pTrim (pSub t0 (pMul (pTrim qr.1) t1)))) := by
        simpa [hqr, (pDivMod_spec r0 r1).1, (pDivMod_spec r0 r1).2] using hI'
      have hcap : (pTrim (pSub t0 (pMul (pTrim qr.1) t1))).take (2 * K + 1) =
          pTrim (pSub t0 (pMul (pTrim qr.1) t1)) := by
        apply List.take_of_length_le
        rw [length_pTrim_le_iff]
        have hnd := hI''.nd
        rw [toPoly_pTrim] at hnd
        refine (degree_le_natDegree).trans_lt ?_
        exact_mod_cast (by omega : (toPoly (pSub t0 (pMul (pTrim qr.1) t1))).natDegree <
          2 * K + 1)
      have hs : rEeaStep (fieldOps F) K (false, r0, r1, t0, t1) true =
          (false, r1, pTrim qr.2, t1, pTrim (pSub t0 (pMul (pTrim qr.1) t1))) := by
        simp only [rEeaStep, rTrim_field, hstop, if_false, Bool.false_eq_true]
        rw [rEeaCont_field, hcap]
      rw [hs, ih _ _ _ _ hI'', eeaLoop, if_neg hstop]
theorem eea_init_inv (K : ℕ) (s : List F) :
    Inv K (2 * K) (toPoly (s.take (2 * K))) (toPoly (monoList (2 * K) : List F))
      (toPoly (pTrim (s.take (2 * K)))) (toPoly ([] : List F)) (toPoly [(1 : F)]) := by
  rw [toPoly_monoList, toPoly_pTrim]
  refine ⟨⟨1, 0, by simp, by simp, Or.inl (by simp)⟩, ?_, ?_, ?_, ?_⟩
  · rw [degree_X_pow]
    refine (degree_toPoly_lt _).trans_le ?_
    exact_mod_cast (List.length_take_le _ _)
  · simp
  · simp
  · simp; omega
theorem rPadeFin_field (K : ℕ) (t1 : List F) :
    rPadeFin (fieldOps F) K t1 = (let a := t1.getD 0 0
      if a ≠ 0 ∧ (pTrim t1).length ≤ K + 1 then some (pTrim (pScale a⁻¹ t1)) else none) := by
  unfold rPadeFin
  simp only [rTrim_field, rScale_field]
  change (if (!decide (t1.getD 0 0 = 0) && decide ((pTrim t1).length ≤ K + 1)) = true then
    some ((pTrim (pScale (t1.getD 0 0)⁻¹ t1)).take (K + 1)) else none) = _
  by_cases h1 : t1.getD 0 0 = 0
  · simp only [h1, decide_true, Bool.not_true, Bool.false_and, Bool.false_eq_true, if_false, ne_eq,
      not_true_eq_false, false_and]
  · by_cases h2 : (pTrim t1).length ≤ K + 1
    · simp only [h1, h2, decide_false, Bool.not_false, decide_true, Bool.and_self, if_true,
        ne_eq, not_false_eq_true, and_self]
      congr 1
      apply List.take_of_length_le
      rw [length_pTrim_le_iff, toPoly_pScale, degree_C_mul (inv_ne_zero h1)]
      exact (length_pTrim_le_iff t1 (K + 1)).mp h2
    · simp [h2]
theorem rPadeLam_field (K : ℕ) (s : List F) : rPadeLam (fieldOps F) K s = padeLam K s := by
  have key := rEea_field K (toPoly (s.take (2 * K))) (2 * K + 2) _ _ _ _ (eea_init_inv K s)
  have hinit : rEeaInit (fieldOps F) K s =
      (false, monoList (2 * K), pTrim (s.take (2 * K)), [], [1]) := by
    simp only [rEeaInit, monoR_field, rTrim_field]; rfl
  unfold rPadeLam padeLam
  rw [rEeaFold, hinit]
  revert key
  generalize (List.replicate (2 * K + 2) true).foldl (rEeaStep (fieldOps F) K)
    (false, monoList (2 * K), pTrim (s.take (2 * K)), [], [1]) = st
  intro key
  rcases hL : eeaLoop K (2 * K + 2) (monoList (2 * K)) (pTrim (List.take (2 * K) s)) [] [1] with
    _ | ⟨r, t⟩
  · rw [hL] at key
    simp only [eeaOut, Option.map_none] at key
    split_ifs at key with h
    simp [h]
  · rw [hL] at key
    simp only [eeaOut, Option.map_some] at key
    split_ifs at key with h
    cases key
    simp only [h, if_true]
    exact rPadeFin_field K _
theorem rPadeOmega_field (K : ℕ) (s lam : List F) :
    rPadeOmega (fieldOps F) K s lam = padeOmega K s lam := by
  rw [rPadeOmega, rMul_field]; rfl
theorem rPadeCoef_field (K : ℕ) (s lam : List F) (x : F) :
    rPadeCoef (fieldOps F) K s lam x = padeCoef K s lam x := by
  unfold rPadeCoef padeCoef
  rw [rPadeOmega_field, rEval_field, rDeriv_field, rEval_field, div_eq_mul_inv]
  rfl
end Field
section Map
variable {R₁ R₂ : Type} {O₁ : FOps R₁} {O₂ : FOps R₂} {h : R₁ → R₂} (hh : O₁.Hom O₂ h)
include hh
def stMap (h : R₁ → R₂) (st : EState R₁) : EState R₂ :=
  (st.1, st.2.1.map h, st.2.2.1.map h, st.2.2.2.1.map h, st.2.2.2.2.map h)
theorem rEeaStep_map (K : ℕ) (st : EState R₁) (b : Bool) :
    rEeaStep O₂ K (stMap h st) b = stMap h (rEeaStep O₁ K st b) := by
  obtain ⟨d, r0, r1, t0, t1⟩ := st
  unfold rEeaStep
  cases d
  · simp only [stMap, Bool.false_eq_true, if_false, rTrim_map hh, List.length_map]
    split_ifs
    · rfl
    · simp only [rEeaCont, rDivMod_map hh, rTrim_map hh, rMul_map hh, rSub_map hh, List.map_take]
  · rfl
theorem monoR_map (N : ℕ) : monoR O₂ N = (monoR O₁ N).map h := by
  simp [monoR, hh.zero, hh.one]
theorem rEeaFold_map (K : ℕ) (s : List R₁) :
    rEeaFold O₂ K (s.map h) = stMap h (rEeaFold O₁ K s) := by
  unfold rEeaFold
  have hi : rEeaInit O₂ K (s.map h) = stMap h (rEeaInit O₁ K s) := by
    simp only [rEeaInit, stMap, monoR_map hh, ← List.map_take, rTrim_map hh, List.map_nil,
      List.map_cons, hh.one]
  rw [hi]
  have := foldl_map_hom' (stMap h) id (rEeaStep O₁ K) (rEeaStep O₂ K)
    (fun st b => rEeaStep_map hh K st b) (List.replicate (2 * K + 2) true) (rEeaInit O₁ K s)
  simpa using this
theorem rPadeFin_map (K : ℕ) (t1 : List R₁) :
    rPadeFin O₂ K (t1.map h) = (rPadeFin O₁ K t1).map (List.map h) := by
  unfold rPadeFin
  rw [getD_map_hom hh, ← hh.zero, hh.eqb, rTrim_map hh, List.length_map, ← hh.inv,
    rScale_map hh, rTrim_map hh, ← List.map_take]
  split_ifs <;> rfl
theorem rPadeLam_map (K : ℕ) (s : List R₁) :
    rPadeLam O₂ K (s.map h) = (rPadeLam O₁ K s).map (List.map h) := by
  unfold rPadeLam
  rw [rEeaFold_map hh]
  simp only [stMap]
  by_cases hc : (rEeaFold O₁ K s).1 <;> simp [hc, rPadeFin_map hh]
theorem rPadeOmega_map (K : ℕ) (s lam : List R₁) :
    rPadeOmega O₂ K (s.map h) (lam.map h) = (rPadeOmega O₁ K s lam).map h := by
  rw [rPadeOmega, rMul_map hh, ← List.map_take]; rfl
theorem rPadeCoef_map (K : ℕ) (s lam : List R₁) (x : R₁) :
    rPadeCoef O₂ K (s.map h) (lam.map h) (h x) = h (rPadeCoef O₁ K s lam x) := by
  unfold rPadeCoef
  rw [rPadeOmega_map hh, ← hh.norm, ← hh.inv, rEval_map hh, rDeriv_map hh, rEval_map hh, ← hh.neg,
    ← hh.mul, ← hh.inv, ← hh.mul]
end Map
section Valid
variable {R : Type} {O : FOps R} {P : R → Prop} (hc : O.Closed P)
include hc
theorem rEval_valid (l : List R) (x : R) : P (rEval O l x) := by
  unfold rEval
  refine foldl_inv P _ _ _ hc.zero (fun s a ha hs => ?_)
  rw [List.mem_reverse] at ha
  obtain ⟨b, -, rfl⟩ := List.mem_map.1 ha
  exact hc.add _ _ (hc.norm _) (hc.mul _ _ (hc.norm _) hs)
theorem rPadeLam_valid (K : ℕ) (s l : List R) (h : rPadeLam O K s = some l) : ∀ e ∈ l, P e := by
  unfold rPadeLam rPadeFin at h
  split_ifs at h
  cases h
  intro e he
  exact rTrim_valid hc _ e (List.mem_of_mem_take he)
theorem rPadeCoef_valid (K : ℕ) (s lam : List R) (x : R) : P (rPadeCoef O K s lam x) :=
  hc.mul _ _ (hc.mul _ _ (hc.neg _ (hc.norm _)) (rEval_valid hc _ _))
    (hc.inv _ (rEval_valid hc _ _))
theorem rPadeLam_renorm (K : ℕ) (s : List R) : rPadeLam O K (s.map O.norm) = rPadeLam O K s := by
  unfold rPadeLam rEeaFold rEeaInit
  rw [← List.map_take, rTrim_renorm hc]
theorem rDeriv_renorm (l : List R) : rDeriv O (l.map O.norm) = rDeriv O l := by
  unfold rDeriv; rw [hc.map_norm_norm]
theorem rPadeCoef_renorm (K : ℕ) (s lam : List R) (x : R) :
    rPadeCoef O K (s.map O.norm) (lam.map O.norm) (O.norm x) = rPadeCoef O K s lam x := by
  unfold rPadeCoef rPadeOmega
  rw [rMul_renorm hc, rDeriv_renorm hc, hc.norm_norm]
end Valid
section Sem
variable {R K : Type} [Field K] [DecidableEq K] {O : FOps R} {v : K → R} {mk : R → K}
  (hh : (fieldOps K).Hom O v) (hvm : ∀ r, v (mk r) = O.norm r)
include hh hvm
theorem sem_padeLam (N : ℕ) (s : List R) :
    (padeLam N (s.map mk)).map (List.map v) = rPadeLam O N (s.map O.norm) := by
  rw [← lift_map hvm s, rPadeLam_map hh, rPadeLam_field]
theorem sem_padeCoef (N : ℕ) (s lam : List R) (x : R) :
    v (padeCoef N (s.map mk) (lam.map mk) (mk x)) =
      rPadeCoef O N (s.map O.norm) (lam.map O.norm) (O.norm x) := by
  rw [← lift_map hvm s, ← lift_map hvm lam, ← hvm, rPadeCoef_map hh, rPadeCoef_field]
theorem sem_padeOmega (N : ℕ) (s lam : List R) :
    (padeOmega N (s.map mk) (lam.map mk)).map v = rPadeOmega O N (s.map O.norm) (lam.map O.norm) := by
  rw [← lift_map hvm s, ← lift_map hvm lam, rPadeOmega_map hh, rPadeOmega_field]
end Sem
end HypRecov.IMPL.SYN

end
section
set_option linter.dupNamespace false
set_option linter.unusedSectionVars false
namespace HypRecov.IMPL.SYN
open HypRecov.IMPL FOps
section Defs
variable {R : Type} (O : FOps R)
def rTrStep (f : List R) (st : List R × List R) : List R × List R :=
  (rAdd O st.1 st.2, if (rTrim O f).isEmpty then [] else rMod O (rMul O st.2 st.2) f)
def rTrMod (D : ℕ) (f : List R) (b : R) : List R :=
  ((List.replicate D true).foldl (fun st _ => rTrStep O f st) ([], rMod O [O.zero, b] f)).1
def rSplitH (D : ℕ) (b : R) (f : List R) : List R := rGcd O f (rTrMod O D f b)
def rSplitQ (D : ℕ) (b : R) (f : List R) : List R := rTrim O (rDiv O f (rSplitH O D b f))
def rKeep (l : List R) : List (List R) := if rDeg O l = 0 then [] else [l]
def rSplitOne (D : ℕ) (b : R) (f : List R) : List (List R) :=
  rKeep O (rSplitH O D b f) ++ rKeep O (rSplitQ O D b f)
def tot (fs : List (List R)) : ℕ := (fs.map fun f => f.length + 1).sum
def rCapStep (B : ℕ) (s : List (List R) × ℕ) (f : List R) : List (List R) × ℕ :=
  if s.2 + (f.length + 1) ≤ B then (s.1 ++ [f], s.2 + (f.length + 1)) else s
def rCap (B : ℕ) (fs : List (List R)) : List (List R) := (fs.foldl (rCapStep B) ([], 0)).1
def rFlatSplit (D : ℕ) (b : R) (fs : List (List R)) : List (List R) :=
  fs.foldl (fun acc f => acc ++ rSplitOne O D b f) []
def rRound (D B : ℕ) (g : R) (s : R × List (List R)) : R × List (List R) :=
  (O.mul s.1 g, rCap B (rFlatSplit O D s.1 s.2))
def rRoundStep (D B : ℕ) (g : R) (s : R × List (List R)) (_ : Bool) : R × List (List R) :=
  rRound O D B g s
def rInitF (P : List R) : List (List R) := rKeep O (rTrim O P)
def rSplitAllG (D nb : ℕ) (g : R) (P : List R) : List (List R) :=
  ((List.replicate nb true).foldl (rRoundStep O D (3 * P.length + 3) (O.norm g))
    (O.one, rInitF O P)).2
def rLinRoot (g : List R) : R := O.mul (O.neg (g.getD 0 O.zero)) (O.inv (g.getD 1 O.zero))
def rAllDeg1 (fs : List (List R)) : Bool := fs.foldl (fun a h => a && decide (rDeg O h = 1)) true
def rRootsTrG (D nb : ℕ) (g : R) (P : List R) : Option (List R) :=
  if rAllDeg1 O (rSplitAllG O D nb g P) && decide ((rSplitAllG O D nb g P).length ≤ P.length)
  then some ((rSplitAllG O D nb g P).map (rLinRoot O)) else none
end Defs
section Map
variable {R₁ R₂ : Type} {O₁ : FOps R₁} {O₂ : FOps R₂} {h : R₁ → R₂} (hh : O₁.Hom O₂ h)
include hh
theorem rTrStep_map (f : List R₁) (st : List R₁ × List R₁) :
    rTrStep O₂ (f.map h) (st.1.map h, st.2.map h) =
      ((rTrStep O₁ f st).1.map h, (rTrStep O₁ f st).2.map h) := by
  simp only [rTrStep, rAdd_map hh, rTrim_map hh, List.isEmpty_map, rMul_map hh, rMod_map hh]
  split_ifs <;> rfl
theorem rTrMod_map (D : ℕ) (f : List R₁) (b : R₁) :
    rTrMod O₂ D (f.map h) (h b) = (rTrMod O₁ D f b).map h := by
  unfold rTrMod
  have h0 : rMod O₂ [O₂.zero, h b] (f.map h) = (rMod O₁ [O₁.zero, b] f).map h := by
    rw [← rMod_map hh]; simp [hh.zero]
  rw [h0]
  have := foldl_map_hom' (fun s : List R₁ × List R₁ => (s.1.map h, s.2.map h)) id
    (fun st _ => rTrStep O₁ f st) (fun st _ => rTrStep O₂ (f.map h) st)
    (fun s a => rTrStep_map hh f s) (List.replicate D true) ([], rMod O₁ [O₁.zero, b] f)
  rw [List.map_id] at this
  simp only [List.map_nil] at this
  rw [this]
theorem rSplitH_map (D : ℕ) (b : R₁) (f : List R₁) :
    rSplitH O₂ D (h b) (f.map h) = (rSplitH O₁ D b f).map h := by
  rw [rSplitH, rTrMod_map hh, rGcd_map hh, rSplitH]
theorem rSplitQ_map (D : ℕ) (b : R₁) (f : List R₁) :
    rSplitQ O₂ D (h b) (f.map h) = (rSplitQ O₁ D b f).map h := by
  rw [rSplitQ, rSplitH_map hh, rDiv_map hh, rTrim_map hh, rSplitQ]
theorem rKeep_map (l : List R₁) : rKeep O₂ (l.map h) = (rKeep O₁ l).map (List.map h) := by
  unfold rKeep; rw [rDeg_map hh]; split_ifs <;> rfl
theorem rSplitOne_map (D : ℕ) (b : R₁) (f : List R₁) :
    rSplitOne O₂ D (h b) (f.map h) = (rSplitOne O₁ D b f).map (List.map h) := by
  rw [rSplitOne, rSplitH_map hh, rSplitQ_map hh, rKeep_map hh, rKeep_map hh, rSplitOne,
    List.map_append]
omit hh in
theorem rCap_map (B : ℕ) (fs : List (List R₁)) :
    rCap B (fs.map (List.map h)) = (rCap B fs).map (List.map h) := by
  unfold rCap
  have := foldl_map_hom' (fun s : List (List R₁) × ℕ => (s.1.map (List.map h), s.2)) (List.map h)
    (rCapStep B) (rCapStep B) (fun s a => by
      simp only [rCapStep, List.length_map]
      split_ifs <;> simp) fs ([], 0)
  simp only [List.map_nil] at this
  rw [this]
theorem rFlatSplit_map (D : ℕ) (b : R₁) (fs : List (List R₁)) :
    rFlatSplit O₂ D (h b) (fs.map (List.map h)) = (rFlatSplit O₁ D b fs).map (List.map h) := by
  unfold rFlatSplit
  have := foldl_map_hom' (List.map (List.map h)) (List.map h)
    (fun acc f => acc ++ rSplitOne O₁ D b f) (fun acc f => acc ++ rSplitOne O₂ D (h b) f)
    (fun s a => by simp only [rSplitOne_map hh, List.map_append]) fs []
  simpa using this
theorem rInitF_map (P : List R₁) : rInitF O₂ (P.map h) = (rInitF O₁ P).map (List.map h) := by
  rw [rInitF, rTrim_map hh, rKeep_map hh, rInitF]
theorem rSplitAllG_map (D nb : ℕ) (g : R₁) (P : List R₁) :
    rSplitAllG O₂ D nb (h g) (P.map h) = (rSplitAllG O₁ D nb g P).map (List.map h) := by
  unfold rSplitAllG
  rw [List.length_map, ← hh.norm, rInitF_map hh, ← hh.one]
  have := foldl_map_hom' (fun s : R₁ × List (List R₁) => (h s.1, s.2.map (List.map h))) id
    (rRoundStep O₁ D (3 * P.length + 3) (O₁.norm g))
    (rRoundStep O₂ D (3 * P.length + 3) (h (O₁.norm g)))
    (fun s a => by
      simp only [rRoundStep, rRound, rFlatSplit_map hh, rCap_map, hh.mul])
    (List.replicate nb true) (O₁.one, rInitF O₁ P)
  rw [List.map_id] at this
  rw [this]
theorem rLinRoot_map (l : List R₁) : rLinRoot O₂ (l.map h) = h (rLinRoot O₁ l) := by
  simp only [rLinRoot, getD_map_hom hh, hh.mul, hh.neg, hh.inv]
theorem rAllDeg1_map (fs : List (List R₁)) : rAllDeg1 O₂ (fs.map (List.map h)) = rAllDeg1 O₁ fs := by
  unfold rAllDeg1
  have := foldl_map_hom' (id : Bool → Bool) (List.map h)
    (fun a l => a && decide (rDeg O₁ l = 1)) (fun a l => a && decide (rDeg O₂ l = 1))
    (fun s a => by simp only [rDeg_map hh, id]) fs true
  simpa using this
theorem rRootsTrG_map (D nb : ℕ) (g : R₁) (P : List R₁) :
    rRootsTrG O₂ D nb (h g) (P.map h) = (rRootsTrG O₁ D nb g P).map (List.map h) := by
  unfold rRootsTrG
  rw [rSplitAllG_map hh, rAllDeg1_map hh, List.length_map, List.length_map, List.map_map]
  split_ifs
  · simp only [Option.map_some, List.map_map]
    congr 1
    apply List.map_congr_left
    intro l _
    simp only [Function.comp_apply, rLinRoot_map hh]
  · rfl
end Map
section Valid
variable {R : Type} {O : FOps R} {P : R → Prop} (hc : O.Closed P)
include hc
theorem rSplitAllG_renorm (D nb : ℕ) (g : R) (Q : List R) :
    rSplitAllG O D nb (O.norm g) (Q.map O.norm) = rSplitAllG O D nb g Q := by
  unfold rSplitAllG rInitF
  rw [rTrim_renorm hc, List.length_map, hc.norm_norm]
theorem rRootsTrG_renorm (D nb : ℕ) (g : R) (Q : List R) :
    rRootsTrG O D nb (O.norm g) (Q.map O.norm) = rRootsTrG O D nb g Q := by
  unfold rRootsTrG
  rw [rSplitAllG_renorm hc, List.length_map]
theorem rRootsTrG_valid (D nb : ℕ) (g : R) (Q : List R) (l : List R)
    (hl : rRootsTrG O D nb g Q = some l) : ∀ e ∈ l, P e := by
  obtain ⟨Q', hQ⟩ := exists_lift hc Q
  rw [← rRootsTrG_renorm hc, ← hQ,
    show O.norm g = ((⟨O.norm g, hc.norm g⟩ : {r // P r}) : R) from rfl,
    rRootsTrG_map (hom_restrict O P hc)] at hl
  obtain ⟨l', -, rfl⟩ := Option.map_eq_some_iff.1 hl
  intro e he
  obtain ⟨e', -, rfl⟩ := List.mem_map.1 he
  exact e'.2
end Valid
section Len
variable {R : Type} (O : FOps R)
theorem tot_append (a b : List (List R)) : tot (a ++ b) = tot a + tot b := by
  simp [tot, List.map_append, List.sum_append]
theorem tot_cons (f : List R) (fs : List (List R)) : tot (f :: fs) = f.length + 1 + tot fs := by
  simp [tot]
theorem tot_nil : tot ([] : List (List R)) = 0 := rfl
theorem length_le_tot (fs : List (List R)) : fs.length ≤ tot fs := by
  induction fs with
  | nil => simp [tot]
  | cons f fs ih => rw [tot_cons, List.length_cons]; omega
theorem le_tot_of_mem {fs : List (List R)} {f : List R} (h : f ∈ fs) : f.length + 1 ≤ tot fs := by
  induction fs with
  | nil => simp at h
  | cons a fs ih =>
    rw [tot_cons]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := ih h; omega
theorem rTrStep_len (f : List R) (st : List R × List R) (h1 : st.1.length ≤ f.length + 2)
    (h2 : st.2.length ≤ f.length + 2) :
    (rTrStep O f st).1.length ≤ f.length + 2 ∧ (rTrStep O f st).2.length ≤ f.length + 2 := by
  unfold rTrStep
  refine ⟨by rw [length_rAdd]; omega, ?_⟩
  split_ifs with hf
  · simp
  · have := length_rMod_le' O (rMul O st.2 st.2) f hf; dsimp only; omega
theorem rTrMod_fold_len (f : List R) (L : List Bool) (st : List R × List R)
    (h1 : st.1.length ≤ f.length + 2) (h2 : st.2.length ≤ f.length + 2) :
    (L.foldl (fun st _ => rTrStep O f st) st).1.length ≤ f.length + 2 ∧
      (L.foldl (fun st _ => rTrStep O f st) st).2.length ≤ f.length + 2 := by
  induction L generalizing st with
  | nil => exact ⟨h1, h2⟩
  | cons a L ih =>
    rw [List.foldl_cons]
    exact ih _ (rTrStep_len O f st h1 h2).1 (rTrStep_len O f st h1 h2).2
theorem length_rMod_init (f : List R) (b : R) : (rMod O [O.zero, b] f).length ≤ f.length + 2 := by
  have := length_rMod_le O [O.zero, b] f
  simp only [List.length_cons, List.length_nil] at this
  omega
theorem length_rTrMod_le (D : ℕ) (f : List R) (b : R) : (rTrMod O D f b).length ≤ f.length + 2 := by
  unfold rTrMod
  exact (rTrMod_fold_len O f _ ([], rMod O [O.zero, b] f) (by simp only [List.length_nil]; omega)
    (length_rMod_init O f b)).1
theorem length_rGcd_le (a b : List R) : (rGcd O a b).length ≤ max a.length b.length := by
  unfold rGcd
  refine (length_rMonic_le O _).trans ?_
  exact (rGcd_fold_len O (O.zero :: b) (max a.length b.length) _ (by simp) (by simp)).1
theorem length_rSplitH_le (D : ℕ) (b : R) (f : List R) : (rSplitH O D b f).length ≤ f.length + 2 := by
  unfold rSplitH
  have := length_rGcd_le O f (rTrMod O D f b)
  have := length_rTrMod_le O D f b
  omega
theorem length_rSplitQ_le (D : ℕ) (b : R) (f : List R) : (rSplitQ O D b f).length ≤ f.length := by
  unfold rSplitQ
  exact (length_rTrim_le O _).trans (length_rDiv_le O _ _)
theorem tot_rKeep_le (l : List R) : tot (rKeep O l) ≤ l.length + 1 := by
  unfold rKeep; split_ifs <;> simp [tot]
theorem tot_rSplitOne_le (D : ℕ) (b : R) (f : List R) :
    tot (rSplitOne O D b f) ≤ 2 * f.length + 4 := by
  rw [rSplitOne, tot_append]
  have := tot_rKeep_le O (rSplitH O D b f)
  have := tot_rKeep_le O (rSplitQ O D b f)
  have := length_rSplitH_le O D b f
  have := length_rSplitQ_le O D b f
  omega
theorem tot_rFlatSplit_fold (D : ℕ) (b : R) (fs acc : List (List R)) :
    tot (fs.foldl (fun acc f => acc ++ rSplitOne O D b f) acc) ≤ tot acc + 4 * tot fs := by
  induction fs generalizing acc with
  | nil => simp [tot]
  | cons f fs ih =>
    rw [List.foldl_cons]
    refine (ih _).trans ?_
    rw [tot_append, tot_cons]
    have := tot_rSplitOne_le O D b f
    omega
theorem tot_rFlatSplit_le (D : ℕ) (b : R) (fs : List (List R)) :
    tot (rFlatSplit O D b fs) ≤ 4 * tot fs := by
  have := tot_rFlatSplit_fold O D b fs []
  rw [tot_nil] at this; unfold rFlatSplit; omega
theorem rCap_fold_inv (B : ℕ) (fs : List (List R)) (s : List (List R) × ℕ) (hs : s.2 = tot s.1)
    (hB : s.2 ≤ B) :
    (fs.foldl (rCapStep B) s).2 = tot (fs.foldl (rCapStep B) s).1 ∧
      (fs.foldl (rCapStep B) s).2 ≤ B := by
  induction fs generalizing s with
  | nil => exact ⟨hs, hB⟩
  | cons f fs ih =>
    rw [List.foldl_cons]
    apply ih
    · unfold rCapStep; split_ifs
      · simp only [tot_append, tot_cons, tot_nil, hs] <;> omega
      · exact hs
    · unfold rCapStep; split_ifs with h
      · exact h
      · exact hB
theorem tot_rCap_le (B : ℕ) (fs : List (List R)) : tot (rCap B fs) ≤ B := by
  have := rCap_fold_inv B fs ([], 0) rfl (Nat.zero_le _)
  unfold rCap; omega
theorem rCap_fold_sublist (B : ℕ) (fs : List (List R)) (s : List (List R) × ℕ) :
    ∃ t, (fs.foldl (rCapStep B) s).1 = s.1 ++ t ∧ t.Sublist fs := by
  induction fs generalizing s with
  | nil => exact ⟨[], by simp, List.Sublist.slnil⟩
  | cons f fs ih =>
    rw [List.foldl_cons]
    obtain ⟨t, ht, hsub⟩ := ih (rCapStep B s f)
    by_cases hc : s.2 + (f.length + 1) ≤ B
    · have e : rCapStep B s f = (s.1 ++ [f], s.2 + (f.length + 1)) := if_pos hc
      rw [e] at ht ⊢
      exact ⟨f :: t, by simp [ht], hsub.cons_cons f⟩
    · have e : rCapStep B s f = s := if_neg hc
      rw [e] at ht ⊢
      exact ⟨t, ht, hsub.cons f⟩
theorem rCap_sublist (B : ℕ) (fs : List (List R)) : (rCap B fs).Sublist fs := by
  obtain ⟨t, ht, hsub⟩ := rCap_fold_sublist B fs ([], 0)
  unfold rCap; rw [ht]; simpa using hsub
end Len
end HypRecov.IMPL.SYN

end
section
set_option linter.dupNamespace false
set_option linter.unusedSectionVars false
namespace HypRecov.IMPL.SYN
open HypRecov.IMPL HypRecov.LA FOps Polynomial
theorem foldl_const_len {σ α β : Type} (φ : σ → σ) :
    ∀ (l₁ : List α) (l₂ : List β), l₁.length = l₂.length → ∀ s,
      l₁.foldl (fun s _ => φ s) s = l₂.foldl (fun s _ => φ s) s
  | [], [], _, _ => rfl
  | _ :: l₁, _ :: l₂, h, s => by
    simp only [List.foldl_cons]
    exact foldl_const_len φ l₁ l₂ (by simpa using h) _
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
theorem foldl_append_eq_flatMap {α β : Type} (g : α → List β) :
    ∀ (fs : List α) (acc : List β), fs.foldl (fun acc f => acc ++ g f) acc = acc ++ fs.flatMap g
  | [], acc => by simp
  | f :: fs, acc => by
    rw [List.foldl_cons, foldl_append_eq_flatMap g fs, List.flatMap_cons, List.append_assoc]
theorem rFlatSplit_eq {R : Type} (O : FOps R) (D : ℕ) (b : R) (fs : List (List R)) :
    rFlatSplit O D b fs = fs.flatMap (rSplitOne O D b) := by
  unfold rFlatSplit; rw [foldl_append_eq_flatMap]; simp
theorem rCap_fold_id (B : ℕ) {R : Type} :
    ∀ (fs : List (List R)) (acc : List (List R)) (n : ℕ), n + tot fs ≤ B →
      fs.foldl (rCapStep B) (acc, n) = (acc ++ fs, n + tot fs)
  | [], acc, n, _ => by simp [tot]
  | f :: fs, acc, n, h => by
    rw [tot_cons] at h
    rw [List.foldl_cons, rCapStep, if_pos (by omega), rCap_fold_id B fs _ _ (by omega), tot_cons]
    simp only [List.append_assoc, List.singleton_append, List.cons_append]
    congr 1; omega
theorem rCap_id {R : Type} (B : ℕ) (fs : List (List R)) (h : tot fs ≤ B) : rCap B fs = fs := by
  unfold rCap; rw [rCap_fold_id B fs [] 0 (by omega)]; simp
theorem rAllDeg1_eq {R : Type} (O : FOps R) (fs : List (List R)) :
    rAllDeg1 O fs = fs.all fun h => decide (rDeg O h = 1) := by
  unfold rAllDeg1
  suffices ∀ (b : Bool), fs.foldl (fun a h => a && decide (rDeg O h = 1)) b =
      (b && fs.all fun h => decide (rDeg O h = 1)) by simpa using this true
  induction fs with
  | nil => simp
  | cons f fs ih => intro b; rw [List.foldl_cons, ih, List.all_cons, Bool.and_assoc]
section Field
variable {K : Type} [Field K] [DecidableEq K]
theorem trimmed_eq {t t' : List K} (ht : Trimmed t) (ht' : Trimmed t') (h : toPoly t = toPoly t') :
    t = t' := by
  by_cases h0 : toPoly t = 0
  · rw [ht.toPoly_eq_zero_iff.mp h0, ht'.toPoly_eq_zero_iff.mp (h ▸ h0)]
  · have h0' : toPoly t' ≠ 0 := h ▸ h0
    have hne : t ≠ [] := fun e => h0 (by rw [e]; rfl)
    have hne' : t' ≠ [] := fun e => h0' (by rw [e]; rfl)
    have l1 := ht.natDegree
    have l2 := ht'.natDegree
    rw [h] at l1
    have := List.length_pos_iff.mpr hne
    have := List.length_pos_iff.mpr hne'
    exact eq_of_toPoly_eq (by omega) h
theorem pTrim_congr {a b : List K} (h : toPoly a = toPoly b) : pTrim a = pTrim b :=
  trimmed_eq (pTrim_trimmed a) (pTrim_trimmed b) (by rw [toPoly_pTrim, toPoly_pTrim, h])
theorem trimmed_pMonic (a : List K) : Trimmed (pMonic a) := by
  unfold pMonic
  dsimp only
  split_ifs with h
  · left; rfl
  · right
    have hne : pTrim a ≠ [] := by simpa using h
    have hl : (pTrim a).getD ((pTrim a).length - 1) 0 ≠ 0 := by
      rcases pTrim_trimmed a with h' | h'
      · exact absurd h' hne
      · exact h'
    have hlen : (pScale ((pTrim a).getD ((pTrim a).length - 1) 0)⁻¹ (pTrim a)).length =
        (pTrim a).length := by simp [pScale]
    rw [hlen, getD_pScale]
    exact mul_ne_zero (inv_ne_zero hl) hl
theorem trimmed_pGcd (a b : List K) : Trimmed (pGcd a b) := trimmed_pMonic _
theorem pGcd_congr {a a' : List K} (h : toPoly a = toPoly a') (b : List K) :
    pGcd a b = pGcd a' b := by
  classical
  exact trimmed_eq (trimmed_pGcd _ _) (trimmed_pGcd _ _) (by rw [toPoly_pGcd, toPoly_pGcd, h])
theorem pMod_congr {g g' : List K} (h : toPoly g = toPoly g') (f : List K) :
    pMod f g = pMod f g' := by
  unfold pMod pDivMod
  rw [pTrim_congr h]
theorem trMod_congr {f f' : List K} (h : toPoly f = toPoly f') (D : ℕ) (b : K) :
    SYN.trMod D f b = SYN.trMod D f' b := by
  unfold SYN.trMod SYN.trStep
  simp only [pMod_congr h]
theorem pDeg_congr {f f' : List K} (h : toPoly f = toPoly f') : pDeg f = pDeg f' := by
  rw [pDeg_eq, pDeg_eq, h]
theorem linRoot_congr {f f' : List K} (h : toPoly f = toPoly f') :
    SYN.linRoot f = SYN.linRoot f' := by
  unfold SYN.linRoot
  rw [← coeff_toPoly, ← coeff_toPoly, ← coeff_toPoly f', ← coeff_toPoly f', h]
theorem rTrMod_field {f : List K} (hf : ¬(pTrim f).isEmpty) (D : ℕ) (b : K) :
    rTrMod (fieldOps K) D f b = SYN.trMod D f b := by
  unfold rTrMod SYN.trMod
  have hs : (fun st (_ : Bool) => rTrStep (fieldOps K) f st) = fun st _ => SYN.trStep f st := by
    funext st _
    simp only [rTrStep, rTrim_field, hf, if_false, rAdd_field, rMod_field, rMul_field,
      Bool.false_eq_true, SYN.trStep]
  rw [hs, rMod_field, foldl_const_len _ _ (List.range D) (by simp)]
  rfl
def Eqv (f f' : List K) : Prop := toPoly f = toPoly f'
theorem rKeep_field (l : List K) : rKeep (fieldOps K) l = if pDeg l = 0 then [] else [l] := by
  unfold rKeep; rw [rDeg_field]
theorem splitOne_rel (D : ℕ) (b : K) {f f' : List K} (h : Eqv f f') (hf' : toPoly f' ≠ 0) :
    List.Forall₂ Eqv (SYN.splitOne D b f) (rSplitOne (fieldOps K) D b f') := by
  have hne : ¬(pTrim f').isEmpty := by
    rw [List.isEmpty_iff]; exact fun e => hf' ((pTrim_eq_nil_iff f').mp e)
  have ht : SYN.trMod D f b = SYN.trMod D f' b := trMod_congr h D b
  have hg : pGcd f (SYN.trMod D f b) = pGcd f' (SYN.trMod D f' b) := by
    rw [ht]; exact pGcd_congr h _
  have hH : rSplitH (fieldOps K) D b f' = pGcd f' (SYN.trMod D f' b) := by
    rw [rSplitH, rGcd_field, rTrMod_field hne]
  have hQ : rSplitQ (fieldOps K) D b f' = pTrim (pDiv f' (pGcd f' (SYN.trMod D f' b))) := by
    rw [rSplitQ, hH, rDiv_field, rTrim_field]
  have hq : Eqv (pDiv f (pGcd f' (SYN.trMod D f' b))) (pTrim (pDiv f' (pGcd f' (SYN.trMod D f' b)))) := by
    unfold Eqv; rw [toPoly_pTrim, toPoly_pDiv, toPoly_pDiv, h]
  unfold SYN.splitOne rSplitOne
  dsimp only
  rw [hH, hQ, rKeep_field, rKeep_field, hg, pDeg_congr hq]
  have h' : toPoly f = toPoly f' := h
  split_ifs <;> simp [List.forall₂_cons, Eqv, h']
def FInv (P : List K) (fs : List (List K)) : Prop :=
  (∀ f ∈ fs, Trimmed f ∧ 1 ≤ (toPoly f).natDegree) ∧
    (fs.map fun f => (toPoly f).natDegree).sum ≤ (toPoly P).natDegree
theorem keep_inv {l : List K} (hl : Trimmed l) :
    (∀ f ∈ rKeep (fieldOps K) l, Trimmed f ∧ 1 ≤ (toPoly f).natDegree) ∧
      ((rKeep (fieldOps K) l).map fun f => (toPoly f).natDegree).sum ≤ (toPoly l).natDegree := by
  rw [rKeep_field, pDeg_eq]
  split_ifs with h
  · simp
  · refine ⟨fun f hf => ?_, by simp⟩
    rw [List.mem_singleton] at hf; subst hf
    exact ⟨hl, by omega⟩
theorem splitOne_inv (D : ℕ) (b : K) {f : List K} (hf : 1 ≤ (toPoly f).natDegree) :
    (∀ g ∈ rSplitOne (fieldOps K) D b f, Trimmed g ∧ 1 ≤ (toPoly g).natDegree) ∧
      ((rSplitOne (fieldOps K) D b f).map fun g => (toPoly g).natDegree).sum ≤
        (toPoly f).natDegree := by
  have hf0 : toPoly f ≠ 0 := fun e => by rw [e, natDegree_zero] at hf; omega
  have hne : ¬(pTrim f).isEmpty := by
    rw [List.isEmpty_iff]; exact fun e => hf0 ((pTrim_eq_nil_iff f).mp e)
  set h := rSplitH (fieldOps K) D b f with hhdef
  have hH : h = pGcd f (SYN.trMod D f b) := by
    rw [hhdef, rSplitH, rGcd_field, rTrMod_field hne]
  have hQ : rSplitQ (fieldOps K) D b f = pTrim (pDiv f h) := by
    rw [rSplitQ, ← hhdef, rDiv_field, rTrim_field]
  have hth : Trimmed h := by rw [hH]; exact trimmed_pGcd _ _
  have hdvd : toPoly h ∣ toPoly f := by rw [hH]; exact pGcd_dvd_left _ _
  have hh0 : toPoly h ≠ 0 := by
    rw [hH]; intro e; exact hf0 ((pGcd_eq_zero_iff _ _).mp e).1
  have hmul : toPoly h * (toPoly f / toPoly h) = toPoly f := EuclideanDomain.mul_div_cancel' hh0 hdvd
  have hq0 : toPoly f / toPoly h ≠ 0 := by
    intro e; rw [e, mul_zero] at hmul; exact hf0 hmul.symm
  have hdeg : (toPoly h).natDegree + (toPoly (pTrim (pDiv f h))).natDegree = (toPoly f).natDegree := by
    rw [toPoly_pTrim, toPoly_pDiv, ← natDegree_mul hh0 hq0, hmul]
  obtain ⟨a1, a2⟩ := keep_inv hth
  obtain ⟨b1, b2⟩ := keep_inv (pTrim_trimmed (pDiv f h))
  unfold rSplitOne
  rw [← hhdef, hQ]
  refine ⟨fun g hg => ?_, ?_⟩
  · rcases List.mem_append.1 hg with hg | hg
    · exact a1 g hg
    · exact b1 g hg
  · rw [List.map_append, List.sum_append]; omega
theorem flatMap_inv (D : ℕ) (b : K) :
    ∀ (fs : List (List K)), (∀ f ∈ fs, Trimmed f ∧ 1 ≤ (toPoly f).natDegree) →
      (∀ g ∈ fs.flatMap (rSplitOne (fieldOps K) D b), Trimmed g ∧ 1 ≤ (toPoly g).natDegree) ∧
        ((fs.flatMap (rSplitOne (fieldOps K) D b)).map fun g => (toPoly g).natDegree).sum ≤
          (fs.map fun f => (toPoly f).natDegree).sum
  | [], _ => by simp
  | f :: fs, hfs => by
    obtain ⟨s1, s2⟩ := splitOne_inv D b (hfs f (List.mem_cons_self ..)).2
    obtain ⟨t1, t2⟩ := flatMap_inv D b fs (fun g hg => hfs g (List.mem_cons_of_mem _ hg))
    rw [List.flatMap_cons]
    refine ⟨fun g hg => ?_, ?_⟩
    · rcases List.mem_append.1 hg with hg | hg
      · exact s1 g hg
      · exact t1 g hg
    · rw [List.map_append, List.sum_append, List.map_cons, List.sum_cons]; omega
theorem flatMap_rel (D : ℕ) (b : K) :
    ∀ (fs fs' : List (List K)), List.Forall₂ Eqv fs fs' →
      (∀ f ∈ fs', 1 ≤ (toPoly f).natDegree) →
      List.Forall₂ Eqv (fs.flatMap (SYN.splitOne D b)) (fs'.flatMap (rSplitOne (fieldOps K) D b))
  | [], [], _, _ => List.Forall₂.nil
  | f :: fs, f' :: fs', h, hd => by
    rw [List.forall₂_cons] at h
    rw [List.flatMap_cons, List.flatMap_cons]
    have hf0 : toPoly f' ≠ 0 := fun e => by
      have := hd f' (List.mem_cons_self ..); rw [e, natDegree_zero] at this; omega
    exact List.rel_append (splitOne_rel D b h.1 hf0)
      (flatMap_rel D b fs fs' h.2 (fun g hg => hd g (List.mem_cons_of_mem _ hg)))
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
theorem tot_le_of_FInv {P : List K} {fs : List (List K)} (h : FInv P fs) :
    tot fs ≤ 3 * P.length + 3 := by
  have hP := natDegree_toPoly_le P
  suffices tot fs ≤ 3 * (fs.map fun f => (toPoly f).natDegree).sum by have := h.2; omega
  have := h.1
  clear h
  induction fs with
  | nil => simp [tot]
  | cons f fs ih =>
    rw [tot_cons, List.map_cons, List.sum_cons]
    have ih' := ih (fun g hg => this g (List.mem_cons_of_mem _ hg))
    obtain ⟨ht, hd⟩ := this f (List.mem_cons_self ..)
    have hl := ht.natDegree
    omega
theorem length_le_of_FInv {P : List K} {fs : List (List K)} (h : FInv P fs) :
    fs.length ≤ P.length := by
  have hP := natDegree_toPoly_le P
  suffices fs.length ≤ (fs.map fun f => (toPoly f).natDegree).sum by have := h.2; omega
  have hm := h.1
  clear h
  induction fs with
  | nil => simp
  | cons f fs ih =>
    rw [List.length_cons, List.map_cons, List.sum_cons]
    have h1 := ih (fun g hg => hm g (List.mem_cons_of_mem _ hg))
    have h2 := (hm f (List.mem_cons_self ..)).2
    omega
theorem all_rel {fs fs' : List (List K)} (h : List.Forall₂ Eqv fs fs') :
    (fs'.all fun h => decide (rDeg (fieldOps K) h = 1)) = fs.all fun h => pDeg h == 1 := by
  induction h with
  | nil => rfl
  | cons hab _ ih => rw [List.all_cons, List.all_cons, ih, rDeg_field, pDeg_congr hab, beq_eq_decide]
theorem map_rel {fs fs' : List (List K)} (h : List.Forall₂ Eqv fs fs') :
    fs'.map (rLinRoot (fieldOps K)) = fs.map SYN.linRoot := by
  induction h with
  | nil => rfl
  | cons hab _ ih =>
    rename_i a b _ _
    rw [List.map_cons, List.map_cons, ih, linRoot_congr hab]
    unfold rLinRoot SYN.linRoot
    simp [fieldOps, div_eq_mul_inv]
theorem rounds (D : ℕ) (P : List K) (g : K) :
    ∀ (m t : ℕ) (fs fs' : List (List K)), List.Forall₂ Eqv fs fs' → FInv P fs' →
      ((List.replicate m true).foldl (rRoundStep (fieldOps K) D (3 * P.length + 3) g)
        (g ^ t, fs')).1 = g ^ (t + m) ∧
      List.Forall₂ Eqv (((List.range' t m).map (g ^ ·)).foldl
          (fun fs b => fs.flatMap (SYN.splitOne D b)) fs)
        ((List.replicate m true).foldl (rRoundStep (fieldOps K) D (3 * P.length + 3) g)
          (g ^ t, fs')).2 ∧
      FInv P ((List.replicate m true).foldl (rRoundStep (fieldOps K) D (3 * P.length + 3) g)
          (g ^ t, fs')).2
  | 0, t, fs, fs', h, hI => by simpa using ⟨h, hI⟩
  | m + 1, t, fs, fs', h, hI => by
    obtain ⟨i1, i2⟩ := flatMap_inv D (g ^ t) fs' hI.1
    have hI' : FInv P (fs'.flatMap (rSplitOne (fieldOps K) D (g ^ t))) := ⟨i1, i2.trans hI.2⟩
    have hstep : rRoundStep (fieldOps K) D (3 * P.length + 3) g (g ^ t, fs') true =
        (g ^ (t + 1), fs'.flatMap (rSplitOne (fieldOps K) D (g ^ t))) := by
      simp only [rRoundStep, rRound, rFlatSplit_eq, rCap_id _ _ (tot_le_of_FInv hI')]
      rw [pow_succ]; rfl
    have hrel := flatMap_rel D (g ^ t) fs fs' h (fun f hf => (hI.1 f hf).2)
    have ih := rounds D P g m (t + 1) _ _ hrel hI'
    rw [List.replicate_succ, List.foldl_cons, hstep]
    simp only [List.range'_succ, List.map_cons, List.foldl_cons]
    refine ⟨?_, ih.2.1, ih.2.2⟩
    rw [ih.1]; ring_nf
theorem rRootsTrG_field (D nb : ℕ) (g : K) (P : List K) :
    rRootsTrG (fieldOps K) D nb g P = SYN.rootsTr D ((List.range nb).map (g ^ ·)) P := by
  have hinit : List.Forall₂ Eqv (if pDeg P = 0 then [] else [P]) (rInitF (fieldOps K) P) ∧
      FInv P (rInitF (fieldOps K) P) := by
    rw [rInitF, rKeep_field, rTrim_field, pDeg_congr (toPoly_pTrim P), pDeg_eq]
    split_ifs with h0
    · exact ⟨List.Forall₂.nil, by simp, by simp⟩
    · refine ⟨List.Forall₂.cons (toPoly_pTrim P).symm List.Forall₂.nil, ?_, ?_⟩
      · intro f hf; rw [List.mem_singleton] at hf; subst hf
        exact ⟨pTrim_trimmed P, by rw [toPoly_pTrim]; omega⟩
      · simp [toPoly_pTrim]
  have hr := rounds D P g nb 0 _ _ hinit.1 hinit.2
  simp only [pow_zero, zero_add] at hr
  obtain ⟨-, hrel, hI⟩ := hr
  have hone : (fieldOps K).one = 1 := rfl
  have hnorm : (fieldOps K).norm g = g := rfl
  unfold rRootsTrG rSplitAllG SYN.rootsTr SYN.splitAll
  dsimp only
  rw [hone, hnorm, List.range_eq_range', rAllDeg1_eq, all_rel hrel, map_rel hrel,
    decide_eq_true (length_le_of_FInv hI), Bool.and_true]
theorem sem_rootsTr {R : Type} {O : FOps R} {v : K → R} {mk : R → K}
    (hh : (fieldOps K).Hom O v) (hvm : ∀ r, v (mk r) = O.norm r) (D nb : ℕ) (g : R) (P : List R) :
    (SYN.rootsTr D ((List.range nb).map ((mk g) ^ ·)) (P.map mk)).map (List.map v) =
      rRootsTrG O D nb (O.norm g) (P.map O.norm) := by
  rw [← rRootsTrG_field, ← rRootsTrG_map hh, lift_map hvm, hvm]
end Field
end HypRecov.IMPL.SYN

end
section
set_option linter.dupNamespace false
set_option linter.unusedSectionVars false
namespace HypRecov.IMPL
open Turing.MultiTapeTM HypRecov.LS UFam
variable {U : UFam} {γ : Type} {sz : γ → ℕ} {encIn : γ ↪ List Bool} {par : γ → U.Par}
abbrev eRow (U : UFam) : Row U.R ↪ List Bool := encPair U.eL U.encR
abbrev eRows (U : UFam) : List (Row U.R) ↪ List Bool := encList (eRow U)
abbrev ePiv (U : UFam) : Bool × Row U.R × List (Row U.R) ↪ List Bool :=
  encPair encBool (encPair (eRow U) (eRows U))
abbrev eFwd (U : UFam) : Bool × List (Row U.R) × List (Row U.R) ↪ List Bool :=
  encPair encBool (encPair (eRows U) (eRows U))
theorem headDzC {l : γ → List U.R} {z : γ → U.R} (hl : PL sz l encIn U.eL)
    (hz : PL sz z encIn U.encR) : PL sz (fun x => (l x).headD (z x)) encIn U.encR :=
  (getDzC hl (PL.const 0) hz).congr fun x => by cases l x <;> rfl
theorem valid_headD {p : U.Par} {l : List U.R} (hl : ∀ e ∈ l, U.valid p e) (z : U.R)
    (hz : U.valid p z) : U.valid p (l.headD z) := by
  cases l with
  | nil => exact hz
  | cons a l => exact hl a (List.mem_cons_self ..)
theorem rDotStep_pl : PL (fun y : (U.Par × (List U.R × U.R)) × U.R => U.w y.1.1)
    (fun y => rDotStep (U.ops y.1.1) y.1.2 y.2)
    (encPair (encPair U.encPar (encPair U.eL U.encR)) U.encR) (encPair U.eL U.encR) := by
  let S := fun y : (U.Par × (List U.R × U.R)) × U.R => U.w y.1.1
  let E := encPair (encPair U.encPar (encPair U.eL U.encR)) U.encR
  have hpp : PL S (fun y => y.1.1) E U.encPar := PL.fst' pl_fst
  have hxs : PL S (fun y => y.1.2.1) E U.eL := PL.fst' (PL.snd' pl_fst)
  have hacc : PL S (fun y => y.1.2.2) E U.encR := PL.snd' (PL.snd' pl_fst)
  have ha : PL S (fun y => y.2) E U.encR := pl_snd
  have hw : ∀ y, U.w y.1.1 ≤ S y := fun _ => le_rfl
  have hh := headDzC hxs (zeroC hpp hw)
  exact ((PL.ls LS.tail hxs).prod (PL.ite (PL.ls LS.isEmpty hxs) hacc
    (addC hpp hacc (mulC hpp ha hh hw) hw))).congr fun y => rfl
theorem rDot_pl {r xs : γ → List U.R} (hpar : PL sz par encIn U.encPar) (hr : PL sz r encIn U.eL)
    (hx : PL sz xs encIn U.eL)
    (hw : ∀ z, U.w (par z) * ((r z).length + (xs z).length + 1) ≤ sz z) :
    PL sz (fun z => rDot (U.ops (par z)) (r z) (xs z)) encIn U.encR := by
  have hw0 : ∀ z, U.w (par z) ≤ sz z := fun z => by have := hw z; nlinarith
  have hwr : ∀ z, U.w (par z) * ((r z).length + 1) ≤ sz z := fun z =>
    (Nat.mul_le_mul_left _ (by omega)).trans (hw z)
  have hwx : ∀ z, U.w (par z) * ((xs z).length + 1) ≤ sz z := fun z =>
    (Nat.mul_le_mul_left _ (by omega)).trans (hw z)
  have hfold := PL.foldlWith (encP := U.encPar) (encA := U.encR) (encL := U.eL)
    (encB := encPair U.eL U.encR) (par := par)
    (list := fun z => (r z).map (U.ops (par z)).norm)
    (init := fun z => ((xs z).map (U.ops (par z)).norm, (U.ops (par z)).zero))
    (step := fun pp => rDotStep (U.ops pp))
    hpar (mapNormC hpar hr hwr) ((mapNormC hpar hx hwx).prod (zeroC hpar hw0)) rDotStep_pl
    ⟨9, fun z i _ => by
      have hv := foldl_take_inv (fun s : List U.R × U.R =>
          (∀ e ∈ s.1, U.valid (par z) e) ∧ s.1.length ≤ (xs z).length ∧ U.valid (par z) s.2)
        (rDotStep (U.ops (par z))) ((r z).map (U.ops (par z)).norm)
        ((xs z).map (U.ops (par z)).norm, (U.ops (par z)).zero)
        ⟨valid_map_norm _ _, by simp, (U.closed _).zero⟩ (fun s a ha hs => by
          obtain ⟨h1, h2, h3⟩ := hs
          refine ⟨fun e he => h1 e (List.mem_of_mem_tail he), ?_, ?_⟩
          · simp only [rDotStep, List.length_tail]; omega
          · simp only [rDotStep]
            split_ifs
            · exact h3
            · exact (U.closed _).add _ _ h3 ((U.closed _).mul _ _
                (valid_map_norm _ _ a ha) (valid_headD h1 _ (U.closed _).zero))) i
      obtain ⟨h1, h2, h3⟩ := hv
      have e1 := (encL_le h1).trans (Nat.mul_le_mul_right (2 * U.w (par z) + 1) h2)
      have e2 := U.len_valid _ _ h3
      have l3 := lin3 (U.w_pos (par z)) (hwx z)
      have := hw0 z
      rw [length_encPair]
      omega⟩
    ⟨1, fun z i _ => by have := hw0 z; dsimp only; omega⟩
  exact (PL.snd' hfold).congr fun z => rfl
def PivInv {R : Type} (O : FOps R) (pre : List (Row R)) (s : Bool × Row R × List (Row R)) : Prop :=
  s.2.2.Sublist pre ∧ (s.1 = true → s.2.1 ∈ pre) ∧ (s.1 = false → s.2.1 = ([], O.zero)) ∧
    s.2.2.length + (if s.1 then 1 else 0) = pre.length
theorem pivInv_fold {R : Type} (O : FOps R) (l pre : List (Row R)) (s : Bool × Row R × List (Row R))
    (h : PivInv O pre s) : PivInv O (pre ++ l) (l.foldl (rPivStep O) s) := by
  induction l generalizing pre s with
  | nil => simpa using h
  | cons r l ih =>
    rw [List.foldl_cons, ← List.singleton_append, ← List.append_assoc]
    apply ih
    obtain ⟨h1, h2, h3, h4⟩ := h
    unfold rPivStep
    split_ifs with hc
    · simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hc
      refine ⟨h1.trans (List.sublist_append_left _ _), fun _ => by simp, fun h => by simp at h, ?_⟩
      simp only [hc.1, if_false, if_true, Bool.false_eq_true, List.length_append,
        List.length_singleton] at h4 ⊢
      omega
    · refine ⟨h1.append (List.Sublist.refl _), fun hs => List.mem_append_left _ (h2 hs), h3, ?_⟩
      simp only [List.length_append, List.length_singleton]
      split_ifs at h4 ⊢ <;> omega
theorem pivInv_rPivot {R : Type} (O : FOps R) (rows : List (Row R)) :
    PivInv O rows (rPivot O rows) := by
  have := pivInv_fold O rows [] (false, ([], O.zero), []) ⟨by simp, by simp, fun _ => rfl, by simp⟩
  rwa [List.nil_append] at this
theorem pivInv_take {R : Type} (O : FOps R) (rows : List (Row R)) (i : ℕ) :
    PivInv O (rows.take i) ((rows.take i).foldl (rPivStep O) (false, ([], O.zero), [])) :=
  pivInv_rPivot O (rows.take i)
theorem rPivStep_pl : PL (fun y : (U.Par × (Bool × Row U.R × List (Row U.R))) × Row U.R => U.w y.1.1)
    (fun y => rPivStep (U.ops y.1.1) y.1.2 y.2)
    (encPair (encPair U.encPar (ePiv U)) (eRow U)) (ePiv U) := by
  let S := fun y : (U.Par × (Bool × Row U.R × List (Row U.R))) × Row U.R => U.w y.1.1
  let E := encPair (encPair U.encPar (ePiv U)) (eRow U)
  have hpp : PL S (fun y => y.1.1) E U.encPar := PL.fst' pl_fst
  have hb : PL S (fun y => y.1.2.1) E encBool := PL.fst' (PL.snd' pl_fst)
  have hpv : PL S (fun y => y.1.2.2.1) E (eRow U) := PL.fst' (PL.snd' (PL.snd' pl_fst))
  have hrest : PL S (fun y => y.1.2.2.2) E (eRows U) := PL.snd' (PL.snd' (PL.snd' pl_fst))
  have hr : PL S (fun y => y.2) E (eRow U) := pl_snd
  have hw : ∀ y, U.w y.1.1 ≤ S y := fun _ => le_rfl
  have hz := zeroC hpp hw
  have hc : PL S (fun y => !y.1.2.1 && !((U.ops y.1.1).eqb (y.2.1.headD (U.ops y.1.1).zero)
      (U.ops y.1.1).zero)) E encBool :=
    PL.ls₂ LS.and (PL.ls LS.not hb) (PL.ls LS.not (eqbC hpp (headDzC (PL.fst' hr) hz) hz hw))
  exact (PL.ite hc ((PL.const true).prod (hr.prod hrest))
    (hb.prod (hpv.prod (PL.ls₂ LS.snoc hrest hr)))).congr fun y => rfl
theorem rPivot_pl {rows : γ → List (Row U.R)} (hpar : PL sz par encIn U.encPar)
    (hrows : PL sz rows encIn (eRows U)) (hw : ∀ z, U.w (par z) ≤ sz z) :
    PL sz (fun z => rPivot (U.ops (par z)) (rows z)) encIn (ePiv U) := by
  obtain ⟨kr, hkr⟩ := hrows.length_le
  have hfold := PL.foldlWith (encP := U.encPar) (encA := eRow U) (encL := eRows U)
    (encB := ePiv U) (par := par) (list := rows)
    (init := fun z => (false, ([], (U.ops (par z)).zero), []))
    (step := fun pp => rPivStep (U.ops pp))
    hpar hrows ((PL.const false).prod (((PL.const []).prod (zeroC hpar hw)).prod (PL.const [])))
    rPivStep_pl
    ⟨3 * kr + 9, fun z i _ => by
      obtain ⟨h1, h2, h3, -⟩ := pivInv_take (U.ops (par z)) (rows z) i
      have hsub := (List.take_sublist i (rows z))
      have hR : (encList (eRow U) (rows z)).length ≤ kr * (sz z + (encIn z).length + 1) := hkr z
      have hrest := length_encList_sublist (eRow U) (h1.trans hsub)
      have hpv : (eRow U ((((rows z).take i).foldl (rPivStep (U.ops (par z)))
          (false, ([], (U.ops (par z)).zero), [])).2.1)).length ≤
          (encList (eRow U) (rows z)).length + U.w (par z) + 1 := by
        cases hs : (((rows z).take i).foldl (rPivStep (U.ops (par z)))
          (false, ([], (U.ops (par z)).zero), [])).1
        · rw [h3 hs]
          have := U.len_valid _ _ (U.closed (par z)).zero
          simp only [length_encPair, encList_nil, List.length_nil]
          omega
        · have := length_le_encList_of_mem (eRow U) (List.mem_of_mem_take (h2 hs))
          omega
      have := hw z
      simp only [length_encPair] at hpv hrest ⊢
      have hb : (encBool (((rows z).take i).foldl (rPivStep (U.ops (par z)))
          (false, ([], (U.ops (par z)).zero), [])).1).length = 1 := rfl
      nlinarith⟩
    ⟨1, fun z i _ => by have := hw z; dsimp only; omega⟩
  exact hfold.congr fun z => rfl
theorem rElim_pl {p r : γ → Row U.R} (hpar : PL sz par encIn U.encPar) (hp : PL sz p encIn (eRow U))
    (hr : PL sz r encIn (eRow U))
    (hw : ∀ z, U.w (par z) * ((p z).1.length + (r z).1.length + 1) ≤ sz z) :
    PL sz (fun z => rElim (U.ops (par z)) (p z) (r z)) encIn (eRow U) := by
  have hw0 : ∀ z, U.w (par z) ≤ sz z := fun z => by have := hw z; nlinarith
  have hp1 : PL sz (fun z => (p z).1) encIn U.eL := PL.fst' hp
  have hr1 : PL sz (fun z => (r z).1) encIn U.eL := PL.fst' hr
  have hz := zeroC hpar hw0
  have hfac : PL sz (fun z => rFac (U.ops (par z)) (p z) (r z)) encIn U.encR :=
    mulC hpar (normC hpar (headDzC hr1 hz) hw0) (invC hpar (normC hpar (headDzC hp1 hz) hw0) hw0) hw0
  have hsc := rScale_pl hpar hfac (PL.ls LS.tail hp1) fun z =>
    (Nat.mul_le_mul_left _ (by simp only [List.length_tail]; omega)).trans (hw z)
  have hsub := rSub_pl hpar (PL.ls LS.tail hr1) hsc fun z =>
    (Nat.mul_le_mul_left _ (by simp only [List.length_tail, length_rScale]; omega)).trans (hw z)
  exact (hsub.prod (subC hpar (normC hpar (PL.snd' hr) hw0)
    (mulC hpar hfac (normC hpar (PL.snd' hp) hw0) hw0) hw0)).congr fun z => rfl
theorem length_rElim {R : Type} (O : FOps R) (p r : Row R) :
    (rElim O p r).1.length = max (r.1.length - 1) (p.1.length - 1) := by
  simp [rElim, length_rSub, length_rScale]
theorem rElim_valid {R : Type} {O : FOps R} {P : R → Prop} (hc : O.Closed P) (p r : Row R) :
    (∀ e ∈ (rElim O p r).1, P e) ∧ P (rElim O p r).2 :=
  ⟨rSub_valid hc _ _, hc.sub _ _ (hc.norm _) (hc.mul _ _ (hc.mul _ _ (hc.norm _)
    (hc.inv _ (hc.norm _))) (hc.norm _))⟩
end HypRecov.IMPL

end



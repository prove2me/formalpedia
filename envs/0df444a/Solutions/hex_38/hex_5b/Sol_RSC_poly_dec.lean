-- Prove2me | solution 1 for RSC.poly_dec
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T09:55:25.600051+00:00
-- url     : https://prove2.me/submissions/b7ad6c9b-a236-461b-afd2-1d4a46f0a78c

import Definitions.hex_56.hex_7c.Def_RSCCap_Defs
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Theorems.hex_a2.hex_2c.Thm_FptBridge_poly_foldl
import Theorems.hex_83.hex_c1.Thm_FptBridge_poly_foldl_grow

section
namespace RSC

open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

theorem pbs_enc_nat (n : ℕ) : (enc n).length = Nat.size n := Nat.size_eq_bits_len n

theorem pbs_enc_pair {α β : Type} [Coding α] [Coding β] (a : α × β) :
    (enc a).length = 2 * (enc a.1).length + 1 + (enc a.2).length := encodePair_length _ _ _

theorem pbs_size_succ (q : ℕ) : Nat.size (q + 1) ≤ Nat.size q + 1 := by
  rw [Nat.size_le]
  have := Nat.lt_size_self q
  rw [pow_succ]; omega

theorem pbs_size_mul (a b : ℕ) : Nat.size (a * b) ≤ Nat.size a + Nat.size b := by
  rw [Nat.size_le, pow_add]
  exact Nat.mul_lt_mul'' (Nat.lt_size_self a) (Nat.lt_size_self b)

theorem pbs_size_add (a b : ℕ) : Nat.size (a + b) ≤ Nat.size a + Nat.size b + 1 := by
  rw [Nat.size_le, pow_add, pow_add]
  have h1 := Nat.lt_size_self a
  have h2 := Nat.lt_size_self b
  have h3 : 1 ≤ 2 ^ Nat.size a := Nat.one_le_two_pow
  have h4 : 1 ≤ 2 ^ Nat.size b := Nat.one_le_two_pow
  nlinarith

theorem pbs_foldl_inv {β γ : Type} (P : γ → Prop) (l : List β) (f : γ → β → γ) (acc : γ)
    (hacc : P acc) (hf : ∀ s b, P (f s b)) : P (l.foldl f acc) := by
  induction l generalizing acc with
  | nil => simpa using hacc
  | cons b l ih => exact ih _ (hf _ _)

theorem pbs_getD_size (l : List ℕ) (i : ℕ) : (enc (l[i]?.getD 0)).length ≤ (enc l).length := by
  cases h : l[i]? with
  | none => simp [pbs_enc_nat]
  | some x =>
    have hx : x ∈ l := List.mem_of_getElem? h
    simp only [Option.getD_some]
    exact EncodedList.member_length (enc : ℕ → List Bool) l x hx

theorem pbs_div_base : Poly (fun x : ℕ × ℕ => x.1 / x.2) := Poly.of_program PolyProgram.natDiv
theorem pbs_mod_base : Poly (fun x : ℕ × ℕ => x.1 % x.2) := Poly.of_program PolyProgram.natMod

variable {α : Type} [Coding α]

@[fun_prop] theorem poly_nat_div {a b : α → ℕ} (ha : Poly a) (hb : Poly b) :
    Poly (fun x => a x / b x) := Poly.comp pbs_div_base (Poly.pair ha hb)
@[fun_prop] theorem poly_nat_mod {a b : α → ℕ} (ha : Poly a) (hb : Poly b) :
    Poly (fun x => a x % b x) := Poly.comp pbs_mod_base (Poly.pair ha hb)

theorem pbs_range_len {β : Type} [Coding β] [Inhabited β] {l : α → List β}
    (h : Poly l) : Poly (fun x => List.range (l x).length) :=
  Poly.comp (f := fun xs : List β => List.range xs.length) Poly.list_indices h

theorem pbs_rng_base : Poly (fun x : List Unit × ℕ => rng x.1 x.2) := by
  unfold rng
  exact Poly.list_filter (f := fun (x : List Unit × ℕ) (i : ℕ) => decide (i < x.2)) (by fun_prop)
    (pbs_range_len Poly.fst)

@[fun_prop] theorem poly_rng {pad : α → List Unit} {s : α → ℕ} (h1 : Poly pad) (h2 : Poly s) :
    Poly (fun x => rng (pad x) (s x)) :=
  Poly.comp (f := fun p : List Unit × ℕ => rng p.1 p.2) pbs_rng_base (Poly.pair h1 h2)

theorem pbs_npow_base : Poly (fun p : List Unit × ℕ × ℕ => npow p.1 p.2.1 p.2.2) := by
  unfold npow
  refine FptBridge.poly_foldl_grow (op := fun (p : List Unit × ℕ × ℕ) acc (_ : ℕ) => acc * p.2.1)
    (xs := fun p => rng p.1 p.2.2) (g0 := fun _ => 1) (by fun_prop) (by fun_prop) (by fun_prop)
    0 Polynomial.X ?_
  intro a g b
  have h1 := pbs_size_mul g a.2.1
  simp only [Polynomial.eval_X, pbs_enc_pair, pbs_enc_nat]
  omega

@[fun_prop] theorem poly_npow {pad : α → List Unit} {b t : α → ℕ} (h0 : Poly pad) (h1 : Poly b)
    (h2 : Poly t) : Poly (fun x => npow (pad x) (b x) (t x)) :=
  Poly.comp (f := fun p : List Unit × ℕ × ℕ => npow p.1 p.2.1 p.2.2) pbs_npow_base
    (Poly.pair h0 (Poly.pair h1 h2))

theorem pbs_dfac_base : Poly (fun p : List Unit × ℕ × ℕ => dfac p.1 p.2.1 p.2.2) := by
  unfold dfac
  refine FptBridge.poly_foldl_grow (op := fun (p : List Unit × ℕ × ℕ) acc t => acc * (p.2.1 - t))
    (xs := fun p => rng p.1 p.2.2) (g0 := fun _ => 1) (by fun_prop) (by fun_prop) (by fun_prop)
    0 Polynomial.X ?_
  intro a g b
  have h1 := pbs_size_mul g (a.2.1 - b)
  have h2 : Nat.size (a.2.1 - b) ≤ Nat.size a.2.1 := Nat.size_le_size (Nat.sub_le _ _)
  simp only [Polynomial.eval_X, pbs_enc_pair, pbs_enc_nat]
  omega

theorem pbs_fac_base : Poly (fun p : List Unit × ℕ => fac p.1 p.2) := by
  unfold fac
  refine FptBridge.poly_foldl_grow (op := fun (_ : List Unit × ℕ) acc t => acc * (t + 1))
    (xs := fun p => rng p.1 p.2) (g0 := fun _ => 1) (by fun_prop) (by fun_prop) (by fun_prop)
    1 0 ?_
  intro a g b
  have h1 := pbs_size_mul g (b + 1)
  have h2 := pbs_size_succ b
  simp only [Polynomial.eval_zero, pbs_enc_nat]
  omega

@[fun_prop] theorem poly_dfac {pad : α → List Unit} {u s : α → ℕ} (h0 : Poly pad) (h1 : Poly u)
    (h2 : Poly s) : Poly (fun x => dfac (pad x) (u x) (s x)) :=
  Poly.comp (f := fun p : List Unit × ℕ × ℕ => dfac p.1 p.2.1 p.2.2) pbs_dfac_base
    (Poly.pair h0 (Poly.pair h1 h2))
@[fun_prop] theorem poly_fac {pad : α → List Unit} {s : α → ℕ} (h0 : Poly pad) (h1 : Poly s) :
    Poly (fun x => fac (pad x) (s x)) :=
  Poly.comp (f := fun p : List Unit × ℕ => fac p.1 p.2) pbs_fac_base (Poly.pair h0 h1)
@[fun_prop] theorem poly_nchs {pad : α → List Unit} {u s : α → ℕ} (h0 : Poly pad) (h1 : Poly u)
    (h2 : Poly s) : Poly (fun x => nchs (pad x) (u x) (s x)) := by
  unfold nchs; fun_prop

theorem pbs_digs_base : Poly (fun p : ℕ × ℕ × ℕ × List Unit => digs p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  unfold digs
  exact Poly.list_map
    (f := fun (p : ℕ × ℕ × ℕ × List Unit) (j : ℕ) => p.2.2.1 / npow p.2.2.2 p.1 j % p.1)
    (by fun_prop) (by fun_prop)

@[fun_prop] theorem poly_digs {b t i : α → ℕ} {pad : α → List Unit} (h0 : Poly b) (h1 : Poly t)
    (h2 : Poly i) (h3 : Poly pad) : Poly (fun x => digs (b x) (t x) (i x) (pad x)) :=
  Poly.comp (f := fun p : ℕ × ℕ × ℕ × List Unit => digs p.1 p.2.1 p.2.2.1 p.2.2.2) pbs_digs_base
    (Poly.pair h0 (Poly.pair h1 (Poly.pair h2 h3)))

theorem pbs_bvecs_base : Poly (fun p : List Unit × ℕ × ℕ => bvecs p.1 p.2.1 p.2.2) := by
  unfold bvecs
  exact Poly.list_map
    (f := fun (p : List Unit × ℕ × ℕ) (i : ℕ) => digs p.2.1 p.2.2 i p.1)
    (by fun_prop) (by fun_prop)

@[fun_prop] theorem poly_bvecs {pad : α → List Unit} {b t : α → ℕ} (h0 : Poly pad) (h1 : Poly b)
    (h2 : Poly t) : Poly (fun x => bvecs (pad x) (b x) (t x)) :=
  Poly.comp (f := fun p : List Unit × ℕ × ℕ => bvecs p.1 p.2.1 p.2.2) pbs_bvecs_base
    (Poly.pair h0 (Poly.pair h1 h2))

theorem pbs_ne_eq (a b : ℕ) : decide (a ≠ b) = !decide (a = b) := by simp

theorem pbs_leq_eq (a b : List ℕ) : leq a b =
    (decide (a.length = b.length) && ((a.zip b).filter (fun p => !decide (p.1 = p.2))).isEmpty) := by
  unfold leq; simp only [pbs_ne_eq]

theorem pbs_leq_base : Poly (fun p : List ℕ × List ℕ => leq p.1 p.2) := by
  simp only [pbs_leq_eq]
  refine Poly.comp Poly.bool_and (Poly.pair
    (Poly.nat_eq_comp (Poly.comp Poly.list_length Poly.fst) (Poly.comp Poly.list_length Poly.snd)) ?_)
  exact Poly.comp Poly.list_empty (Poly.list_filter
    (f := fun (_ : List ℕ × List ℕ) (q : ℕ × ℕ) => !decide (q.1 = q.2)) (by fun_prop) (by fun_prop))

@[fun_prop] theorem poly_leq {a b : α → List ℕ} (h1 : Poly a) (h2 : Poly b) :
    Poly (fun x => leq (a x) (b x)) :=
  Poly.comp (f := fun p : List ℕ × List ℕ => leq p.1 p.2) pbs_leq_base (Poly.pair h1 h2)

theorem pbs_lsum_base : Poly lsum := by
  unfold lsum
  refine FptBridge.poly_foldl_grow (op := fun (_ : List ℕ) (acc b : ℕ) => acc + b)
    (xs := fun l => l) (g0 := fun _ => 0) (by fun_prop) (by fun_prop) (by fun_prop)
    1 0 ?_
  intro a g b
  have h1 := pbs_size_add g b
  simp only [Polynomial.eval_zero, pbs_enc_nat]
  omega

@[fun_prop] theorem poly_lsum {l : α → List ℕ} (h : Poly l) : Poly (fun x => lsum (l x)) :=
  Poly.comp pbs_lsum_base h

@[fun_prop] theorem poly_tq {T : α → TF} (h0 : Poly T) : Poly (fun x => tq (T x)) := by
  unfold tq; fun_prop
@[fun_prop] theorem poly_tz {T : α → TF} (h0 : Poly T) : Poly (fun x => tz (T x)) := by
  unfold tz; fun_prop
@[fun_prop] theorem poly_to1 {T : α → TF} (h0 : Poly T) : Poly (fun x => to1 (T x)) := by
  unfold to1; fun_prop

@[fun_prop] theorem poly_fadd {T : α → TF} {a b : α → ℕ} (h0 : Poly T) (h1 : Poly a) (h2 : Poly b) :
    Poly (fun x => fadd (T x) (a x) (b x)) := by
  unfold fadd; fun_prop
@[fun_prop] theorem poly_fmul {T : α → TF} {a b : α → ℕ} (h0 : Poly T) (h1 : Poly a) (h2 : Poly b) :
    Poly (fun x => fmul (T x) (a x) (b x)) := by
  unfold fmul; fun_prop
@[fun_prop] theorem poly_fneg {T : α → TF} {a : α → ℕ} (h0 : Poly T) (h1 : Poly a) :
    Poly (fun x => fneg (T x) (a x)) := by
  unfold fneg; fun_prop
@[fun_prop] theorem poly_finv {T : α → TF} {a : α → ℕ} (h0 : Poly T) (h1 : Poly a) :
    Poly (fun x => finv (T x) (a x)) := by
  unfold finv; fun_prop
@[fun_prop] theorem poly_fsub {T : α → TF} {a b : α → ℕ} (h0 : Poly T) (h1 : Poly a) (h2 : Poly b) :
    Poly (fun x => fsub (T x) (a x) (b x)) := by
  unfold fsub; fun_prop

theorem pbs_TF_len (T : TF) :
    (enc T.2.1).length ≤ (enc T).length ∧ (enc T.2.2.1).length ≤ (enc T).length ∧
    (enc T.2.2.2.1).length ≤ (enc T).length ∧ (enc T.2.2.2.2.1).length ≤ (enc T).length ∧
    (enc T.2.2.2.2.2.1).length ≤ (enc T).length ∧ (enc T.2.2.2.2.2.2).length ≤ (enc T).length := by
  have e1 := pbs_enc_pair T
  have e2 := pbs_enc_pair T.2
  have e3 := pbs_enc_pair T.2.2
  have e4 := pbs_enc_pair T.2.2.2
  have e5 := pbs_enc_pair T.2.2.2.2
  have e6 := pbs_enc_pair T.2.2.2.2.2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

def pbs_small (T : TF) (v : ℕ) : Prop := (enc v).length ≤ (enc T).length

theorem pbs_small_fadd (T : TF) (a b : ℕ) : pbs_small T (fadd T a b) :=
  (pbs_getD_size _ _).trans (pbs_TF_len T).2.2.1
theorem pbs_small_fmul (T : TF) (a b : ℕ) : pbs_small T (fmul T a b) :=
  (pbs_getD_size _ _).trans (pbs_TF_len T).2.2.2.1
theorem pbs_small_tz (T : TF) : pbs_small T (tz T) := (pbs_TF_len T).1
theorem pbs_small_to1 (T : TF) : pbs_small T (to1 T) := (pbs_TF_len T).2.1

theorem pbs_fsum_base : Poly (fun p : TF × List ℕ => fsum p.1 p.2) := by
  unfold fsum
  refine FptBridge.poly_foldl (op := fun (p : TF × List ℕ) s x => fadd p.1 s x)
    (xs := fun p => p.2) (g0 := fun p => tz p.1) (by fun_prop) (by fun_prop) (by fun_prop)
    Polynomial.X ?_
  intro a pre suf _
  have h := pbs_foldl_inv (pbs_small a.1) pre (fun s x => fadd a.1 s x) (tz a.1) (pbs_small_tz _)
    (fun s x => pbs_small_fadd _ s x)
  unfold pbs_small at h
  have e := pbs_enc_pair a
  simp only [Polynomial.eval_X]
  omega

@[fun_prop] theorem poly_fsum {T : α → TF} {xs : α → List ℕ} (h0 : Poly T) (h1 : Poly xs) :
    Poly (fun x => fsum (T x) (xs x)) :=
  Poly.comp (f := fun p : TF × List ℕ => fsum p.1 p.2) pbs_fsum_base (Poly.pair h0 h1)

theorem pbs_fprod_base : Poly (fun p : TF × List ℕ => fprod p.1 p.2) := by
  unfold fprod
  refine FptBridge.poly_foldl (op := fun (p : TF × List ℕ) s x => fmul p.1 s x)
    (xs := fun p => p.2) (g0 := fun p => to1 p.1) (by fun_prop) (by fun_prop) (by fun_prop)
    Polynomial.X ?_
  intro a pre suf _
  have h := pbs_foldl_inv (pbs_small a.1) pre (fun s x => fmul a.1 s x) (to1 a.1) (pbs_small_to1 _)
    (fun s x => pbs_small_fmul _ s x)
  unfold pbs_small at h
  have e := pbs_enc_pair a
  simp only [Polynomial.eval_X]
  omega

@[fun_prop] theorem poly_fprod {T : α → TF} {xs : α → List ℕ} (h0 : Poly T) (h1 : Poly xs) :
    Poly (fun x => fprod (T x) (xs x)) :=
  Poly.comp (f := fun p : TF × List ℕ => fprod p.1 p.2) pbs_fprod_base (Poly.pair h0 h1)

theorem pbs_fpow_base : Poly (fun p : List Unit × TF × ℕ × ℕ => fpow p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  unfold fpow
  refine FptBridge.poly_foldl
    (op := fun (p : List Unit × TF × ℕ × ℕ) acc (_ : ℕ) => fmul p.2.1 acc p.2.2.1)
    (xs := fun p => rng p.1 p.2.2.2) (g0 := fun p => to1 p.2.1) (by fun_prop) (by fun_prop)
    (by fun_prop) Polynomial.X ?_
  intro a pre suf _
  have h := pbs_foldl_inv (pbs_small a.2.1) pre (fun acc (_ : ℕ) => fmul a.2.1 acc a.2.2.1)
    (to1 a.2.1) (pbs_small_to1 _) (fun s _ => pbs_small_fmul _ s _)
  unfold pbs_small at h
  have e := pbs_enc_pair a
  have e2 := pbs_enc_pair a.2
  simp only [Polynomial.eval_X]
  omega

@[fun_prop] theorem poly_fpow {pad : α → List Unit} {T : α → TF} {a e : α → ℕ} (h0 : Poly pad)
    (h1 : Poly T) (h2 : Poly a) (h3 : Poly e) : Poly (fun x => fpow (pad x) (T x) (a x) (e x)) :=
  Poly.comp (f := fun p : List Unit × TF × ℕ × ℕ => fpow p.1 p.2.1 p.2.2.1 p.2.2.2) pbs_fpow_base
    (Poly.pair h0 (Poly.pair h1 (Poly.pair h2 h3)))

theorem pbs_bits_base : Poly (Nat.bits : ℕ → List Bool) :=
  Poly.of_program (BooleanLists.packProgram.recode Nat.bits (fun _ => rfl) (fun _ => rfl))

theorem pbs_fnat_base : Poly (fun p : TF × ℕ => fnat p.1 p.2) := by
  unfold fnat
  refine FptBridge.poly_foldl
    (op := fun (p : TF × ℕ) acc (b : Bool) =>
      if b then fadd p.1 (fadd p.1 acc acc) (to1 p.1) else fadd p.1 acc acc)
    (xs := fun p => (Nat.bits p.2).reverse) (g0 := fun p => tz p.1) (by fun_prop)
    (Poly.comp QMCNumericRuntime.parser_reverse_poly (Poly.comp pbs_bits_base Poly.snd)) (by fun_prop)
    Polynomial.X ?_
  intro a pre suf _
  have h := pbs_foldl_inv (pbs_small a.1) pre
    (fun acc (b : Bool) => if b then fadd a.1 (fadd a.1 acc acc) (to1 a.1) else fadd a.1 acc acc)
    (tz a.1) (pbs_small_tz _) (fun s b => by
      cases b
      · exact pbs_small_fadd _ _ _
      · exact pbs_small_fadd _ _ _)
  unfold pbs_small at h
  have e := pbs_enc_pair a
  simp only [Polynomial.eval_X]
  omega

@[fun_prop] theorem poly_fnat {T : α → TF} {n : α → ℕ} (h0 : Poly T) (h1 : Poly n) :
    Poly (fun x => fnat (T x) (n x)) :=
  Poly.comp (f := fun p : TF × ℕ => fnat p.1 p.2) pbs_fnat_base (Poly.pair h0 h1)

theorem pbs_sign : Poly (fun z : ℤ => decide (z < 0)) := Poly.of_program PolyProgram.intSign
theorem pbs_natAbs : Poly (fun z : ℤ => z.natAbs) := Poly.of_program PolyProgram.intAbs

theorem pbs_fint_base : Poly (fun p : TF × ℤ => fint p.1 p.2) := by
  unfold fint
  exact Poly.ite_prop (p := fun p : TF × ℤ => p.2 < 0) (Poly.comp pbs_sign Poly.snd)
    (poly_fneg Poly.fst (poly_fnat Poly.fst (Poly.comp pbs_natAbs Poly.snd)))
    (poly_fnat Poly.fst (Poly.comp pbs_natAbs Poly.snd))

@[fun_prop] theorem poly_fint {T : α → TF} {z : α → ℤ} (h0 : Poly T) (h1 : Poly z) :
    Poly (fun x => fint (T x) (z x)) :=
  Poly.comp (f := fun p : TF × ℤ => fint p.1 p.2) pbs_fint_base (Poly.pair h0 h1)

@[fun_prop] theorem poly_fchs {pad : α → List Unit} {T : α → TF} {u s : α → ℕ} (h0 : Poly pad)
    (h1 : Poly T) (h2 : Poly u) (h3 : Poly s) : Poly (fun x => fchs (pad x) (T x) (u x) (s x)) := by
  unfold fchs; fun_prop

theorem pbs_enc_app1 (l : List ℕ) (a : ℕ) :
    (enc (l ++ [a])).length = (enc l).length + 2 * (enc a).length + 1 := by
  change (encodeList enc (l ++ [a])).length = (encodeList enc l).length + 2 * (enc a).length + 1
  rw [EncodedList.append, List.length_append, EncodedList.cons_length, EncodedList.nil]
  simp only [List.length_nil]
  omega

theorem poly_udec : Poly udec := by
  unfold udec
  have h : Poly (fun w : List Bool => w.foldl udStep (0, [])) := by
    refine FptBridge.poly_foldl_grow (op := fun (_ : List Bool) st b => udStep st b)
      (xs := fun w => w) (g0 := fun _ => (0, [])) ?_ (by fun_prop) (by fun_prop) 1 0 ?_
    · unfold udStep
      refine Poly.ite (p := fun p : List Bool × ((ℕ × List ℕ) × Bool) => p.2.2) (by fun_prop) ?_ ?_
      · fun_prop
      · refine Poly.pair (Automatic.Poly.const 0) ?_
        exact Poly.comp Poly.list_append (Poly.pair (by fun_prop)
          (Poly.comp Poly.list_cons (Poly.pair (by fun_prop) (Automatic.Poly.const []))))
    · intro a g b
      have e1 := pbs_enc_pair g
      have hb : (enc b).length = 1 := rfl
      cases b
      · have e2 := pbs_enc_pair ((0 : ℕ), g.2 ++ [g.1])
        have hl := pbs_enc_app1 g.2 g.1
        have h0 : (enc (0 : ℕ)).length = 0 := rfl
        show (enc ((0 : ℕ), g.2 ++ [g.1])).length ≤ _
        simp only [Polynomial.eval_zero] at e1 e2 ⊢
        omega
      · have e2 := pbs_enc_pair (g.1 + 1, g.2)
        have hs := pbs_size_succ g.1
        show (enc (g.1 + 1, g.2)).length ≤ _
        simp only [pbs_enc_nat, Polynomial.eval_zero] at e1 e2 ⊢
        omega
  exact Poly.comp Poly.snd h

def pbs_encUB (pad : List Unit) (a : ℕ) : List Bool := (rng pad a).map (fun _ => true) ++ [false]

def pbs_encOutUB (pad : List Unit) (L : List (List ℕ)) : List Bool :=
  pbs_encUB pad L.length ++ L.flatMap (fun c => c.flatMap (pbs_encUB pad))

theorem pbs_rng_eq {pad : List Unit} {s : ℕ} (h : s ≤ pad.length) : rng pad s = List.range s := by
  unfold rng
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h
  rw [hk, List.range_add, List.filter_append]
  have h1 : (List.range s).filter (fun i => decide (i < s)) = List.range s := by
    rw [List.filter_eq_self]; intro a ha; simpa using ha
  have h2 : ((List.range k).map (fun i => s + i)).filter (fun i => decide (i < s)) = [] := by
    rw [List.filter_eq_nil_iff]; intro a ha; simp at ha ⊢; omega
  rw [h1, h2, List.append_nil]

theorem pbs_encUB_eq {pad : List Unit} {a : ℕ} (h : a ≤ pad.length) : pbs_encUB pad a = encU a := by
  unfold pbs_encUB encU
  rw [pbs_rng_eq h, List.map_const', List.length_range]

theorem pbs_encUB_poly : Poly (fun p : List Unit × ℕ => pbs_encUB p.1 p.2) := by
  unfold pbs_encUB
  refine Poly.comp Poly.list_append (Poly.pair ?_ (Automatic.Poly.const _))
  exact Poly.list_map (f := fun (_ : List Unit × ℕ) (_ : ℕ) => true) (by fun_prop)
    (poly_rng Poly.fst Poly.snd)

theorem pbs_encOutUB_poly : Poly (fun p : List Unit × List (List ℕ) => pbs_encOutUB p.1 p.2) := by
  unfold pbs_encOutUB
  refine Poly.comp Poly.list_append (Poly.pair ?_ ?_)
  · exact Poly.comp pbs_encUB_poly (Poly.pair Poly.fst (Poly.comp Poly.list_length Poly.snd))
  · refine Poly.list_flatMap
      (f := fun (p : List Unit × List (List ℕ)) (l : List ℕ) => l.flatMap (pbs_encUB p.1)) ?_
      Poly.snd
    refine Poly.list_flatMap
      (f := fun (q : (List Unit × List (List ℕ)) × List ℕ) (a : ℕ) => pbs_encUB q.1.1 a) ?_
      Poly.snd
    exact Poly.comp pbs_encUB_poly (Poly.pair (Poly.comp Poly.fst (Poly.comp Poly.fst Poly.fst))
      Poly.snd)

theorem poly_encOutU_of_bound {L : α → List (List ℕ)} {pad : α → List Unit} (hL : Poly L)
    (hp : Poly pad)
    (hb : ∀ x, (L x).length ≤ (pad x).length ∧ ∀ l ∈ L x, ∀ a ∈ l, a ≤ (pad x).length) :
    Poly (fun x => encOutU (L x)) := by
  have he : (fun x => encOutU (L x)) = fun x => pbs_encOutUB (pad x) (L x) := by
    funext x
    unfold encOutU pbs_encOutUB
    rw [pbs_encUB_eq (hb x).1]
    congr 1
    apply List.flatMap_congr
    intro l hl
    apply List.flatMap_congr
    intro a ha
    exact (pbs_encUB_eq ((hb x).2 l hl a ha)).symm
  rw [he]
  exact Poly.comp (f := fun p : List Unit × List (List ℕ) => pbs_encOutUB p.1 p.2) pbs_encOutUB_poly
    (Poly.pair hp hL)

end RSC
end

section
namespace RSC

open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

theorem pa_foldl_inv {α β γ : Type} [Coding α] [Coding β] [Coding γ]
    {op : α → γ → β → γ} {xs : α → List β} {g0 : α → γ}
    (hop : Poly (fun p : α × (γ × β) => op p.1 p.2.1 p.2.2))
    (hxs : Poly xs) (hg : Poly g0)
    (I : α → ℕ → γ → Prop) (h0 : ∀ a, I a 0 (g0 a))
    (hstep : ∀ a k g b, I a k g → b ∈ xs a → I a (k + 1) (op a g b))
    (B : Polynomial ℕ)
    (hB : ∀ a k g, I a k g → k ≤ (xs a).length → (enc g).length ≤ B.eval (enc a).length) :
    Poly (fun a => (xs a).foldl (op a) (g0 a)) := by
  apply FptBridge.poly_foldl hop hxs hg B
  intro a pre suf hps
  have key : ∀ (l : List β) (g : γ) (k : ℕ), (∀ b ∈ l, b ∈ xs a) → I a k g →
      I a (k + l.length) (l.foldl (op a) g) := by
    intro l
    induction l with
    | nil => intro g k _ h; simpa using h
    | cons b l ih =>
      intro g k hl h
      simp only [List.foldl_cons, List.length_cons]
      have := ih (op a g b) (k + 1) (fun b' hb' => hl b' (by simp [hb']))
        (hstep a k g b h (hl b (by simp)))
      rwa [show k + 1 + l.length = k + (l.length + 1) by omega] at this
  apply hB a pre.length
  · simpa using key pre (g0 a) 0 (fun b hb => by rw [hps]; exact List.mem_append_left _ hb) (h0 a)
  · rw [hps]; simp

theorem pa_enc_nat (x : ℕ) : (enc x).length = x.size := Nat.size_eq_bits_len x

theorem pa_enc_pair {β γ : Type} [Coding β] [Coding γ] (x : β × γ) :
    (enc x).length = 2 * (enc x.1).length + 1 + (enc x.2).length :=
  encodePair_length _ _ x

theorem pa_enc_fst {β γ : Type} [Coding β] [Coding γ] (x : β × γ) :
    (enc x.1).length ≤ (enc x).length := by rw [pa_enc_pair]; omega

theorem pa_enc_snd {β γ : Type} [Coding β] [Coding γ] (x : β × γ) :
    (enc x.2).length ≤ (enc x).length := by rw [pa_enc_pair]; omega

theorem pa_enc_list_le {β : Type} [Coding β] (l : List β) (S : ℕ)
    (h : ∀ v ∈ l, (enc v).length ≤ S) : (enc l).length ≤ l.length * (2 * S + 1) :=
  EncodedList.length_bound enc l S h

theorem pa_enc_list_length {β : Type} [Coding β] (l : List β) : l.length ≤ (enc l).length :=
  EncodedList.length_le enc l

theorem pa_enc_list_mem {β : Type} [Coding β] (l : List β) (v : β) (h : v ∈ l) :
    (enc v).length ≤ (enc l).length :=
  EncodedList.member_length enc l v h

theorem pa_enc_list_append {β : Type} [Coding β] (l m : List β) :
    (enc (l ++ m)).length = (enc l).length + (enc m).length := by
  show (encodeList enc (l ++ m)).length = (encodeList enc l).length + (encodeList enc m).length
  rw [EncodedList.append, List.length_append]

theorem pa_enc_list_single {β : Type} [Coding β] (a : β) :
    (enc [a]).length = 2 * (enc a).length + 1 := by
  show (encodeList enc [a]).length = _
  rw [EncodedList.cons_length]; rfl

theorem pa_size_le_self (x : ℕ) : x.size ≤ x := Nat.size_le.mpr Nat.lt_two_pow_self

@[fun_prop] theorem pa_take_c {α β : Type} [Coding α] [Coding β] [Inhabited β] {l : α → List β}
    {n : α → ℕ} (hl : Poly l) (hn : Poly n) : Poly (fun x => (l x).take (n x)) :=
  Poly.comp (f := fun x : List β × ℕ => x.1.take x.2) QMCNumericRuntime.parser_take_poly (Poly.pair hl hn)

@[fun_prop] theorem pa_drop_c {α β : Type} [Coding α] [Coding β] [Inhabited β] {l : α → List β}
    {n : α → ℕ} (hl : Poly l) (hn : Poly n) : Poly (fun x => (l x).drop (n x)) :=
  Poly.comp (f := fun x : List β × ℕ => x.1.drop x.2) QMCNumericRuntime.parser_drop_poly (Poly.pair hl hn)

@[fun_prop] theorem pa_reverse_c {α β : Type} [Coding α] [Coding β] [Inhabited β] {l : α → List β}
    (hl : Poly l) : Poly (fun x => (l x).reverse) :=
  Poly.comp QMCNumericRuntime.parser_reverse_poly hl

@[fun_prop] theorem pa_range_len {α β : Type} [Coding α] [Coding β] [Inhabited β] {l : α → List β}
    (h : Poly l) : Poly (fun x => List.range (l x).length) :=
  Poly.comp (f := fun xs : List β => List.range xs.length) Poly.list_indices h

@[fun_prop] theorem pa_ne {α : Type} [Coding α] {f g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => decide (f x ≠ g x)) := by
  have : Poly (fun x => !decide (f x = g x)) := by fun_prop
  simpa only [decide_not] using this

@[fun_prop] theorem pa_int_sub {α : Type} [Coding α] {f g : α → ℤ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => f x - g x) :=
  Poly.comp (f := fun x : ℤ × ℤ => x.1 - x.2) ⟨PolyProgram.intSub⟩ (Poly.pair hf hg)

@[fun_prop] theorem pa_int_cast {α : Type} [Coding α] {f : α → ℕ} (hf : Poly f) :
    Poly (fun x => ((f x : ℕ) : ℤ)) :=
  Poly.comp (f := fun n : ℕ => (n : ℤ)) ⟨PolyProgram.intOfNat⟩ hf

theorem pa_getD_eq {β : Type} [Inhabited β] (l : List β) (i : ℕ) (d : β) :
    l[i]?.getD d = if i < l.length then l[i]?.getD default else d := by
  split_ifs with h
  · rw [List.getElem?_eq_getElem h]; rfl
  · rw [List.getElem?_eq_none (by omega)]; rfl

@[fun_prop] theorem pa_getD_var {α β : Type} [Coding α] [Coding β] [Inhabited β] {l : α → List β}
    {i : α → ℕ} {d : α → β} (hl : Poly l) (hi : Poly i) (hd : Poly d) :
    Poly (fun x => (l x)[i x]?.getD (d x)) := by
  have e : (fun x => (l x)[i x]?.getD (d x)) =
      fun x => if i x < (l x).length then (l x)[i x]?.getD default else d x :=
    funext fun x => pa_getD_eq _ _ _
  rw [e]
  exact Poly.ite_prop (Poly.nat_lt_comp hi (Poly.comp Poly.list_length hl))
    (Poly.list_getD_comp default hl hi) hd

theorem poly_pq : Poly pq := by
  unfold pq; fun_prop

theorem poly_ptab : Poly ptab := by
  unfold ptab pq; fun_prop

theorem poly_pk : Poly pk := by
  unfold pk poff pq; fun_prop

theorem poly_pn : Poly pn := by
  unfold pn poff pq; fun_prop

theorem poly_pA : Poly pA := by
  unfold pA poff pq; fun_prop

theorem poly_pα : Poly pα := by
  unfold pα pn poff pq; fun_prop

theorem poly_py : Poly py := by
  unfold py pn poff pq; fun_prop

theorem poly_candBF : Poly (fun x : List Unit × ℕ × ℕ => candBF x.1 x.2.1 x.2.2) := by
  unfold candBF; fun_prop

theorem pa_getD_le (l : List ℕ) (i : ℕ) : (enc (l[i]?.getD 0)).length ≤ (enc l).length := by
  cases h : l[i]? with
  | none => simp [pa_enc_nat]
  | some v =>
    simp only [Option.getD_some]
    exact pa_enc_list_mem l v (List.mem_of_getElem? h)

theorem pa_T_add (T : TF) : (enc T.2.2.2.1).length ≤ (enc T).length :=
  (pa_enc_fst _).trans ((pa_enc_snd _).trans ((pa_enc_snd _).trans (pa_enc_snd T)))

theorem pa_T_mul (T : TF) : (enc T.2.2.2.2.1).length ≤ (enc T).length :=
  (pa_enc_fst _).trans ((pa_enc_snd _).trans ((pa_enc_snd _).trans ((pa_enc_snd _).trans (pa_enc_snd T))))

theorem pa_T_neg (T : TF) : (enc T.2.2.2.2.2.1).length ≤ (enc T).length :=
  (pa_enc_fst _).trans ((pa_enc_snd _).trans ((pa_enc_snd _).trans ((pa_enc_snd _).trans
    ((pa_enc_snd _).trans (pa_enc_snd T)))))

theorem pa_T_inv (T : TF) : (enc T.2.2.2.2.2.2).length ≤ (enc T).length :=
  (pa_enc_snd _).trans ((pa_enc_snd _).trans ((pa_enc_snd _).trans ((pa_enc_snd _).trans
    ((pa_enc_snd _).trans (pa_enc_snd T)))))

theorem pa_fadd_le (T : TF) (a b : ℕ) : (enc (fadd T a b)).length ≤ (enc T).length :=
  (pa_getD_le _ _).trans (pa_T_add T)

theorem pa_fmul_le (T : TF) (a b : ℕ) : (enc (fmul T a b)).length ≤ (enc T).length :=
  (pa_getD_le _ _).trans (pa_T_mul T)

theorem pa_fneg_le (T : TF) (a : ℕ) : (enc (fneg T a)).length ≤ (enc T).length :=
  (pa_getD_le _ _).trans (pa_T_neg T)

theorem pa_finv_le (T : TF) (a : ℕ) : (enc (finv T a)).length ≤ (enc T).length :=
  (pa_getD_le _ _).trans (pa_T_inv T)

theorem pa_fsub_le (T : TF) (a b : ℕ) : (enc (fsub T a b)).length ≤ (enc T).length :=
  pa_fadd_le T a _

theorem pa_tz_le (T : TF) : (enc (tz T)).length ≤ (enc T).length :=
  (pa_enc_fst _).trans (pa_enc_snd T)

@[fun_prop] theorem pa_axpy {α : Type} [Coding α] {T : α → TF} {a : α → ℕ} {u v : α → List ℕ}
    (hT : Poly T) (ha : Poly a) (hu : Poly u) (hv : Poly v) :
    Poly (fun x => axpy (T x) (a x) (u x) (v x)) := by
  unfold axpy; fun_prop

@[fun_prop] theorem pa_scaleV {α : Type} [Coding α] {T : α → TF} {a : α → ℕ} {u : α → List ℕ}
    (hT : Poly T) (ha : Poly a) (hu : Poly u) :
    Poly (fun x => scaleV (T x) (a x) (u x)) := by
  unfold scaleV; fun_prop

theorem pa_axpy_length (T : TF) (a : ℕ) (u v : List ℕ) : (axpy T a u v).length ≤ v.length := by
  unfold axpy; simp

theorem pa_axpy_le (T : TF) (a : ℕ) (u v : List ℕ) :
    ∀ w ∈ axpy T a u v, (enc w).length ≤ (enc T).length := by
  unfold axpy; intro w hw
  simp only [List.mem_map] at hw
  obtain ⟨p, -, rfl⟩ := hw
  exact pa_fsub_le _ _ _

theorem pa_reduceRow_inv (T : TF) (piv : List (ℕ × List ℕ)) (r : List ℕ) :
    ∀ (pre : List (ℕ × List ℕ)) (g : List ℕ), g.length ≤ r.length →
      (pre.foldl (fun r pr => axpy T (r[pr.1]?.getD (tz T)) pr.2 r) g).length ≤ r.length := by
  intro pre
  induction pre with
  | nil => intro g h1; exact h1
  | cons pr pre ih =>
    intro g h1
    simp only [List.foldl_cons]
    exact ih _ ((pa_axpy_length _ _ _ _).trans h1)

theorem pa_reduceRow_length (T : TF) (piv : List (ℕ × List ℕ)) (r : List ℕ) :
    (reduceRow T piv r).length ≤ r.length :=
  pa_reduceRow_inv T piv r piv r le_rfl

theorem pa_reduceRow_closed :
    Poly (fun x : TF × (List (ℕ × List ℕ) × List ℕ) => reduceRow x.1 x.2.1 x.2.2) := by
  unfold reduceRow
  apply pa_foldl_inv (α := TF × (List (ℕ × List ℕ) × List ℕ)) (γ := List ℕ) (β := ℕ × List ℕ)
    (op := fun a g pr => axpy a.1 (g[pr.1]?.getD (tz a.1)) pr.2 g)
    (xs := fun a => a.2.1) (g0 := fun a => a.2.2) (by fun_prop) (by fun_prop) (by fun_prop)
    (fun a _ g => g.length ≤ a.2.2.length ∧ ∀ v ∈ g, v ∈ a.2.2 ∨ (enc v).length ≤ (enc a.1).length)
    (fun a => ⟨le_rfl, fun v hv => Or.inl hv⟩)
    (fun a k g b h _ => ⟨(pa_axpy_length _ _ _ _).trans h.1,
      fun v hv => Or.inr (pa_axpy_le _ _ _ _ v hv)⟩)
    (Polynomial.X * (2 * Polynomial.X + 1))
  intro a k g h _
  have hT : (enc a.1).length ≤ (enc a).length := pa_enc_fst a
  have hr : (enc a.2.2).length ≤ (enc a).length :=
    (pa_enc_snd a.2).trans (pa_enc_snd a)
  have hlen : g.length ≤ (enc a).length :=
    h.1.trans ((pa_enc_list_length a.2.2).trans hr)
  have := pa_enc_list_le g (enc a).length (fun v hv => by
    rcases h.2 v hv with hv | hv
    · exact (pa_enc_list_mem a.2.2 v hv).trans hr
    · omega)
  have h2 := Nat.mul_le_mul_right (2 * (enc a).length + 1) hlen
  simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_ofNat,
    Polynomial.eval_one]
  omega

@[fun_prop] theorem pa_reduceRow {α : Type} [Coding α] {T : α → TF} {piv : α → List (ℕ × List ℕ)}
    {r : α → List ℕ} (hT : Poly T) (hp : Poly piv) (hr : Poly r) :
    Poly (fun x => reduceRow (T x) (piv x) (r x)) :=
  Poly.comp pa_reduceRow_closed (Poly.pair hT (Poly.pair hp hr))

@[fun_prop] theorem pa_gaussStep {α : Type} [Coding α] {T : α → TF}
    {piv : α → List (ℕ × List ℕ)} {r : α → List ℕ} (hT : Poly T)
    (hp : Poly piv) (hr : Poly r) :
    Poly (fun x => gaussStep (T x) (piv x) (r x)) := by
  unfold gaussStep
  dsimp only
  fun_prop

theorem pa_gaussStep_inv (T : TF) (piv : List (ℕ × List ℕ)) (r : List ℕ) (W : ℕ)
    (hr : r.length ≤ W)
    (h : ∀ pr ∈ piv, pr.1 < W ∧ pr.2.length ≤ W ∧ ∀ v ∈ pr.2, (enc v).length ≤ (enc T).length) :
    (gaussStep T piv r).length ≤ piv.length + 1 ∧
    ∀ pr ∈ gaussStep T piv r, pr.1 < W ∧ pr.2.length ≤ W ∧
      ∀ v ∈ pr.2, (enc v).length ≤ (enc T).length := by
  have hlen := pa_reduceRow_length T piv r
  unfold gaussStep
  dsimp only
  split_ifs with hp
  · refine ⟨by simp, ?_⟩
    intro pr hpr
    simp only [List.mem_append, List.mem_map, List.mem_singleton] at hpr
    rcases hpr with ⟨pr0, hpr0, rfl⟩ | rfl
    · obtain ⟨h1, h2, -⟩ := h pr0 hpr0
      exact ⟨h1, (pa_axpy_length _ _ _ _).trans h2, pa_axpy_le _ _ _ _⟩
    · refine ⟨by omega, by unfold scaleV; simp; omega, ?_⟩
      intro v hv
      unfold scaleV at hv
      simp only [List.mem_map] at hv
      obtain ⟨b, -, rfl⟩ := hv
      exact pa_fmul_le _ _ _
  · exact ⟨by omega, h⟩

theorem pa_gauss_closed :
    Poly (fun x : TF × List (List ℕ) => gauss x.1 x.2) := by
  unfold gauss
  apply pa_foldl_inv (α := TF × List (List ℕ)) (γ := List (ℕ × List ℕ))
    (β := List ℕ) (op := fun a piv r => gaussStep a.1 piv r)
    (xs := fun a => a.2) (g0 := fun _ => []) (by fun_prop) (by fun_prop) (by fun_prop)
    (fun a k piv => piv.length ≤ k ∧ ∀ pr ∈ piv, pr.1 < (enc a.2).length ∧
      pr.2.length ≤ (enc a.2).length ∧ ∀ v ∈ pr.2, (enc v).length ≤ (enc a.1).length)
    (fun a => ⟨by simp, by simp⟩)
    (fun a k g b h hb => by
      have hb' : b.length ≤ (enc a.2).length :=
        (pa_enc_list_length b).trans (pa_enc_list_mem _ _ hb)
      obtain ⟨h1, h2⟩ := pa_gaussStep_inv a.1 g b _ hb' h.2
      exact ⟨by omega, h2⟩)
    (Polynomial.X * (2 * (2 * Polynomial.X + 1 + Polynomial.X * (2 * Polynomial.X + 1)) + 1))
  intro a k g h hk
  set N := (enc a).length
  have hT : (enc a.1).length ≤ N := pa_enc_fst a
  have hM : (enc a.2).length ≤ N := pa_enc_snd a
  have hg : g.length ≤ N := h.1.trans (hk.trans ((pa_enc_list_length _).trans hM))
  have hS : ∀ pr ∈ g, (enc pr).length ≤ 2 * N + 1 + N * (2 * N + 1) := by
    intro pr hpr
    obtain ⟨h1, h2, h3⟩ := h.2 pr hpr
    rw [pa_enc_pair, pa_enc_nat]
    have e1 : pr.1.size ≤ N := (pa_size_le_self _).trans (by omega)
    have e2 := (pa_enc_list_le pr.2 N (fun v hv => (h3 v hv).trans hT)).trans
      (Nat.mul_le_mul_right (2 * N + 1) (h2.trans hM))
    omega
  have := (pa_enc_list_le g _ hS).trans (Nat.mul_le_mul_right _ hg)
  simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_ofNat,
    Polynomial.eval_one]
  exact this

@[fun_prop] theorem pa_gauss {α : Type} [Coding α] {T : α → TF}
    {M : α → List (List ℕ)} (hT : Poly T) (hM : Poly M) :
    Poly (fun x => gauss (T x) (M x)) :=
  Poly.comp (f := fun y : TF × List (List ℕ) => gauss y.1 y.2)
    (g := fun x => (T x, M x)) pa_gauss_closed (Poly.pair hT hM)

@[fun_prop] theorem pa_kernelVec {α : Type} [Coding α] [Inhabited α] {T : α → TF}
    {ms : α → List (List ℕ)} {piv : α → List (ℕ × List ℕ)} (hT : Poly T) (hm : Poly ms)
    (hp : Poly piv) : Poly (fun x => kernelVec (T x) (ms x).length (piv x)) := by
  unfold kernelVec
  dsimp only
  fun_prop

theorem pa_mOf_eq (d : ℕ) : mOf d = d * d * d := by unfold mOf; ring

@[fun_prop] theorem pa_mOf {α : Type} [Coding α] {d : α → ℕ} (h : Poly d) :
    Poly (fun x => mOf (d x)) := by
  simp only [pa_mOf_eq]; fun_prop

@[fun_prop] theorem pa_Bof {α : Type} [Coding α] {d k A : α → ℕ} (h1 : Poly d) (h2 : Poly k)
    (h3 : Poly A) : Poly (fun x => Bof (d x) (k x) (A x)) := by
  unfold Bof; fun_prop

@[fun_prop] theorem pa_wsum {α : Type} [Coding α] [Inhabited α] {l : α → List ℕ} {w : ℕ → ℕ}
    (hw : Poly w) (hl : Poly l) : Poly (fun x => wsum (l x) w) := by
  unfold wsum; fun_prop

@[fun_prop] theorem pa_eligible {α : Type} [Coding α] [Inhabited α] {m A K B W C : α → ℕ}
    {u : α → List ℕ} (h1 : Poly m) (h2 : Poly A) (h3 : Poly K) (h4 : Poly B) (h5 : Poly W)
    (h6 : Poly C) (hu : Poly u) :
    Poly (fun x => eligible (m x) (A x) (K x) (B x) (W x) (C x) (u x)) := by
  unfold eligible
  have h0 : Poly (fun _ : ℕ => 1) := by fun_prop
  have h1 : Poly (fun j : ℕ => j - 1) := by fun_prop
  have h2 : Poly (fun j : ℕ => if 2 ≤ j then 1 else 0) := by fun_prop
  fun_prop

theorem poly_mons : Poly (fun x : List Unit × ℕ × ℕ × ℕ × ℕ × ℕ =>
    mons x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2) := by
  unfold mons; fun_prop

@[fun_prop] theorem pa_mons {α : Type} [Coding α] {pad : α → List Unit} {d k A W C : α → ℕ}
    (h0 : Poly pad) (h1 : Poly d) (h2 : Poly k) (h3 : Poly A) (h4 : Poly W) (h5 : Poly C) :
    Poly (fun x => mons (pad x) (d x) (k x) (A x) (W x) (C x)) :=
  Poly.comp (f := fun x : List Unit × ℕ × ℕ × ℕ × ℕ × ℕ =>
    mons x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2) poly_mons
    (Poly.pair h0 (Poly.pair h1 (Poly.pair h2 (Poly.pair h3 (Poly.pair h4 h5)))))

def pa_zipR (l : List ℕ) (d : ℕ) : List (ℕ × ℕ) := (l.take d).zip (List.range (l.take d).length)

theorem pa_zip_range (l : List ℕ) (d : ℕ) : l.zip (List.range d) = pa_zipR l d := by
  unfold pa_zipR
  apply List.ext_getElem
  · simp only [List.length_zip, List.length_range, List.length_take]; omega
  · intro i h1 h2
    simp [List.getElem_zip, List.getElem_take, List.getElem_range]

@[fun_prop] theorem pa_zipR_c {α : Type} [Coding α] [Inhabited α] {l : α → List ℕ} {d : α → ℕ}
    (h1 : Poly l) (h2 : Poly d) : Poly (fun x => pa_zipR (l x) (d x)) := by
  unfold pa_zipR; fun_prop

theorem poly_keysOf : Poly (fun x : List Unit × ℕ × ℕ × ℕ => keysOf x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  unfold keysOf
  simp only [pa_zip_range]
  fun_prop

@[fun_prop] theorem pa_keysOf {α : Type} [Coding α] {pad : α → List Unit} {d m W : α → ℕ}
    (h0 : Poly pad) (h1 : Poly d) (h2 : Poly m) (h3 : Poly W) :
    Poly (fun x => keysOf (pad x) (d x) (m x) (W x)) :=
  Poly.comp (f := fun x : List Unit × ℕ × ℕ × ℕ => keysOf x.1 x.2.1 x.2.2.1 x.2.2.2) poly_keysOf
    (Poly.pair h0 (Poly.pair h1 (Poly.pair h2 h3)))

theorem pa_range_filter (k n : ℕ) :
    (List.range n).filter (fun i => decide (i < k)) = List.range (min k n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, ih]
    by_cases h : n < k
    · rw [show min k (n + 1) = min k n + 1 by omega, List.range_succ, show min k n = n by omega]
      simp [h]
    · rw [show min k (n + 1) = min k n by omega]
      simp [h]

def pa_rwE (d t : ℕ) (s e : List ℕ) : List ℕ :=
  [t + lsum (s.map (fun x => x - 1)), (s.filter (fun x => decide (x = 0))).length] ++
    ((List.range e.length).filter (fun i => decide (i < d))).map
      (fun j => (s.filter (fun x => decide (x = j + 1))).length)

theorem pa_leq_rwExp (d t : ℕ) (s e : List ℕ) : leq (rwExp d t s) e = leq (pa_rwE d t s e) e := by
  have hf := pa_range_filter d e.length
  by_cases h : d ≤ e.length
  · unfold pa_rwE rwExp; rw [hf, min_eq_left h]
  · have l1 : (rwExp d t s).length ≠ e.length := by simp [rwExp]; omega
    have l2 : (pa_rwE d t s e).length ≠ e.length := by simp [pa_rwE, hf]; omega
    unfold leq; simp [l1, l2]

theorem pa_sum_sign (L : List (List ℕ)) : (L.map rwSign).sum =
    ((L.filter (fun s => decide (lsum (s.map (fun x => x - 1)) % 2 = 0))).length : ℤ) -
    ((L.filter (fun s => !decide (lsum (s.map (fun x => x - 1)) % 2 = 0))).length : ℤ) := by
  induction L with
  | nil => simp
  | cons s L ih =>
    simp only [List.map_cons, List.sum_cons, List.filter_cons, ih]
    unfold rwSign
    generalize lsum (s.map (fun x => x - 1)) = n
    rcases Nat.even_or_odd n with h | h
    · have h2 : n % 2 = 0 := Nat.even_iff.mp h
      simp only [h2, decide_true, Bool.not_true, if_true, h.neg_one_pow, List.length_cons]
      simp; push_cast; ring
    · have h2 : n % 2 = 1 := Nat.odd_iff.mp h
      simp only [h2, Odd.neg_one_pow h, List.length_cons]
      simp; push_cast; ring

theorem pa_tabVal_eq (pad : List Unit) (d t c : ℕ) (e : List ℕ) : tabVal pad d t c e =
    ((((bvecs pad (d + 1) c).filter (fun s => leq (pa_rwE d t s e) e)).filter
        (fun s => decide (lsum (s.map (fun x => x - 1)) % 2 = 0))).length : ℤ) -
    ((((bvecs pad (d + 1) c).filter (fun s => leq (pa_rwE d t s e) e)).filter
        (fun s => !decide (lsum (s.map (fun x => x - 1)) % 2 = 0))).length : ℤ) := by
  unfold tabVal; simp only [pa_leq_rwExp]; exact pa_sum_sign _

@[fun_prop] theorem pa_tabVal {α : Type} [Coding α] [Inhabited α] {pad : α → List Unit}
    {d t c : α → ℕ} {e : α → List ℕ} (h0 : Poly pad) (h1 : Poly d) (h2 : Poly t) (h3 : Poly c)
    (h4 : Poly e) : Poly (fun x => tabVal (pad x) (d x) (t x) (c x) (e x)) := by
  simp only [pa_tabVal_eq]
  unfold pa_rwE
  fun_prop

@[fun_prop] theorem pa_entry {α : Type} [Coding α] [Inhabited α] {pad : α → List Unit}
    {T : α → TF} {d m a y : α → ℕ} {e u : α → List ℕ} (h0 : Poly pad) (hT : Poly T)
    (hd : Poly d) (hm : Poly m) (ha : Poly a) (hy : Poly y) (he : Poly e) (hu : Poly u) :
    Poly (fun x => entry (pad x) (T x) (d x) (m x) (a x) (y x) (e x) (u x)) := by
  unfold entry; fun_prop

@[fun_prop] theorem pa_rows {α : Type} [Coding α] [Inhabited α] {pad : α → List Unit}
    {T : α → TF} {d m : α → ℕ} {as ys : α → List ℕ} {ks ms : α → List (List ℕ)}
    (h0 : Poly pad) (hT : Poly T) (hd : Poly d) (hm : Poly m)
    (ha : Poly as) (hy : Poly ys) (hk : Poly ks) (hms : Poly ms) :
    Poly (fun x => rows (pad x) (T x) (d x) (m x) (as x) (ys x) (ks x) (ms x)) := by
  unfold rows
  fun_prop

theorem poly_interpQ : Poly (fun x : List Unit × TF × ℕ × ℕ × List ℕ × List ℕ × (ℕ × ℕ × ℕ) =>
    interpQ x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2) := by
  unfold interpQ
  dsimp only
  fun_prop

theorem pa_evalP_closed : Poly (fun p : TF × List ℕ × ℕ => evalP p.1 p.2.1 p.2.2) := by
  unfold evalP
  apply pa_foldl_inv (α := TF × List ℕ × ℕ) (γ := ℕ) (β := ℕ)
    (op := fun p acc a => fadd p.1 (fmul p.1 acc p.2.2) a)
    (xs := fun p => p.2.1.reverse) (g0 := fun p => tz p.1) (by fun_prop) (by fun_prop) (by fun_prop)
    (fun p _ g => (enc g).length ≤ (enc p.1).length)
    (fun p => pa_tz_le p.1)
    (fun p _ _ _ _ _ => pa_fadd_le _ _ _)
    Polynomial.X
  intro p _ g h _
  simp only [Polynomial.eval_X]
  exact h.trans (pa_enc_fst p)

@[fun_prop] theorem pa_evalP {α : Type} [Coding α] {T : α → TF} {c : α → List ℕ} {y : α → ℕ}
    (h1 : Poly T) (h2 : Poly c) (h3 : Poly y) : Poly (fun x => evalP (T x) (c x) (y x)) :=
  Poly.comp (f := fun p : TF × List ℕ × ℕ => evalP p.1 p.2.1 p.2.2) pa_evalP_closed
    (Poly.pair h1 (Poly.pair h2 h3))

@[fun_prop] theorem pa_keep {α : Type} [Coding α] [Inhabited α] {T : α → TF} {A : α → ℕ}
    {as ys c : α → List ℕ} (h1 : Poly T) (h2 : Poly A) (h3 : Poly as) (h4 : Poly ys)
    (h5 : Poly c) : Poly (fun x => keep (T x) (A x) (as x) (ys x) (c x)) := by
  unfold keep agreeCount; fun_prop

theorem pa_memL_poly : Poly (fun p : List (List ℕ) × List ℕ => memL p.1 p.2) := by
  unfold memL; fun_prop

theorem pa_dedupStep_poly :
    Poly (fun p : List (List ℕ) × (List (List ℕ) × List ℕ) => dedupStep p.2.1 p.2.2) := by
  unfold dedupStep
  exact Poly.ite (Poly.comp (f := fun p : List (List ℕ) × List ℕ => memL p.1 p.2) pa_memL_poly Poly.snd)
    (by fun_prop)
    (Poly.comp Poly.list_append (Poly.pair (by fun_prop)
      (Poly.comp Poly.list_cons (Poly.pair (by fun_prop) (Automatic.Poly.const _)))))

theorem pa_dedupFold_size (l : List (List ℕ)) (acc : List (List ℕ)) :
    (enc (l.foldl dedupStep acc)).length ≤ (enc acc).length + (enc l).length := by
  induction l generalizing acc with
  | nil => simp
  | cons v l ih =>
    simp only [List.foldl_cons]
    have h1 := ih (dedupStep acc v)
    have h2 : (enc (dedupStep acc v)).length ≤ (enc acc).length + (2 * (enc v).length + 1) := by
      unfold dedupStep; split_ifs
      · omega
      · rw [pa_enc_list_append, pa_enc_list_single]
    have h3 : (enc (v :: l)).length = 2 * (enc v).length + 1 + (enc l).length :=
      EncodedList.cons_length _ _ _
    omega

theorem pa_dedupL_poly : Poly dedupL := by
  unfold dedupL
  refine FptBridge.poly_foldl (op := fun (_ : List (List ℕ)) acc v => dedupStep acc v) (xs := id)
    (g0 := fun _ => []) pa_dedupStep_poly Poly.identity (Automatic.Poly.const _) Polynomial.X ?_
  intro L pre suf hL
  have h1 : (enc (pre.foldl (fun acc v => dedupStep acc v) [])).length ≤ _ :=
    pa_dedupFold_size pre []
  have h2 : (enc L).length = (enc pre).length + (enc suf).length := by
    simp only [id] at hL; rw [hL, pa_enc_list_append]
  simp only [Polynomial.eval_X]
  have h3 : (enc ([] : List (List ℕ))).length = 0 := rfl
  omega

theorem poly_prune : Poly (fun x : TF × ℕ × List ℕ × List ℕ × List (List ℕ) =>
    prune x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) := by
  unfold prune
  exact Poly.comp pa_dedupL_poly (by fun_prop)

end RSC
end

section
set_option linter.unusedSectionVars false

namespace RSC

open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

theorem pb_foldl_inv {α β γ : Type} [Coding α] [Coding β] [Coding γ]
    {op : α → γ → β → γ} {xs : α → List β} {g0 : α → γ}
    (hop : Poly (fun p : α × (γ × β) => op p.1 p.2.1 p.2.2))
    (hxs : Poly xs) (hg : Poly g0)
    (I : α → γ → Prop) (h0 : ∀ a, I a (g0 a))
    (hstep : ∀ a g b, I a g → b ∈ xs a → I a (op a g b))
    (B : Polynomial ℕ)
    (hB : ∀ a g, I a g → (enc g).length ≤ B.eval (enc a).length) :
    Poly (fun a => (xs a).foldl (op a) (g0 a)) := by
  apply FptBridge.poly_foldl hop hxs hg B
  intro a pre suf hps
  have key : ∀ (l : List β) (g : γ), (∀ b ∈ l, b ∈ xs a) → I a g → I a (l.foldl (op a) g) := by
    intro l
    induction l with
    | nil => intro g _ h; simpa using h
    | cons b l ih =>
      intro g hl h
      simp only [List.foldl_cons]
      exact ih (op a g b) (fun b' hb' => hl b' (by simp [hb'])) (hstep a g b h (hl b (by simp)))
  exact hB a _ (key pre (g0 a) (fun b hb => by rw [hps]; exact List.mem_append_left _ hb) (h0 a))

theorem pb_foldl_pres {β γ : Type} (P : γ → Prop) (f : γ → β → γ) (l : List β) (acc : γ)
    (h0 : P acc) (hf : ∀ g b, P g → P (f g b)) : P (l.foldl f acc) := by
  induction l generalizing acc with
  | nil => exact h0
  | cons b l ih => exact ih _ (hf _ _ h0)

theorem pb_enc_nat (x : ℕ) : (enc x).length = x.size := Nat.size_eq_bits_len x

theorem pb_enc_pair {β γ : Type} [Coding β] [Coding γ] (x : β × γ) :
    (enc x).length = 2 * (enc x.1).length + 1 + (enc x.2).length :=
  encodePair_length _ _ x

theorem pb_enc_fst {β γ : Type} [Coding β] [Coding γ] (x : β × γ) :
    (enc x.1).length ≤ (enc x).length := by rw [pb_enc_pair]; omega

theorem pb_enc_snd {β γ : Type} [Coding β] [Coding γ] (x : β × γ) :
    (enc x.2).length ≤ (enc x).length := by rw [pb_enc_pair]; omega

theorem pb_enc_list_le {β : Type} [Coding β] (l : List β) (S : ℕ)
    (h : ∀ v ∈ l, (enc v).length ≤ S) : (enc l).length ≤ l.length * (2 * S + 1) :=
  EncodedList.length_bound enc l S h

theorem pb_enc_list_length {β : Type} [Coding β] (l : List β) : l.length ≤ (enc l).length :=
  EncodedList.length_le enc l

theorem pb_enc_list_mem {β : Type} [Coding β] (l : List β) (v : β) (h : v ∈ l) :
    (enc v).length ≤ (enc l).length :=
  EncodedList.member_length enc l v h

theorem pb_enc_snoc {β : Type} [Coding β] (l : List β) (v : β) :
    (enc (l ++ [v])).length = (enc l).length + 2 * (enc v).length + 1 := by
  show (encodeList enc (l ++ [v])).length = (encodeList enc l).length + 2 * (enc v).length + 1
  rw [EncodedList.append]
  simp [encodeList, quote_length]
  omega

theorem pb_getD_size (l : List ℕ) (i : ℕ) : (l[i]?.getD 0).size ≤ (enc l).length := by
  cases h : l[i]? with
  | none => simp
  | some v =>
    simp only [Option.getD_some]
    rw [← pb_enc_nat]
    exact pb_enc_list_mem l v (List.mem_iff_getElem?.mpr ⟨i, h⟩)

theorem pb_T_add (T : TF) : (enc T.2.2.2.1).length ≤ (enc T).length :=
  (pb_enc_fst _).trans ((pb_enc_snd _).trans ((pb_enc_snd _).trans (pb_enc_snd _)))
theorem pb_T_mul (T : TF) : (enc T.2.2.2.2.1).length ≤ (enc T).length :=
  (pb_enc_fst _).trans ((pb_enc_snd _).trans ((pb_enc_snd _).trans ((pb_enc_snd _).trans
    (pb_enc_snd _))))
theorem pb_T_neg (T : TF) : (enc T.2.2.2.2.2.1).length ≤ (enc T).length :=
  (pb_enc_fst _).trans ((pb_enc_snd _).trans ((pb_enc_snd _).trans ((pb_enc_snd _).trans
    ((pb_enc_snd _).trans (pb_enc_snd _)))))
theorem pb_T_inv (T : TF) : (enc T.2.2.2.2.2.2).length ≤ (enc T).length :=
  (pb_enc_snd _).trans ((pb_enc_snd _).trans ((pb_enc_snd _).trans ((pb_enc_snd _).trans
    ((pb_enc_snd _).trans (pb_enc_snd _)))))

theorem pb_fadd_sz (T : TF) (a b : ℕ) : (fadd T a b).size ≤ (enc T).length :=
  (pb_getD_size _ _).trans (pb_T_add T)
theorem pb_fmul_sz (T : TF) (a b : ℕ) : (fmul T a b).size ≤ (enc T).length :=
  (pb_getD_size _ _).trans (pb_T_mul T)
theorem pb_fneg_sz (T : TF) (a : ℕ) : (fneg T a).size ≤ (enc T).length :=
  (pb_getD_size _ _).trans (pb_T_neg T)
theorem pb_finv_sz (T : TF) (a : ℕ) : (finv T a).size ≤ (enc T).length :=
  (pb_getD_size _ _).trans (pb_T_inv T)
theorem pb_tz_sz (T : TF) : (tz T).size ≤ (enc T).length := by
  have := (pb_enc_fst T.2).trans (pb_enc_snd T)
  rw [pb_enc_nat] at this; exact this
theorem pb_to1_sz (T : TF) : (to1 T).size ≤ (enc T).length := by
  have := (pb_enc_fst T.2.2).trans ((pb_enc_snd T.2).trans (pb_enc_snd T))
  rw [pb_enc_nat] at this; exact this

theorem pb_fsum_sz (T : TF) (xs : List ℕ) : (fsum T xs).size ≤ (enc T).length :=
  pb_foldl_pres (fun v : ℕ => v.size ≤ (enc T).length) _ xs _ (pb_tz_sz T)
    (fun _ _ _ => pb_fadd_sz _ _ _)

def pbRes (N S : ℕ) (l : List ℕ) : Prop := l.length ≤ N ∧ ∀ v ∈ l, v.size ≤ S

theorem pb_rng_length (pad : List Unit) (s : ℕ) : (rng pad s).length ≤ pad.length := by
  unfold rng; exact (List.length_filter_le _ _).trans (by simp)

theorem pb_res_enc (N S X : ℕ) (l : List ℕ) (h : pbRes N S l) (hN : N ≤ X) (hS : S ≤ X) :
    (enc l).length ≤ X * (2 * X + 1) := by
  have h1 := pb_enc_list_le l X (fun v hv => by rw [pb_enc_nat]; exact (h.2 v hv).trans hS)
  have h2 : l.length * (2 * X + 1) ≤ X * (2 * X + 1) := Nat.mul_le_mul_right _ (h.1.trans hN)
  omega

theorem pb_getD_eq {β : Type} [Inhabited β] (l : List β) (i : ℕ) (d : β) :
    l[i]?.getD d = if i < l.length then l[i]?.getD default else d := by
  split_ifs with h
  · simp [List.getElem?_eq_getElem h]
  · rw [List.getElem?_eq_none (by omega)]; rfl

@[fun_prop] theorem pb_getD_var {α β : Type} [Coding α] [Coding β] [Inhabited β] {l : α → List β}
    {i : α → ℕ} {d : α → β} (hl : Poly l) (hi : Poly i) (hd : Poly d) :
    Poly (fun x => (l x)[i x]?.getD (d x)) := by
  have e : (fun x => (l x)[i x]?.getD (d x)) =
      fun x => if i x < (l x).length then (l x)[i x]?.getD default else d x :=
    funext fun x => pb_getD_eq _ _ _
  rw [e]; fun_prop

theorem pb_head_eq {β : Type} [Inhabited β] (l : List β) (d : β) :
    l.head?.getD d = if l.isEmpty then d else l.head?.getD default := by
  cases l <;> simp

@[fun_prop] theorem pb_head_var {α β : Type} [Coding α] [Coding β] [Inhabited β] {l : α → List β}
    {d : α → β} (hl : Poly l) (hd : Poly d) : Poly (fun x => (l x).head?.getD (d x)) := by
  have e : (fun x => (l x).head?.getD (d x)) =
      fun x => if (l x).isEmpty then d x else (l x).head?.getD default :=
    funext fun x => pb_head_eq _ _
  rw [e]; fun_prop

@[fun_prop] theorem pb_take {α β : Type} [Coding α] [Coding β] [Inhabited β] {l : α → List β}
    {k : α → ℕ} (hl : Poly l) (hk : Poly k) : Poly (fun x => (l x).take (k x)) :=
  Poly.comp (f := fun p : List β × ℕ => p.1.take p.2) QMCNumericRuntime.parser_take_poly (Poly.pair hl hk)

@[fun_prop] theorem pb_range_len {α β : Type} [Coding α] [Coding β] [Inhabited β] {l : α → List β}
    (h : Poly l) : Poly (fun x => List.range (l x).length) :=
  Poly.comp (f := fun xs : List β => List.range xs.length) Poly.list_indices h

@[fun_prop] theorem pb_pow_const {α : Type} [Coding α] {f : α → ℕ} (k : ℕ) (hf : Poly f) :
    Poly (fun x => f x ^ k) := by
  induction k with
  | zero => simp only [pow_zero]; exact Automatic.Poly.const 1
  | succ k ih => simp only [pow_succ]; fun_prop

section Ext
variable {α : Type} [Coding α] [Inhabited α]

@[fun_prop] theorem pb_noRoot {pad : α → List Unit} {T : α → TF} {s t : α → ℕ} (h0 : Poly pad)
    (h1 : Poly T) (h2 : Poly s) (h3 : Poly t) :
    Poly (fun x => noRoot (pad x) (T x) (s x) (t x)) := by
  unfold noRoot; fun_prop

@[fun_prop] theorem pb_findQuad {pad : α → List Unit} {T : α → TF} (h0 : Poly pad) (h1 : Poly T) :
    Poly (fun x => findQuad (pad x) (T x)) := by
  unfold findQuad; fun_prop

@[fun_prop] theorem pb_eSw {T : α → TF} {b : α → ℕ} (h1 : Poly T) (h2 : Poly b) :
    Poly (fun x => eSw (T x) (b x)) := by
  unfold eSw; fun_prop

@[fun_prop] theorem pb_eAdd {T : α → TF} {a b : α → ℕ} (h1 : Poly T) (h2 : Poly a) (h3 : Poly b) :
    Poly (fun x => eAdd (T x) (a x) (b x)) := by
  unfold eAdd; fun_prop

@[fun_prop] theorem pb_eMul {T : α → TF} {st : α → ℕ × ℕ} {a b : α → ℕ} (h1 : Poly T)
    (h4 : Poly st) (h2 : Poly a) (h3 : Poly b) :
    Poly (fun x => eMul (T x) (st x) (a x) (b x)) := by
  unfold eMul; fun_prop

@[fun_prop] theorem pb_eNeg {T : α → TF} {a : α → ℕ} (h1 : Poly T) (h2 : Poly a) :
    Poly (fun x => eNeg (T x) (a x)) := by
  unfold eNeg; fun_prop

@[fun_prop] theorem pb_eInv {pad : α → List Unit} {T : α → TF} {st : α → ℕ × ℕ} {a : α → ℕ}
    (h0 : Poly pad) (h1 : Poly T) (h4 : Poly st) (h2 : Poly a) :
    Poly (fun x => eInv (pad x) (T x) (st x) (a x)) := by
  unfold eInv; fun_prop

@[fun_prop] theorem pb_extTF {pad : α → List Unit} {T : α → TF} (h0 : Poly pad) (h1 : Poly T) :
    Poly (fun x => extTF (pad x) (T x)) := by
  unfold extTF; dsimp only; fun_prop

@[fun_prop] theorem pb_derivE {pad : α → List Unit} {T : α → TF} {e : α → List ℕ}
    {G : α → List (List ℕ × ℕ)} (h0 : Poly pad) (h1 : Poly T) (h2 : Poly e) (h3 : Poly G) :
    Poly (fun x => derivE (pad x) (T x) (e x) (G x)) := by
  unfold derivE; fun_prop

@[fun_prop] theorem pb_evalAt {pad : α → List Unit} {T : α → TF} {G : α → List (List ℕ × ℕ)}
    {a : α → ℕ} {zs : α → List ℕ} (h0 : Poly pad) (h1 : Poly T) (h2 : Poly G) (h3 : Poly a)
    (h4 : Poly zs) : Poly (fun x => evalAt (pad x) (T x) (G x) (a x) (zs x)) := by
  unfold evalAt; fun_prop

@[fun_prop] theorem pb_tmul {pad : α → List Unit} {T : α → TF} {L : α → ℕ} {a b : α → List ℕ}
    (h0 : Poly pad) (h1 : Poly T) (h2 : Poly L) (h3 : Poly a) (h4 : Poly b) :
    Poly (fun x => tmul (pad x) (T x) (L x) (a x) (b x)) := by
  unfold tmul; fun_prop

@[fun_prop] theorem pb_tone {pad : α → List Unit} {T : α → TF} {L : α → ℕ}
    (h0 : Poly pad) (h1 : Poly T) (h2 : Poly L) : Poly (fun x => tone (pad x) (T x) (L x)) := by
  unfold tone; fun_prop

@[fun_prop] theorem pb_thasse {pad : α → List Unit} {T : α → TF} {L l : α → ℕ} {f : α → List ℕ}
    (h0 : Poly pad) (h1 : Poly T) (h2 : Poly L) (h3 : Poly l) (h4 : Poly f) :
    Poly (fun x => thasse (pad x) (T x) (L x) (l x) (f x)) := by
  unfold thasse; fun_prop

@[fun_prop] theorem pb_tshift {pad : α → List Unit} {T : α → TF} {L a u : α → ℕ}
    (h0 : Poly pad) (h1 : Poly T) (h2 : Poly L) (h3 : Poly a) (h4 : Poly u) :
    Poly (fun x => tshift (pad x) (T x) (L x) (a x) (u x)) := by
  unfold tshift; fun_prop

@[fun_prop] theorem pb_tadd {T : α → TF} {a b : α → List ℕ} (h1 : Poly T) (h2 : Poly a)
    (h3 : Poly b) : Poly (fun x => tadd (T x) (a x) (b x)) := by
  unfold tadd; fun_prop

end Ext

theorem pb_tmul_res (pad : List Unit) (T : TF) (L : ℕ) (a b : List ℕ) :
    pbRes pad.length (enc T).length (tmul pad T L a b) := by
  unfold tmul pbRes
  refine ⟨by simpa using pb_rng_length pad L, ?_⟩
  intro v hv; simp only [List.mem_map] at hv; obtain ⟨s, -, rfl⟩ := hv; exact pb_fsum_sz _ _

theorem pb_tone_res (pad : List Unit) (T : TF) (L : ℕ) :
    pbRes pad.length (enc T).length (tone pad T L) := by
  unfold tone pbRes
  refine ⟨by simpa using pb_rng_length pad L, ?_⟩
  intro v hv; simp only [List.mem_map] at hv; obtain ⟨s, -, rfl⟩ := hv
  split_ifs
  · exact pb_to1_sz T
  · exact pb_tz_sz T

theorem pb_tshift_res (pad : List Unit) (T : TF) (L a u : ℕ) :
    pbRes pad.length (enc T).length (tshift pad T L a u) := by
  unfold tshift pbRes
  refine ⟨by simpa using pb_rng_length pad L, ?_⟩
  intro v hv; simp only [List.mem_map] at hv; obtain ⟨s, -, rfl⟩ := hv; exact pb_fmul_sz _ _ _

theorem pb_tadd_res (N : ℕ) (T : TF) (a b : List ℕ) (ha : pbRes N (enc T).length a) :
    pbRes N (enc T).length (tadd T a b) := by
  unfold tadd pbRes
  refine ⟨by have := ha.1; simp; omega, ?_⟩
  intro v hv; simp only [List.mem_map] at hv; obtain ⟨s, -, rfl⟩ := hv; exact pb_fadd_sz _ _ _

theorem pb_zeros_res (pad : List Unit) (T : TF) (L : ℕ) :
    pbRes pad.length (enc T).length ((rng pad L).map (fun _ => tz T)) := by
  refine ⟨by simpa using pb_rng_length pad L, ?_⟩
  intro v hv; simp only [List.mem_map] at hv; obtain ⟨s, -, rfl⟩ := hv; exact pb_tz_sz T

theorem pb_ctx {γ : Type} [Coding γ] (c : List Unit × TF × γ) :
    c.1.length ≤ (enc c).length ∧ (enc c.2.1).length ≤ (enc c).length :=
  ⟨(pb_enc_list_length c.1).trans (pb_enc_fst c), (pb_enc_fst c.2).trans (pb_enc_snd c)⟩

theorem pb_ctx_bound {γ : Type} [Coding γ] (c : List Unit × TF × γ) (l : List ℕ)
    (h : pbRes c.1.length (enc c.2.1).length l) :
    (enc l).length ≤ (Polynomial.X * (2 * Polynomial.X + 1) : Polynomial ℕ).eval (enc c).length := by
  simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_ofNat,
    Polynomial.eval_one]
  exact pb_res_enc _ _ _ l h (pb_ctx c).1 (pb_ctx c).2

theorem pb_tpow_closed :
    Poly (fun c : List Unit × TF × ℕ × List ℕ × ℕ => tpow c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2) := by
  unfold tpow
  exact pb_foldl_inv (α := List Unit × TF × ℕ × List ℕ × ℕ) (γ := List ℕ) (β := ℕ)
    (op := fun c acc _ => tmul c.1 c.2.1 c.2.2.1 acc c.2.2.2.1)
    (xs := fun c => rng c.1 c.2.2.2.2) (g0 := fun c => tone c.1 c.2.1 c.2.2.1)
    (by fun_prop) (by fun_prop) (by fun_prop)
    (fun c acc => pbRes c.1.length (enc c.2.1).length acc) (fun c => pb_tone_res _ _ _)
    (fun c g b _ _ => pb_tmul_res _ _ _ _ _) _ (fun c g h => pb_ctx_bound c g h)

@[fun_prop] theorem pb_tpow {α : Type} [Coding α] {pad : α → List Unit} {T : α → TF} {L : α → ℕ}
    {a : α → List ℕ} {e : α → ℕ} (h0 : Poly pad) (h1 : Poly T) (hL : Poly L) (ha : Poly a)
    (he : Poly e) : Poly (fun x => tpow (pad x) (T x) (L x) (a x) (e x)) :=
  Poly.comp (f := fun c : List Unit × TF × ℕ × List ℕ × ℕ => tpow c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2)
    (g := fun x => (pad x, T x, L x, a x, e x)) pb_tpow_closed (by fun_prop)

def pbInner (pad : List Unit) (T : TF) (d L a : ℕ) (f : List ℕ) (t : List ℕ × ℕ) : List ℕ :=
  ((rng pad (d + 1)).zip t.1.tail).foldl
    (fun pr p => tmul pad T L pr (tpow pad T L (thasse pad T L p.1 f) p.2))
    (tshift pad T L a (t.1.head?.getD 0))

theorem pb_inner_closed :
    Poly (fun c : List Unit × TF × ℕ × ℕ × ℕ × List ℕ × (List ℕ × ℕ) =>
      pbInner c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2.1 c.2.2.2.2.2.2) := by
  unfold pbInner
  exact pb_foldl_inv (α := List Unit × TF × ℕ × ℕ × ℕ × List ℕ × (List ℕ × ℕ)) (γ := List ℕ)
    (β := ℕ × ℕ)
    (op := fun c pr p => tmul c.1 c.2.1 c.2.2.2.1 pr (tpow c.1 c.2.1 c.2.2.2.1
      (thasse c.1 c.2.1 c.2.2.2.1 p.1 c.2.2.2.2.2.1) p.2))
    (xs := fun c => (rng c.1 (c.2.2.1 + 1)).zip c.2.2.2.2.2.2.1.tail)
    (g0 := fun c => tshift c.1 c.2.1 c.2.2.2.1 c.2.2.2.2.1 (c.2.2.2.2.2.2.1.head?.getD 0))
    (by fun_prop) (by fun_prop) (by fun_prop)
    (fun c acc => pbRes c.1.length (enc c.2.1).length acc) (fun c => pb_tshift_res _ _ _ _ _)
    (fun c g b _ _ => pb_tmul_res _ _ _ _ _) _ (fun c g h => pb_ctx_bound c g h)

@[fun_prop] theorem pb_inner {α : Type} [Coding α] {pad : α → List Unit} {T : α → TF}
    {d L a : α → ℕ} {f : α → List ℕ} {t : α → List ℕ × ℕ} (h0 : Poly pad) (h1 : Poly T)
    (hd : Poly d) (hL : Poly L) (ha : Poly a) (hf : Poly f) (ht : Poly t) :
    Poly (fun x => pbInner (pad x) (T x) (d x) (L x) (a x) (f x) (t x)) :=
  Poly.comp (f := fun c : List Unit × TF × ℕ × ℕ × ℕ × List ℕ × (List ℕ × ℕ) =>
      pbInner c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2.1 c.2.2.2.2.2.2)
    (g := fun x => (pad x, T x, d x, L x, a x, f x, t x)) pb_inner_closed (by fun_prop)

theorem pb_evalTrunc_eq (pad : List Unit) (T : TF) (d L a : ℕ) (f : List ℕ)
    (G : List (List ℕ × ℕ)) :
    evalTrunc pad T d L a f G = G.foldl (fun acc t => tadd T acc
      ((pbInner pad T d L a f t).map (fun z => fmul T t.2 z))) ((rng pad L).map (fun _ => tz T)) :=
  rfl

theorem pb_evalTrunc_closed :
    Poly (fun c : List Unit × TF × ℕ × ℕ × ℕ × List ℕ × List (List ℕ × ℕ) =>
      evalTrunc c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2.1 c.2.2.2.2.2.2) := by
  simp only [pb_evalTrunc_eq]
  exact pb_foldl_inv (α := List Unit × TF × ℕ × ℕ × ℕ × List ℕ × List (List ℕ × ℕ))
    (γ := List ℕ) (β := List ℕ × ℕ)
    (op := fun c acc t => tadd c.2.1 acc
      ((pbInner c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2.1 t).map
        (fun z => fmul c.2.1 t.2 z)))
    (xs := fun c => c.2.2.2.2.2.2)
    (g0 := fun c => (rng c.1 c.2.2.2.1).map (fun _ => tz c.2.1))
    (by fun_prop) (by fun_prop) (by fun_prop)
    (fun c acc => pbRes c.1.length (enc c.2.1).length acc)
    (fun c => pb_zeros_res _ _ _)
    (fun c g b h _ => pb_tadd_res _ _ _ _ h) _ (fun c g h => pb_ctx_bound c g h)

@[fun_prop] theorem pb_evalTrunc {α : Type} [Coding α] {pad : α → List Unit} {T : α → TF}
    {d L a : α → ℕ} {f : α → List ℕ} {G : α → List (List ℕ × ℕ)} (h0 : Poly pad) (h1 : Poly T)
    (hd : Poly d) (hL : Poly L) (ha : Poly a) (hf : Poly f) (hG : Poly G) :
    Poly (fun x => evalTrunc (pad x) (T x) (d x) (L x) (a x) (f x) (G x)) :=
  Poly.comp (f := fun c : List Unit × TF × ℕ × ℕ × ℕ × List ℕ × List (List ℕ × ℕ) =>
      evalTrunc c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2.1 c.2.2.2.2.2.2)
    (g := fun x => (pad x, T x, d x, L x, a x, f x, G x)) pb_evalTrunc_closed (by fun_prop)

end RSC
end

section
set_option linter.unusedSectionVars false

namespace RSC

open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

def pbUV (G : List (List ℕ × ℕ)) (d j : ℕ) : List ℕ :=
  ((List.range (G.flatMap (fun t => t.1)).length).take (d + 1)).map
    (fun l => if l = j then 1 else 0)

theorem pb_len_le_flat (G : List (List ℕ × ℕ)) (t : List ℕ × ℕ) (ht : t ∈ G) :
    t.1.length ≤ (G.flatMap (fun t => t.1)).length := by
  induction G with
  | nil => simp at ht
  | cons s G ih =>
    simp only [List.flatMap_cons, List.length_append]
    rcases List.mem_cons.mp ht with rfl | h
    · omega
    · have := ih h; omega

theorem pb_zip_range (a : List ℕ) (g : ℕ → ℕ) (k1 k2 : ℕ)
    (h : min a.length k1 = min a.length k2) :
    a.zip ((List.range k1).map g) = a.zip ((List.range k2).map g) := by
  apply List.ext_getElem
  · simp [List.length_zip, h]
  · intro i h1 h2; simp [List.getElem_zip]

theorem pb_derivE_unitV (pad : List Unit) (T : TF) (d j : ℕ) (G : List (List ℕ × ℕ)) :
    derivE pad T (unitV d j) G = derivE pad T (pbUV G d j) G := by
  unfold derivE
  apply List.map_congr_left
  intro t ht
  have hz : t.1.tail.zip (unitV d j) = t.1.tail.zip (pbUV G d j) := by
    unfold unitV pbUV
    rw [List.take_range]
    apply pb_zip_range
    have h1 := pb_len_le_flat G t ht
    have h2 : t.1.tail.length ≤ t.1.length := by simp
    generalize t.1.tail.length = a at h2 ⊢
    generalize t.1.length = b at h1 h2
    generalize (G.flatMap (fun t => t.1)).length = M at h1 ⊢
    omega
  rw [hz]

section Comp
variable {α : Type} [Coding α] [Inhabited α]

@[fun_prop] theorem pb_pbUV {G : α → List (List ℕ × ℕ)} {d j : α → ℕ} (h1 : Poly G) (h2 : Poly d)
    (h3 : Poly j) : Poly (fun x => pbUV (G x) (d x) (j x)) := by
  unfold pbUV; fun_prop

end Comp

def pbNew (pad : List Unit) (T : TF) (d : ℕ) (G : List (List ℕ × ℕ)) (j a b : ℕ) (f : List ℕ)
    (i : ℕ) : ℕ :=
  fmul T (fneg T ((evalTrunc pad T d (i - j + 1) a f G)[i - j]?.getD (tz T)))
    (finv T (fmul T b (fchs pad T i j)))

def pbLiftF (pad : List Unit) (T : TF) (d K : ℕ) (G : List (List ℕ × ℕ)) (j a : ℕ) (β : List ℕ)
    (b : ℕ) : List ℕ :=
  ((rng pad K).filter (fun i => decide (j < i))).foldl
    (fun f i => f ++ [pbNew pad T d G j a b f i]) (β.take (j + 1))

theorem pb_liftC_eq (pad : List Unit) (T : TF) (d K : ℕ) (G : List (List ℕ × ℕ)) (j a : ℕ)
    (β : List ℕ) :
    liftC pad T d K G j a β = (rng pad K).map (fun s => fsum T ((rng pad K).map (fun i =>
      fmul T (fmul T ((pbLiftF pad T d K G j a β
        (evalAt pad T (derivE pad T (pbUV G d j) G) a β))[i]?.getD (tz T))
        (fchs pad T i s)) (fpow pad T (fneg T a) (i - s))))) := by
  rw [← pb_derivE_unitV]; rfl

section Comp2
variable {α : Type} [Coding α] [Inhabited α]

@[fun_prop] theorem pb_new {pad : α → List Unit} {T : α → TF} {d j a b i : α → ℕ}
    {G : α → List (List ℕ × ℕ)} {f : α → List ℕ} (h0 : Poly pad) (h1 : Poly T) (h2 : Poly d)
    (h3 : Poly G) (h4 : Poly j) (h5 : Poly a) (h6 : Poly b) (h7 : Poly f) (h8 : Poly i) :
    Poly (fun x => pbNew (pad x) (T x) (d x) (G x) (j x) (a x) (b x) (f x) (i x)) := by
  unfold pbNew; fun_prop

end Comp2

theorem pb_liftF_closed :
    Poly (fun c : List Unit × TF × ℕ × ℕ × List (List ℕ × ℕ) × ℕ × ℕ × List ℕ × ℕ =>
      pbLiftF c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2.1 c.2.2.2.2.2.2.1
        c.2.2.2.2.2.2.2.1 c.2.2.2.2.2.2.2.2) := by
  unfold pbLiftF
  apply FptBridge.poly_foldl_grow
    (α := List Unit × TF × ℕ × ℕ × List (List ℕ × ℕ) × ℕ × ℕ × List ℕ × ℕ) (γ := List ℕ)
    (β := ℕ)
    (op := fun c f i => f ++ [pbNew c.1 c.2.1 c.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2.1 c.2.2.2.2.2.2.1
      c.2.2.2.2.2.2.2.2 f i])
    (xs := fun c => (rng c.1 c.2.2.2.1).filter (fun i => decide (c.2.2.2.2.2.1 < i)))
    (g0 := fun c => c.2.2.2.2.2.2.2.1.take (c.2.2.2.2.2.1 + 1))
    (by fun_prop) (by fun_prop) (by fun_prop) 0 (2 * Polynomial.X + 1)
  intro c g b
  rw [pb_enc_snoc, pb_enc_nat]
  have h1 : (pbNew c.1 c.2.1 c.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2.1 c.2.2.2.2.2.2.1
      c.2.2.2.2.2.2.2.2 g b).size ≤ (enc c.2.1).length := pb_fmul_sz _ _ _
  have h2 := (pb_ctx c).2
  simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_ofNat,
    Polynomial.eval_one]
  omega

section Comp3
variable {α : Type} [Coding α] [Inhabited α]

@[fun_prop] theorem pb_liftF {pad : α → List Unit} {T : α → TF} {d K j a b : α → ℕ}
    {G : α → List (List ℕ × ℕ)} {β : α → List ℕ} (h0 : Poly pad) (h1 : Poly T) (h2 : Poly d)
    (hK : Poly K) (hG : Poly G) (hj : Poly j) (ha : Poly a) (hβ : Poly β) (hb : Poly b) :
    Poly (fun x => pbLiftF (pad x) (T x) (d x) (K x) (G x) (j x) (a x) (β x) (b x)) :=
  Poly.comp (f := fun c : List Unit × TF × ℕ × ℕ × List (List ℕ × ℕ) × ℕ × ℕ × List ℕ × ℕ =>
      pbLiftF c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2.1 c.2.2.2.2.2.2.1
        c.2.2.2.2.2.2.2.1 c.2.2.2.2.2.2.2.2)
    (g := fun x => (pad x, T x, d x, K x, G x, j x, a x, β x, b x)) pb_liftF_closed (by fun_prop)

@[fun_prop] theorem pb_liftC {pad : α → List Unit} {T : α → TF} {d K j a : α → ℕ}
    {G : α → List (List ℕ × ℕ)} {β : α → List ℕ} (h0 : Poly pad) (h1 : Poly T) (h2 : Poly d)
    (hK : Poly K) (hG : Poly G) (hj : Poly j) (ha : Poly a) (hβ : Poly β) :
    Poly (fun x => liftC (pad x) (T x) (d x) (K x) (G x) (j x) (a x) (β x)) := by
  simp only [pb_liftC_eq]
  fun_prop

@[fun_prop] theorem pb_candLarge {pad : α → List Unit} {T : α → TF} {d K B D : α → ℕ}
    {Q : α → List (List ℕ × ℕ)} (h0 : Poly pad) (h1 : Poly T) (h2 : Poly d) (h3 : Poly K)
    (h4 : Poly B) (h5 : Poly D) (h6 : Poly Q) :
    Poly (fun x => candLarge (pad x) (T x) (d x) (K x) (B x) (D x) (Q x)) := by
  unfold candLarge; fun_prop

@[fun_prop] theorem pb_udec {w : α → List Bool} (h : Poly w) : Poly (fun x => udec (w x)) :=
  Poly.comp poly_udec h
@[fun_prop] theorem pb_ptab {ns : α → List ℕ} (h : Poly ns) : Poly (fun x => ptab (ns x)) :=
  Poly.comp poly_ptab h
@[fun_prop] theorem pb_pq {ns : α → List ℕ} (h : Poly ns) : Poly (fun x => pq (ns x)) :=
  Poly.comp poly_pq h
@[fun_prop] theorem pb_pk {ns : α → List ℕ} (h : Poly ns) : Poly (fun x => pk (ns x)) :=
  Poly.comp poly_pk h
@[fun_prop] theorem pb_pn {ns : α → List ℕ} (h : Poly ns) : Poly (fun x => pn (ns x)) :=
  Poly.comp poly_pn h
@[fun_prop] theorem pb_pA {ns : α → List ℕ} (h : Poly ns) : Poly (fun x => pA (ns x)) :=
  Poly.comp poly_pA h
@[fun_prop] theorem pb_pα {ns : α → List ℕ} (h : Poly ns) : Poly (fun x => pα (ns x)) :=
  Poly.comp poly_pα h
@[fun_prop] theorem pb_py {ns : α → List ℕ} (h : Poly ns) : Poly (fun x => py (ns x)) :=
  Poly.comp poly_py h

@[fun_prop] theorem pb_mons {pad : α → List Unit} {d k A W C : α → ℕ} (h0 : Poly pad)
    (h1 : Poly d) (h2 : Poly k) (h3 : Poly A) (h4 : Poly W) (h5 : Poly C) :
    Poly (fun x => mons (pad x) (d x) (k x) (A x) (W x) (C x)) :=
  Poly.comp (f := fun x : List Unit × ℕ × ℕ × ℕ × ℕ × ℕ =>
      mons x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2)
    (g := fun x => (pad x, d x, k x, A x, W x, C x)) poly_mons (by fun_prop)

@[fun_prop] theorem pb_keysOf {pad : α → List Unit} {d m W : α → ℕ} (h0 : Poly pad)
    (h1 : Poly d) (h2 : Poly m) (h3 : Poly W) :
    Poly (fun x => keysOf (pad x) (d x) (m x) (W x)) :=
  Poly.comp (f := fun x : List Unit × ℕ × ℕ × ℕ => keysOf x.1 x.2.1 x.2.2.1 x.2.2.2)
    (g := fun x => (pad x, d x, m x, W x)) poly_keysOf (by fun_prop)

@[fun_prop] theorem pb_interpQ {pad : α → List Unit} {T : α → TF} {k A : α → ℕ}
    {αs ys : α → List ℕ} {τ : α → ℕ × ℕ × ℕ} (h0 : Poly pad) (h1 : Poly T) (h2 : Poly k)
    (h3 : Poly A) (h4 : Poly αs) (h5 : Poly ys) (h6 : Poly τ) :
    Poly (fun x => interpQ (pad x) (T x) (k x) (A x) (αs x) (ys x) (τ x)) :=
  Poly.comp (f := fun x : List Unit × TF × ℕ × ℕ × List ℕ × List ℕ × (ℕ × ℕ × ℕ) =>
      interpQ x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2)
    (g := fun x => (pad x, T x, k x, A x, αs x, ys x, τ x)) poly_interpQ (by fun_prop)

@[fun_prop] theorem pb_prune {T : α → TF} {A : α → ℕ} {αs ys : α → List ℕ}
    {cands : α → List (List ℕ)} (h1 : Poly T) (h2 : Poly A) (h3 : Poly αs) (h4 : Poly ys)
    (h5 : Poly cands) :
    Poly (fun x => prune (T x) (A x) (αs x) (ys x) (cands x)) :=
  Poly.comp (f := fun x : TF × ℕ × List ℕ × List ℕ × List (List ℕ) =>
      prune x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
    (g := fun x => (T x, A x, αs x, ys x, cands x)) poly_prune (by fun_prop)

@[fun_prop] theorem pb_candBF {pad : α → List Unit} {q k : α → ℕ} (h0 : Poly pad) (h1 : Poly q)
    (h2 : Poly k) : Poly (fun x => candBF (pad x) (q x) (k x)) :=
  Poly.comp (f := fun x : List Unit × ℕ × ℕ => candBF x.1 x.2.1 x.2.2)
    (g := fun x => (pad x, q x, k x)) poly_candBF (by fun_prop)

@[fun_prop] theorem pb_mOf {d : α → ℕ} (h : Poly d) : Poly (fun x => mOf (d x)) := by
  unfold mOf; fun_prop

@[fun_prop] theorem pb_Bof {d k A : α → ℕ} (h1 : Poly d) (h2 : Poly k) (h3 : Poly A) :
    Poly (fun x => Bof (d x) (k x) (A x)) := by
  unfold Bof; fun_prop

@[fun_prop] theorem pb_tuples {pad : α → List Unit} (h : Poly pad) :
    Poly (fun x => tuples (pad x)) := by
  unfold tuples; fun_prop

@[fun_prop] theorem pb_fits {pad : α → List Unit} {q k n A : α → ℕ} {τ : α → ℕ × ℕ × ℕ}
    (h0 : Poly pad) (h1 : Poly q) (h2 : Poly k) (h3 : Poly n) (h4 : Poly A) (h5 : Poly τ) :
    Poly (fun x => fits (pad x) (q x) (k x) (n x) (A x) (τ x)) := by
  unfold fits; dsimp only; fun_prop

@[fun_prop] theorem pb_good {pad : α → List Unit} {q k n A : α → ℕ} {τ : α → ℕ × ℕ × ℕ}
    (h0 : Poly pad) (h1 : Poly q) (h2 : Poly k) (h3 : Poly n) (h4 : Poly A) (h5 : Poly τ) :
    Poly (fun x => good (pad x) (q x) (k x) (n x) (A x) (τ x)) := by
  unfold good; fun_prop

@[fun_prop] theorem pb_algCands {pad : α → List Unit} {T : α → TF} {k A : α → ℕ}
    {αs ys : α → List ℕ} {τ : α → ℕ × ℕ × ℕ} (h0 : Poly pad) (h1 : Poly T) (h2 : Poly k)
    (h3 : Poly A) (h4 : Poly αs) (h5 : Poly ys) (h6 : Poly τ) :
    Poly (fun x => algCands (pad x) (T x) (k x) (A x) (αs x) (ys x) (τ x)) := by
  unfold algCands; fun_prop

end Comp3

theorem pb_udec_inv (l : List Bool) (st : ℕ × List ℕ) (m : ℕ) (h1 : st.1 ≤ m)
    (h2 : ∀ v ∈ st.2, v ≤ m) :
    (l.foldl udStep st).1 ≤ m + l.length ∧ ∀ v ∈ (l.foldl udStep st).2, v ≤ m + l.length := by
  induction l generalizing st m with
  | nil => simpa using ⟨h1, h2⟩
  | cons b l ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [show m + (l.length + 1) = (m + 1) + l.length by omega]
    apply ih
    · cases b <;> (simp [udStep]; try omega)
    · intro v hv
      cases b
      · simp only [udStep, Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_singleton]
          at hv
        rcases hv with hv | rfl
        · have := h2 v hv; omega
        · omega
      · simp only [udStep, ↓reduceIte] at hv
        have := h2 v hv; omega

theorem pb_udec_le (w : List Bool) : ∀ v ∈ udec w, v ≤ w.length := by
  intro v hv
  have := (pb_udec_inv w (0, []) 0 le_rfl (by simp)).2 v hv
  omega

theorem pb_pq_le (w : List Bool) : pq (udec w) ≤ w.length := by
  unfold pq
  cases h : (udec w)[0]? with
  | none => simp
  | some v =>
    simp only [Option.getD_some]
    exact pb_udec_le w v (List.mem_iff_getElem?.mpr ⟨0, h⟩)

theorem pb_dedup_aux (L : List (List ℕ)) : ∀ (l acc : List (List ℕ)), (∀ y ∈ acc, y ∈ L) →
    (∀ y ∈ l, y ∈ L) → ∀ y ∈ l.foldl dedupStep acc, y ∈ L := by
  intro l
  induction l with
  | nil => intro acc h _; simpa using h
  | cons c l ih =>
    intro acc hacc hl
    simp only [List.foldl_cons]
    apply ih
    · intro y hy
      unfold dedupStep at hy
      split_ifs at hy
      · exact hacc y hy
      · rcases List.mem_append.mp hy with hy | hy
        · exact hacc y hy
        · rw [List.mem_singleton.mp hy]; exact hl c (by simp)
    · intro y hy; exact hl y (by simp [hy])

theorem pb_prune_mem (T : TF) (A : ℕ) (αs ys : List ℕ) (cands : List (List ℕ)) :
    ∀ y ∈ prune T A αs ys cands, y ∈ cands := by
  intro y hy
  unfold prune dedupL at hy
  have := pb_dedup_aux _ _ [] (by simp) (fun z hz => hz) y hy
  exact (List.mem_filter.mp this).1

theorem pb_candBF_lt (pad : List Unit) (q k : ℕ) :
    ∀ l ∈ candBF pad q k, ∀ a ∈ l, a < pad.length := by
  intro l hl a ha
  unfold candBF bvecs at hl
  simp only [List.mem_map] at hl
  obtain ⟨i, hi, rfl⟩ := hl
  unfold digs at ha
  simp only [List.mem_map] at ha
  obtain ⟨j, -, rfl⟩ := ha
  unfold rng at hi
  simp only [List.mem_filter, List.mem_range] at hi
  exact lt_of_le_of_lt ((Nat.mod_le _ _).trans (Nat.div_le_self _ _)) hi.1

theorem pb_algCands_lt (pad : List Unit) (T : TF) (k A : ℕ) (αs ys : List ℕ) (τ : ℕ × ℕ × ℕ) :
    ∀ l ∈ algCands pad T k A αs ys τ, ∀ a ∈ l, a < tq T := by
  intro l hl a ha
  unfold algCands at hl
  have h := (List.mem_filter.mp hl).2
  simp only [List.isEmpty_iff, List.filter_eq_nil_iff, decide_eq_true_eq, not_le] at h
  exact h a ha

def pbOutBF (x : List Bool × List Unit) : List (List ℕ) :=
  prune (ptab (udec x.1)) (pA (udec x.1)) (pα (udec x.1)) (py (udec x.1))
    (candBF x.2 (pq (udec x.1)) (pk (udec x.1)))

def pbOutAlg (x : List Bool × List Unit) : List (List ℕ) :=
  prune (ptab (udec x.1)) (pA (udec x.1)) (pα (udec x.1)) (py (udec x.1))
    (algCands x.2 (ptab (udec x.1)) (pk (udec x.1)) (pA (udec x.1)) (pα (udec x.1))
      (py (udec x.1))
      (((tuples x.2).filter (good x.2 (pq (udec x.1)) (pk (udec x.1)) (pn (udec x.1))
        (pA (udec x.1)))).head?.getD (0, 0, 0)))

theorem pb_out_poly (L : List Bool × List Unit → List (List ℕ)) (hL : Poly L)
    (hb : ∀ x, ∀ l ∈ L x, ∀ a ∈ l, a ≤ x.1.length + x.2.length) :
    Poly (fun x => encOutU (L x)) := by
  apply poly_encOutU_of_bound (pad := fun x => x.2 ++ x.1.map (fun _ => ()) ++ (L x).map (fun _ => ()))
    hL (by fun_prop)
  intro x
  simp only [List.length_append, List.length_map]
  refine ⟨by omega, fun l hl a ha => ?_⟩
  have := hb x l hl a ha
  omega

theorem pb_outBF_poly : Poly (fun x => encOutU (pbOutBF x)) := by
  apply pb_out_poly _ (by unfold pbOutBF; fun_prop)
  intro x l hl a ha
  have := pb_candBF_lt x.2 _ _ l (pb_prune_mem _ _ _ _ _ l hl) a ha
  omega

theorem pb_outAlg_poly : Poly (fun x => encOutU (pbOutAlg x)) := by
  apply pb_out_poly _ (by unfold pbOutAlg; fun_prop)
  intro x l hl a ha
  have h1 := pb_algCands_lt _ _ _ _ _ _ _ l (pb_prune_mem _ _ _ _ _ l hl) a ha
  have h2 := pb_pq_le x.1
  have h3 : tq (ptab (udec x.1)) = pq (udec x.1) := rfl
  omega

theorem pb_dec_eq : dec = fun x =>
    if pn (udec x.1) < pA (udec x.1) then (true, encOutU [])
    else if ((tuples x.2).filter (good x.2 (pq (udec x.1)) (pk (udec x.1)) (pn (udec x.1))
        (pA (udec x.1)))).isEmpty then
      (if npow x.2 (pq (udec x.1)) (pk (udec x.1)) + pk (udec x.1) ≤ x.2.length then
        (true, encOutU (pbOutBF x)) else (false, []))
    else (true, encOutU (pbOutAlg x)) := rfl

theorem poly_dec : Poly dec := by
  rw [pb_dec_eq]
  exact Poly.ite_prop (by fun_prop) (by fun_prop)
    (Poly.ite (by fun_prop)
      (Poly.ite_prop (by fun_prop) (Poly.pair (Automatic.Poly.const _) pb_outBF_poly) (by fun_prop))
      (Poly.pair (Automatic.Poly.const _) pb_outAlg_poly))

end RSC
end

section
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
theorem solution : Poly RSC.dec := RSC.poly_dec
end

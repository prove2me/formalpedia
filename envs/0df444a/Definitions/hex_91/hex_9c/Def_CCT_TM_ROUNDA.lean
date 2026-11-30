-- Prove2me | Definitions.hex_91.hex_9c.Def_CCT_TM_ROUNDA
-- name    : CCT_TM_ROUNDA
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T02:18:07.430951+00:00
-- url     : https://prove2.me/theorems/919c8b24-538a-5718-904b-666bfa0f82dd
-- title:
--   Terminal machine: one merge round, part 1
-- statement:
--   First half of the verification of one merge round: quotient edges with weight above $\tau=L/(4d)$ from single tails, records, and the CSR layouts by source and by target.
--
--   **Formalization Note** Support unit for the verified terminal machine (`terminal_machine_realization`).
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (STOC 2027 paper 665), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/665.pdf, Section 2 (2.1 forming parts, 2.2 common predecessors, 2.3 mass separators), word-RAM implementation for terminal_machine_realization.

import Definitions.hex_6d.hex_69.Def_CCT_TM_BASE

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

def rd_run : HS → ISt → ISt
  | .skip, A => A
  | .setc x c, A => A.setv x c
  | .mov x y, A => A.setv x (A.v y)
  | .add x y z, A => A.setv x (A.v y + A.v z)
  | .sub x y z, A => A.setv x (A.v y - A.v z)
  | .mul x y z, A => A.setv x (A.v y * A.v z)
  | .aget x t i, A => A.setv x (A.a t (A.v i).toNat)
  | .aset t i y, A => A.seta t (A.v i).toNat (A.v y)
  | .eget x p, A => A.setv x (A.e (A.v p).toNat)
  | .eset p y, A => A.sete (A.v p).toNat (A.v y)
  | .flow _ _, A => A
  | .seq a b, A => rd_run b (rd_run a A)
  | .ite c a b, A => if A.v c < 0 then rd_run a A else rd_run b A
  | .loop _ _, A => A

def rd_ok (K : ℕ) : HS → ISt → Prop
  | .skip, _ => True
  | .setc _ c, _ => |c| ≤ (K : ℤ)
  | .mov _ _, _ => True
  | .add _ y z, A => |A.v y + A.v z| ≤ (K : ℤ)
  | .sub _ y z, A => |A.v y - A.v z| ≤ (K : ℤ)
  | .mul _ y z, A => |A.v y * A.v z| ≤ (K : ℤ)
  | .aget _ _ i, A => IWin K (A.v i)
  | .aset _ i _, A => IWin K (A.v i)
  | .eget _ p, A => 0 ≤ A.v p
  | .eset p _, A => 0 ≤ A.v p
  | .flow _ _, _ => False
  | .seq a b, A => rd_ok K a A ∧ rd_ok K b (rd_run a A)
  | .ite c a b, A => if A.v c < 0 then rd_ok K a A else rd_ok K b A
  | .loop _ _, _ => False

def rd_cost : HS → ISt → ℕ
  | .skip, _ => 0
  | .setc _ c, _ => cC c
  | .mov _ _, _ => 2
  | .add _ _ _, _ => 1
  | .sub _ _ _, _ => 1
  | .mul _ _ _, _ => 1
  | .aget _ t _, _ => cA t
  | .aset t _ _, _ => cA t
  | .eget _ _, _ => 1
  | .eset _ _, _ => 1
  | .flow _ _, _ => 0
  | .seq a b, A => rd_cost a A + rd_cost b (rd_run a A)
  | .ite c a b, A => if A.v c < 0 then rd_cost a A + 1 else rd_cost b A + 5
  | .loop _ _, _ => 0

def rd_cmax : HS → ℕ
  | .skip => 0
  | .setc _ c => cC c
  | .mov _ _ => 2
  | .add _ _ _ => 1
  | .sub _ _ _ => 1
  | .mul _ _ _ => 1
  | .aget _ _ _ => 30
  | .aset _ _ _ => 30
  | .eget _ _ => 1
  | .eset _ _ => 1
  | .flow _ _ => 0
  | .seq a b => rd_cmax a + rd_cmax b
  | .ite _ a b => max (rd_cmax a) (rd_cmax b) + 5
  | .loop _ _ => 0

theorem rd_cost_le (s : HS) : ∀ A, rd_cost s A ≤ rd_cmax s := by
  induction s with
  | skip => intro; simp [rd_cost, rd_cmax]
  | setc => intro; simp [rd_cost, rd_cmax]
  | mov => intro; simp [rd_cost, rd_cmax]
  | add => intro; simp [rd_cost, rd_cmax]
  | sub => intro; simp [rd_cost, rd_cmax]
  | mul => intro; simp [rd_cost, rd_cmax]
  | aget x t i => intro; simp only [rd_cost, rd_cmax]; exact cA_le t
  | aset t i y => intro; simp only [rd_cost, rd_cmax]; exact cA_le t
  | eget => intro; simp [rd_cost, rd_cmax]
  | eset => intro; simp [rd_cost, rd_cmax]
  | flow => intro; simp [rd_cost, rd_cmax]
  | seq a b iha ihb => intro A; simp only [rd_cost, rd_cmax]; have := iha A; have := ihb (rd_run a A); omega
  | ite c a b iha ihb =>
    intro A; simp only [rd_cost, rd_cmax]
    split_ifs
    · have := iha A; have := le_max_left (rd_cmax a) (rd_cmax b); omega
    · have := ihb A; have := le_max_right (rd_cmax a) (rd_cmax b); omega
  | loop => intro; simp [rd_cost, rd_cmax]

theorem rd_iexec {K : ℕ} (s : HS) : ∀ A, rd_ok K s A → IExec K s A (rd_cost s A) (rd_run s A) := by
  induction s with
  | skip => intro A _; exact IExec.skip A
  | setc x c => intro A h; exact IExec.setc x c A h
  | mov x y => intro A _; exact IExec.mov x y A
  | add x y z => intro A h; exact IExec.add x y z A h
  | sub x y z => intro A h; exact IExec.sub x y z A h
  | mul x y z => intro A h; exact IExec.mul x y z A h
  | aget x t i => intro A h; exact IExec.aget x t i A h
  | aset t i y => intro A h; exact IExec.aset t i y A h
  | eget x p => intro A h; exact IExec.eget x p A h
  | eset p y => intro A h; exact IExec.eset p y A h
  | flow => intro A h; exact absurd h id
  | seq a b iha ihb =>
    intro A h; exact IExec.seq _ _ _ _ _ _ _ (iha A h.1) (ihb _ h.2)
  | ite c a b iha ihb =>
    intro A h
    simp only [rd_ok] at h
    by_cases hc : A.v c < 0
    · rw [if_pos hc] at h
      have := IExec.iteT (K := K) c a b A _ _ hc (iha A h)
      simpa [rd_cost, rd_run, hc] using this
    · rw [if_neg hc] at h
      have := IExec.iteF (K := K) c a b A _ _ hc (ihb A h)
      simpa [rd_cost, rd_run, hc] using this
  | loop => intro A h; exact absurd h id

theorem rd_runs_of_run {K : ℕ} {s : HS} {A : ISt} {c : ℕ} {P : ISt → Prop}
    (h : rd_ok K s A) (hc : rd_cmax s ≤ c) (hp : P (rd_run s A)) : IRuns K s A c P :=
  ⟨_, _, rd_iexec s A h, hp, (rd_cost_le s A).trans hc⟩

theorem rd_run_seqs_cons (s : HS) (r : List HS) (A : ISt) :
    rd_run (seqs (s :: r)) A = rd_run (seqs r) (rd_run s A) := rfl
theorem rd_run_seqs_nil (A : ISt) : rd_run (seqs []) A = A := rfl
theorem rd_ok_seqs_cons (K : ℕ) (s : HS) (r : List HS) (A : ISt) :
    rd_ok K (seqs (s :: r)) A ↔ rd_ok K s A ∧ rd_ok K (seqs r) (rd_run s A) := Iff.rfl
theorem rd_ok_seqs_nil (K : ℕ) (A : ISt) : rd_ok K (seqs []) A := trivial
theorem rd_cmax_seqs_cons (s : HS) (r : List HS) :
    rd_cmax (seqs (s :: r)) = rd_cmax s + rd_cmax (seqs r) := rfl
theorem rd_cmax_seqs_nil : rd_cmax (seqs []) = 0 := rfl

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

def rdU : Fin NV := 20
def rdCU : Fin NV := 21
def rdX : Fin NV := 22
def rdS : Fin NV := 23
def rdLen : Fin NV := 24
def rdI : Fin NV := 25
def rdCI : Fin NV := 26
def rdJ : Fin NV := 27
def rdY : Fin NV := 28
def rdT : Fin NV := 29
def rdK : Fin NV := 30
def rdW : Fin NV := 31
def rdD : Fin NV := 32
def rdU1 : Fin NV := 34
def rdZ : Fin NV := 35
def rdHd : Fin NV := 36
def rdTl : Fin NV := 37
def rdLp : Fin NV := 38

def rdLt (x y d : Fin NV) (a b : HS) : HS := seqs [.sub d x y, .ite d a b]

def rdNe (x y d : Fin NV) (a b : HS) : HS :=
  seqs [.sub d x y, .ite d a (seqs [.sub d y x, .ite d a b])]

theorem rd_setv_setv (A : ISt) (x : Fin NV) (w w' : ℤ) : (A.setv x w).setv x w' = A.setv x w' := by
  simp only [ISt.setv, Function.update_idem]

theorem rd_run_lt (x y d : Fin NV) (a b : HS) (A : ISt) :
    rd_run (rdLt x y d a b) A = if A.v x < A.v y then rd_run a (A.setv d (A.v x - A.v y))
      else rd_run b (A.setv d (A.v x - A.v y)) := by
  simp only [rdLt, seqs, rd_run, ISt.setv_v, if_true, sub_neg]

theorem rd_ok_lt (K : ℕ) (x y d : Fin NV) (a b : HS) (A : ISt) :
    rd_ok K (rdLt x y d a b) A ↔ |A.v x - A.v y| ≤ (K : ℤ) ∧
      (if A.v x < A.v y then rd_ok K a (A.setv d (A.v x - A.v y))
        else rd_ok K b (A.setv d (A.v x - A.v y))) := by
  simp only [rdLt, seqs, rd_ok, rd_run, ISt.setv_v, if_true, sub_neg, and_true]

theorem rd_cmax_lt (x y d : Fin NV) (a b : HS) :
    rd_cmax (rdLt x y d a b) = max (rd_cmax a) (rd_cmax b) + 6 := by
  simp only [rdLt, seqs, rd_cmax]; omega

theorem rd_run_ne (x y d : Fin NV) (hxd : x ≠ d) (hyd : y ≠ d) (a b : HS) (A : ISt) :
    rd_run (rdNe x y d a b) A = if A.v x = A.v y then rd_run b (A.setv d 0)
      else rd_run a (A.setv d (-|A.v x - A.v y|)) := by
  simp only [rdNe, seqs, rd_run, ISt.setv_v, if_true, if_neg hxd, if_neg hyd, rd_setv_setv]
  rcases lt_trichotomy (A.v x) (A.v y) with h | h | h
  · have e : -|A.v x - A.v y| = A.v x - A.v y := by rw [abs_of_neg (by omega)]; ring
    rw [if_pos (by omega), if_neg (by omega), e]
  · rw [if_neg (by omega), if_neg (by omega), if_pos h, h, sub_self]
  · have e : -|A.v x - A.v y| = A.v y - A.v x := by rw [abs_of_pos (by omega)]; ring
    rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), e]

theorem rd_ok_ne (K : ℕ) (x y d : Fin NV) (hxd : x ≠ d) (hyd : y ≠ d) (a b : HS) (A : ISt) :
    rd_ok K (rdNe x y d a b) A ↔ |A.v x - A.v y| ≤ (K : ℤ) ∧
      (if A.v x = A.v y then rd_ok K b (A.setv d 0)
        else rd_ok K a (A.setv d (-|A.v x - A.v y|))) := by
  simp only [rdNe, seqs, rd_ok, rd_run, ISt.setv_v, if_true, if_neg hxd, if_neg hyd,
    rd_setv_setv, and_true]
  have h' : |A.v y - A.v x| = |A.v x - A.v y| := abs_sub_comm _ _
  rcases lt_trichotomy (A.v x) (A.v y) with h | h | h
  · have e : -|A.v x - A.v y| = A.v x - A.v y := by rw [abs_of_neg (by omega)]; ring
    rw [if_pos (by omega), if_neg (by omega), e]
  · rw [if_neg (by omega), if_pos h, if_neg (by omega), h, sub_self]
    constructor
    · rintro ⟨h1, _, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨h1, h1, h3⟩
  · have e : -|A.v x - A.v y| = A.v y - A.v x := by rw [abs_of_pos (by omega)]; ring
    rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), e, h']
    constructor
    · rintro ⟨h1, _, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨h1, h1, h3⟩

theorem rd_cmax_ne (x y d : Fin NV) (a b : HS) :
    rd_cmax (rdNe x y d a b) ≤ rd_cmax a + rd_cmax b + 13 := by
  simp only [rdNe, seqs, rd_cmax]; omega

def rdVars : List (Fin NV) := scratchV 40 ++ [vNS, vNE, vNR]

theorem rd_Fr_refl (vs : List (Fin NV)) (as : List (Fin NA)) (A : ISt) : Fr vs as A A :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, rfl⟩

theorem rd_Fr_trans {vs : List (Fin NV)} {as : List (Fin NA)} {A B C : ISt} (h1 : Fr vs as A B)
    (h2 : Fr vs as B C) : Fr vs as A C :=
  ⟨fun x hx => (h2.1 x hx).trans (h1.1 x hx), fun t ht => (h2.2.1 t ht).trans (h1.2.1 t ht),
    h2.2.2.trans h1.2.2⟩

theorem rd_Fr_setv {vs : List (Fin NV)} {as : List (Fin NA)} {A B : ISt} (h : Fr vs as A B)
    (x : Fin NV) (hx : x ∈ vs) (w : ℤ) : Fr vs as A (B.setv x w) :=
  ⟨fun y hy => by
    simp only [ISt.setv_v]; rw [if_neg (fun (e : y = x) => hy (e ▸ hx))]; exact h.1 y hy,
    h.2.1, h.2.2⟩

theorem rd_Fr_seta {vs : List (Fin NV)} {as : List (Fin NA)} {A B : ISt} (h : Fr vs as A B)
    (t : Fin NA) (ht : t ∈ as) (k : ℕ) (w : ℤ) : Fr vs as A (B.seta t k w) :=
  ⟨h.1, fun s hs => by
    funext l; simp only [ISt.seta_a]
    rw [if_neg (fun (e : s = t ∧ l = k) => hs (e.1 ▸ ht))]; exact congrFun (h.2.1 s hs) l,
    h.2.2⟩

theorem rd_Fr_mono {vs vs' : List (Fin NV)} {as as' : List (Fin NA)} {A B : ISt} (h : Fr vs as A B)
    (hv : ∀ x ∈ vs, x ∈ vs') (ha : ∀ t ∈ as, t ∈ as') : Fr vs' as' A B :=
  ⟨fun x hx => h.1 x (fun h' => hx (hv x h')), fun t ht => h.2.1 t (fun h' => ht (ha t h')), h.2.2⟩

def rdP0 : HS := hfor rdU rdCU vN vONE (seqs [.aget rdT aPart rdU, .aset aPO rdU rdT, .setc rdT 0, .aset aX1 rdU rdT])

def rdClamp : HS := .ite rdJ (.setc rdJ 0) .skip

theorem rd_run_clamp (B : ISt) : rd_run rdClamp B = B.setv rdJ ((B.v rdJ).toNat : ℤ) := by
  simp only [rdClamp, rd_run]
  split_ifs with h
  · rw [Int.toNat_of_nonpos h.le]; rfl
  · rw [Int.toNat_of_nonneg (not_lt.mp h)]
    cases B; simp only [ISt.setv, ISt.mk.injEq, and_true, true_and]; funext z
    simp only [Function.update_apply]; split_ifs with e <;> simp [e]

theorem rd_ok_clamp (K : ℕ) (B : ISt) : rd_ok K rdClamp B := by
  simp only [rdClamp, rd_ok]; split_ifs <;> simp

def rdP1touch : HS := seqs [
  .aget rdT aX1 rdY,
  rdNe rdT rdU1 rdD (seqs [.aset aX1 rdY rdU1, .aset aTch rdK rdY, .add rdK rdK vONE, .setc rdT 0,
    .aset aAcc rdY rdT]) .skip,
  .aget rdT aAcc rdY, .aget rdW aC rdJ, .add rdT rdT rdW, .aset aAcc rdY rdT]

def rdP1inner : HS := seqs [
  .add rdJ rdS rdI, .aget rdJ aOA rdJ, rdClamp, .aget rdY aH rdJ, .aget rdY aPart rdY,
  rdNe rdY rdX rdD rdP1touch .skip]

def rdP1emit : HS := seqs [
  .aget rdY aTch rdI, .aget rdW aAcc rdY, .setc rdT 0,
  rdLt rdT rdW rdD (seqs [.aset aRU vNR rdU, .aset aRC vNR rdY, .aset aRW vNR rdW, .add vNR vNR vONE]) .skip,
  .mul rdT vTH rdW,
  rdLt vLN rdT rdD (seqs [.aset aEF vNE rdX, .aset aET vNE rdY, .aset aEW vNE rdU, .add vNE vNE vONE]) .skip]

def rdP1head : HS := seqs [
  .aget rdX aPart rdU, .add rdU1 rdU vONE, .aget rdS aOS rdU, .aget rdT aOS rdU1, .sub rdLen rdT rdS, .setc rdK 0]

def rdP1body : HS := seqs [rdP1head, hfor rdI rdCI rdLen vONE rdP1inner, hfor rdI rdCI rdK vONE rdP1emit]

def rdP1 : HS := seqs [.setc vNR 0, .setc vNE 0, hfor rdU rdCU vN vONE rdP1body]

def rdP4a : HS := hfor rdU rdCU vN vONE (seqs [.setc rdT 0, .aset aCol rdU rdT])

def rdP4node : HS := seqs [
  .aget rdY aComp rdU, .aget rdT aCol rdY, .setc rdW 0,
  rdLt rdW rdT rdD
    (seqs [.aget rdT aX2 rdY, .aget rdW aCard rdT, .aget rdZ aCard rdU, rdLt rdW rdZ rdD (.aset aX2 rdY rdU) .skip])
    (seqs [.setc rdT 1, .aset aCol rdY rdT, .aset aX2 rdY rdU, .setc rdT 0, .aset aStk rdY rdT,
      .aset aPtr rdY rdT]),
  .aget rdT aStk rdY, .add rdT rdT vONE, .aset aStk rdY rdT,
  .aget rdT aPtr rdY, .aget rdW aCard rdU, .add rdT rdT rdW, .aset aPtr rdY rdT]

def rdP4b : HS := hfor rdU rdCU vN vONE (seqs [.aget rdT aPart rdU, rdNe rdT rdU rdD .skip rdP4node])

def rdP5a : HS := hfor rdU rdCU vN vONE (seqs [.setc rdT 0, .aset aFin rdU rdT])

def rdP5push : HS := seqs [.setc rdT 1, .aset aFin rdU rdT, .aset aTch rdTl rdU, .add rdTl rdTl vONE]

def rdP5b : HS := seqs [.setc rdTl 0, hfor rdU rdCU vN vONE (seqs [
  .aget rdT aPart rdU,
  rdNe rdT rdU rdD .skip (seqs [.aget rdY aComp rdU, .aget rdT aX2 rdY,
    rdNe rdT rdU rdD .skip (seqs [.aget rdT aStk rdY, rdLt vONE rdT rdD rdP5push .skip])])])]

def rdP5edge : HS := seqs [
  .add rdJ rdS rdI, .aget rdJ aQA rdJ, rdClamp, .aget rdW aET rdJ, .aget rdT aComp rdW,
  rdNe rdT rdY rdD .skip (seqs [.aget rdT aFin rdW, .setc rdZ 0,
    rdLt rdZ rdT rdD .skip (seqs [.setc rdT 1, .aset aFin rdW rdT, .aget rdT aEW rdJ, .aset aGP rdW rdT,
      .aset aTch rdTl rdW, .add rdTl rdTl vONE])])]

def rdP5head : HS := seqs [
  .aget rdX aTch rdHd, .add rdHd rdHd vONE, .aget rdY aComp rdX,
  .add rdU1 rdX vONE, .aget rdS aQS rdX, .aget rdT aQS rdU1, .sub rdLen rdT rdS]

def rdP5body : HS := seqs [rdP5head, hfor rdI rdCI rdLen vONE rdP5edge, .sub rdLp rdHd rdTl]

def rdP5c : HS := seqs [.setc rdHd 0, .sub rdLp rdHd rdTl, .loop rdLp rdP5body]

def rdP6a : HS := hfor rdU rdCU vN vONE (seqs [.aget rdT aPart rdU,
  rdNe rdT rdU rdD .skip (seqs [.aget rdY aComp rdU, .aget rdT aX2 rdY,
    rdNe rdT rdU rdD .skip (seqs [.setc rdT 0, .aset aFlag rdU rdT])])])

def rdP6b : HS := hfor rdU rdCU vNE vONE (seqs [.aget rdT aEF rdU, .aget rdT aComp rdT, .aget rdY aET rdU,
  .aget rdY aComp rdY, rdNe rdT rdY rdD (seqs [.aget rdY aX2 rdY, .setc rdT 1, .aset aFlag rdY rdT]) .skip])

def rdP6c : HS := seqs [.setc vNS 0, hfor rdU rdCU vN vONE (seqs [.aget rdT aPart rdU,
  rdNe rdT rdU rdD .skip (seqs [.aget rdY aComp rdU, .aget rdT aX2 rdY,
    rdNe rdT rdU rdD .skip (seqs [.aget rdT aStk rdY, rdLt vONE rdT rdD
      (seqs [.aget rdT aFlag rdU, .setc rdW 0, rdNe rdT rdW rdD .skip (.add vNS vNS vONE)]) .skip])])])]

def rdP7a : HS := hfor rdU rdCU vN vONE (seqs [.aget rdT aPart rdU,
  rdNe rdT rdU rdD .skip (seqs [.aget rdY aComp rdU, .aget rdT aX2 rdY,
    rdNe rdT rdU rdD .skip (seqs [.aget rdT aPtr rdY, .aset aCard rdU rdT])])])

def rdP7b : HS := hfor rdU rdCU vN vONE (seqs [.aget rdT aPO rdU, .aget rdT aComp rdT, .aget rdT aX2 rdT,
  .aset aPart rdU rdT])

def roundProg (csr : Fin NA → Fin NA → Fin NA → Fin NA → Fin NV → Fin NV → HS) (scc : HS) : HS :=
  seqs [rdP0, rdP1, csr aEF aQS aQA aTmp vNE vN, csr aET aRS aRA aTmp vNE vN, scc, rdP4a, rdP4b,
    rdP5a, rdP5b, rdP5c, rdP6a, rdP6b, rdP6c, rdP7a, rdP7b]

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

theorem rd_win {K N : ℕ} (h : Room K N) {i : ℤ} (h0 : 0 ≤ i) (h1 : i ≤ N + 1) : IWin K i := by
  unfold Room at h; exact ⟨h0, by omega⟩

theorem rd_win_nat {K N : ℕ} (h : Room K N) {i : ℕ} (h1 : i ≤ N + 1) : IWin K (i : ℤ) :=
  rd_win h (by omega) (by omega)

theorem rd_room_mono {K N N' : ℕ} (h : Room K N) (h' : N' ≤ N) : Room K N' := by
  unfold Room at *; omega

theorem rd_abs_le {a K : ℤ} (h0 : -K ≤ a) (h1 : a ≤ K) : |a| ≤ K := abs_le.mpr ⟨h0, h1⟩

theorem rd_vN_nm : vN ∉ rdVars := by decide
theorem rd_vM_nm : vM ∉ rdVars := by decide
theorem rd_vD_nm : vD ∉ rdVars := by decide
theorem rd_vTH_nm : vTH ∉ rdVars := by decide
theorem rd_vLN_nm : vLN ∉ rdVars := by decide
theorem rd_vONE_nm : vONE ∉ rdVars := by decide
theorem rd_vNP1_nm : vNP1 ∉ rdVars := by decide

theorem rd_for {K : ℕ} (i c lim : Fin NV) (body : HS) (N : ℕ) (cost : ℕ)
    (Inv : ℕ → ISt → Prop) (A : ISt) (hic : i ≠ c) (hli : lim ≠ i) (hlc : lim ≠ c)
    (hoi : vONE ≠ i) (hoc : vONE ≠ c)
    (hN : A.v lim = N) (hone : A.v vONE = 1) (hK : N + 1 ≤ K)
    (hInv : ∀ k B w, Inv k B → Inv k (B.setv i w) ∧ Inv k (B.setv c w))
    (h0 : Inv 0 A) (hcost : rd_cmax body ≤ cost)
    (hstep : ∀ k, k < N → ∀ B, Inv k B → B.v i = k → B.v c = (k : ℤ) - N → B.v vONE = 1 →
      rd_ok K body B ∧ Inv (k + 1) (rd_run body B) ∧ (rd_run body B).v i = k ∧
        (rd_run body B).v c = (k : ℤ) - N ∧ (rd_run body B).v vONE = 1) :
    IRuns K (hfor i c lim vONE body) A (N * (cost + 7) + 10) (Inv N) :=
  ifor_runs_le i c lim vONE hic hli hlc body N cost Inv A hN hone hoi hoc hK hInv h0
    (fun k hk B hB hi hc ho => by
      obtain ⟨h1, h2⟩ := hstep k hk B hB hi hc ho
      exact rd_runs_of_run h1 hcost h2)

def rd_wv : HS → List (Fin NV)
  | .setc x _ => [x]
  | .mov x _ => [x]
  | .add x _ _ => [x]
  | .sub x _ _ => [x]
  | .mul x _ _ => [x]
  | .aget x _ _ => [x]
  | .eget x _ => [x]
  | .seq a b => rd_wv a ++ rd_wv b
  | .ite _ a b => rd_wv a ++ rd_wv b
  | _ => []

def rd_wa : HS → List (Fin NA)
  | .aset t _ _ => [t]
  | .seq a b => rd_wa a ++ rd_wa b
  | .ite _ a b => rd_wa a ++ rd_wa b
  | _ => []

def rd_noE : HS → Bool
  | .eset _ _ => false
  | .seq a b => rd_noE a && rd_noE b
  | .ite _ a b => rd_noE a && rd_noE b
  | _ => true

theorem rd_Fr_setv1 (x : Fin NV) (w : ℤ) (B : ISt) : Fr [x] [] B (B.setv x w) :=
  ⟨fun y hy => by
    show (B.setv x w).v y = B.v y
    simp only [ISt.setv_v]; rw [if_neg (by simpa using hy)], fun _ _ => rfl, rfl⟩

theorem rd_run_fr (s : HS) : rd_noE s = true → ∀ B, Fr (rd_wv s) (rd_wa s) B (rd_run s B) := by
  induction s with
  | skip => intro _ B; exact rd_Fr_refl _ _ _
  | setc x c => intro _ B; exact rd_Fr_setv1 x _ B
  | mov x y => intro _ B; exact rd_Fr_setv1 x _ B
  | add x y z => intro _ B; exact rd_Fr_setv1 x _ B
  | sub x y z => intro _ B; exact rd_Fr_setv1 x _ B
  | mul x y z => intro _ B; exact rd_Fr_setv1 x _ B
  | aget x t i => intro _ B; exact rd_Fr_setv1 x _ B
  | eget x q => intro _ B; exact rd_Fr_setv1 x _ B
  | aset t i y =>
    intro _ B
    refine ⟨fun _ _ => rfl, fun s hs => ?_, rfl⟩
    funext l
    show (B.seta t (B.v i).toNat (B.v y)).a s l = B.a s l
    simp only [ISt.seta_a]; rw [if_neg (fun e => hs (by simp [rd_wa, e.1]))]
  | eset q y => intro h; simp [rd_noE] at h
  | flow => intro _ B; exact rd_Fr_refl _ _ _
  | loop => intro _ B; exact rd_Fr_refl _ _ _
  | seq a b iha ihb =>
    intro h B
    simp only [rd_noE, Bool.and_eq_true] at h
    simp only [rd_wv, rd_wa, rd_run]
    exact rd_Fr_trans (rd_Fr_mono (iha h.1 B) (fun x hx => by simp [hx]) (fun x hx => by simp [hx]))
      (rd_Fr_mono (ihb h.2 _) (fun x hx => by simp [hx]) (fun x hx => by simp [hx]))
  | ite c a b iha ihb =>
    intro h B
    simp only [rd_noE, Bool.and_eq_true] at h
    simp only [rd_wv, rd_wa, rd_run]
    split_ifs
    · exact rd_Fr_mono (iha h.1 B) (fun x hx => by simp [hx]) (fun x hx => by simp [hx])
    · exact rd_Fr_mono (ihb h.2 B) (fun x hx => by simp [hx]) (fun x hx => by simp [hx])

theorem rd_fr_step {vs : List (Fin NV)} {as : List (Fin NA)} {A B : ISt} (s : HS)
    (hF : Fr vs as A B) (he : rd_noE s = true) (hv : ∀ x ∈ rd_wv s, x ∈ vs)
    (ha : ∀ t ∈ rd_wa s, t ∈ as) : Fr vs as A (rd_run s B) :=
  rd_Fr_trans hF (rd_Fr_mono (rd_run_fr s he B) hv ha)

theorem rd_run_v (s : HS) (he : rd_noE s = true) (B : ISt) (x : Fin NV) (hx : x ∉ rd_wv s) :
    (rd_run s B).v x = B.v x := (rd_run_fr s he B).1 x hx

theorem rd_run_a (s : HS) (he : rd_noE s = true) (B : ISt) (t : Fin NA) (ht : t ∉ rd_wa s) :
    (rd_run s B).a t = B.a t := (rd_run_fr s he B).2.1 t ht

def rdP0body : HS := seqs [.aget rdT aPart rdU, .aset aPO rdU rdT, .setc rdT 0, .aset aX1 rdU rdT]

theorem rd_p0 {K n m : ℕ} (A : ISt) (p : ℕ → ℕ) (hroom : Room K (8 * (n + m) + 16))
    (hn : A.v vN = n) (hone : A.v vONE = 1) (hpart : ∀ v < n, A.a aPart v = p v) :
    IRuns K rdP0 A (n * 99 + 10)
      (fun B => Fr rdVars [aPO, aX1] A B ∧ ∀ v < n, B.a aPO v = p v ∧ B.a aX1 v = 0) := by
  have hK : n + 1 ≤ K := by unfold Room at hroom; omega
  refine rd_for rdU rdCU vN rdP0body n 92
    (fun k B => Fr rdVars [aPO, aX1] A B ∧ ∀ v < k, B.a aPO v = p v ∧ B.a aX1 v = 0) A
    (by decide) (by decide) (by decide) (by decide) (by decide) hn hone hK ?_ ?_ ?_ ?_
  · intro k B w ⟨h1, h2⟩
    exact ⟨⟨rd_Fr_setv h1 _ (by decide) w, h2⟩, ⟨rd_Fr_setv h1 _ (by decide) w, h2⟩⟩
  · exact ⟨rd_Fr_refl _ _ _, fun v hv => absurd hv (Nat.not_lt_zero _)⟩
  · decide
  · intro k hk B ⟨hF, hI⟩ hi hc ho
    have hw : IWin K (k : ℤ) := rd_win_nat hroom (by omega)
    have hpk : B.a aPart k = p k := by rw [hF.2.1 aPart (by decide)]; exact hpart k hk
    have he : rd_noE rdP0body = true := by decide
    refine ⟨?_, ⟨rd_fr_step _ hF he (by decide) (by decide), fun v hv => ?_⟩,
      by rw [rd_run_v _ he _ _ (by decide), hi], by rw [rd_run_v _ he _ _ (by decide), hc],
      by rw [rd_run_v _ he _ _ (by decide), ho]⟩
    · simp only [rdP0body, seqs, rd_ok, rd_run, ISt.setv_v, ISt.seta_a, ISt.setv_a, ISt.seta_v]
      simp only [show rdU ≠ rdT by decide, if_false, if_true, hi]
      exact ⟨hw, hw, by simp, hw, trivial⟩
    · simp only [rdP0body, seqs, rd_run, ISt.setv_v, ISt.seta_a, ISt.setv_a, ISt.seta_v]
      simp only [show rdU ≠ rdT by decide, if_false, if_true, hi, Int.toNat_natCast,
        show aPO ≠ aX1 by decide, show aX1 ≠ aPO by decide, false_and, true_and]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hv | hv
      · rw [if_neg (by omega), if_neg (by omega)]; exact hI v hv
      · subst hv; rw [if_pos rfl, if_pos rfl, hpk]; simp

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

def rdL (m : ℕ) (T : ℕ → ℕ) (u : ℕ) : List ℕ := (List.range m).filter (fun j => T j = u)

def rdWs (H Cp p : ℕ → ℕ) (P : List ℕ) (y : ℕ) : ℕ :=
  (P.map (fun j => if p (H j) = y then Cp j else 0)).sum

def rdCnt (m : ℕ) (T : ℕ → ℕ) (c : ℕ) : ℕ := ((List.range m).filter (fun i => T i < c)).length

theorem rd_ws_append (H Cp p : ℕ → ℕ) (P Q : List ℕ) (y : ℕ) :
    rdWs H Cp p (P ++ Q) y = rdWs H Cp p P y + rdWs H Cp p Q y := by
  simp [rdWs]

theorem rd_ws_single (H Cp p : ℕ → ℕ) (j y : ℕ) :
    rdWs H Cp p [j] y = if p (H j) = y then Cp j else 0 := by
  simp [rdWs]

theorem rd_ws_nil (H Cp p : ℕ → ℕ) (y : ℕ) : rdWs H Cp p [] y = 0 := rfl

theorem rd_ws_zero (H Cp p : ℕ → ℕ) (P : List ℕ) (y : ℕ) (h : ∀ j ∈ P, p (H j) ≠ y) :
    rdWs H Cp p P y = 0 := by
  induction P with
  | nil => rfl
  | cons a P ih =>
    rw [show a :: P = [a] ++ P from rfl, rd_ws_append, rd_ws_single,
      if_neg (h a (by simp)), ih (fun j hj => h j (by simp [hj]))]

theorem rd_ws_pos (H Cp p : ℕ → ℕ) (P : List ℕ) (y : ℕ) (h : 0 < rdWs H Cp p P y) :
    ∃ j ∈ P, p (H j) = y := by
  by_contra hc
  push Not at hc
  rw [rd_ws_zero H Cp p P y hc] at h; omega

theorem rd_ws_take_le (H Cp p : ℕ → ℕ) (P : List ℕ) (i y : ℕ) :
    rdWs H Cp p (P.take i) y ≤ rdWs H Cp p P y := by
  conv_rhs => rw [← List.take_append_drop i P]
  rw [rd_ws_append]; omega

theorem rd_take_succ (P : List ℕ) (i : ℕ) (hi : i < P.length) :
    P.take (i + 1) = P.take i ++ [P[i]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi]; rfl

theorem rd_wsum_eq (m : ℕ) (T H Cp p : ℕ → ℕ) (u y : ℕ) :
    wsum m T H Cp p u y = rdWs H Cp p (rdL m T u) y := by
  induction m with
  | zero => simp [wsum, rdL, rdWs]
  | succ m ih =>
    unfold wsum at ih ⊢
    rw [Finset.sum_range_succ, ih]
    simp only [rdL, List.range_succ, List.filter_append]
    rw [rd_ws_append]
    congr 1
    by_cases ht : T m = u
    · simp [ht, rdWs]
    · simp [ht, rdWs]

theorem rd_wsum_le (m : ℕ) (T H Cp p : ℕ → ℕ) (u y : ℕ) :
    wsum m T H Cp p u y ≤ ∑ j ∈ Finset.range m, Cp j := by
  unfold wsum
  apply Finset.sum_le_sum
  intro j _; split_ifs <;> omega

theorem rd_filter_lt_succ (T : ℕ → ℕ) (u : ℕ) (l : List ℕ) :
    (l.filter (fun i => T i < u + 1)).length =
      (l.filter (fun i => T i < u)).length + (l.filter (fun i => T i = u)).length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.filter_cons]
    by_cases h1 : T a < u
    · rw [if_pos (by simp; omega), if_pos (by simp; omega), if_neg (by simp; omega)]
      simp only [List.length_cons, ih]; omega
    · by_cases h2 : T a = u
      · rw [if_pos (by simp; omega), if_neg (by simp; omega), if_pos (by simp; omega)]
        simp only [List.length_cons, ih]; omega
      · rw [if_neg (by simp; omega), if_neg (by simp; omega), if_neg (by simp; omega)]
        exact ih

theorem rd_cnt_succ (m : ℕ) (T : ℕ → ℕ) (u : ℕ) :
    rdCnt m T (u + 1) = rdCnt m T u + (rdL m T u).length := rd_filter_lt_succ T u _

theorem rd_cnt_zero (m : ℕ) (T : ℕ → ℕ) : rdCnt m T 0 = 0 := by simp [rdCnt]

theorem rd_cnt_le (m : ℕ) (T : ℕ → ℕ) (c : ℕ) : rdCnt m T c ≤ m := by
  unfold rdCnt
  exact (List.length_filter_le _ _).trans (by simp)

theorem rd_cnt_all (m n : ℕ) (T : ℕ → ℕ) (h : ∀ j < m, T j < n) : rdCnt m T n = m := by
  unfold rdCnt
  rw [List.filter_eq_self.mpr (fun j hj => by simpa using h j (List.mem_range.mp hj))]
  simp

theorem rd_cnt_mono (m : ℕ) (T : ℕ → ℕ) (a b : ℕ) (h : a ≤ b) : rdCnt m T a ≤ rdCnt m T b := by
  induction b with
  | zero => rw [show a = 0 by omega]
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le h with e | e
    · rw [e]
    · rw [rd_cnt_succ]; have := ih (by omega); omega

theorem rd_sum_len (m : ℕ) (T : ℕ → ℕ) (N : ℕ) :
    ∑ u ∈ Finset.range N, (rdL m T u).length = rdCnt m T N := by
  induction N with
  | zero => simp [rd_cnt_zero]
  | succ N ih => rw [Finset.sum_range_succ, ih, rd_cnt_succ]

theorem rd_csr_read {A : ISt} {n m : ℕ} {T : ℕ → ℕ}
    (hS : ∀ c ≤ n, A.a aOS c = ((rdCnt m T c : ℕ) : ℤ))
    (hA : ∀ c < n, (List.range' (A.a aOS c).toNat ((A.a aOS (c + 1)).toNat - (A.a aOS c).toNat)).map
      (fun j => (A.a aOA j).toNat) = rdL m T c)
    (u : ℕ) (hu : u < n) :
    A.a aOS u = (rdCnt m T u : ℤ) ∧ A.a aOS (u + 1) = (rdCnt m T u : ℤ) + (rdL m T u).length ∧
      ∀ i < (rdL m T u).length, (A.a aOA (rdCnt m T u + i)).toNat = (rdL m T u)[i]! := by
  have h1 := hS u hu.le
  have h2 := hS (u + 1) hu
  rw [rd_cnt_succ] at h2
  refine ⟨h1, by rw [h2]; push_cast; ring, fun i hi => ?_⟩
  have h3 := hA u hu
  rw [h1, h2] at h3
  simp only [Int.toNat_natCast, Nat.add_sub_cancel_left] at h3
  rw [← h3]
  simp [List.getElem?_range', hi]

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

theorem rd_run_seqs_append (l1 l2 : List HS) (B : ISt) :
    rd_run (seqs (l1 ++ l2)) B = rd_run (seqs l2) (rd_run (seqs l1) B) := by
  induction l1 generalizing B with
  | nil => rfl
  | cons a l ih => exact ih (rd_run a B)

theorem rd_ok_seqs_append (K : ℕ) (l1 l2 : List HS) (B : ISt) :
    rd_ok K (seqs (l1 ++ l2)) B ↔ rd_ok K (seqs l1) B ∧ rd_ok K (seqs l2) (rd_run (seqs l1) B) := by
  induction l1 generalizing B with
  | nil => simp [seqs, rd_ok, rd_run]
  | cons a l ih =>
    show rd_ok K a B ∧ rd_ok K (seqs (l ++ l2)) (rd_run a B) ↔
      (rd_ok K a B ∧ rd_ok K (seqs l) (rd_run a B)) ∧ _
    rw [ih]; simp only [and_assoc]; rfl

def rdStamp (n u : ℕ) (tl : List ℕ) (B : ISt) : Prop :=
  ∀ y < n, 0 ≤ B.a aX1 y ∧ B.a aX1 y ≤ (u : ℤ) + 1 ∧ (B.a aX1 y = (u : ℤ) + 1 ↔ y ∈ tl)

def rdTch (tl : List ℕ) (B : ISt) : Prop :=
  ∀ l (hl : l < tl.length), B.a aTch l = (tl[l] : ℤ)

def rdAcc (H Cp p : ℕ → ℕ) (P tl : List ℕ) (B : ISt) : Prop :=
  ∀ y ∈ tl, B.a aAcc y = (rdWs H Cp p P y : ℤ)

theorem rd_touch {K n m : ℕ} (H Cp p : ℕ → ℕ) (P tl : List ℕ) (u y j S : ℕ) (C : ISt)
    (hroom : Room K (8 * (n + m) + 16)) (hbig : S + 1 ≤ K)
    (hy : C.v rdY = y) (hj : C.v rdJ = j) (hu1 : C.v rdU1 = (u : ℤ) + 1)
    (hk : C.v rdK = tl.length) (hone : C.v vONE = 1)
    (hCj : C.a aC j = Cp j) (hyn : y < n) (hun : u < n) (hjm : j < m) (htl : tl.length ≤ m)
    (hpj : p (H j) = y) (hnd : tl.Nodup)
    (hst : rdStamp n u tl C) (htc : rdTch tl C) (hac : rdAcc H Cp p P tl C)
    (hfresh : y ∉ tl → rdWs H Cp p P y = 0)
    (hS : rdWs H Cp p (P ++ [j]) y ≤ S) :
    rd_ok K rdP1touch C ∧
      (rd_run rdP1touch C).v rdK = (if y ∈ tl then tl else tl ++ [y]).length ∧
      rdStamp n u (if y ∈ tl then tl else tl ++ [y]) (rd_run rdP1touch C) ∧
      rdTch (if y ∈ tl then tl else tl ++ [y]) (rd_run rdP1touch C) ∧
      rdAcc H Cp p (P ++ [j]) (if y ∈ tl then tl else tl ++ [y]) (rd_run rdP1touch C) ∧
      (if y ∈ tl then tl else tl ++ [y]).Nodup := by
  have wy : IWin K (y : ℤ) := rd_win_nat hroom (by omega)
  have wj : IWin K (j : ℤ) := rd_win_nat hroom (by omega)
  have wk : IWin K (tl.length : ℤ) := rd_win_nat hroom (by omega)
  have hwsj : rdWs H Cp p (P ++ [j]) y = rdWs H Cp p P y + Cp j := by
    rw [rd_ws_append, rd_ws_single, if_pos hpj]
  have hwo : ∀ y', y' ≠ y → rdWs H Cp p (P ++ [j]) y' = rdWs H Cp p P y' := by
    intro y' h; rw [rd_ws_append, rd_ws_single, if_neg (by rw [hpj]; exact Ne.symm h)]; simp
  obtain ⟨st0, st1, st2⟩ := hst y hyn
  by_cases hin : y ∈ tl
  · have hsy : C.a aX1 y = (u : ℤ) + 1 := st2.mpr hin
    have e1 : rd_run rdP1touch C =
        (((((C.setv rdT (C.a aX1 y)).setv rdD 0).setv rdT (C.a aAcc y)).setv rdW (Cp j)).setv
          rdT (C.a aAcc y + Cp j)).seta aAcc y (C.a aAcc y + Cp j) := by
      simp only [rdP1touch, seqs, rd_run, rd_run_ne rdT rdU1 rdD (by decide) (by decide)]
      simp +decide [hy, hj, hu1, hsy, hCj]
    have hacy : C.a aAcc y = rdWs H Cp p P y := hac y hin
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [rdP1touch, seqs, rd_ok, rd_run, rd_ok_ne K rdT rdU1 rdD (by decide) (by decide),
        rd_run_ne rdT rdU1 rdD (by decide) (by decide)]
      simp +decide [hy, hj, hu1, hsy, hCj, wy, wj]
      rw [hacy]
      have : rdWs H Cp p P y + Cp j ≤ S := hwsj ▸ hS
      exact rd_abs_le (by omega) (by omega)
    · rw [e1, if_pos hin]; simp +decide [hk]
    · rw [e1, if_pos hin]; intro y' hy'; simp +decide only [ISt.seta_a, ISt.setv_a]
      simp +decide; exact hst y' hy'
    · rw [e1, if_pos hin]; intro l hl; simp +decide; exact htc l hl
    · rw [e1, if_pos hin]; intro y' hy'
      simp +decide only [ISt.seta_a, ISt.setv_a]
      by_cases e : y' = y
      · subst e; simp +decide [hacy, hwsj]
      · simp +decide [e, hwo y' e]; exact hac y' hy'
    · rw [if_pos hin]; exact hnd
  · have hsy : C.a aX1 y ≠ (u : ℤ) + 1 := fun h => hin (st2.mp h)
    have e1 : rd_run rdP1touch C =
        (((((((((((C.setv rdT (C.a aX1 y)).setv rdD (-|C.a aX1 y - ((u : ℤ) + 1)|)).seta aX1 y
          ((u : ℤ) + 1)).seta aTch tl.length y).setv rdK (tl.length + 1)).setv rdT 0).seta aAcc y
          0).setv rdT 0).setv rdW (Cp j)).setv rdT (0 + Cp j)).seta aAcc y (0 + Cp j)) := by
      simp only [rdP1touch, seqs, rd_run, rd_run_ne rdT rdU1 rdD (by decide) (by decide)]
      simp +decide [hy, hj, hu1, hsy, hCj, hk, hone]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [rdP1touch, seqs, rd_ok, rd_run, rd_ok_ne K rdT rdU1 rdD (by decide) (by decide),
        rd_run_ne rdT rdU1 rdD (by decide) (by decide)]
      simp +decide [hy, hj, hu1, hsy, hCj, wy, wj, hk, hone, wk]
      have hc : Cp j ≤ S := by rw [hwsj] at hS; omega
      have hR := hroom; unfold Room at hR
      exact ⟨⟨rd_abs_le (by omega) (by omega), rd_abs_le (by omega) (by omega)⟩, by omega⟩
    · rw [e1, if_neg hin]; simp +decide
    · rw [e1, if_neg hin]; intro y' hy'
      simp +decide only [ISt.seta_a, ISt.setv_a]
      by_cases e : y' = y
      · subst e; simp +decide; omega
      · simp +decide [e]
        obtain ⟨a0, a1, a2⟩ := hst y' hy'
        exact ⟨a0, a1, a2⟩
    · rw [e1, if_neg hin]; intro l hl
      simp only [List.length_append, List.length_singleton] at hl
      simp +decide only [ISt.seta_a, ISt.setv_a]
      by_cases e : l = tl.length
      · subst e; simp +decide
      · simp +decide [e]
        rw [List.getElem_append_left (by omega)]; exact htc l (by omega)
    · rw [e1, if_neg hin]; intro y' hy'
      simp +decide only [ISt.seta_a, ISt.setv_a]
      by_cases e : y' = y
      · subst e; simp +decide [hwsj, hfresh hin]
      · simp +decide [e, hwo y' e]
        exact hac y' (by simpa [e] using hy')
    · rw [if_neg hin]; exact hnd.append (List.nodup_singleton y) (by simpa using hin)

def rdInV : List (Fin NV) := [rdI, rdCI, rdJ, rdY, rdD, rdT, rdW, rdK]

def rdInI (n : ℕ) (H Cp p : ℕ → ℕ) (Lu : List ℕ) (u x s len : ℕ) (Bu : ISt) (i : ℕ) (B : ISt) :
    Prop :=
  Fr rdInV [aX1, aTch, aAcc] Bu B ∧
  B.v rdX = x ∧ B.v rdS = s ∧ B.v rdU = u ∧ B.v rdU1 = (u : ℤ) + 1 ∧ B.v rdLen = len ∧
  ∃ tl : List ℕ, B.v rdK = tl.length ∧ tl.Nodup ∧ tl.length ≤ i ∧
    (∀ y, y ∈ tl ↔ y ≠ x ∧ ∃ j ∈ Lu.take i, p (H j) = y) ∧
    rdTch tl B ∧ rdStamp n u tl B ∧ rdAcc H Cp p (Lu.take i) tl B

def rdP1pre : List HS := [.add rdJ rdS rdI, .aget rdJ aOA rdJ, rdClamp, .aget rdY aH rdJ,
  .aget rdY aPart rdY]

theorem rd_inner_step {K n m : ℕ} (H Cp p : ℕ → ℕ) (Lu : List ℕ) (u x s S : ℕ) (Bu : ISt)
    (hroom : Room K (8 * (n + m) + 16)) (hbig : S + 1 ≤ K)
    (hOA : ∀ i (hi : i < Lu.length), (Bu.a aOA (s + i)).toNat = Lu[i])
    (hH : ∀ j < m, Bu.a aH j = H j ∧ Bu.a aC j = Cp j ∧ H j < n)
    (hP : ∀ v < n, Bu.a aPart v = p v) (hone : Bu.v vONE = 1)
    (hLu : ∀ j ∈ Lu, j < m) (hrep : RepMap n p) (hun : u < n) (hxn : x < n)
    (hsl : s + Lu.length ≤ m) (hwS : ∀ y, rdWs H Cp p Lu y ≤ S)
    (i : ℕ) (hi : i < Lu.length) (B : ISt) (hI : rdInI n H Cp p Lu u x s Lu.length Bu i B)
    (hBi : B.v rdI = i) :
    rd_ok K rdP1inner B ∧ rdInI n H Cp p Lu u x s Lu.length Bu (i + 1) (rd_run rdP1inner B) := by
  obtain ⟨hF, hx, hs, hu, hu1, hlen, tl, hk, hnd, htl, hmem, htc, hst, hac⟩ := hI
  have hR := hroom; unfold Room at hR
  set j := Lu[i] with hjdef
  have hjm : j < m := hLu j (List.getElem_mem hi)
  obtain ⟨hHj, hCj, hHn⟩ := hH j hjm
  have hBH : B.a aH j = H j := by rw [hF.2.1 aH (by decide)]; exact hHj
  have hBC : B.a aC j = Cp j := by rw [hF.2.1 aC (by decide)]; exact hCj
  have hBP : B.a aPart (H j) = p (H j) := by rw [hF.2.1 aPart (by decide)]; exact hP _ hHn
  have hBO : (B.a aOA (s + i)).toNat = j := by rw [hF.2.1 aOA (by decide)]; exact hOA i hi
  have hBone : B.v vONE = 1 := by rw [hF.1 vONE (by decide)]; exact hone
  have hyn : p (H j) < n := (hrep _ hHn).1
  have h1 : ((s : ℤ) + (i : ℤ)).toNat = s + i := by omega
  have h2 : max (B.a aOA (s + i)) 0 = (j : ℤ) := by omega
  have e0 : rdP1inner = seqs (rdP1pre ++ [rdNe rdY rdX rdD rdP1touch .skip]) := rfl

  have hpre_ok : rd_ok K (seqs rdP1pre) B := by
    simp only [rdP1pre, seqs, rd_ok, rd_run, rd_run_clamp, rd_ok_clamp]
    simp +decide [hs, hBi, h1, h2, hBH]
    refine ⟨rd_abs_le (by omega) (by omega), rd_win_nat hroom (by omega),
      rd_win_nat hroom (by omega), rd_win_nat hroom (by omega)⟩
  set B1 := rd_run (seqs rdP1pre) B with hB1
  have hB1J : B1.v rdJ = j := by
    simp only [hB1, rdP1pre, seqs, rd_run, rd_run_clamp]; simp +decide [hs, hBi, h1, h2]
  have hB1Y : B1.v rdY = p (H j) := by
    simp only [hB1, rdP1pre, seqs, rd_run, rd_run_clamp]; simp +decide [hs, hBi, h1, h2, hBH, hBP]
  have hB1a : B1.a = B.a := by
    simp only [hB1, rdP1pre, seqs, rd_run, rd_run_clamp]; simp +decide
  have hB1v : ∀ z, z ≠ rdJ → z ≠ rdY → B1.v z = B.v z := by
    intro z h1 h2
    simp only [hB1, rdP1pre, seqs, rd_run, rd_run_clamp]; simp +decide [h1, h2]
  have hB1x : B1.v rdX = x := by rw [hB1v _ (by decide) (by decide), hx]
  have htake : Lu.take (i + 1) = Lu.take i ++ [j] := rd_take_succ Lu i hi
  have hle : rdWs H Cp p (Lu.take i ++ [j]) (p (H j)) ≤ S :=
    htake ▸ (rd_ws_take_le H Cp p Lu (i + 1) _).trans (hwS _)
  rw [e0, rd_ok_seqs_append, rd_run_seqs_append]
  simp only [seqs, rd_ok, rd_run, and_true]
  rw [rd_ok_ne K rdY rdX rdD (by decide) (by decide), rd_run_ne rdY rdX rdD (by decide) (by decide),
    hB1Y, hB1x]
  have hfr : ∀ B', Fr rdInV [aX1, aTch, aAcc] B1 B' → Fr rdInV [aX1, aTch, aAcc] Bu B' := by
    intro B' h
    refine rd_Fr_trans hF (rd_Fr_trans ?_ h)
    exact rd_Fr_mono (rd_run_fr _ (by decide) B) (by decide) (by decide)
  by_cases hyx : (p (H j) : ℤ) = x
  · have hyx' : p (H j) = x := by exact_mod_cast hyx
    rw [if_pos hyx, if_pos hyx]
    simp only [rd_run, rd_ok]
    rw [← hB1]
    refine ⟨⟨hpre_ok, by rw [hyx']; simp, trivial⟩, ?_, ?_⟩
    · exact hfr _ (rd_Fr_setv (rd_Fr_refl _ _ _) _ (by decide) _)
    · refine ⟨by simp +decide [hB1x], by simp +decide [hB1v, hs], by simp +decide [hB1v, hu],
        by simp +decide [hB1v, hu1], by simp +decide [hB1v, hlen], tl, by simp +decide [hB1v, hk],
        hnd, by omega, fun y => ?_, fun l hl => ?_, fun y hy => ?_, fun y hy => ?_⟩
      · rw [hmem, htake]; simp only [List.mem_append, List.mem_singleton]
        constructor
        · rintro ⟨h1, j', h2, h3⟩; exact ⟨h1, j', Or.inl h2, h3⟩
        · rintro ⟨h1, j', h2 | h2, h3⟩
          · exact ⟨h1, j', h2, h3⟩
          · subst h2; exact absurd (h3.symm.trans hyx') h1
      · simp only [ISt.setv_a, hB1a]; exact htc l hl
      · simp only [ISt.setv_a, hB1a]; exact hst y hy
      · simp only [ISt.setv_a, hB1a, htake, rd_ws_append, rd_ws_single]
        rw [if_neg (by rw [hyx']; exact Ne.symm ((hmem y).mp hy).1)]; simpa using hac y hy
  · rw [if_neg hyx, if_neg hyx]
    rw [← hB1]
    set C := B1.setv rdD (-|(p (H j) : ℤ) - x|) with hC
    have hfresh : p (H j) ∉ tl → rdWs H Cp p (Lu.take i) (p (H j)) = 0 := by
      intro h
      apply rd_ws_zero
      intro j' hj' e
      exact h ((hmem _).mpr ⟨fun e' => hyx (by rw [e']), j', hj', e⟩)
    obtain ⟨t0, t1, t2, t3, t4, t5⟩ := rd_touch (K := K) (n := n) (m := m) H Cp p (Lu.take i) tl u
      (p (H j)) j S C hroom hbig
      (by simp +decide [hC, hB1Y]) (by simp +decide [hC, hB1J])
      (by simp +decide [hC, hB1v, hu1]) (by simp +decide [hC, hB1v, hk])
      (by simp +decide [hC, hB1v, hBone]) (by simp [hC, hB1a, hBC]) hyn hun hjm (by omega) rfl hnd
      (by intro y hy; simp only [hC, ISt.setv_a, hB1a]; exact hst y hy)
      (by intro l hl; simp only [hC, ISt.setv_a, hB1a]; exact htc l hl)
      (by intro y hy; simp only [hC, ISt.setv_a, hB1a]; exact hac y hy) hfresh hle
    have hxs : |(p (H j) : ℤ) - x| ≤ K := by
      rw [abs_le]; constructor <;> omega
    refine ⟨⟨hpre_ok, hxs, t0⟩, ?_, ?_⟩
    · exact hfr _ (rd_Fr_trans (rd_Fr_setv (rd_Fr_refl _ _ _) _ (by decide) _)
        (rd_Fr_mono (rd_run_fr _ (by decide) C) (by decide) (by decide)))
    · have hv : ∀ z, z ∉ rd_wv rdP1touch → z ≠ rdD → z ≠ rdJ → z ≠ rdY →
          (rd_run rdP1touch C).v z = B.v z := by
        intro z h1 h2 h3 h4
        rw [rd_run_v _ (by decide) _ _ h1]; simp +decide only [hC, ISt.setv_v, h2, if_false]
        exact hB1v z h3 h4
      refine ⟨by rw [hv _ (by decide) (by decide) (by decide) (by decide), hx],
        by rw [hv _ (by decide) (by decide) (by decide) (by decide), hs],
        by rw [hv _ (by decide) (by decide) (by decide) (by decide), hu],
        by rw [hv _ (by decide) (by decide) (by decide) (by decide), hu1],
        by rw [hv _ (by decide) (by decide) (by decide) (by decide), hlen],
        _, t1, t5, ?_, fun y => ?_, t3, t2, htake ▸ t4⟩
      · split_ifs <;> (try simp only [List.length_append, List.length_singleton]) <;> omega
      · rw [htake]
        have hyx'' : p (H j) ≠ x := fun e => hyx (by rw [e])
        split_ifs with hin
        · rw [hmem]; simp only [List.mem_append, List.mem_singleton]
          constructor
          · rintro ⟨h1, j', h2, h3⟩; exact ⟨h1, j', Or.inl h2, h3⟩
          · rintro ⟨h1, j', h2 | h2, h3⟩
            · exact ⟨h1, j', h2, h3⟩
            · subst h2; rw [← h3]; exact (hmem _).mp hin
        · simp only [List.mem_append, List.mem_singleton, hmem]
          constructor
          · rintro (⟨h1, j', h2, h3⟩ | rfl)
            · exact ⟨h1, j', Or.inl h2, h3⟩
            · exact ⟨hyx'', j, Or.inr rfl, rfl⟩
          · rintro ⟨h1, j', h2 | h2, h3⟩
            · exact Or.inl ⟨h1, j', h2, h3⟩
            · subst h2; exact Or.inr h3.symm

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

theorem rd_inI_setv {n : ℕ} {H Cp p : ℕ → ℕ} {Lu : List ℕ} {u x s len : ℕ} {Bu : ISt} {i : ℕ}
    {B : ISt} (h : rdInI n H Cp p Lu u x s len Bu i B) (z : Fin NV) (hz : z ∈ rdInV)
    (h1 : z ≠ rdX) (h2 : z ≠ rdS) (h3 : z ≠ rdU) (h4 : z ≠ rdU1) (h5 : z ≠ rdLen) (h6 : z ≠ rdK)
    (w : ℤ) : rdInI n H Cp p Lu u x s len Bu i (B.setv z w) := by
  obtain ⟨hF, hx, hs, hu, hu1, hlen, tl, hk, rest⟩ := h
  refine ⟨rd_Fr_setv hF z hz w, ?_, ?_, ?_, ?_, ?_, tl, ?_, rest⟩ <;>
    simp only [ISt.setv_v, if_neg (Ne.symm h1), if_neg (Ne.symm h2), if_neg (Ne.symm h3),
      if_neg (Ne.symm h4), if_neg (Ne.symm h5), if_neg (Ne.symm h6)] <;> assumption

theorem rd_inner_loop {K n m : ℕ} (H Cp p : ℕ → ℕ) (Lu : List ℕ) (u x s S : ℕ) (Bu : ISt)
    (hroom : Room K (8 * (n + m) + 16)) (hbig : S + 1 ≤ K)
    (hOA : ∀ i (hi : i < Lu.length), (Bu.a aOA (s + i)).toNat = Lu[i])
    (hH : ∀ j < m, Bu.a aH j = H j ∧ Bu.a aC j = Cp j ∧ H j < n)
    (hP : ∀ v < n, Bu.a aPart v = p v) (hone : Bu.v vONE = 1)
    (hLu : ∀ j ∈ Lu, j < m) (hrep : RepMap n p) (hun : u < n) (hxn : x < n)
    (hsl : s + Lu.length ≤ m) (hwS : ∀ y, rdWs H Cp p Lu y ≤ S)
    (hx : Bu.v rdX = x) (hs : Bu.v rdS = s) (hu : Bu.v rdU = u) (hu1 : Bu.v rdU1 = (u : ℤ) + 1)
    (hlen : Bu.v rdLen = Lu.length) (hk : Bu.v rdK = 0)
    (hst : ∀ y < n, 0 ≤ Bu.a aX1 y ∧ Bu.a aX1 y ≤ u) :
    IRuns K (hfor rdI rdCI rdLen vONE rdP1inner) Bu (Lu.length * (336 + 7) + 10)
      (rdInI n H Cp p Lu u x s Lu.length Bu Lu.length) := by
  have hR := hroom; unfold Room at hR
  refine rd_for rdI rdCI rdLen rdP1inner Lu.length 336
    (rdInI n H Cp p Lu u x s Lu.length Bu) Bu (by decide) (by decide) (by decide) (by decide)
    (by decide) hlen hone (by omega) ?_ ?_ (by decide) ?_
  · intro k B w h
    exact ⟨rd_inI_setv h _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) w, rd_inI_setv h _ (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) w⟩
  · refine ⟨rd_Fr_refl _ _ _, hx, hs, hu, hu1, hlen, [], by simpa using hk, List.nodup_nil,
      le_refl _, fun y => ?_, fun l hl => absurd hl (by simp), fun y hy => ?_,
      fun y hy => absurd hy (by simp)⟩
    · simp
    · obtain ⟨a, b⟩ := hst y hy
      exact ⟨a, by omega, by simp; omega⟩
  · intro k hk B hB hi hc ho
    obtain ⟨h1, h2⟩ := rd_inner_step H Cp p Lu u x s S Bu hroom hbig hOA hH hP hone hLu hrep hun
      hxn hsl hwS k hk B hB hi
    refine ⟨h1, h2, ?_, ?_, ?_⟩ <;> rw [rd_run_v _ (by decide) _ _ (by decide)] <;> assumption

def rdRecArr (m : ℕ) (T H Cp p : ℕ → ℕ) (R : List (ℕ × ℕ)) (B : ISt) : Prop :=
  ∀ i (hi : i < R.length), B.a aRU i = R[i].1 ∧ B.a aRC i = R[i].2 ∧
    B.a aRW i = wsum m T H Cp p R[i].1 R[i].2

def rdEdgArr (p : ℕ → ℕ) (E : List (ℕ × ℕ)) (B : ISt) : Prop :=
  ∀ i (hi : i < E.length), B.a aEF i = p E[i].1 ∧ B.a aET i = E[i].2 ∧ B.a aEW i = E[i].1

def rdRecB : HS := seqs [.aset aRU vNR rdU, .aset aRC vNR rdY, .aset aRW vNR rdW, .add vNR vNR vONE]
def rdEdgB : HS := seqs [.aset aEF vNE rdX, .aset aET vNE rdY, .aset aEW vNE rdU, .add vNE vNE vONE]

theorem rd_recB {K N m : ℕ} (T H Cp p : ℕ → ℕ) (R : List (ℕ × ℕ)) (u y : ℕ) (C : ISt)
    (hroom : Room K N) (hRl : R.length ≤ N)
    (hN : C.v vNR = R.length) (hR : rdRecArr m T H Cp p R C) (hu : C.v rdU = u) (hy : C.v rdY = y)
    (hw : C.v rdW = wsum m T H Cp p u y) (hone : C.v vONE = 1) :
    rd_ok K rdRecB C ∧ (rd_run rdRecB C).v vNR = (R ++ [(u, y)]).length ∧
      rdRecArr m T H Cp p (R ++ [(u, y)]) (rd_run rdRecB C) := by
  have hw' : IWin K (R.length : ℤ) := rd_win_nat hroom (by omega)
  have hR' := hroom; unfold Room at hR'
  refine ⟨?_, ?_, ?_⟩
  · simp only [rdRecB, seqs, rd_ok, rd_run]; simp +decide [hN, hone, hw']
    exact rd_abs_le (by omega) (by omega)
  · simp only [rdRecB, seqs, rd_run]; simp +decide [hN, hone]
  · intro i hi
    simp only [List.length_append, List.length_singleton] at hi
    simp only [rdRecB, seqs, rd_run]; simp +decide [hN, hone, hu, hy, hw]
    by_cases e : i = R.length
    · subst e; simp
    · simp only [e, if_false]
      rw [List.getElem_append_left (by omega)]; exact hR i (by omega)

theorem rd_edgB {K N : ℕ} (p : ℕ → ℕ) (E : List (ℕ × ℕ)) (u y : ℕ) (C : ISt)
    (hroom : Room K N) (hEl : E.length ≤ N)
    (hN : C.v vNE = E.length) (hE : rdEdgArr p E C) (hu : C.v rdU = u) (hy : C.v rdY = y)
    (hx : C.v rdX = p u) (hone : C.v vONE = 1) :
    rd_ok K rdEdgB C ∧ (rd_run rdEdgB C).v vNE = (E ++ [(u, y)]).length ∧
      rdEdgArr p (E ++ [(u, y)]) (rd_run rdEdgB C) := by
  have hw' : IWin K (E.length : ℤ) := rd_win_nat hroom (by omega)
  have hR' := hroom; unfold Room at hR'
  refine ⟨?_, ?_, ?_⟩
  · simp only [rdEdgB, seqs, rd_ok, rd_run]; simp +decide [hN, hone, hw']
    exact rd_abs_le (by omega) (by omega)
  · simp only [rdEdgB, seqs, rd_run]; simp +decide [hN, hone]
  · intro i hi
    simp only [List.length_append, List.length_singleton] at hi
    simp only [rdEdgB, seqs, rd_run]; simp +decide [hN, hone, hu, hy, hx]
    by_cases e : i = E.length
    · subst e; simp
    · simp only [e, if_false]
      rw [List.getElem_append_left (by omega)]; exact hE i (by omega)

def rdNewR (m : ℕ) (T H Cp p : ℕ → ℕ) (u : ℕ) (L : List ℕ) : List (ℕ × ℕ) :=
  (L.filter (fun y => decide (0 < wsum m T H Cp p u y))).map (fun y => (u, y))

def rdNewE (m : ℕ) (T H Cp p : ℕ → ℕ) (LN LD d : ℕ) (u : ℕ) (L : List ℕ) : List (ℕ × ℕ) :=
  (L.filter (fun y => decide ((LN : ℤ) < 4 * d * LD * (wsum m T H Cp p u y : ℤ)))).map
    (fun y => (u, y))

theorem rd_newR_snoc (m : ℕ) (T H Cp p : ℕ → ℕ) (u : ℕ) (L : List ℕ) (y : ℕ) :
    rdNewR m T H Cp p u (L ++ [y]) = rdNewR m T H Cp p u L ++
      (if 0 < wsum m T H Cp p u y then [(u, y)] else []) := by
  unfold rdNewR; rw [List.filter_append, List.map_append]; congr 1
  by_cases h : 0 < wsum m T H Cp p u y <;> simp [h]

theorem rd_newE_snoc (m : ℕ) (T H Cp p : ℕ → ℕ) (LN LD d : ℕ) (u : ℕ) (L : List ℕ) (y : ℕ) :
    rdNewE m T H Cp p LN LD d u (L ++ [y]) = rdNewE m T H Cp p LN LD d u L ++
      (if (LN : ℤ) < 4 * d * LD * (wsum m T H Cp p u y : ℤ) then [(u, y)] else []) := by
  unfold rdNewE; rw [List.filter_append, List.map_append]; congr 1
  by_cases h : (LN : ℤ) < 4 * d * LD * (wsum m T H Cp p u y : ℤ) <;> simp [h]

theorem rd_newR_len (m : ℕ) (T H Cp p : ℕ → ℕ) (u : ℕ) (L : List ℕ) :
    (rdNewR m T H Cp p u L).length ≤ L.length := by
  unfold rdNewR; rw [List.length_map]; exact List.length_filter_le _ _

theorem rd_newE_len (m : ℕ) (T H Cp p : ℕ → ℕ) (LN LD d : ℕ) (u : ℕ) (L : List ℕ) :
    (rdNewE m T H Cp p LN LD d u L).length ≤ L.length := by
  unfold rdNewE; rw [List.length_map]; exact List.length_filter_le _ _

theorem rd_recArr_congr {m : ℕ} {T H Cp p : ℕ → ℕ} {R : List (ℕ × ℕ)} {B B' : ISt}
    (h1 : B'.a aRU = B.a aRU) (h2 : B'.a aRC = B.a aRC) (h3 : B'.a aRW = B.a aRW)
    (h : rdRecArr m T H Cp p R B) : rdRecArr m T H Cp p R B' := fun i hi => by
  rw [h1, h2, h3]; exact h i hi

theorem rd_edgArr_congr {p : ℕ → ℕ} {E : List (ℕ × ℕ)} {B B' : ISt}
    (h1 : B'.a aEF = B.a aEF) (h2 : B'.a aET = B.a aET) (h3 : B'.a aEW = B.a aEW)
    (h : rdEdgArr p E B) : rdEdgArr p E B' := fun i hi => by
  rw [h1, h2, h3]; exact h i hi

theorem rd_mul_bound (K d LD w S LN : ℕ) (hw : w ≤ S) (hbig : LN + 4 * d * LD * S ≤ K) :
    |(4 * (d : ℤ) * LD) * w| ≤ K ∧ |(LN : ℤ) - 4 * d * LD * w| ≤ K := by
  have h1 : 4 * d * LD * w ≤ 4 * d * LD * S := Nat.mul_le_mul_left _ hw
  have h2 : ((4 * d * LD * w : ℕ) : ℤ) = 4 * (d : ℤ) * LD * w := by push_cast; ring
  rw [← h2]; constructor <;> rw [abs_le] <;> constructor <;> omega

def rdEmV : List (Fin NV) := [rdI, rdCI, rdY, rdW, rdT, rdD, vNR, vNE]

def rdEmI (m : ℕ) (T H Cp p : ℕ → ℕ) (LN LD d : ℕ) (u x : ℕ) (tl : List ℕ) (R E : List (ℕ × ℕ))
    (Be : ISt) (l : ℕ) (B : ISt) : Prop :=
  Fr rdEmV [aRU, aRC, aRW, aEF, aET, aEW] Be B ∧ B.v rdX = x ∧ B.v rdU = u ∧
    B.v vNR = (R ++ rdNewR m T H Cp p u (tl.take l)).length ∧
    B.v vNE = (E ++ rdNewE m T H Cp p LN LD d u (tl.take l)).length ∧
    rdRecArr m T H Cp p (R ++ rdNewR m T H Cp p u (tl.take l)) B ∧
    rdEdgArr p (E ++ rdNewE m T H Cp p LN LD d u (tl.take l)) B

theorem rd_emit_step {K N m : ℕ} (T H Cp p : ℕ → ℕ) (LN LD d S : ℕ) (u x : ℕ) (tl : List ℕ)
    (R E : List (ℕ × ℕ)) (Be : ISt) (hroom : Room K N) (hRl : R.length + tl.length ≤ N)
    (hEl : E.length + tl.length ≤ N) (htn : ∀ y ∈ tl, y ≤ N)
    (hbig : LN + 4 * d * LD * S ≤ K) (hSK : S + 1 ≤ K) (hwS : ∀ y, wsum m T H Cp p u y ≤ S)
    (hxp : x = p u)
    (hTch : ∀ l (hl : l < tl.length), Be.a aTch l = (tl[l] : ℤ))
    (hAcc : ∀ y ∈ tl, Be.a aAcc y = (wsum m T H Cp p u y : ℤ))
    (hTH : Be.v vTH = 4 * d * LD) (hLN : Be.v vLN = LN) (hone : Be.v vONE = 1)
    (l : ℕ) (hl : l < tl.length) (B : ISt) (hI : rdEmI m T H Cp p LN LD d u x tl R E Be l B)
    (hBl : B.v rdI = l) :
    rd_ok K rdP1emit B ∧ rdEmI m T H Cp p LN LD d u x tl R E Be (l + 1) (rd_run rdP1emit B) := by
  obtain ⟨hF, hx, hu, hNR, hNE, hRA, hEA⟩ := hI
  have hR' := hroom; unfold Room at hR'
  set y := tl[l] with hy
  set w := wsum m T H Cp p u y with hwdef
  have hyN : y ≤ N := htn y (List.getElem_mem hl)
  have hBT : B.a aTch l = y := by rw [hF.2.1 aTch (by decide)]; exact hTch l hl
  have hBA : B.a aAcc y = w := by rw [hF.2.1 aAcc (by decide)]; exact hAcc y (List.getElem_mem hl)
  have hBTH : B.v vTH = 4 * d * LD := by rw [hF.1 vTH (by decide)]; exact hTH
  have hBLN : B.v vLN = LN := by rw [hF.1 vLN (by decide)]; exact hLN
  have hBone : B.v vONE = 1 := by rw [hF.1 vONE (by decide)]; exact hone
  have hwS' : w ≤ S := hwS y
  have htake : tl.take (l + 1) = tl.take l ++ [y] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hl]; rfl
  have hlR : (rdNewR m T H Cp p u (tl.take l)).length ≤ l :=
    (rd_newR_len _ _ _ _ _ _ _).trans (by simp)
  have hlE : (rdNewE m T H Cp p LN LD d u (tl.take l)).length ≤ l :=
    (rd_newE_len _ _ _ _ _ _ _ _ _ _).trans (by simp)
  have e0 : rdP1emit = seqs ([.aget rdY aTch rdI, .aget rdW aAcc rdY, .setc rdT 0] ++
      [rdLt rdT rdW rdD rdRecB .skip] ++ [.mul rdT vTH rdW] ++ [rdLt vLN rdT rdD rdEdgB .skip]) := rfl
  rw [e0]
  simp only [rd_ok_seqs_append, rd_run_seqs_append]
  set C1 := rd_run (seqs [.aget rdY aTch rdI, .aget rdW aAcc rdY, .setc rdT 0]) B with hC1
  have ok1 : rd_ok K (seqs [.aget rdY aTch rdI, .aget rdW aAcc rdY, .setc rdT 0]) B := by
    simp only [seqs, rd_ok, rd_run]; simp +decide [hBl, hBT]
    exact ⟨rd_win_nat hroom (by omega), rd_win_nat hroom (by omega)⟩
  have c1a : C1.a = B.a := by simp only [hC1, seqs, rd_run]; simp
  have c1v : ∀ z, z ≠ rdY → z ≠ rdW → z ≠ rdT → C1.v z = B.v z := by
    intro z h1 h2 h3; simp only [hC1, seqs, rd_run]; simp [h1, h2, h3]
  have c1y : C1.v rdY = y := by simp only [hC1, seqs, rd_run]; simp +decide [hBl, hBT]
  have c1w : C1.v rdW = w := by simp only [hC1, seqs, rd_run]; simp +decide [hBl, hBT, hBA]
  have c1t : C1.v rdT = 0 := by simp only [hC1, seqs, rd_run]; simp +decide

  set C2 := rd_run (seqs [rdLt rdT rdW rdD rdRecB .skip]) C1 with hC2
  have hrec : rd_ok K (seqs [rdLt rdT rdW rdD rdRecB .skip]) C1 ∧
      C2.v vNR = (R ++ rdNewR m T H Cp p u (tl.take (l + 1))).length ∧
      rdRecArr m T H Cp p (R ++ rdNewR m T H Cp p u (tl.take (l + 1))) C2 ∧
      (∀ z, z ≠ vNR → z ≠ rdD → C2.v z = C1.v z) ∧
      (∀ t, t ∉ [aRU, aRC, aRW] → C2.a t = C1.a t) := by
    rw [htake, rd_newR_snoc]
    simp only [hC2, seqs, rd_ok, rd_run, rd_ok_lt, rd_run_lt, c1t, c1w, and_true]
    by_cases hp : (0 : ℤ) < w
    · have hp' : 0 < w := by exact_mod_cast hp
      rw [if_pos hp, if_pos hp, if_pos hp']
      set C := C1.setv rdD (0 - w)
      obtain ⟨r1, r2, r3⟩ := rd_recB (K := K) (N := N) T H Cp p (R ++ rdNewR m T H Cp p u (tl.take l))
        u y C hroom (by simp; omega) (by simp +decide [C, c1v, hNR]) (rd_recArr_congr (by simp [C, c1a]) (by simp [C, c1a])
          (by simp [C, c1a]) hRA)
        (by simp +decide [C, c1v, hu]) (by simp +decide [C, c1y])
        (by simp +decide only [C, ISt.setv_v, if_false]; exact c1w)
        (by simp +decide [C, c1v, hBone])
      refine ⟨⟨rd_abs_le (by omega) (by omega), r1⟩, by rw [r2, List.append_assoc], ?_, ?_, ?_⟩
      · rw [← List.append_assoc]; exact r3
      · intro z h1 h2
        rw [rd_run_v _ (by decide) _ _ (by simp +decide [rdRecB, rd_wv, seqs]; exact h1)]
        simp [C, h2]
      · intro t ht
        rw [rd_run_a _ (by decide) _ _ (by simpa [rdRecB, rd_wa, seqs] using ht)]; rfl
    · have hp' : ¬ 0 < w := by exact_mod_cast hp
      rw [if_neg hp, if_neg hp, if_neg hp']
      simp only [rd_ok, rd_run, List.append_nil, ISt.setv_a]
      refine ⟨⟨rd_abs_le (by omega) (by omega), trivial⟩, ?_, ?_, ?_, fun _ _ => trivial⟩
      · simp +decide [c1v, hNR]
      · exact rd_recArr_congr (by simp [c1a]) (by simp [c1a]) (by simp [c1a]) hRA
      · intro z h1 h2; simp [h2]
  obtain ⟨okr, c2nr, c2ra, c2v, c2a⟩ := hrec
  rw [htake] at c2nr c2ra

  have hmul : |C2.v vTH * C2.v rdW| ≤ K := by
    rw [c2v _ (by decide) (by decide), c2v _ (by decide) (by decide),
      c1v _ (by decide) (by decide) (by decide), hBTH, c1w]
    exact (rd_mul_bound K d LD w S LN hwS' hbig).1
  set C3 := rd_run (seqs [.mul rdT vTH rdW]) C2 with hC3
  have c3 : C3 = C2.setv rdT (C2.v vTH * C2.v rdW) := by simp only [hC3, seqs, rd_run]
  have c3t : C3.v rdT = 4 * d * LD * w := by
    rw [c3]; simp +decide only [ISt.setv_v, if_true]
    rw [c2v _ (by decide) (by decide), c2v _ (by decide) (by decide),
      c1v _ (by decide) (by decide) (by decide), hBTH, c1w]
  have c3ln : C3.v vLN = LN := by
    rw [c3]; simp +decide only [ISt.setv_v, if_false]
    rw [c2v _ (by decide) (by decide), c1v _ (by decide) (by decide) (by decide), hBLN]
  have c3y : C3.v rdY = y := by
    rw [c3]; simp +decide only [ISt.setv_v, if_false]; rw [c2v _ (by decide) (by decide), c1y]

  have hfin : rd_ok K (seqs [rdLt vLN rdT rdD rdEdgB .skip]) C3 ∧
      rdEmI m T H Cp p LN LD d u x tl R E Be (l + 1)
        (rd_run (seqs [rdLt vLN rdT rdD rdEdgB .skip]) C3) := by
    have hFr3 : Fr rdEmV [aRU, aRC, aRW, aEF, aET, aEW] Be C3 := by
      refine rd_Fr_trans hF (rd_Fr_mono (rd_run_fr (seqs ([.aget rdY aTch rdI, .aget rdW aAcc rdY,
        .setc rdT 0] ++ [rdLt rdT rdW rdD rdRecB .skip] ++ [.mul rdT vTH rdW])) (by decide) B)
        (by decide) (by decide)) |> fun h => ?_
      simpa only [rd_run_seqs_append] using h
    have c3v : ∀ z, z ≠ vNR → z ≠ rdD → z ≠ rdY → z ≠ rdW → z ≠ rdT → C3.v z = B.v z := by
      intro z h1 h2 h3 h4 h5
      rw [c3]; simp only [ISt.setv_v, if_neg h5]; rw [c2v z h1 h2, c1v z h3 h4 h5]
    have c3a : ∀ t, t ∉ [aRU, aRC, aRW] → C3.a t = B.a t := by
      intro t ht; rw [c3]; simp only [ISt.setv_a]; rw [c2a t ht, c1a]
    unfold rdEmI
    rw [htake, rd_newE_snoc]
    simp only [seqs, rd_ok, rd_run, rd_ok_lt, rd_run_lt, c3t, c3ln, and_true]
    have hab : |(LN : ℤ) - 4 * d * LD * w| ≤ K := (rd_mul_bound K d LD w S LN hwS' hbig).2
    by_cases hp : (LN : ℤ) < 4 * d * LD * w
    · rw [if_pos hp, if_pos hp, if_pos (by exact_mod_cast hp)]
      set C := C3.setv rdD (LN - 4 * d * LD * w)
      obtain ⟨r1, r2, r3⟩ := rd_edgB (K := K) (N := N) p (E ++ rdNewE m T H Cp p LN LD d u (tl.take l))
        u y C hroom (by simp; omega)
        (by simp +decide [C, c3v, hNE])
        (rd_edgArr_congr (by simp only [C, ISt.setv_a]; exact c3a _ (by decide))
          (by simp only [C, ISt.setv_a]; exact c3a _ (by decide))
          (by simp only [C, ISt.setv_a]; exact c3a _ (by decide)) hEA)
        (by simp +decide [C, c3v, hu]) (by simp +decide [C, c3y])
        (by simp +decide [C, c3v, hx, hxp]) (by simp +decide [C, c3v, hBone])
      refine ⟨⟨hab, r1⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact rd_Fr_trans hFr3 (rd_Fr_trans (rd_Fr_setv (rd_Fr_refl _ _ _) _ (by decide) _)
          (rd_Fr_mono (rd_run_fr _ (by decide) _) (by decide) (by decide)))
      · rw [rd_run_v _ (by decide) _ _ (by decide)]; simp +decide [C, c3v, hx]
      · rw [rd_run_v _ (by decide) _ _ (by decide)]; simp +decide [C, c3v, hu]
      · rw [rd_run_v _ (by decide) _ _ (by decide)]; simp +decide [C, c2nr, c3]
      · rw [r2, List.append_assoc]
      · refine rd_recArr_congr ?_ ?_ ?_ c2ra <;>
          rw [rd_run_a _ (by decide) _ _ (by decide)] <;> simp [C, c3]
      · rw [← List.append_assoc]; exact r3
    · rw [if_neg hp, if_neg hp, if_neg (by exact_mod_cast hp)]
      simp only [rd_ok, rd_run, List.append_nil, ISt.setv_a]
      refine ⟨⟨hab, trivial⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact rd_Fr_trans hFr3 (rd_Fr_setv (rd_Fr_refl _ _ _) _ (by decide) _)
      · simp +decide [c3v, hx]
      · simp +decide [c3v, hu]
      · simp +decide [c2nr, c3]
      · simp +decide [c3v, hNE]
      · exact rd_recArr_congr (by simp [c3]) (by simp [c3]) (by simp [c3]) c2ra
      · exact rd_edgArr_congr (c3a _ (by decide)) (c3a _ (by decide)) (c3a _ (by decide)) hEA
  exact ⟨⟨⟨⟨ok1, okr⟩, by simp only [seqs, rd_ok]; exact ⟨hmul, trivial⟩⟩, hfin.1⟩, hfin.2⟩

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

theorem rd_emI_setv {m : ℕ} {T H Cp p : ℕ → ℕ} {LN LD d u x : ℕ} {tl : List ℕ}
    {R E : List (ℕ × ℕ)} {Be : ISt} {l : ℕ} {B : ISt}
    (h : rdEmI m T H Cp p LN LD d u x tl R E Be l B) (z : Fin NV) (hz : z ∈ rdEmV)
    (h1 : z ≠ rdX) (h2 : z ≠ rdU) (h3 : z ≠ vNR) (h4 : z ≠ vNE) (w : ℤ) :
    rdEmI m T H Cp p LN LD d u x tl R E Be l (B.setv z w) := by
  obtain ⟨hF, hx, hu, hNR, hNE, hRA, hEA⟩ := h
  refine ⟨rd_Fr_setv hF z hz w, ?_, ?_, ?_, ?_, hRA, hEA⟩ <;>
    simp only [ISt.setv_v, if_neg (Ne.symm h1), if_neg (Ne.symm h2), if_neg (Ne.symm h3),
      if_neg (Ne.symm h4)] <;> assumption

theorem rd_emit_loop {K N m : ℕ} (T H Cp p : ℕ → ℕ) (LN LD d S : ℕ) (u x : ℕ) (tl : List ℕ)
    (R E : List (ℕ × ℕ)) (Be : ISt) (hroom : Room K N) (hRl : R.length + tl.length ≤ N)
    (hEl : E.length + tl.length ≤ N) (htn : ∀ y ∈ tl, y ≤ N)
    (hbig : LN + 4 * d * LD * S ≤ K) (hSK : S + 1 ≤ K) (hwS : ∀ y, wsum m T H Cp p u y ≤ S)
    (hxp : x = p u)
    (hTch : ∀ l (hl : l < tl.length), Be.a aTch l = (tl[l] : ℤ))
    (hAcc : ∀ y ∈ tl, Be.a aAcc y = (wsum m T H Cp p u y : ℤ))
    (hTH : Be.v vTH = 4 * d * LD) (hLN : Be.v vLN = LN) (hone : Be.v vONE = 1)
    (hk : Be.v rdK = tl.length) (hx : Be.v rdX = x) (hu : Be.v rdU = u)
    (hNR : Be.v vNR = R.length) (hNE : Be.v vNE = E.length)
    (hRA : rdRecArr m T H Cp p R Be) (hEA : rdEdgArr p E Be) :
    IRuns K (hfor rdI rdCI rdK vONE rdP1emit) Be (tl.length * (257 + 7) + 10)
      (rdEmI m T H Cp p LN LD d u x tl R E Be tl.length) := by
  have hR := hroom; unfold Room at hR
  refine rd_for rdI rdCI rdK rdP1emit tl.length 257
    (rdEmI m T H Cp p LN LD d u x tl R E Be) Be (by decide) (by decide) (by decide) (by decide)
    (by decide) hk hone (by omega) ?_ ?_ (by decide) ?_
  · intro k B w h
    exact ⟨rd_emI_setv h _ (by decide) (by decide) (by decide) (by decide) (by decide) w,
      rd_emI_setv h _ (by decide) (by decide) (by decide) (by decide) (by decide) w⟩
  · refine ⟨rd_Fr_refl _ _ _, hx, hu, ?_, ?_, ?_, ?_⟩ <;>
      simpa [rdNewR, rdNewE] using (by assumption)
  · intro k hk' B hB hi hc ho
    obtain ⟨h1, h2⟩ := rd_emit_step T H Cp p LN LD d S u x tl R E Be hroom hRl hEl htn hbig hSK hwS
      hxp hTch hAcc hTH hLN hone k hk' B hB hi
    refine ⟨h1, h2, ?_, ?_, ?_⟩ <;> rw [rd_run_v _ (by decide) _ _ (by decide)] <;> assumption

theorem rd_thr_pos (LN LD d w : ℕ) (h : (LN : ℤ) < 4 * d * LD * (w : ℤ)) : 0 < w := by
  rcases Nat.eq_zero_or_pos w with e | e
  · subst e; simp at h; omega
  · exact e

theorem rd_tl_char {n m : ℕ} (T H Cp p : ℕ → ℕ) (hrep : RepMap n p) (hH : ∀ j < m, H j < n)
    (u : ℕ) (tl : List ℕ)
    (hmem : ∀ y, y ∈ tl ↔ y ≠ p u ∧ ∃ j ∈ rdL m T u, p (H j) = y) (y : ℕ) :
    (y ∈ tl ∧ 0 < wsum m T H Cp p u y) ↔ (IsRep n p y ∧ y ≠ p u ∧ 0 < wsum m T H Cp p u y) := by
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨hne, j, hj, e⟩ := (hmem y).mp h1
    have hjm : j < m := by simpa [rdL] using (List.mem_filter.mp hj).1
    have := hrep (H j) (hH j hjm)
    exact ⟨⟨e ▸ this.1, by rw [← e]; exact this.2⟩, hne, h2⟩
  · rintro ⟨_, h2, h3⟩
    refine ⟨(hmem y).mpr ⟨h2, ?_⟩, h3⟩
    rw [rd_wsum_eq] at h3
    exact rd_ws_pos H Cp p _ y h3

theorem rd_mem_newR (m : ℕ) (T H Cp p : ℕ → ℕ) (u : ℕ) (L : List ℕ) (u0 y : ℕ) :
    (u0, y) ∈ rdNewR m T H Cp p u L ↔ u0 = u ∧ y ∈ L ∧ 0 < wsum m T H Cp p u y := by
  unfold rdNewR; simp only [List.mem_map, List.mem_filter, Prod.mk.injEq, decide_eq_true_eq]
  constructor
  · rintro ⟨y', ⟨h1, h2⟩, rfl, rfl⟩; exact ⟨rfl, h1, h2⟩
  · rintro ⟨rfl, h1, h2⟩; exact ⟨y, ⟨h1, h2⟩, rfl, rfl⟩

theorem rd_mem_newE (m : ℕ) (T H Cp p : ℕ → ℕ) (LN LD d : ℕ) (u : ℕ) (L : List ℕ) (u0 y : ℕ) :
    (u0, y) ∈ rdNewE m T H Cp p LN LD d u L ↔ u0 = u ∧ y ∈ L ∧
      thrOf LN LD d (wsum m T H Cp p u y) := by
  unfold rdNewE thrOf; simp only [List.mem_map, List.mem_filter, Prod.mk.injEq, decide_eq_true_eq]
  constructor
  · rintro ⟨y', ⟨h1, h2⟩, rfl, rfl⟩; exact ⟨rfl, h1, h2⟩
  · rintro ⟨rfl, h1, h2⟩; exact ⟨y, ⟨h1, h2⟩, rfl, rfl⟩

theorem rd_newR_nodup (m : ℕ) (T H Cp p : ℕ → ℕ) (u : ℕ) (L : List ℕ) (h : L.Nodup) :
    (rdNewR m T H Cp p u L).Nodup := by
  unfold rdNewR
  exact (h.filter _).map (fun a b e => by simpa using e)

theorem rd_R_step {n m : ℕ} (T H Cp p : ℕ → ℕ) (hrep : RepMap n p) (hH : ∀ j < m, H j < n)
    (u : ℕ) (tl : List ℕ) (R : List (ℕ × ℕ))
    (hmem : ∀ y, y ∈ tl ↔ y ≠ p u ∧ ∃ j ∈ rdL m T u, p (H j) = y) (hnd : tl.Nodup)
    (hR : ∀ u0 y, (u0, y) ∈ R ↔ u0 < u ∧ IsRep n p y ∧ y ≠ p u0 ∧ 0 < wsum m T H Cp p u0 y)
    (hRn : R.Nodup) :
    (R ++ rdNewR m T H Cp p u tl).Nodup ∧
    ∀ u0 y, (u0, y) ∈ R ++ rdNewR m T H Cp p u tl ↔
      u0 < u + 1 ∧ IsRep n p y ∧ y ≠ p u0 ∧ 0 < wsum m T H Cp p u0 y := by
  refine ⟨List.nodup_append.mpr ⟨hRn, rd_newR_nodup m T H Cp p u tl hnd, ?_⟩, fun u0 y => ?_⟩
  · rintro ⟨a, b⟩ h1 ⟨c, e⟩ h2 hab
    simp only [Prod.mk.injEq] at hab
    obtain ⟨rfl, rfl⟩ := hab
    have := ((hR a b).mp h1).1
    have := ((rd_mem_newR m T H Cp p u tl a b).mp h2).1
    omega
  · rw [List.mem_append, hR, rd_mem_newR]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨rfl, h2⟩)
      · exact ⟨by omega, h2⟩
      · exact ⟨by omega, (rd_tl_char T H Cp p hrep hH u0 tl hmem y).mp h2⟩
    · rintro ⟨h1, h2⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp h1 with h1 | rfl
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨rfl, (rd_tl_char T H Cp p hrep hH u0 tl hmem y).mpr h2⟩

theorem rd_E_step {n m : ℕ} (T H Cp p : ℕ → ℕ) (LN LD d : ℕ) (hrep : RepMap n p)
    (hH : ∀ j < m, H j < n) (u : ℕ) (tl : List ℕ) (E : List (ℕ × ℕ))
    (hmem : ∀ y, y ∈ tl ↔ y ≠ p u ∧ ∃ j ∈ rdL m T u, p (H j) = y)
    (hE : ∀ u0 y, (u0, y) ∈ E ↔ u0 < u ∧ IsRep n p y ∧ y ≠ p u0 ∧
      thrOf LN LD d (wsum m T H Cp p u0 y)) :
    ∀ u0 y, (u0, y) ∈ E ++ rdNewE m T H Cp p LN LD d u tl ↔
      u0 < u + 1 ∧ IsRep n p y ∧ y ≠ p u0 ∧ thrOf LN LD d (wsum m T H Cp p u0 y) := by
  intro u0 y
  rw [List.mem_append, hE, rd_mem_newE]
  have key : (y ∈ tl ∧ thrOf LN LD d (wsum m T H Cp p u y)) ↔
      (IsRep n p y ∧ y ≠ p u ∧ thrOf LN LD d (wsum m T H Cp p u y)) := by
    have hc := rd_tl_char T H Cp p hrep hH u tl hmem y
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨a, b, _⟩ := hc.mp ⟨h1, rd_thr_pos LN LD d _ h2⟩
      exact ⟨a, b, h2⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨(hc.mpr ⟨h1, h2, rd_thr_pos LN LD d _ h3⟩).1, h3⟩
  constructor
  · rintro (⟨h1, h2⟩ | ⟨rfl, h2⟩)
    · exact ⟨by omega, h2⟩
    · exact ⟨by omega, key.mp h2⟩
  · rintro ⟨h1, h2⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp h1 with h1 | rfl
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨rfl, key.mpr h2⟩

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

def rdR1arrs : List (Fin NA) := [aX1, aTch, aAcc, aRU, aRC, aRW, aEF, aET, aEW]

structure RdR1Ctx (K n m d LN LD : ℕ) (T H Cp p : ℕ → ℕ) (A1 : ISt) : Prop where
  vn : A1.v vN = n
  vone : A1.v vONE = 1
  vth : A1.v vTH = 4 * d * LD
  vln : A1.v vLN = LN
  arcs : ∀ j < m, A1.a aH j = H j ∧ A1.a aC j = Cp j ∧ T j < n ∧ H j < n
  os : ∀ c ≤ n, A1.a aOS c = ((rdCnt m T c : ℕ) : ℤ)
  oa : ∀ c < n, (List.range' (A1.a aOS c).toNat ((A1.a aOS (c + 1)).toNat - (A1.a aOS c).toNat)).map
      (fun j => (A1.a aOA j).toNat) = rdL m T c
  part : ∀ v < n, A1.a aPart v = p v
  rep : RepMap n p
  room : Room K (8 * (n + m) + 16)
  big : LN + 4 * d * LD * (∑ j ∈ Finset.range m, Cp j) + ((∑ j ∈ Finset.range m, Cp j) + 1) ≤ K

def rdOutI (n m : ℕ) (T H Cp p : ℕ → ℕ) (LN LD d : ℕ) (A1 : ISt) (u' : ℕ) (B : ISt) : Prop :=
  Fr rdVars rdR1arrs A1 B ∧
  ∃ R E : List (ℕ × ℕ), B.v vNR = R.length ∧ B.v vNE = E.length ∧ rdRecArr m T H Cp p R B ∧
    rdEdgArr p E B ∧ R.Nodup ∧ R.length ≤ rdCnt m T u' ∧ E.length ≤ rdCnt m T u' ∧
    (∀ u y, (u, y) ∈ R ↔ u < u' ∧ IsRep n p y ∧ y ≠ p u ∧ 0 < wsum m T H Cp p u y) ∧
    (∀ u y, (u, y) ∈ E ↔ u < u' ∧ IsRep n p y ∧ y ≠ p u ∧ thrOf LN LD d (wsum m T H Cp p u y)) ∧
    ∀ y < n, 0 ≤ B.a aX1 y ∧ B.a aX1 y ≤ u'

theorem rd_outer_step {K n m d LN LD : ℕ} {T H Cp p : ℕ → ℕ} {A1 : ISt}
    (cx : RdR1Ctx K n m d LN LD T H Cp p A1) (u : ℕ) (hun : u < n) (B : ISt)
    (hI : rdOutI n m T H Cp p LN LD d A1 u B) (hBu : B.v rdU = u) (hBc : B.v rdCU = (u : ℤ) - n) :
    IRuns K rdP1body B (114 + 607 * (rdL m T u).length)
      (fun B' => rdOutI n m T H Cp p LN LD d A1 (u + 1) B' ∧ B'.v rdU = u ∧
        B'.v rdCU = (u : ℤ) - n ∧ B'.v vONE = 1) := by
  obtain ⟨hF, R, E, hNR, hNE, hRA, hEA, hRn, hRl, hEl, hRm, hEm, hst⟩ := hI
  have hR := cx.room; unfold Room at hR
  set S := ∑ j ∈ Finset.range m, Cp j with hSdef
  have hbig : LN + 4 * d * LD * S + (S + 1) ≤ K := cx.big
  have hcm := rd_cnt_le m T (u + 1)
  have hcs := rd_cnt_succ m T u
  obtain ⟨o1, o2, o3⟩ := rd_csr_read (A := A1) (n := n) (m := m) (T := T) cx.os cx.oa u hun
  set Lu := rdL m T u with hLu
  have hBa : ∀ t, t ∉ rdR1arrs → B.a t = A1.a t := hF.2.1
  have hBv : ∀ z, z ∉ rdVars → B.v z = A1.v z := hF.1
  have hBone : B.v vONE = 1 := by rw [hBv _ (by decide)]; exact cx.vone
  have hpu : p u < n := (cx.rep u hun).1

  have okh : rd_ok K rdP1head B := by
    simp only [rdP1head, seqs, rd_ok, rd_run]
    simp +decide [hBu, hBone, hBa _ (by decide : aOS ∉ rdR1arrs), o1, o2]
    refine ⟨rd_win_nat cx.room (by omega), rd_abs_le (by omega) (by omega),
      rd_win_nat cx.room (by omega), by exact_mod_cast rd_win_nat cx.room (i := u + 1) (by omega),
      by omega⟩
  set Bu := rd_run rdP1head B with hBudef
  have hBu_a : Bu.a = B.a := by simp only [hBudef, rdP1head, seqs, rd_run]; simp
  have hBu_v : ∀ z, z ∉ [rdX, rdU1, rdS, rdT, rdLen, rdK] → Bu.v z = B.v z := by
    intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hz
    simp only [hBudef, rdP1head, seqs, rd_run]; simp [hz]
  have hux : Bu.v rdX = p u := by
    simp only [hBudef, rdP1head, seqs, rd_run]
    simp +decide [hBu, hBa _ (by decide : aPart ∉ rdR1arrs), cx.part u hun]
  have hus : Bu.v rdS = rdCnt m T u := by
    simp only [hBudef, rdP1head, seqs, rd_run]
    simp +decide [hBu, hBa _ (by decide : aOS ∉ rdR1arrs), o1]
  have huu1 : Bu.v rdU1 = (u : ℤ) + 1 := by
    simp only [hBudef, rdP1head, seqs, rd_run]; simp +decide [hBu, hBone]
  have hulen : Bu.v rdLen = Lu.length := by
    simp only [hBudef, rdP1head, seqs, rd_run]
    simp +decide [hBu, hBone, hBa _ (by decide : aOS ∉ rdR1arrs), o1]
    rw [o2]; ring
  have huk : Bu.v rdK = 0 := by simp only [hBudef, rdP1head, seqs, rd_run]; simp +decide
  have huU : Bu.v rdU = u := by rw [hBu_v _ (by decide)]; exact hBu
  have hBuA : ∀ t, t ∉ rdR1arrs → Bu.a t = A1.a t := by intro t ht; rw [hBu_a]; exact hBa t ht
  have hBuV : ∀ z, z ∉ rdVars → Bu.v z = A1.v z := by
    intro z hz; rw [hBu_v z (by revert hz; decide +revert)]; exact hBv z hz

  have hLum : ∀ j ∈ Lu, j < m := by
    intro j hj; simpa [hLu, rdL] using (List.mem_filter.mp hj).1
  have hwS : ∀ y, rdWs H Cp p Lu y ≤ S := fun y => by
    rw [hLu, ← rd_wsum_eq]; exact rd_wsum_le m T H Cp p u y
  have hlen' : rdCnt m T u + Lu.length ≤ m := by have := hcs; have := hcm; omega
  unfold rdP1body
  refine (IRuns.seqs_cons (c1 := 94)
    (c2 := (Lu.length * (336 + 7) + 10) + ((Lu.length * (257 + 7) + 10) + 0)) (P1 := (· = Bu))
    (rd_runs_of_run okh (by decide) rfl) ?_).mono (by omega) (fun _ h => h)
  intro B1 e1; subst B1
  have hin := rd_inner_loop (K := K) (n := n) (m := m) H Cp p Lu u (p u) (rdCnt m T u) S Bu cx.room
      (by omega)
      (fun i hi => by rw [hBuA _ (by decide)]; rw [o3 i hi]; simp [hi])
      (fun j hj => by
        rw [hBuA _ (by decide), hBuA _ (by decide)]
        exact ⟨(cx.arcs j hj).1, (cx.arcs j hj).2.1, (cx.arcs j hj).2.2.2⟩)
      (fun v hv => by rw [hBuA _ (by decide)]; exact cx.part v hv)
      (by rw [hBuV _ (by decide)]; exact cx.vone) hLum cx.rep hun hpu hlen' hwS hux hus huU huu1
      hulen huk (fun y hy => by rw [hBu_a]; exact hst y hy)
  refine IRuns.seqs_cons (c1 := Lu.length * (336 + 7) + 10) (c2 := Lu.length * (257 + 7) + 10 + 0)
    hin ?_
  intro Be hBe
  obtain ⟨hF2, hx2, hs2, hu2, hu12, hlen2, tl, hk2, hnd, htl, hmem, htc, hst2, hac⟩ := hBe
  rw [List.take_length] at hmem hac
  have hBeA : ∀ t, t ∉ rdR1arrs → Be.a t = A1.a t := by
    intro t ht; rw [hF2.2.1 t (by revert ht; decide +revert)]; exact hBuA t ht
  have hBeV : ∀ z, z ∉ rdVars → Be.v z = A1.v z := by
    intro z hz; rw [hF2.1 z (by revert hz; decide +revert)]; exact hBuV z hz
  have hBeV2 : ∀ z, z ∉ rdInV → z ∉ [rdX, rdU1, rdS, rdT, rdLen, rdK] → Be.v z = B.v z := by
    intro z h1 h2; rw [hF2.1 z h1, hBu_v z h2]
  have htn : ∀ y ∈ tl, y < n := by
    intro y hy
    obtain ⟨_, j, hj, e⟩ := (hmem y).mp hy
    rw [← e]; exact (cx.rep _ (cx.arcs j (hLum j hj)).2.2.2).1
  have hwsS : ∀ y, wsum m T H Cp p u y ≤ S := fun y => rd_wsum_le m T H Cp p u y
  have hem := (rd_emit_loop (K := K) (N := 8 * (n + m) + 16) T H Cp p LN LD d S u (p u) tl R E Be cx.room
      (by omega) (by omega) (fun y hy => by have := htn y hy; omega) (by omega) (by omega) hwsS rfl
      htc (fun y hy => by rw [hac y hy, hLu, ← rd_wsum_eq])
      (by rw [hBeV _ (by decide)]; exact cx.vth) (by rw [hBeV _ (by decide)]; exact cx.vln)
      (by rw [hBeV _ (by decide)]; exact cx.vone) hk2 hx2 hu2
      (by rw [hBeV2 _ (by decide) (by decide)]; exact hNR)
      (by rw [hBeV2 _ (by decide) (by decide)]; exact hNE)
      (rd_recArr_congr (by rw [hF2.2.1 aRU (by decide), hBu_a])
        (by rw [hF2.2.1 aRC (by decide), hBu_a]) (by rw [hF2.2.1 aRW (by decide), hBu_a]) hRA)
      (rd_edgArr_congr (by rw [hF2.2.1 aEF (by decide), hBu_a])
        (by rw [hF2.2.1 aET (by decide), hBu_a]) (by rw [hF2.2.1 aEW (by decide), hBu_a]) hEA))
  have hcost : tl.length * (257 + 7) + 10 ≤ Lu.length * (257 + 7) + 10 :=
    Nat.add_le_add_right (Nat.mul_le_mul_right _ htl) 10
  refine IRuns.seqs_cons (c2 := 0) (hem.mono hcost (fun _ h => h)) ?_
  intro B' hB'
  refine (IRuns.seqs_nil _).mono (le_refl _) (fun B'' e => e ▸ ?_)
  obtain ⟨hF3, hx3, hu3, hNR3, hNE3, hRA3, hEA3⟩ := hB'
  rw [List.take_length] at hNR3 hNE3 hRA3 hEA3
  obtain ⟨hRn', hRm'⟩ := rd_R_step T H Cp p cx.rep (fun j hj => (cx.arcs j hj).2.2.2) u tl R hmem hnd
    hRm hRn
  have hEm' := rd_E_step T H Cp p LN LD d cx.rep (fun j hj => (cx.arcs j hj).2.2.2) u tl E hmem hEm
  have hv3 : ∀ z, z ∉ rdEmV → z ∉ rdInV → z ∉ [rdX, rdU1, rdS, rdT, rdLen, rdK] →
      B'.v z = B.v z := by
    intro z h1 h2 h3; rw [hF3.1 z h1, hF2.1 z h2, hBu_v z h3]
  have e1 : B'.v rdU = u := by rw [hv3 _ (by decide) (by decide) (by decide)]; exact hBu
  have e2 : B'.v rdCU = (u : ℤ) - n := by
    rw [hv3 _ (by decide) (by decide) (by decide)]; exact hBc
  have e3 : B'.v vONE = 1 := by rw [hv3 _ (by decide) (by decide) (by decide)]; exact hBone
  refine ⟨⟨?_, R ++ rdNewR m T H Cp p u tl, E ++ rdNewE m T H Cp p LN LD d u tl, hNR3, hNE3, hRA3,
    hEA3, hRn', ?_, ?_, hRm', hEm', fun y hy => ?_⟩, e1, e2, e3⟩
  · exact rd_Fr_trans hF (rd_Fr_trans (rd_Fr_mono (rd_run_fr _ (by decide) B) (by decide)
      (by decide)) (rd_Fr_trans (rd_Fr_mono hF2 (by decide) (by decide))
      (rd_Fr_mono hF3 (by decide) (by decide))))
  · have := rd_newR_len m T H Cp p u tl; simp only [List.length_append]; omega
  · have := rd_newE_len m T H Cp p LN LD d u tl; simp only [List.length_append]; omega
  · rw [hF3.2.1 aX1 (by decide)]
    obtain ⟨a, b, _⟩ := hst2 y hy
    exact ⟨a, by push_cast; exact b⟩

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

theorem rd_outI_setv {n m : ℕ} {T H Cp p : ℕ → ℕ} {LN LD d : ℕ} {A1 : ISt} {u : ℕ} {B : ISt}
    (h : rdOutI n m T H Cp p LN LD d A1 u B) (z : Fin NV) (hz : z ∈ rdVars) (h1 : z ≠ vNR)
    (h2 : z ≠ vNE) (w : ℤ) : rdOutI n m T H Cp p LN LD d A1 u (B.setv z w) := by
  obtain ⟨hF, R, E, hNR, hNE, rest⟩ := h
  refine ⟨rd_Fr_setv hF z hz w, R, E, ?_, ?_, rest⟩ <;>
    simp only [ISt.setv_v, if_neg (Ne.symm h1), if_neg (Ne.symm h2)] <;> assumption

theorem rd_p1 {K n m d LN LD : ℕ} {T H Cp p : ℕ → ℕ} {A1 : ISt}
    (cx : RdR1Ctx K n m d LN LD T H Cp p A1) (hTn : ∀ j < m, T j < n)
    (hst : ∀ y < n, A1.a aX1 y = 0) :
    IRuns K rdP1 A1 (121 * n + 607 * m + 20) (rdOutI n m T H Cp p LN LD d A1 n) := by
  have hR := cx.room; unfold Room at hR
  let A2 := (A1.setv vNR 0).setv vNE 0
  have hA2 : rdOutI n m T H Cp p LN LD d A1 0 A2 := by
    refine ⟨rd_Fr_setv (rd_Fr_setv (rd_Fr_refl _ _ _) _ (by decide) _) _ (by decide) _, [], [],
      by simp +decide [A2], by simp +decide [A2], fun i hi => absurd hi (by simp),
      fun i hi => absurd hi (by simp), List.nodup_nil, by simp, by simp, fun u y => ?_,
      fun u y => ?_, fun y hy => ?_⟩
    · simp
    · simp
    · simp [A2, hst y hy]
  have hloop := ifor_runs (K := K) rdU rdCU vN vONE (by decide) (by decide) (by decide) rdP1body n
    (fun u => 114 + 607 * (rdL m T u).length) (rdOutI n m T H Cp p LN LD d A1) A2
    (by simp +decide [A2, cx.vn]) (by simp +decide [A2, cx.vone]) (by decide) (by decide)
    (by omega)
    (fun k B w h => ⟨rd_outI_setv h _ (by decide) (by decide) (by decide) w,
      rd_outI_setv h _ (by decide) (by decide) (by decide) w⟩) hA2
    (fun k hk B hB hi hc _ => rd_outer_step cx k hk B hB hi hc)
  have hsum : (∑ k ∈ Finset.range n, (114 + 607 * (rdL m T k).length + 7)) + 10 ≤
      121 * n + 607 * m + 16 := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, rd_sum_len,
      rd_cnt_all m n T hTn]
    simp; omega
  unfold rdP1
  refine IRuns.seqs_cons (c1 := 2) (c2 := 2 + ((121 * n + 607 * m + 16) + 0))
    (P1 := (· = A1.setv vNR 0)) ((IRuns.setc vNR 0 A1 (by simp)).mono (by rw [cC_0]) (fun _ h => h))
    ?_ |>.mono (by omega) (fun _ h => h)
  intro B e; subst e
  refine IRuns.seqs_cons (c1 := 2) (P1 := (· = A2))
    ((IRuns.setc vNE 0 _ (by simp)).mono (by rw [cC_0]) (fun _ h => h)) ?_
  intro B e; subst e
  exact IRuns.seqs_cons (c2 := 0) (hloop.mono hsum (fun _ h => h))
    (fun B hB => (IRuns.seqs_nil _).mono (le_refl _) (fun _ e => e ▸ hB))

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

theorem rd_clear {K n m : ℕ} (t : Fin NA) (A : ISt) (hroom : Room K (8 * (n + m) + 16))
    (hn : A.v vN = n) (hone : A.v vONE = 1) :
    IRuns K (hfor rdU rdCU vN vONE (seqs [.setc rdT 0, .aset t rdU rdT])) A (n * 39 + 10)
      (fun B => Fr rdVars [t] A B ∧ ∀ c < n, B.a t c = 0) := by
  have hK : n + 1 ≤ K := by unfold Room at hroom; omega
  refine rd_for rdU rdCU vN (seqs [.setc rdT 0, .aset t rdU rdT]) n 32
    (fun k B => Fr rdVars [t] A B ∧ ∀ c < k, B.a t c = 0) A
    (by decide) (by decide) (by decide) (by decide) (by decide) hn hone hK ?_ ?_ ?_ ?_
  · intro k B w ⟨h1, h2⟩
    exact ⟨⟨rd_Fr_setv h1 _ (by decide) w, h2⟩, ⟨rd_Fr_setv h1 _ (by decide) w, h2⟩⟩
  · exact ⟨rd_Fr_refl _ _ _, fun c hc => absurd hc (Nat.not_lt_zero _)⟩
  · simp only [seqs, rd_cmax, cC_0]; omega
  · intro k hk B ⟨hF, hI⟩ hi hc ho
    have hw : IWin K (k : ℤ) := rd_win_nat hroom (by omega)
    have he : rd_noE (seqs [.setc rdT 0, .aset t rdU rdT]) = true := rfl
    have hwv : rd_wv (seqs [.setc rdT 0, .aset t rdU rdT]) = [rdT] := rfl
    refine ⟨?_, ⟨rd_fr_step _ hF he (by rw [hwv]; decide) (by simp [rd_wa, seqs]), fun c hc' => ?_⟩,
      by rw [rd_run_v _ he _ _ (by rw [hwv]; decide), hi],
      by rw [rd_run_v _ he _ _ (by rw [hwv]; decide), hc],
      by rw [rd_run_v _ he _ _ (by rw [hwv]; decide), ho]⟩
    · simp only [seqs, rd_ok, rd_run]; simp +decide [hi, hw]
    · simp only [seqs, rd_run]; simp +decide [hi]
      intro h'; exact hI c (by omega)

def rdSeen (p cf : ℕ → ℕ) (k c : ℕ) : Finset ℕ :=
  (Finset.range k).filter (fun y => p y = y ∧ cf y = c)

theorem rd_seen_succ (p cf : ℕ → ℕ) (k c : ℕ) :
    rdSeen p cf (k + 1) c =
      if p k = k ∧ cf k = c then insert k (rdSeen p cf k c) else rdSeen p cf k c := by
  unfold rdSeen
  rw [Finset.range_add_one, Finset.filter_insert]

theorem rd_not_mem_seen (p cf : ℕ → ℕ) (k c : ℕ) : k ∉ rdSeen p cf k c := by
  simp [rdSeen]

def rdBest (cd : ℕ → ℕ) (s : Finset ℕ) (h : ℕ) : Prop :=
  h ∈ s ∧ ∀ y ∈ s, cd y < cd h ∨ (cd y = cd h ∧ h ≤ y)

def rdInv4 (n : ℕ) (p cf cd : ℕ → ℕ) (B0 : ISt) (k : ℕ) (B : ISt) : Prop :=
  Fr rdVars [aCol, aX2, aStk, aPtr] B0 B ∧ ∀ c < n,
    (B.a aCol c = if (rdSeen p cf k c).Nonempty then 1 else 0) ∧
    ((rdSeen p cf k c).Nonempty → (∃ h : ℕ, B.a aX2 c = h ∧ rdBest cd (rdSeen p cf k c) h) ∧
      B.a aStk c = (rdSeen p cf k c).card ∧ B.a aPtr c = ∑ y ∈ rdSeen p cf k c, cd y)

def rdP4body : HS := seqs [.aget rdT aPart rdU, rdNe rdT rdU rdD .skip rdP4node]

theorem rd_best_insert_lt (cd : ℕ → ℕ) (s : Finset ℕ) (h k : ℕ) (hb : rdBest cd s h)
    (hlt : cd h < cd k) : rdBest cd (insert k s) k := by
  refine ⟨Finset.mem_insert_self _ _, fun y hy => ?_⟩
  rcases Finset.mem_insert.mp hy with rfl | hy
  · exact Or.inr ⟨rfl, le_rfl⟩
  · rcases hb.2 y hy with h1 | ⟨h1, _⟩ <;> exact Or.inl (by omega)

theorem rd_best_insert_ge (cd : ℕ → ℕ) (s : Finset ℕ) (h k : ℕ) (hb : rdBest cd s h)
    (hlt : ¬ cd h < cd k) (hhk : h ≤ k) : rdBest cd (insert k s) h := by
  refine ⟨Finset.mem_insert_of_mem hb.1, fun y hy => ?_⟩
  rcases Finset.mem_insert.mp hy with rfl | hy
  · rcases Nat.lt_or_ge (cd y) (cd h) with h1 | h1
    · exact Or.inl h1
    · exact Or.inr ⟨by omega, hhk⟩
  · exact hb.2 y hy

theorem rd_p4_step {K n m : ℕ} (p cf cd : ℕ → ℕ) (B0 : ISt) (hroom : Room K (8 * (n + m) + 16))
    (hP : ∀ v < n, B0.a aPart v = p v) (hpn : ∀ v < n, p v < n) (hone : B0.v vONE = 1)
    (hC : ∀ v < n, p v = v → B0.a aComp v = cf v ∧ cf v < n ∧ B0.a aCard v = cd v)
    (hsum : ∀ k ≤ n, ∀ c, ∑ y ∈ rdSeen p cf k c, cd y ≤ n)
    (k : ℕ) (hk : k < n) (B : ISt) (hI : rdInv4 n p cf cd B0 k B) (hBk : B.v rdU = k) :
    rd_ok K rdP4body B ∧ rdInv4 n p cf cd B0 (k + 1) (rd_run rdP4body B) := by
  obtain ⟨hF, hI⟩ := hI
  have hBone : B.v vONE = 1 := by rw [hF.1 vONE (by decide)]; exact hone
  have hR := hroom; unfold Room at hR
  have hBP : B.a aPart k = p k := by rw [hF.2.1 aPart (by decide)]; exact hP k hk
  have wk : IWin K (k : ℤ) := rd_win_nat hroom (by omega)
  have hFr : Fr rdVars [aCol, aX2, aStk, aPtr] B0 (rd_run rdP4body B) :=
    rd_fr_step _ hF (by decide) (by decide) (by decide)
  by_cases hpk : p k = k
  swap
  ·
    have hpk' : (p k : ℤ) ≠ k := by exact_mod_cast hpk
    have hA : ∀ t c', (rd_run rdP4body B).a t c' = B.a t c' := by
      intro t c'
      simp only [rdP4body, seqs, rd_run, rd_run_ne rdT rdU rdD (by decide) (by decide)]
      simp +decide [hBk, hBP, hpk']
    refine ⟨?_, hFr, fun c' hc' => ?_⟩
    · simp only [rdP4body, seqs, rd_ok, rd_run, rd_ok_ne K rdT rdU rdD (by decide) (by decide),
        rd_run_ne rdT rdU rdD (by decide) (by decide)]
      simp +decide [hBk, hBP, hpk', wk]
      have := hpn k hk
      rw [abs_le]; constructor <;> omega
    · have hs : rdSeen p cf (k + 1) c' = rdSeen p cf k c' := by
        rw [rd_seen_succ, if_neg (fun h => hpk h.1)]
      rw [hs, hA, hA, hA, hA]; exact hI c' hc'

  obtain ⟨hcomp, hcn, hcard⟩ := hC k hk hpk
  have hBcomp : B.a aComp k = cf k := by rw [hF.2.1 aComp (by decide)]; exact hcomp
  have hBcard : ∀ v < n, p v = v → B.a aCard v = cd v := fun v hv hpv => by
    rw [hF.2.1 aCard (by decide)]; exact (hC v hv hpv).2.2
  have hcardk := hBcard k hk hpk
  set c := cf k with hcdef
  have wc : IWin K (c : ℤ) := rd_win_nat hroom (by omega)
  obtain ⟨hcol, hrest⟩ := hI c hcn
  have hsucc : rdSeen p cf (k + 1) c = insert k (rdSeen p cf k c) := by
    rw [rd_seen_succ, if_pos ⟨hpk, rfl⟩]
  have hnm := rd_not_mem_seen p cf k c
  have hsum1 := hsum (k + 1) (by omega) c
  rw [hsucc, Finset.sum_insert hnm] at hsum1
  have hother : ∀ c', c' ≠ c → rdSeen p cf (k + 1) c' = rdSeen p cf k c' := by
    intro c' h; rw [rd_seen_succ, if_neg (fun e => h (e.2.symm))]
  have hcardlt : (rdSeen p cf k c).card ≤ k := by
    have h1 : rdSeen p cf k c ⊆ Finset.range k := Finset.filter_subset _ _
    have := Finset.card_le_card h1; simpa using this
  have hpk' : (p k : ℤ) = k := by exact_mod_cast hpk
  have hcd : cd k ≤ n := by omega
  by_cases hne : (rdSeen p cf k c).Nonempty
  · obtain ⟨⟨h, hh, hbest⟩, hstk, hptr⟩ := hrest hne
    have hhs := hbest.1
    have hhk : h < k := by have := (Finset.mem_filter.mp hhs).1; simpa using this
    have hph : p h = h := (Finset.mem_filter.mp hhs).2.1
    have wh : IWin K (h : ℤ) := rd_win_nat hroom (by omega)
    have hcol1 : B.a aCol c = 1 := by rw [hcol, if_pos hne]
    have hcardh := hBcard h (by omega) hph
    have hcdh : cd h ≤ n := by
      have := Finset.single_le_sum (f := cd) (fun _ _ => Nat.zero_le _) hhs; omega
    have hsumZ : (∑ x ∈ rdSeen p cf k c, (cd x : ℤ)) + (cd k : ℤ) ≤ (n : ℤ) := by
      rw [← Nat.cast_sum]; exact_mod_cast (by omega : (∑ x ∈ rdSeen p cf k c, cd x) + cd k ≤ n)
    have hsum0 : 0 ≤ (∑ x ∈ rdSeen p cf k c, (cd x : ℤ)) :=
      Finset.sum_nonneg (fun _ _ => by positivity)
    have hok : rd_ok K rdP4body B := by
      simp only [rdP4body, rdP4node, seqs, rd_ok, rd_run, rd_ok_ne K rdT rdU rdD (by decide) (by decide),
        rd_run_ne rdT rdU rdD (by decide) (by decide), rd_ok_lt, rd_run_lt]
      by_cases hl : cd h < cd k
      · simp +decide [hBk, hBP, hpk, hBcomp, hcol1, hh, hcardh, hcardk, hstk, hptr, wk, wc, wh, hl,
          hBone]
        refine ⟨?_, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> omega
      · simp +decide [hBk, hBP, hpk, hBcomp, hcol1, hh, hcardh, hcardk, hstk, hptr, wk, wc, wh, hl,
          hBone]
        refine ⟨?_, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> omega
    by_cases hl : cd h < cd k
    · have hA : ∀ c', (rd_run rdP4body B).a aCol c' = B.a aCol c' ∧
          (rd_run rdP4body B).a aX2 c' = (if c' = c then (k : ℤ) else B.a aX2 c') ∧
          (rd_run rdP4body B).a aStk c' =
            (if c' = c then ((rdSeen p cf k c).card : ℤ) + 1 else B.a aStk c') ∧
          (rd_run rdP4body B).a aPtr c' =
            (if c' = c then ((∑ y ∈ rdSeen p cf k c, cd y : ℕ) : ℤ) + cd k else B.a aPtr c') := by
        intro c'
        simp only [rdP4body, rdP4node, seqs, rd_run, rd_run_ne rdT rdU rdD (by decide) (by decide),
          rd_run_lt]
        simp +decide [hBk, hBP, hpk, hBcomp, hcol1, hh, hcardh, hcardk, hstk, hptr, hl, hBone]
        all_goals (by_cases e : c' = c <;> simp [e])
      refine ⟨hok, hFr, fun c' hc' => ?_⟩
      obtain ⟨a1, a2, a3, a4⟩ := hA c'
      by_cases e : c' = c
      · subst e
        rw [a1, a2, a3, a4, hsucc, hcol, if_pos hne, if_pos (Finset.insert_nonempty _ _), if_pos rfl,
          if_pos rfl, if_pos rfl, Finset.card_insert_of_notMem hnm, Finset.sum_insert hnm]
        refine ⟨rfl, fun _ => ⟨⟨k, rfl, rd_best_insert_lt cd _ h k hbest hl⟩, by push_cast; ring,
          by push_cast; ring⟩⟩
      · rw [a1, a2, a3, a4, if_neg e, if_neg e, if_neg e, hother c' e]; exact hI c' hc'
    · have hA : ∀ c', (rd_run rdP4body B).a aCol c' = B.a aCol c' ∧
          (rd_run rdP4body B).a aX2 c' = B.a aX2 c' ∧
          (rd_run rdP4body B).a aStk c' =
            (if c' = c then ((rdSeen p cf k c).card : ℤ) + 1 else B.a aStk c') ∧
          (rd_run rdP4body B).a aPtr c' =
            (if c' = c then ((∑ y ∈ rdSeen p cf k c, cd y : ℕ) : ℤ) + cd k else B.a aPtr c') := by
        intro c'
        simp only [rdP4body, rdP4node, seqs, rd_run, rd_run_ne rdT rdU rdD (by decide) (by decide),
          rd_run_lt]
        simp +decide [hBk, hBP, hpk, hBcomp, hcol1, hh, hcardh, hcardk, hstk, hptr, hl, hBone]
        all_goals (by_cases e : c' = c <;> simp [e])
      refine ⟨hok, hFr, fun c' hc' => ?_⟩
      obtain ⟨a1, a2, a3, a4⟩ := hA c'
      by_cases e : c' = c
      · subst e
        rw [a1, a2, a3, a4, hsucc, hcol, if_pos hne, if_pos (Finset.insert_nonempty _ _), if_pos rfl,
          if_pos rfl, Finset.card_insert_of_notMem hnm, Finset.sum_insert hnm]
        refine ⟨rfl, fun _ => ⟨⟨h, hh, rd_best_insert_ge cd _ h k hbest hl hhk.le⟩, by push_cast; ring,
          by push_cast; ring⟩⟩
      · rw [a1, a2, a3, a4, if_neg e, if_neg e, hother c' e]; exact hI c' hc'
  · have hemp : rdSeen p cf k c = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have hcol0 : B.a aCol c = 0 := by rw [hcol, if_neg hne]
    have hok : rd_ok K rdP4body B := by
      simp only [rdP4body, rdP4node, seqs, rd_ok, rd_run, rd_ok_ne K rdT rdU rdD (by decide) (by decide),
        rd_run_ne rdT rdU rdD (by decide) (by decide), rd_ok_lt, rd_run_lt]
      simp +decide [hBk, hBP, hpk, hBcomp, hcol0, hcardk, wk, wc, hBone]
      refine ⟨?_, ?_⟩ <;> first | omega | (rw [abs_le]; constructor <;> omega)
    have hA : ∀ c', (rd_run rdP4body B).a aCol c' = (if c' = c then 1 else B.a aCol c') ∧
        (rd_run rdP4body B).a aX2 c' = (if c' = c then (k : ℤ) else B.a aX2 c') ∧
        (rd_run rdP4body B).a aStk c' = (if c' = c then 0 + 1 else B.a aStk c') ∧
        (rd_run rdP4body B).a aPtr c' = (if c' = c then 0 + (cd k : ℤ) else B.a aPtr c') := by
      intro c'
      simp only [rdP4body, rdP4node, seqs, rd_run, rd_run_ne rdT rdU rdD (by decide) (by decide),
        rd_run_lt]
      simp +decide [hBk, hBP, hpk, hBcomp, hcol0, hcardk, hBone]
      all_goals (by_cases e : c' = c <;> simp [e])
    refine ⟨hok, hFr, fun c' hc' => ?_⟩
    obtain ⟨a1, a2, a3, a4⟩ := hA c'
    by_cases e : c' = c
    · subst e
      rw [a1, a2, a3, a4, hsucc, hemp, if_pos rfl, if_pos rfl, if_pos rfl, if_pos rfl]
      simp only [insert_empty_eq, Finset.singleton_nonempty, if_true, Finset.card_singleton,
        Finset.sum_singleton]
      refine ⟨by simp, fun _ => ⟨⟨k, rfl, ⟨Finset.mem_singleton_self k, fun y hy => ?_⟩⟩, by simp,
        by simp⟩⟩
      rw [Finset.mem_singleton.mp hy]; exact Or.inr ⟨rfl, le_rfl⟩
    · rw [a1, a2, a3, a4, if_neg e, if_neg e, if_neg e, if_neg e, hother c' e]; exact hI c' hc'

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

theorem rd_p4b {K n m : ℕ} (p cf cd : ℕ → ℕ) (B0 : ISt) (hroom : Room K (8 * (n + m) + 16))
    (hn : B0.v vN = n) (hone : B0.v vONE = 1)
    (hP : ∀ v < n, B0.a aPart v = p v) (hpn : ∀ v < n, p v < n)
    (hC : ∀ v < n, p v = v → B0.a aComp v = cf v ∧ cf v < n ∧ B0.a aCard v = cd v)
    (hsum : ∀ k ≤ n, ∀ c, ∑ y ∈ rdSeen p cf k c, cd y ≤ n)
    (hcol : ∀ c < n, B0.a aCol c = 0) :
    IRuns K rdP4b B0 (n * (388 + 7) + 10) (rdInv4 n p cf cd B0 n) := by
  have hK : n + 1 ≤ K := by unfold Room at hroom; omega
  refine rd_for rdU rdCU vN rdP4body n 388 (rdInv4 n p cf cd B0) B0
    (by decide) (by decide) (by decide) (by decide) (by decide) hn hone hK ?_ ?_ (by decide) ?_
  · intro k B w ⟨h1, h2⟩
    exact ⟨⟨rd_Fr_setv h1 _ (by decide) w, h2⟩, ⟨rd_Fr_setv h1 _ (by decide) w, h2⟩⟩
  · refine ⟨rd_Fr_refl _ _ _, fun c hc => ?_⟩
    have : rdSeen p cf 0 c = ∅ := by simp [rdSeen]
    rw [this, hcol c hc]; simp
  · intro k hk B hB hi hc ho
    obtain ⟨h1, h2⟩ := rd_p4_step p cf cd B0 hroom hP hpn hone hC hsum k hk B hB hi
    refine ⟨h1, h2, ?_, ?_, ?_⟩ <;> rw [rd_run_v _ (by decide) _ _ (by decide)] <;> assumption

def rdG (p cf bst cnt : ℕ → ℕ) (u : ℕ) : Prop := p u = u ∧ bst (cf u) = u ∧ 2 ≤ cnt (cf u)

instance (p cf bst cnt : ℕ → ℕ) (u : ℕ) : Decidable (rdG p cf bst cnt u) := by
  unfold rdG; infer_instance

def rdQ0 (p cf bst cnt : ℕ → ℕ) (k : ℕ) : List ℕ :=
  (List.range k).filter (fun u => decide (rdG p cf bst cnt u))

theorem rd_q0_succ (p cf bst cnt : ℕ → ℕ) (k : ℕ) :
    rdQ0 p cf bst cnt (k + 1) = rdQ0 p cf bst cnt k ++
      (if rdG p cf bst cnt k then [k] else []) := by
  unfold rdQ0; rw [List.range_succ, List.filter_append]
  by_cases h : rdG p cf bst cnt k <;> simp [h]

theorem rd_q0_mem (p cf bst cnt : ℕ → ℕ) (k x : ℕ) :
    x ∈ rdQ0 p cf bst cnt k ↔ x < k ∧ rdG p cf bst cnt x := by
  simp [rdQ0]

def rdInv5b (n : ℕ) (p cf bst cnt : ℕ → ℕ) (B5 : ISt) (k : ℕ) (B : ISt) : Prop :=
  Fr rdVars [aFin, aTch] B5 B ∧ B.v rdTl = (rdQ0 p cf bst cnt k).length ∧
    (∀ i (hi : i < (rdQ0 p cf bst cnt k).length), B.a aTch i = (rdQ0 p cf bst cnt k)[i]) ∧
    ∀ x < n, B.a aFin x = if x ∈ rdQ0 p cf bst cnt k then 1 else 0

def rdP5bbody : HS := seqs [
  .aget rdT aPart rdU,
  rdNe rdT rdU rdD .skip (seqs [.aget rdY aComp rdU, .aget rdT aX2 rdY,
    rdNe rdT rdU rdD .skip (seqs [.aget rdT aStk rdY, rdLt vONE rdT rdD rdP5push .skip])])]

theorem rd_p5b_step {K n m : ℕ} (p cf bst cnt : ℕ → ℕ) (B5 : ISt)
    (hroom : Room K (8 * (n + m) + 16)) (hone : B5.v vONE = 1)
    (hP : ∀ v < n, B5.a aPart v = p v) (hpn : ∀ v < n, p v < n)
    (hC : ∀ v < n, p v = v → B5.a aComp v = cf v ∧ cf v < n ∧ B5.a aX2 (cf v) = bst (cf v) ∧
      B5.a aStk (cf v) = cnt (cf v) ∧ bst (cf v) < n ∧ cnt (cf v) ≤ n)
    (k : ℕ) (hk : k < n) (B : ISt) (hI : rdInv5b n p cf bst cnt B5 k B) (hBk : B.v rdU = k) :
    rd_ok K rdP5bbody B ∧ rdInv5b n p cf bst cnt B5 (k + 1) (rd_run rdP5bbody B) := by
  obtain ⟨hF, htl, htc, hfin⟩ := hI
  have hR := hroom; unfold Room at hR
  have hBone : B.v vONE = 1 := by rw [hF.1 vONE (by decide)]; exact hone
  have hBP : B.a aPart k = p k := by rw [hF.2.1 aPart (by decide)]; exact hP k hk
  have wk : IWin K (k : ℤ) := rd_win_nat hroom (by omega)
  have hFr : Fr rdVars [aFin, aTch] B5 (rd_run rdP5bbody B) :=
    rd_fr_step _ hF (by decide) (by decide) (by decide)
  have hpkn := hpn k hk
  have hQl : (rdQ0 p cf bst cnt k).length ≤ k := by
    unfold rdQ0; exact (List.length_filter_le _ _).trans (by simp)
  have hsucc := rd_q0_succ p cf bst cnt k

  have nopush : ¬ rdG p cf bst cnt k → (∀ t x, (rd_run rdP5bbody B).a t x = B.a t x) →
      (rd_run rdP5bbody B).v rdTl = B.v rdTl →
      rdInv5b n p cf bst cnt B5 (k + 1) (rd_run rdP5bbody B) := by
    intro hG hA hT
    rw [rdInv5b, hsucc, if_neg hG, List.append_nil]
    exact ⟨hFr, hT.trans htl, fun i hi => (hA _ _).trans (htc i hi),
      fun x hx => (hA _ _).trans (hfin x hx)⟩
  by_cases hpk : p k = k
  swap
  · have hpk' : (p k : ℤ) ≠ k := by exact_mod_cast hpk
    have hok : rd_ok K rdP5bbody B := by
      simp only [rdP5bbody, seqs, rd_ok, rd_run, rd_ok_ne K rdT rdU rdD (by decide) (by decide)]
      simp +decide [hBk, hBP, hpk', wk]
      rw [abs_le]; constructor <;> omega
    refine ⟨hok, nopush (fun h => hpk h.1) (fun t x => ?_) ?_⟩ <;>
      simp only [rdP5bbody, seqs, rd_run, rd_run_ne rdT rdU rdD (by decide) (by decide)] <;>
      simp +decide [hBk, hBP, hpk']
  obtain ⟨hcomp, hcn, hbst, hcnt, hbn, hcntn⟩ := hC k hk hpk
  have hBcomp : B.a aComp k = cf k := by rw [hF.2.1 aComp (by decide)]; exact hcomp
  have hBbst : B.a aX2 (cf k) = bst (cf k) := by rw [hF.2.1 aX2 (by decide)]; exact hbst
  have hBcnt : B.a aStk (cf k) = cnt (cf k) := by rw [hF.2.1 aStk (by decide)]; exact hcnt
  have wc : IWin K (cf k : ℤ) := rd_win_nat hroom (by omega)
  have hpk' : (p k : ℤ) = k := by exact_mod_cast hpk
  by_cases hbk : bst (cf k) = k
  swap
  · have hbk' : (bst (cf k) : ℤ) ≠ k := by exact_mod_cast hbk
    have hok : rd_ok K rdP5bbody B := by
      simp only [rdP5bbody, seqs, rd_ok, rd_run, rd_ok_ne K rdT rdU rdD (by decide) (by decide),
        rd_run_ne rdT rdU rdD (by decide) (by decide)]
      simp +decide [hBk, hBP, hpk', wk, hBcomp, wc, hBbst, hbk']
      rw [abs_le]; constructor <;> omega
    refine ⟨hok, nopush (fun h => hbk h.2.1) (fun t x => ?_) ?_⟩ <;>
      simp only [rdP5bbody, seqs, rd_run, rd_run_ne rdT rdU rdD (by decide) (by decide)] <;>
      simp +decide [hBk, hBP, hpk', hBcomp, hBbst, hbk']
  have hbk' : (bst (cf k) : ℤ) = k := by exact_mod_cast hbk
  by_cases hct : 2 ≤ cnt (cf k)
  swap
  · have hct' : ¬ (1 : ℤ) < cnt (cf k) := by omega
    have hok : rd_ok K rdP5bbody B := by
      simp only [rdP5bbody, seqs, rd_ok, rd_run, rd_ok_ne K rdT rdU rdD (by decide) (by decide),
        rd_run_ne rdT rdU rdD (by decide) (by decide), rd_ok_lt, rd_run_lt]
      simp +decide [hBk, hBP, hpk', wk, hBcomp, wc, hBbst, hbk', hBcnt, hBone, hct']
      rw [abs_le]; constructor <;> omega
    refine ⟨hok, nopush (fun h => hct h.2.2) (fun t x => ?_) ?_⟩ <;>
      simp only [rdP5bbody, seqs, rd_run, rd_run_ne rdT rdU rdD (by decide) (by decide),
        rd_run_lt] <;>
      simp +decide [hBk, hBP, hpk', hBcomp, hBbst, hbk', hBcnt, hBone, hct']
  have hct' : (1 : ℤ) < cnt (cf k) := by omega
  have hG : rdG p cf bst cnt k := ⟨hpk, hbk, hct⟩
  have wl : IWin K ((rdQ0 p cf bst cnt k).length : ℤ) := rd_win_nat hroom (by omega)
  have hok : rd_ok K rdP5bbody B := by
    simp only [rdP5bbody, rdP5push, seqs, rd_ok, rd_run, rd_ok_ne K rdT rdU rdD (by decide) (by decide),
      rd_run_ne rdT rdU rdD (by decide) (by decide), rd_ok_lt, rd_run_lt]
    simp +decide [hBk, hBP, hpk', wk, hBcomp, wc, hBbst, hbk', hBcnt, hBone, hct', htl, wl]
    refine ⟨?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> omega
  have hA : ∀ x, (rd_run rdP5bbody B).a aFin x = (if x = k then 1 else B.a aFin x) ∧
      (rd_run rdP5bbody B).a aTch x =
        (if x = (rdQ0 p cf bst cnt k).length then (k : ℤ) else B.a aTch x) := by
    intro x
    simp only [rdP5bbody, rdP5push, seqs, rd_run, rd_run_ne rdT rdU rdD (by decide) (by decide),
      rd_run_lt]
    simp +decide [hBk, hBP, hpk', hBcomp, hBbst, hbk', hBcnt, hBone, hct', htl]
  have hT : (rd_run rdP5bbody B).v rdTl = (rdQ0 p cf bst cnt k).length + 1 := by
    simp only [rdP5bbody, rdP5push, seqs, rd_run, rd_run_ne rdT rdU rdD (by decide) (by decide),
      rd_run_lt]
    simp +decide [hBk, hBP, hpk', hBcomp, hBbst, hbk', hBcnt, hBone, hct', htl]
  refine ⟨hok, ?_⟩
  rw [rdInv5b, hsucc, if_pos hG]
  refine ⟨hFr, by rw [hT]; simp, fun i hi => ?_, fun x hx => ?_⟩
  · rw [(hA i).2]
    simp only [List.length_append, List.length_singleton] at hi
    by_cases e : i = (rdQ0 p cf bst cnt k).length
    · subst e; simp
    · rw [if_neg e, List.getElem_append_left (by omega)]; exact htc i (by omega)
  · rw [(hA x).1, hfin x hx]
    by_cases e : x = k
    · subst e; simp
    · simp [e]

theorem rd_p5b {K n m : ℕ} (p cf bst cnt : ℕ → ℕ) (B5 : ISt)
    (hroom : Room K (8 * (n + m) + 16)) (hn : B5.v vN = n) (hone : B5.v vONE = 1)
    (hP : ∀ v < n, B5.a aPart v = p v) (hpn : ∀ v < n, p v < n)
    (hC : ∀ v < n, p v = v → B5.a aComp v = cf v ∧ cf v < n ∧ B5.a aX2 (cf v) = bst (cf v) ∧
      B5.a aStk (cf v) = cnt (cf v) ∧ bst (cf v) < n ∧ cnt (cf v) ≤ n)
    (hfin : ∀ x < n, B5.a aFin x = 0) :
    IRuns K rdP5b B5 (2 + (n * (215 + 7) + 10 + 0))
      (fun B => Fr (rdVars) [aFin, aTch] B5 B ∧
        B.v rdTl = (rdQ0 p cf bst cnt n).length ∧
        (∀ i (hi : i < (rdQ0 p cf bst cnt n).length), B.a aTch i = (rdQ0 p cf bst cnt n)[i]) ∧
        ∀ x < n, B.a aFin x = if x ∈ rdQ0 p cf bst cnt n then 1 else 0) := by
  have hK : n + 1 ≤ K := by unfold Room at hroom; omega
  unfold rdP5b
  refine IRuns.seqs_cons (c1 := 2) (P1 := (· = B5.setv rdTl 0))
    ((IRuns.setc rdTl 0 B5 (by simp)).mono (by rw [cC_0]) (fun _ h => h)) ?_
  intro B e; subst e
  have hl := rd_for (K := K) rdU rdCU vN rdP5bbody n 215 (rdInv5b n p cf bst cnt (B5.setv rdTl 0))
    (B5.setv rdTl 0) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by simp +decide [hn]) (by simp +decide [hone]) hK
    (fun k B w ⟨h1, h2, h3, h4⟩ => ⟨⟨rd_Fr_setv h1 _ (by decide) w, by simp +decide [h2], h3, h4⟩,
      ⟨rd_Fr_setv h1 _ (by decide) w, by simp +decide [h2], h3, h4⟩⟩)
    ⟨rd_Fr_refl _ _ _, by simp [rdQ0], fun i hi => absurd hi (by simp [rdQ0]),
      fun x hx => by simp [rdQ0, hfin x hx]⟩ (by decide)
    (fun k hk B hB hi hc ho => by
      obtain ⟨h1, h2⟩ := rd_p5b_step (K := K) (n := n) (m := m) p cf bst cnt (B5.setv rdTl 0) hroom
        (by simp +decide [hone]) hP hpn hC k hk B hB hi
      refine ⟨h1, h2, ?_, ?_, ?_⟩ <;> rw [rd_run_v _ (by decide) _ _ (by decide)] <;> assumption)
  refine IRuns.seqs_cons (c2 := 0) hl (fun B hB => (IRuns.seqs_nil _).mono (le_refl _) ?_)
  intro B' e; subst e
  obtain ⟨h1, h2, h3, h4⟩ := hB
  exact ⟨rd_Fr_trans (rd_Fr_setv (rd_Fr_refl _ _ _) _ (by decide) _) h1, h2, h3, h4⟩

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

theorem rd_csr_read' {A : ISt} {st ord : Fin NA} {n m : ℕ} {T : ℕ → ℕ}
    (hS : ∀ c ≤ n, A.a st c = ((rdCnt m T c : ℕ) : ℤ))
    (hA : ∀ c < n, (List.range' (A.a st c).toNat ((A.a st (c + 1)).toNat - (A.a st c).toNat)).map
      (fun j => (A.a ord j).toNat) = rdL m T c)
    (u : ℕ) (hu : u < n) :
    A.a st u = (rdCnt m T u : ℤ) ∧ A.a st (u + 1) = (rdCnt m T u : ℤ) + (rdL m T u).length ∧
      ∀ i (hi : i < (rdL m T u).length), (A.a ord (rdCnt m T u + i)).toNat = (rdL m T u)[i] := by
  have h1 := hS u hu.le
  have h2 := hS (u + 1) hu
  rw [rd_cnt_succ] at h2
  refine ⟨h1, by rw [h2]; push_cast; ring, fun i hi => ?_⟩
  have h3 := hA u hu
  rw [h1, h2] at h3
  simp only [Int.toNat_natCast, Nat.add_sub_cancel_left] at h3
  have h4 := congrArg (fun l => l[i]?) h3
  simp only [List.getElem?_map, List.getElem?_range', hi, if_true, Option.map_some] at h4
  rw [List.getElem?_eq_getElem hi] at h4
  rw [one_mul] at h4; exact Option.some.inj h4

structure RdBfsCtx (K N n NE : ℕ) (p cf ef et ew : ℕ → ℕ) (B5 : ISt) : Prop where
  room : Room K N
  hn : n + NE + 1 ≤ N
  vone : B5.v vONE = 1
  qs : ∀ c ≤ n, B5.a aQS c = ((rdCnt NE ef c : ℕ) : ℤ)
  qa : ∀ c < n, (List.range' (B5.a aQS c).toNat ((B5.a aQS (c + 1)).toNat - (B5.a aQS c).toNat)).map
      (fun j => (B5.a aQA j).toNat) = rdL NE ef c
  edges : ∀ e < NE, B5.a aET e = et e ∧ B5.a aEW e = ew e ∧ ef e < n ∧ et e < n ∧ p (et e) = et e
  comp : ∀ x < n, p x = x → B5.a aComp x = cf x ∧ cf x < n

def rdBfsI (n NE : ℕ) (p cf bst cnt ef et ew : ℕ → ℕ) (B5 : ISt) (Q : List ℕ) (hd : ℕ) (B : ISt) :
    Prop :=
  Fr rdVars [aFin, aTch, aGP] B5 B ∧
  B.v rdTl = Q.length ∧ Q.Nodup ∧ (∀ x ∈ Q, x < n ∧ p x = x ∧ 2 ≤ cnt (cf x)) ∧
  (∀ i (hi : i < Q.length), B.a aTch i = Q[i]) ∧
  (∀ x < n, B.a aFin x = if x ∈ Q then 1 else 0) ∧
  (∀ x < n, rdG p cf bst cnt x → x ∈ Q) ∧
  (∀ x ∈ Q, bst (cf x) ≠ x → ∃ e < NE, B.a aGP x = ew e ∧ et e = x ∧ ef e ∈ Q ∧
      Q.idxOf (ef e) < Q.idxOf x ∧ cf (ef e) = cf x) ∧
  (∀ x < n, (x ∉ Q ∨ bst (cf x) = x) → B.a aGP x = B5.a aGP x) ∧
  hd ≤ Q.length ∧
  (∀ z ∈ Q.take hd, ∀ e < NE, ef e = z → cf (et e) = cf z → et e ∈ Q)

def rdBfsE (n NE : ℕ) (p cf bst cnt ef et ew : ℕ → ℕ) (B5 : ISt) (Q0 : List ℕ) (z hd : ℕ)
    (i : ℕ) (B : ISt) : Prop :=
  ∃ Q, rdBfsI n NE p cf bst cnt ef et ew B5 Q hd B ∧ Q0 <+: Q ∧
    (∀ e ∈ (rdL NE ef z).take i, cf (et e) = cf z → et e ∈ Q) ∧ z ∈ Q ∧ Q.idxOf z = hd ∧
    B.v rdX = z ∧ B.v rdY = cf z ∧ B.v rdS = rdCnt NE ef z ∧ B.v rdLen = (rdL NE ef z).length ∧
    B.v rdHd = (hd : ℤ) + 1

theorem rd_bfsI_setv {n NE : ℕ} {p cf bst cnt ef et ew : ℕ → ℕ} {B5 : ISt} {Q : List ℕ} {hd : ℕ}
    {B : ISt} (h : rdBfsI n NE p cf bst cnt ef et ew B5 Q hd B) (x : Fin NV) (hx : x ∈ rdVars)
    (hxt : x ≠ rdTl) (w : ℤ) : rdBfsI n NE p cf bst cnt ef et ew B5 Q hd (B.setv x w) := by
  obtain ⟨hF, ht, rest⟩ := h
  exact ⟨rd_Fr_setv hF x hx w, by simp [Ne.symm hxt, ht], rest⟩

theorem rd_bfsE_setv {n NE : ℕ} {p cf bst cnt ef et ew : ℕ → ℕ} {B5 : ISt} {Q0 : List ℕ}
    {z hd i : ℕ} {B : ISt} (h : rdBfsE n NE p cf bst cnt ef et ew B5 Q0 z hd i B) (x : Fin NV)
    (hx : x ∈ rdVars) (h1 : x ≠ rdTl) (h2 : x ≠ rdX) (h3 : x ≠ rdY) (h4 : x ≠ rdS) (h5 : x ≠ rdLen)
    (h6 : x ≠ rdHd) (w : ℤ) : rdBfsE n NE p cf bst cnt ef et ew B5 Q0 z hd i (B.setv x w) := by
  obtain ⟨Q, hI, hpre, hcl, hzq, hzi, a1, a2, a3, a4, a5⟩ := h
  refine ⟨Q, rd_bfsI_setv hI x hx h1 w, hpre, hcl, hzq, hzi, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [ISt.setv_v, if_neg (Ne.symm h2), if_neg (Ne.symm h3), if_neg (Ne.symm h4),
      if_neg (Ne.symm h5), if_neg (Ne.symm h6)] <;> assumption

def rdP5pre : List HS := [.add rdJ rdS rdI, .aget rdJ aQA rdJ, rdClamp, .aget rdW aET rdJ,
  .aget rdT aComp rdW]

def rdP5visit : HS := seqs [.setc rdT 1, .aset aFin rdW rdT, .aget rdT aEW rdJ, .aset aGP rdW rdT,
  .aset aTch rdTl rdW, .add rdTl rdTl vONE]

theorem rd_bfs_edge {K N n NE : ℕ} {p cf bst cnt ef et ew : ℕ → ℕ} {B5 : ISt}
    (cx : RdBfsCtx K N n NE p cf ef et ew B5) (Q0 : List ℕ) (z hd : ℕ) (hz : z < n)
    (i : ℕ) (hi : i < (rdL NE ef z).length) (B : ISt)
    (hE : rdBfsE n NE p cf bst cnt ef et ew B5 Q0 z hd i B) (hBi : B.v rdI = i) :
    rd_ok K rdP5edge B ∧ rdBfsE n NE p cf bst cnt ef et ew B5 Q0 z hd (i + 1) (rd_run rdP5edge B) := by
  obtain ⟨Q, hI, hpre, hcl, hzq, hzi, hx, hy, hs, hlen, hhd⟩ := hE
  obtain ⟨hF, htl, hnd, hQ, htc, hfin, hG, hpar, hgp, hhdl, hclo⟩ := hI
  have hR := cx.room; unfold Room at hR
  have hN := cx.hn
  obtain ⟨o1, o2, o3⟩ := rd_csr_read' (A := B5) (st := aQS) (ord := aQA) cx.qs cx.qa z hz
  have hcs := rd_cnt_succ NE ef z
  have hcm := rd_cnt_le NE ef (z + 1)
  set L := rdL NE ef z with hL
  set e := L[i] with hedef
  have heL : e ∈ L := List.getElem_mem hi
  have heN : e < NE := by simpa [hL, rdL] using (List.mem_filter.mp heL).1
  have hef : ef e = z := by simpa [hL, rdL] using (List.mem_filter.mp heL).2
  obtain ⟨hET, hEW, hefn, hetn, hpw⟩ := cx.edges e heN
  set w := et e with hwdef
  have hBone : B.v vONE = 1 := by rw [hF.1 vONE (by decide)]; exact cx.vone
  have hBA : B.a aQA (rdCnt NE ef z + i) = B5.a aQA (rdCnt NE ef z + i) := by
    rw [hF.2.1 aQA (by decide)]
  have h1 : ((rdCnt NE ef z : ℤ) + (i : ℤ)).toNat = rdCnt NE ef z + i := by omega
  have h2 : max (B.a aQA (rdCnt NE ef z + i)) 0 = (e : ℤ) := by
    have := o3 i hi; rw [hBA]; omega
  have hBET : B.a aET e = w := by rw [hF.2.1 aET (by decide)]; exact hET
  have hBEW : B.a aEW e = ew e := by rw [hF.2.1 aEW (by decide)]; exact hEW
  obtain ⟨hcw, hcwn⟩ := cx.comp w hetn hpw
  have hBcw : B.a aComp w = cf w := by rw [hF.2.1 aComp (by decide)]; exact hcw
  have hzQ := hQ z hzq
  have hlenQ : Q.length ≤ n := by
    have hsub : Q.toFinset ⊆ Finset.range n := by
      intro x hx; simp only [List.mem_toFinset] at hx; simpa using (hQ x hx).1
    have := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hnd] at this; simpa using this
  have e0 : rdP5edge = seqs (rdP5pre ++ [rdNe rdT rdY rdD .skip (seqs [.aget rdT aFin rdW, .setc rdZ 0,
      rdLt rdZ rdT rdD .skip rdP5visit])]) := rfl
  have hpre_ok : rd_ok K (seqs rdP5pre) B := by
    simp only [rdP5pre, seqs, rd_ok, rd_run, rd_run_clamp, rd_ok_clamp]
    simp +decide [hs, hBi, h1, h2, hBET]
    refine ⟨rd_abs_le (by omega) (by omega), rd_win_nat cx.room (by omega),
      rd_win_nat cx.room (by omega), rd_win_nat cx.room (by omega)⟩
  set B1 := rd_run (seqs rdP5pre) B with hB1
  have hB1J : B1.v rdJ = e := by
    simp only [hB1, rdP5pre, seqs, rd_run, rd_run_clamp]; simp +decide [hs, hBi, h1, h2]
  have hB1W : B1.v rdW = w := by
    simp only [hB1, rdP5pre, seqs, rd_run, rd_run_clamp]; simp +decide [hs, hBi, h1, h2, hBET]
  have hB1T : B1.v rdT = cf w := by
    simp only [hB1, rdP5pre, seqs, rd_run, rd_run_clamp]; simp +decide [hs, hBi, h1, h2, hBET, hBcw]
  have hB1a : B1.a = B.a := by
    simp only [hB1, rdP5pre, seqs, rd_run, rd_run_clamp]; simp +decide
  have hB1v : ∀ x, x ≠ rdJ → x ≠ rdW → x ≠ rdT → B1.v x = B.v x := by
    intro x a b c
    simp only [hB1, rdP5pre, seqs, rd_run, rd_run_clamp]; simp +decide [a, b, c]
  have htake : L.take (i + 1) = L.take i ++ [e] := rd_take_succ L i hi
  have hFr : Fr rdVars [aFin, aTch, aGP] B5 (rd_run rdP5edge B) :=
    rd_fr_step _ hF (by decide) (by decide) (by decide)
  have hvv : ∀ x, x ∉ rd_wv rdP5edge → (rd_run rdP5edge B).v x = B.v x :=
    fun x hx => rd_run_v _ (by decide) _ _ hx
  have hvars : (rd_run rdP5edge B).v rdX = z ∧ (rd_run rdP5edge B).v rdY = cf z ∧
      (rd_run rdP5edge B).v rdS = rdCnt NE ef z ∧ (rd_run rdP5edge B).v rdLen = L.length ∧
      (rd_run rdP5edge B).v rdHd = (hd : ℤ) + 1 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [hvv _ (by decide)] <;> assumption
  have hcz : B1.v rdY = cf z := by rw [hB1v _ (by decide) (by decide) (by decide), hy]
  have hok_iff : rd_ok K rdP5edge B ↔ rd_ok K (seqs rdP5pre) B ∧
      rd_ok K (seqs [rdNe rdT rdY rdD .skip (seqs [.aget rdT aFin rdW, .setc rdZ 0,
        rdLt rdZ rdT rdD .skip rdP5visit])]) (rd_run (seqs rdP5pre) B) := by
    rw [e0, rd_ok_seqs_append]
  rw [hok_iff]
  have erun : rd_run rdP5edge B = rd_run (seqs [rdNe rdT rdY rdD .skip (seqs [.aget rdT aFin rdW,
      .setc rdZ 0, rdLt rdZ rdT rdD .skip rdP5visit])]) B1 := by rw [e0, rd_run_seqs_append]
  simp only [seqs, rd_ok, and_true]
  rw [rd_ok_ne K rdT rdY rdD (by decide) (by decide), ← hB1, hB1T, hcz]
  have habs : |(cf w : ℤ) - cf z| ≤ K := by
    have := (cx.comp z hzQ.1 hzQ.2.1).2; rw [abs_le]; constructor <;> omega
  by_cases hcw' : cf w = cf z
  swap
  · have hne : (cf w : ℤ) ≠ cf z := by exact_mod_cast hcw'
    rw [if_neg hne]
    have hA : ∀ t x, (rd_run rdP5edge B).a t x = B.a t x := by
      intro t x
      rw [erun]; simp only [seqs, rd_run, rd_run_ne rdT rdY rdD (by decide) (by decide), hB1T, hcz,
        if_neg hne]
      simp [hB1a]
    refine ⟨⟨hpre_ok, habs, by simp [rd_ok]⟩, Q, ⟨hFr, ?_, hnd, hQ, fun j hj => (hA _ _).trans (htc j hj),
      fun x hx => (hA _ _).trans (hfin x hx), hG, fun x hxQ hb => ?_,
      fun x hx h => (hA _ _).trans (hgp x hx h), hhdl, hclo⟩, hpre, ?_, hzq, hzi, hvars⟩
    · rw [erun]; simp only [seqs, rd_run, rd_run_ne rdT rdY rdD (by decide) (by decide), hB1T, hcz,
        if_neg hne]
      simp +decide [hB1v, htl]
    · obtain ⟨e', h1', h2', h3', h4', h5', h6'⟩ := hpar x hxQ hb
      exact ⟨e', h1', (hA _ _).trans h2', h3', h4', h5', h6'⟩
    · intro e' he' hc'
      rw [htake] at he'
      rcases List.mem_append.mp he' with h | h
      · exact hcl e' h hc'
      · rw [List.mem_singleton.mp h] at hc'; exact absurd hc' hcw'
  · have hcw'' : (cf w : ℤ) = cf z := by exact_mod_cast hcw'
    rw [if_pos hcw'']
    have hBfin : B.a aFin w = if w ∈ Q then 1 else 0 := hfin w hetn
    have ww : IWin K (w : ℤ) := rd_win_nat cx.room (by omega)
    have we : IWin K (e : ℤ) := rd_win_nat cx.room (by omega)
    have wl : IWin K (Q.length : ℤ) := rd_win_nat cx.room (by omega)
    have hcl' : ∀ Q', Q ⊆ Q' → w ∈ Q' → ∀ e' ∈ L.take (i + 1), cf (et e') = cf z → et e' ∈ Q' := by
      intro Q' hsub hw' e' he' hc'
      rw [htake] at he'
      rcases List.mem_append.mp he' with h | h
      · exact hsub (hcl e' h hc')
      · rw [List.mem_singleton.mp h]; exact hw'
    by_cases hwQ : w ∈ Q
    · rw [if_pos hwQ] at hBfin
      have hA : ∀ t x, (rd_run rdP5edge B).a t x = B.a t x := by
        intro t x
        rw [erun]; simp only [seqs, rd_run, rd_run_ne rdT rdY rdD (by decide) (by decide), hB1T, hcz,
          if_pos hcw'', rd_run_lt]
        simp +decide [hB1a, hB1W, hBfin]
      have hT : (rd_run rdP5edge B).v rdTl = Q.length := by
        rw [erun]; simp only [seqs, rd_run, rd_run_ne rdT rdY rdD (by decide) (by decide), hB1T, hcz,
          if_pos hcw'', rd_run_lt]
        simp +decide [hB1a, hB1W, hBfin, hB1v, htl]
      refine ⟨⟨hpre_ok, habs, ?_⟩, Q, ⟨hFr, hT, hnd, hQ, fun j hj => (hA _ _).trans (htc j hj),
        fun x hx => (hA _ _).trans (hfin x hx), hG, fun x hxQ hb => ?_,
        fun x hx h => (hA _ _).trans (hgp x hx h), hhdl, hclo⟩, hpre,
        hcl' Q (fun _ h => h) hwQ, hzq, hzi, hvars⟩
      · simp only [seqs, rd_ok, rd_run, rd_ok_lt, rd_run_lt]
        simp +decide [hB1a, hB1W, hBfin, ww]; omega
      · obtain ⟨e', h1', h2', h3', h4', h5', h6'⟩ := hpar x hxQ hb
        exact ⟨e', h1', (hA _ _).trans h2', h3', h4', h5', h6'⟩
    · rw [if_neg hwQ] at hBfin
      have hA : ∀ x, (rd_run rdP5edge B).a aFin x = (if x = w then 1 else B.a aFin x) ∧
          (rd_run rdP5edge B).a aGP x = (if x = w then (ew e : ℤ) else B.a aGP x) ∧
          (rd_run rdP5edge B).a aTch x = (if x = Q.length then (w : ℤ) else B.a aTch x) := by
        intro x
        rw [erun]; simp only [seqs, rd_run, rd_run_ne rdT rdY rdD (by decide) (by decide), hB1T, hcz,
          if_pos hcw'', rd_run_lt, rdP5visit]
        simp +decide [hB1a, hB1W, hBfin, hB1J, hBEW, hB1v, htl]
      have hT : (rd_run rdP5edge B).v rdTl = Q.length + 1 := by
        rw [erun]; simp only [seqs, rd_run, rd_run_ne rdT rdY rdD (by decide) (by decide), hB1T, hcz,
          if_pos hcw'', rd_run_lt, rdP5visit]
        simp +decide [hB1a, hB1W, hBfin, hB1v, htl, hBone]
      have hAo : ∀ t, t ∉ [aFin, aGP, aTch] → ∀ x, (rd_run rdP5edge B).a t x = B.a t x := by
        intro t ht x
        rw [rd_run_a _ (by decide) _ _ (by simpa [rd_wa, rdP5edge, rdP5visit, rdNe, rdLt, seqs,
          rdClamp] using ht)]
      have hwnG : bst (cf w) ≠ w := fun h => hwQ (hG w hetn ⟨hpw, h, by rw [hcw']; exact hzQ.2.2⟩)
      have hzidx : (Q ++ [w]).idxOf z = hd := by rw [List.idxOf_append_of_mem hzq, hzi]
      have hwidx : (Q ++ [w]).idxOf w = Q.length := by
        rw [List.idxOf_append_of_notMem hwQ]; simp
      have hhdlt : hd < Q.length := by rw [← hzi]; exact List.idxOf_lt_length_of_mem hzq
      refine ⟨⟨hpre_ok, habs, ?_⟩, Q ++ [w], ⟨hFr, by rw [hT]; simp, ?_, fun x hx => ?_,
        fun j hj => ?_, fun x hx => ?_, fun x hxn hx => List.mem_append_left _ (hG x hxn hx),
        fun x hxQ hb => ?_, fun x hx h => ?_, by simp; omega, ?_⟩,
        hpre.trans (List.prefix_append _ _),
        hcl' (Q ++ [w]) (fun _ h => List.mem_append_left _ h) (by simp), by simp [hzq], hzidx,
        hvars⟩
      · simp only [seqs, rd_ok, rd_run, rd_ok_lt, rd_run_lt, rdP5visit]
        simp +decide [hB1a, hB1W, hBfin, ww, hB1J, we, hB1v, htl, wl, hBone]
        rw [abs_le]; constructor <;> omega
      · exact hnd.append (List.nodup_singleton w) (by simpa using hwQ)
      · rcases List.mem_append.mp hx with h | h
        · exact hQ x h
        · rw [List.mem_singleton.mp h]; exact ⟨hetn, hpw, by rw [hcw']; exact hzQ.2.2⟩
      · rw [(hA j).2.2]
        simp only [List.length_append, List.length_singleton] at hj
        by_cases e' : j = Q.length
        · subst e'; simp
        · rw [if_neg e', List.getElem_append_left (by omega)]; exact htc j (by omega)
      · rw [(hA x).1, hfin x hx]
        by_cases e' : x = w
        · subst e'; simp
        · simp [e']
      · rcases List.mem_append.mp hxQ with h | h
        · obtain ⟨e', h1', h2', h3', h4', h5', h6'⟩ := hpar x h hb
          have hxw : x ≠ w := fun e'' => hwQ (e'' ▸ h)
          refine ⟨e', h1', by rw [(hA x).2.1, if_neg hxw]; exact h2', h3',
            List.mem_append_left _ h4', ?_, h6'⟩
          rw [List.idxOf_append_of_mem h4', List.idxOf_append_of_mem h]; exact h5'
        · rw [List.mem_singleton.mp h]
          refine ⟨e, heN, by rw [(hA w).2.1, if_pos rfl], rfl, by rw [hef]; simp [hzq], ?_,
            by rw [hef, hcw']⟩
          rw [hef, hzidx, hwidx]; exact hhdlt
      · rw [(hA x).2.1]
        by_cases e' : x = w
        · subst e'
          rcases h with h | h
          · exact absurd (by simp) h
          · exact absurd h hwnG
        · rw [if_neg e']
          refine hgp x hx ?_
          rcases h with h | h
          · exact Or.inl (fun h' => h (List.mem_append_left _ h'))
          · exact Or.inr h
      · intro z' hz' e' he' h1' h2'
        rw [List.take_append_of_le_length hhdl] at hz'
        exact List.mem_append_left _ (hclo z' hz' e' he' h1' h2')

end ChenCapacityTerminals.Exact.HV

end



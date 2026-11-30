-- Prove2me | Definitions.hex_a7.hex_8b.Def_HSK784_U0
-- name    : HSK784_U0
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T08:13:14.909983+00:00
-- url     : https://prove2.me/theorems/a78b5987-077d-568e-94bf-713f775e84f9
-- title:
--   d-Hitting Set element kernel: proof library unit U0
-- statement:
--   Library unit `HSK784_U0` of the machine-checked proof of Theorem 1.1 of Sheng–Xiao, *A Near-Linear Element-Kernel for d-Hitting Set*: the pure kernelization function (core-rule kernel, greedy packing, two-level hashing, the CNF $\Phi_F$ and the variable-pair reduction), its correctness and size analysis (Lemmas 2.2, 2.4, 3.2, 4.2–4.5), its polynomial-time computability, and its implementation on the log-cost RAM with fair coins (structured-command compiler, bootstrap/preprocessing, multitape Turing machine simulator, output decoder). The unit consists of definitions and fully proved supporting lemmas; it states no open problems.
-- source:
--   Sheng–Xiao, A Near-Linear Element-Kernel for d-Hitting Set (STOC 2027 #784, mission resources), Theorem 1.1 and Sections 2-4

import Mathlib
import Definitions.hex_88.hex_a2.Def_SoftmaxAttnFD_Machine
import Definitions.hex_34.hex_f3.Def_HSElemKernel_IsDHS
import Definitions.hex_87.hex_19.Def_HSElemKernel_IsYes
import Definitions.hex_3b.hex_5d.Def_HSElemKernel_IsInstCode
import Definitions.hex_7f.hex_f9.Def_HSElemKernel_outputOf
import Definitions.hex_7a.hex_2a.Def_HSElemKernel_bitLen
import Definitions.hex_c3.hex_10.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime
import Definitions.hex_e2.hex_c7.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_List
import Definitions.hex_39.hex_ac.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Pair
import Definitions.hex_e6.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Nat_Bits
import Definitions.hex_22.hex_a6.Def_Cslib_254e30e_Computability_Machines_Turing_MultiTape_Deterministic

section
namespace HSK
def parseBlocks : ℕ → List ℕ → List (List ℕ)
  | 0, _ => []
  | _ + 1, [] => []
  | m + 1, len :: rest => rest.take len :: parseBlocks m (rest.drop len)
def sub (C B : List ℕ) : Bool := C.all fun x => decide (x ∈ B)
def petal (C B : List ℕ) : List ℕ := B.filter fun x => decide (x ∉ C)
def packStep (C : List ℕ) (st : List ℕ × ℕ) (B : List ℕ) : List ℕ × ℕ :=
  if sub C B && !(sub B C) && (petal C B).all (fun x => decide (x ∉ st.1)) then
    (st.1 ++ petal C B, st.2 + 1)
  else st
def packCount (C : List ℕ) (S : List (List ℕ)) : ℕ :=
  (S.foldl (packStep C) ([], 0)).2
def cands (d : ℕ) (S : List (List ℕ)) : List (List ℕ) :=
  S.flatMap fun A => if A.length ≤ d then A.sublists.filter (fun C => decide (C.length < d)) else []
def kstep (d k : ℕ) (S : List (List ℕ)) : List (List ℕ) :=
  match (cands d S).find? (fun C => decide (k + 1 ≤ packCount C S)) with
  | none => S
  | some C => S.filter (fun B => !(sub C B)) ++ [C]
def pot (S : List (List ℕ)) : ℕ := (S.map fun A => A.length + 1).sum
def kernel (d k : ℕ) (S : List (List ℕ)) : List (List ℕ) :=
  (kstep d k)^[pot S] S
def relabel (S : List (List ℕ)) : List (List ℕ) × ℕ :=
  let U := S.flatten.dedup
  (S.map fun A => A.map fun x => U.idxOf x, U.length)
def gpStep (st : List ℕ × ℕ) (A : List ℕ) : List ℕ × ℕ :=
  if A.all (fun x => decide (x ∉ st.1)) then (st.1 ++ A, st.2 + 1) else st
def gpack (S : List (List ℕ)) : List ℕ × ℕ := S.foldl gpStep ([], 0)
def lam (k : ℕ) : ℕ := Nat.size (k + 2)
def b1 (k : ℕ) : ℕ := Nat.size (k / lam k)
def BB (k : ℕ) : ℕ := 2 ^ b1 k
def tt (k : ℕ) : ℕ := b1 k + 1
def qq (k : ℕ) : ℕ := Nat.size (256 * lam k ^ 2)
def QQ (k : ℕ) : ℕ := 2 ^ qq k
def wd (k : ℕ) : ℕ := b1 k + tt k * qq k
def getBits (coins : List Bool) (pos len : ℕ) : ℕ :=
  ((List.range len).map fun i => (coins.getD (pos + i) false).toNat * 2 ^ i).sum
def hsh (coins : List Bool) (k v : ℕ) : ℕ := getBits coins (v * wd k) (b1 k)
def gsh (coins : List Bool) (k r v : ℕ) : ℕ := getBits coins (v * wd k + b1 k + r * qq k) (qq k)
structure Lay where
  nX : ℕ
  ℓ : ℕ
  k : ℕ
namespace Lay
variable (y : Lay)
def B : ℕ := BB y.k
def t : ℕ := tt y.k
def Q : ℕ := QQ y.k
def p : ℕ := Nat.size y.k
def M0 : ℕ := y.nX + y.B * y.Q
def vW (c r : ℕ) : ℕ := y.nX + c * y.t + r
def base2 : ℕ := y.nX + y.B * y.t
def vA (c j : ℕ) : ℕ := y.base2 + c * y.Q + j
def base3 : ℕ := y.base2 + y.B * y.Q
def vZ (c j β : ℕ) : ℕ := y.base3 + (c * y.Q + j) * y.ℓ + β
def base4 : ℕ := y.base3 + y.B * y.Q * y.ℓ
def vP (c r j β' : ℕ) : ℕ := y.base4 + ((c * y.t + r) * y.Q + j) * (2 * y.ℓ + 1) + β'
def base5 : ℕ := y.base4 + y.B * y.t * y.Q * (2 * y.ℓ + 1)
def vY (c r : ℕ) : ℕ := y.base5 + c * y.t + r
def base6 : ℕ := y.base5 + y.B * y.t
def vCB (i β : ℕ) : ℕ := y.base6 + i * y.p + β
def base7 : ℕ := y.base6 + (y.M0 + 1) * y.p
def vCC (i β : ℕ) : ℕ := y.base7 + i * (y.p + 1) + β
def N : ℕ := y.base7 + y.M0 * (y.p + 1)
def xs : List ℕ :=
  List.range y.nX ++
    (List.range y.B).flatMap fun c => (List.range y.Q).map fun j => y.vA c j
def chainCls : List (List (ℕ × Bool)) :=
  (List.range y.B).flatMap fun c =>
    [(y.vY c 0, false), (y.vW c 0, true)] ::
      ((List.range (y.t - 1)).map fun r =>
        [(y.vY c (r + 1), false), (y.vY c r, true), (y.vW c (r + 1), true)]) ++
      [[(y.vY c (y.t - 1), true)]]
def cntCls : List (List (ℕ × Bool)) :=
  ((List.range y.p).map fun β => [(y.vCB 0 β, (2 ^ y.p - 1 - y.k).testBit β)]) ++
  (List.range y.M0).flatMap fun i =>
    let x := y.xs.getD i 0
    [[(y.vCC i 0, false), (x, true)], [(y.vCC i 0, true), (x, false)]] ++
    ((List.range y.p).flatMap fun β =>
      let a := y.vCB i β
      let c := y.vCC i β
      let o := y.vCB (i + 1) β
      let c' := y.vCC i (β + 1)
      [[(o, false), (a, true), (c, true)], [(o, false), (a, false), (c, false)],
       [(o, true), (a, false), (c, true)], [(o, true), (a, true), (c, false)],
       [(c', false), (a, true)], [(c', false), (c, true)], [(c', true), (a, false), (c, false)]]) ++
    [[(y.vCC i y.p, false)]]
def checkCls : List (List (ℕ × Bool)) :=
  (List.range y.B).flatMap fun c => (List.range y.t).flatMap fun r =>
    (List.range y.Q).flatMap fun j =>
      [(y.vP c r j 0, false), (y.vW c r, false), (y.vA c j, true)] ::
        (List.range y.ℓ).flatMap fun β =>
          [[(y.vP c r j (2 * β + 1), false), (y.vW c r, false), (y.vZ c j β, false)],
           [(y.vP c r j (2 * β + 2), false), (y.vW c r, false), (y.vZ c j β, true)]]
end Lay
def prodLists {α : Type} : List (List α) → List (List α)
  | [] => [[]]
  | o :: os => o.flatMap fun x => (prodLists os).map (x :: ·)
def opts (y : Lay) (coins : List Bool) (v : ℕ) : List (ℕ × Bool) :=
  (List.range y.t).flatMap fun r =>
    let c := hsh coins y.k v
    let j := gsh coins y.k r v
    (y.vP c r j 0, true) ::
      (List.range y.ℓ).map fun β => (y.vP c r j (2 * β + 1 + (v.testBit β).toNat), true)
def hitCls (y : Lay) (coins : List Bool) (X : List ℕ) (A : List ℕ) : List (List (ℕ × Bool)) :=
  let XL := (A.filter fun x => decide (x ∈ X)).map fun x => (X.idxOf x, true)
  let WL := A.filter fun x => decide (x ∉ X)
  (prodLists (WL.map (opts y coins))).map (XL ++ ·)
def phi (y : Lay) (coins : List Bool) (X : List ℕ) (S : List (List ℕ)) :
    List (List (ℕ × Bool)) :=
  y.chainCls ++ y.cntCls ++ y.checkCls ++ S.flatMap (hitCls y coins X)
def canon (s : List ℕ) : List ℕ := s.dedup.insertionSort (· ≤ ·)
def pairSets (N : ℕ) (Φ : List (List (ℕ × Bool))) : List (List ℕ) :=
  (((List.range N).map fun u => [2 * u, 2 * u + 1]) ++
    Φ.map fun (cl : List (ℕ × Bool)) => cl.map fun (l : ℕ × Bool) => 2 * l.1 + l.2.toNat).map canon |>.dedup
def instCode (n k : ℕ) (S : List (List ℕ)) : List ℕ :=
  [n, S.length, k] ++ S.flatMap fun s => s.length :: s
def noCode : List ℕ := [0, 1, 0, 0]
def yesCode : List ℕ := [0, 0, 0]
def F (d : ℕ) (coins : List Bool) (L : List ℕ) : List ℕ :=
  let m := L.getD 0 0
  let k := L.getD 1 0
  let S0 := (parseBlocks m (L.drop 2)).map (List.take d)
  let S1n := relabel (kernel d k S0)
  let S1 := S1n.1
  let n1 := S1n.2
  if n1 ≤ k then (if [] ∈ S1 then noCode else yesCode) else
  let Xp := gpack S1
  if k < Xp.2 then noCode else
  let y : Lay := ⟨Xp.1.length, Nat.size n1, k⟩
  instCode (2 * y.N) y.N (pairSets y.N (phi y coins Xp.1 S1))
end HSK

end

section
namespace HSK.RAM
open TimeSpaceMA
structure St where
  mem : ℕ → ℕ
  cur : ℕ
def Straight : Instr → Prop
  | .jle _ _ _ => False
  | .halt => False
  | _ => True
def exec1 (τ : ℕ → Bool) (s : St) : Instr → St × ℕ
  | .const d c => (⟨Function.update s.mem d c, s.cur⟩, 1 + d.size + c.size)
  | .add d a b =>
      let u := s.mem a
      let v := s.mem b
      (⟨Function.update s.mem d (u + v), s.cur⟩,
        1 + d.size + a.size + b.size + u.size + v.size + (u + v).size)
  | .monus d a b =>
      let u := s.mem a
      let v := s.mem b
      (⟨Function.update s.mem d (u - v), s.cur⟩,
        1 + d.size + a.size + b.size + u.size + v.size + (u - v).size)
  | .load d a =>
      let u := s.mem a
      let v := s.mem u
      (⟨Function.update s.mem d v, s.cur⟩, 1 + d.size + a.size + u.size + v.size)
  | .store a b =>
      let u := s.mem a
      let v := s.mem b
      (⟨Function.update s.mem u v, s.cur⟩, 1 + a.size + b.size + u.size + v.size)
  | .coin d =>
      let v := (τ s.cur).toNat
      (⟨Function.update s.mem d v, s.cur + 1⟩, 1 + d.size + v.size)
  | .jle _ _ _ => (s, 0)
  | .halt => (s, 0)
inductive Cmd
  | skip
  | op (i : Instr)
  | seq (a b : Cmd)
  | ite (x y : ℕ) (a b : Cmd)
  | loop (x y : ℕ) (body : Cmd)
namespace Cmd
def len : Cmd → ℕ
  | skip => 0
  | op _ => 1
  | seq a b => a.len + b.len
  | ite _ _ a b => a.len + b.len + 2
  | loop _ _ b => b.len + 2
def compile (pc : ℕ) : Cmd → Program
  | skip => []
  | op i => [i]
  | seq a b => a.compile pc ++ b.compile (pc + a.len)
  | ite x y a b =>
      [Instr.jle x y (pc + b.len + 2)] ++ b.compile (pc + 1) ++
        [Instr.jle 0 0 (pc + b.len + 2 + a.len)] ++ a.compile (pc + b.len + 2)
  | loop x y body =>
      [Instr.jle x y (pc + body.len + 2)] ++ body.compile (pc + 1) ++ [Instr.jle 0 0 pc]
def WF : Cmd → Prop
  | skip => True
  | op i => Straight i
  | seq a b => a.WF ∧ b.WF
  | ite _ _ a b => a.WF ∧ b.WF
  | loop _ _ b => b.WF
def program (c : Cmd) : Program := c.compile 0 ++ [Instr.halt]
def seqs : List Cmd → Cmd
  | [] => skip
  | c :: cs => seq c (seqs cs)
end Cmd
def jc (J : ℕ) (s : St) (x y : ℕ) : ℕ :=
  1 + x.size + y.size + (s.mem x).size + (s.mem y).size + J
inductive Exec (τ : ℕ → Bool) (J : ℕ) : Cmd → St → St → ℕ → Prop
  | skip (s) : Exec τ J .skip s s 0
  | op {i} (s) : Straight i → Exec τ J (.op i) s (exec1 τ s i).1 (exec1 τ s i).2
  | seq {a b s m t u v} : Exec τ J a s m u → Exec τ J b m t v → Exec τ J (.seq a b) s t (u + v)
  | iteT {x y a b s t k} : s.mem x ≤ s.mem y → Exec τ J a s t k →
      Exec τ J (.ite x y a b) s t (jc J s x y + k)
  | iteF {x y a b s t k} : ¬ s.mem x ≤ s.mem y → Exec τ J b s t k →
      Exec τ J (.ite x y a b) s t (jc J s x y + k + jc J t 0 0)
  | loopE {x y body s} : s.mem x ≤ s.mem y → Exec τ J (.loop x y body) s s (jc J s x y)
  | loopI {x y body s m t k j} : ¬ s.mem x ≤ s.mem y → Exec τ J body s m k →
      Exec τ J (.loop x y body) m t j →
      Exec τ J (.loop x y body) s t (jc J s x y + k + jc J m 0 0 + j)
  | mono {c s t k k'} : Exec τ J c s t k → k ≤ k' → Exec τ J c s t k'

end HSK.RAM

end

section
namespace HSK.HBox
open Finset
theorem card_fix {S α : Type*} [Fintype S] [DecidableEq S] [Fintype α] [DecidableEq α]
    (A : Finset S) (p : S → α) :
    (univ.filter fun f : S → α => ∀ x ∈ A, f x = p x).card =
      Fintype.card α ^ (Fintype.card S - A.card) := by
  have h : (univ.filter fun f : S → α => ∀ x ∈ A, f x = p x) =
      Fintype.piFinset (fun x => if x ∈ A then ({p x} : Finset α) else univ) := by
    ext f
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro hf x
      by_cases hx : x ∈ A
      · simp [hx, hf x hx]
      · simp [hx]
    · intro hf x hx
      have := hf x
      simpa [hx] using this
  rw [h, Fintype.card_piFinset]
  rw [show (∏ x : S, ((if x ∈ A then ({p x} : Finset α) else univ)).card) =
      ∏ x : S, (if x ∈ A then 1 else Fintype.card α) by
    refine Finset.prod_congr rfl fun x _ => ?_
    split_ifs <;> simp]
  rw [Finset.prod_ite]
  simp only [prod_const_one, prod_const, one_mul]
  congr 1
  have h1 := Finset.card_filter_add_card_filter_not (s := (univ : Finset S))
    (fun x => x ∈ A)
  have h2 : (univ.filter fun x : S => x ∈ A) = A := by ext; simp
  rw [h2] at h1
  simp only [card_univ] at h1
  omega
theorem bad1_card {S : Type*} [Fintype S] [DecidableEq S] (B j : ℕ) :
    (univ.filter fun h : S → Fin B => ∃ c, j ≤ (univ.filter fun v => h v = c).card).card ≤
      B * (Fintype.card S).choose j * B ^ (Fintype.card S - j) := by
  calc (univ.filter fun h : S → Fin B => ∃ c, j ≤ (univ.filter fun v => h v = c).card).card
      ≤ ((univ ×ˢ (univ : Finset S).powersetCard j).biUnion
          (fun cA : Fin B × Finset S => univ.filter fun h : S → Fin B => ∀ x ∈ cA.2, h x = cA.1)).card := by
        apply card_le_card
        intro h hh
        simp only [mem_filter, mem_univ, true_and] at hh
        obtain ⟨c, hc⟩ := hh
        obtain ⟨A, hA, hAc⟩ := Finset.exists_subset_card_eq hc
        simp only [mem_biUnion, mem_product, mem_univ, true_and, mem_powersetCard, mem_filter]
        refine ⟨(c, A), ⟨subset_univ _, hAc⟩, fun x hx => ?_⟩
        have := hA hx
        simpa using this
    _ ≤ ∑ cA ∈ (univ ×ˢ (univ : Finset S).powersetCard j),
          (univ.filter fun h : S → Fin B => ∀ x ∈ cA.2, h x = cA.1).card := card_biUnion_le
    _ = ∑ cA ∈ (univ ×ˢ (univ : Finset S).powersetCard j), B ^ (Fintype.card S - j) := by
        refine Finset.sum_congr rfl fun cA hcA => ?_
        simp only [mem_product, mem_univ, true_and, mem_powersetCard] at hcA
        rw [card_fix cA.2 (fun _ => cA.1), hcA.2, Fintype.card_fin]
    _ = B * (Fintype.card S).choose j * B ^ (Fintype.card S - j) := by
        rw [sum_const, card_product, card_powersetCard, card_univ, card_univ, Fintype.card_fin,
          smul_eq_mul]
theorem pair_card {S α : Type*} [Fintype S] [DecidableEq S] [Fintype α] [DecidableEq α]
    (F : Finset S) :
    (univ.filter fun f : S → α => ∃ u ∈ F, ∃ v ∈ F, u ≠ v ∧ f u = f v).card ≤
      F.card.choose 2 * (Fintype.card α * Fintype.card α ^ (Fintype.card S - 2)) := by
  calc (univ.filter fun f : S → α => ∃ u ∈ F, ∃ v ∈ F, u ≠ v ∧ f u = f v).card
      ≤ ((F.powersetCard 2).biUnion fun A => (univ : Finset α).biUnion fun a =>
          univ.filter fun f : S → α => ∀ x ∈ A, f x = a).card := by
        apply card_le_card
        intro f hf
        simp only [mem_filter, mem_univ, true_and] at hf
        obtain ⟨u, hu, v, hv, huv, he⟩ := hf
        simp only [mem_biUnion, mem_powersetCard, mem_univ, true_and, mem_filter]
        refine ⟨{u, v}, ⟨?_, card_pair huv⟩, f u, ?_⟩
        · intro x hx
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        · intro x hx
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl
          · rfl
          · exact he.symm
    _ ≤ ∑ A ∈ F.powersetCard 2, ((univ : Finset α).biUnion fun a =>
          univ.filter fun f : S → α => ∀ x ∈ A, f x = a).card := card_biUnion_le
    _ ≤ ∑ A ∈ F.powersetCard 2, (Fintype.card α * Fintype.card α ^ (Fintype.card S - 2)) := by
        refine Finset.sum_le_sum fun A hA => ?_
        rw [mem_powersetCard] at hA
        refine card_biUnion_le.trans ?_
        rw [Finset.sum_congr rfl fun a _ => card_fix A (fun _ => a), hA.2, sum_const, card_univ,
          smul_eq_mul]
    _ = F.card.choose 2 * (Fintype.card α * Fintype.card α ^ (Fintype.card S - 2)) := by
        rw [sum_const, card_powersetCard, smul_eq_mul]
open Classical in
theorem bad2_card {S : Type*} [Fintype S] {B t Q cap : ℕ} (hB : 0 < B) (h : S → Fin B)
    (hcap : ∀ c, (univ.filter fun v => h v = c).card ≤ cap) (hQ : 8 * cap.choose 2 ≤ Q)
    (h8 : 8 * B ≤ 8 ^ t) :
    8 * (univ.filter fun g : S → Fin t → Fin Q =>
      ∃ c, ∀ r, ¬ Set.InjOn (fun v => g v r) {v | h v = c}).card ≤ Q ^ (Fintype.card S * t) := by
  set s := Fintype.card S
  have hC : ∀ c, 8 * (univ.filter fun f : S → Fin Q =>
      ∃ u ∈ univ.filter (fun v => h v = c), ∃ v ∈ univ.filter (fun v => h v = c),
        u ≠ v ∧ f u = f v).card ≤ Q ^ s := by
    intro c
    have hp : (univ.filter fun f : S → Fin Q =>
        ∃ u ∈ univ.filter (fun v => h v = c), ∃ v ∈ univ.filter (fun v => h v = c),
          u ≠ v ∧ f u = f v).card ≤ (univ.filter fun v => h v = c).card.choose 2 *
            (Q * Q ^ (Fintype.card S - 2)) := by
      have := pair_card (α := Fin Q) (univ.filter fun v => h v = c)
      rw [Fintype.card_fin] at this
      convert this
    set m := (univ.filter fun v => h v = c).card
    by_cases hm : m < 2
    · rw [Nat.choose_eq_zero_of_lt hm, zero_mul] at hp
      have : (univ.filter fun f : S → Fin Q =>
        ∃ u ∈ univ.filter (fun v => h v = c), ∃ v ∈ univ.filter (fun v => h v = c),
          u ≠ v ∧ f u = f v).card = 0 := by omega
      rw [this]; simp
    · have hms : m ≤ s := by
        have := card_le_univ (univ.filter fun v => h v = c)
        exact this
      have hs2 : s = (s - 2) + 1 + 1 := by omega
      have hch : m.choose 2 ≤ cap.choose 2 := Nat.choose_le_choose 2 (hcap c)
      calc 8 * _ ≤ 8 * (m.choose 2 * (Q * Q ^ (s - 2))) := Nat.mul_le_mul_left 8 hp
        _ = (8 * m.choose 2) * (Q * Q ^ (s - 2)) := by ring
        _ ≤ Q * (Q * Q ^ (s - 2)) := Nat.mul_le_mul_right _ (le_trans (by omega) hQ)
        _ = Q ^ s := by
          rw [← pow_succ', ← pow_succ']; congr 1; omega
  have hE : ∀ c, (univ.filter fun g : S → Fin t → Fin Q =>
      ∀ r, ¬ Set.InjOn (fun v => g v r) {v | h v = c}).card =
      (univ.filter fun f : S → Fin Q =>
        ∃ u ∈ univ.filter (fun v => h v = c), ∃ v ∈ univ.filter (fun v => h v = c),
          u ≠ v ∧ f u = f v).card ^ t := by
    intro c
    rw [show ∀ X : ℕ, X ^ t = ∏ _r : Fin t, X from fun X => by simp, ← Fintype.card_piFinset]
    refine Finset.card_equiv (Equiv.piComm _) fun g => ?_
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, Equiv.piComm_apply,
      Function.swap]
    refine forall_congr' fun r => ?_
    simp only [Set.InjOn, Set.mem_ofPred_eq]
    constructor
    · intro hn
      push Not at hn
      obtain ⟨u, hu, v, hv, he, hne⟩ := hn
      exact ⟨u, hu, v, hv, hne, he⟩
    · rintro ⟨u, hu, v, hv, hne, he⟩ hi
      exact hne (hi hu hv he)
  have hsum : 8 ^ t * (univ.filter fun g : S → Fin t → Fin Q =>
      ∃ c, ∀ r, ¬ Set.InjOn (fun v => g v r) {v | h v = c}).card ≤ B * Q ^ (s * t) := by
    calc 8 ^ t * _ ≤ 8 ^ t * ((univ : Finset (Fin B)).biUnion fun c =>
          univ.filter fun g : S → Fin t → Fin Q =>
            ∀ r, ¬ Set.InjOn (fun v => g v r) {v | h v = c}).card := by
          apply Nat.mul_le_mul_left
          apply card_le_card
          intro g hg
          simp only [mem_filter, mem_univ, true_and] at hg
          obtain ⟨c, hc⟩ := hg
          simp only [mem_biUnion, mem_univ, true_and, mem_filter]
          exact ⟨c, hc⟩
      _ ≤ 8 ^ t * ∑ c : Fin B, (univ.filter fun g : S → Fin t → Fin Q =>
            ∀ r, ¬ Set.InjOn (fun v => g v r) {v | h v = c}).card :=
          Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ c : Fin B, (8 * (univ.filter fun f : S → Fin Q =>
            ∃ u ∈ univ.filter (fun v => h v = c), ∃ v ∈ univ.filter (fun v => h v = c),
              u ≠ v ∧ f u = f v).card) ^ t := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [hE c, mul_pow]
      _ ≤ ∑ c : Fin B, (Q ^ s) ^ t :=
          Finset.sum_le_sum fun c _ => Nat.pow_le_pow_left (hC c) t
      _ = B * Q ^ (s * t) := by
          rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, ← pow_mul]
  have : B * (8 * (univ.filter fun g : S → Fin t → Fin Q =>
      ∃ c, ∀ r, ¬ Set.InjOn (fun v => g v r) {v | h v = c}).card) ≤ B * Q ^ (s * t) := by
    calc B * (8 * _) = (8 * B) * _ := by ring
      _ ≤ 8 ^ t * _ := Nat.mul_le_mul_right _ h8
      _ ≤ _ := hsum
  exact Nat.le_of_mul_le_mul_left this hB
open Classical in
theorem box_bad {S : Type*} [Fintype S] {B t Q cap : ℕ} (hB : 0 < B)
    (ha : 8 * (B * (Fintype.card S).choose (cap + 1) * B ^ (Fintype.card S - (cap + 1))) ≤
      B ^ Fintype.card S)
    (hQ : 8 * cap.choose 2 ≤ Q) (h8 : 8 * B ≤ 8 ^ t) :
    4 * (univ.filter fun y : (S → Fin B) × (S → Fin t → Fin Q) =>
      ¬ ∀ c, ∃ r, Set.InjOn (fun v => y.2 v r) {v | y.1 v = c}).card ≤
        B ^ Fintype.card S * Q ^ (Fintype.card S * t) := by
  set s := Fintype.card S
  set N : (S → Fin B) → ℕ := fun h => (univ.filter fun g : S → Fin t → Fin Q =>
      ¬ ∀ c, ∃ r, Set.InjOn (fun v => g v r) {v | h v = c}).card with hN
  have htot : (univ.filter fun y : (S → Fin B) × (S → Fin t → Fin Q) =>
      ¬ ∀ c, ∃ r, Set.InjOn (fun v => y.2 v r) {v | y.1 v = c}).card = ∑ h, N h := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [hN]; dsimp only; rw [Finset.card_filter]
  set bad1 : (S → Fin B) → Prop := fun h => ∃ c, cap + 1 ≤ (univ.filter fun v => h v = c).card
  have hNh : ∀ h, 8 * N h ≤ 8 * (if bad1 h then 1 else 0) * Q ^ (s * t) + Q ^ (s * t) := by
    intro h
    by_cases hb : bad1 h
    · rw [if_pos hb]
      have : N h ≤ Q ^ (s * t) := by
        refine (card_le_univ _).trans ?_
        simp [s, pow_mul, mul_comm]
      omega
    · rw [if_neg hb]
      have hcap : ∀ c, (univ.filter fun v => h v = c).card ≤ cap := by
        intro c; by_contra hc; exact hb ⟨c, by omega⟩
      have := bad2_card (t := t) (Q := Q) hB h hcap hQ h8
      have heq : N h = (univ.filter fun g : S → Fin t → Fin Q =>
          ∃ c, ∀ r, ¬ Set.InjOn (fun v => g v r) {v | h v = c}).card := by
        rw [hN]; dsimp only
        refine congrArg Finset.card (Finset.filter_congr fun g _ => ?_)
        push Not
        rfl
      rw [heq]; simpa using this
  have hb1 : 8 * (univ.filter bad1).card ≤ B ^ s := by
    refine le_trans ?_ ha
    apply Nat.mul_le_mul_left
    convert bad1_card (S := S) B (cap + 1)
  have hsum1 : ∑ h : S → Fin B, (if bad1 h then 1 else 0) = (univ.filter bad1).card := by
    rw [Finset.card_filter]
  have : 8 * ∑ h, N h ≤ 2 * (B ^ s * Q ^ (s * t)) := by
    calc 8 * ∑ h, N h = ∑ h, 8 * N h := by rw [Finset.mul_sum]
      _ ≤ ∑ h : S → Fin B, (8 * (if bad1 h then 1 else 0) * Q ^ (s * t) + Q ^ (s * t)) :=
          Finset.sum_le_sum fun h _ => hNh h
      _ = 8 * (∑ h : S → Fin B, (if bad1 h then 1 else 0)) * Q ^ (s * t) +
            B ^ s * Q ^ (s * t) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, sum_const, card_univ,
            Fintype.card_fun, Fintype.card_fin, smul_eq_mul]
      _ ≤ B ^ s * Q ^ (s * t) + B ^ s * Q ^ (s * t) := by
          rw [hsum1]; exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hb1) _
      _ = 2 * (B ^ s * Q ^ (s * t)) := by ring
  rw [htot]; omega
end HSK.HBox

end

section
open HSElemKernel Turing.MultiTapeTM
open scoped ENNReal
namespace HSK
def encIn : List Bool × List ℕ ↪ List Bool := encPair encBits (encList encNat)
def encOut : List ℕ ↪ List Bool := encList encNat
def Xof (d : ℕ) (c : List ℕ) : ℕ := if c.getD 1 0 = 0 then 3 else (d + 4) * c.getD 1 0
def Lraw (c : List ℕ) (X : ℕ) : List ℕ := (List.range (X - 1)).map fun i => c.getD (i + 1) 0
def Yof (c : List ℕ) : ℕ := 2 * Nat.size (c.getD 2 0 + 2) + 4
def Rof (d : ℕ) (c : List ℕ) : ℕ := Xof d c * Yof c * Yof c
def coinsOf (τ : ℕ → Bool) (R : ℕ) : List Bool := (List.range R).map τ
def yesL (S : List (List ℕ)) (k : ℕ) : Prop :=
  ∃ Z : Finset ℕ, Z.card ≤ k ∧ ∀ A ∈ S, ∃ x ∈ A, x ∈ Z
def goodL (d : ℕ) (S : List (List ℕ)) : Prop :=
  (∀ A ∈ S, A.Nodup ∧ A.length ≤ d) ∧ (S.map List.toFinset).Nodup
def satL (Φ : List (List (ℕ × Bool))) : Prop :=
  ∃ a : ℕ → Bool, ∀ cl ∈ Φ, ∃ l ∈ cl, a l.1 = l.2
def Sep (coins : List Bool) (k : ℕ) (T : Finset ℕ) : Prop :=
  ∃ σ : ℕ → ℕ, (∀ c, σ c < tt k) ∧
    Set.InjOn (fun v => (hsh coins k v, gsh coins k (σ (hsh coins k v)) v)) (T : Set ℕ)
end HSK

end

section
namespace HSK.RAM
open TimeSpaceMA
namespace LProof
theorem len_compile : ∀ (c : Cmd) (pc : ℕ), (c.compile pc).length = c.len
  | .skip, _ => rfl
  | .op _, _ => rfl
  | .seq a b, pc => by simp [Cmd.compile, Cmd.len, len_compile a, len_compile b]
  | .ite x y a b, pc => by simp [Cmd.compile, Cmd.len, len_compile a, len_compile b] <;> omega
  | .loop x y b, pc => by simp [Cmd.compile, Cmd.len, len_compile b] <;> omega
theorem step_straight (P : Program) (τ : ℕ → Bool) (pc w : ℕ) (s : St) (i : Instr)
    (hi : Straight i) (h : P[pc]? = some i) :
    P.step τ ⟨pc, s.mem, s.cur, false, w⟩ =
      ⟨pc + 1, (exec1 τ s i).1.mem, (exec1 τ s i).1.cur, false, w + (exec1 τ s i).2⟩ := by
  cases i <;> simp_all [Program.step, exec1, Straight] <;> omega
theorem step_jle (P : Program) (τ : ℕ → Bool) (pc w : ℕ) (mem : ℕ → ℕ) (cur x y tg : ℕ)
    (h : P[pc]? = some (.jle x y tg)) :
    P.step τ ⟨pc, mem, cur, false, w⟩ =
      ⟨if mem x ≤ mem y then tg else pc + 1, mem, cur, false,
        w + (1 + x.size + y.size + (mem x).size + (mem y).size + tg.size)⟩ := by
  simp [Program.step, h] <;> omega
theorem step_halt (P : Program) (τ : ℕ → Bool) (pc w : ℕ) (mem : ℕ → ℕ) (cur : ℕ)
    (h : P[pc]? = some .halt) :
    P.step τ ⟨pc, mem, cur, false, w⟩ = ⟨pc, mem, cur, true, w + 1⟩ := by
  simp [Program.step, h]
theorem iter_comp (f : State → State) (a b : ℕ) (x : State) :
    f^[a + b] x = f^[b] (f^[a] x) := by
  rw [Nat.add_comm, Function.iterate_add_apply]
theorem size_mono {m n : ℕ} (h : m ≤ n) : m.size ≤ n.size := Nat.size_le_size h
def Contains (P : Program) (pc : ℕ) (code : Program) : Prop :=
  ∀ i < code.length, P[pc + i]? = code[i]?
theorem compile_correct (P : Program) (τ : ℕ → Bool) (J : ℕ) {c : Cmd} {s t : St} {k : ℕ}
    (hex : Exec τ J c s t k) : c.WF → ∀ pc, Contains P pc (c.compile pc) →
      (pc + c.len).size ≤ J → ∀ w, ∃ T w',
        (P.step τ)^[T] ⟨pc, s.mem, s.cur, false, w⟩ = ⟨pc + c.len, t.mem, t.cur, false, w'⟩ ∧
          w' ≤ w + k := by
  induction hex with
  | skip s => intro _ pc _ _ w; exact ⟨0, w, by simp [Cmd.len], by omega⟩
  | @op i s hi =>
    intro _ pc hP _ w
    have h0 : P[pc]? = some i := by simpa [Cmd.compile] using hP 0 (by simp [Cmd.compile])
    refine ⟨1, w + (exec1 τ s i).2, ?_, le_rfl⟩
    simp only [Function.iterate_one, Cmd.len]
    rw [step_straight P τ pc w s i hi h0]
  | @seq a b s m t u v _ _ iha ihb =>
    intro hwf pc hP hJ w
    have la := len_compile a pc
    have lb := len_compile b (pc + a.len)
    have hPa : Contains P pc (a.compile pc) := by
      intro i hi
      have := hP i (by simp [Cmd.compile] <;> omega)
      rw [this]; simp [Cmd.compile, List.getElem?_append_left hi]
    have hPb : Contains P (pc + a.len) (b.compile (pc + a.len)) := by
      intro i hi
      have := hP (a.len + i) (by simp [Cmd.compile] <;> omega)
      rw [show pc + a.len + i = pc + (a.len + i) by omega, this]
      simp only [Cmd.compile]
      rw [List.getElem?_append_right (by omega)]; congr 1; omega
    have hJa : (pc + a.len).size ≤ J :=
      le_trans (size_mono (by simp [Cmd.len] <;> omega)) hJ
    have hJb : (pc + a.len + b.len).size ≤ J := by simpa [Cmd.len, Nat.add_assoc] using hJ
    obtain ⟨T1, w1, h1, hw1⟩ := iha hwf.1 pc hPa hJa w
    obtain ⟨T2, w2, h2, hw2⟩ := ihb hwf.2 (pc + a.len) hPb hJb w1
    refine ⟨T1 + T2, w2, ?_, by omega⟩
    rw [iter_comp, h1, h2]; simp [Cmd.len, Nat.add_assoc]
  | @iteT x y a b s t k hxy _ iha =>
    intro hwf pc hP hJ w
    have la := len_compile a (pc + b.len + 2)
    have lb := len_compile b (pc + 1)
    have h0 : P[pc]? = some (.jle x y (pc + b.len + 2)) := by
      simpa [Cmd.compile] using hP 0 (by simp [Cmd.compile])
    have hPa : Contains P (pc + b.len + 2) (a.compile (pc + b.len + 2)) := by
      intro i hi
      have := hP (b.len + 2 + i) (by simp [Cmd.compile] <;> omega)
      rw [show pc + b.len + 2 + i = pc + (b.len + 2 + i) by omega, this]
      simp only [Cmd.compile]
      rw [List.getElem?_append_right (by simp <;> omega)]; congr 1; simp <;> omega
    have hJa : (pc + b.len + 2 + a.len).size ≤ J := by
      refine le_trans (size_mono ?_) hJ; simp [Cmd.len] <;> omega
    obtain ⟨T1, w1, h1, hw1⟩ := iha hwf.1 _ hPa hJa
      (w + (1 + x.size + y.size + (s.mem x).size + (s.mem y).size + (pc + b.len + 2).size))
    have htg : (pc + b.len + 2).size ≤ J := le_trans (size_mono (by simp [Cmd.len] <;> omega)) hJ
    refine ⟨1 + T1, w1, ?_, ?_⟩
    · rw [iter_comp, Function.iterate_one, step_jle P τ pc w s.mem s.cur x y _ h0, if_pos hxy, h1]
      simp [Cmd.len] <;> omega
    · unfold jc; omega
  | @iteF x y a b s t k hxy _ ihb =>
    intro hwf pc hP hJ w
    have la := len_compile a (pc + b.len + 2)
    have lb := len_compile b (pc + 1)
    have h0 : P[pc]? = some (.jle x y (pc + b.len + 2)) := by
      simpa [Cmd.compile] using hP 0 (by simp [Cmd.compile])
    have h1' : P[pc + 1 + b.len]? = some (.jle 0 0 (pc + b.len + 2 + a.len)) := by
      have := hP (1 + b.len) (by simp [Cmd.compile] <;> omega)
      rw [show pc + 1 + b.len = pc + (1 + b.len) by omega, this]
      simp only [Cmd.compile]
      rw [List.getElem?_append_left (by simp <;> omega), List.getElem?_append_right (by simp <;> omega)]
      simp [lb, show 1 + b.len - (b.len + 1) = 0 by omega]
    have hPb : Contains P (pc + 1) (b.compile (pc + 1)) := by
      intro i hi
      have := hP (1 + i) (by simp [Cmd.compile] <;> omega)
      rw [show pc + 1 + i = pc + (1 + i) by omega, this]
      simp only [Cmd.compile]
      rw [List.getElem?_append_left (by simp <;> omega), List.getElem?_append_left (by simp <;> omega),
        List.getElem?_append_right (by simp <;> omega)]
      congr 1; simp <;> omega
    have hJb : (pc + 1 + b.len).size ≤ J := le_trans (size_mono (by simp [Cmd.len] <;> omega)) hJ
    have htg : (pc + b.len + 2).size ≤ J := le_trans (size_mono (by simp [Cmd.len] <;> omega)) hJ
    have htg2 : (pc + b.len + 2 + a.len).size ≤ J :=
      le_trans (size_mono (by simp [Cmd.len] <;> omega)) hJ
    obtain ⟨T1, w1, h1, hw1⟩ := ihb hwf.2 _ hPb hJb
      (w + (1 + x.size + y.size + (s.mem x).size + (s.mem y).size + (pc + b.len + 2).size))
    refine ⟨1 + T1 + 1, w1 + (1 + (0:ℕ).size + (0:ℕ).size + (t.mem 0).size + (t.mem 0).size +
      (pc + b.len + 2 + a.len).size), ?_, ?_⟩
    · rw [iter_comp, iter_comp, Function.iterate_one, step_jle P τ pc w s.mem s.cur x y _ h0,
        if_neg hxy, h1, step_jle P τ _ w1 t.mem t.cur 0 0 _ h1', if_pos le_rfl]
      simp [Cmd.len] <;> omega
    · unfold jc; omega
  | @loopE x y body s hxy =>
    intro hwf pc hP hJ w
    have h0 : P[pc]? = some (.jle x y (pc + body.len + 2)) := by
      simpa [Cmd.compile] using hP 0 (by simp [Cmd.compile] <;> omega)
    refine ⟨1, w + (1 + x.size + y.size + (s.mem x).size + (s.mem y).size +
      (pc + body.len + 2).size), ?_, ?_⟩
    · rw [Function.iterate_one, step_jle P τ pc w s.mem s.cur x y _ h0, if_pos hxy]
      simp only [Cmd.len, Nat.add_assoc]
    · have : (pc + body.len + 2).size ≤ J := by simpa only [Cmd.len, Nat.add_assoc] using hJ
      unfold jc; omega
  | @loopI x y body s m t k j hxy _ _ ihb ihl =>
    intro hwf pc hP hJ w
    have lb := len_compile body (pc + 1)
    have h0 : P[pc]? = some (.jle x y (pc + body.len + 2)) := by
      simpa [Cmd.compile] using hP 0 (by simp [Cmd.compile] <;> omega)
    have h1' : P[pc + 1 + body.len]? = some (.jle 0 0 pc) := by
      have := hP (1 + body.len) (by simp [Cmd.compile] <;> omega)
      rw [show pc + 1 + body.len = pc + (1 + body.len) by omega, this]
      simp only [Cmd.compile]
      rw [List.getElem?_append_right (by simp <;> omega)]
      simp [lb, show 1 + body.len - (body.len + 1) = 0 by omega]
    have hPb : Contains P (pc + 1) (body.compile (pc + 1)) := by
      intro i hi
      have := hP (1 + i) (by simp [Cmd.compile] <;> omega)
      rw [show pc + 1 + i = pc + (1 + i) by omega, this]
      simp only [Cmd.compile]
      rw [List.getElem?_append_left (by simp <;> omega), List.getElem?_append_right (by simp <;> omega)]
      congr 1; simp <;> omega
    have hJb : (pc + 1 + body.len).size ≤ J := le_trans (size_mono (by simp [Cmd.len] <;> omega)) hJ
    have htg : (pc + body.len + 2).size ≤ J := le_trans (size_mono (by simp [Cmd.len] <;> omega)) hJ
    have htg0 : pc.size ≤ J := le_trans (size_mono (by omega)) hJ
    obtain ⟨T1, w1, h1, hw1⟩ := ihb hwf _ hPb hJb
      (w + (1 + x.size + y.size + (s.mem x).size + (s.mem y).size + (pc + body.len + 2).size))
    obtain ⟨T2, w2, h2, hw2⟩ := ihl hwf pc hP hJ
      (w1 + (1 + (0:ℕ).size + (0:ℕ).size + (m.mem 0).size + (m.mem 0).size + pc.size))
    refine ⟨1 + T1 + 1 + T2, w2, ?_, ?_⟩
    · rw [iter_comp, iter_comp, iter_comp, Function.iterate_one,
        step_jle P τ pc w s.mem s.cur x y _ h0, if_neg hxy, h1,
        step_jle P τ _ w1 m.mem m.cur 0 0 _ h1', if_pos le_rfl, h2]
    · unfold jc at *; omega
  | mono _ hk ih =>
    intro hwf pc hP hJ w
    obtain ⟨T, w', h, hw⟩ := ih hwf pc hP hJ w
    exact ⟨T, w', h, by omega⟩
theorem run_fix (P : Program) (mem : ℕ → ℕ) (τ : ℕ → Bool) (T0 n : ℕ)
    (h : (SoftmaxAttnFD.run P mem τ T0).halted = true) :
    SoftmaxAttnFD.run P mem τ (T0 + n) = SoftmaxAttnFD.run P mem τ T0 := by
  unfold SoftmaxAttnFD.run at *
  rw [iter_comp]
  apply Function.iterate_fixed
  simp [Program.step, h]
end LProof
open LProof in
theorem program_correct_proof (c : Cmd) (hwf : c.WF) (τ : ℕ → Bool) (J : ℕ)
    (hJ : (c.len + 1).size ≤ J) (mem : ℕ → ℕ) (t : St) (k : ℕ)
    (hex : Exec τ J c ⟨mem, 0⟩ t k) :
    (∃ T, (SoftmaxAttnFD.run c.program mem τ T).halted = true) ∧
      SoftmaxAttnFD.cost c.program mem τ ≤ ((k + 1 : ℕ) : ENNReal) ∧
      SoftmaxAttnFD.final c.program mem τ = t.mem := by
  classical
  have lc := len_compile c 0
  have hP : Contains c.program 0 (c.compile 0) := by
    intro i hi
    simp only [Cmd.program, Nat.zero_add]
    rw [List.getElem?_append_left hi]
  have hJ' : (0 + c.len).size ≤ J := le_trans (size_mono (by omega)) hJ
  obtain ⟨T, w', h1, hw⟩ := compile_correct c.program τ J hex hwf 0 hP hJ' 0
  have hh : c.program[c.len]? = some .halt := by
    simp [Cmd.program, lc]
  have hrun : SoftmaxAttnFD.run c.program mem τ (T + 1) =
      ⟨c.len, t.mem, t.cur, true, w' + 1⟩ := by
    unfold SoftmaxAttnFD.run
    rw [iter_comp, Function.iterate_one]
    have : State.init mem = ⟨0, mem, 0, false, 0⟩ := rfl
    rw [this, h1, Nat.zero_add, step_halt _ τ _ _ _ _ hh]
  have hex' : ∃ T, (SoftmaxAttnFD.run c.program mem τ T).halted = true :=
    ⟨T + 1, by rw [hrun]⟩
  have hfind : SoftmaxAttnFD.run c.program mem τ (Nat.find hex') =
      ⟨c.len, t.mem, t.cur, true, w' + 1⟩ := by
    have hle : Nat.find hex' ≤ T + 1 := Nat.find_min' hex' (by rw [hrun])
    have := run_fix c.program mem τ (Nat.find hex') (T + 1 - Nat.find hex') (Nat.find_spec hex')
    rw [show Nat.find hex' + (T + 1 - Nat.find hex') = T + 1 by omega, hrun] at this
    exact this.symm
  refine ⟨hex', ?_, ?_⟩
  · unfold SoftmaxAttnFD.cost
    rw [dif_pos hex', hfind]
    exact_mod_cast (by omega : w' + 1 ≤ k + 1)
  · unfold SoftmaxAttnFD.final
    rw [dif_pos hex', hfind]
theorem Exec.seq2 {τ : ℕ → Bool} {J : ℕ} {a b : Cmd} {s m t : St} {u v : ℕ}
    (ha : Exec τ J a s m u) (hb : Exec τ J b m t v) : Exec τ J (.seq a b) s t (u + v) :=
  Exec.seq ha hb
theorem Exec.seqs_cons {τ : ℕ → Bool} {J : ℕ} {c : Cmd} {cs : List Cmd} {s m t : St} {u v : ℕ}
    (ha : Exec τ J c s m u) (hb : Exec τ J (Cmd.seqs cs) m t v) :
    Exec τ J (Cmd.seqs (c :: cs)) s t (u + v) :=
  Exec.seq ha hb
theorem Exec.seqs_nil {τ : ℕ → Bool} {J : ℕ} (s : St) : Exec τ J (Cmd.seqs []) s s 0 :=
  Exec.skip s
theorem Cmd.WF_seqs {cs : List Cmd} (h : ∀ c ∈ cs, c.WF) : (Cmd.seqs cs).WF := by
  induction cs with
  | nil => trivial
  | cons c cs ih => exact ⟨h c (by simp), ih (fun c' hc' => h c' (by simp [hc']))⟩
end HSK.RAM

end

section
open HSElemKernel
namespace HSK
theorem K_foldl_inv {α β : Type} (f : β → α → β) (P : β → Prop) :
    ∀ (S : List α) (b : β), (∀ b, ∀ a ∈ S, P b → P (f b a)) → P b → P (S.foldl f b)
  | [], _, _, hb => hb
  | a :: S, b, h, hb =>
      K_foldl_inv f P S (f b a) (fun b' a' ha' => h b' a' (List.mem_cons_of_mem _ ha'))
        (h b a (by simp) hb)
theorem K_sum_le_mul {α : Type} (g : α → ℕ) (c : ℕ) :
    ∀ (L : List α), (∀ a ∈ L, g a ≤ c) → (L.map g).sum ≤ L.length * c
  | [], _ => by simp
  | a :: L, h => by
    have h1 := h a (by simp)
    have h2 := K_sum_le_mul g c L (fun b hb => h b (List.mem_cons_of_mem _ hb))
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [Nat.succ_mul]; omega
theorem K_le_sum_of_mem {α : Type} (g : α → ℕ) :
    ∀ (L : List α) (a : α), a ∈ L → g a ≤ (L.map g).sum
  | [], _, h => by simp at h
  | b :: L, a, h => by
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := K_le_sum_of_mem g L a h; omega
theorem K_sum_filter {α : Type} (g : α → ℕ) (p : α → Bool) :
    ∀ (L : List α), (L.map g).sum =
      ((L.filter p).map g).sum + ((L.filter fun x => !p x).map g).sum
  | [] => by simp
  | a :: L => by
    have := K_sum_filter g p L
    by_cases h : p a = true
    · simp [h, this]; omega
    · simp [h, this]; omega
theorem K_card_le_one_of_nodup {L : List (List ℕ)} (hL : (L.map List.toFinset).Nodup)
    (T : Finset ℕ) : (L.filter fun B => decide (B.toFinset = T)).length ≤ 1 := by
  have hnd : ((L.filter fun B => decide (B.toFinset = T)).map List.toFinset).Nodup := by
    refine List.Nodup.sublist ?_ hL
    exact (List.filter_sublist).map _
  have hsub : ((L.filter fun B => decide (B.toFinset = T)).map List.toFinset).toFinset ⊆ {T} := by
    intro s hs
    simp only [List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq] at hs
    obtain ⟨B, ⟨_, hB⟩, rfl⟩ := hs
    simp [hB]
  have := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnd, List.length_map] at this
  simpa using this
theorem gpStep_pos {st : List ℕ × ℕ} {A : List ℕ} (h : ∀ x ∈ A, x ∉ st.1) :
    gpStep st A = (st.1 ++ A, st.2 + 1) := by
  simp only [gpStep]
  rw [if_pos]
  simpa using h
theorem gpStep_neg {st : List ℕ × ℕ} {A : List ℕ} (h : ¬ ∀ x ∈ A, x ∉ st.1) :
    gpStep st A = st := by
  simp only [gpStep]
  rw [if_neg]
  simpa using h
theorem gp_mono (S : List (List ℕ)) (st : List ℕ × ℕ) :
    ∀ x ∈ st.1, x ∈ (S.foldl gpStep st).1 := by
  intro x hx
  refine K_foldl_inv gpStep (fun b => x ∈ b.1) S st ?_ hx
  intro b a _ hb
  by_cases h : ∀ y ∈ a, y ∉ b.1
  · rw [gpStep_pos h]; simp [hb]
  · rw [gpStep_neg h]; exact hb
theorem gp_hit : ∀ (S : List (List ℕ)) (st : List ℕ × ℕ),
    ∀ A ∈ S, A = [] ∨ ∃ x ∈ A, x ∈ (S.foldl gpStep st).1
  | [], _, A, hA => by simp at hA
  | B :: S, st, A, hA => by
    rw [List.foldl_cons]
    rcases List.mem_cons.1 hA with rfl | hA
    · by_cases h : ∀ y ∈ A, y ∉ st.1
      · rw [gpStep_pos h]
        rcases A with _ | ⟨a, A⟩
        · exact Or.inl rfl
        · right
          exact ⟨a, by simp, gp_mono S _ a (by simp)⟩
      · right
        push Not at h
        obtain ⟨y, hyA, hy⟩ := h
        rw [gpStep_neg (by push Not; exact ⟨y, hyA, hy⟩)]
        exact ⟨y, hyA, gp_mono S _ y hy⟩
    · exact gp_hit S _ A hA
theorem gp_inv (d : ℕ) (S : List (List ℕ)) (hS : ∀ A ∈ S, A.Nodup ∧ A.length ≤ d) :
    (S.foldl gpStep ([], 0)).1.length ≤ d * (S.foldl gpStep ([], 0)).2 ∧
      (S.foldl gpStep ([], 0)).1.Nodup := by
  refine K_foldl_inv gpStep (fun b => b.1.length ≤ d * b.2 ∧ b.1.Nodup) S ([], 0) ?_ (by simp)
  intro b a ha hb
  by_cases h : ∀ y ∈ a, y ∉ b.1
  · rw [gpStep_pos h]
    refine ⟨?_, ?_⟩
    · simp only [List.length_append]
      have := (hS a ha).2
      rw [Nat.mul_succ]; omega
    · rw [List.nodup_append]
      exact ⟨hb.2, (hS a ha).1, fun x hx y hy hxy => h y hy (hxy ▸ hx)⟩
  · rw [gpStep_neg h]; exact hb
theorem gp_count (S : List (List ℕ)) (Z : Finset ℕ) (hZ : ∀ A ∈ S, ∃ x ∈ A, x ∈ Z) :
    (S.foldl gpStep ([], 0)).2 ≤ (Z.filter fun x => x ∈ (S.foldl gpStep ([], 0)).1).card := by
  refine K_foldl_inv gpStep (fun b => b.2 ≤ (Z.filter fun x => x ∈ b.1).card) S ([], 0) ?_
    (by simp)
  intro b a ha hb
  by_cases h : ∀ y ∈ a, y ∉ b.1
  · rw [gpStep_pos h]
    obtain ⟨x, hxa, hxZ⟩ := hZ a ha
    have hsub : insert x (Z.filter fun y => y ∈ b.1) ⊆ Z.filter fun y => y ∈ (b.1 ++ a) := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_filter, List.mem_append] at hy ⊢
      rcases hy with rfl | ⟨h1, h2⟩
      · exact ⟨hxZ, Or.inr hxa⟩
      · exact ⟨h1, Or.inl h2⟩
    have hx : x ∉ Z.filter fun y => y ∈ b.1 := by
      simp only [Finset.mem_filter, not_and]
      intro _; exact h x hxa
    have := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hx] at this
    simp only
    omega
  · rw [gpStep_neg h]; exact hb
theorem gpack_spec (d : ℕ) (S : List (List ℕ)) (hS : goodL d S) :
    (∀ A ∈ S, A = [] ∨ ∃ x ∈ A, x ∈ (gpack S).1) ∧
      (gpack S).1.length ≤ d * (gpack S).2 ∧ (gpack S).1.Nodup ∧
      (∀ k, k < (gpack S).2 → ¬ yesL S k) := by
  have hinv := gp_inv d S hS.1
  refine ⟨fun A hA => gp_hit S _ A hA, hinv.1, hinv.2, ?_⟩
  rintro k hk ⟨Z, hZk, hZ⟩
  have h1 := gp_count S Z hZ
  have h2 := Finset.card_filter_le Z (fun x => x ∈ (S.foldl gpStep ([], 0)).1)
  unfold gpack at hk
  omega
theorem relabel_eq (S : List (List ℕ)) :
    relabel S = (S.map fun A => A.map fun x => (S.flatten.dedup).idxOf x,
      (S.flatten.dedup).length) := rfl
theorem K_mem_U {S : List (List ℕ)} {A : List ℕ} (hA : A ∈ S) {x : ℕ} (hx : x ∈ A) :
    x ∈ S.flatten.dedup := by
  rw [List.mem_dedup, List.mem_flatten]; exact ⟨A, hA, hx⟩
theorem K_idx_inj {U : List ℕ} {x y : ℕ} (hx : x ∈ U) (h : U.idxOf x = U.idxOf y) : x = y :=
  (List.idxOf_inj hx).1 h
theorem relabel_spec (d : ℕ) (S : List (List ℕ)) (hS : goodL d S) :
    goodL d (relabel S).1 ∧ (∀ A ∈ (relabel S).1, ∀ x ∈ A, x < (relabel S).2) ∧
      (relabel S).2 ≤ (S.map List.length).sum ∧ (∀ k, yesL S k ↔ yesL (relabel S).1 k) ∧
      (relabel S).1.length = S.length ∧ ([] ∈ (relabel S).1 ↔ [] ∈ S) ∧
      ((relabel S).1.map List.length).sum = (S.map List.length).sum := by
  rw [relabel_eq]
  set U := S.flatten.dedup with hU
  set f : ℕ → ℕ := fun x => U.idxOf x with hf
  have hinj : ∀ x ∈ U, ∀ y ∈ U, f x = f y → x = y := fun x hx y _ h => K_idx_inj hx h
  have hlenA : ∀ A : List ℕ, (A.map f).length = A.length := fun A => List.length_map _
  have hsum : ((S.map fun A => A.map f).map List.length).sum = (S.map List.length).sum := by
    rw [List.map_map]; congr 1; apply List.map_congr_left; intro A _; simp
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, hsum⟩
  · intro A' hA'
    obtain ⟨A, hA, rfl⟩ := List.mem_map.1 hA'
    refine ⟨?_, by rw [hlenA]; exact (hS.1 A hA).2⟩
    exact List.Nodup.map_on (fun x hx y hy h => hinj x (K_mem_U hA hx) y (K_mem_U hA hy) h)
      (hS.1 A hA).1
  · rw [List.map_map]
    have : (List.toFinset ∘ fun A : List ℕ => A.map f) = fun A : List ℕ => (A.toFinset).image f := by
      funext A; ext y; simp
    have h2 : S.map (fun A : List ℕ => (A.toFinset).image f) =
        (S.map List.toFinset).map (fun s => s.image f) := by rw [List.map_map]; rfl
    rw [this, h2]
    refine List.Nodup.map_on ?_ hS.2
    intro s hs t ht hst
    obtain ⟨A, hA, rfl⟩ := List.mem_map.1 hs
    obtain ⟨B, hB, rfl⟩ := List.mem_map.1 ht
    have key : ∀ A ∈ S, ∀ B ∈ S, A.toFinset.image f ⊆ B.toFinset.image f →
        A.toFinset ⊆ B.toFinset := by
      intro A hA B hB h x hx
      have : f x ∈ B.toFinset.image f := h (Finset.mem_image_of_mem f hx)
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.1 this
      rw [List.mem_toFinset] at hx hy
      have := hinj y (K_mem_U hB hy) x (K_mem_U hA hx) hyx
      rw [List.mem_toFinset]; exact this ▸ hy
    exact Finset.Subset.antisymm (key A hA B hB hst.le) (key B hB A hA hst.ge)
  · intro A' hA' y hy
    obtain ⟨A, hA, rfl⟩ := List.mem_map.1 hA'
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    exact List.idxOf_lt_length_of_mem (K_mem_U hA hx)
  · calc U.length ≤ S.flatten.length := List.dedup_sublist _ |>.length_le
      _ = (S.map List.length).sum := List.length_flatten
  · intro k
    constructor
    · rintro ⟨Z, hZk, hZ⟩
      refine ⟨Z.image f, Finset.card_image_le.trans hZk, ?_⟩
      intro A' hA'
      obtain ⟨A, hA, rfl⟩ := List.mem_map.1 hA'
      obtain ⟨x, hx, hxZ⟩ := hZ A hA
      exact ⟨f x, List.mem_map_of_mem hx, Finset.mem_image_of_mem f hxZ⟩
    · rintro ⟨Z', hZk, hZ'⟩
      refine ⟨U.toFinset.filter fun x => f x ∈ Z', ?_, ?_⟩
      · refine le_trans (Finset.card_le_card_of_injOn f ?_ ?_) hZk
        · intro x hx
          exact (Finset.mem_filter.1 hx).2
        · intro x hx y hy h
          have hx' := (Finset.mem_filter.1 hx).1
          have hy' := (Finset.mem_filter.1 hy).1
          rw [List.mem_toFinset] at hx' hy'
          exact hinj x hx' y hy' h
      · intro A hA
        obtain ⟨y, hy, hyZ⟩ := hZ' (A.map f) (List.mem_map_of_mem hA)
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
        exact ⟨x, hx, Finset.mem_filter.2 ⟨List.mem_toFinset.2 (K_mem_U hA hx), hyZ⟩⟩
  · exact List.length_map _
  · constructor
    · intro h
      obtain ⟨A, hA, hA0⟩ := List.mem_map.1 h
      rw [List.map_eq_nil_iff] at hA0
      exact hA0 ▸ hA
    · intro h
      exact List.mem_map.2 ⟨[], h, rfl⟩
theorem Lraw_eq (a : ℕ) (c : List ℕ) (X : ℕ) (hX : (a :: c).length ≤ X) :
    Lraw (a :: c) X = c ++ List.replicate (X - (a :: c).length) 0 := by
  simp only [List.length_cons] at hX ⊢
  apply List.ext_getElem
  · simp [Lraw]; omega
  · intro i h1 h2
    simp only [Lraw, List.getElem_map, List.getElem_range, List.getD_cons_succ]
    rw [List.getElem_append]
    split_ifs with h
    · simp [List.getD_eq_getElem?_getD, h]
    · simp [List.getD_eq_getElem?_getD]
      rw [List.getElem?_eq_none (by omega)]
      rfl
theorem parse_flat : ∀ (L : List (List ℕ)) (z : List ℕ),
    parseBlocks L.length (L.flatMap (fun l => l.length :: l) ++ z) = L
  | [], z => by simp [parseBlocks]
  | l :: L, z => by
    simp only [List.length_cons, List.flatMap_cons, List.cons_append, List.append_assoc,
      parseBlocks]
    rw [List.take_left', List.drop_left', parse_flat L z] <;> rfl
theorem parse_spec (d : ℕ) (I : HSInstance) (c : List ℕ) (hI : IsDHS d I) (hc : IsInstCode I c)
    (X : ℕ) (hX : c.length ≤ X) :
    (Lraw c X).getD 1 0 = I.k ∧
      goodL d (parseBlocks ((Lraw c X).getD 0 0) ((Lraw c X).drop 2)) ∧
      (IsYes I ↔ yesL (parseBlocks ((Lraw c X).getD 0 0) ((Lraw c X).drop 2)) I.k) ∧
      ((parseBlocks ((Lraw c X).getD 0 0) ((Lraw c X).drop 2)).map List.length).sum ≤ X := by
  obtain ⟨L, hnd, hfnd, hS, rfl⟩ := hc
  set L' : List (List ℕ) := L.map (List.map Fin.val) with hL'
  have hbody : L.flatMap (fun l => l.length :: l.map Fin.val) =
      L'.flatMap (fun l => l.length :: l) := by
    rw [hL', List.flatMap_map]; simp
  have hLr : Lraw ([I.n, L.length, I.k] ++ L.flatMap (fun l => l.length :: l.map Fin.val)) X =
      L'.length :: I.k :: (L'.flatMap (fun l => l.length :: l) ++
        List.replicate (X - ([I.n, L.length, I.k] ++
          L.flatMap (fun l => l.length :: l.map Fin.val)).length) 0) := by
    have := Lraw_eq I.n (L.length :: I.k :: L.flatMap (fun l => l.length :: l.map Fin.val)) X
      (by simpa using hX)
    simp only [List.cons_append, List.nil_append]
    rw [this, hbody]
    simp [hL']
  rw [hLr]
  simp only [List.getD_cons_succ, List.getD_cons_zero, List.drop_succ_cons, List.drop_zero]
  rw [parse_flat]
  have hmemS : ∀ l ∈ L, l.toFinset ∈ I.S := by
    intro l hl; rw [← hS, List.mem_toFinset]; exact List.mem_map_of_mem hl
  refine ⟨trivial, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro A' hA'
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hA'
    refine ⟨(hnd l hl).map Fin.val_injective, ?_⟩
    rw [List.length_map, ← List.toFinset_card_of_nodup (hnd l hl)]
    exact hI _ (hmemS l hl)
  · have h2 : L'.map List.toFinset = (L.map List.toFinset).map (fun s => s.image Fin.val) := by
      rw [hL', List.map_map, List.map_map]
      congr 1; funext l; ext y; simp
    rw [h2]
    exact hfnd.map (Finset.image_injective Fin.val_injective)
  · constructor
    · rintro ⟨Z, hZk, hZ⟩
      refine ⟨Z.image Fin.val, Finset.card_image_le.trans hZk, ?_⟩
      intro A' hA'
      obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hA'
      obtain ⟨x, hx⟩ := hZ _ (hmemS l hl)
      rw [Finset.mem_inter, List.mem_toFinset] at hx
      exact ⟨x.val, List.mem_map_of_mem hx.2, Finset.mem_image_of_mem _ hx.1⟩
    · rintro ⟨Z', hZk, hZ'⟩
      refine ⟨Finset.univ.filter fun x : Fin I.n => x.val ∈ Z', ?_, ?_⟩
      · refine le_trans (Finset.card_le_card_of_injOn Fin.val ?_ ?_) hZk
        · intro x hx; exact (Finset.mem_filter.1 hx).2
        · intro x _ y _ h; exact Fin.val_injective h
      · intro A hA
        rw [← hS, List.mem_toFinset] at hA
        obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hA
        obtain ⟨y, hy, hyZ⟩ := hZ' (l.map Fin.val) (List.mem_map_of_mem hl)
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
        exact ⟨x, Finset.mem_inter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hyZ⟩,
          List.mem_toFinset.2 hx⟩⟩
  · refine le_trans ?_ hX
    have : (L'.map List.length).sum ≤ (L'.flatMap (fun l => l.length :: l)).length := by
      rw [List.length_flatMap]
      apply List.sum_le_sum
      intro l _; simp
    rw [List.length_append, hbody]
    simp only [List.length_cons, List.length_nil] at this ⊢
    omega
theorem sub_iff (C B : List ℕ) : sub C B = true ↔ ∀ x ∈ C, x ∈ B := by
  simp [sub]
theorem mem_petal (C B : List ℕ) (x : ℕ) : x ∈ petal C B ↔ x ∈ B ∧ x ∉ C := by
  simp [petal]
theorem packStep_cases (C : List ℕ) (st : List ℕ × ℕ) (B : List ℕ) :
    (sub C B = true ∧ sub B C = false ∧ (∀ x ∈ petal C B, x ∉ st.1) ∧
        packStep C st B = (st.1 ++ petal C B, st.2 + 1)) ∨
      (¬ (sub C B = true ∧ sub B C = false ∧ (∀ x ∈ petal C B, x ∉ st.1)) ∧
        packStep C st B = st) := by
  by_cases h : (sub C B && !(sub B C) && (petal C B).all (fun x => decide (x ∉ st.1))) = true
  · left
    have h' := h
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, decide_eq_true_eq] at h'
    refine ⟨h'.1.1, h'.1.2, h'.2, ?_⟩
    unfold packStep; rw [if_pos h]
  · right
    refine ⟨?_, ?_⟩
    · rintro ⟨h1, h2, h3⟩
      apply h
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, decide_eq_true_eq]
      exact ⟨⟨h1, h2⟩, h3⟩
    · unfold packStep; rw [if_neg h]
theorem pack_mono (C : List ℕ) (S : List (List ℕ)) (st : List ℕ × ℕ) :
    ∀ x ∈ st.1, x ∈ (S.foldl (packStep C) st).1 := by
  intro x hx
  refine K_foldl_inv (packStep C) (fun b => x ∈ b.1) S st ?_ hx
  intro b a _ hb
  rcases packStep_cases C b a with ⟨_, _, _, h⟩ | ⟨_, h⟩
  · rw [h]; simp [hb]
  · rw [h]; exact hb
theorem pack_notC (C : List ℕ) (S : List (List ℕ)) :
    ∀ x ∈ (S.foldl (packStep C) ([], 0)).1, x ∉ C := by
  refine K_foldl_inv (packStep C) (fun b => ∀ x ∈ b.1, x ∉ C) S ([], 0) ?_ (by simp)
  intro b a _ hb
  rcases packStep_cases C b a with ⟨_, _, _, h⟩ | ⟨_, h⟩
  · rw [h]
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact hb x hx
    · exact ((mem_petal C a x).1 hx).2
  · rw [h]; exact hb
theorem pack_len (d : ℕ) (C : List ℕ) (S : List (List ℕ)) (hS : ∀ B ∈ S, B.length ≤ d) :
    (S.foldl (packStep C) ([], 0)).1.length ≤ d * (S.foldl (packStep C) ([], 0)).2 := by
  refine K_foldl_inv (packStep C) (fun b => b.1.length ≤ d * b.2) S ([], 0) ?_ (by simp)
  intro b a ha hb
  rcases packStep_cases C b a with ⟨_, _, _, h⟩ | ⟨_, h⟩
  · rw [h]
    simp only [List.length_append]
    have h1 : (petal C a).length ≤ a.length := List.length_filter_le _ _
    have := hS a ha
    rw [Nat.mul_succ]; omega
  · rw [h]; exact hb
theorem pack_count (C : List ℕ) (S : List (List ℕ)) (Z : Finset ℕ) (hC : ∀ x ∈ C, x ∉ Z)
    (hZ : ∀ A ∈ S, ∃ x ∈ A, x ∈ Z) :
    (S.foldl (packStep C) ([], 0)).2 ≤
      (Z.filter fun x => x ∈ (S.foldl (packStep C) ([], 0)).1).card := by
  refine K_foldl_inv (packStep C) (fun b => b.2 ≤ (Z.filter fun x => x ∈ b.1).card) S ([], 0) ?_
    (by simp)
  intro b a ha hb
  rcases packStep_cases C b a with ⟨_, _, hdis, h⟩ | ⟨_, h⟩
  · rw [h]
    obtain ⟨x, hxa, hxZ⟩ := hZ a ha
    have hxp : x ∈ petal C a := (mem_petal C a x).2 ⟨hxa, fun hxC => hC x hxC hxZ⟩
    have hsub : insert x (Z.filter fun y => y ∈ b.1) ⊆
        Z.filter fun y => y ∈ (b.1 ++ petal C a) := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_filter, List.mem_append] at hy ⊢
      rcases hy with rfl | ⟨h1, h2⟩
      · exact ⟨hxZ, Or.inr hxp⟩
      · exact ⟨h1, Or.inl h2⟩
    have hx : x ∉ Z.filter fun y => y ∈ b.1 := by
      simp only [Finset.mem_filter, not_and]
      intro _; exact hdis x hxp
    have := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hx] at this
    simp only
    omega
  · rw [h]; exact hb
theorem pack_hit (C : List ℕ) : ∀ (S : List (List ℕ)) (st : List ℕ × ℕ),
    ∀ B ∈ S, sub C B = true → sub B C = false →
      ∃ x ∈ petal C B, x ∈ (S.foldl (packStep C) st).1
  | [], _, B, hB, _, _ => by simp at hB
  | A :: S, st, B, hB, h1, h2 => by
    rw [List.foldl_cons]
    rcases List.mem_cons.1 hB with rfl | hB
    · rcases packStep_cases C st B with ⟨_, _, _, h⟩ | ⟨hn, h⟩
      · rw [h]
        have : ¬ ∀ x ∈ B, x ∈ C := by
          intro hall; rw [← sub_iff] at hall; rw [hall] at h2; exact Bool.noConfusion h2
        push Not at this
        obtain ⟨x, hxB, hxC⟩ := this
        exact ⟨x, (mem_petal C B x).2 ⟨hxB, hxC⟩, pack_mono C S _ x (by simp [mem_petal, hxB, hxC])⟩
      · have : ¬ ∀ x ∈ petal C B, x ∉ st.1 := fun h3 => hn ⟨h1, h2, h3⟩
        push Not at this
        obtain ⟨x, hx, hxs⟩ := this
        rw [h]
        exact ⟨x, hx, pack_mono C S _ x hxs⟩
    · exact pack_hit C S _ B hB h1 h2
theorem pack_exists (C : List ℕ) (S : List (List ℕ)) (h : 0 < packCount C S) :
    ∃ B ∈ S, sub C B = true ∧ sub B C = false := by
  have := K_foldl_inv (packStep C) (fun b => b.2 = 0 ∨ ∃ B ∈ S, sub C B = true ∧ sub B C = false)
    S ([], 0) ?_ (Or.inl rfl)
  · rcases this with h0 | h0
    · unfold packCount at h; omega
    · exact h0
  · intro b a ha hb
    rcases packStep_cases C b a with ⟨h1, h2, _, h⟩ | ⟨_, h⟩
    · right; exact ⟨a, ha, h1, h2⟩
    · rw [h]; exact hb
theorem mem_cands {d : ℕ} {S : List (List ℕ)} {C : List ℕ} :
    C ∈ cands d S ↔ ∃ A ∈ S, A.length ≤ d ∧ C.Sublist A ∧ C.length < d := by
  unfold cands
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨A, hA, hC⟩
    split_ifs at hC with h
    · simp only [List.mem_filter, List.mem_sublists, decide_eq_true_eq] at hC
      exact ⟨A, hA, h, hC.1, hC.2⟩
    · simp at hC
  · rintro ⟨A, hA, h, h1, h2⟩
    refine ⟨A, hA, ?_⟩
    rw [if_pos h]
    simp only [List.mem_filter, List.mem_sublists, decide_eq_true_eq]
    exact ⟨h1, h2⟩
def NoFire (d k : ℕ) (S : List (List ℕ)) : Prop :=
  (cands d S).find? (fun C => decide (k + 1 ≤ packCount C S)) = none
theorem kstep_none {d k : ℕ} {S : List (List ℕ)} (h : NoFire d k S) : kstep d k S = S := by
  unfold NoFire at h
  unfold kstep; rw [h]
theorem kstep_some {d k : ℕ} {S : List (List ℕ)} {C : List ℕ}
    (h : (cands d S).find? (fun C => decide (k + 1 ≤ packCount C S)) = some C) :
    kstep d k S = S.filter (fun B => !(sub C B)) ++ [C] := by
  unfold kstep; rw [h]
theorem pot_eq (S : List (List ℕ)) : pot S = (S.map List.length).sum + S.length := by
  unfold pot
  induction S with
  | nil => simp
  | cons A S ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega
theorem kstep_fire (d k : ℕ) (S : List (List ℕ)) (hS : goodL d S) (C : List ℕ)
    (h : (cands d S).find? (fun C => decide (k + 1 ≤ packCount C S)) = some C) :
    goodL d (kstep d k S) ∧ (yesL S k ↔ yesL (kstep d k S) k) ∧
      ((kstep d k S).map List.length).sum ≤ (S.map List.length).sum ∧
      pot (kstep d k S) < pot S := by
  rw [kstep_some h]
  have hCc : C ∈ cands d S := List.mem_of_find?_eq_some h
  have hCk : k + 1 ≤ packCount C S := by simpa using List.find?_some h
  obtain ⟨A0, hA0, hA0d, hCA, hCd⟩ := mem_cands.1 hCc
  have hCnd : C.Nodup := (hS.1 A0 hA0).1.sublist hCA
  obtain ⟨B, hB, hB1, hB2⟩ := pack_exists C S (by omega)
  have hBnd := (hS.1 B hB).1
  have hCB : C.length < B.length := by
    rw [← List.toFinset_card_of_nodup hCnd, ← List.toFinset_card_of_nodup hBnd]
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · have : ¬ ∀ x ∈ B, x ∈ C := by
        intro hall; rw [← sub_iff] at hall; rw [hall] at hB2; exact Bool.noConfusion hB2
      push Not at this
      obtain ⟨x, hxB, hxC⟩ := this
      exact ⟨x, List.mem_toFinset.2 hxB, by simpa using hxC⟩
    · intro x hx
      rw [List.mem_toFinset] at hx ⊢
      exact (sub_iff C B).1 hB1 x hx
  have hsplit : ∀ g : List ℕ → ℕ, g C ≤ g B →
      ((S.filter (fun B => !(sub C B)) ++ [C]).map g).sum + (g B - g C) ≤ (S.map g).sum := by
    intro g hg
    have h1 := K_sum_filter g (fun B => !(sub C B)) S
    have h2 : g B ≤ ((S.filter fun x => !!(sub C x)).map g).sum := by
      apply K_le_sum_of_mem
      simp [hB, hB1]
    simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil]
    omega
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro A hA
    rcases List.mem_append.1 hA with hA | hA
    · exact hS.1 A (List.mem_of_mem_filter hA)
    · rw [List.mem_singleton] at hA; subst hA; exact ⟨hCnd, hCd.le⟩
  · rw [List.map_append, List.nodup_append]
    refine ⟨hS.2.sublist (List.filter_sublist.map _), by simp, ?_⟩
    intro a ha b hb hab
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb; subst hb
    obtain ⟨B', hB', rfl⟩ := List.mem_map.1 ha
    rw [List.mem_filter] at hB'
    have : sub C B' = true := by
      rw [sub_iff]; intro x hx
      rw [← List.mem_toFinset, hab, List.mem_toFinset]; exact hx
    simp [this] at hB'
  · constructor
    · rintro ⟨Z, hZk, hZ⟩
      have hZC : ∃ x ∈ C, x ∈ Z := by
        by_contra hcon
        push Not at hcon
        have h1 := pack_count C S Z hcon hZ
        have h2 := Finset.card_filter_le Z (fun x => x ∈ (S.foldl (packStep C) ([], 0)).1)
        unfold packCount at hCk
        omega
      refine ⟨Z, hZk, ?_⟩
      intro A hA
      rcases List.mem_append.1 hA with hA | hA
      · exact hZ A (List.mem_of_mem_filter hA)
      · rw [List.mem_singleton] at hA; subst hA; exact hZC
    · rintro ⟨Z, hZk, hZ⟩
      refine ⟨Z, hZk, ?_⟩
      intro A hA
      by_cases hs : sub C A = true
      · obtain ⟨x, hx, hxZ⟩ := hZ C (by simp)
        exact ⟨x, (sub_iff C A).1 hs x hx, hxZ⟩
      · exact hZ A (List.mem_append_left _ (List.mem_filter.2 ⟨hA, by simpa using hs⟩))
  · have := hsplit List.length hCB.le
    omega
  · rw [pot_eq, pot_eq]
    have h1 := hsplit List.length hCB.le
    have h2 := hsplit (fun _ => 1) le_rfl
    simp only [List.map_const', List.sum_replicate, smul_eq_mul, mul_one] at h2
    have h3 : (S.filter (fun B => !(sub C B)) ++ [C]).length =
        ((S.filter (fun B => !(sub C B)) ++ [C]).map fun _ => (1 : ℕ)).sum := by simp
    omega
theorem nofire_nil (d k : ℕ) : NoFire d k [] := by
  simp [NoFire, cands]
theorem kiter (d k : ℕ) (S : List (List ℕ)) (hS : goodL d S) : ∀ n : ℕ,
    goodL d ((kstep d k)^[n] S) ∧ (yesL S k ↔ yesL ((kstep d k)^[n] S) k) ∧
      (((kstep d k)^[n] S).map List.length).sum ≤ (S.map List.length).sum ∧
      (NoFire d k ((kstep d k)^[n] S) ∨ pot ((kstep d k)^[n] S) + n ≤ pot S)
  | 0 => ⟨hS, Iff.rfl, le_rfl, Or.inr (by simp)⟩
  | n + 1 => by
    obtain ⟨h1, h2, h3, h4⟩ := kiter d k S hS n
    rw [Function.iterate_succ_apply']
    set T := (kstep d k)^[n] S
    cases hf : (cands d T).find? (fun C => decide (k + 1 ≤ packCount C T)) with
    | none =>
      have hn : NoFire d k T := hf
      rw [kstep_none hn]
      exact ⟨h1, h2, h3, Or.inl hn⟩
    | some C =>
      obtain ⟨g1, g2, g3, g4⟩ := kstep_fire d k T h1 C hf
      refine ⟨g1, h2.trans g2, g3.trans h3, Or.inr ?_⟩
      rcases h4 with h4 | h4
      · unfold NoFire at h4; rw [hf] at h4; exact absurd h4 (by simp)
      · omega
theorem kernel_nofire (d k : ℕ) (S : List (List ℕ)) (hS : goodL d S) :
    NoFire d k (kernel d k S) := by
  obtain ⟨_, _, _, h⟩ := kiter d k S hS (pot S)
  rcases h with h | h
  · exact h
  · have h0 : pot ((kstep d k)^[pot S] S) = 0 := by omega
    unfold kernel
    revert h0
    cases ((kstep d k)^[pot S] S) with
    | nil => intro _; exact nofire_nil d k
    | cons A T => intro h0; simp [pot] at h0
def kG (d k : ℕ) : ℕ → ℕ
  | 0 => 1
  | j + 1 => 1 + d * k * kG d k j
theorem kG_pos (d k : ℕ) : ∀ j, 1 ≤ kG d k j
  | 0 => le_rfl
  | j + 1 => by simp only [kG]; omega
theorem kG_le (d k : ℕ) : ∀ j, kG d k j ≤ (d * k + 1) ^ j
  | 0 => le_rfl
  | j + 1 => by
    have ih := kG_le d k j
    have h1 : 1 ≤ (d * k + 1) ^ j := Nat.one_le_pow _ _ (by omega)
    simp only [kG]
    calc 1 + d * k * kG d k j ≤ (d * k + 1) ^ j + d * k * (d * k + 1) ^ j :=
          Nat.add_le_add h1 (Nat.mul_le_mul_left _ ih)
      _ = (d * k + 1) ^ (j + 1) := by rw [pow_succ]; ring
theorem K_countP_cover {β : Type} (p q : β → Bool) (P : List ℕ) (r : ℕ → β → Bool) :
    ∀ (L : List β), (∀ B ∈ L, p B = true → q B = true ∨ ∃ x ∈ P, r x B = true) →
      L.countP p ≤ L.countP q + (P.map fun x => L.countP (r x)).sum
  | [], _ => by simp
  | B :: L, h => by
    have ih := K_countP_cover p q P r L (fun B' hB' => h B' (List.mem_cons_of_mem _ hB'))
    simp only [List.countP_cons]
    have hsum : (P.map fun x => L.countP (r x) + if r x B = true then 1 else 0).sum =
        (P.map fun x => L.countP (r x)).sum + (P.map fun x => if r x B = true then 1 else 0).sum :=
      List.sum_map_add
    rw [hsum]
    by_cases hp : p B = true
    · rcases h B (by simp) hp with hq | ⟨x, hx, hr⟩
      · simp only [hp, hq, if_true]; omega
      · have := K_le_sum_of_mem (fun x => if r x B = true then 1 else 0) P x hx
        simp only [hr, if_true] at this
        simp only [hp, if_true]
        split_ifs <;> omega
    · rw [if_neg hp]
      split_ifs <;> omega
theorem kernel_count (d k : ℕ) (K : List (List ℕ)) (hK : goodL d K) (hN : NoFire d k K) :
    ∀ (j : ℕ) (T : Finset ℕ), d ≤ T.card + j →
      K.countP (fun B => decide (T ⊆ B.toFinset)) ≤ kG d k j := by
  have hNF : ∀ C ∈ cands d K, packCount C K ≤ k := by
    intro C hC
    unfold NoFire at hN
    rw [List.find?_eq_none] at hN
    have := hN C hC
    simp at this; omega
  have hbig : ∀ (T : Finset ℕ), d ≤ T.card →
      K.countP (fun B => decide (T ⊆ B.toFinset)) ≤ 1 := by
    intro T hT
    rw [List.countP_eq_length_filter]
    have : K.filter (fun B => decide (T ⊆ B.toFinset)) =
        K.filter (fun B => decide (B.toFinset = T)) := by
      apply List.filter_congr
      intro B hB
      have hc : B.toFinset.card ≤ d := by
        rw [List.toFinset_card_of_nodup (hK.1 B hB).1]; exact (hK.1 B hB).2
      simp only [decide_eq_decide]
      constructor
      · intro hsub; exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
      · intro he; rw [he]
    rw [this]; exact K_card_le_one_of_nodup hK.2 T
  intro j
  induction j with
  | zero => intro T hT; exact (hbig T (by omega)).trans (kG_pos d k 0)
  | succ j ih =>
    intro T hT
    by_cases hTd : d ≤ T.card
    · exact (hbig T hTd).trans (kG_pos d k _)
    push Not at hTd
    by_cases hex : ∃ B0 ∈ K, T ⊆ B0.toFinset
    swap
    · push Not at hex
      rw [List.countP_eq_zero.2]
      · exact Nat.zero_le _
      · intro B hB; simpa using hex B hB
    obtain ⟨B0, hB0, hTB0⟩ := hex
    set C := B0.filter (fun x => decide (x ∈ T)) with hCdef
    have hCT : C.toFinset = T := by
      ext x; simp only [List.mem_toFinset, hCdef, List.mem_filter, decide_eq_true_eq]
      constructor
      · exact fun h => h.2
      · intro hx; exact ⟨List.mem_toFinset.1 (hTB0 hx), hx⟩
    have hCnd : C.Nodup := (hK.1 B0 hB0).1.filter _
    have hCc : C ∈ cands d K := by
      refine mem_cands.2 ⟨B0, hB0, (hK.1 B0 hB0).2, List.filter_sublist, ?_⟩
      rw [← List.toFinset_card_of_nodup hCnd, hCT]; exact hTd
    have hpk := hNF C hCc
    set P := (K.foldl (packStep C) ([], 0)).1 with hP
    have hPlen : P.length ≤ d * k := by
      have := pack_len d C K (fun B hB => (hK.1 B hB).2)
      have h2 : (K.foldl (packStep C) ([], 0)).2 ≤ k := hpk
      calc P.length ≤ d * (K.foldl (packStep C) ([], 0)).2 := this
        _ ≤ d * k := Nat.mul_le_mul_left _ h2
    have hPT : ∀ x ∈ P, x ∉ T := by
      intro x hx; rw [← hCT, List.mem_toFinset]; exact pack_notC C K x hx
    have hcover := K_countP_cover (fun B => decide (T ⊆ B.toFinset))
      (fun B => decide (B.toFinset = T)) P (fun x B => decide (insert x T ⊆ B.toFinset)) K ?_
    · have h1 : K.countP (fun B => decide (B.toFinset = T)) ≤ 1 := by
        rw [List.countP_eq_length_filter]; exact K_card_le_one_of_nodup hK.2 T
      have h2 : (P.map fun x => K.countP (fun B => decide (insert x T ⊆ B.toFinset))).sum ≤
          P.length * kG d k j := by
        apply K_sum_le_mul
        intro x hx
        apply ih
        rw [Finset.card_insert_of_notMem (hPT x hx)]; omega
      have h3 : P.length * kG d k j ≤ d * k * kG d k j := Nat.mul_le_mul_right _ hPlen
      simp only [kG]
      omega
    · intro B hB hTB
      simp only [decide_eq_true_eq] at hTB ⊢
      have hs1 : sub C B = true := by
        rw [sub_iff]; intro x hx
        rw [← List.mem_toFinset]; apply hTB; rw [← hCT, List.mem_toFinset]; exact hx
      cases hs2 : sub B C with
      | true =>
        left
        apply Finset.Subset.antisymm _ hTB
        intro x hx
        rw [← hCT, List.mem_toFinset]
        exact (sub_iff B C).1 hs2 x (List.mem_toFinset.1 hx)
      | false =>
        right
        obtain ⟨x, hxp, hxP⟩ := pack_hit C K ([], 0) B hB hs1 hs2
        refine ⟨x, hxP, ?_⟩
        rw [mem_petal] at hxp
        intro y hy
        rcases Finset.mem_insert.1 hy with rfl | hy
        · exact List.mem_toFinset.2 hxp.1
        · exact hTB hy
theorem kernel_spec (d k : ℕ) (S : List (List ℕ)) (hS : goodL d S) :
    goodL d (kernel d k S) ∧ (yesL S k ↔ yesL (kernel d k S) k) ∧
      (kernel d k S).length ≤ (d * k + 1) ^ d ∧
      ((kernel d k S).map List.length).sum ≤ (S.map List.length).sum := by
  obtain ⟨h1, h2, h3, _⟩ := kiter d k S hS (pot S)
  have hgood : goodL d (kernel d k S) := h1
  refine ⟨h1, h2, ?_, h3⟩
  have hc := kernel_count d k (kernel d k S) hgood (kernel_nofire d k S hS) d ∅ (by simp)
  have : (kernel d k S).countP (fun B => decide ((∅ : Finset ℕ) ⊆ B.toFinset)) =
      (kernel d k S).length := by
    rw [List.countP_eq_length]; intro B _; simp
  rw [this] at hc
  exact hc.trans (kG_le d k d)
end HSK

end

section
open HSElemKernel
namespace HSK
namespace EDec
lemma canon_mem {s : List ℕ} {x : ℕ} : x ∈ canon s ↔ x ∈ s := by
  unfold canon; rw [List.mem_insertionSort, List.mem_dedup]
lemma canon_nodup (s : List ℕ) : (canon s).Nodup :=
  (List.perm_insertionSort (· ≤ ·) s.dedup).nodup_iff.mpr (List.nodup_dedup s)
lemma canon_sorted (s : List ℕ) : (canon s).Pairwise (· ≤ ·) :=
  List.pairwise_insertionSort (· ≤ ·) s.dedup
lemma canon_length (s : List ℕ) : (canon s).length ≤ s.length := by
  unfold canon; rw [List.length_insertionSort]; exact (List.dedup_sublist s).length_le
lemma sorted_inj {s t : List ℕ} (hs : s.Nodup) (ht : t.Nodup) (hs' : s.Pairwise (· ≤ ·))
    (ht' : t.Pairwise (· ≤ ·)) (h : s.toFinset = t.toFinset) : s = t :=
  List.Perm.eq_of_pairwise' hs' ht' (List.perm_of_nodup_nodup_toFinset_eq hs ht h)
lemma mapM_fin (n : ℕ) : ∀ l : List ℕ, (∀ x ∈ l, x < n) →
    ∃ e : List (Fin n), l.mapM (fun x => if h : x < n then some (⟨x, h⟩ : Fin n) else none)
      = some e ∧ e.map Fin.val = l
  | [], _ => ⟨[], rfl, rfl⟩
  | x :: l, h => by
    obtain ⟨e, he, hv⟩ := mapM_fin n l (fun y hy => h y (by simp [hy]))
    refine ⟨⟨x, h x (by simp)⟩ :: e, ?_, by simp [hv]⟩
    simp [List.mapM_cons, he, h x (by simp)]
lemma decodeBlocks_flat (n : ℕ) : ∀ L : List (List ℕ), (∀ l ∈ L, l.Nodup ∧ ∀ x ∈ l, x < n) →
    ∃ L' : List (List (Fin n)),
      decodeBlocks n L.length (L.flatMap fun s => s.length :: s) = some L' ∧
      L'.map (List.map Fin.val) = L
  | [], _ => ⟨[], by simp [decodeBlocks], rfl⟩
  | l :: L, h => by
    obtain ⟨L', hL', hv⟩ := decodeBlocks_flat n L (fun l' hl' => h l' (by simp [hl']))
    obtain ⟨e, he, hev⟩ := mapM_fin n l (h l (by simp)).2
    have hlen : e.length = l.length := by rw [← hev, List.length_map]
    have hnd : e.Nodup := by
      have := (h l (by simp)).1; rw [← hev] at this; exact this.of_map _
    refine ⟨e :: L', ?_, by simp [hev, hv]⟩
    simp only [List.flatMap_cons, List.length_cons, List.cons_append, decodeBlocks,
      List.take_left, List.drop_left, he, hL']
    simp [hlen, hnd]
lemma pair_inj (N : ℕ) (Z' : Finset ℕ) (hc : Z'.card ≤ N)
    (hp : ∀ u < N, 2 * u ∈ Z' ∨ 2 * u + 1 ∈ Z') : ∀ u, 2 * u ∈ Z' → 2 * u + 1 ∉ Z' := by
  intro u h0 h1
  have hsub : Finset.range N ⊆ Z'.image (· / 2) := by
    intro v hv; rw [Finset.mem_range] at hv
    rcases hp v hv with h | h
    · exact Finset.mem_image.mpr ⟨_, h, by omega⟩
    · exact Finset.mem_image.mpr ⟨_, h, by omega⟩
  have h1' := Finset.card_le_card hsub
  rw [Finset.card_range] at h1'
  have heq : (Z'.image (· / 2)).card = Z'.card :=
    le_antisymm Finset.card_image_le (by omega)
  have hinj := Finset.card_image_iff.mp heq
  have := hinj (Finset.mem_coe.mpr h0) (Finset.mem_coe.mpr h1) (by simp only; omega)
  omega
def raw (N : ℕ) (Φ : List (List (ℕ × Bool))) : List (List ℕ) :=
  ((List.range N).map fun u => [2 * u, 2 * u + 1]) ++
    Φ.map fun (cl : List (ℕ × Bool)) => cl.map fun (l : ℕ × Bool) => 2 * l.1 + l.2.toNat
lemma pairSets_eq (N : ℕ) (Φ : List (List (ℕ × Bool))) :
    pairSets N Φ = ((raw N Φ).map canon).dedup := rfl
lemma hit_iff (N : ℕ) (Φ : List (List (ℕ × Bool))) (Z' : Finset ℕ) :
    (∀ s ∈ pairSets N Φ, ∃ x ∈ s, x ∈ Z') ↔
      (∀ u < N, 2 * u ∈ Z' ∨ 2 * u + 1 ∈ Z') ∧
        ∀ cl ∈ Φ, ∃ l ∈ cl, 2 * l.1 + l.2.toNat ∈ Z' := by
  rw [pairSets_eq]
  simp only [List.mem_dedup, List.mem_map, raw, List.mem_append, List.mem_range]
  constructor
  · intro h
    refine ⟨fun u hu => ?_, fun cl hcl => ?_⟩
    · obtain ⟨x, hx, hxZ⟩ := h _ ⟨_, Or.inl ⟨u, hu, rfl⟩, rfl⟩
      rw [canon_mem] at hx; simp at hx
      rcases hx with rfl | rfl
      · exact Or.inl hxZ
      · exact Or.inr hxZ
    · obtain ⟨x, hx, hxZ⟩ := h _ ⟨_, Or.inr ⟨cl, hcl, rfl⟩, rfl⟩
      rw [canon_mem, List.mem_map] at hx
      obtain ⟨l, hl, rfl⟩ := hx
      exact ⟨l, hl, hxZ⟩
  · rintro ⟨hp, hc⟩ s ⟨t, ht, rfl⟩
    rcases ht with ⟨u, hu, rfl⟩ | ⟨cl, hcl, rfl⟩
    · rcases hp u hu with h | h
      · exact ⟨_, canon_mem.mpr (by simp), h⟩
      · exact ⟨_, canon_mem.mpr (by simp), h⟩
    · obtain ⟨l, hl, hZ⟩ := hc cl hcl
      exact ⟨_, canon_mem.mpr (List.mem_map.mpr ⟨l, hl, rfl⟩), hZ⟩
lemma good (d : ℕ) (hd : 2 ≤ d) (N : ℕ) (Φ : List (List (ℕ × Bool)))
    (hvar : ∀ cl ∈ Φ, ∀ l ∈ cl, l.1 < N) (hw : ∀ cl ∈ Φ, cl.length ≤ d) :
    ∀ s ∈ pairSets N Φ, s.Nodup ∧ (∀ x ∈ s, x < 2 * N) ∧ s.length ≤ d ∧
      s.Pairwise (· ≤ ·) := by
  rw [pairSets_eq]
  intro s hs
  simp only [List.mem_dedup, List.mem_map, raw, List.mem_append, List.mem_range] at hs
  obtain ⟨t, ht, rfl⟩ := hs
  refine ⟨canon_nodup t, ?_, ?_, canon_sorted t⟩
  · intro x hx; rw [canon_mem] at hx
    rcases ht with ⟨u, hu, rfl⟩ | ⟨cl, hcl, rfl⟩
    · simp at hx; omega
    · rw [List.mem_map] at hx
      obtain ⟨l, hl, rfl⟩ := hx
      have := hvar cl hcl l hl
      cases l.2 <;> simp <;> omega
  · refine (canon_length t).trans ?_
    rcases ht with ⟨u, hu, rfl⟩ | ⟨cl, hcl, rfl⟩
    · simpa using hd
    · simpa using hw cl hcl
theorem out_decode (d : ℕ) (hd : 2 ≤ d) (N : ℕ) (Φ : List (List (ℕ × Bool)))
    (hvar : ∀ cl ∈ Φ, ∀ l ∈ cl, l.1 < N) (hw : ∀ cl ∈ Φ, cl.length ≤ d) :
    ∃ I' : HSInstance, decodeInst (instCode (2 * N) N (pairSets N Φ)) = some I' ∧
      IsDHS d I' ∧ I'.n = 2 * N ∧ I'.k = N ∧ I'.S.card ≤ N + Φ.length ∧
      (IsYes I' ↔ satL Φ) := by
  have hg := good d hd N Φ hvar hw
  obtain ⟨L', hL', hv⟩ := decodeBlocks_flat (2 * N) (pairSets N Φ)
    (fun l hl => ⟨(hg l hl).1, (hg l hl).2.1⟩)
  have hsetsnd : (pairSets N Φ).Nodup := List.nodup_dedup _
  have hmemL : ∀ l ∈ L', l.map Fin.val ∈ pairSets N Φ := by
    intro l hl; rw [← hv]; exact List.mem_map_of_mem hl
  have hL'nd : L'.Nodup := by rw [← hv] at hsetsnd; exact hsetsnd.of_map _
  have hnd : (L'.map List.toFinset).Nodup := by
    refine hL'nd.map_on ?_
    intro x hx y hy hxy
    have h1 := hg _ (hmemL x hx)
    have h2 := hg _ (hmemL y hy)
    have hm : ∀ w, w ∈ x ↔ w ∈ y := fun w => by
      rw [← List.mem_toFinset, hxy, List.mem_toFinset]
    have : x.map Fin.val = y.map Fin.val :=
      sorted_inj h1.1 h2.1 h1.2.2.2 h2.2.2.2 (by ext z; simp [List.mem_map, hm])
    exact List.map_injective_iff.mpr Fin.val_injective this
  refine ⟨⟨2 * N, (L'.map List.toFinset).toFinset, N⟩, ?_, ?_, rfl, rfl, ?_, ?_⟩
  · simp only [instCode, List.cons_append, List.nil_append, decodeInst, hL', hnd, if_true]
  · intro A hA
    simp only [List.mem_toFinset, List.mem_map] at hA
    obtain ⟨l, hl, rfl⟩ := hA
    refine (List.toFinset_card_le l).trans ?_
    have := (hg _ (hmemL l hl)).2.2.1
    rwa [List.length_map] at this
  · refine (List.toFinset_card_le _).trans ?_
    rw [List.length_map]
    have : L'.length = (pairSets N Φ).length := by rw [← hv, List.length_map]
    rw [this, pairSets_eq]
    refine ((List.dedup_sublist _).length_le).trans ?_
    simp [raw]
  · constructor
    · rintro ⟨Z, hZc, hZ⟩
      set Z' : Finset ℕ := Z.image Fin.val with hZ'
      have hc : Z'.card ≤ N := Finset.card_image_le.trans hZc
      have hhit : ∀ s ∈ pairSets N Φ, ∃ x ∈ s, x ∈ Z' := by
        intro s hs
        rw [← hv, List.mem_map] at hs
        obtain ⟨l, hl, rfl⟩ := hs
        have hA : l.toFinset ∈ (L'.map List.toFinset).toFinset := by
          simp only [List.mem_toFinset, List.mem_map]; exact ⟨l, hl, rfl⟩
        obtain ⟨x, hx⟩ := hZ _ hA
        rw [Finset.mem_inter, List.mem_toFinset] at hx
        exact ⟨x.val, List.mem_map_of_mem hx.2, Finset.mem_image_of_mem _ hx.1⟩
      obtain ⟨hp, hcl⟩ := (hit_iff N Φ Z').mp hhit
      have hi := pair_inj N Z' hc hp
      refine ⟨fun u => decide (2 * u + 1 ∈ Z'), fun cl hcl' => ?_⟩
      obtain ⟨l, hl, hlZ⟩ := hcl cl hcl'
      refine ⟨l, hl, ?_⟩
      rcases hb : l.2 with _ | _ <;> rw [hb] at hlZ <;> simp at hlZ
      · simpa using hi _ hlZ
      · simpa using hlZ
    · rintro ⟨a, ha⟩
      set Z' : Finset ℕ := (Finset.range N).image (fun u => 2 * u + (a u).toNat) with hZ'
      have hc : Z'.card ≤ N := Finset.card_image_le.trans (by simp)
      have hp : ∀ u < N, 2 * u ∈ Z' ∨ 2 * u + 1 ∈ Z' := by
        intro u hu
        have : 2 * u + (a u).toNat ∈ Z' :=
          Finset.mem_image.mpr ⟨u, Finset.mem_range.mpr hu, rfl⟩
        cases h : a u <;> rw [h] at this <;> simp at this
        · exact Or.inl this
        · exact Or.inr this
      have hcl : ∀ cl ∈ Φ, ∃ l ∈ cl, 2 * l.1 + l.2.toNat ∈ Z' := by
        intro cl hcl
        obtain ⟨l, hl, hal⟩ := ha cl hcl
        refine ⟨l, hl, Finset.mem_image.mpr ⟨l.1, Finset.mem_range.mpr (hvar cl hcl l hl), ?_⟩⟩
        rw [hal]
      have hhit := (hit_iff N Φ Z').mpr ⟨hp, hcl⟩
      have hlt : ∀ x ∈ Z', x < 2 * N := by
        intro x hx
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
        rw [Finset.mem_range] at hu
        cases a u <;> simp <;> omega
      refine ⟨Finset.univ.filter (fun x : Fin (2 * N) => x.val ∈ Z'), ?_, ?_⟩
      · refine le_trans (Finset.card_le_card_of_injOn Fin.val ?_ ?_) hc
        · intro x hx; simpa using hx
        · intro x _ y _ h; exact Fin.ext h
      · intro A hA
        simp only [List.mem_toFinset, List.mem_map] at hA
        obtain ⟨l, hl, rfl⟩ := hA
        obtain ⟨x, hx, hxZ⟩ := hhit _ (hmemL l hl)
        rw [List.mem_map] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        exact ⟨y, Finset.mem_inter.mpr ⟨by simpa using hxZ, List.mem_toFinset.mpr hy⟩⟩
end EDec
end HSK

end

section
open HSElemKernel
namespace HSK
namespace EB
lemma lsum_range (f : ℕ → ℕ) : ∀ n, ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i
  | 0 => by simp
  | n + 1 => by rw [List.range_succ, List.map_append, List.sum_append, lsum_range f n,
      Finset.sum_range_succ]; simp
lemma length_filter_sum {α : Type} (p : α → Bool) : ∀ l : List α,
    (l.filter p).length = (l.map fun x => (p x).toNat).sum
  | [] => by simp
  | x :: l => by
    rw [List.filter_cons, List.map_cons, List.sum_cons]
    cases h : p x <;> simp [length_filter_sum p l] <;> omega
lemma map_getD_range (l : List ℕ) (f : ℕ → ℕ) :
    ((List.range l.length).map fun i => f (l.getD i 0)) = l.map f := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2; simp [List.getElem?_eq_getElem (by simpa using h1 : i < l.length)]
lemma bits_sum : ∀ (p n : ℕ), n < 2 ^ p →
    ∑ β ∈ Finset.range p, (n.testBit β).toNat * 2 ^ β = n
  | 0, n, h => by simp at h; simp [h]
  | p + 1, n, h => by
    rw [Finset.sum_range_succ']
    have ih := bits_sum p (n / 2) (by rw [pow_succ] at h; omega)
    have e : ∀ β ∈ Finset.range p, (n.testBit (β + 1)).toNat * 2 ^ (β + 1) =
        2 * (((n / 2).testBit β).toNat * 2 ^ β) := by
      intro β _; rw [Nat.testBit_succ, pow_succ]; ring
    rw [Finset.sum_congr rfl e, ← Finset.mul_sum, ih, Nat.toNat_testBit]
    simp only [pow_zero, Nat.div_one, mul_one]
    omega
lemma bits_le (b : ℕ → Bool) : ∀ p : ℕ, ∑ β ∈ Finset.range p, (b β).toNat * 2 ^ β ≤ 2 ^ p - 1
  | 0 => by simp
  | p + 1 => by
    rw [Finset.sum_range_succ, pow_succ]
    have := bits_le b p
    have h1 : (b p).toNat ≤ 1 := Bool.toNat_le _
    have h2 : 1 ≤ 2 ^ p := Nat.one_le_two_pow
    have h3 : (b p).toNat * 2 ^ p ≤ 2 ^ p := by nlinarith
    omega
lemma step_sum (a c o : ℕ → Bool) : ∀ m : ℕ, (∀ β < m, o β = xor (a β) (c β)) →
    (∀ β < m, c (β + 1) = (a β && c β)) →
    ∑ β ∈ Finset.range m, (o β).toNat * 2 ^ β + (c m).toNat * 2 ^ m =
      ∑ β ∈ Finset.range m, (a β).toNat * 2 ^ β + (c 0).toNat
  | 0, _, _ => by simp
  | m + 1, ho, hc => by
    have ih := step_sum a c o m (fun β hβ => ho β (by omega)) (fun β hβ => hc β (by omega))
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ho m (by omega), hc m (by omega)]
    have key : (xor (a m) (c m)).toNat * 2 ^ m + (a m && c m).toNat * 2 ^ (m + 1) =
        (a m).toNat * 2 ^ m + (c m).toNat * 2 ^ m := by
      cases a m <;> cases c m <;> simp [pow_succ] <;> ring
    omega
lemma tseitin (o a c c' : Bool) (h1 : o = false ∨ a = true ∨ c = true)
    (h2 : o = false ∨ a = false ∨ c = false) (h3 : o = true ∨ a = false ∨ c = true)
    (h4 : o = true ∨ a = true ∨ c = false) (h5 : c' = false ∨ a = true)
    (h6 : c' = false ∨ c = true) (h7 : c' = true ∨ a = false ∨ c = false) :
    o = xor a c ∧ c' = (a && c) := by
  cases o <;> cases a <;> cases c <;> cases c' <;> simp_all
def carry (V : ℕ) (x : Bool) (β : ℕ) : Bool := decide (2 ^ β ≤ V % 2 ^ β + x.toNat)
lemma carry_zero (V : ℕ) (x : Bool) : carry V x 0 = x := by
  cases x <;> simp [carry, Nat.mod_one]
lemma carry_succ (V : ℕ) (x : Bool) (β : ℕ) :
    carry V x (β + 1) = (V.testBit β && carry V x β) := by
  unfold carry
  rw [Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq, pow_succ]
  have hr : V % 2 ^ β < 2 ^ β := Nat.mod_lt _ (by positivity)
  have hx : x.toNat ≤ 1 := Bool.toNat_le _
  have hP : 1 ≤ 2 ^ β := Nat.one_le_two_pow
  rcases Nat.mod_two_eq_zero_or_one (V / 2 ^ β) with h | h <;> rw [h] <;> simp <;> omega
lemma testBit_add_bit (V : ℕ) (x : Bool) (β : ℕ) :
    (V + x.toNat).testBit β = xor (V.testBit β) (carry V x β) := by
  unfold carry
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  have hP : 0 < 2 ^ β := by positivity
  have hr : V % 2 ^ β < 2 ^ β := Nat.mod_lt _ hP
  have hx : x.toNat ≤ 1 := Bool.toNat_le _
  have hd := Nat.div_add_mod V (2 ^ β)
  by_cases hc : 2 ^ β ≤ V % 2 ^ β + x.toNat
  · have : (V + x.toNat) / 2 ^ β = V / 2 ^ β + 1 := by
      apply Nat.div_eq_of_lt_le
      · rw [Nat.add_mul, one_mul, Nat.mul_comm]; omega
      · rw [Nat.succ_mul, Nat.add_mul, one_mul, Nat.mul_comm]; omega
    rw [this, decide_eq_true hc]
    rcases Nat.mod_two_eq_zero_or_one (V / 2 ^ β) with h | h <;> simp [Nat.add_mod, h]
  · have : (V + x.toNat) / 2 ^ β = V / 2 ^ β := by
      apply Nat.div_eq_of_lt_le
      · rw [Nat.mul_comm]; omega
      · rw [Nat.succ_mul, Nat.mul_comm]; omega
    rw [this, decide_eq_false hc]
    simp
lemma carry_top (V : ℕ) (x : Bool) (p : ℕ) (h : V + x.toNat < 2 ^ p) : carry V x p = false := by
  unfold carry
  rw [Nat.mod_eq_of_lt (by omega)]
  simp; omega
lemma prod_avoid {α : Type} (good : α → Prop) : ∀ os : List (List α),
    (∀ o ∈ os, ∃ x ∈ o, ¬ good x) → ∃ ch ∈ prodLists os, ∀ x ∈ ch, ¬ good x
  | [], _ => ⟨[], by simp [prodLists], by simp⟩
  | o :: os, h => by
    obtain ⟨x, hx, hgx⟩ := h o (by simp)
    obtain ⟨ch, hch, hgch⟩ := prod_avoid good os (fun o' ho' => h o' (by simp [ho']))
    refine ⟨x :: ch, ?_, ?_⟩
    · simp only [prodLists, List.mem_flatMap, List.mem_map]
      exact ⟨x, hx, ch, hch, rfl⟩
    · intro z hz; rcases List.mem_cons.mp hz with rfl | hz
      · exact hgx
      · exact hgch z hz
lemma prod_hits {α : Type} : ∀ (os : List (List α)) (ch : List α), ch ∈ prodLists os →
    ∀ o ∈ os, ∃ x ∈ ch, x ∈ o
  | [], _, _, o, ho => by simp at ho
  | o' :: os, ch, hch, o, ho => by
    simp only [prodLists, List.mem_flatMap, List.mem_map] at hch
    obtain ⟨x, hx, ch', hch', rfl⟩ := hch
    rcases List.mem_cons.mp ho with rfl | ho
    · exact ⟨x, by simp, hx⟩
    · obtain ⟨z, hz, hzo⟩ := prod_hits os ch' hch' o ho
      exact ⟨z, by simp [hz], hzo⟩
lemma getBits_lt (coins : List Bool) (pos len : ℕ) : getBits coins pos len < 2 ^ len := by
  unfold getBits
  rw [lsum_range (fun i => (coins.getD (pos + i) false).toNat * 2 ^ i)]
  have := bits_le (fun i => coins.getD (pos + i) false) len
  have : 1 ≤ 2 ^ len := Nat.one_le_two_pow
  omega
lemma hsh_lt (coins : List Bool) (k v : ℕ) : hsh coins k v < BB k := getBits_lt _ _ _
lemma gsh_lt (coins : List Bool) (k r v : ℕ) : gsh coins k r v < QQ k := getBits_lt _ _ _
lemma gpack_nodup_aux : ∀ (S : List (List ℕ)) (st : List ℕ × ℕ), st.1.Nodup →
    (∀ A ∈ S, A.Nodup) → (S.foldl gpStep st).1.Nodup
  | [], st, h, _ => h
  | A :: S, st, h, hS => by
    rw [List.foldl_cons]
    apply gpack_nodup_aux S _ _ (fun B hB => hS B (by simp [hB]))
    unfold gpStep
    split_ifs with hA
    · simp only [List.all_eq_true, decide_eq_true_eq] at hA
      rw [List.nodup_append]
      refine ⟨h, hS A (by simp), ?_⟩
      intro a ha b hb hab; subst hab; exact hA a hb ha
    · exact h
lemma gpack_nodup (S : List (List ℕ)) (hS : ∀ A ∈ S, A.Nodup) : (gpack S).1.Nodup :=
  gpack_nodup_aux S ([], 0) List.nodup_nil hS
lemma dm (a b m : ℕ) (h : b < m) : (a * m + b) / m = a ∧ (a * m + b) % m = b := by
  have hm : 0 < m := by omega
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt h, zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h]
lemma lt_mul_of (a b m n : ℕ) (ha : a < n) (hb : b < m) : a * m + b < n * m := by
  have : (a + 1) * m ≤ n * m := Nat.mul_le_mul_right _ ha
  rw [Nat.add_mul, one_mul] at this; omega
end EB
end HSK

end

section
namespace HSK
namespace ZS
theorem idx_lt {a b m r : ℕ} (ha : a < b) (hr : r < m) : a * m + r < b * m := by
  have h := Nat.mul_le_mul_right m (show a + 1 ≤ b from ha)
  rw [Nat.succ_mul] at h
  omega
theorem getBits_lt (coins : List Bool) (pos len : ℕ) : getBits coins pos len < 2 ^ len := by
  induction len with
  | zero => simp [getBits]
  | succ n ih =>
    unfold getBits at *
    rw [List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have h1 : (coins.getD (pos + n) false).toNat ≤ 1 := Bool.toNat_le _
    have h2 : (coins.getD (pos + n) false).toNat * 2 ^ n ≤ 1 * 2 ^ n := Nat.mul_le_mul_right _ h1
    rw [pow_succ]
    omega
theorem hsh_lt (coins : List Bool) (k v : ℕ) : hsh coins k v < BB k := getBits_lt _ _ _
theorem gsh_lt (coins : List Bool) (k r v : ℕ) : gsh coins k r v < QQ k := getBits_lt _ _ _
theorem t_pos (y : Lay) : 1 ≤ y.t := by simp [Lay.t, tt]
theorem B_pos (y : Lay) : 1 ≤ y.B := Nat.one_le_two_pow
theorem Q_pos (y : Lay) : 1 ≤ y.Q := Nat.one_le_two_pow
theorem N_eq (y : Lay) : y.N = y.nX + y.B * y.t + y.B * y.Q + y.B * y.Q * y.ℓ +
    y.B * y.t * y.Q * (2 * y.ℓ + 1) + y.B * y.t + (y.M0 + 1) * y.p + y.M0 * (y.p + 1) := by
  unfold Lay.N Lay.base7 Lay.base6 Lay.base5 Lay.base4 Lay.base3 Lay.base2
  ring
theorem vW_lt (y : Lay) {c r : ℕ} (hc : c < y.B) (hr : r < y.t) : y.vW c r < y.N := by
  have := idx_lt hc hr
  rw [N_eq]; unfold Lay.vW; omega
theorem vA_lt (y : Lay) {c j : ℕ} (hc : c < y.B) (hj : j < y.Q) : y.vA c j < y.N := by
  have := idx_lt hc hj
  rw [N_eq]; unfold Lay.vA Lay.base2; omega
theorem vZ_lt (y : Lay) {c j β : ℕ} (hc : c < y.B) (hj : j < y.Q) (hβ : β < y.ℓ) :
    y.vZ c j β < y.N := by
  have := idx_lt (idx_lt hc hj) hβ
  rw [N_eq]; unfold Lay.vZ Lay.base3 Lay.base2; omega
theorem vP_lt (y : Lay) {c r j β : ℕ} (hc : c < y.B) (hr : r < y.t) (hj : j < y.Q)
    (hβ : β < 2 * y.ℓ + 1) : y.vP c r j β < y.N := by
  have := idx_lt (idx_lt (idx_lt hc hr) hj) hβ
  rw [N_eq]; unfold Lay.vP Lay.base4 Lay.base3 Lay.base2; omega
theorem vY_lt (y : Lay) {c r : ℕ} (hc : c < y.B) (hr : r < y.t) : y.vY c r < y.N := by
  have := idx_lt hc hr
  rw [N_eq]; unfold Lay.vY Lay.base5 Lay.base4 Lay.base3 Lay.base2; omega
theorem vCB_lt (y : Lay) {i β : ℕ} (hi : i ≤ y.M0) (hβ : β < y.p) : y.vCB i β < y.N := by
  have := idx_lt (show i < y.M0 + 1 by omega) hβ
  rw [N_eq]; unfold Lay.vCB Lay.base6 Lay.base5 Lay.base4 Lay.base3 Lay.base2; omega
theorem vCC_lt (y : Lay) {i β : ℕ} (hi : i < y.M0) (hβ : β ≤ y.p) : y.vCC i β < y.N := by
  have := idx_lt hi (show β < y.p + 1 by omega)
  rw [N_eq]; unfold Lay.vCC Lay.base7 Lay.base6 Lay.base5 Lay.base4 Lay.base3 Lay.base2; omega
theorem nX_le (y : Lay) : y.nX + 1 ≤ y.N := by
  have := B_pos y; have := t_pos y
  have : 1 ≤ y.B * y.t := Nat.one_le_iff_ne_zero.mpr (by positivity)
  rw [N_eq]; omega
theorem xs_lt (y : Lay) (i : ℕ) : y.xs.getD i 0 < y.N := by
  by_cases h : i < y.xs.length
  · rw [List.getD_eq_getElem _ _ h]
    have hx := List.getElem_mem h
    generalize y.xs[i] = x at hx ⊢
    simp only [Lay.xs, List.mem_append, List.mem_range, List.mem_flatMap, List.mem_map] at hx
    rcases hx with hx | ⟨c, hc, j, hj, rfl⟩
    · have := nX_le y; omega
    · exact vA_lt y hc hj
  · rw [List.getD_eq_default _ _ (by omega)]
    have := nX_le y; omega
theorem prodLists_len {α : Type} (L : List (List α)) : ∀ l ∈ prodLists L, l.length = L.length := by
  induction L with
  | nil => simp [prodLists]
  | cons o os ih =>
    intro l hl
    simp only [prodLists, List.mem_flatMap, List.mem_map] at hl
    obtain ⟨x, -, l', hl', rfl⟩ := hl
    simp [ih l' hl']
theorem prodLists_mem {α : Type} (L : List (List α)) :
    ∀ l ∈ prodLists L, ∀ a ∈ l, ∃ o ∈ L, a ∈ o := by
  induction L with
  | nil => simp [prodLists]
  | cons o os ih =>
    intro l hl a ha
    simp only [prodLists, List.mem_flatMap, List.mem_map] at hl
    obtain ⟨x, hx, l', hl', rfl⟩ := hl
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨o, List.mem_cons_self, hx⟩
    · obtain ⟨o', ho', h⟩ := ih l' hl' a ha
      exact ⟨o', List.mem_cons_of_mem _ ho', h⟩
theorem prodLists_length {α : Type} (L : List (List α)) :
    (prodLists L).length = (L.map List.length).prod := by
  induction L with
  | nil => simp [prodLists]
  | cons o os ih => simp [prodLists, List.length_flatMap, ih]
theorem filt_len_gen {α : Type} (p : α → Bool) (A : List α) :
    (A.filter p).length + (A.filter fun x => !p x).length = A.length := by
  induction A with
  | nil => simp
  | cons a A ih => cases h : p a <;> simp [List.filter_cons, h] <;> omega
theorem filt_len (A X : List ℕ) :
    (A.filter fun x => decide (x ∈ X)).length + (A.filter fun x => decide (x ∉ X)).length =
      A.length := by
  have := filt_len_gen (fun x => decide (x ∈ X)) A
  have e : (fun x => decide (x ∉ X)) = fun x => !decide (x ∈ X) := by funext x; simp
  rw [e]; exact this
theorem chain_length (y : Lay) : y.chainCls.length = y.B * (y.t - 1 + 1 + 1) := by
  simp [Lay.chainCls, List.length_flatMap]
theorem cnt_length (y : Lay) : y.cntCls.length = y.p + y.M0 * (y.p * 7 + 1 + 1 + 1) := by
  simp [Lay.cntCls, List.length_flatMap]
theorem check_length (y : Lay) : y.checkCls.length = y.B * (y.t * (y.Q * (y.ℓ * 2 + 1))) := by
  simp [Lay.checkCls, List.length_flatMap]
theorem opts_length (y : Lay) (coins : List Bool) (v : ℕ) :
    (opts y coins v).length = y.t * (y.ℓ + 1) := by
  simp [opts, List.length_flatMap]
theorem hitCls_length (y : Lay) (coins : List Bool) (X A : List ℕ) :
    (hitCls y coins X A).length = (y.t * (y.ℓ + 1)) ^ (A.filter fun x => decide (x ∉ X)).length := by
  simp only [hitCls, List.length_map, prodLists_length, List.map_map]
  have : (List.length ∘ opts y coins) = fun _ => y.t * (y.ℓ + 1) := by
    funext v; simp [opts_length]
  rw [this, List.map_const', List.prod_replicate]
theorem hit_count_le (y : Lay) (coins : List Bool) (X : List ℕ) (d : ℕ) (hd : 1 ≤ d)
    (S : List (List ℕ)) (hlen : ∀ A ∈ S, A.length ≤ d) (hX : ∀ A ∈ S, A = [] ∨ ∃ x ∈ A, x ∈ X) :
    (S.flatMap (hitCls y coins X)).length ≤ S.length * (y.t * (y.ℓ + 1)) ^ (d - 1) := by
  have hb : 1 ≤ y.t * (y.ℓ + 1) := Nat.one_le_iff_ne_zero.mpr (by have := t_pos y; positivity)
  rw [List.length_flatMap]
  have := List.sum_le_card_nsmul (S.map fun A => (hitCls y coins X A).length)
    ((y.t * (y.ℓ + 1)) ^ (d - 1)) (by
      intro n hn
      simp only [List.mem_map] at hn
      obtain ⟨A, hA, rfl⟩ := hn
      rw [hitCls_length]
      apply Nat.pow_le_pow_right hb
      rcases hX A hA with rfl | ⟨x, hx, hxX⟩
      · simp
      · have h1 := filt_len A X
        have h2 : 0 < (A.filter fun x => decide (x ∈ X)).length :=
          List.length_pos_of_mem (List.mem_filter.mpr ⟨hx, by simpa using hxX⟩)
        have := hlen A hA
        omega)
  simpa using this
theorem chain_ok (y : Lay) : ∀ cl ∈ y.chainCls, cl.length ≤ 3 ∧ ∀ l ∈ cl, l.1 < y.N := by
  have ht := t_pos y
  intro cl hcl
  simp only [Lay.chainCls, List.mem_flatMap, List.mem_range, List.mem_cons, List.mem_append,
    List.mem_map, List.not_mem_nil, or_false] at hcl
  obtain ⟨c, hc, hcl⟩ := hcl
  rcases hcl with (rfl | ⟨r, hr, rfl⟩) | rfl
  · refine ⟨by simp, ?_⟩
    intro l hl; simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact vY_lt y hc (by omega)
    · exact vW_lt y hc (by omega)
  · refine ⟨by simp, ?_⟩
    intro l hl; simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl
    · exact vY_lt y hc (by omega)
    · exact vY_lt y hc (by omega)
    · exact vW_lt y hc (by omega)
  · refine ⟨by simp, ?_⟩
    intro l hl; simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hl
    rcases hl with rfl
    exact vY_lt y hc (by omega)
theorem cnt_ok (y : Lay) : ∀ cl ∈ y.cntCls, cl.length ≤ 3 ∧ ∀ l ∈ cl, l.1 < y.N := by
  intro cl hcl
  simp only [Lay.cntCls, List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap,
    List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hcl
  rcases hcl with ⟨β, hβ, rfl⟩ | ⟨i, hi, hcl⟩
  · refine ⟨by simp, ?_⟩
    intro l hl; simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hl
    subst hl; exact vCB_lt y (Nat.zero_le _) hβ
  · have hx := xs_lt y i
    rcases hcl with ((rfl | rfl) | ⟨β, hβ, hcl⟩) | rfl
    · refine ⟨by simp, ?_⟩
      intro l hl; simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · exact vCC_lt y hi (Nat.zero_le _)
      · exact hx
    · refine ⟨by simp, ?_⟩
      intro l hl; simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · exact vCC_lt y hi (Nat.zero_le _)
      · exact hx
    · have ha := vCB_lt y (le_of_lt hi) hβ
      have hc := vCC_lt y hi (le_of_lt hβ)
      have ho := vCB_lt y (show i + 1 ≤ y.M0 by omega) hβ
      have hc' := vCC_lt y hi (show β + 1 ≤ y.p by omega)
      generalize y.vCB i β = a at ha hcl
      generalize y.vCC i β = c at hc hcl
      generalize y.vCB (i + 1) β = o at ho hcl
      generalize y.vCC i (β + 1) = c' at hc' hcl
      generalize y.N = N at ha hc ho hc' ⊢
      rcases hcl with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      · refine ⟨by simp, ?_⟩
        intro l hl
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl <;> with_reducible assumption
    · refine ⟨by simp, ?_⟩
      intro l hl; simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hl
      subst hl; exact vCC_lt y hi le_rfl
theorem check_ok (y : Lay) : ∀ cl ∈ y.checkCls, cl.length ≤ 3 ∧ ∀ l ∈ cl, l.1 < y.N := by
  intro cl hcl
  simp only [Lay.checkCls, List.mem_flatMap, List.mem_range, List.mem_cons,
    List.mem_singleton, List.not_mem_nil, or_false] at hcl
  obtain ⟨c, hc, r, hr, j, hj, hcl⟩ := hcl
  have hw := vW_lt y hc hr
  rcases hcl with rfl | ⟨β, hβ, rfl | rfl⟩
  · refine ⟨by simp, ?_⟩
    intro l hl; simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl
    · exact vP_lt y hc hr hj (by omega)
    · exact hw
    · exact vA_lt y hc hj
  · refine ⟨by simp, ?_⟩
    intro l hl; simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl
    · exact vP_lt y hc hr hj (by omega)
    · exact hw
    · exact vZ_lt y hc hj hβ
  · refine ⟨by simp, ?_⟩
    intro l hl; simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl
    · exact vP_lt y hc hr hj (by omega)
    · exact hw
    · exact vZ_lt y hc hj hβ
theorem opts_ok (y : Lay) (coins : List Bool) (v : ℕ) : ∀ l ∈ opts y coins v, l.1 < y.N := by
  intro l hl
  simp only [opts, List.mem_flatMap, List.mem_range, List.mem_cons, List.mem_map] at hl
  obtain ⟨r, hr, hl⟩ := hl
  have hc : hsh coins y.k v < y.B := hsh_lt _ _ _
  have hj : gsh coins y.k r v < y.Q := gsh_lt _ _ _ _
  rcases hl with rfl | ⟨β, hβ, rfl⟩
  · exact vP_lt y hc hr hj (by omega)
  · have : (v.testBit β).toNat ≤ 1 := Bool.toNat_le _
    exact vP_lt y hc hr hj (by omega)
theorem hit_ok (y : Lay) (coins : List Bool) (X A : List ℕ) (hX : y.nX = X.length) :
    ∀ cl ∈ hitCls y coins X A, cl.length ≤ A.length ∧ ∀ l ∈ cl, l.1 < y.N := by
  intro cl hcl
  simp only [hitCls, List.mem_map] at hcl
  obtain ⟨l', hl', rfl⟩ := hcl
  refine ⟨?_, ?_⟩
  · rw [List.length_append, List.length_map, prodLists_len _ l' hl', List.length_map]
    exact (filt_len A X).le
  · intro l hl
    rcases List.mem_append.mp hl with hl | hl
    · simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at hl
      obtain ⟨x, ⟨-, hx⟩, rfl⟩ := hl
      have := List.idxOf_lt_length_of_mem hx
      have := nX_le y
      simp only; omega
    · obtain ⟨o, ho, hlo⟩ := prodLists_mem _ l' hl' l hl
      simp only [List.mem_map] at ho
      obtain ⟨v, -, rfl⟩ := ho
      exact opts_ok y coins v l hlo
end ZS
end HSK

end



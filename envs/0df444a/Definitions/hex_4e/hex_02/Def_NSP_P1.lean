-- Prove2me | Definitions.hex_4e.hex_02.Def_NSP_P1
-- name    : NSP_P1
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T15:08:33.579198+00:00
-- url     : https://prove2.me/theorems/4e02f28c-3778-4dc2-b9df-8da272a52cc0
-- title:
--   NSP program unit 1: HL language and program code
-- statement:
--   Support library for the Nondual Stable Movement mission (program side, unit 1). It defines a small structured high-level language over the platform real-RAM machine (expressions with conditionals, two-variable array indices, counting loops), its denotational semantics, the frame logic used to reason about register agreement, and the concrete code of the bundle-method program (norm, dot product, penalty, subgradient solver, Monte Carlo centers, multiplicative-weights certificate, parameter computation and main loop), together with the encoding of the abstract algorithm state into registers and basic semantic lemmas.
-- source:
--   Martinez-Rubio, Guzman: Stable Movement for Nondual Lipschitz Convex Optimization (mission resource); formalization support library

import Definitions.hex_c8.hex_ba.Def_NSP_Core
import Definitions.hex_93.hex_af.Def_NondualStable_Optimization_RealMachine

section
open NondualStable.Optimization

namespace NSI

def NR : ℕ := 512
def NT : ℕ := 64
def QPB : ℕ := 576
def NN : ℕ := 256
def NTn : ℕ := 32
def NA : ℕ := 64
def rB : ℕ := 288
def rD : ℕ := 289
def rZ : ℕ := 290
def rQP : ℕ := 291
def rQG : ℕ := 292
def rOne : ℕ := 293

def tR (k : ℕ) : ℕ := NR + k

def tN (k : ℕ) : ℕ := NN + k

def tNE (k : ℕ) : ℕ := NN + 2 + k

inductive RE where
  | var (x : Fin NR)
  | arr (A : Fin NA) (i j : Fin NN)
  | qp (i : Fin NN)
  | qg (i : Fin NN)
  | const (c : ℝ)
  | ofNat (i : Fin NN)
  | add (e₁ e₂ : RE)
  | sub (e₁ e₂ : RE)
  | mul (e₁ e₂ : RE)
  | div (e₁ e₂ : RE)
  | pow (e : RE) (num den : Fin NN)
  | log (e : RE)

  | ite (e₁ e₂ e₃ e₄ : RE)

inductive NE where
  | var (i : Fin NN)
  | const (c : ℕ)
  | add (e₁ e₂ : NE)
  | sub (e₁ e₂ : NE)

inductive Cmd where
  | skip
  | setR (x : Fin NR) (e : RE)
  | setN (i : Fin NN) (e : NE)
  | setA (A : Fin NA) (i j : Fin NN) (e : RE)
  | setQP (i : Fin NN) (e : RE)
  | seq (c₁ c₂ : Cmd)
  | ifR (e₁ e₂ : RE) (c₁ c₂ : Cmd)
  | ifN (e₁ e₂ : NE) (c₁ c₂ : Cmd)
  | loop (i n : Fin NN) (body : Cmd)
  | gauss (x : Fin NR)
  | query (x : Fin NR)

  | ceilN (i : Fin NN) (e : RE)

structure HState (d : ℕ) where
  r : Fin NR → ℝ
  n : Fin NN → ℕ
  qp : ℕ → ℝ
  qg : ℕ → ℝ
  arr : Fin NA → ℕ → ℝ
  cursor : ℕ
  history : History d
  clock : ℕ

noncomputable def powG (x : ℝ) (num den : ℕ) : ℝ :=
  if den = 0 then 0 else (max x 0) ^ ((num : ℝ) / (den : ℝ))

noncomputable def logG (x : ℝ) : ℝ := if 0 < x then Real.log x else 0

noncomputable def RE.eval {d : ℕ} (σ : HState d) : RE → ℝ
  | .var x => σ.r x
  | .arr A i j => σ.arr A (σ.n i + σ.n j)
  | .qp i => if σ.n i < d then σ.qp (σ.n i) else 0
  | .qg i => if σ.n i < d then σ.qg (σ.n i) else 0
  | .const c => c
  | .ofNat i => (σ.n i : ℝ)
  | .add e₁ e₂ => RE.eval σ e₁ + RE.eval σ e₂
  | .sub e₁ e₂ => RE.eval σ e₁ - RE.eval σ e₂
  | .mul e₁ e₂ => RE.eval σ e₁ * RE.eval σ e₂
  | .div e₁ e₂ => RE.eval σ e₁ / RE.eval σ e₂
  | .pow e num den => powG (RE.eval σ e) (σ.n num) (σ.n den)
  | .log e => logG (RE.eval σ e)
  | .ite e₁ e₂ e₃ e₄ => if RE.eval σ e₁ < RE.eval σ e₂ then RE.eval σ e₃ else RE.eval σ e₄

def NE.eval {d : ℕ} (σ : HState d) : NE → ℕ
  | .var i => σ.n i
  | .const c => c
  | .add e₁ e₂ => NE.eval σ e₁ + NE.eval σ e₂
  | .sub e₁ e₂ => NE.eval σ e₁ - NE.eval σ e₂

def RE.len : RE → ℕ
  | .var _ => 2
  | .arr _ _ _ => 11
  | .qp _ => 5
  | .qg _ => 5
  | .const _ => 1
  | .ofNat _ => 1
  | .add e₁ e₂ => RE.len e₁ + RE.len e₂ + 1
  | .sub e₁ e₂ => RE.len e₁ + RE.len e₂ + 1
  | .mul e₁ e₂ => RE.len e₁ + RE.len e₂ + 1
  | .div e₁ e₂ => RE.len e₁ + RE.len e₂ + 6
  | .pow e _ _ => RE.len e + 7
  | .log e => RE.len e + 5
  | .ite e₁ e₂ e₃ e₄ => RE.len e₁ + RE.len e₂ + RE.len e₃ + RE.len e₄ + 2

def NE.len : NE → ℕ
  | .var _ => 1
  | .const _ => 1
  | .add e₁ e₂ => NE.len e₁ + NE.len e₂ + 1
  | .sub e₁ e₂ => NE.len e₁ + NE.len e₂ + 1

def RE.depth : RE → ℕ
  | .add e₁ e₂ => max (RE.depth e₁) (RE.depth e₂ + 1)
  | .sub e₁ e₂ => max (RE.depth e₁) (RE.depth e₂ + 1)
  | .mul e₁ e₂ => max (RE.depth e₁) (RE.depth e₂ + 1)
  | .div e₁ e₂ => max (max (RE.depth e₁) (RE.depth e₂ + 1)) 2
  | .pow e _ _ => max (RE.depth e) 1
  | .log e => max (RE.depth e) 1
  | .ite e₁ e₂ e₃ e₄ => max (max (RE.depth e₁) (RE.depth e₂ + 1)) (max (RE.depth e₃) (RE.depth e₄))
  | _ => 0

def NE.depth : NE → ℕ
  | .add e₁ e₂ => max (NE.depth e₁) (NE.depth e₂ + 1)
  | .sub e₁ e₂ => max (NE.depth e₁) (NE.depth e₂ + 1)
  | _ => 0

def addrArr (A : Fin NA) (i j : Fin NN) : List Instruction :=
  [.natAdd (tN 0) i j,
   .natAdd (tN 0) (tN 0) (tN 0), .natAdd (tN 0) (tN 0) (tN 0), .natAdd (tN 0) (tN 0) (tN 0),
   .natAdd (tN 0) (tN 0) (tN 0), .natAdd (tN 0) (tN 0) (tN 0), .natAdd (tN 0) (tN 0) (tN 0),
   .natAdd (tN 0) (tN 0) rB, .natConst (tN 1) A, .natAdd (tN 0) (tN 0) (tN 1)]

def RE.compile : RE → ℕ → ℕ → List Instruction
  | .var x, k, _ => [.const (tR k) 0, .add (tR k) (tR k) x]
  | .arr A i j, k, _ => addrArr A i j ++ [.load (tR k) (tN 0)]
  | .qp i, k, b => [.natLess i rD (b + 1) (b + 4), .natAdd (tN 0) rQP i, .load (tR k) (tN 0),
      .jump (b + 5), .const (tR k) 0]
  | .qg i, k, b => [.natLess i rD (b + 1) (b + 4), .natAdd (tN 0) rQG i, .load (tR k) (tN 0),
      .jump (b + 5), .const (tR k) 0]
  | .const c, k, _ => [.const (tR k) c]
  | .ofNat i, k, _ => [.ofNat (tR k) i]
  | .add e₁ e₂, k, b =>
      let c₁ := RE.compile e₁ k b
      let c₂ := RE.compile e₂ (k + 1) (b + c₁.length)
      c₁ ++ c₂ ++ [.add (tR k) (tR k) (tR (k + 1))]
  | .sub e₁ e₂, k, b =>
      let c₁ := RE.compile e₁ k b
      let c₂ := RE.compile e₂ (k + 1) (b + c₁.length)
      c₁ ++ c₂ ++ [.sub (tR k) (tR k) (tR (k + 1))]
  | .mul e₁ e₂, k, b =>
      let c₁ := RE.compile e₁ k b
      let c₂ := RE.compile e₂ (k + 1) (b + c₁.length)
      c₁ ++ c₂ ++ [.mul (tR k) (tR k) (tR (k + 1))]
  | .div e₁ e₂, k, b =>
      let c₁ := RE.compile e₁ k b
      let c₂ := RE.compile e₂ (k + 1) (b + c₁.length)
      let b' := b + c₁.length + c₂.length
      c₁ ++ c₂ ++
        [.const (tR (k + 2)) 0,
         .less (tR (k + 1)) (tR (k + 2)) (b' + 3) (b' + 2),
         .less (tR (k + 2)) (tR (k + 1)) (b' + 3) (b' + 5),
         .div (tR k) (tR k) (tR (k + 1)),
         .jump (b' + 6),
         .const (tR k) 0]
  | .pow e num den, k, b =>
      let c₁ := RE.compile e k b
      let b' := b + c₁.length
      c₁ ++
        [.natLess rZ den (b' + 1) (b' + 6),
         .const (tR (k + 1)) 0,
         .less (tR k) (tR (k + 1)) (b' + 3) (b' + 4),
         .const (tR k) 0,
         .power (tR k) (tR k) num den,
         .jump (b' + 7),
         .const (tR k) 0]
  | .log e, k, b =>
      let c₁ := RE.compile e k b
      let b' := b + c₁.length
      c₁ ++
        [.const (tR (k + 1)) 0,
         .less (tR (k + 1)) (tR k) (b' + 2) (b' + 4),
         .log (tR k) (tR k),
         .jump (b' + 5),
         .const (tR k) 0]
  | .ite e₁ e₂ e₃ e₄, k, b =>
      let c₁ := RE.compile e₁ k b
      let c₂ := RE.compile e₂ (k + 1) (b + c₁.length)
      let b₁ := b + c₁.length + c₂.length + 1
      let c₃ := RE.compile e₃ k b₁
      let b₂ := b₁ + c₃.length + 1
      let c₄ := RE.compile e₄ k b₂
      c₁ ++ c₂ ++ [.less (tR k) (tR (k + 1)) b₁ b₂] ++ c₃ ++ [.jump (b₂ + c₄.length)] ++ c₄

def NE.compile : NE → ℕ → List Instruction
  | .var i, k => [.natAdd (tNE k) i rZ]
  | .const c, k => [.natConst (tNE k) c]
  | .add e₁ e₂, k => NE.compile e₁ k ++ NE.compile e₂ (k + 1) ++ [.natAdd (tNE k) (tNE k) (tNE (k + 1))]
  | .sub e₁ e₂, k => NE.compile e₁ k ++ NE.compile e₂ (k + 1) ++ [.natSub (tNE k) (tNE k) (tNE (k + 1))]

def Cmd.compile : Cmd → ℕ → List Instruction
  | .skip, _ => []
  | .setR x e, b => RE.compile e 0 b ++ [.const x 0, .add x x (tR 0)]
  | .setN i e, _ => NE.compile e 0 ++ [.natAdd i (tNE 0) rZ]
  | .setA A i j e, b => RE.compile e 0 b ++ addrArr A i j ++ [.store (tN 0) (tR 0)]
  | .setQP i e, b =>
      let c := RE.compile e 0 b
      let b' := b + c.length
      c ++ [.natLess i rD (b' + 1) (b' + 3), .natAdd (tN 0) rQP i, .store (tN 0) (tR 0)]
  | .seq c₁ c₂, b =>
      let k₁ := Cmd.compile c₁ b
      k₁ ++ Cmd.compile c₂ (b + k₁.length)
  | .ifR e₁ e₂ c₁ c₂, b =>
      let x₁ := RE.compile e₁ 0 b
      let x₂ := RE.compile e₂ 1 (b + x₁.length)
      let b₁ := b + x₁.length + x₂.length + 1
      let k₁ := Cmd.compile c₁ b₁
      let b₂ := b₁ + k₁.length + 1
      let k₂ := Cmd.compile c₂ b₂
      x₁ ++ x₂ ++ [.less (tR 0) (tR 1) b₁ b₂] ++ k₁ ++ [.jump (b₂ + k₂.length)] ++ k₂
  | .ifN e₁ e₂ c₁ c₂, b =>
      let x₁ := NE.compile e₁ 0
      let x₂ := NE.compile e₂ 1
      let b₁ := b + x₁.length + x₂.length + 1
      let k₁ := Cmd.compile c₁ b₁
      let b₂ := b₁ + k₁.length + 1
      let k₂ := Cmd.compile c₂ b₂
      x₁ ++ x₂ ++ [.natLess (tNE 0) (tNE 1) b₁ b₂] ++ k₁ ++ [.jump (b₂ + k₂.length)] ++ k₂
  | .loop i n body, b =>
      let k := Cmd.compile body (b + 2)
      [.natConst i 0, .natLess i n (b + 2) (b + 2 + k.length + 2)] ++ k ++
        [.natAdd i i rOne, .jump (b + 1)]
  | .gauss x, _ => [.gaussian x]
  | .query x, _ => [.query rQP x rQG]
  | .ceilN i e, b =>
      let c := RE.compile e 0 b
      let b' := b + c.length
      c ++ [.natConst i 0, .ofNat (tR 1) i, .less (tR 1) (tR 0) (b' + 3) (b' + 5),
        .natAdd i i rOne, .jump (b' + 1)]

noncomputable def den {d : ℕ} (O : Oracle d) (ω : Tape) : Cmd → HState d → HState d
  | .skip, σ => σ
  | .setR x e, σ => {σ with r := Function.update σ.r x (e.eval σ), clock := σ.clock + e.len + 2}
  | .setN i e, σ => {σ with n := Function.update σ.n i (e.eval σ), clock := σ.clock + e.len + 1}
  | .setA A i j e, σ =>
      {σ with arr := Function.update σ.arr A (Function.update (σ.arr A) (σ.n i + σ.n j) (e.eval σ)),
              clock := σ.clock + e.len + 11}
  | .setQP i e, σ =>
      if σ.n i < d then
        {σ with qp := Function.update σ.qp (σ.n i) (e.eval σ), clock := σ.clock + e.len + 3}
      else {σ with clock := σ.clock + e.len + 3}
  | .seq c₁ c₂, σ => den O ω c₂ (den O ω c₁ σ)
  | .ifR e₁ e₂ c₁ c₂, σ =>
      let σ' := {σ with clock := σ.clock + e₁.len + e₂.len + 2}
      if e₁.eval σ < e₂.eval σ then den O ω c₁ σ' else den O ω c₂ σ'
  | .ifN e₁ e₂ c₁ c₂, σ =>
      let σ' := {σ with clock := σ.clock + e₁.len + e₂.len + 2}
      if e₁.eval σ < e₂.eval σ then den O ω c₁ σ' else den O ω c₂ σ'
  | .loop i n body, σ =>
      let σ₀ : HState d := {σ with n := Function.update σ.n i 0, clock := σ.clock + 1}
      let step : HState d → HState d := fun τ =>
        let τ' := den O ω body {τ with clock := τ.clock + 1}
        {τ' with n := Function.update τ'.n i (τ'.n i + 1), clock := τ'.clock + 2}
      let τ := step^[σ.n n] σ₀
      {τ with clock := τ.clock + 1}
  | .gauss x, σ =>
      {σ with r := Function.update σ.r x (ω σ.cursor), cursor := σ.cursor + 1,
              clock := σ.clock + 1}
  | .query x, σ =>
      let pt : Vec d := fun j => σ.qp j
      let ans := O σ.history pt
      {σ with r := Function.update σ.r x ans.val,
              qg := fun j => if h : j < d then ans.grad ⟨j, h⟩ else σ.qg j,
              history := σ.history ++ [⟨pt, ans⟩],
              clock := σ.clock + 1}
  | .ceilN i e, σ =>
      {σ with n := Function.update σ.n i ⌈e.eval σ⌉₊, clock := σ.clock + e.len + 3 + 4 * ⌈e.eval σ⌉₊}

def Cmd.wN (j : Fin NN) : Cmd → Bool
  | .setN i _ => i == j
  | .seq c₁ c₂ => Cmd.wN j c₁ || Cmd.wN j c₂
  | .ifR _ _ c₁ c₂ => Cmd.wN j c₁ || Cmd.wN j c₂
  | .ifN _ _ c₁ c₂ => Cmd.wN j c₁ || Cmd.wN j c₂
  | .loop i _ body => i == j || Cmd.wN j body
  | .ceilN i _ => i == j
  | _ => false

def Cmd.wR (x : Fin NR) : Cmd → Bool
  | .setR y _ => y == x
  | .seq c₁ c₂ => Cmd.wR x c₁ || Cmd.wR x c₂
  | .ifR _ _ c₁ c₂ => Cmd.wR x c₁ || Cmd.wR x c₂
  | .ifN _ _ c₁ c₂ => Cmd.wR x c₁ || Cmd.wR x c₂
  | .loop _ _ body => Cmd.wR x body
  | .gauss y => y == x
  | .query y => y == x
  | _ => false

def Cmd.wA (A : Fin NA) : Cmd → Bool
  | .setA B _ _ _ => B == A
  | .seq c₁ c₂ => Cmd.wA A c₁ || Cmd.wA A c₂
  | .ifR _ _ c₁ c₂ => Cmd.wA A c₁ || Cmd.wA A c₂
  | .ifN _ _ c₁ c₂ => Cmd.wA A c₁ || Cmd.wA A c₂
  | .loop _ _ body => Cmd.wA A body
  | _ => false

def Cmd.wQP : Cmd → Bool
  | .setQP _ _ => true
  | .seq c₁ c₂ => Cmd.wQP c₁ || Cmd.wQP c₂
  | .ifR _ _ c₁ c₂ => Cmd.wQP c₁ || Cmd.wQP c₂
  | .ifN _ _ c₁ c₂ => Cmd.wQP c₁ || Cmd.wQP c₂
  | .loop _ _ body => Cmd.wQP body
  | _ => false

def Cmd.hasQuery : Cmd → Bool
  | .query _ => true
  | .seq c₁ c₂ => Cmd.hasQuery c₁ || Cmd.hasQuery c₂
  | .ifR _ _ c₁ c₂ => Cmd.hasQuery c₁ || Cmd.hasQuery c₂
  | .ifN _ _ c₁ c₂ => Cmd.hasQuery c₁ || Cmd.hasQuery c₂
  | .loop _ _ body => Cmd.hasQuery body
  | _ => false

def Cmd.hasGauss : Cmd → Bool
  | .gauss _ => true
  | .seq c₁ c₂ => Cmd.hasGauss c₁ || Cmd.hasGauss c₂
  | .ifR _ _ c₁ c₂ => Cmd.hasGauss c₁ || Cmd.hasGauss c₂
  | .ifN _ _ c₁ c₂ => Cmd.hasGauss c₁ || Cmd.hasGauss c₂
  | .loop _ _ body => Cmd.hasGauss body
  | _ => false

def Cmd.WF : Cmd → Prop
  | .setR _ e => RE.depth e ≤ 60
  | .setA _ _ _ e => RE.depth e ≤ 60
  | .ceilN _ e => RE.depth e ≤ 60
  | .setQP _ e => RE.depth e ≤ 60
  | .setN _ e => NE.depth e ≤ 28
  | .seq c₁ c₂ => Cmd.WF c₁ ∧ Cmd.WF c₂
  | .ifR e₁ e₂ c₁ c₂ => RE.depth e₁ ≤ 60 ∧ RE.depth e₂ ≤ 60 ∧ Cmd.WF c₁ ∧ Cmd.WF c₂
  | .ifN e₁ e₂ c₁ c₂ => NE.depth e₁ ≤ 28 ∧ NE.depth e₂ ≤ 28 ∧ Cmd.WF c₁ ∧ Cmd.WF c₂
  | .loop i n body => i ≠ n ∧ Cmd.wN i body = false ∧ Cmd.wN n body = false ∧ Cmd.WF body
  | _ => True

def prologue : List Instruction :=
  [.natConst rZ 0, .natConst rOne 1, .natAdd rD 0 rZ, .natConst rQP QPB,
   .natAdd rQG rQP rD, .natAdd rB rQG rD]

def mkProgram (main : Cmd) (x : Fin NR) : Program :=
  prologue ++ Cmd.compile main prologue.length ++ [.halt x rQP]

noncomputable def hInit (d T : ℕ) (G R ε δ : ℝ) : HState d where
  r := fun x => if x.val = 0 then G else if x.val = 1 then R else if x.val = 2 then ε
    else if x.val = 3 then δ else 0
  n := fun i => if i.val = 0 then d else if i.val = 1 then T else 0
  qp := fun _ => 0
  qg := fun _ => 0
  arr := fun _ _ => 0
  cursor := 0
  history := []
  clock := 0

structure Rel {d : ℕ} (σ : HState d) (M : MachineState d) : Prop where
  r : ∀ x : Fin NR, M.realReg x = σ.r x
  n : ∀ i : Fin NN, M.natReg i = σ.n i
  qp : ∀ j < d, M.realReg (QPB + j) = σ.qp j
  qg : ∀ j < d, M.realReg (QPB + d + j) = σ.qg j
  arr : ∀ (A : Fin NA) (i : ℕ), M.realReg (QPB + 2 * d + NA * i + A) = σ.arr A i
  rB : M.natReg rB = QPB + 2 * d
  rD : M.natReg rD = d
  rZ : M.natReg rZ = 0
  rQP : M.natReg rQP = QPB
  rQG : M.natReg rQG = QPB + d
  rOne : M.natReg rOne = 1
  cursor : M.cursor = σ.cursor
  history : M.history = σ.history
  fault : M.fault = false
  stopped : M.stopped = false

def encHist {d : ℕ} (h : History d) : ℕ × (ℕ → Vec d × (ℝ × Vec d)) :=
  (h.length, fun i => match h[i]? with
    | some o => (o.point, (o.answer.val, o.answer.grad))
    | none => (0, (0, 0)))

def HState.enc {d : ℕ} (σ : HState d) :
    (Fin NR → ℝ) × (Fin NN → ℕ) × (ℕ → ℝ) × (ℕ → ℝ) × (Fin NA → ℕ → ℝ) × ℕ ×
      (ℕ × (ℕ → Vec d × (ℝ × Vec d))) × ℕ :=
  (σ.r, σ.n, σ.qp, σ.qg, σ.arr, σ.cursor, encHist σ.history, σ.clock)

instance instMeasurableSpaceHState {d : ℕ} : MeasurableSpace (HState d) :=
  MeasurableSpace.comap HState.enc inferInstance

end NSI
end

section
open NondualStable.Optimization

namespace NSI

instance : NeZero NR := ⟨by decide⟩
instance : NeZero NN := ⟨by decide⟩
instance : NeZero NA := ⟨by decide⟩

variable {d : ℕ}

structure Agree (c : Cmd) (σ τ : HState d) : Prop where
  r : ∀ x, c.wR x = false → τ.r x = σ.r x
  n : ∀ i, c.wN i = false → τ.n i = σ.n i
  arr : ∀ A, c.wA A = false → τ.arr A = σ.arr A
  qp : c.wQP = false → τ.qp = σ.qp
  qg : c.hasQuery = false → τ.qg = σ.qg
  hist : c.hasQuery = false → τ.history = σ.history
  cursor : c.hasGauss = false → τ.cursor = σ.cursor
  clock : σ.clock ≤ τ.clock

structure Sub (c c' : Cmd) : Prop where
  r : ∀ x, c'.wR x = false → c.wR x = false
  n : ∀ i, c'.wN i = false → c.wN i = false
  arr : ∀ A, c'.wA A = false → c.wA A = false
  qp : c'.wQP = false → c.wQP = false
  q : c'.hasQuery = false → c.hasQuery = false
  g : c'.hasGauss = false → c.hasGauss = false

theorem Sub.refl (c : Cmd) : Sub c c := ⟨fun _ h => h, fun _ h => h, fun _ h => h, id, id, id⟩

theorem Sub.trans {c₁ c₂ c₃ : Cmd} (h₁ : Sub c₁ c₂) (h₂ : Sub c₂ c₃) : Sub c₁ c₃ :=
  ⟨fun x h => h₁.r x (h₂.r x h), fun x h => h₁.n x (h₂.n x h), fun x h => h₁.arr x (h₂.arr x h),
    fun h => h₁.qp (h₂.qp h), fun h => h₁.q (h₂.q h), fun h => h₁.g (h₂.g h)⟩

theorem sub_seq_left (c₁ c₂ : Cmd) : Sub c₁ (.seq c₁ c₂) := by
  constructor <;> intros <;> simp_all [Cmd.wR, Cmd.wN, Cmd.wA, Cmd.wQP, Cmd.hasQuery, Cmd.hasGauss]

theorem sub_seq_right (c₁ c₂ : Cmd) : Sub c₂ (.seq c₁ c₂) := by
  constructor <;> intros <;> simp_all [Cmd.wR, Cmd.wN, Cmd.wA, Cmd.wQP, Cmd.hasQuery, Cmd.hasGauss]

theorem sub_ifR_left (e₁ e₂ : RE) (c₁ c₂ : Cmd) : Sub c₁ (.ifR e₁ e₂ c₁ c₂) := by
  constructor <;> intros <;> simp_all [Cmd.wR, Cmd.wN, Cmd.wA, Cmd.wQP, Cmd.hasQuery, Cmd.hasGauss]

theorem sub_ifR_right (e₁ e₂ : RE) (c₁ c₂ : Cmd) : Sub c₂ (.ifR e₁ e₂ c₁ c₂) := by
  constructor <;> intros <;> simp_all [Cmd.wR, Cmd.wN, Cmd.wA, Cmd.wQP, Cmd.hasQuery, Cmd.hasGauss]

theorem sub_ifN_left (e₁ e₂ : NE) (c₁ c₂ : Cmd) : Sub c₁ (.ifN e₁ e₂ c₁ c₂) := by
  constructor <;> intros <;> simp_all [Cmd.wR, Cmd.wN, Cmd.wA, Cmd.wQP, Cmd.hasQuery, Cmd.hasGauss]

theorem sub_ifN_right (e₁ e₂ : NE) (c₁ c₂ : Cmd) : Sub c₂ (.ifN e₁ e₂ c₁ c₂) := by
  constructor <;> intros <;> simp_all [Cmd.wR, Cmd.wN, Cmd.wA, Cmd.wQP, Cmd.hasQuery, Cmd.hasGauss]

theorem sub_loop (i n : Fin NN) (body : Cmd) : Sub body (.loop i n body) := by
  constructor <;> intros <;> simp_all [Cmd.wR, Cmd.wN, Cmd.wA, Cmd.wQP, Cmd.hasQuery, Cmd.hasGauss]

theorem Agree.refl (c : Cmd) (σ : HState d) : Agree c σ σ :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ => rfl, le_rfl⟩

theorem Agree.trans {c : Cmd} {σ τ υ : HState d} (h₁ : Agree c σ τ) (h₂ : Agree c τ υ) :
    Agree c σ υ :=
  ⟨fun x h => (h₂.r x h).trans (h₁.r x h), fun x h => (h₂.n x h).trans (h₁.n x h),
    fun x h => (h₂.arr x h).trans (h₁.arr x h), fun h => (h₂.qp h).trans (h₁.qp h),
    fun h => (h₂.qg h).trans (h₁.qg h), fun h => (h₂.hist h).trans (h₁.hist h),
    fun h => (h₂.cursor h).trans (h₁.cursor h), h₁.clock.trans h₂.clock⟩

theorem Agree.weaken {c c' : Cmd} {σ τ : HState d} (hs : Sub c c') (h : Agree c σ τ) :
    Agree c' σ τ :=
  ⟨fun x hx => h.r x (hs.r x hx), fun x hx => h.n x (hs.n x hx), fun x hx => h.arr x (hs.arr x hx),
    fun hx => h.qp (hs.qp hx), fun hx => h.qg (hs.q hx), fun hx => h.hist (hs.q hx),
    fun hx => h.cursor (hs.g hx), h.clock⟩

theorem Agree.clockUp (c : Cmd) (σ : HState d) (k : ℕ) :
    Agree c σ {σ with clock := σ.clock + k} :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ => rfl, Nat.le_add_right _ _⟩

theorem Agree.clockSet (c : Cmd) (σ : HState d) (k : ℕ) (h : σ.clock ≤ k) :
    Agree c σ {σ with clock := k} :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ => rfl, h⟩

noncomputable def loopStep (O : Oracle d) (ω : Tape) (i : Fin NN) (body : Cmd) (τ : HState d) :
    HState d :=
  let τ' := den O ω body {τ with clock := τ.clock + 1}
  {τ' with n := Function.update τ'.n i (τ'.n i + 1), clock := τ'.clock + 2}

def loopInit (i : Fin NN) (σ : HState d) : HState d :=
  {σ with n := Function.update σ.n i 0, clock := σ.clock + 1}

theorem den_loop_eq (O : Oracle d) (ω : Tape) (i n : Fin NN) (body : Cmd) (σ : HState d) :
    den O ω (.loop i n body) σ =
      {((loopStep O ω i body)^[σ.n n] (loopInit i σ)) with
        clock := ((loopStep O ω i body)^[σ.n n] (loopInit i σ)).clock + 1} := rfl

theorem loopStep_clock (O : Oracle d) (ω : Tape) (i : Fin NN) (body : Cmd) (τ : HState d) :
    (loopStep O ω i body τ).clock = (den O ω body {τ with clock := τ.clock + 1}).clock + 2 := rfl

theorem agree_loopInit (i n : Fin NN) (body : Cmd) (σ : HState d) :
    Agree (.loop i n body) σ (loopInit i σ) := by
  refine ⟨fun _ _ => rfl, fun j hj => ?_, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ => rfl, Nat.le_add_right _ _⟩
  have : i ≠ j := by
    intro h; subst h; simp [Cmd.wN] at hj
  simp [loopInit, Function.update_of_ne (Ne.symm this)]

theorem agree_den (O : Oracle d) (ω : Tape) (c : Cmd) (σ : HState d) :
    Agree c σ (den O ω c σ) := by
  induction c generalizing σ with
  | skip => exact Agree.refl _ _
  | setR x e =>
    refine ⟨fun y hy => ?_, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl,
      fun _ => rfl, fun _ => rfl, by simp [den]; omega⟩
    have : y ≠ x := by intro h; subst h; simp [Cmd.wR] at hy
    simp [den, Function.update_of_ne this]
  | setN i e =>
    refine ⟨fun _ _ => rfl, fun j hj => ?_, fun _ _ => rfl, fun _ => rfl, fun _ => rfl,
      fun _ => rfl, fun _ => rfl, by simp [den]; omega⟩
    have : j ≠ i := by intro h; subst h; simp [Cmd.wN] at hj
    simp [den, Function.update_of_ne this]
  | setA A i j e =>
    refine ⟨fun _ _ => rfl, fun _ _ => rfl, fun B hB => ?_, fun _ => rfl, fun _ => rfl,
      fun _ => rfl, fun _ => rfl, by simp [den]; omega⟩
    have : B ≠ A := by intro h; subst h; simp [Cmd.wA] at hB
    simp [den, Function.update_of_ne this]
  | setQP i e =>
    refine ⟨fun _ _ => ?_, fun _ _ => ?_, fun _ _ => ?_, fun h => ?_, fun _ => ?_,
      fun _ => ?_, fun _ => ?_, ?_⟩ <;> simp only [den] <;> split_ifs <;> simp_all [Cmd.wQP] <;> omega
  | seq c₁ c₂ ih₁ ih₂ =>
    exact ((ih₁ σ).weaken (sub_seq_left c₁ c₂)).trans ((ih₂ _).weaken (sub_seq_right c₁ c₂))
  | ifR e₁ e₂ c₁ c₂ ih₁ ih₂ =>
    simp only [den]
    split_ifs
    · exact (Agree.clockSet _ σ _ (by omega)).trans ((ih₁ _).weaken (sub_ifR_left e₁ e₂ c₁ c₂))
    · exact (Agree.clockSet _ σ _ (by omega)).trans ((ih₂ _).weaken (sub_ifR_right e₁ e₂ c₁ c₂))
  | ifN e₁ e₂ c₁ c₂ ih₁ ih₂ =>
    simp only [den]
    split_ifs
    · exact (Agree.clockSet _ σ _ (by omega)).trans ((ih₁ _).weaken (sub_ifN_left e₁ e₂ c₁ c₂))
    · exact (Agree.clockSet _ σ _ (by omega)).trans ((ih₂ _).weaken (sub_ifN_right e₁ e₂ c₁ c₂))
  | loop i n body ih =>
    rw [den_loop_eq]
    have hstep : ∀ τ : HState d, Agree (.loop i n body) τ (loopStep O ω i body τ) := by
      intro τ
      have h1 := ((Agree.clockUp body τ 1).trans (ih _)).weaken (sub_loop i n body)
      refine ⟨h1.r, fun j hj => ?_, h1.arr, h1.qp, h1.qg, h1.hist, h1.cursor, ?_⟩
      · have : i ≠ j := by intro h; subst h; simp [Cmd.wN] at hj
        simp only [loopStep]
        rw [Function.update_of_ne (Ne.symm this)]
        exact h1.n j hj
      · simp only [loopStep]; have := h1.clock; omega
    have hit : ∀ m, Agree (.loop i n body) σ ((loopStep O ω i body)^[m] (loopInit i σ)) := by
      intro m
      induction m with
      | zero => exact agree_loopInit i n body σ
      | succ m ihm =>
        rw [Function.iterate_succ_apply']
        exact ihm.trans (hstep _)
    exact (hit _).trans (Agree.clockUp _ _ 1)
  | gauss x =>
    refine ⟨fun y hy => ?_, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl,
      fun _ => rfl, fun h => ?_, by simp [den]⟩
    · have : y ≠ x := by intro h; subst h; simp [Cmd.wR] at hy
      simp [den, Function.update_of_ne this]
    · simp [Cmd.hasGauss] at h
  | query x =>
    refine ⟨fun y hy => ?_, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun h => ?_,
      fun h => ?_, fun _ => rfl, by simp [den]⟩
    · have : y ≠ x := by intro h; subst h; simp [Cmd.wR] at hy
      simp [den, Function.update_of_ne this]
    · simp [Cmd.hasQuery] at h
    · simp [Cmd.hasQuery] at h
  | ceilN i e =>
    refine ⟨fun _ _ => rfl, fun j hj => ?_, fun _ _ => rfl, fun _ => rfl, fun _ => rfl,
      fun _ => rfl, fun _ => rfl, by simp [den]; omega⟩
    have : j ≠ i := by intro h; subst h; simp [Cmd.wN] at hj
    simp [den, Function.update_of_ne this]

theorem den_clock_le (O : Oracle d) (ω : Tape) (c : Cmd) (σ : HState d) :
    σ.clock ≤ (den O ω c σ).clock := (agree_den O ω c σ).clock

theorem den_r (O : Oracle d) (ω : Tape) {c : Cmd} {x : Fin NR} (h : c.wR x = false)
    (σ : HState d) : (den O ω c σ).r x = σ.r x := (agree_den O ω c σ).r x h

theorem den_n (O : Oracle d) (ω : Tape) {c : Cmd} {i : Fin NN} (h : c.wN i = false)
    (σ : HState d) : (den O ω c σ).n i = σ.n i := (agree_den O ω c σ).n i h

theorem den_arr (O : Oracle d) (ω : Tape) {c : Cmd} {A : Fin NA} (h : c.wA A = false)
    (σ : HState d) : (den O ω c σ).arr A = σ.arr A := (agree_den O ω c σ).arr A h

theorem loop_rule (O : Oracle d) (ω : Tape) (i n : Fin NN) (body : Cmd) (σ : HState d)
    (I : ℕ → HState d → Prop) (hwi : body.wN i = false)
    (h0 : I 0 (loopInit i σ))
    (hs : ∀ j < σ.n n, ∀ τ, I j τ → τ.n i = j → Agree (.loop i n body) σ τ →
       I (j + 1) (loopStep O ω i body τ)) :
    ∃ τ, I (σ.n n) τ ∧ τ.n i = σ.n n ∧ Agree (.loop i n body) σ τ ∧
      den O ω (.loop i n body) σ = {τ with clock := τ.clock + 1} := by
  have key : ∀ m ≤ σ.n n, I m ((loopStep O ω i body)^[m] (loopInit i σ)) ∧
      ((loopStep O ω i body)^[m] (loopInit i σ)).n i = m ∧
      Agree (.loop i n body) σ ((loopStep O ω i body)^[m] (loopInit i σ)) := by
    intro m
    induction m with
    | zero => intro _; exact ⟨h0, by simp [loopInit], agree_loopInit i n body σ⟩
    | succ m ihm =>
      intro hm
      obtain ⟨hI, hn, hA⟩ := ihm (by omega)
      rw [Function.iterate_succ_apply']
      refine ⟨hs m (by omega) _ hI hn hA, ?_, ?_⟩
      · simp only [loopStep, Function.update_self]
        rw [den_n O ω hwi]; simpa using hn
      · refine hA.trans ?_
        set τ := (loopStep O ω i body)^[m] (loopInit i σ)
        have h1 := ((Agree.clockUp body τ 1).trans (agree_den O ω body _)).weaken
          (sub_loop i n body)
        refine ⟨h1.r, fun j hj => ?_, h1.arr, h1.qp, h1.qg, h1.hist, h1.cursor, ?_⟩
        · have : i ≠ j := by intro h; subst h; simp [Cmd.wN] at hj
          simp only [loopStep]
          rw [Function.update_of_ne (Ne.symm this)]
          exact h1.n j hj
        · simp only [loopStep]; have := h1.clock; omega
  obtain ⟨hI, hn, hA⟩ := key (σ.n n) le_rfl
  exact ⟨_, hI, hn, hA, den_loop_eq O ω i n body σ⟩

def seqs : List Cmd → Cmd
  | [] => .skip
  | c :: cs => .seq c (seqs cs)

theorem den_seqs_nil (O : Oracle d) (ω : Tape) (σ : HState d) : den O ω (seqs []) σ = σ := rfl

theorem den_seqs_cons (O : Oracle d) (ω : Tape) (c : Cmd) (cs : List Cmd) (σ : HState d) :
    den O ω (seqs (c :: cs)) σ = den O ω (seqs cs) (den O ω c σ) := rfl

end NSI
end

section
open NondualStable.Optimization

namespace NSI

def rv (x : Fin NR) : RE := .var x
def nv (i : Fin NN) : NE := .var i

def absE (e : RE) : RE := .ite e (.const 0) (.sub (.const 0) e) e

def maxE (a b : RE) : RE := .ite a b b a

def posE (e : RE) : RE := .ite e (.const 0) (.const 0) e

def sgnE (e : RE) : RE := .ite e (.const 0) (.const (-1)) (.ite (.const 0) e (.const 1) (.const 0))

def indE (e : RE) : RE := .ite (.const 0) e (.const 1) (.const 0)

abbrev rG : Fin NR := 0
abbrev rR : Fin NR := 1
abbrev rDelta : Fin NR := 3

abbrev pR1 : Fin NR := 10
abbrev pRb : Fin NR := 11
abbrev pMu : Fin NR := 12
abbrev pEta : Fin NR := 13
abbrev pRho : Fin NR := 14
abbrev pM : Fin NR := 15
abbrev pStep : Fin NR := 16
abbrev pSig : Fin NR := 17
abbrev pThr : Fin NR := 18
abbrev pEps : Fin NR := 19
abbrev pEtaMW : Fin NR := 20
abbrev pTheta : Fin NR := 21

abbrev pX : Fin NR := 22
abbrev pPsi : Fin NR := 23
abbrev pMtot : Fin NR := 24
abbrev pSqd : Fin NR := 25
abbrev pFr : Fin NR := 26
abbrev pLPhi : Fin NR := 27

abbrev sLower : Fin NR := 40
abbrev sUpper : Fin NR := 41
abbrev sL0 : Fin NR := 42
abbrev sGap : Fin NR := 43

abbrev rCrLow : Fin NR := 44
abbrev rCrUp : Fin NR := 45
abbrev rH : Fin NR := 46
abbrev rGam : Fin NR := 47
abbrev rNz : Fin NR := 48
abbrev rVal : Fin NR := 49
abbrev rFz : Fin NR := 50

abbrev rAcc : Fin NR := 60
abbrev rCv : Fin NR := 61

abbrev rNbv : Fin NR := 70
abbrev rNsu : Fin NR := 71
abbrev rDgu : Fin NR := 72
abbrev rN1u : Fin NR := 73
abbrev rNaX : Fin NR := 74
abbrev rPen : Fin NR := 75
abbrev rS : Fin NR := 76
abbrev rPhi : Fin NR := 77
abbrev rVi : Fin NR := 78

abbrev rAc2 : Fin NR := 80
abbrev rI1 : Fin NR := 81
abbrev rIa : Fin NR := 82
abbrev rNsuP : Fin NR := 83
abbrev rIb : Fin NR := 84
abbrev rNbv2 : Fin NR := 85
abbrev rNbvb1 : Fin NR := 86
abbrev rNaXa1 : Fin NR := 87

abbrev rBval : Fin NR := 90
abbrev rDu : Fin NR := 91
abbrev rDv : Fin NR := 92
abbrev rR2 : Fin NR := 93
abbrev rSc : Fin NR := 94
abbrev rUk : Fin NR := 95
abbrev rTh : Fin NR := 96
abbrev rGt : Fin NR := 97

abbrev rDb : Fin NR := 100
abbrev rW : Fin NR := 101
abbrev rAc3 : Fin NR := 102
abbrev rDv3 : Fin NR := 103
abbrev rCx : Fin NR := 104
abbrev rBv : Fin NR := 105
abbrev rNc : Fin NR := 106
abbrev rNcEx : Fin NR := 107
abbrev rMo : Fin NR := 108

abbrev nd : Fin NN := 0
abbrev nT : Fin NN := 1
abbrev nZ : Fin NN := 2
abbrev nL : Fin NN := 10
abbrev nD : Fin NN := 11
abbrev nNa : Fin NN := 12
abbrev nNb : Fin NN := 13
abbrev nLD : Fin NN := 14
abbrev nLT : Fin NN := 15
abbrev nNs : Fin NN := 16
abbrev nK1 : Fin NN := 17
abbrev nBIG : Fin NN := 18
abbrev nK2 : Fin NN := 19
abbrev nMaxit : Fin NN := 20
abbrev nNsD : Fin NN := 21
abbrev nA1 : Fin NN := 22
abbrev nNaMD : Fin NN := 23
abbrev nNbMD : Fin NN := 24
abbrev nTDMnb : Fin NN := 25
abbrev nLp1 : Fin NN := 26
abbrev nLm1 : Fin NN := 27
abbrev nOne : Fin NN := 28
abbrev nTwo : Fin NN := 29

abbrev pT0 : Fin NN := 30
abbrev pT1 : Fin NN := 31
abbrev pT2 : Fin NN := 32
abbrev pT3 : Fin NN := 33
abbrev pk : Fin NN := 34
abbrev pk2 : Fin NN := 35

abbrev sN : Fin NN := 40
abbrev sND : Fin NN := 41
abbrev sInPh : Fin NN := 42
abbrev sDone : Fin NN := 43

abbrev nFl : Fin NN := 44
abbrev kA : Fin NN := 45
abbrev nIt : Fin NN := 46
abbrev kF : Fin NN := 47

abbrev kV : Fin NN := 50
abbrev kD : Fin NN := 51
abbrev nIB : Fin NN := 52

abbrev kP : Fin NN := 53
abbrev iP : Fin NN := 54
abbrev kS : Fin NN := 55
abbrev iS : Fin NN := 56
abbrev kG : Fin NN := 57
abbrev kV2 : Fin NN := 58
abbrev nSG : Fin NN := 59

abbrev mC : Fin NN := 60
abbrev jC : Fin NN := 61
abbrev nJB : Fin NN := 62
abbrev nTr : Fin NN := 63
abbrev kC : Fin NN := 64

abbrev tM : Fin NN := 65
abbrev iM : Fin NN := 66
abbrev kM : Fin NN := 67
abbrev nAm : Fin NN := 68
abbrev kL : Fin NN := 69

abbrev aCg : Fin NA := 0
abbrev aCc : Fin NA := 1
abbrev aBest : Fin NA := 2
abbrev aY : Fin NA := 3
abbrev aGB : Fin NA := 4
abbrev aW : Fin NA := 5
abbrev aC : Fin NA := 6
abbrev aX8 : Fin NA := 7
abbrev aXs : Fin NA := 8
abbrev aAcc : Fin NA := 9
abbrev aZ0 : Fin NA := 10
abbrev aZ : Fin NA := 11
abbrev aU0 : Fin NA := 12
abbrev aV0 : Fin NA := 13
abbrev aU : Fin NA := 14
abbrev aV : Fin NA := 15
abbrev aBu : Fin NA := 16
abbrev aBv : Fin NA := 17
abbrev aOut : Fin NA := 18
abbrev aX : Fin NA := 19
abbrev aGa : Fin NA := 20
abbrev aInd : Fin NA := 21
abbrev aGc : Fin NA := 22
abbrev aGu : Fin NA := 23
abbrev aGv : Fin NA := 24

def av (A : Fin NA) (o k : Fin NN) : RE := .arr A o k

def nrmC (A : Fin NA) (o pe pd qe qd : Fin NN) (out : Fin NR) : Cmd :=
  seqs [.setR rAcc (.const 0),
        .loop kV nd (.setR rAcc (.add (rv rAcc) (.pow (absE (av A o kV)) pe pd))),
        .setR out (.pow (rv rAcc) qe qd)]

def dotC (A : Fin NA) (oa : Fin NN) (B : Fin NA) (ob : Fin NN) (out : Fin NR) : Cmd :=
  seqs [.setR out (.const 0),
        .loop kD nd (.setR out (.add (rv out) (.mul (av A oa kD) (av B ob kD))))]

def copyC (A B : Fin NA) (k : Fin NN) : Cmd :=
  .loop k nd (.setA B nZ k (av A nZ k))

def addUV : Cmd :=
  .loop kP nd (.setA aX nZ kP (.add (av aU nZ kP) (av aV nZ kP)))

def cutMinusH (i : Fin NN) : RE := .sub (.add (av aCc i nZ) (rv rCv)) (rv rH)

def PhiC : Cmd :=
  seqs [addUV,
        nrmC aV nZ nNb nD nD nNb rNbv,
        nrmC aU nZ nLp1 nL nL nLp1 rNsu,
        dotC aGB nJB aU nZ rDgu,
        nrmC aU nZ nOne nOne nOne nOne rN1u,
        nrmC aX nZ nNa nD nD nNa rNaX,
        .setR rPen (.add (.add (posE (.sub (rv rN1u) (rv pR1))) (posE (.sub (rv rNbv) (rv pRb))))
          (posE (.sub (rv rNaX) (.const 1)))),
        .setR rS (.const 0),
        .setN nIB (.const 0),
        .loop iP sN (seqs [dotC aCg nIB aX nZ rCv,
                           .setR rS (.add (rv rS) (posE (cutMinusH iP))),
                           .setN nIB (.add (nv nIB) (nv nd))]),
        .setR rPen (.add (rv rPen) (rv rS)),
        .setR rPhi (.add (.sub (.add (.div (.mul (rv rNbv) (rv rNbv)) (.const 2))
                                     (.mul (.div (rv pMu) (.const 2)) (.mul (rv rNsu) (rv rNsu))))
                                (.mul (rv pEta) (rv rDgu)))
                         (.mul (rv pM) (rv rPen)))]

def violC : Cmd :=
  seqs [addUV,
        nrmC aU nZ nOne nOne nOne nOne rN1u,
        nrmC aV nZ nNb nD nD nNb rNbv,
        nrmC aX nZ nNa nD nD nNa rNaX,
        .setR rVi (maxE (maxE (maxE (.const 0) (.sub (rv rN1u) (rv pR1))) (.sub (rv rNbv) (rv pRb)))
          (.sub (rv rNaX) (.const 1))),
        .setN nIB (.const 0),
        .loop iP sN (seqs [dotC aCg nIB aX nZ rCv,
                           .setR rVi (maxE (rv rVi) (cutMinusH iP)),
                           .setN nIB (.add (nv nIB) (nv nd))])]

def sgC : Cmd :=
  seqs [addUV,
        nrmC aX nZ nNa nD nD nNa rNaX,
        .setR rNaXa1 (.pow (rv rNaX) nNaMD nD),
        .loop kS nd (.setA aGa nZ kS (.div (.mul (sgnE (av aX nZ kS)) (.pow (absE (av aX nZ kS)) nNaMD nD))
          (rv rNaXa1))),
        .setN nIB (.const 0),
        .loop iS sN (seqs [dotC aCg nIB aX nZ rCv,
                           .setA aInd iS nZ (indE (cutMinusH iS)),
                           .setN nIB (.add (nv nIB) (nv nd))]),
        .loop kS nd (seqs [.setR rAc2 (.const 0),
                           .setN nIB (.const 0),
                           .loop iS sN (seqs [.setR rAc2 (.add (rv rAc2) (.mul (av aInd iS nZ) (av aCg nIB kS))),
                                              .setN nIB (.add (nv nIB) (nv nd))]),
                           .setA aGc nZ kS (rv rAc2)]),
        nrmC aU nZ nOne nOne nOne nOne rN1u,
        .setR rI1 (indE (.sub (rv rN1u) (rv pR1))),
        .setR rIa (indE (.sub (rv rNaX) (.const 1))),
        nrmC aU nZ nLp1 nL nL nLp1 rNsu,
        .setR rNsuP (.pow (rv rNsu) nLm1 nL),
        nrmC aV nZ nNb nD nD nNb rNbv,
        .setR rIb (indE (.sub (rv rNbv) (rv pRb))),
        .setR rNbv2 (.pow (rv rNbv) nTDMnb nD),
        .setR rNbvb1 (.pow (rv rNbv) nNbMD nD),
        .loop kS nd (seqs [
          .setA aGu nZ kS (.add (.sub (.mul (rv pMu) (.mul (rv rNsuP)
                (.mul (sgnE (av aU nZ kS)) (.pow (absE (av aU nZ kS)) nOne nL))))
              (.mul (rv pEta) (av aGB nJB kS)))
            (.mul (rv pM) (.add (.add (.mul (rv rI1) (sgnE (av aU nZ kS))) (.mul (rv rIa) (av aGa nZ kS)))
              (av aGc nZ kS)))),
          .setA aGv nZ kS (.add (.mul (rv rNbv2) (.mul (sgnE (av aV nZ kS)) (.pow (absE (av aV nZ kS)) nNbMD nD)))
            (.mul (rv pM) (.add (.add (.mul (rv rIb)
                (.div (.mul (sgnE (av aV nZ kS)) (.pow (absE (av aV nZ kS)) nNbMD nD)) (rv rNbvb1)))
                (.mul (rv rIa) (av aGa nZ kS)))
              (av aGc nZ kS))))])]

def sgStepC : Cmd :=
  seqs [PhiC,
        .ifR (rv rPhi) (rv rBval) (seqs [copyC aU aBu kG, copyC aV aBv kG, .setR rBval (rv rPhi)]) .skip,
        sgC,
        .loop kG nd (seqs [.setA aU nZ kG (.sub (av aU nZ kG) (.mul (rv pStep) (av aGu nZ kG))),
                           .setA aV nZ kG (.sub (av aV nZ kG) (.mul (rv pStep) (av aGv nZ kG)))]),
        dotC aU nZ aU nZ rDu,
        dotC aV nZ aV nZ rDv,
        .setR rR2 (.add (rv rDu) (rv rDv)),
        .ifR (.mul (rv pRho) (rv pRho)) (rv rR2)
          (seqs [.setR rSc (.div (rv pRho) (.pow (rv rR2) nOne nTwo)),
                 .loop kG nd (seqs [.setA aU nZ kG (.mul (rv rSc) (av aU nZ kG)),
                                    .setA aV nZ kG (.mul (rv rSc) (av aV nZ kG))])]) .skip]

def solveC : Cmd :=
  seqs [.loop kV2 nd (seqs [
          .setR rUk (.ite (rv pThr) (absE (av aY nZ kV2)) (av aY nZ kV2) (.const 0)),
          .setA aU0 nZ kV2 (.mul (.sub (.const 1) (.div (rv rGam) (.const 64))) (rv rUk)),
          .setA aV0 nZ kV2 (.mul (.sub (.const 1) (.div (rv rGam) (.const 64)))
            (.sub (av aY nZ kV2) (rv rUk)))]),
        copyC aU0 aU kV2, copyC aV0 aV kV2, copyC aU0 aBu kV2, copyC aV0 aBv kV2,
        PhiC,
        .setR rBval (rv rPhi),
        .loop nSG nK2 sgStepC,
        copyC aBu aU kV2, copyC aBv aV kV2,
        violC,
        .setR rTh (.div (rv rVi) (.add (rv rVi) (rv pSig))),
        .loop kV2 nd (.setA aOut nZ kV2
          (.add (.add (.mul (.sub (.const 1) (rv rTh)) (av aBu nZ kV2)) (.mul (rv rTh) (av aU0 nZ kV2)))
                (.add (.mul (.sub (.const 1) (rv rTh)) (av aBv nZ kV2)) (.mul (rv rTh) (av aV0 nZ kV2)))))]

def centerC : Cmd :=
  seqs [.loop mC nNsD (seqs [.gauss rGt, .setA aGB mC nZ (rv rGt)]),
        .setN nTr (.const 0),
        .loop mC nNsD (.ifR (rv pTheta) (absE (av aGB mC nZ)) (.setN nTr (.const 1)) .skip),
        .ifN (.const 0) (nv nTr) .skip
          (seqs [.loop kC nd (.setA aAcc nZ kC (.const 0)),
                 .setN nJB (.const 0),
                 .loop jC nNs (seqs [solveC,
                    .loop kC nd (.setA aAcc nZ kC (.add (av aAcc nZ kC) (av aOut nZ kC))),
                    .setN nJB (.add (nv nJB) (nv nd))]),
                 .loop kC nd (.setA aZ0 nZ kC (.mul (.div (.const 1) (.ofNat nNs)) (av aAcc nZ kC)))])]

def lmoC : Cmd :=
  .ifN (.const 0) (nv nA1)
    (seqs [.setN nAm (.const 0),
           .setR rBv (.const (-1)),
           .loop kL nd (.ifR (rv rBv) (absE (av aC nZ kL))
              (seqs [.setN nAm (nv kL), .setR rBv (absE (av aC nZ kL))]) .skip),
           .loop kL nd (.ifN (nv kL) (nv nAm) (.setA aX8 nZ kL (.const 0))
              (.ifN (nv nAm) (nv kL) (.setA aX8 nZ kL (.const 0))
                (.setA aX8 nZ kL (.ite (av aC nZ kL) (.const 0) (.const 1) (.const (-1))))))])
    (seqs [nrmC aC nZ nNa nNaMD nNaMD nNa rNc,
           .setR rNcEx (.pow (rv rNc) nD nNaMD),
           .loop kL nd (.setA aX8 nZ kL (.div (.mul (.sub (.const 0) (sgnE (av aC nZ kL)))
              (.pow (absE (av aC nZ kL)) nD nNaMD)) (rv rNcEx)))])

def mwC : Cmd :=
  seqs [.setR rW (.const 0),
        .loop iM sN (.setR rW (.add (rv rW) (av aW iM nZ))),
        .loop kM nd (seqs [.setR rAc3 (.const 0),
                           .setN nIB (.const 0),
                           .loop iM sN (seqs [.setR rAc3 (.add (rv rAc3)
                                (.mul (.div (av aW iM nZ) (rv rW)) (av aCg nIB kM))),
                              .setN nIB (.add (nv nIB) (nv nd))]),
                           .setA aC nZ kM (rv rAc3)]),
        lmoC,
        .setR rDv3 (.const 0),
        .loop iM sN (.setR rDv3 (.add (rv rDv3) (.mul (.div (av aW iM nZ) (rv rW)) (av aCc iM nZ)))),
        dotC aC nZ aX8 nZ rCx,
        .setR rDv3 (.add (rv rDv3) (rv rCx)),
        .setN nIB (.const 0),
        .loop iM sN (seqs [dotC aCg nIB aX8 nZ rCv,
                           .setA aW iM nZ (.mul (av aW iM nZ) (.add (.const 1) (.mul (rv pEtaMW)
                              (.div (.sub (.add (av aCc iM nZ) (rv rCv)) (rv sUpper)) (.const 4))))),
                           .setN nIB (.add (nv nIB) (nv nd))]),
        .loop kM nd (.setA aXs nZ kM (.add (av aXs nZ kM) (av aX8 nZ kM))),
        .setR rDb (maxE (rv rDb) (rv rDv3))]

def modelC : Cmd :=
  seqs [dotC aCg nZ aY nZ rCv,
        .setR rMo (.add (av aCc nZ nZ) (rv rCv)),
        .setN nIB (.const 0),
        .loop iM sN (seqs [dotC aCg nIB aY nZ rCv,
                           .setR rMo (maxE (rv rMo) (.add (av aCc iM nZ) (rv rCv))),
                           .setN nIB (.add (nv nIB) (nv nd))])]

def certC : Cmd :=
  seqs [.loop iM sN (.setA aW iM nZ (.const 1)),
        .loop kM nd (.setA aXs nZ kM (.const 0)),
        .setR rDb (rv sLower),
        .loop tM nK1 mwC,
        .loop kM nd (.setA aY nZ kM (.mul (.div (.const 1) (.ofNat nK1)) (av aXs nZ kM))),
        modelC,
        .setR rCrUp (rv rMo),
        .setR rCrLow (rv rDb)]

def queryC : Cmd :=
  seqs [nrmC aZ0 nZ nNa nD nD nNa rNz,
        .ifR (.const 1) (rv rNz)
          (.loop kA nd (.setA aZ nZ kA (.mul (.div (.const 1) (rv rNz)) (av aZ0 nZ kA))))
          (.loop kA nd (.setA aZ nZ kA (av aZ0 nZ kA))),
        .loop kA nd (.setQP kA (.mul (rv rR) (av aZ nZ kA))),
        .query rVal,
        .setR rFz (.div (rv rVal) (.mul (rv rG) (rv rR))),
        .loop kA nd (.setA aCg sND kA (.mul (.div (.const 1) (rv rG)) (.qg kA))),
        dotC aCg sND aZ nZ rCv,
        .setA aCc sN nZ (.sub (rv rFz) (rv rCv)),
        .ifR (rv rFz) (rv sUpper) (seqs [.setR sUpper (rv rFz), copyC aZ aBest kA]) .skip,
        .ifR (.add (rv sL0) (.div (.mul (.const 3) (rv sGap)) (.const 4))) (rv rFz)
          (.setN sInPh (.const 1)) (.setN sInPh (.const 0)),
        .setN sN (.add (nv sN) (.const 1)),
        .setN sND (.add (nv sND) (nv nd))]

def astepTail : Cmd :=
  .ifR (rv rCrLow) (.add (rv sL0) (.div (rv sGap) (.const 8)))
    (.ifN (nv sN) (nv nT)
      (seqs [.setR rH (.add (rv sL0) (.div (rv sGap) (.const 4))),
             .setR rGam (rv sGap),
             centerC,
             .ifN (.const 0) (nv nTr) (.setN sDone (.const 1)) queryC])
      (.setN sDone (.const 1)))
    (seqs [.setR sLower (maxE (rv sLower) (rv rCrLow)), .setN sInPh (.const 0)])

def astepC : Cmd :=
  .ifN (.const 0) (nv sDone) .skip
    (seqs [.setN nFl (.const 0),
           .ifN (.const 0) (nv sInPh) .skip
             (.ifR (rv pEps) (.sub (rv sUpper) (rv sLower)) .skip (.setN nFl (.const 1))),
           .ifN (.const 0) (nv nFl) (.setN sDone (.const 1))
             (seqs [.ifN (.const 0) (nv sInPh) .skip
                      (seqs [.setN sInPh (.const 1), .setR sL0 (rv sLower),
                             .setR sGap (.sub (rv sUpper) (rv sLower))]),
                    certC,
                    astepTail])])

def aInitC : Cmd :=
  seqs [.query rVal,
        .setR rFz (.div (rv rVal) (.mul (rv rG) (rv rR))),
        .loop kA nd (.setA aCg nZ kA (.mul (.div (.const 1) (rv rG)) (.qg kA))),
        .setA aCc nZ nZ (rv rFz),
        .setR sLower (.sub (rv rFz) (.const 1)),
        .setR sUpper (rv rFz),
        .setN sInPh (.const 0),
        .setR sL0 (.const 0),
        .setR sGap (.const 0),
        .setN sDone (.const 0),
        .setN sN (.const 1),
        .setN sND (nv nd)]

def mulN (dst a b t : Fin NN) : Cmd :=
  seqs [.setN dst (.const 0), .loop t b (.setN dst (.add (nv dst) (nv a)))]

def floorC (i : Fin NN) (e : RE) : Cmd :=
  seqs [.setR pX e, .ceilN i (rv pX),
        .ifR (rv pX) (.ofNat i) (.setN i (.sub (nv i) (.const 1))) .skip]

def powT (num den : Fin NN) : RE := .pow (.ofNat nT) num den

def paramsC (c : Consts) : Cmd :=
  seqs [.setN nOne (.const 1), .setN nTwo (.const 2),
        .ceilN nL (.log (.add (.mul (.const 2) (.ofNat nd)) (.const 2))),
        .setN pT0 (.const c.D0), mulN pT1 pT0 nT pk, mulN nD pT1 nL pk,
        floorC nNa (.mul (.const c.pr) (.ofNat nD)),
        (if c.q2 then .setN nNb (.add (nv nD) (nv nD)) else floorC nNb (.mul (.const c.qr) (.ofNat nD))),
        .ceilN nLD (.log (.div (.const 1) (rv rDelta))),
        .ceilN nLT (.log (.mul (.const 2) (.ofNat nT))),

        .setN pT0 (.const (2 ^ 20)), mulN pT1 pT0 nd pk, mulN pT2 pT1 nT pk, mulN pT1 pT2 nT pk,
        .setN pT0 (.add (.add (nv nT) (nv nLD)) (.const 2)), mulN nNs pT1 pT0 pk,

        .setN pT0 (.const 128), .setN pT3 (.add (nv nT) (.const 2)), mulN pT1 pT0 pT3 pk,
        mulN pT2 pT1 nT pk, mulN nK1 pT2 pT2 pk,

        .setN pT0 (.const 16), .setN pT3 (.add (nv nT) (.const 1)), mulN pT1 pT0 pT3 pk,
        .setN pT3 (.add (nv nd) (.const 1)), mulN pT2 pT1 pT3 pk,
        .setN pT3 (.add (nv nLD) (.const 1)), mulN pT1 pT2 pT3 pk,
        .setN pT3 (.add (nv nNs) (.const 1)), mulN pT2 pT1 pT3 pk,
        .setN pT3 (.const (c.D0 + 1)), mulN nBIG pT2 pT3 pk,

        .setN nK2 (.const 1), .setN pT3 (.const c.kSG),
        .loop pk2 pT3 (seqs [mulN pT1 nK2 nBIG pk, .setN nK2 (nv pT1)]),

        .setN nMaxit (.add (.add (.add (.add (.add (.add (.add (.add (.add (nv nT) (nv nLT)) (nv nLT))
          (nv nLT)) (nv nLT)) (nv nLT)) (nv nLT)) (nv nLT)) (nv nLT)) (.const 10)),
        mulN nNsD nNs nd pk,

        .setN nNaMD (.sub (nv nNa) (nv nD)), .setN nNbMD (.sub (nv nNb) (nv nD)),
        .setN nTDMnb (.sub (.add (nv nD) (nv nD)) (nv nNb)),
        .setN nLp1 (.add (nv nL) (.const 1)), .setN nLm1 (.sub (nv nL) (.const 1)),
        .setN nA1 (.const 0),
        .ifN (nv nNa) (nv nD) .skip (.ifN (nv nD) (nv nNa) .skip (.setN nA1 (.const 1))),

        .setR pThr (.div (.const 1) (powT nD nNa)),
        .setR pR1 (.div (.ofNat nT) (powT nD nNa)),
        .setR pRb (.div (powT nD nNb) (powT nD nNa)),
        .setR pMu (.div (.mul (rv pRb) (rv pRb)) (.mul (rv pR1) (rv pR1))),
        .setR pEta (.div (.mul (rv pRb) (rv pRb)) (.mul (rv pR1) (.pow (.ofNat nL) nOne nTwo))),
        .setR pPsi (.add (.const 1) (.mul (.pow (.ofNat nL) nOne nTwo)
          (.pow (.log (.mul (.const 2) (.ofNat nT))) nNbMD nNb))),
        .setR pEps (.mul (.mul (.const c.cE) (.mul (.mul (rv pThr) (powT nD nNb))
          (.div (.const 1) (powT nOne nTwo)))) (rv pPsi)),
        .setR pMtot (.mul (.mul (.ofNat nT) (.ofNat nNs)) (.ofNat nd)),
        .setR pTheta (.pow (.mul (.const 2) (.add (.log (.mul (.const 4) (rv pMtot)))
          (.log (.div (.const 1) (rv rDelta))))) nOne nTwo),
        .setR pSig (.div (.mul (rv pEps) (rv pRb)) (.const 64)),
        .setR pRho (.mul (.const 2) (rv pR1)),
        .setR pSqd (.pow (.ofNat nd) nOne nTwo),
        .setR pFr (.add (.mul (.ofNat nd) (.mul (rv pRho) (rv pRho)))
          (.mul (.mul (.mul (.const 2) (rv pTheta)) (rv pSqd)) (rv pRho))),
        .setR pM (.add (.div (rv pFr) (rv pSig)) (.const 1)),
        .setR pLPhi (.add (.add (.mul (.mul (.const 2) (.ofNat nd)) (rv pRho)) (.mul (rv pSqd) (rv pTheta)))
          (.mul (.mul (rv pM) (.add (.ofNat nT) (.const 4))) (.pow (.mul (.const 2) (.ofNat nd)) nOne nTwo))),
        .setR pStep (.div (.mul (.const 2) (rv pRho)) (.mul (rv pLPhi) (.pow (.ofNat nK2) nOne nTwo))),
        .setR pEtaMW (.div (.const 1) (.mul (.mul (.const 128) (.add (.ofNat nT) (.const 2))) (.ofNat nT)))]

def mainC (c : Consts) : Cmd :=
  .ifR (.const 0) (.mul (rv rG) (rv rR))
    (seqs [paramsC c, aInitC, .loop nIt nMaxit astepC,
           .loop kF nd (.setQP kF (.mul (rv rR) (av aBest nZ kF)))])
    .skip

def theProgram (c : Consts) : Program := mkProgram (mainC c) sLower

end NSI
end

section
open NondualStable.Optimization

namespace NSI

variable {d : ℕ}

def vecOf (σ : HState d) (A : Fin NA) (o : ℕ) : Vec d := fun k => σ.arr A (o + k.val)

structure ExpR (σ : HState d) (p q : Fin NN) (e : ℝ) : Prop where
  pos : 0 < σ.n q
  eq : (σ.n p : ℝ) / (σ.n q : ℝ) = e

def CutsOK (σ : HState d) (n : ℕ) (C : ℕ → Vec d × ℝ) : Prop :=
  ∀ i < n, vecOf σ aCg (i * d) = (C i).1 ∧ σ.arr aCc i = (C i).2

structure Base (σ : HState d) : Prop where
  d : σ.n nd = d
  z : σ.n nZ = 0

structure SPok (σ : HState d) (P : SP) : Prop where
  a : ExpR σ nNa nD P.a
  ai : ExpR σ nD nNa (1 / P.a)
  am1 : ExpR σ nNaMD nD (P.a - 1)
  b : ExpR σ nNb nD P.b
  bi : ExpR σ nD nNb (1 / P.b)
  bm1 : ExpR σ nNbMD nD (P.b - 1)
  b2m : ExpR σ nTDMnb nD (2 - P.b)
  s : ExpR σ nLp1 nL P.s
  si : ExpR σ nL nLp1 (1 / P.s)
  sm1 : ExpR σ nOne nL (P.s - 1)
  s2m : ExpR σ nLm1 nL (2 - P.s)
  one : ExpR σ nOne nOne 1
  half : ExpR σ nOne nTwo (1 / 2)
  R1 : σ.r pR1 = P.R1
  Rb : σ.r pRb = P.Rb
  mu : σ.r pMu = P.mu
  eta : σ.r pEta = P.eta
  rho : σ.r pRho = P.rho
  M : σ.r pM = P.M
  step : σ.r pStep = P.step
  sig : σ.r pSig = P.sig
  thr : σ.r pThr = P.thr
  K : σ.n nK2 = P.K

structure LMOok (σ : HState d) (a1 : Bool) (ex : ℝ) : Prop where
  flag : σ.n nA1 = if a1 then 1 else 0
  e1 : a1 = false → ExpR σ nD nNaMD ex
  e2 : a1 = false → ExpR σ nNa nNaMD (ex + 1)
  e3 : a1 = false → ExpR σ nNaMD nNa (1 / (ex + 1))

structure APok (σ : HState d) (P : AP) : Prop where
  sp : SPok σ P.sp
  lmo : LMOok σ P.a1 P.exA
  eps : σ.r pEps = P.eps
  etaMW : σ.r pEtaMW = P.etaMW
  theta : σ.r pTheta = P.theta
  G : σ.r rG = P.G
  R : σ.r rR = P.R
  T : σ.n nT = P.T
  K1 : σ.n nK1 = P.K1
  Ns : σ.n nNs = P.Ns
  NsD : σ.n nNsD = P.Ns * d
  maxit : σ.n nMaxit = P.maxit

structure Qok (σ : HState d) (Q : ℕ) : Prop where
  d : σ.n nd ≤ Q
  T : σ.n nT ≤ Q
  Ns : σ.n nNs ≤ Q
  NsD : σ.n nNsD ≤ Q
  K1 : σ.n nK1 ≤ Q
  K2 : σ.n nK2 ≤ Q
  maxit : σ.n nMaxit ≤ Q

structure StOK (σ : HState d) (P : AP) (s : AState d) : Prop where
  n : σ.n sN = s.n
  nd : σ.n sND = s.n * d
  cuts : CutsOK σ s.n s.C
  lower : σ.r sLower = s.lower
  upper : σ.r sUpper = s.upper
  l0 : σ.r sL0 = s.l0
  gap : σ.r sGap = s.gap
  best : vecOf σ aBest 0 = s.best
  inPh : σ.n sInPh = if s.inPh then 1 else 0
  done : σ.n sDone = if s.done then 1 else 0
  hist : σ.history = s.hist
  cursor : s.done = false → σ.cursor = (s.n - 1) * P.Ns * d
  npos : 1 ≤ s.n
  nle : s.n ≤ P.T

@[simp] theorem eval_rv (σ : HState d) (x : Fin NR) : (rv x).eval σ = σ.r x := rfl
@[simp] theorem eval_av (σ : HState d) (A : Fin NA) (o k : Fin NN) :
    (av A o k).eval σ = σ.arr A (σ.n o + σ.n k) := rfl

theorem eval_ite (σ : HState d) (e₁ e₂ e₃ e₄ : RE) :
    (RE.ite e₁ e₂ e₃ e₄).eval σ = if e₁.eval σ < e₂.eval σ then e₃.eval σ else e₄.eval σ := rfl

theorem eval_absE (σ : HState d) (e : RE) : (absE e).eval σ = |e.eval σ| := by
  rw [absE, eval_ite]
  by_cases h : e.eval σ < (RE.const 0).eval σ
  · rw [if_pos h]; simp only [RE.eval] at h ⊢; rw [abs_of_neg h]; ring
  · rw [if_neg h]; simp only [RE.eval] at h ⊢; rw [abs_of_nonneg (not_lt.mp h)]

theorem eval_maxE (σ : HState d) (a b : RE) : (maxE a b).eval σ = max (a.eval σ) (b.eval σ) := by
  rw [maxE, eval_ite]
  by_cases h : a.eval σ < b.eval σ
  · rw [if_pos h]; exact (max_eq_right h.le).symm
  · rw [if_neg h]; exact (max_eq_left (not_lt.mp h)).symm

theorem eval_posE (σ : HState d) (e : RE) : (posE e).eval σ = posP (e.eval σ) := by
  rw [posE, eval_ite, posP]
  by_cases h : e.eval σ < (RE.const 0).eval σ
  · rw [if_pos h]; simp only [RE.eval] at h ⊢; exact (max_eq_right h.le).symm
  · rw [if_neg h]; simp only [RE.eval] at h ⊢; exact (max_eq_left (not_lt.mp h)).symm

theorem eval_sgnE (σ : HState d) (e : RE) : (sgnE e).eval σ = sgnR (e.eval σ) := by
  rw [sgnE, eval_ite, eval_ite, sgnR]
  simp only [RE.eval]
  by_cases h1 : e.eval σ < 0 <;> by_cases h2 : 0 < e.eval σ <;> simp [h1, h2]

theorem eval_indE (σ : HState d) (e : RE) : (indE e).eval σ = ind (0 < e.eval σ) := by
  rw [indE, eval_ite, ind]
  simp only [RE.eval]
  by_cases h1 : 0 < e.eval σ <;> simp [h1]

theorem powG_of_ExpR {σ : HState d} {p q : Fin NN} {e : ℝ} (h : ExpR σ p q e) {x : ℝ}
    (hx : 0 ≤ x) : powG x (σ.n p) (σ.n q) = x ^ e := by
  unfold powG
  rw [if_neg (Nat.pos_iff_ne_zero.mp h.pos), max_eq_left hx, h.eq]

end NSI
end

section
open NondualStable.Optimization

namespace NSI

variable {d : ℕ} (O : Oracle d) (ω : Tape)

section proj
variable (σ : HState d)

@[simp] theorem den_skip : den O ω .skip σ = σ := rfl
theorem den_seq (c₁ c₂ : Cmd) : den O ω (.seq c₁ c₂) σ = den O ω c₂ (den O ω c₁ σ) := rfl

@[simp] theorem den_setR_r (x : Fin NR) (e : RE) :
    (den O ω (.setR x e) σ).r = Function.update σ.r x (e.eval σ) := rfl
@[simp] theorem den_setR_n (x : Fin NR) (e : RE) : (den O ω (.setR x e) σ).n = σ.n := rfl
@[simp] theorem den_setR_arr (x : Fin NR) (e : RE) : (den O ω (.setR x e) σ).arr = σ.arr := rfl
@[simp] theorem den_setR_qp (x : Fin NR) (e : RE) : (den O ω (.setR x e) σ).qp = σ.qp := rfl
@[simp] theorem den_setR_qg (x : Fin NR) (e : RE) : (den O ω (.setR x e) σ).qg = σ.qg := rfl
@[simp] theorem den_setR_cursor (x : Fin NR) (e : RE) :
    (den O ω (.setR x e) σ).cursor = σ.cursor := rfl
@[simp] theorem den_setR_history (x : Fin NR) (e : RE) :
    (den O ω (.setR x e) σ).history = σ.history := rfl
@[simp] theorem den_setR_clock (x : Fin NR) (e : RE) :
    (den O ω (.setR x e) σ).clock = σ.clock + e.len + 2 := rfl

@[simp] theorem den_setN_r (i : Fin NN) (e : NE) : (den O ω (.setN i e) σ).r = σ.r := rfl
@[simp] theorem den_setN_n (i : Fin NN) (e : NE) :
    (den O ω (.setN i e) σ).n = Function.update σ.n i (e.eval σ) := rfl
@[simp] theorem den_setN_arr (i : Fin NN) (e : NE) : (den O ω (.setN i e) σ).arr = σ.arr := rfl
@[simp] theorem den_setN_qp (i : Fin NN) (e : NE) : (den O ω (.setN i e) σ).qp = σ.qp := rfl
@[simp] theorem den_setN_qg (i : Fin NN) (e : NE) : (den O ω (.setN i e) σ).qg = σ.qg := rfl
@[simp] theorem den_setN_cursor (i : Fin NN) (e : NE) :
    (den O ω (.setN i e) σ).cursor = σ.cursor := rfl
@[simp] theorem den_setN_history (i : Fin NN) (e : NE) :
    (den O ω (.setN i e) σ).history = σ.history := rfl
@[simp] theorem den_setN_clock (i : Fin NN) (e : NE) :
    (den O ω (.setN i e) σ).clock = σ.clock + e.len + 1 := rfl

@[simp] theorem den_setA_r (A : Fin NA) (i j : Fin NN) (e : RE) :
    (den O ω (.setA A i j e) σ).r = σ.r := rfl
@[simp] theorem den_setA_n (A : Fin NA) (i j : Fin NN) (e : RE) :
    (den O ω (.setA A i j e) σ).n = σ.n := rfl
@[simp] theorem den_setA_arr (A : Fin NA) (i j : Fin NN) (e : RE) :
    (den O ω (.setA A i j e) σ).arr =
      Function.update σ.arr A (Function.update (σ.arr A) (σ.n i + σ.n j) (e.eval σ)) := rfl
@[simp] theorem den_setA_qp (A : Fin NA) (i j : Fin NN) (e : RE) :
    (den O ω (.setA A i j e) σ).qp = σ.qp := rfl
@[simp] theorem den_setA_qg (A : Fin NA) (i j : Fin NN) (e : RE) :
    (den O ω (.setA A i j e) σ).qg = σ.qg := rfl
@[simp] theorem den_setA_cursor (A : Fin NA) (i j : Fin NN) (e : RE) :
    (den O ω (.setA A i j e) σ).cursor = σ.cursor := rfl
@[simp] theorem den_setA_history (A : Fin NA) (i j : Fin NN) (e : RE) :
    (den O ω (.setA A i j e) σ).history = σ.history := rfl
@[simp] theorem den_setA_clock (A : Fin NA) (i j : Fin NN) (e : RE) :
    (den O ω (.setA A i j e) σ).clock = σ.clock + e.len + 11 := rfl

theorem den_ifR (e₁ e₂ : RE) (c₁ c₂ : Cmd) :
    den O ω (.ifR e₁ e₂ c₁ c₂) σ =
      if e₁.eval σ < e₂.eval σ then den O ω c₁ {σ with clock := σ.clock + e₁.len + e₂.len + 2}
      else den O ω c₂ {σ with clock := σ.clock + e₁.len + e₂.len + 2} := rfl

theorem den_ifN (e₁ e₂ : NE) (c₁ c₂ : Cmd) :
    den O ω (.ifN e₁ e₂ c₁ c₂) σ =
      if e₁.eval σ < e₂.eval σ then den O ω c₁ {σ with clock := σ.clock + e₁.len + e₂.len + 2}
      else den O ω c₂ {σ with clock := σ.clock + e₁.len + e₂.len + 2} := rfl

end proj

@[simp] theorem vecOf_apply (σ : HState d) (A : Fin NA) (o : ℕ) (k : Fin d) :
    vecOf σ A o k = σ.arr A (o + k.val) := rfl

theorem sum_fin_eq_range (f : ℕ → ℝ) : ∑ k : Fin d, f k.val = ∑ k ∈ Finset.range d, f k :=
  Fin.sum_univ_eq_sum_range f d

theorem loop_sum (i n : Fin NN) (acc : Fin NR) (e : RE) (σ : HState d) (f : ℕ → ℝ)
    (hf : ∀ j < σ.n n, ∀ τ : HState d, τ.n i = j →
      Agree (.loop i n (.setR acc (.add (rv acc) e))) σ τ → e.eval τ = f j) :
    (den O ω (.loop i n (.setR acc (.add (rv acc) e))) σ).r acc =
        σ.r acc + ∑ j ∈ Finset.range (σ.n n), f j ∧
    (den O ω (.loop i n (.setR acc (.add (rv acc) e))) σ).clock =
        σ.clock + 2 + σ.n n * (e.len + 8) := by
  obtain ⟨τ, ⟨hI, hc⟩, -, -, hden⟩ := loop_rule O ω i n (.setR acc (.add (rv acc) e)) σ
    (fun j τ => τ.r acc = σ.r acc + ∑ k ∈ Finset.range j, f k ∧
      τ.clock = σ.clock + 1 + j * (e.len + 8))
    (by simp [Cmd.wN]) (by simp [loopInit]) (by
      intro j hj τ ⟨h1, h2⟩ hi hA
      have hfe : e.eval {τ with clock := τ.clock + 1} = f j := hf j hj _ hi
        (hA.trans (Agree.clockUp _ τ 1))
      refine ⟨?_, ?_⟩
      · simp only [loopStep, den_setR_r, Function.update_self]
        simp only [RE.eval, rv] at hfe ⊢
        rw [hfe, h1, Finset.sum_range_succ]; ring
      · simp only [loopStep, den_setR_clock, RE.len, rv]
        rw [h2]; ring)
  rw [hden]
  exact ⟨hI, by simp only [hc]; ring⟩

theorem loop_setA (i n o : Fin NN) (B : Fin NA) (e : RE) (σ : HState d) (f : ℕ → ℝ)
    (hio : i ≠ o)
    (hf : ∀ j < σ.n n, ∀ τ : HState d, τ.n i = j →
      Agree (.loop i n (.setA B o i e)) σ τ →
      τ.arr B = (fun m => if σ.n o ≤ m ∧ m < σ.n o + j then f (m - σ.n o) else σ.arr B m) →
      e.eval τ = f j) :
    (den O ω (.loop i n (.setA B o i e)) σ).arr B =
        (fun m => if σ.n o ≤ m ∧ m < σ.n o + σ.n n then f (m - σ.n o) else σ.arr B m) ∧
    (den O ω (.loop i n (.setA B o i e)) σ).clock =
        σ.clock + 2 + σ.n n * (e.len + 14) := by
  obtain ⟨τ, ⟨hI, hc⟩, -, -, hden⟩ := loop_rule O ω i n (.setA B o i e) σ
    (fun j τ => τ.arr B =
        (fun m => if σ.n o ≤ m ∧ m < σ.n o + j then f (m - σ.n o) else σ.arr B m) ∧
      τ.clock = σ.clock + 1 + j * (e.len + 14))
    (by simp [Cmd.wN]) (by
      refine ⟨?_, by simp [loopInit]⟩
      funext m; simp [loopInit]) (by
      intro j hj τ ⟨h1, h2⟩ hi hA
      have hon : τ.n o = σ.n o := hA.n o (by simp [Cmd.wN, hio])
      have hfe : e.eval {τ with clock := τ.clock + 1} = f j := hf j hj _ hi
        (hA.trans (Agree.clockUp _ τ 1)) h1
      refine ⟨?_, ?_⟩
      · simp only [loopStep, den_setA_arr, Function.update_self]
        funext m
        simp only [hon, hi, hfe, h1]
        by_cases hm : m = σ.n o + j
        · subst hm; simp
        · rw [Function.update_of_ne hm]
          by_cases h3 : σ.n o ≤ m ∧ m < σ.n o + j
          · rw [if_pos h3, if_pos ⟨h3.1, by omega⟩]
          · rw [if_neg h3, if_neg (by omega)]
      · simp only [loopStep, den_setA_clock]
        rw [h2]; ring)
  rw [hden]
  exact ⟨hI, by simp only [hc]; ring⟩

theorem vecOf_of_fill {σ τ : HState d} {B : Fin NA} {f : ℕ → ℝ} {o : ℕ}
    (h : τ.arr B = fun m => if o ≤ m ∧ m < o + d then f (m - o) else σ.arr B m) :
    vecOf τ B o = fun k => f k.val := by
  funext k
  simp only [vecOf_apply, h]
  rw [if_pos ⟨by omega, by omega⟩]
  congr 1; omega

theorem nrmC_spec (A : Fin NA) (o pe pd qe qd : Fin NN) (out : Fin NR)
    (σ : HState d) (e : ℝ) (hd : σ.n nd = d) (ho : o ≠ kV) (hpe : pe ≠ kV) (hpd : pd ≠ kV)
    (hqe : qe ≠ kV) (hqd : qd ≠ kV) (hout : out ≠ rAcc)
    (h1 : ExpR σ pe pd e) (h2 : ExpR σ qe qd (1 / e)) :
    (den O ω (nrmC A o pe pd qe qd out) σ).r out = nrm e (vecOf σ A (σ.n o)) ∧
    (den O ω (nrmC A o pe pd qe qd out) σ).clock ≤ σ.clock + 60 * (d + 1) := by
  set σ1 := den O ω (.setR rAcc (.const 0)) σ with hσ1
  have h1n : σ1.n = σ.n := rfl
  have h1a : σ1.r rAcc = 0 := by simp [σ1, RE.eval]
  obtain ⟨hS, hC⟩ := loop_sum O ω kV nd rAcc (.pow (absE (av A o kV)) pe pd) σ1
    (fun k => |σ.arr A (σ.n o + k)| ^ e) (by
      intro j hj τ hi hA
      have hn : ∀ x, x ≠ kV → τ.n x = σ.n x := fun x hx =>
        hA.n x (by simp [Cmd.wN]; exact fun h => hx h.symm)
      have har : τ.arr A = σ.arr A := hA.arr A (by simp [Cmd.wA])
      simp only [RE.eval, eval_absE, eval_av, hi, har, hn o ho]
      have : ExpR τ pe pd e := ⟨by rw [hn pd hpd]; exact h1.pos, by rw [hn pe hpe, hn pd hpd]; exact h1.eq⟩
      exact powG_of_ExpR this (abs_nonneg _))
  set σ2 := den O ω (.loop kV nd (.setR rAcc (.add (rv rAcc) (.pow (absE (av A o kV)) pe pd)))) σ1
  have hA2 := agree_den O ω (.loop kV nd (.setR rAcc (.add (rv rAcc) (.pow (absE (av A o kV)) pe pd)))) σ1
  have hn2 : ∀ x, x ≠ kV → σ2.n x = σ.n x := fun x hx => by
    rw [hA2.n x (by simp [Cmd.wN]; exact fun h => hx h.symm)]; rfl
  have hsum : σ2.r rAcc = powSum e (vecOf σ A (σ.n o)) := by
    rw [hS, h1a, zero_add, h1n, hd, powSum]
    exact (sum_fin_eq_range (fun k => |σ.arr A (σ.n o + k)| ^ e)).symm
  have hps : 0 ≤ powSum e (vecOf σ A (σ.n o)) :=
    Finset.sum_nonneg (fun i _ => Real.rpow_nonneg (abs_nonneg _) _)
  refine ⟨?_, ?_⟩
  · show (den O ω (seqs []) (den O ω (.setR out (.pow (rv rAcc) qe qd)) σ2)).r out = _
    simp only [den_seqs_nil, den_setR_r, Function.update_self, RE.eval, eval_rv, hsum]
    have : ExpR σ2 qe qd (1 / e) :=
      ⟨by rw [hn2 qd hqd]; exact h2.pos, by rw [hn2 qe hqe, hn2 qd hqd]; exact h2.eq⟩
    rw [powG_of_ExpR this hps, nrm]
  · show (den O ω (seqs []) (den O ω (.setR out (.pow (rv rAcc) qe qd)) σ2)).clock ≤ _
    simp only [den_seqs_nil, den_setR_clock]
    have hC' : σ2.clock = σ1.clock + 2 + σ1.n nd * (RE.len (.pow (absE (av A o kV)) pe pd) + 8) := hC
    rw [hC', h1n, hd]
    simp only [σ1, den_setR_clock, RE.len, absE, av, rv]
    nlinarith

theorem dotC_spec (A : Fin NA) (oa : Fin NN) (B : Fin NA) (ob : Fin NN)
    (out : Fin NR) (σ : HState d) (hd : σ.n nd = d) (hoa : oa ≠ kD) (hob : ob ≠ kD) :
    (den O ω (dotC A oa B ob out) σ).r out = dotV (vecOf σ A (σ.n oa)) (vecOf σ B (σ.n ob)) ∧
    (den O ω (dotC A oa B ob out) σ).clock ≤ σ.clock + 40 * (d + 1) := by
  set σ1 := den O ω (.setR out (.const 0)) σ with hσ1
  have h1n : σ1.n = σ.n := rfl
  have h1a : σ1.r out = 0 := by simp [σ1, RE.eval]
  obtain ⟨hS, hC⟩ := loop_sum O ω kD nd out (.mul (av A oa kD) (av B ob kD)) σ1
    (fun k => σ.arr A (σ.n oa + k) * σ.arr B (σ.n ob + k)) (by
      intro j hj τ hi hA
      have hn : ∀ x, x ≠ kD → τ.n x = σ.n x := fun x hx =>
        hA.n x (by simp [Cmd.wN]; exact fun h => hx h.symm)
      have harA : τ.arr A = σ.arr A := hA.arr A (by simp [Cmd.wA])
      have harB : τ.arr B = σ.arr B := hA.arr B (by simp [Cmd.wA])
      simp only [RE.eval, eval_av, hi, harA, harB, hn oa hoa, hn ob hob])
  show (den O ω (seqs []) (den O ω (.loop kD nd _) σ1)).r out = _ ∧
    (den O ω (seqs []) (den O ω (.loop kD nd _) σ1)).clock ≤ _
  simp only [den_seqs_nil]
  refine ⟨?_, ?_⟩
  · rw [hS, h1a, zero_add, h1n, hd, dotV]
    exact (sum_fin_eq_range (fun k => σ.arr A (σ.n oa + k) * σ.arr B (σ.n ob + k))).symm
  · rw [hC, h1n, hd]
    simp only [σ1, den_setR_clock, RE.len, av]
    nlinarith

end NSI
end



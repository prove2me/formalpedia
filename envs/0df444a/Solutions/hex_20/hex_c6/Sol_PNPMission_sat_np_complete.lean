-- Prove2me | solution 1 for PNPMission.sat_np_complete
-- status  : ACCEPTED   (prove)
-- author  : @Frank Vega
-- created : 2026-12-03T00:40:34.283228+00:00
-- url     : https://prove2.me/submissions/a743cb02-c668-4d58-a522-f57cb92591b1

import Mathlib
import Definitions.hex_94.hex_29.Def_PNP_ThmMain_Defs
import Definitions.hex_94.hex_59.Def_PNPMission_Complexity
import Definitions.hex_8c.hex_4c.Def_PNPMission_Instances
import Theorems.hex_5b.hex_3f.Thm_Turing_TM2ComputableInPolyTime_comp_of_polytime
import Theorems.hex_81.hex_89.Thm_PNPMission_cook_levin_hardness

/-
Proof of `PNPMission.sat_np_complete` from the cited part `PNPMission.cook_levin_hardness`.
`SAT ∈ NP` is proved in Lean: the formula automaton, the first stage of the verifier, the
consistency checker and the assembly are inlined from `prove2me/mission_goal/Theorems/Lemmas/`.
-/

/-! ## Inlined from `Theorems/Lemmas/LinkMachines.lean` -/

section

/-
Polynomial-time machines used to link `PNPMission.bhpz_verdicts` to its parts. Everything here
is proved in Lean.

* `Pairing.pairing_closed`: a machine for `f` gives a machine for `x ↦ pairBits x (f x)`.
* `NaeFst.computable`, `NaeFst.nfrun_spec`: a transducer turns three literal values per clause
  into one not-all-equal verdict per clause.
-/
open PNP.Gadget PNP.Semantics
open PNPMission

namespace PNPMission.Link

/-- A polynomial-time function can be computed alongside a copy of its input. -/
def PairingClosed : Prop :=
  ∀ f : List Bool → List Bool, PolyTimeComputable f →
    PolyTimeComputable (fun x => pairBits x (f x))

namespace Helpers

/-- The binary digits of a number, each written as `true, d`. -/
def digitPairs (ds : List ℕ) : List Bool := ds.flatMap (fun d => [true, decide (d = 1)])

theorem digitPairs_cons (d : ℕ) (ds : List ℕ) :
    digitPairs (d :: ds) = true :: decide (d = 1) :: digitPairs ds := by
  simp [digitPairs]

theorem natBits_append (n : ℕ) (t : List Bool) :
    natBits n ++ t = digitPairs (Nat.digits 2 n) ++ false :: t := by
  simp [natBits, digitPairs]

theorem litBits_append (l : ℕ × Bool) (t : List Bool) :
    litBits l ++ t = true :: (natBits l.1 ++ l.2 :: t) := by
  simp [litBits]

theorem inst_cons_append (l₁ l₂ l₃ : ℕ × Bool) (rest : List (Clause ℕ)) (t : List Bool) :
    instanceBits ((l₁, l₂, l₃) :: rest) ++ t =
      litBits l₁ ++ (litBits l₂ ++ (litBits l₃ ++ false :: (instanceBits rest ++ t))) := by
  simp [instanceBits, formulaBits, clauseBits]

end Helpers

end PNPMission.Link

namespace PNPMission.Link.Pairing

/-! ### Computing `pairBits x (f x)` from a machine for `f`

Given a machine `M` for `f`, the machine `pairTM M` has the stacks of `M` and three extra stacks of
bits: the input `inp`, a temporary stack `tmp` and a saved copy `sav` of the input. It moves the
input through `tmp` onto the input stack of `M` and onto `sav` (phases `A`, `B`), runs a copy of
`M` in which `halt` is replaced by a jump to phase `post` (`tr`), and then writes the separator and
the pairs `true, b` of the saved input on top of the output of `M` (phases `post`, `C`, `D`).
`pairing_closed` proves `PairingClosed`. -/

open Turing

/-- The extra stacks. -/
inductive XK
  | inp | tmp | sav
  deriving DecidableEq

instance : Fintype XK :=
  Fintype.ofList [XK.inp, XK.tmp, XK.sav] (fun x => by cases x <;> simp)

/-- The extra labels. -/
inductive PL
  | A | B | post | C | D
  deriving DecidableEq

instance : Fintype PL :=
  Fintype.ofList [PL.A, PL.B, PL.post, PL.C, PL.D] (fun x => by cases x <;> simp)

section Construction

attribute [local instance] Turing.FinTM2.kFin Turing.FinTM2.ΛFin Turing.FinTM2.σFin

variable (M : FinTM2) (ia : M.Γ M.k₀ ≃ Bool) (oa : M.Γ M.k₁ ≃ Bool)

/-- Stack alphabets: those of `M`, and bits on the extra stacks. -/
abbrev Γp : M.K ⊕ XK → Type := fun k => @Sum.rec M.K XK (fun _ => Type) M.Γ (fun _ => Bool) k

/-- Labels: those of `M` and the extra phases. -/
abbrev Λp : Type := M.Λ ⊕ PL

/-- Internal state: that of `M` and one optional bit. -/
abbrev Varp : Type := M.σ × Option Bool

/-- Configurations of `pairTM M`. -/
abbrev CfgP : Type := TM2.Cfg (Γp M) (Λp M) (Varp M)

/-- The statements of `M` acting on the stacks `inl k`, with `halt` replaced by a jump to `post`. -/
def tr : TM2.Stmt M.Γ M.Λ M.σ → TM2.Stmt (Γp M) (Λp M) (Varp M)
  | .push k f q => .push (.inl k) (fun s => f s.1) (tr q)
  | .peek k f q => .peek (.inl k) (fun s o => (f s.1 o, s.2)) (tr q)
  | .pop k f q => .pop (.inl k) (fun s o => (f s.1 o, s.2)) (tr q)
  | .load a q => .load (fun s => (a s.1, s.2)) (tr q)
  | .branch p q₁ q₂ => .branch (fun s => p s.1) (tr q₁) (tr q₂)
  | .goto l => .goto (fun s => .inl (l s.1))
  | .halt => .goto (fun _ => .inr .post)

/-- The program of `pairTM M`. -/
def prog : Λp M → TM2.Stmt (Γp M) (Λp M) (Varp M)
  | .inl l => tr M (M.m l)
  | .inr .A =>
    .pop (.inr .inp) (fun s o => (s.1, o)) <|
      .branch (fun s => s.2.isSome)
        (.push (.inr .tmp) (fun s => s.2.getD false) <| .goto (fun _ => .inr .A))
        (.goto (fun _ => .inr .B))
  | .inr .B =>
    .pop (.inr .tmp) (fun s o => (s.1, o)) <|
      .branch (fun s => s.2.isSome)
        (.push (.inl M.k₀) (fun s => ia.invFun (s.2.getD false)) <|
          .push (.inr .sav) (fun s => s.2.getD false) <| .goto (fun _ => .inr .B))
        (.goto (fun _ => .inl M.main))
  | .inr .post => .push (.inl M.k₁) (fun _ => oa.invFun false) <| .goto (fun _ => .inr .C)
  | .inr .C =>
    .pop (.inr .sav) (fun s o => (s.1, o)) <|
      .branch (fun s => s.2.isSome)
        (.push (.inr .tmp) (fun s => s.2.getD false) <| .goto (fun _ => .inr .C))
        (.goto (fun _ => .inr .D))
  | .inr .D =>
    .pop (.inr .tmp) (fun s o => (s.1, o)) <|
      .branch (fun s => s.2.isSome)
        (.push (.inl M.k₁) (fun s => oa.invFun (s.2.getD false)) <|
          .push (.inl M.k₁) (fun _ => oa.invFun true) <| .goto (fun _ => .inr .D))
        (.load (fun _ => (M.initialState, none)) .halt)

/-- The machine computing `x ↦ pairBits x (f x)`. -/
abbrev pairTM : FinTM2 where
  K := M.K ⊕ XK
  k₀ := .inr .inp
  k₁ := .inl M.k₁
  Γ := Γp M
  Λ := Λp M
  main := .inr .A
  σ := Varp M
  initialState := (M.initialState, none)
  Γk₀Fin := (inferInstance : Fintype Bool)
  m := prog M ia oa

/-- One step of `pairTM M`. -/
abbrev advance : Option (CfgP M) → Option (CfgP M) := fun s => s.bind (pairTM M ia oa).step

/-- The stacks of `pairTM M` from stacks of `M` and the extra stacks. -/
def lift (S : ∀ k, List (M.Γ k)) (E : XK → List Bool) : ∀ k, List (Γp M k) :=
  fun k => @Sum.rec M.K XK (fun k => List (Γp M k)) S E k

theorem lift_inl (S : ∀ k, List (M.Γ k)) (E : XK → List Bool) (k : M.K) :
    lift M S E (Sum.inl k) = S k := rfl

theorem lift_inr (S : ∀ k, List (M.Γ k)) (E : XK → List Bool) (j : XK) :
    lift M S E (Sum.inr j) = E j := rfl

theorem lift_update (S : ∀ k, List (M.Γ k)) (E : XK → List Bool) (k : M.K) (x : List (M.Γ k)) :
    Function.update (lift M S E) (Sum.inl k) x = lift M (Function.update S k x) E := by
  funext k'
  rcases k' with k' | j
  · by_cases h : k' = k
    · subst h
      simp only [lift_inl, Function.update_self]
    · rw [Function.update_of_ne (fun e => h (Sum.inl_injective e)), lift_inl, lift_inl,
        Function.update_of_ne h]
  · rw [Function.update_of_ne Sum.inr_ne_inl]
    rfl

theorem lift_update_inr (S : ∀ k, List (M.Γ k)) (E : XK → List Bool) (j : XK) (x : List Bool) :
    Function.update (lift M S E) (Sum.inr j) x = lift M S (Function.update E j x) := by
  funext k'
  rcases k' with k' | j'
  · rw [Function.update_of_ne Sum.inl_ne_inr]
    rfl
  · by_cases h : j' = j
    · subst h
      simp only [lift_inr, Function.update_self]
    · rw [Function.update_of_ne (fun e => h (Sum.inr_injective e)), lift_inr, lift_inr,
        Function.update_of_ne h]

/-- The extra stacks. -/
def extS (a b c : List Bool) : XK → List Bool
  | .inp => a
  | .tmp => b
  | .sav => c

/-- A configuration of `pairTM M`. -/
def cfgp (l : Option (Λp M)) (v : M.σ) (o : Option Bool) (S : ∀ k, List (M.Γ k))
    (E : XK → List Bool) : CfgP M :=
  ⟨l, (v, o), lift M S E⟩

theorem cfgp_ext {l : Option (Λp M)} {v : M.σ} {o : Option Bool} {t : ∀ k, List (Γp M k)}
    {S : ∀ k, List (M.Γ k)} {E : XK → List Bool} (h : t = lift M S E) :
    (⟨l, (v, o), t⟩ : CfgP M) = cfgp M l v o S E := by
  subst h
  rfl

/-- The label of `pairTM M` for a label of `M`; a halted `M` continues at `post`. -/
def liftL (l : Option M.Λ) : Option (Λp M) := some (l.elim (Sum.inr PL.post) Sum.inl)

/-- A configuration of `M` seen in `pairTM M`. -/
def liftC (c : TM2.Cfg M.Γ M.Λ M.σ) (E : XK → List Bool) (o : Option Bool) : CfgP M :=
  ⟨liftL M c.l, (c.var, o), lift M c.stk E⟩

/-! #### Simulation of `M` -/

theorem tr_stepAux (q : TM2.Stmt M.Γ M.Λ M.σ) :
    ∀ (v : M.σ) (o : Option Bool) (S : ∀ k, List (M.Γ k)) (E : XK → List Bool),
      TM2.stepAux (tr M q) (v, o) (lift M S E) =
        ⟨liftL M (TM2.stepAux q v S).l, ((TM2.stepAux q v S).var, o),
          lift M (TM2.stepAux q v S).stk E⟩ := by
  induction q with
  | push k f q ih =>
    intro v o S E
    show TM2.stepAux (tr M q) (v, o) (Function.update (lift M S E) (Sum.inl k) (f v :: S k)) = _
    rw [lift_update]
    exact ih v o _ E
  | peek k f q ih =>
    intro v o S E
    exact ih (f v (S k).head?) o S E
  | pop k f q ih =>
    intro v o S E
    show TM2.stepAux (tr M q) (f v (S k).head?, o)
      (Function.update (lift M S E) (Sum.inl k) (S k).tail) = _
    rw [lift_update]
    exact ih _ o _ E
  | load a q ih =>
    intro v o S E
    exact ih (a v) o S E
  | branch p q₁ q₂ ih₁ ih₂ =>
    intro v o S E
    show cond (p v) (TM2.stepAux (tr M q₁) (v, o) (lift M S E))
        (TM2.stepAux (tr M q₂) (v, o) (lift M S E)) =
      ⟨liftL M (cond (p v) (TM2.stepAux q₁ v S) (TM2.stepAux q₂ v S)).l,
        ((cond (p v) (TM2.stepAux q₁ v S) (TM2.stepAux q₂ v S)).var, o),
        lift M (cond (p v) (TM2.stepAux q₁ v S) (TM2.stepAux q₂ v S)).stk E⟩
    cases p v with
    | false => exact ih₂ v o S E
    | true => exact ih₁ v o S E
  | goto l =>
    intro v o S E
    rfl
  | halt =>
    intro v o S E
    rfl

theorem step_lift (l : M.Λ) (v : M.σ) (S : ∀ k, List (M.Γ k)) (E : XK → List Bool)
    (o : Option Bool) :
    (pairTM M ia oa).step (liftC M ⟨some l, v, S⟩ E o) =
      some (liftC M (TM2.stepAux (M.m l) v S) E o) := by
  show some (TM2.stepAux (tr M (M.m l)) (v, o) (lift M S E)) = _
  rw [tr_stepAux]
  rfl

theorem iter_none {α : Type*} (f : α → Option α) (n : ℕ) : (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih

theorem sim_iter (E : XK → List Bool) (o : Option Bool) (n : ℕ) :
    ∀ (c h : TM2.Cfg M.Γ M.Λ M.σ), h.l = none → (flip bind M.step)^[n] (some c) = some h →
      (advance M ia oa)^[n] (some (liftC M c E o)) = some (liftC M h E o) := by
  induction n with
  | zero =>
    intro c h _ e
    injection e with e
    subst e
    rfl
  | succ n ih =>
    intro c h hh e
    rcases c with ⟨_ | l, v, S⟩
    · exfalso
      rw [Function.iterate_succ_apply] at e
      change (flip bind M.step)^[n] none = some h at e
      rw [iter_none] at e
      cases e
    · rw [Function.iterate_succ_apply] at e ⊢
      change (flip bind M.step)^[n] (some (TM2.stepAux (M.m l) v S)) = some h at e
      change (advance M ia oa)^[n] ((pairTM M ia oa).step (liftC M ⟨some l, v, S⟩ E o)) = _
      rw [step_lift]
      exact ih _ h hh e

/-! #### The extra phases -/

theorem A_cons (v : M.σ) (o : Option Bool) (S : ∀ k, List (M.Γ k)) (b : Bool)
    (xs T Sv : List Bool) :
    advance M ia oa (some (cfgp M (some (Sum.inr PL.A)) v o S (extS (b :: xs) T Sv))) =
      some (cfgp M (some (Sum.inr PL.A)) v (some b) S (extS xs (b :: T) Sv)) := by
  apply congrArg some
  apply cfgp_ext
  funext k
  rcases k with k | j
  · rfl
  · cases j <;> rfl

theorem A_nil (v : M.σ) (o : Option Bool) (S : ∀ k, List (M.Γ k)) (T Sv : List Bool) :
    advance M ia oa (some (cfgp M (some (Sum.inr PL.A)) v o S (extS [] T Sv))) =
      some (cfgp M (some (Sum.inr PL.B)) v none S (extS [] T Sv)) := by
  apply congrArg some
  apply cfgp_ext
  funext k
  rcases k with k | j
  · rfl
  · cases j <;> rfl

theorem A_run (S : ∀ k, List (M.Γ k)) (Sv : List Bool) (xs : List Bool) :
    ∀ (v : M.σ) (o : Option Bool) (T : List Bool),
      (advance M ia oa)^[xs.length + 1] (some (cfgp M (some (Sum.inr PL.A)) v o S (extS xs T Sv))) =
        some (cfgp M (some (Sum.inr PL.B)) v none S (extS [] (xs.reverse ++ T) Sv)) := by
  induction xs with
  | nil => intro v o T; exact A_nil M ia oa v o S T Sv
  | cons b xs ih =>
    intro v o T
    rw [List.length_cons, Function.iterate_succ_apply, A_cons, ih]
    simp

theorem B_cons (v : M.σ) (o : Option Bool) (S : ∀ k, List (M.Γ k)) (b : Bool) (T Sv : List Bool) :
    advance M ia oa (some (cfgp M (some (Sum.inr PL.B)) v o S (extS [] (b :: T) Sv))) =
      some (cfgp M (some (Sum.inr PL.B)) v (some b)
        (Function.update S M.k₀ (ia.invFun b :: S M.k₀)) (extS [] T (b :: Sv))) := by
  apply congrArg some
  apply cfgp_ext
  rw [lift_update_inr, lift_update, lift_update_inr]
  exact congrArg₂ (lift M) rfl (by funext j; cases j <;> rfl)

theorem B_nil (v : M.σ) (o : Option Bool) (S : ∀ k, List (M.Γ k)) (Sv : List Bool) :
    advance M ia oa (some (cfgp M (some (Sum.inr PL.B)) v o S (extS [] [] Sv))) =
      some (cfgp M (some (Sum.inl M.main)) v none S (extS [] [] Sv)) := by
  apply congrArg some
  apply cfgp_ext
  funext k
  rcases k with k | j
  · rfl
  · cases j <;> rfl

theorem B_run (T : List Bool) :
    ∀ (v : M.σ) (o : Option Bool) (S : ∀ k, List (M.Γ k)) (Sv : List Bool),
      (advance M ia oa)^[T.length + 1] (some (cfgp M (some (Sum.inr PL.B)) v o S (extS [] T Sv))) =
        some (cfgp M (some (Sum.inl M.main)) v none
          (Function.update S M.k₀ (T.reverse.map ia.invFun ++ S M.k₀)) (extS [] [] (T.reverse ++ Sv))) := by
  induction T with
  | nil =>
    intro v o S Sv
    simp only [List.reverse_nil, List.map_nil, List.nil_append, Function.update_eq_self]
    exact B_nil M ia oa v o S Sv
  | cons b T ih =>
    intro v o S Sv
    rw [List.length_cons, Function.iterate_succ_apply, B_cons, ih]
    simp [Function.update_idem]

theorem post_step (v : M.σ) (o : Option Bool) (S : ∀ k, List (M.Γ k)) (E : XK → List Bool) :
    (advance M ia oa)^[1] (some (cfgp M (some (Sum.inr PL.post)) v o S E)) =
      some (cfgp M (some (Sum.inr PL.C)) v o (Function.update S M.k₁ (oa.invFun false :: S M.k₁)) E) := by
  apply congrArg some
  apply cfgp_ext
  exact (lift_update M S E M.k₁ _).trans rfl

theorem C_cons (v : M.σ) (o : Option Bool) (S : ∀ k, List (M.Γ k)) (b : Bool) (T Sv : List Bool) :
    advance M ia oa (some (cfgp M (some (Sum.inr PL.C)) v o S (extS [] T (b :: Sv)))) =
      some (cfgp M (some (Sum.inr PL.C)) v (some b) S (extS [] (b :: T) Sv)) := by
  apply congrArg some
  apply cfgp_ext
  funext k
  rcases k with k | j
  · rfl
  · cases j <;> rfl

theorem C_nil (v : M.σ) (o : Option Bool) (S : ∀ k, List (M.Γ k)) (T : List Bool) :
    advance M ia oa (some (cfgp M (some (Sum.inr PL.C)) v o S (extS [] T []))) =
      some (cfgp M (some (Sum.inr PL.D)) v none S (extS [] T [])) := by
  apply congrArg some
  apply cfgp_ext
  funext k
  rcases k with k | j
  · rfl
  · cases j <;> rfl

theorem C_run (S : ∀ k, List (M.Γ k)) (Sv : List Bool) :
    ∀ (v : M.σ) (o : Option Bool) (T : List Bool),
      (advance M ia oa)^[Sv.length + 1] (some (cfgp M (some (Sum.inr PL.C)) v o S (extS [] T Sv))) =
        some (cfgp M (some (Sum.inr PL.D)) v none S (extS [] (Sv.reverse ++ T) [])) := by
  induction Sv with
  | nil => intro v o T; exact C_nil M ia oa v o S T
  | cons b Sv ih =>
    intro v o T
    rw [List.length_cons, Function.iterate_succ_apply, C_cons, ih]
    simp

theorem D_cons (v : M.σ) (o : Option Bool) (S : ∀ k, List (M.Γ k)) (b : Bool) (T : List Bool) :
    advance M ia oa (some (cfgp M (some (Sum.inr PL.D)) v o S (extS [] (b :: T) []))) =
      some (cfgp M (some (Sum.inr PL.D)) v (some b)
        (Function.update S M.k₁ (oa.invFun true :: oa.invFun b :: S M.k₁)) (extS [] T [])) := by
  apply congrArg some
  apply cfgp_ext
  rw [lift_update_inr, lift_update, lift_update]
  exact congrArg₂ (lift M) (by simp [lift_inl, lift_inr, extS, Function.update_idem])
    (by funext j; cases j <;> rfl)

theorem D_nil (v : M.σ) (o : Option Bool) (S : ∀ k, List (M.Γ k)) :
    advance M ia oa (some (cfgp M (some (Sum.inr PL.D)) v o S (extS [] [] []))) =
      some (cfgp M none M.initialState none S (extS [] [] [])) := by
  apply congrArg some
  apply cfgp_ext
  funext k
  rcases k with k | j
  · rfl
  · cases j <;> rfl

theorem D_run (T : List Bool) :
    ∀ (v : M.σ) (o : Option Bool) (S : ∀ k, List (M.Γ k)),
      (advance M ia oa)^[T.length + 1] (some (cfgp M (some (Sum.inr PL.D)) v o S (extS [] T []))) =
        some (cfgp M none M.initialState none
          (Function.update S M.k₁
            ((T.reverse.flatMap (fun b => [true, b])).map oa.invFun ++ S M.k₁))
          (extS [] [] [])) := by
  induction T with
  | nil =>
    intro v o S
    simp only [List.reverse_nil, List.flatMap_nil, List.map_nil, List.nil_append,
      Function.update_eq_self]
    exact D_nil M ia oa v o S
  | cons b T ih =>
    intro v o S
    rw [List.length_cons, Function.iterate_succ_apply, D_cons, ih]
    simp [Function.update_idem]

/-! #### Initial and final configurations -/

theorem init_stk (L : List (M.Γ M.k₀)) :
    Function.update (fun _ => []) M.k₀ L = (initList M L).stk := by
  funext k
  by_cases h : k = M.k₀
  · subst h
    simp [initList]
  · simp [initList, h]

theorem halt_stk (L : List (M.Γ M.k₁)) :
    (haltList M L).stk = Function.update (fun _ => []) M.k₁ L := by
  funext k
  by_cases h : k = M.k₁
  · subst h
    simp [haltList]
  · simp [haltList, h]

theorem init_eq (x : List Bool) :
    initList (pairTM M ia oa) x =
      cfgp M (some (Sum.inr PL.A)) M.initialState none (fun _ => []) (extS x [] []) := by
  apply cfgp_ext
  funext k
  rcases k with k | j
  · rfl
  · cases j <;> rfl

theorem halt_eq (L : List (M.Γ M.k₁)) :
    haltList (pairTM M ia oa) L =
      cfgp M none M.initialState none (Function.update (fun _ => []) M.k₁ L) (extS [] [] []) := by
  apply cfgp_ext
  funext k
  rcases k with k | j
  · by_cases hk : k = M.k₁
    · subst hk
      simp [lift_inl]
    · simp [lift_inl, hk]
  · cases j <;> rfl

theorem iter_trans {α : Type*} {f : α → α} {a b : ℕ} {x y z : α} (h₁ : f^[a] x = y)
    (h₂ : f^[b] y = z) : f^[b + a] x = z := by
  rw [Function.iterate_add_apply, h₁, h₂]

end Construction

/-- A polynomial-time function can be computed alongside a copy of its input. -/
theorem pairing_closed : PNPMission.Link.PairingClosed := by
  intro f hf
  obtain ⟨⟨⟨M, ia, oa⟩, p, hout⟩⟩ := hf
  refine ⟨{ tm := pairTM M ia oa, inputAlphabet := Equiv.refl Bool, outputAlphabet := oa,
            time := p + 4 * Polynomial.X + 5, outputsFun := ?_ }⟩
  intro x
  obtain ⟨⟨s, hs⟩, hsle⟩ := hout x
  have hs' : (flip bind M.step)^[s] (some (initList M (x.map ia.invFun))) =
      some (haltList M ((f x).map oa.invFun)) := hs
  have hle : s ≤ p.eval x.length := hsle
  have hA := A_run M ia oa (fun _ => []) [] x M.initialState none []
  simp only [List.append_nil] at hA
  have hB := B_run M ia oa x.reverse M.initialState none (fun _ => []) []
  simp only [List.length_reverse, List.reverse_reverse, List.append_nil] at hB
  have hM : (advance M ia oa)^[s] (some (cfgp M (some (Sum.inl M.main)) M.initialState none
      (Function.update (fun _ => []) M.k₀ (x.map ia.invFun)) (extS [] [] x))) =
      some (cfgp M (some (Sum.inr PL.post)) M.initialState none
        (Function.update (fun _ => []) M.k₁ ((f x).map oa.invFun)) (extS [] [] x)) := by
    rw [init_stk, ← halt_stk]
    exact sim_iter M ia oa (extS [] [] x) none s (initList M (x.map ia.invFun))
      (haltList M ((f x).map oa.invFun)) rfl hs'
  have hP := post_step M ia oa M.initialState none
    (Function.update (fun _ => []) M.k₁ ((f x).map oa.invFun)) (extS [] [] x)
  have hC := C_run M ia oa (Function.update (Function.update (fun _ => []) M.k₁
    ((f x).map oa.invFun)) M.k₁ (oa.invFun false :: Function.update (fun _ => []) M.k₁
      ((f x).map oa.invFun) M.k₁)) x M.initialState none []
  simp only [List.append_nil] at hC
  have hD := D_run M ia oa x.reverse M.initialState none (Function.update (Function.update
    (fun _ => []) M.k₁ ((f x).map oa.invFun)) M.k₁ (oa.invFun false :: Function.update
      (fun _ => []) M.k₁ ((f x).map oa.invFun) M.k₁))
  simp only [List.length_reverse, List.reverse_reverse] at hD
  have hall := iter_trans (iter_trans (iter_trans (iter_trans (iter_trans hA hB) hM) hP) hC) hD
  have hS : Function.update (Function.update (Function.update (fun _ => []) M.k₁
      ((f x).map oa.invFun)) M.k₁ (oa.invFun false :: Function.update (fun _ => []) M.k₁
        ((f x).map oa.invFun) M.k₁)) M.k₁
      ((x.flatMap (fun b => [true, b])).map oa.invFun ++ Function.update (Function.update
        (fun _ => []) M.k₁ ((f x).map oa.invFun)) M.k₁ (oa.invFun false ::
          Function.update (fun _ => []) M.k₁ ((f x).map oa.invFun) M.k₁) M.k₁) =
      Function.update (fun _ => []) M.k₁ ((pairBits x (f x)).map oa.invFun) := by
    simp [Function.update_idem, pairBits]
  refine ⟨⟨(x.length + 1) + ((x.length + 1) + (1 + (s + ((x.length + 1) + (x.length + 1))))),
    ?_⟩, ?_⟩
  · change (advance M ia oa)^[_] (some (initList (pairTM M ia oa) (x.map id))) =
      some (haltList (pairTM M ia oa) ((pairBits x (f x)).map oa.invFun))
    rw [List.map_id, init_eq, halt_eq]
    exact hall.trans (congrArg some
      (congrArg (fun S => cfgp M none M.initialState none S (extS [] [] [])) hS))
  · simp [bitStringEncoding]
    omega

end PNPMission.Link.Pairing

namespace PNPMission.Link.NaeFst

/-! ### Per-clause verdicts from literal values

A finite-state transducer reads the literal values three at a time and writes, for each group,
whether the three values are not all equal. The two-stack machine is the one used for the
extraction, run on this transducer. -/

/-- States: position in the current group of three and the values read so far. -/
abbrev NSt := Fin 3 × Bool × Bool

/-- One step of the transducer. -/
def nδ (s : NSt) (b : Bool) : NSt × Option Bool :=
  if s.1 = 0 then ((1, b, false), none)
  else if s.1 = 1 then ((2, s.2.1, b), none)
  else ((0, false, false), some (!(s.2.1 == s.2.2 && s.2.2 == b)))

/-- Start of a group. -/
def nStart : NSt := (0, false, false)

/-- The optional outputs of the transducer on a string. -/
def fouts : NSt → List Bool → List (Option Bool)
  | _, [] => []
  | q, b :: s => (nδ q b).2 :: fouts (nδ q b).1 s

/-- The final state of the transducer on a string. -/
def fstate : NSt → List Bool → NSt
  | q, [] => q
  | q, b :: s => fstate (nδ q b).1 s

theorem fouts_length (q : NSt) (s : List Bool) : (fouts q s).length = s.length := by
  induction s generalizing q with
  | nil => rfl
  | cons b s ih => simp [fouts, ih]

/-- The verdicts. -/
def nfrun (s : List Bool) : List Bool := (fouts nStart s).filterMap id

theorem nfrun_triple (a b c : Bool) (t : List Bool) :
    nfrun (a :: b :: c :: t) = (!(a == b && b == c)) :: nfrun t := rfl

/-- The verdict of every group of three values. -/
theorem nfrun_spec {α : Type*} (L : List α) (fa fb fc : α → Bool) :
    nfrun (L.flatMap (fun x => [fa x, fb x, fc x])) =
      L.map (fun x => !(fa x == fb x && fb x == fc x)) := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    rw [List.flatMap_cons, List.map_cons, ← ih]
    exact nfrun_triple _ _ _ _

section Machine
open Turing

/-- Labels of the verdict machine. -/
inductive Lbl
  | scan | flush
  deriving DecidableEq

instance : Fintype Lbl :=
  Fintype.ofList [Lbl.scan, Lbl.flush] (fun x => by cases x <;> simp)

/-- Stack alphabets: bits on the main stack, optional bits on the auxiliary stack. -/
abbrev ΓX : Bool → Type := fun k => @Bool.rec (fun _ => Type) Bool (Option Bool) k

private abbrev Var := NSt × Option Bool × Option (Option Bool)

private def program : Lbl → TM2.Stmt ΓX Lbl Var
  | .scan =>
    .pop false (fun s o => (s.1, o, s.2.2)) <|
      .branch (fun s => s.2.1.isSome)
        (.push true (fun s => (nδ s.1 (s.2.1.getD false)).2) <|
          .load (fun s => ((nδ s.1 (s.2.1.getD false)).1, s.2.1, s.2.2)) <|
            .goto (fun _ => .scan))
        (.goto (fun _ => .flush))
  | .flush =>
    .pop true (fun s o => (s.1, s.2.1, o)) <|
      .branch (fun s => s.2.2.isSome)
        (.branch (fun s => (s.2.2.getD none).isSome)
          (.push false (fun s => (s.2.2.getD none).getD false) <| .goto (fun _ => .flush))
          (.goto (fun _ => .flush)))
        (.load (fun _ => (nStart, none, none)) .halt)

private abbrev machine : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := false
  Γ := ΓX
  Λ := Lbl
  main := Lbl.scan
  σ := Var
  initialState := (nStart, none, none)
  m := program

private def cfg (label : Option Lbl) (state : Var) (input : List Bool)
    (aux : List (Option Bool)) : machine.Cfg :=
  ⟨label, state, fun k => @Bool.rec (fun k => List (ΓX k)) input aux k⟩

private abbrev advance : Option machine.Cfg → Option machine.Cfg :=
  fun s => s.bind machine.step

private theorem cfg_eq {l : Option Lbl} {s : Var} {t : ∀ k, List (machine.Γ k)}
    {xs : List Bool} {ys : List (Option Bool)} (hx : t false = xs) (hy : t true = ys) :
    (⟨l, s, t⟩ : machine.Cfg) = cfg l s xs ys := by
  unfold cfg
  congr 1
  funext k
  cases k <;> assumption

private theorem scan_cons (v : Var) (b : Bool) (xs : List Bool) (acc : List (Option Bool)) :
    advance (some (cfg (some Lbl.scan) v (b :: xs) acc)) =
      some (cfg (some Lbl.scan) ((nδ v.1 b).1, some b, v.2.2) xs ((nδ v.1 b).2 :: acc)) := by
  apply congrArg some
  apply cfg_eq <;> rfl

private theorem scan_nil (v : Var) (acc : List (Option Bool)) :
    advance (some (cfg (some Lbl.scan) v [] acc)) =
      some (cfg (some Lbl.flush) (v.1, none, v.2.2) [] acc) := by
  apply congrArg some
  apply cfg_eq <;> rfl

private theorem flush_none (v : Var) (out : List Bool) (acc : List (Option Bool)) :
    advance (some (cfg (some Lbl.flush) v out (none :: acc))) =
      some (cfg (some Lbl.flush) (v.1, v.2.1, some none) out acc) := by
  apply congrArg some
  apply cfg_eq <;> rfl

private theorem flush_some (v : Var) (c : Bool) (out : List Bool) (acc : List (Option Bool)) :
    advance (some (cfg (some Lbl.flush) v out (some c :: acc))) =
      some (cfg (some Lbl.flush) (v.1, v.2.1, some (some c)) (c :: out) acc) := by
  apply congrArg some
  apply cfg_eq <;> rfl

private theorem flush_end (v : Var) (out : List Bool) :
    advance (some (cfg (some Lbl.flush) v out [])) =
      some (cfg none (nStart, none, none) out []) := by
  apply congrArg some
  apply cfg_eq <;> rfl

private theorem scan_run (xs : List Bool) (acc : List (Option Bool)) (v : Var) :
    advance^[xs.length + 1] (some (cfg (some Lbl.scan) v xs acc)) =
      some (cfg (some Lbl.flush) (fstate v.1 xs, none, v.2.2) [] ((fouts v.1 xs).reverse ++ acc)) := by
  induction xs generalizing v acc with
  | nil => exact scan_nil v acc
  | cons b xs ih =>
    rw [List.length_cons, Function.iterate_succ_apply, scan_cons, ih]
    simp [fouts, fstate]

private theorem flush_run (acc : List (Option Bool)) (out : List Bool) (v : Var) :
    advance^[acc.length + 1] (some (cfg (some Lbl.flush) v out acc)) =
      some (cfg none (nStart, none, none) ((acc.filterMap id).reverse ++ out) []) := by
  induction acc generalizing out v with
  | nil => exact flush_end v out
  | cons o acc ih =>
    cases o with
    | none =>
      rw [List.length_cons, Function.iterate_succ_apply, flush_none, ih]
      rfl
    | some c =>
      rw [List.length_cons, Function.iterate_succ_apply, flush_some, ih]
      simp

/-- The verdict machine runs in at most `2|s| + 2` steps. -/
theorem computable : PolyTimeComputable nfrun := by
  refine ⟨{ tm := machine, inputAlphabet := Equiv.refl Bool, outputAlphabet := Equiv.refl Bool,
            time := Polynomial.X + Polynomial.X + 2, outputsFun := ?_ }⟩
  intro xs
  let k := xs.length + 1
  refine ⟨⟨k + k, ?_⟩, ?_⟩
  · have first : advance^[xs.length + 1] (some (cfg (some Lbl.scan) (nStart, none, none) xs [])) =
        some (cfg (some Lbl.flush) (fstate nStart xs, none, none) []
          ((fouts nStart xs).reverse ++ [])) :=
      scan_run xs [] (nStart, none, none)
    rw [List.append_nil] at first
    have last := flush_run (fouts nStart xs).reverse [] (fstate nStart xs, none, none)
    simp only [List.length_reverse, fouts_length, List.append_nil, List.filterMap_reverse,
      List.reverse_reverse] at last
    have hi : initList machine xs = cfg (some Lbl.scan) (nStart, none, none) xs [] := by
      apply cfg_eq <;> rfl
    have ho : haltList machine (nfrun xs) = cfg none (nStart, none, none) (nfrun xs) [] := by
      apply cfg_eq <;> rfl
    change advance^[k + k] (some (initList machine (xs.map id))) =
      some (haltList machine ((nfrun xs).map id))
    rw [List.map_id, List.map_id, hi, ho, Function.iterate_add_apply, first, last]
    rfl
  · simp [k, bitStringEncoding]
    omega

end Machine

end PNPMission.Link.NaeFst

end

/-! ## Inlined from `Theorems/Lemmas/OccValue.lean` -/

section

/-
The occurrence-value machine used by `PNPMission.bhpz_verdicts`. Everything here is proved in Lean.

The machine reads `pairBits x bits`, where `x` encodes an instance and `bits` lists one value per
literal occurrence, in clause order. For every literal of `x` it skips the variable, reads the
sign `s`, takes the next value `b` of `bits` and writes `b xor s`. When `bits` lists the values
`σ v` of the variables `v` of the occurrences, the output is the list of the values of the
literals under `σ` (`spec`). `computable` proves the polynomial running time.
-/
open PNP.Gadget PNP.Semantics
open PNPMission

namespace PNPMission.Link.OccValue

open Turing
open PNPMission.Link.Helpers (digitPairs digitPairs_cons litBits_append natBits_append
  inst_cons_append)
open PNPMission.Link.Pairing (iter_trans)

/-! #### One literal -/

/-- Skips the variable of a literal and reads its sign. -/
def skipLit : List Bool → Bool × List Bool
  | true :: _ :: X => skipLit X
  | [true] => (false, [])
  | false :: s :: X => (s, X)
  | [false] => (false, [])
  | [] => (false, [])

/-- The number of steps to skip a variable and read the sign. -/
def skipSteps : List Bool → ℕ
  | true :: _ :: X => skipSteps X + 1 + 1
  | [true] => 4
  | false :: _ :: _ => 2
  | [false] => 2
  | [] => 2

theorem skipLit_len : ∀ X : List Bool, (skipLit X).2.length ≤ X.length
  | true :: d :: X => by
    have := skipLit_len X
    show (skipLit X).2.length ≤ (true :: d :: X).length
    simp only [List.length_cons]
    omega
  | [true] => by
    show ([] : List Bool).length ≤ [true].length
    simp
  | false :: s :: X => by
    show X.length ≤ (false :: s :: X).length
    simp only [List.length_cons]
    omega
  | [false] => by
    show ([] : List Bool).length ≤ [false].length
    simp
  | [] => by
    show ([] : List Bool).length ≤ ([] : List Bool).length
    simp

theorem skipSteps_bound : ∀ X : List Bool,
    skipSteps X + 6 * (skipLit X).2.length ≤ 6 * X.length + 4
  | true :: d :: X => by
    have := skipSteps_bound X
    show skipSteps X + 1 + 1 + 6 * (skipLit X).2.length ≤ 6 * (true :: d :: X).length + 4
    simp only [List.length_cons]
    omega
  | [true] => by
    show 4 + 6 * ([] : List Bool).length ≤ 6 * [true].length + 4
    simp
  | false :: s :: X => by
    show 2 + 6 * X.length ≤ 6 * (false :: s :: X).length + 4
    simp only [List.length_cons]
    omega
  | [false] => by
    show 2 + 6 * ([] : List Bool).length ≤ 6 * [false].length + 4
    simp
  | [] => by
    show 2 + 6 * ([] : List Bool).length ≤ 6 * ([] : List Bool).length + 4
    simp

theorem skipLit_natBits (v : ℕ) (s : Bool) (t : List Bool) :
    skipLit (natBits v ++ s :: t) = (s, t) := by
  rw [natBits_append]
  generalize Nat.digits 2 v = ds
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    rw [digitPairs_cons]
    show skipLit (digitPairs ds ++ false :: s :: t) = (s, t)
    exact ih

/-! #### The whole encoding -/

/-- The values written for the encoding `X` with occurrence values `L`. -/
def vproc : List Bool → List Bool → List Bool
  | [], _ => []
  | false :: X, L => vproc X L
  | true :: X, L => (L.head?.getD false ^^ (skipLit X).1) :: vproc (skipLit X).2 L.tail
termination_by X _ => X.length
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | exact skipLit_len _

/-- The number of steps of the main loop. -/
def vSteps : List Bool → List Bool → ℕ
  | [], _ => 1
  | false :: X, L => vSteps X L + 1
  | true :: X, L => vSteps (skipLit X).2 L.tail + 1 + skipSteps X + 1
termination_by X _ => X.length
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | exact skipLit_len _

theorem vproc_nil (L : List Bool) : vproc [] L = [] := by rw [vproc]
theorem vproc_false (X L : List Bool) : vproc (false :: X) L = vproc X L := by rw [vproc]
theorem vproc_true (X L : List Bool) :
    vproc (true :: X) L = (L.head?.getD false ^^ (skipLit X).1) :: vproc (skipLit X).2 L.tail := by
  rw [vproc]
theorem vSteps_nil (L : List Bool) : vSteps [] L = 1 := by rw [vSteps]
theorem vSteps_false (X L : List Bool) : vSteps (false :: X) L = vSteps X L + 1 := by
  rw [vSteps]
theorem vSteps_true (X L : List Bool) :
    vSteps (true :: X) L = vSteps (skipLit X).2 L.tail + 1 + skipSteps X + 1 := by
  rw [vSteps]

theorem vproc_lit (l : ℕ × Bool) (t : List Bool) (b : Bool) (L : List Bool) :
    vproc (litBits l ++ t) (b :: L) = (b ^^ l.2) :: vproc t L := by
  rw [litBits_append, vproc_true, skipLit_natBits]
  all_goals rfl

theorem vproc_inst (σ : ℕ → Bool) (Ls : List (Clause ℕ)) :
    vproc (instanceBits Ls)
        (((Ls.flatMap (fun c : Clause ℕ => [c.1, c.2.1, c.2.2])).map Prod.fst).map σ) =
      Ls.flatMap (fun cl => [litVal σ cl.1, litVal σ cl.2.1, litVal σ cl.2.2]) := by
  induction Ls with
  | nil =>
    show vproc [] _ = []
    exact vproc_nil _
  | cons cl cs ih =>
    rcases cl with ⟨l₁, l₂, l₃⟩
    have e := inst_cons_append l₁ l₂ l₃ cs []
    rw [List.append_nil, List.append_nil] at e
    have hb : ((((l₁, l₂, l₃) :: cs).flatMap
          (fun c : Clause ℕ => [c.1, c.2.1, c.2.2])).map Prod.fst).map σ =
        σ l₁.1 :: σ l₂.1 :: σ l₃.1 ::
          ((cs.flatMap (fun c : Clause ℕ => [c.1, c.2.1, c.2.2])).map Prod.fst).map σ := rfl
    rw [e, hb, vproc_lit, vproc_lit, vproc_lit, vproc_false, ih]
    all_goals rfl

theorem vproc_len (n : ℕ) : ∀ X L : List Bool, X.length ≤ n → (vproc X L).length ≤ X.length := by
  induction n with
  | zero =>
    intro X L hX
    rw [List.eq_nil_of_length_eq_zero (by omega : X.length = 0), vproc_nil]
  | succ n ih =>
    intro X L hX
    rcases X with _ | ⟨_ | _, X⟩
    · rw [vproc_nil]
    · rw [vproc_false]
      have := ih X L (by simp at hX; omega)
      simp only [List.length_cons]
      omega
    · rw [vproc_true]
      have h1 := skipLit_len X
      have := ih (skipLit X).2 L.tail (by simp at hX; omega)
      simp only [List.length_cons]
      omega

theorem vSteps_bound (n : ℕ) : ∀ X L : List Bool, X.length ≤ n → vSteps X L ≤ 6 * X.length + 1 := by
  induction n with
  | zero =>
    intro X L hX
    rw [List.eq_nil_of_length_eq_zero (by omega : X.length = 0), vSteps_nil]
    simp
  | succ n ih =>
    intro X L hX
    rcases X with _ | ⟨_ | _, X⟩
    · rw [vSteps_nil]
      simp
    · rw [vSteps_false]
      have := ih X L (by simp at hX; omega)
      simp only [List.length_cons]
      omega
    · rw [vSteps_true]
      have h1 := skipLit_len X
      have h2 := skipSteps_bound X
      have := ih (skipLit X).2 L.tail (by simp at hX; omega)
      simp only [List.length_cons]
      omega

/-! #### Separating the input -/

/-- Separating the paired input from the occurrence values. -/
def split : List Bool → List Bool → List Bool × List Bool
  | true :: b :: I, acc => split I (b :: acc)
  | [true], acc => (false :: acc, [])
  | false :: I, acc => (acc, I)
  | [], acc => (acc, [])

/-- The number of steps of the separation. -/
def splitSteps : List Bool → ℕ
  | true :: _ :: I => splitSteps I + 1 + 1
  | [true] => 3
  | _ => 1

theorem split_pairs (x R acc : List Bool) :
    split (x.flatMap (fun b => [true, b]) ++ false :: R) acc = (x.reverse ++ acc, R) := by
  induction x generalizing acc with
  | nil => rfl
  | cons b x ih =>
    show split (x.flatMap (fun b => [true, b]) ++ false :: R) (b :: acc) = _
    rw [ih]
    simp

theorem splitSteps_le : ∀ I : List Bool, splitSteps I ≤ 2 * I.length + 1
  | true :: _ :: I => by
    have := splitSteps_le I
    show splitSteps I + 1 + 1 ≤ _
    simp only [List.length_cons]
    omega
  | [true] => by decide
  | false :: I => by show 1 ≤ _; omega
  | [] => by decide

theorem split_len : ∀ I acc : List Bool,
    (split I acc).1.length ≤ I.length + acc.length ∧ (split I acc).2.length ≤ I.length
  | true :: b :: I, acc => by
    have := split_len I (b :: acc)
    show (split I (b :: acc)).1.length ≤ _ ∧ (split I (b :: acc)).2.length ≤ _
    simp only [List.length_cons] at this ⊢
    omega
  | [true], acc => by
    show (false :: acc).length ≤ _ ∧ ([] : List Bool).length ≤ _
    simp
  | false :: I, acc => by
    show acc.length ≤ _ ∧ I.length ≤ _
    simp only [List.length_cons]
    omega
  | [], acc => by
    show acc.length ≤ _ ∧ ([] : List Bool).length ≤ _
    simp

/-- The map computed by the machine. -/
def occValues (inp : List Bool) : List Bool := vproc (split inp []).1.reverse (split inp []).2

theorem occValues_pair (x bits : List Bool) : occValues (pairBits x bits) = vproc x bits := by
  have e : pairBits x bits = x.flatMap (fun b => [true, b]) ++ false :: bits := by
    simp [pairBits]
  unfold occValues
  simp only [e, split_pairs, List.append_nil, List.reverse_reverse]

/-- On an encoded instance with the values of `σ` at its occurrences, the machine writes the
values of the literals under `σ`. -/
theorem spec {m : ℕ} (Ψ : Fin m → Clause ℕ) (σ : ℕ → Bool) :
    occValues (pairBits (instanceBits (List.ofFn Ψ))
        ((((List.ofFn Ψ).flatMap (fun c : Clause ℕ => [c.1, c.2.1, c.2.2])).map Prod.fst).map σ)) =
      (List.ofFn Ψ).flatMap (fun cl => [litVal σ cl.1, litVal σ cl.2.1, litVal σ cl.2.2]) := by
  rw [occValues_pair, vproc_inst]

/-! #### The machine -/

/-- Stacks. -/
inductive SK
  | I | X1 | X | O | R
  deriving DecidableEq

instance : Fintype SK :=
  Fintype.ofList [SK.I, SK.X1, SK.X, SK.O, SK.R] (fun x => by cases x <;> simp)

/-- Labels. -/
inductive Lbl
  | P0 | P0b | P1 | P2 | K | K2 | Sg | Bt | F1 | F2 | Fz
  deriving DecidableEq

instance : Fintype Lbl :=
  Fintype.ofList [Lbl.P0, Lbl.P0b, Lbl.P1, Lbl.P2, Lbl.K, Lbl.K2, Lbl.Sg, Lbl.Bt, Lbl.F1, Lbl.F2,
    Lbl.Fz] (fun x => by cases x <;> simp)

/-- All stacks hold bits. -/
abbrev ΓL : SK → Type := fun _ => Bool

/-- Internal state: the last bit popped and the sign read. -/
abbrev Var := Option Bool × Bool

/-- Move all of stack `s` onto stack `t`. -/
def mv (s t : SK) (self next : Lbl) : TM2.Stmt ΓL Lbl Var :=
  .pop s (fun v o => (o, v.2)) <|
    .branch (fun v => v.1.isSome)
      (.push t (fun v => v.1.getD false) <| .goto (fun _ => self))
      (.goto (fun _ => next))

/-- Empty stack `s`. -/
def clr (s : SK) (self next : Lbl) : TM2.Stmt ΓL Lbl Var :=
  .pop s (fun v o => (o, v.2)) <|
    .branch (fun v => v.1.isSome) (.goto (fun _ => self)) (.goto (fun _ => next))

/-- The program. -/
def program : Lbl → TM2.Stmt ΓL Lbl Var
  | .P0 => .pop SK.I (fun v o => (o, v.2)) <| .goto (fun v => bif v.1.getD false then .P0b else .P1)
  | .P0b => .pop SK.I (fun v o => (o, v.2)) <| .push SK.X1 (fun v => v.1.getD false) <|
      .goto (fun _ => .P0)
  | .P1 => mv SK.X1 SK.X .P1 .P2
  | .P2 => .pop SK.X (fun v o => (o, v.2)) <| .goto (fun v => match v.1 with
      | some true => .K
      | some false => .P2
      | none => .F1)
  | .K => .pop SK.X (fun v o => (o, v.2)) <| .goto (fun v => match v.1 with
      | some true => .K2
      | _ => .Sg)
  | .K2 => .pop SK.X (fun v o => (o, v.2)) <| .goto (fun _ => .K)
  | .Sg => .pop SK.X (fun _ o => (o, o.getD false)) <| .goto (fun _ => .Bt)
  | .Bt => .pop SK.I (fun v o => (o, v.2)) <| .push SK.O (fun v => v.1.getD false ^^ v.2) <|
      .goto (fun _ => .P2)
  | .F1 => clr SK.I .F1 .F2
  | .F2 => mv SK.O SK.R .F2 .Fz
  | .Fz => .load (fun _ => (none, false)) .halt

/-- The machine. -/
abbrev machine : FinTM2 where
  K := SK
  k₀ := SK.I
  k₁ := SK.R
  Γ := ΓL
  Λ := Lbl
  main := Lbl.P0
  σ := Var
  initialState := (none, false)
  Γk₀Fin := (inferInstance : Fintype Bool)
  m := program

/-- Configurations. -/
abbrev CfgL : Type := TM2.Cfg ΓL Lbl Var

/-- One step. -/
abbrev advance : Option CfgL → Option CfgL := fun s => s.bind machine.step

/-- The stacks from five lists. -/
def stk (I X1 X O R : List Bool) : ∀ k, List (ΓL k)
  | .I => I | .X1 => X1 | .X => X | .O => O | .R => R

/-- A configuration. -/
def cfg (l : Option Lbl) (v : Var) (I X1 X O R : List Bool) : CfgL :=
  ⟨l, v, stk I X1 X O R⟩

theorem cfg_eq {l : Option Lbl} {v : Var} {t : ∀ k, List (ΓL k)} {I X1 X O R : List Bool}
    (h : t = stk I X1 X O R) : (⟨l, v, t⟩ : CfgL) = cfg l v I X1 X O R := by
  subst h
  rfl

theorem iter_step {α : Type*} {f : α → α} {x y z : α} {n : ℕ} (h₁ : f x = y) (h₂ : f^[n] y = z) :
    f^[n + 1] x = z := by
  rw [Function.iterate_succ_apply, h₁, h₂]

/-! #### Single steps -/

section Steps
variable (I X1 X O R : List Bool) (v : Var) (b : Bool)

theorem P0_true : advance (some (cfg (some .P0) v (true :: I) X1 X O R)) =
    some (cfg (some .P0b) (some true, v.2) I X1 X O R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem P0_false : advance (some (cfg (some .P0) v (false :: I) X1 X O R)) =
    some (cfg (some .P1) (some false, v.2) I X1 X O R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem P0_nil : advance (some (cfg (some .P0) v [] X1 X O R)) =
    some (cfg (some .P1) (none, v.2) [] X1 X O R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem P0b_cons : advance (some (cfg (some .P0b) v (b :: I) X1 X O R)) =
    some (cfg (some .P0) (some b, v.2) I (b :: X1) X O R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem P0b_nil : advance (some (cfg (some .P0b) v [] X1 X O R)) =
    some (cfg (some .P0) (none, v.2) [] (false :: X1) X O R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem P1_cons : advance (some (cfg (some .P1) v I (b :: X1) X O R)) =
    some (cfg (some .P1) (some b, v.2) I X1 (b :: X) O R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem P1_nil : advance (some (cfg (some .P1) v I [] X O R)) =
    some (cfg (some .P2) (none, v.2) I [] X O R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem P2_true : advance (some (cfg (some .P2) v I X1 (true :: X) O R)) =
    some (cfg (some .K) (some true, v.2) I X1 X O R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem P2_false : advance (some (cfg (some .P2) v I X1 (false :: X) O R)) =
    some (cfg (some .P2) (some false, v.2) I X1 X O R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem P2_nil : advance (some (cfg (some .P2) v I X1 [] O R)) =
    some (cfg (some .F1) (none, v.2) I X1 [] O R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem K_true : advance (some (cfg (some .K) v I X1 (true :: X) O R)) =
    some (cfg (some .K2) (some true, v.2) I X1 X O R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem K_false : advance (some (cfg (some .K) v I X1 (false :: X) O R)) =
    some (cfg (some .Sg) (some false, v.2) I X1 X O R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem K_nil : advance (some (cfg (some .K) v I X1 [] O R)) =
    some (cfg (some .Sg) (none, v.2) I X1 [] O R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem K2_cons : advance (some (cfg (some .K2) v I X1 (b :: X) O R)) =
    some (cfg (some .K) (some b, v.2) I X1 X O R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem K2_nil : advance (some (cfg (some .K2) v I X1 [] O R)) =
    some (cfg (some .K) (none, v.2) I X1 [] O R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem Sg_cons : advance (some (cfg (some .Sg) v I X1 (b :: X) O R)) =
    some (cfg (some .Bt) (some b, b) I X1 X O R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem Sg_nil : advance (some (cfg (some .Sg) v I X1 [] O R)) =
    some (cfg (some .Bt) (none, false) I X1 [] O R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem Bt_cons : advance (some (cfg (some .Bt) v (b :: I) X1 X O R)) =
    some (cfg (some .P2) (some b, v.2) I X1 X ((b ^^ v.2) :: O) R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem Bt_nil : advance (some (cfg (some .Bt) v [] X1 X O R)) =
    some (cfg (some .P2) (none, v.2) [] X1 X ((false ^^ v.2) :: O) R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem F1_cons : advance (some (cfg (some .F1) v (b :: I) X1 X O R)) =
    some (cfg (some .F1) (some b, v.2) I X1 X O R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem F1_nil : advance (some (cfg (some .F1) v [] X1 X O R)) =
    some (cfg (some .F2) (none, v.2) [] X1 X O R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem F2_cons : advance (some (cfg (some .F2) v I X1 X (b :: O) R)) =
    some (cfg (some .F2) (some b, v.2) I X1 X O (b :: R)) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem F2_nil : advance (some (cfg (some .F2) v I X1 X [] R)) =
    some (cfg (some .Fz) (none, v.2) I X1 X [] R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem Fz_step : advance (some (cfg (some .Fz) v I X1 X O R)) =
    some (cfg none (none, false) I X1 X O R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl

end Steps

/-! #### Runs -/

theorem P1_run (I O R : List Bool) : ∀ (X1 X' : List Bool) (v : Var),
    advance^[X1.length + 1] (some (cfg (some .P1) v I X1 X' O R)) =
      some (cfg (some .P2) (none, v.2) I [] (X1.reverse ++ X') O R)
  | [], X', v => iter_step (P1_nil I X' O R v) rfl
  | b :: X1, X', v => by
    rw [List.reverse_cons, List.append_assoc]
    exact iter_step (P1_cons I X1 X' O R v b) (P1_run I O R X1 (b :: X') (some b, v.2))

theorem F1_run (X1 X O R : List Bool) : ∀ (I : List Bool) (v : Var),
    advance^[I.length + 1] (some (cfg (some .F1) v I X1 X O R)) =
      some (cfg (some .F2) (none, v.2) [] X1 X O R)
  | [], v => iter_step (F1_nil X1 X O R v) rfl
  | b :: I, v => iter_step (F1_cons I X1 X O R v b) (F1_run X1 X O R I (some b, v.2))

theorem F2_run (I X1 X : List Bool) : ∀ (O R : List Bool) (v : Var),
    advance^[O.length + 1] (some (cfg (some .F2) v I X1 X O R)) =
      some (cfg (some .Fz) (none, v.2) I X1 X [] (O.reverse ++ R))
  | [], R, v => iter_step (F2_nil I X1 X R v) rfl
  | b :: O, R, v => by
    rw [List.reverse_cons, List.append_assoc]
    exact iter_step (F2_cons I X1 X O R v b) (F2_run I X1 X O (b :: R) (some b, v.2))

theorem split_run (X O R : List Bool) : ∀ (I acc : List Bool) (v : Var),
    ∃ v', advance^[splitSteps I] (some (cfg (some .P0) v I acc X O R)) =
      some (cfg (some .P1) v' (split I acc).2 (split I acc).1 X O R)
  | true :: b :: I, acc, v => by
    obtain ⟨v', h⟩ := split_run X O R I (b :: acc) (some b, v.2)
    exact ⟨v', iter_step (P0_true (b :: I) acc X O R v)
      (iter_step (P0b_cons I acc X O R (some true, v.2) b) h)⟩
  | [true], acc, v => ⟨_, iter_step (P0_true [] acc X O R v)
      (iter_step (P0b_nil acc X O R (some true, v.2))
        (iter_step (P0_nil (false :: acc) X O R (none, v.2)) rfl))⟩
  | false :: I, acc, v => ⟨_, iter_step (P0_false I acc X O R v) rfl⟩
  | [], acc, v => ⟨_, iter_step (P0_nil acc X O R v) rfl⟩

theorem skip_run (I O : List Bool) : ∀ (X : List Bool) (v : Var),
    ∃ o', advance^[skipSteps X] (some (cfg (some .K) v I [] X O [])) =
      some (cfg (some .Bt) (o', (skipLit X).1) I [] (skipLit X).2 O [])
  | true :: d :: X, v => by
    obtain ⟨o', h⟩ := skip_run I O X (some d, v.2)
    exact ⟨o', iter_step (K_true I [] (d :: X) O [] v)
      (iter_step (K2_cons I [] X O [] (some true, v.2) d) h)⟩
  | [true], v => ⟨_, iter_step (K_true I [] [] O [] v)
      (iter_step (K2_nil I [] O [] (some true, v.2))
        (iter_step (K_nil I [] O [] (none, v.2))
          (iter_step (Sg_nil I [] O [] (none, v.2)) rfl)))⟩
  | false :: s :: X, v => ⟨_, iter_step (K_false I [] (s :: X) O [] v)
      (iter_step (Sg_cons I [] X O [] (some false, v.2) s) rfl)⟩
  | [false], v => ⟨_, iter_step (K_false I [] [] O [] v)
      (iter_step (Sg_nil I [] O [] (some false, v.2)) rfl)⟩
  | [], v => ⟨_, iter_step (K_nil I [] O [] v)
      (iter_step (Sg_nil I [] O [] (none, v.2)) rfl)⟩

theorem vrun (n : ℕ) : ∀ (X L O : List Bool) (v : Var), X.length ≤ n →
    ∃ (v' : Var) (L' : List Bool), L'.length ≤ L.length ∧
      advance^[vSteps X L] (some (cfg (some .P2) v L [] X O [])) =
        some (cfg (some .F1) v' L' [] [] ((vproc X L).reverse ++ O) []) := by
  induction n with
  | zero =>
    intro X L O v hX
    rw [List.eq_nil_of_length_eq_zero (by omega : X.length = 0), vSteps_nil, vproc_nil]
    exact ⟨_, L, le_rfl, iter_step (P2_nil L [] O [] v) rfl⟩
  | succ n ih =>
    intro X L O v hX
    rcases X with _ | ⟨_ | _, X⟩
    · rw [vSteps_nil, vproc_nil]
      exact ⟨_, L, le_rfl, iter_step (P2_nil L [] O [] v) rfl⟩
    · rw [vSteps_false, vproc_false]
      obtain ⟨v', L', hL, h⟩ := ih X L O (some false, v.2) (by simp at hX; omega)
      exact ⟨v', L', hL, iter_step (P2_false L [] X O [] v) h⟩
    · rw [vSteps_true, vproc_true, List.reverse_cons, List.append_assoc]
      have hX' : (skipLit X).2.length ≤ n := le_trans (skipLit_len X) (by simp at hX; omega)
      obtain ⟨o', hK⟩ := skip_run L O X (some true, v.2)
      cases L with
      | nil =>
        obtain ⟨v', L', hL, hR⟩ :=
          ih (skipLit X).2 [] ((false ^^ (skipLit X).1) :: O) (none, (skipLit X).1) hX'
        exact ⟨v', L', hL, iter_step (P2_true [] [] X O [] v)
          (iter_trans hK (iter_step (Bt_nil [] (skipLit X).2 O [] (o', (skipLit X).1)) hR))⟩
      | cons b L0 =>
        obtain ⟨v', L', hL, hR⟩ :=
          ih (skipLit X).2 L0 ((b ^^ (skipLit X).1) :: O) (some b, (skipLit X).1) hX'
        exact ⟨v', L', le_trans hL (Nat.le_succ _), iter_step (P2_true (b :: L0) [] X O [] v)
          (iter_trans hK (iter_step (Bt_cons L0 [] (skipLit X).2 O [] (o', (skipLit X).1) b) hR))⟩

/-- The run of the machine on `inp`, with a step count bounded by `5n² + 20n + 15`. -/
theorem run_all (inp : List Bool) :
    ∃ N : ℕ, N ≤ 5 * inp.length ^ 2 + 20 * inp.length + 15 ∧
      advance^[N] (some (cfg (some .P0) (none, false) inp [] [] [] [])) =
        some (cfg none (none, false) [] [] [] [] (occValues inp)) := by
  obtain ⟨v1, h1⟩ := split_run [] [] [] inp [] (none, false)
  have h2 := P1_run (split inp []).2 [] [] (split inp []).1 [] v1
  simp only [List.append_nil] at h2
  obtain ⟨v3, L', hL, h3⟩ := vrun (split inp []).1.reverse.length (split inp []).1.reverse
    (split inp []).2 [] (none, v1.2) le_rfl
  simp only [List.append_nil] at h3
  have h4 := F1_run [] [] (occValues inp).reverse [] L' v3
  have h5 := F2_run [] [] [] (occValues inp).reverse [] (none, v3.2)
  simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at h5
  have h6 : advance^[0 + 1] (some (cfg (some .Fz) (none, v3.2) [] [] [] [] (occValues inp))) =
      some (cfg none (none, false) [] [] [] [] (occValues inp)) :=
    iter_step (Fz_step [] [] [] [] (occValues inp) (none, v3.2)) rfl
  have hall := iter_trans (iter_trans (iter_trans (iter_trans (iter_trans h1 h2) h3) h4) h5) h6
  have hb : 0 + 1 + ((occValues inp).length + 1 + (L'.length + 1 +
      (vSteps (split inp []).1.reverse (split inp []).2 +
        ((split inp []).1.length + 1 + splitSteps inp)))) ≤
      5 * inp.length ^ 2 + 20 * inp.length + 15 := by
    have hs := splitSteps_le inp
    have hl := split_len inp []
    simp only [List.length_nil, Nat.add_zero] at hl
    obtain ⟨hl1, hl2⟩ := hl
    have hv := vSteps_bound (split inp []).1.reverse.length (split inp []).1.reverse
      (split inp []).2 le_rfl
    rw [List.length_reverse] at hv
    have hp := vproc_len (split inp []).1.reverse.length (split inp []).1.reverse
      (split inp []).2 le_rfl
    rw [List.length_reverse] at hp
    have hO : (occValues inp).length ≤ inp.length := le_trans hp hl1
    have hlin : 0 + 1 + ((occValues inp).length + 1 + (L'.length + 1 +
        (vSteps (split inp []).1.reverse (split inp []).2 +
          ((split inp []).1.length + 1 + splitSteps inp)))) ≤ 20 * inp.length + 15 := by
      omega
    have hsq : 20 * inp.length + 15 ≤ 5 * inp.length ^ 2 + 20 * inp.length + 15 := by
      have h := Nat.le_add_left (20 * inp.length + 15) (5 * inp.length ^ 2)
      rw [← Nat.add_assoc] at h
      exact h
    exact hlin.trans hsq
  exact ⟨_, hb, hall⟩

/-- The machine computes `occValues` in polynomial time. -/
theorem computable : PolyTimeComputable occValues := by
  refine ⟨{ tm := machine, inputAlphabet := Equiv.refl Bool, outputAlphabet := Equiv.refl Bool,
            time := 5 * Polynomial.X ^ 2 + 20 * Polynomial.X + 15, outputsFun := ?_ }⟩
  intro inp
  have e := run_all inp
  have hi : initList machine inp = cfg (some .P0) (none, false) inp [] [] [] [] := by
    apply cfg_eq; funext k; cases k <;> rfl
  have ho : haltList machine (occValues inp) =
      cfg none (none, false) [] [] [] [] (occValues inp) := by
    apply cfg_eq; funext k; cases k <;> rfl
  refine ⟨⟨e.choose, ?_⟩, ?_⟩
  · change advance^[_] (some (initList machine (inp.map id))) =
      some (haltList machine ((occValues inp).map id))
    rw [List.map_id, List.map_id, hi, ho]
    exact e.choose_spec.2
  · refine le_trans e.choose_spec.1 (le_of_eq ?_)
    simp [bitStringEncoding]

end PNPMission.Link.OccValue

end

/-! ## Inlined from `Theorems/Lemmas/SatDfa.lean` -/

section

/-
The finite automaton recognizing the encodings of CNF formulas, used by `PNPMission.sat_in_np`.
Everything here is proved in Lean.
-/
open PNP.Gadget PNP.Semantics
open PNPMission

namespace PNPMission.Link.Dfa

/-! ### Well-formed formula encodings

The image of `formulaBits` is recognized by a finite automaton (`accepts_iff`), and
`formulaBits` is injective (`formulaBits_inj`). -/

/-- States of the automaton for the image of `formulaBits`. -/
inductive St
  | A | B | N0 | D | Nb | SG | Dead
  deriving DecidableEq

instance : Fintype St :=
  Fintype.ofList [St.A, St.B, St.N0, St.D, St.Nb, St.SG, St.Dead] (fun x => by cases x <;> simp)

/-- Transition function: `A` is between clauses, `B` is inside a clause after a literal, `N0`
and `Nb` read a variable number (after a digit `1`, resp. `0`), `D` expects a digit, `SG` expects
a sign. -/
def dfaStep : St → Bool → St
  | .A, true => .N0
  | .A, false => .A
  | .B, true => .N0
  | .B, false => .A
  | .N0, true => .D
  | .N0, false => .SG
  | .D, true => .N0
  | .D, false => .Nb
  | .Nb, true => .D
  | .Nb, false => .Dead
  | .SG, _ => .B
  | .Dead, _ => .Dead

/-- Run of the automaton. -/
def dfaRun : St → List Bool → St
  | q, [] => q
  | q, b :: s => dfaRun (dfaStep q b) s

theorem run_cons (q : St) (b : Bool) (s : List Bool) :
    dfaRun q (b :: s) = dfaRun (dfaStep q b) s := rfl

theorem dfaStep_SG (b : Bool) : dfaStep St.SG b = St.B := by
  cases b <;> rfl

/-! #### Encodings of digit lists -/

/-- The binary digits of a number, each written as `true, d`. -/
def digitPairs (ds : List ℕ) : List Bool := ds.flatMap (fun d => [true, decide (d = 1)])

theorem digitPairs_nil : digitPairs [] = [] := rfl

theorem digitPairs_cons (d : ℕ) (ds : List ℕ) :
    digitPairs (d :: ds) = true :: decide (d = 1) :: digitPairs ds := by
  simp [digitPairs]

/-- `lastOk b ds`: the last digit of `ds` is `1`, or `ds = []` and `b = true`. -/
def lastOk : Bool → List ℕ → Bool
  | b, [] => b
  | _, d :: r => lastOk (decide (d = 1)) r

theorem lastOk_digits (n : ℕ) :
    ∀ b : Bool, (n ≠ 0 ∨ b = true) → lastOk b (Nat.digits 2 n) = true := by
  induction' n using Nat.strong_induction_on with n ih
  intro b hb
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    rcases hb with hb | hb
    · exact absurd rfl hb
    · rw [Nat.digits_zero]
      exact hb
  · rw [Nat.digits_def' (by norm_num : 1 < 2) h]
    show lastOk (decide (n % 2 = 1)) (Nat.digits 2 (n / 2)) = true
    apply ih (n / 2) (by omega)
    by_cases h2 : n / 2 = 0
    · right
      simp only [decide_eq_true_eq]
      omega
    · left
      exact h2

theorem lastOk_getLast (ds : List ℕ) :
    ∀ (b : Bool) (hne : ds ≠ []), lastOk b ds = true → ds.getLast hne = 1 := by
  induction ds with
  | nil => intro b hne; exact absurd rfl hne
  | cons d r ih =>
    intro b _ h
    cases r with
    | nil => exact of_decide_eq_true h
    | cons e r' =>
      rw [List.getLast_cons_cons]
      exact ih (decide (d = 1)) (List.cons_ne_nil e r') h

theorem digits_of_lastOk {ds : List ℕ} (hds : ∀ d ∈ ds, d < 2) (h : lastOk true ds = true) :
    Nat.digits 2 (Nat.ofDigits 2 ds) = ds :=
  Nat.digits_ofDigits 2 (by norm_num) ds hds
    (fun hne => by rw [lastOk_getLast ds true hne h]; norm_num)

/-! #### Splitting the encodings -/

theorem natBits_append (n : ℕ) (t : List Bool) :
    natBits n ++ t = digitPairs (Nat.digits 2 n) ++ false :: t := by
  simp [natBits, digitPairs]

theorem litBits_append (l : ℕ × Bool) (t : List Bool) :
    litBits l ++ t = true :: (natBits l.1 ++ l.2 :: t) := by
  simp [litBits]

theorem clauseBits_append (c : List (ℕ × Bool)) (t : List Bool) :
    clauseBits c ++ t = c.flatMap litBits ++ false :: t := by
  simp [clauseBits]

theorem formulaBits_nil : formulaBits [] = [] := rfl

theorem formulaBits_cons (c : List (ℕ × Bool)) (φ : List (List (ℕ × Bool))) :
    formulaBits (c :: φ) = clauseBits c ++ formulaBits φ := by
  simp [formulaBits]

theorem lit_of_nat {ds : List ℕ} (hds : ∀ d ∈ ds, d < 2) (hlast : lastOk true ds = true)
    (sb : Bool) (rest : List Bool) :
    true :: (digitPairs ds ++ false :: sb :: rest) = litBits (Nat.ofDigits 2 ds, sb) ++ rest := by
  simp only [litBits_append]
  rw [natBits_append, digits_of_lastOk hds hlast]

/-! #### Every encoded formula is accepted -/

theorem run_pairs (ds : List ℕ) :
    ∀ (q : St) (t : List Bool), (q = St.N0 ∨ q = St.Nb) →
      lastOk (decide (q = St.N0)) ds = true → dfaRun q (digitPairs ds ++ t) = dfaRun St.N0 t := by
  induction ds with
  | nil =>
    intro q t _ h
    have hq0 : q = St.N0 := of_decide_eq_true h
    subst hq0
    rfl
  | cons d ds ih =>
    intro q t hq h
    have h' : lastOk (decide (d = 1)) ds = true := h
    have hstep : dfaRun q (digitPairs (d :: ds) ++ t) =
        dfaRun (dfaStep St.D (decide (d = 1))) (digitPairs ds ++ t) := by
      rw [digitPairs_cons, List.cons_append, List.cons_append, run_cons, run_cons]
      rcases hq with rfl | rfl <;> rfl
    rw [hstep]
    cases hd : decide (d = 1) with
    | false =>
      rw [hd] at h'
      exact ih St.Nb t (Or.inr rfl) (by simpa using h')
    | true =>
      rw [hd] at h'
      exact ih St.N0 t (Or.inl rfl) (by simpa using h')

theorem run_natBits (n : ℕ) (t : List Bool) :
    dfaRun St.N0 (natBits n ++ t) = dfaRun St.SG t := by
  have h := run_pairs (Nat.digits 2 n) St.N0 (false :: t) (Or.inl rfl)
    (by simpa using lastOk_digits n true (Or.inr rfl))
  rw [natBits_append]
  exact h.trans rfl

theorem run_lit (l : ℕ × Bool) (t : List Bool) (q : St) (hq : q = St.A ∨ q = St.B) :
    dfaRun q (litBits l ++ t) = dfaRun St.B t := by
  have hq' : dfaStep q true = St.N0 := by
    rcases hq with rfl | rfl <;> rfl
  rw [litBits_append, run_cons, hq', run_natBits, run_cons, dfaStep_SG]

theorem run_lits (ls : List (ℕ × Bool)) :
    ∀ (q : St) (t : List Bool), (q = St.A ∨ q = St.B) →
      ∃ q', (q' = St.A ∨ q' = St.B) ∧ dfaRun q (ls.flatMap litBits ++ t) = dfaRun q' t := by
  induction ls with
  | nil => intro q t hq; exact ⟨q, hq, rfl⟩
  | cons l ls ih =>
    intro q t hq
    obtain ⟨q', hq', h⟩ := ih St.B t (Or.inr rfl)
    refine ⟨q', hq', ?_⟩
    rw [List.flatMap_cons, List.append_assoc, run_lit l _ q hq, h]

theorem run_clause (c : List (ℕ × Bool)) (t : List Bool) (q : St) (hq : q = St.A ∨ q = St.B) :
    dfaRun q (clauseBits c ++ t) = dfaRun St.A t := by
  obtain ⟨q', hq', h⟩ := run_lits c q (false :: t) hq
  rw [clauseBits_append, h, run_cons]
  rcases hq' with rfl | rfl <;> rfl

theorem run_formula (φ : List (List (ℕ × Bool))) (t : List Bool) :
    dfaRun St.A (formulaBits φ ++ t) = dfaRun St.A t := by
  induction φ with
  | nil => rfl
  | cons c φ ih => rw [formulaBits_cons, List.append_assoc, run_clause c _ St.A (Or.inl rfl), ih]

theorem run_formulaBits (φ : List (List (ℕ × Bool))) : dfaRun St.A (formulaBits φ) = St.A := by
  have h := run_formula φ []
  rwa [List.append_nil] at h

/-! #### Every accepted string is an encoded formula -/

/-- Strings read from state `A`: encoded formulas. -/
abbrev LA (s : List Bool) : Prop := ∃ φ : List (List (ℕ × Bool)), s = formulaBits φ

/-- Strings read from state `B`: the rest of a clause, then a formula. -/
abbrev LB (s : List Bool) : Prop :=
  ∃ (ls : List (ℕ × Bool)) (φ : List (List (ℕ × Bool))),
    s = ls.flatMap litBits ++ false :: formulaBits φ

/-- Strings read from state `SG`: a sign, the rest of a clause, then a formula. -/
abbrev LSG (s : List Bool) : Prop :=
  ∃ (b : Bool) (ls : List (ℕ × Bool)) (φ : List (List (ℕ × Bool))),
    s = b :: (ls.flatMap litBits ++ false :: formulaBits φ)

/-- Strings read while reading a variable number, with `lastOk b` on the remaining digits. -/
abbrev NatLang (b : Bool) (s : List Bool) : Prop :=
  ∃ ds : List ℕ, (∀ d ∈ ds, d < 2) ∧ lastOk b ds = true ∧
    ∃ (sb : Bool) (ls : List (ℕ × Bool)) (φ : List (List (ℕ × Bool))),
      s = digitPairs ds ++ false :: sb :: (ls.flatMap litBits ++ false :: formulaBits φ)

/-- Strings read from state `D`: a digit, then the rest of the number. -/
abbrev LD (s : List Bool) : Prop := ∃ (d : Bool) (r : List Bool), s = d :: r ∧ NatLang d r

/-- The strings accepted from each state. -/
def StLang : St → List Bool → Prop
  | .A, s => LA s
  | .B, s => LB s
  | .SG, s => LSG s
  | .N0, s => NatLang true s
  | .Nb, s => NatLang false s
  | .D, s => LD s
  | .Dead, _ => False

theorem natLang_step (b d : Bool) {ds : List ℕ} (hds : ∀ x ∈ ds, x < 2)
    (hlast : lastOk d ds = true) (sb : Bool) (ls : List (ℕ × Bool))
    (φ : List (List (ℕ × Bool))) :
    NatLang b (true :: d :: (digitPairs ds ++ false :: sb ::
      (ls.flatMap litBits ++ false :: formulaBits φ))) := by
  cases d with
  | false =>
    refine ⟨0 :: ds, ?_, ?_, sb, ls, φ, ?_⟩
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx'
      · norm_num
      · exact hds x hx'
    · simpa [lastOk] using hlast
    · simp [digitPairs_cons]
  | true =>
    refine ⟨1 :: ds, ?_, ?_, sb, ls, φ, ?_⟩
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx'
      · norm_num
      · exact hds x hx'
    · simpa [lastOk] using hlast
    · simp [digitPairs_cons]

theorem lang_of_run (s : List Bool) : ∀ q : St, dfaRun q s = St.A → StLang q s := by
  induction s with
  | nil =>
    intro q h
    have hq : q = St.A := h
    subst hq
    show LA []
    exact ⟨[], rfl⟩
  | cons b s ih =>
    intro q h
    have h' := ih (dfaStep q b) h
    cases q <;> cases b
    · -- A, false
      obtain ⟨φ, rfl⟩ := (h' : LA s)
      show LA _
      exact ⟨[] :: φ, (formulaBits_cons [] φ).symm⟩
    · -- A, true
      obtain ⟨ds, hds, hlast, sb, ls, φ, rfl⟩ := (h' : NatLang true s)
      show LA _
      refine ⟨((Nat.ofDigits 2 ds, sb) :: ls) :: φ, ?_⟩
      rw [lit_of_nat hds hlast, formulaBits_cons, clauseBits_append, List.flatMap_cons,
        List.append_assoc]
    · -- B, false
      obtain ⟨φ, rfl⟩ := (h' : LA s)
      show LB _
      exact ⟨[], φ, rfl⟩
    · -- B, true
      obtain ⟨ds, hds, hlast, sb, ls, φ, rfl⟩ := (h' : NatLang true s)
      show LB _
      refine ⟨(Nat.ofDigits 2 ds, sb) :: ls, φ, ?_⟩
      rw [lit_of_nat hds hlast, List.flatMap_cons, List.append_assoc]
    · -- N0, false
      obtain ⟨sb, ls, φ, rfl⟩ := (h' : LSG s)
      show NatLang true _
      exact ⟨[], by simp, rfl, sb, ls, φ, rfl⟩
    · -- N0, true
      obtain ⟨d, r, rfl, ds, hds, hlast, sb, ls, φ, rfl⟩ := (h' : LD s)
      show NatLang true _
      exact natLang_step true d hds hlast sb ls φ
    · -- D, false
      show LD _
      exact ⟨false, s, rfl, h'⟩
    · -- D, true
      show LD _
      exact ⟨true, s, rfl, h'⟩
    · -- Nb, false
      exact (h' : False).elim
    · -- Nb, true
      obtain ⟨d, r, rfl, ds, hds, hlast, sb, ls, φ, rfl⟩ := (h' : LD s)
      show NatLang false _
      exact natLang_step false d hds hlast sb ls φ
    · -- SG, false
      obtain ⟨ls, φ, rfl⟩ := (h' : LB s)
      show LSG _
      exact ⟨false, ls, φ, rfl⟩
    · -- SG, true
      obtain ⟨ls, φ, rfl⟩ := (h' : LB s)
      show LSG _
      exact ⟨true, ls, φ, rfl⟩
    · -- Dead, false
      exact (h' : False).elim
    · -- Dead, true
      exact (h' : False).elim

/-- The automaton accepts exactly the encodings of CNF formulas. -/
theorem accepts_iff (s : List Bool) : dfaRun St.A s = St.A ↔ ∃ φ, s = formulaBits φ := by
  constructor
  · intro h
    exact (lang_of_run s St.A h : LA s)
  · rintro ⟨φ, rfl⟩
    exact run_formulaBits φ

/-! #### The encoding is injective -/

theorem pairs_inj : ∀ (ds ds' : List ℕ), (∀ d ∈ ds, d < 2) → (∀ d ∈ ds', d < 2) →
    ∀ (t t' : List Bool), digitPairs ds ++ false :: t = digitPairs ds' ++ false :: t' →
      ds = ds' ∧ t = t'
  | [], [], _, _, t, t', h => ⟨rfl, by simpa [digitPairs_nil] using h⟩
  | [], d' :: ds', _, _, t, t', h => by simp [digitPairs_nil, digitPairs_cons] at h
  | d :: ds, [], _, _, t, t', h => by simp [digitPairs_nil, digitPairs_cons] at h
  | d :: ds, d' :: ds', hds, hds', t, t', h => by
    rw [digitPairs_cons, digitPairs_cons] at h
    simp only [List.cons_append] at h
    obtain ⟨h1, h2⟩ := List.cons.inj (List.cons.inj h).2
    have hd := hds d (by simp)
    have hd' := hds' d' (by simp)
    have e : d = d' := by
      by_cases a : d = 1 <;> by_cases a' : d' = 1 <;> simp [a, a'] at h1 <;> omega
    obtain ⟨e2, e3⟩ := pairs_inj ds ds' (fun x hx => hds x (by simp [hx]))
      (fun x hx => hds' x (by simp [hx])) t t' h2
    exact ⟨by rw [e, e2], e3⟩

theorem nat_prefix {n n' : ℕ} {t t' : List Bool} (h : natBits n ++ t = natBits n' ++ t') :
    n = n' ∧ t = t' := by
  rw [natBits_append, natBits_append] at h
  obtain ⟨hd, ht⟩ := pairs_inj (Nat.digits 2 n) (Nat.digits 2 n')
    (fun d hd => Nat.digits_lt_base (by norm_num) hd)
    (fun d hd => Nat.digits_lt_base (by norm_num) hd) t t' h
  refine ⟨?_, ht⟩
  have h2 := congrArg (Nat.ofDigits (2 : ℕ)) hd
  rwa [Nat.ofDigits_digits, Nat.ofDigits_digits] at h2

theorem lit_prefix {l l' : ℕ × Bool} {t t' : List Bool} (h : litBits l ++ t = litBits l' ++ t') :
    l = l' ∧ t = t' := by
  rw [litBits_append, litBits_append] at h
  obtain ⟨h1, h2⟩ := nat_prefix (List.cons.inj h).2
  obtain ⟨h3, h4⟩ := List.cons.inj h2
  exact ⟨Prod.ext h1 h3, h4⟩

theorem lits_prefix : ∀ (ls ls' : List (ℕ × Bool)) (t t' : List Bool),
    ls.flatMap litBits ++ false :: t = ls'.flatMap litBits ++ false :: t' → ls = ls' ∧ t = t'
  | [], [], t, t', h => ⟨rfl, by simpa using h⟩
  | [], l' :: ls', t, t', h => by simp [litBits_append] at h
  | l :: ls, [], t, t', h => by simp [litBits_append] at h
  | l :: ls, l' :: ls', t, t', h => by
    simp only [List.flatMap_cons, List.append_assoc] at h
    obtain ⟨hl, hr⟩ := lit_prefix h
    obtain ⟨hls, ht⟩ := lits_prefix ls ls' t t' hr
    exact ⟨by rw [hl, hls], ht⟩

theorem clause_prefix {c c' : List (ℕ × Bool)} {t t' : List Bool}
    (h : clauseBits c ++ t = clauseBits c' ++ t') : c = c' ∧ t = t' := by
  rw [clauseBits_append, clauseBits_append] at h
  exact lits_prefix c c' t t' h

theorem formulaBits_inj : ∀ (φ φ' : List (List (ℕ × Bool))), formulaBits φ = formulaBits φ' → φ = φ'
  | [], [], _ => rfl
  | [], c' :: φ', h => by
    rw [formulaBits_nil, formulaBits_cons, clauseBits_append] at h
    simp at h
  | c :: φ, [], h => by
    rw [formulaBits_nil, formulaBits_cons, clauseBits_append] at h
    simp at h
  | c :: φ, c' :: φ', h => by
    rw [formulaBits_cons, formulaBits_cons] at h
    obtain ⟨hc, hr⟩ := clause_prefix h
    rw [hc, formulaBits_inj φ φ' hr]

theorem dfaRun_append (a b : List Bool) : ∀ q : St, dfaRun q (a ++ b) = dfaRun (dfaRun q a) b := by
  induction a with
  | nil => intro q; rfl
  | cons x a ih => intro q; exact ih (dfaStep q x)

end PNPMission.Link.Dfa

end

/-! ## Inlined from `Theorems/Lemmas/SatDefs.lean` -/

section

/-
The record encodings used by `PNPMission.sat_in_np`: a list of records `(v, b)` (a variable and a
value) is written as `natBits v` followed by `b`, record after record (`recsBits`). The consistency
checker reads records `(ds, b)` whose name `ds` is a list of bits, written as `true, d` for every
bit `d` of `ds`, then `false`, then `b` (`encName`, `encRaw`).
-/
open PNPMission

namespace PNPMission.Link.Sat

/-- The bit encoding of a list of records. -/
def recsBits : List (ℕ × Bool) → List Bool
  | [] => []
  | r :: rs => natBits r.1 ++ r.2 :: recsBits rs

/-- Records with the same variable have the same value. -/
def Consistent (rs : List (ℕ × Bool)) : Prop :=
  ∀ r ∈ rs, ∀ r' ∈ rs, r.1 = r'.1 → r.2 = r'.2

theorem recsBits_append : ∀ a b : List (ℕ × Bool), recsBits (a ++ b) = recsBits a ++ recsBits b
  | [], b => rfl
  | r :: a, b => by
    show natBits r.1 ++ r.2 :: recsBits (a ++ b) = (natBits r.1 ++ r.2 :: recsBits a) ++ recsBits b
    rw [recsBits_append a b]
    simp only [List.append_assoc, List.cons_append]

/-- A name (a list of bits): `true, d` for every bit `d`, then `false`. -/
def encName : List Bool → List Bool
  | [] => [false]
  | d :: ds => true :: d :: encName ds

/-- The bit encoding of a list of records with names. -/
def encRaw : List (List Bool × Bool) → List Bool
  | [] => []
  | r :: rs => encName r.1 ++ r.2 :: encRaw rs

/-- Records with the same name have the same value. -/
def ConsistentRaw (rs : List (List Bool × Bool)) : Prop :=
  ∀ r ∈ rs, ∀ r' ∈ rs, r.1 = r'.1 → r.2 = r'.2

end PNPMission.Link.Sat

end

/-! ## Inlined from `Theorems/Lemmas/SatStage1.lean` -/

section

/-
The first stage of the verifier of `PNPMission.sat_in_np`. Everything here is proved in Lean.

The machine reads `pairBits x w`. While separating `x` from `w` it runs the automaton of
`SatDfa.lean` on `x` (`splitQ`). It then reads the literals of `x` in order; for every literal
`(v, s)` it writes `natBits v` followed by the next value `b` of `w`, and records whether the
current clause contains a literal with `b xor s = true`. At the end it writes the records when
the automaton accepts and every clause has such a literal, and the records `[(0, false), (0, true)]`
(`badBits`) otherwise (`stage1`). `computable` proves the polynomial running time.
-/
open PNP.Gadget PNP.Semantics
open PNPMission

namespace PNPMission.Link.SatStage1

open Turing
open PNPMission.Link.Dfa (St dfaStep)
open PNPMission.Link.Pairing (iter_trans)
open PNPMission.Link.OccValue (split splitSteps split_pairs splitSteps_le split_len)

/-! #### One literal -/

/-- Copies the variable of a literal (with its terminator) and reads its sign. -/
def cpLit : List Bool → List Bool × Bool × List Bool
  | true :: d :: X => (true :: d :: (cpLit X).1, (cpLit X).2.1, (cpLit X).2.2)
  | [true] => ([true, false, false], false, [])
  | false :: s :: X => ([false], s, X)
  | [false] => ([false], false, [])
  | [] => ([false], false, [])

/-- The number of steps to copy a variable and read the sign. -/
def cpSteps : List Bool → ℕ
  | true :: _ :: X => cpSteps X + 1 + 1
  | [true] => 4
  | false :: _ :: _ => 2
  | [false] => 2
  | [] => 2

theorem cpLit_len : ∀ X : List Bool, (cpLit X).2.2.length ≤ X.length
  | true :: d :: X => by
    have := cpLit_len X
    show (cpLit X).2.2.length ≤ (true :: d :: X).length
    simp only [List.length_cons]
    omega
  | [true] => by
    show ([] : List Bool).length ≤ [true].length
    simp
  | false :: s :: X => by
    show X.length ≤ (false :: s :: X).length
    simp only [List.length_cons]
    omega
  | [false] => by
    show ([] : List Bool).length ≤ [false].length
    simp
  | [] => by
    show ([] : List Bool).length ≤ ([] : List Bool).length
    simp

theorem cpLit_out_len : ∀ X : List Bool,
    (cpLit X).1.length + 3 * (cpLit X).2.2.length ≤ 3 * X.length + 3
  | true :: d :: X => by
    have := cpLit_out_len X
    show (true :: d :: (cpLit X).1).length + 3 * (cpLit X).2.2.length ≤
      3 * (true :: d :: X).length + 3
    simp only [List.length_cons]
    omega
  | [true] => by
    show ([true, false, false] : List Bool).length + 3 * ([] : List Bool).length ≤
      3 * [true].length + 3
    simp
  | false :: s :: X => by
    show ([false] : List Bool).length + 3 * X.length ≤ 3 * (false :: s :: X).length + 3
    simp only [List.length_cons, List.length_nil]
    omega
  | [false] => by
    show ([false] : List Bool).length + 3 * ([] : List Bool).length ≤ 3 * [false].length + 3
    simp
  | [] => by
    show ([false] : List Bool).length + 3 * ([] : List Bool).length ≤
      3 * ([] : List Bool).length + 3
    simp

theorem cpSteps_bound : ∀ X : List Bool,
    cpSteps X + 6 * (cpLit X).2.2.length ≤ 6 * X.length + 4
  | true :: d :: X => by
    have := cpSteps_bound X
    show cpSteps X + 1 + 1 + 6 * (cpLit X).2.2.length ≤ 6 * (true :: d :: X).length + 4
    simp only [List.length_cons]
    omega
  | [true] => by
    show 4 + 6 * ([] : List Bool).length ≤ 6 * [true].length + 4
    simp
  | false :: s :: X => by
    show 2 + 6 * X.length ≤ 6 * (false :: s :: X).length + 4
    simp only [List.length_cons]
    omega
  | [false] => by
    show 2 + 6 * ([] : List Bool).length ≤ 6 * [false].length + 4
    simp
  | [] => by
    show 2 + 6 * ([] : List Bool).length ≤ 6 * ([] : List Bool).length + 4
    simp

/-! #### The whole formula -/

/-- The records written for the encoding `X` with occurrence values `L`, current-clause flag `c`
and all-clauses flag `k`, and the final all-clauses flag. -/
def mproc : List Bool → List Bool → Bool → Bool → List Bool × Bool
  | [], _, _, k => ([], k)
  | false :: X, L, c, k => mproc X L false (k && c)
  | true :: X, L, c, k =>
    ((cpLit X).1 ++ L.head?.getD false ::
        (mproc (cpLit X).2.2 L.tail (c || (L.head?.getD false ^^ (cpLit X).2.1)) k).1,
      (mproc (cpLit X).2.2 L.tail (c || (L.head?.getD false ^^ (cpLit X).2.1)) k).2)
termination_by X _ _ _ => X.length
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | exact cpLit_len _

/-- The number of steps of the main loop. -/
def mSteps : List Bool → ℕ
  | [] => 1
  | false :: X => mSteps X + 1
  | true :: X => mSteps (cpLit X).2.2 + 1 + cpSteps X + 1
termination_by X => X.length
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | exact cpLit_len _

theorem mproc_nil (L : List Bool) (c k : Bool) : mproc [] L c k = ([], k) := by rw [mproc]
theorem mproc_false (X L : List Bool) (c k : Bool) :
    mproc (false :: X) L c k = mproc X L false (k && c) := by rw [mproc]
theorem mproc_true (X L : List Bool) (c k : Bool) :
    mproc (true :: X) L c k =
      ((cpLit X).1 ++ L.head?.getD false ::
          (mproc (cpLit X).2.2 L.tail (c || (L.head?.getD false ^^ (cpLit X).2.1)) k).1,
        (mproc (cpLit X).2.2 L.tail (c || (L.head?.getD false ^^ (cpLit X).2.1)) k).2) := by
  rw [mproc]
theorem mproc_true_fst (X L : List Bool) (c k : Bool) :
    (mproc (true :: X) L c k).1 =
      (cpLit X).1 ++ L.head?.getD false ::
        (mproc (cpLit X).2.2 L.tail (c || (L.head?.getD false ^^ (cpLit X).2.1)) k).1 := by
  simp only [mproc_true]
theorem mproc_true_snd (X L : List Bool) (c k : Bool) :
    (mproc (true :: X) L c k).2 =
      (mproc (cpLit X).2.2 L.tail (c || (L.head?.getD false ^^ (cpLit X).2.1)) k).2 := by
  simp only [mproc_true]
theorem mSteps_nil : mSteps [] = 1 := by rw [mSteps]
theorem mSteps_false (X : List Bool) : mSteps (false :: X) = mSteps X + 1 := by rw [mSteps]
theorem mSteps_true (X : List Bool) :
    mSteps (true :: X) = mSteps (cpLit X).2.2 + 1 + cpSteps X + 1 := by rw [mSteps]

theorem mSteps_bound (n : ℕ) : ∀ X : List Bool, X.length ≤ n → mSteps X ≤ 6 * X.length + 1 := by
  induction n with
  | zero =>
    intro X hX
    rw [List.eq_nil_of_length_eq_zero (by omega : X.length = 0), mSteps_nil]
    simp
  | succ n ih =>
    intro X hX
    rcases X with _ | ⟨_ | _, X⟩
    · rw [mSteps_nil]
      simp
    · rw [mSteps_false]
      have := ih X (by simp at hX; omega)
      simp only [List.length_cons]
      omega
    · rw [mSteps_true]
      have h1 := cpLit_len X
      have h2 := cpSteps_bound X
      have := ih (cpLit X).2.2 (by simp at hX; omega)
      simp only [List.length_cons]
      omega

theorem mproc_len (n : ℕ) : ∀ (X L : List Bool) (c k : Bool), X.length ≤ n →
    (mproc X L c k).1.length ≤ 5 * X.length := by
  induction n with
  | zero =>
    intro X L c k hX
    rw [List.eq_nil_of_length_eq_zero (by omega : X.length = 0), mproc_nil]
    simp
  | succ n ih =>
    intro X L c k hX
    rcases X with _ | ⟨_ | _, X⟩
    · rw [mproc_nil]
      simp
    · rw [mproc_false]
      have := ih X L false (k && c) (by simp at hX; omega)
      simp only [List.length_cons]
      omega
    · rw [mproc_true_fst]
      have h1 := cpLit_len X
      have h2 := cpLit_out_len X
      have := ih (cpLit X).2.2 L.tail (c || (L.head?.getD false ^^ (cpLit X).2.1)) k
        (by simp at hX; omega)
      simp only [List.length_append, List.length_cons]
      omega

/-! #### The automaton during the separation -/

/-- The automaton state after the separation phase. -/
def splitQ : List Bool → St → St
  | true :: b :: I, q => splitQ I (dfaStep q b)
  | [true], q => dfaStep q false
  | _, q => q

/-- The records `[(0, false), (0, true)]`, written when the input is rejected. -/
def badBits : List Bool := [false, false, false, true]

/-- The map computed by the machine. -/
def stage1 (z : List Bool) : List Bool :=
  bif decide (splitQ z St.A = St.A) && (mproc (split z []).1.reverse (split z []).2 false true).2
  then (mproc (split z []).1.reverse (split z []).2 false true).1 else badBits

/-! #### The machine -/

/-- Stacks. -/
inductive SK
  | I | X1 | X | O | R
  deriving DecidableEq

instance : Fintype SK :=
  Fintype.ofList [SK.I, SK.X1, SK.X, SK.O, SK.R] (fun x => by cases x <;> simp)

/-- Labels. -/
inductive Lbl
  | P0 | P0b | P1 | P2 | K | K2 | Sg | Bt | E | F1 | F2 | G1 | G2 | B | Fz
  deriving DecidableEq

instance : Fintype Lbl :=
  Fintype.ofList [Lbl.P0, Lbl.P0b, Lbl.P1, Lbl.P2, Lbl.K, Lbl.K2, Lbl.Sg, Lbl.Bt, Lbl.E, Lbl.F1,
    Lbl.F2, Lbl.G1, Lbl.G2, Lbl.B, Lbl.Fz] (fun x => by cases x <;> simp)

/-- All stacks hold bits. -/
abbrev ΓL : SK → Type := fun _ => Bool

/-- Internal state: the last bit popped, the sign read, the automaton state, the current-clause
flag and the all-clauses flag. -/
abbrev Var := Option Bool × Bool × St × Bool × Bool

/-- The initial internal state. -/
def initV : Var := (none, false, St.A, false, true)

/-- Move all of stack `s` onto stack `t`. -/
def mv (s t : SK) (self next : Lbl) : TM2.Stmt ΓL Lbl Var :=
  .pop s (fun v o => (o, v.2)) <|
    .branch (fun v => v.1.isSome)
      (.push t (fun v => v.1.getD false) <| .goto (fun _ => self))
      (.goto (fun _ => next))

/-- Empty stack `s`. -/
def clr (s : SK) (self next : Lbl) : TM2.Stmt ΓL Lbl Var :=
  .pop s (fun v o => (o, v.2)) <|
    .branch (fun v => v.1.isSome) (.goto (fun _ => self)) (.goto (fun _ => next))

/-- The program. -/
def program : Lbl → TM2.Stmt ΓL Lbl Var
  | .P0 => .pop SK.I (fun v o => (o, v.2)) <| .goto (fun v => bif v.1.getD false then .P0b else .P1)
  | .P0b => .pop SK.I (fun v o => (o, v.2.1, dfaStep v.2.2.1 (o.getD false), v.2.2.2)) <|
      .push SK.X1 (fun v => v.1.getD false) <| .goto (fun _ => .P0)
  | .P1 => mv SK.X1 SK.X .P1 .P2
  | .P2 => .pop SK.X (fun v o => (o, v.2)) <|
      .branch (fun v => v.1 == some true) (.goto (fun _ => .K))
        (.branch (fun v => v.1 == some false)
          (.load (fun v => (v.1, v.2.1, v.2.2.1, false, v.2.2.2.2 && v.2.2.2.1)) <|
            .goto (fun _ => .P2))
          (.goto (fun _ => .E)))
  | .K => .pop SK.X (fun v o => (o, v.2)) <|
      .branch (fun v => v.1 == some true)
        (.push SK.O (fun _ => true) <| .goto (fun _ => .K2))
        (.push SK.O (fun _ => false) <| .goto (fun _ => .Sg))
  | .K2 => .pop SK.X (fun v o => (o, v.2)) <| .push SK.O (fun v => v.1.getD false) <|
      .goto (fun _ => .K)
  | .Sg => .pop SK.X (fun v o => (o, o.getD false, v.2.2)) <| .goto (fun _ => .Bt)
  | .Bt => .pop SK.I (fun v o => (o, v.2.1, v.2.2.1, v.2.2.2.1 || ((o.getD false) ^^ v.2.1),
        v.2.2.2.2)) <|
      .push SK.O (fun v => v.1.getD false) <| .goto (fun _ => .P2)
  | .E => .goto (fun v => bif decide (v.2.2.1 = St.A) && v.2.2.2.2 then .F1 else .G1)
  | .F1 => clr SK.I .F1 .F2
  | .F2 => mv SK.O SK.R .F2 .Fz
  | .G1 => clr SK.I .G1 .G2
  | .G2 => clr SK.O .G2 .B
  | .B => .push SK.R (fun _ => true) <| .push SK.R (fun _ => false) <|
      .push SK.R (fun _ => false) <| .push SK.R (fun _ => false) <| .goto (fun _ => .Fz)
  | .Fz => .load (fun _ => initV) .halt

/-- The machine. -/
abbrev machine : FinTM2 where
  K := SK
  k₀ := SK.I
  k₁ := SK.R
  Γ := ΓL
  Λ := Lbl
  main := Lbl.P0
  σ := Var
  initialState := initV
  Γk₀Fin := (inferInstance : Fintype Bool)
  m := program

/-- Configurations. -/
abbrev CfgL : Type := TM2.Cfg ΓL Lbl Var

/-- One step. -/
abbrev advance : Option CfgL → Option CfgL := fun s => s.bind machine.step

/-- The stacks from five lists. -/
def stk (I X1 X O R : List Bool) : ∀ k, List (ΓL k)
  | .I => I | .X1 => X1 | .X => X | .O => O | .R => R

/-- A configuration. -/
def cfg (l : Option Lbl) (v : Var) (I X1 X O R : List Bool) : CfgL :=
  ⟨l, v, stk I X1 X O R⟩

theorem cfg_eq {l : Option Lbl} {v : Var} {t : ∀ k, List (ΓL k)} {I X1 X O R : List Bool}
    (h : t = stk I X1 X O R) : (⟨l, v, t⟩ : CfgL) = cfg l v I X1 X O R := by
  subst h
  rfl

theorem iter_step {α : Type*} {f : α → α} {x y z : α} {n : ℕ} (h₁ : f x = y) (h₂ : f^[n] y = z) :
    f^[n + 1] x = z := by
  rw [Function.iterate_succ_apply, h₁, h₂]

theorem one_step {x y : Option CfgL} (h : advance x = y) : advance^[1] x = y := h

/-! #### Single steps -/

section Steps
variable (I X1 X O R : List Bool) (v : Var) (b : Bool)

theorem P0_true : advance (some (cfg (some .P0) v (true :: I) X1 X O R)) =
    some (cfg (some .P0b) (some true, v.2) I X1 X O R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem P0_false : advance (some (cfg (some .P0) v (false :: I) X1 X O R)) =
    some (cfg (some .P1) (some false, v.2) I X1 X O R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem P0_nil : advance (some (cfg (some .P0) v [] X1 X O R)) =
    some (cfg (some .P1) (none, v.2) [] X1 X O R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem P0b_cons : advance (some (cfg (some .P0b) v (b :: I) X1 X O R)) =
    some (cfg (some .P0) (some b, v.2.1, dfaStep v.2.2.1 b, v.2.2.2) I (b :: X1) X O R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem P0b_nil : advance (some (cfg (some .P0b) v [] X1 X O R)) =
    some (cfg (some .P0) (none, v.2.1, dfaStep v.2.2.1 false, v.2.2.2) [] (false :: X1) X O R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem P1_cons : advance (some (cfg (some .P1) v I (b :: X1) X O R)) =
    some (cfg (some .P1) (some b, v.2) I X1 (b :: X) O R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem P1_nil : advance (some (cfg (some .P1) v I [] X O R)) =
    some (cfg (some .P2) (none, v.2) I [] X O R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem P2_true : advance (some (cfg (some .P2) v I X1 (true :: X) O R)) =
    some (cfg (some .K) (some true, v.2) I X1 X O R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem P2_false : advance (some (cfg (some .P2) v I X1 (false :: X) O R)) =
    some (cfg (some .P2) (some false, v.2.1, v.2.2.1, false, v.2.2.2.2 && v.2.2.2.1)
      I X1 X O R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem P2_nil : advance (some (cfg (some .P2) v I X1 [] O R)) =
    some (cfg (some .E) (none, v.2) I X1 [] O R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem K_true : advance (some (cfg (some .K) v I X1 (true :: X) O R)) =
    some (cfg (some .K2) (some true, v.2) I X1 X (true :: O) R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem K_false : advance (some (cfg (some .K) v I X1 (false :: X) O R)) =
    some (cfg (some .Sg) (some false, v.2) I X1 X (false :: O) R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem K_nil : advance (some (cfg (some .K) v I X1 [] O R)) =
    some (cfg (some .Sg) (none, v.2) I X1 [] (false :: O) R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem K2_cons : advance (some (cfg (some .K2) v I X1 (b :: X) O R)) =
    some (cfg (some .K) (some b, v.2) I X1 X (b :: O) R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem K2_nil : advance (some (cfg (some .K2) v I X1 [] O R)) =
    some (cfg (some .K) (none, v.2) I X1 [] (false :: O) R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem Sg_cons : advance (some (cfg (some .Sg) v I X1 (b :: X) O R)) =
    some (cfg (some .Bt) (some b, b, v.2.2) I X1 X O R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem Sg_nil : advance (some (cfg (some .Sg) v I X1 [] O R)) =
    some (cfg (some .Bt) (none, false, v.2.2) I X1 [] O R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem Bt_cons : advance (some (cfg (some .Bt) v (b :: I) X1 X O R)) =
    some (cfg (some .P2) (some b, v.2.1, v.2.2.1, v.2.2.2.1 || (b ^^ v.2.1), v.2.2.2.2)
      I X1 X (b :: O) R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem Bt_nil : advance (some (cfg (some .Bt) v [] X1 X O R)) =
    some (cfg (some .P2) (none, v.2.1, v.2.2.1, v.2.2.2.1 || (false ^^ v.2.1), v.2.2.2.2)
      [] X1 X (false :: O) R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem F1_cons : advance (some (cfg (some .F1) v (b :: I) X1 X O R)) =
    some (cfg (some .F1) (some b, v.2) I X1 X O R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem F1_nil : advance (some (cfg (some .F1) v [] X1 X O R)) =
    some (cfg (some .F2) (none, v.2) [] X1 X O R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem F2_cons : advance (some (cfg (some .F2) v I X1 X (b :: O) R)) =
    some (cfg (some .F2) (some b, v.2) I X1 X O (b :: R)) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem F2_nil : advance (some (cfg (some .F2) v I X1 X [] R)) =
    some (cfg (some .Fz) (none, v.2) I X1 X [] R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem G1_cons : advance (some (cfg (some .G1) v (b :: I) X1 X O R)) =
    some (cfg (some .G1) (some b, v.2) I X1 X O R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem G1_nil : advance (some (cfg (some .G1) v [] X1 X O R)) =
    some (cfg (some .G2) (none, v.2) [] X1 X O R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem G2_cons : advance (some (cfg (some .G2) v I X1 X (b :: O) R)) =
    some (cfg (some .G2) (some b, v.2) I X1 X O R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem G2_nil : advance (some (cfg (some .G2) v I X1 X [] R)) =
    some (cfg (some .B) (none, v.2) I X1 X [] R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem B_step : advance (some (cfg (some .B) v I X1 X O R)) =
    some (cfg (some .Fz) v I X1 X O (false :: false :: false :: true :: R)) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem Fz_step : advance (some (cfg (some .Fz) v I X1 X O R)) =
    some (cfg none initV I X1 X O R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl

end Steps

theorem E_go (o : Option Bool) (s : Bool) (q : St) (c k : Bool) (I X1 X O R : List Bool) :
    advance (some (cfg (some .E) (o, s, q, c, k) I X1 X O R)) =
      some (cfg (some (bif decide (q = St.A) && k then Lbl.F1 else Lbl.G1)) (o, s, q, c, k)
        I X1 X O R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl

/-! #### Runs -/

theorem P1_run (I O R : List Bool) : ∀ (X1 X' : List Bool) (v : Var),
    advance^[X1.length + 1] (some (cfg (some .P1) v I X1 X' O R)) =
      some (cfg (some .P2) (none, v.2) I [] (X1.reverse ++ X') O R)
  | [], X', v => iter_step (P1_nil I X' O R v) rfl
  | b :: X1, X', v => by
    rw [List.reverse_cons, List.append_assoc]
    exact iter_step (P1_cons I X1 X' O R v b) (P1_run I O R X1 (b :: X') (some b, v.2))

theorem F1_run (X1 X O R : List Bool) : ∀ (I : List Bool) (v : Var),
    advance^[I.length + 1] (some (cfg (some .F1) v I X1 X O R)) =
      some (cfg (some .F2) (none, v.2) [] X1 X O R)
  | [], v => iter_step (F1_nil X1 X O R v) rfl
  | b :: I, v => iter_step (F1_cons I X1 X O R v b) (F1_run X1 X O R I (some b, v.2))

theorem F2_run (I X1 X : List Bool) : ∀ (O R : List Bool) (v : Var),
    advance^[O.length + 1] (some (cfg (some .F2) v I X1 X O R)) =
      some (cfg (some .Fz) (none, v.2) I X1 X [] (O.reverse ++ R))
  | [], R, v => iter_step (F2_nil I X1 X R v) rfl
  | b :: O, R, v => by
    rw [List.reverse_cons, List.append_assoc]
    exact iter_step (F2_cons I X1 X O R v b) (F2_run I X1 X O (b :: R) (some b, v.2))

theorem G1_run (X1 X O R : List Bool) : ∀ (I : List Bool) (v : Var),
    advance^[I.length + 1] (some (cfg (some .G1) v I X1 X O R)) =
      some (cfg (some .G2) (none, v.2) [] X1 X O R)
  | [], v => iter_step (G1_nil X1 X O R v) rfl
  | b :: I, v => iter_step (G1_cons I X1 X O R v b) (G1_run X1 X O R I (some b, v.2))

theorem G2_run (I X1 X R : List Bool) : ∀ (O : List Bool) (v : Var),
    advance^[O.length + 1] (some (cfg (some .G2) v I X1 X O R)) =
      some (cfg (some .B) (none, v.2) I X1 X [] R)
  | [], v => iter_step (G2_nil I X1 X R v) rfl
  | b :: O, v => iter_step (G2_cons I X1 X O R v b) (G2_run I X1 X R O (some b, v.2))

theorem split_run (X O R : List Bool) : ∀ (I acc : List Bool) (v : Var),
    ∃ o', advance^[splitSteps I] (some (cfg (some .P0) v I acc X O R)) =
      some (cfg (some .P1) (o', v.2.1, splitQ I v.2.2.1, v.2.2.2) (split I acc).2 (split I acc).1
        X O R)
  | true :: b :: I, acc, v => by
    obtain ⟨o', h⟩ := split_run X O R I (b :: acc) (some b, v.2.1, dfaStep v.2.2.1 b, v.2.2.2)
    exact ⟨o', iter_step (P0_true (b :: I) acc X O R v)
      (iter_step (P0b_cons I acc X O R (some true, v.2) b) h)⟩
  | [true], acc, v => ⟨_, iter_step (P0_true [] acc X O R v)
      (iter_step (P0b_nil acc X O R (some true, v.2))
        (iter_step (P0_nil (false :: acc) X O R (none, v.2.1, dfaStep v.2.2.1 false, v.2.2.2))
          rfl))⟩
  | false :: I, acc, v => ⟨_, iter_step (P0_false I acc X O R v) rfl⟩
  | [], acc, v => ⟨_, iter_step (P0_nil acc X O R v) rfl⟩

theorem cp_run (I : List Bool) : ∀ (X O : List Bool) (v : Var),
    ∃ o', advance^[cpSteps X] (some (cfg (some .K) v I [] X O [])) =
      some (cfg (some .Bt) (o', (cpLit X).2.1, v.2.2) I [] (cpLit X).2.2
        ((cpLit X).1.reverse ++ O) [])
  | true :: d :: X, O, v => by
    obtain ⟨o', h⟩ := cp_run I X (d :: true :: O) (some d, v.2)
    refine ⟨o', ?_⟩
    have e : (cpLit (true :: d :: X)).1.reverse ++ O = (cpLit X).1.reverse ++ d :: true :: O := by
      show (true :: d :: (cpLit X).1).reverse ++ O = _
      simp [List.reverse_cons, List.append_assoc]
    rw [e]
    exact iter_step (K_true I [] (d :: X) O [] v)
      (iter_step (K2_cons I [] X (true :: O) [] (some true, v.2) d) h)
  | [true], O, v => ⟨_, iter_step (K_true I [] [] O [] v)
      (iter_step (K2_nil I [] (true :: O) [] (some true, v.2))
        (iter_step (K_nil I [] (false :: true :: O) [] (none, v.2))
          (iter_step (Sg_nil I [] (false :: false :: true :: O) [] (none, v.2)) rfl)))⟩
  | false :: s :: X, O, v => ⟨_, iter_step (K_false I [] (s :: X) O [] v)
      (iter_step (Sg_cons I [] X (false :: O) [] (some false, v.2) s) rfl)⟩
  | [false], O, v => ⟨_, iter_step (K_false I [] [] O [] v)
      (iter_step (Sg_nil I [] (false :: O) [] (some false, v.2)) rfl)⟩
  | [], O, v => ⟨_, iter_step (K_nil I [] O [] v)
      (iter_step (Sg_nil I [] (false :: O) [] (none, v.2)) rfl)⟩

theorem mrun (n : ℕ) : ∀ (X L O : List Bool) (o : Option Bool) (s : Bool) (q : St) (c k : Bool),
    X.length ≤ n →
    ∃ (o' : Option Bool) (s' c' : Bool) (L' : List Bool), L'.length ≤ L.length ∧
      advance^[mSteps X] (some (cfg (some .P2) (o, s, q, c, k) L [] X O [])) =
        some (cfg (some .E) (o', s', q, c', (mproc X L c k).2) L' [] []
          ((mproc X L c k).1.reverse ++ O) []) := by
  induction n with
  | zero =>
    intro X L O o s q c k hX
    rw [List.eq_nil_of_length_eq_zero (by omega : X.length = 0), mSteps_nil, mproc_nil]
    exact ⟨none, s, c, L, le_rfl, iter_step (P2_nil L [] O [] (o, s, q, c, k)) rfl⟩
  | succ n ih =>
    intro X L O o s q c k hX
    rcases X with _ | ⟨_ | _, X⟩
    · rw [mSteps_nil, mproc_nil]
      exact ⟨none, s, c, L, le_rfl, iter_step (P2_nil L [] O [] (o, s, q, c, k)) rfl⟩
    · rw [mSteps_false, mproc_false]
      obtain ⟨o', s', c', L', hL, h⟩ :=
        ih X L O (some false) s q false (k && c) (by simp at hX; omega)
      exact ⟨o', s', c', L', hL, iter_step (P2_false L [] X O [] (o, s, q, c, k)) h⟩
    · rw [mSteps_true, mproc_true_fst, mproc_true_snd]
      simp only [List.reverse_append, List.reverse_cons, List.append_assoc, List.singleton_append]
      have hX' : (cpLit X).2.2.length ≤ n := le_trans (cpLit_len X) (by simp at hX; omega)
      obtain ⟨o1, hK⟩ := cp_run L X O (some true, s, q, c, k)
      cases L with
      | nil =>
        obtain ⟨o', s', c', L', hL, hR⟩ :=
          ih (cpLit X).2.2 [] (false :: ((cpLit X).1.reverse ++ O)) none (cpLit X).2.1 q
            (c || (false ^^ (cpLit X).2.1)) k hX'
        exact ⟨o', s', c', L', hL, iter_step (P2_true [] [] X O [] (o, s, q, c, k))
          (iter_trans hK (iter_step (Bt_nil [] (cpLit X).2.2 ((cpLit X).1.reverse ++ O) []
            (o1, (cpLit X).2.1, q, c, k)) hR))⟩
      | cons b L0 =>
        obtain ⟨o', s', c', L', hL, hR⟩ :=
          ih (cpLit X).2.2 L0 (b :: ((cpLit X).1.reverse ++ O)) (some b) (cpLit X).2.1 q
            (c || (b ^^ (cpLit X).2.1)) k hX'
        exact ⟨o', s', c', L', le_trans hL (Nat.le_succ _),
          iter_step (P2_true (b :: L0) [] X O [] (o, s, q, c, k))
            (iter_trans hK (iter_step (Bt_cons L0 [] (cpLit X).2.2 ((cpLit X).1.reverse ++ O) []
              (o1, (cpLit X).2.1, q, c, k) b) hR))⟩

theorem bound_sq (n : ℕ) : 20 * n + 15 ≤ 5 * n ^ 2 + 20 * n + 15 := by
  have h := Nat.le_add_left (20 * n + 15) (5 * n ^ 2)
  rw [← Nat.add_assoc] at h
  exact h

/-- The run of the machine on `z`, with a step count bounded by `5n² + 20n + 15`. -/
theorem run_all (z : List Bool) :
    ∃ N : ℕ, N ≤ 5 * z.length ^ 2 + 20 * z.length + 15 ∧
      advance^[N] (some (cfg (some .P0) initV z [] [] [] [])) =
        some (cfg none initV [] [] [] [] (stage1 z)) := by
  obtain ⟨v1, h1⟩ := split_run [] [] [] z [] initV
  have h2 := P1_run (split z []).2 [] [] (split z []).1 []
    (v1, initV.2.1, splitQ z initV.2.2.1, initV.2.2.2)
  simp only [List.append_nil] at h2
  obtain ⟨o3, s3, c3, L', hL, h3⟩ := mrun (split z []).1.reverse.length (split z []).1.reverse
    (split z []).2 [] none false (splitQ z St.A) false true le_rfl
  simp only [List.append_nil] at h3
  have hE := E_go o3 s3 (splitQ z St.A) c3
    (mproc (split z []).1.reverse (split z []).2 false true).2 L' [] []
    (mproc (split z []).1.reverse (split z []).2 false true).1.reverse []
  have hs := splitSteps_le z
  have hl := split_len z []
  simp only [List.length_nil, Nat.add_zero] at hl
  obtain ⟨hl1, hl2⟩ := hl
  have hm := mSteps_bound (split z []).1.reverse.length (split z []).1.reverse le_rfl
  rw [List.length_reverse] at hm
  have hp := mproc_len (split z []).1.reverse.length (split z []).1.reverse (split z []).2
    false true le_rfl
  rw [List.length_reverse] at hp
  cases hb : (decide (splitQ z St.A = St.A) &&
      (mproc (split z []).1.reverse (split z []).2 false true).2) with
  | true =>
    rw [hb] at hE
    have hst : stage1 z = (mproc (split z []).1.reverse (split z []).2 false true).1 := by
      simp only [stage1, hb, cond_true]
    have h4 := F1_run [] [] (mproc (split z []).1.reverse (split z []).2 false true).1.reverse []
      L' (o3, s3, splitQ z St.A, c3, (mproc (split z []).1.reverse (split z []).2 false true).2)
    have h5 := F2_run [] [] [] (mproc (split z []).1.reverse (split z []).2 false true).1.reverse
      [] (none, s3, splitQ z St.A, c3, (mproc (split z []).1.reverse (split z []).2 false true).2)
    simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at h5
    have h6 := one_step (Fz_step [] [] [] [] (mproc (split z []).1.reverse (split z []).2
      false true).1 (none, s3, splitQ z St.A, c3,
        (mproc (split z []).1.reverse (split z []).2 false true).2))
    have hall := iter_trans (iter_trans (iter_trans (iter_trans (iter_trans (iter_trans h1 h2) h3)
      (one_step hE)) h4) h5) h6
    rw [hst]
    refine ⟨_, le_trans ?_ (bound_sq z.length), hall⟩
    omega
  | false =>
    rw [hb] at hE
    have hst : stage1 z = badBits := by
      simp only [stage1, hb, cond_false]
    have h4 := G1_run [] [] (mproc (split z []).1.reverse (split z []).2 false true).1.reverse []
      L' (o3, s3, splitQ z St.A, c3, (mproc (split z []).1.reverse (split z []).2 false true).2)
    have h5 := G2_run [] [] [] []
      (mproc (split z []).1.reverse (split z []).2 false true).1.reverse
      (none, s3, splitQ z St.A, c3, (mproc (split z []).1.reverse (split z []).2 false true).2)
    simp only [List.length_reverse] at h5
    have h6 := one_step (B_step [] [] [] [] [] (none, s3, splitQ z St.A, c3,
      (mproc (split z []).1.reverse (split z []).2 false true).2))
    have h7 := one_step (Fz_step [] [] [] [] [false, false, false, true] (none, s3,
      splitQ z St.A, c3, (mproc (split z []).1.reverse (split z []).2 false true).2))
    have hall := iter_trans (iter_trans (iter_trans (iter_trans (iter_trans (iter_trans
      (iter_trans h1 h2) h3) (one_step hE)) h4) h5) h6) h7
    rw [hst]
    refine ⟨_, le_trans ?_ (bound_sq z.length), hall⟩
    omega

/-- The machine computes `stage1` in polynomial time. -/
theorem computable : PolyTimeComputable stage1 := by
  refine ⟨{ tm := machine, inputAlphabet := Equiv.refl Bool, outputAlphabet := Equiv.refl Bool,
            time := 5 * Polynomial.X ^ 2 + 20 * Polynomial.X + 15, outputsFun := ?_ }⟩
  intro z
  have e := run_all z
  have hi : initList machine z = cfg (some .P0) initV z [] [] [] [] := by
    apply cfg_eq; funext k; cases k <;> rfl
  have ho : haltList machine (stage1 z) = cfg none initV [] [] [] [] (stage1 z) := by
    apply cfg_eq; funext k; cases k <;> rfl
  refine ⟨⟨e.choose, ?_⟩, ?_⟩
  · change advance^[_] (some (initList machine (z.map id))) =
      some (haltList machine ((stage1 z).map id))
    rw [List.map_id, List.map_id, hi, ho]
    exact e.choose_spec.2
  · refine le_trans e.choose_spec.1 (le_of_eq ?_)
    simp [bitStringEncoding]

end PNPMission.Link.SatStage1

end

/-! ## Inlined from `Theorems/Lemmas/Checker.lean` -/

section

/-
The consistency checker of `PNPMission.sat_in_np`. Everything here is proved in Lean.

The machine reads the encoding `encRaw rs` of a list of records `(ds, b)` (a name `ds`, a list of
bits, and a value `b`). For every record `(ds0, b0)` it copies the name `ds0` to a stack `C`
(keeping `b0` in its state), then compares `ds0` bit by bit with the name of every later record,
moving the later records to a stack `T`. A later record with the name `ds0` and a value different
from `b0` sets the flag `bad`. Then the later records are moved back and the next record is read.
At the end the machine writes `!bad` (`chkF`). `chk_spec`: the output is `true` exactly when the
records are consistent; `computable`: the running time is at most `2n² + 3n + 2`.
-/
open PNPMission

namespace PNPMission.Link.Checker

open Turing
open PNPMission.Link.Pairing (iter_trans)
open PNPMission.Link.Sat (encName encRaw ConsistentRaw)

/-! #### The function computed -/

/-- Equality of two names, as a bit. -/
def eqF : List Bool → List Bool → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | d0 :: a, d :: c => (d0 == d) && eqF a c

/-- The record `r` has the name `ds0` and a value different from `b0`. -/
def pr (ds0 : List Bool) (b0 : Bool) (r : List Bool × Bool) : Bool :=
  eqF ds0 r.1 && (r.2 != b0)

/-- Some record has a later record with the same name and another value. -/
def badF : List (List Bool × Bool) → Bool
  | [] => false
  | r0 :: rs => rs.any (pr r0.1 r0.2) || badF rs

/-- The map computed by the machine. -/
def chkF (rs : List (List Bool × Bool)) : Bool := !badF rs

theorem eqF_iff : ∀ a c : List Bool, eqF a c = true ↔ a = c
  | [], [] => by simp [eqF]
  | [], _ :: _ => by simp [eqF]
  | _ :: _, [] => by simp [eqF]
  | d0 :: a, d :: c => by simp [eqF, eqF_iff a c]

theorem consistent_cons (r0 : List Bool × Bool) (rs : List (List Bool × Bool)) :
    ConsistentRaw (r0 :: rs) ↔ (∀ r ∈ rs, r0.1 = r.1 → r0.2 = r.2) ∧ ConsistentRaw rs := by
  constructor
  · intro h
    exact ⟨fun r hr he => h r0 List.mem_cons_self r (List.mem_cons_of_mem _ hr) he,
      fun r hr r' hr' he => h r (List.mem_cons_of_mem _ hr) r' (List.mem_cons_of_mem _ hr') he⟩
  · rintro ⟨h1, h2⟩ r hr r' hr' he
    rcases List.mem_cons.1 hr with h | h <;> rcases List.mem_cons.1 hr' with h' | h'
    · rw [h, h']
    · rw [h] at he ⊢
      exact h1 r' h' he
    · rw [h'] at he ⊢
      exact (h1 r h he.symm).symm
    · exact h2 r h r' h' he

theorem pr_false (r0 r : List Bool × Bool) :
    ¬ (pr r0.1 r0.2 r = true) ↔ (r0.1 = r.1 → r0.2 = r.2) := by
  unfold pr
  rw [Bool.and_eq_true, eqF_iff, bne_iff_ne]
  constructor
  · intro h he
    by_contra hne
    exact h ⟨he, fun h2 => hne h2.symm⟩
  · rintro h ⟨he, hne⟩
    exact hne (h he).symm

theorem badF_false_iff : ∀ rs : List (List Bool × Bool), badF rs = false ↔ ConsistentRaw rs
  | [] => by
    constructor
    · intro _
      unfold ConsistentRaw
      intro r hr
      simp at hr
    · intro _
      rfl
  | r0 :: rs => by
    rw [consistent_cons, ← badF_false_iff rs]
    show (rs.any (pr r0.1 r0.2) || badF rs) = false ↔ _
    rw [Bool.or_eq_false_iff, List.any_eq_false]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun r hr => (pr_false r0 r).1 (h1 r hr), h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun r hr => (pr_false r0 r).2 (h1 r hr), h2⟩

/-- The output is `true` exactly when the records are consistent. -/
theorem chk_spec (rs : List (List Bool × Bool)) : chkF rs = true ↔ ConsistentRaw rs := by
  rw [← badF_false_iff]
  unfold chkF
  cases badF rs <;> decide

/-! #### Lengths -/

theorem encName_len : ∀ ds : List Bool, (encName ds).length = 2 * ds.length + 1
  | [] => rfl
  | d :: ds => by
    show (encName ds).length + 1 + 1 = 2 * (ds.length + 1) + 1
    have := encName_len ds
    omega

theorem encRaw_cons_len (r : List Bool × Bool) (rs : List (List Bool × Bool)) :
    (encRaw (r :: rs)).length = 2 * r.1.length + 2 + (encRaw rs).length := by
  show (encName r.1 ++ r.2 :: encRaw rs).length = _
  rw [List.length_append, List.length_cons, encName_len]
  omega

theorem two_len_le : ∀ rs : List (List Bool × Bool), 2 * rs.length ≤ (encRaw rs).length
  | [] => by simp [encRaw]
  | r :: rs => by
    have := two_len_le rs
    rw [encRaw_cons_len, List.length_cons]
    omega

/-! #### The machine -/

/-- Stacks: input, current name, scratch, passed records, output. -/
inductive SK
  | I | C | D | T | R
  deriving DecidableEq

instance : Fintype SK :=
  Fintype.ofList [SK.I, SK.C, SK.D, SK.T, SK.R] (fun x => by cases x <;> simp)

/-- Labels. -/
inductive Lbl
  | A | AD | AV | MV | L1 | L2 | L3 | L4 | L5 | L7 | SC | SR | SR2 | SRv | ES | CL | OUT
  deriving DecidableEq

instance : Fintype Lbl :=
  Fintype.ofList [Lbl.A, Lbl.AD, Lbl.AV, Lbl.MV, Lbl.L1, Lbl.L2, Lbl.L3, Lbl.L4, Lbl.L5, Lbl.L7,
    Lbl.SC, Lbl.SR, Lbl.SR2, Lbl.SRv, Lbl.ES, Lbl.CL, Lbl.OUT] (fun x => by cases x <;> simp)

/-- All stacks hold bits. -/
abbrev ΓL : SK → Type := fun _ => Bool

/-- Internal state: the last bit popped, a saved bit, the value `b0` of the current record, the
equality flag and the flag `bad`. -/
abbrev Var := Option Bool × Bool × Bool × Bool × Bool

/-- The initial internal state. -/
def initV : Var := (none, false, false, true, false)

/-- Move all of stack `s` onto stack `t`. -/
def mv (s t : SK) (self next : Lbl) : TM2.Stmt ΓL Lbl Var :=
  .pop s (fun v o => (o, v.2)) <|
    .branch (fun v => v.1.isSome)
      (.push t (fun v => v.1.getD false) <| .goto (fun _ => self))
      (.goto (fun _ => next))

/-- Empty stack `s`. -/
def clr (s : SK) (self next : Lbl) : TM2.Stmt ΓL Lbl Var :=
  .pop s (fun v o => (o, v.2)) <|
    .branch (fun v => v.1.isSome) (.goto (fun _ => self)) (.goto (fun _ => next))

/-- The program. -/
def program : Lbl → TM2.Stmt ΓL Lbl Var
  | .A => .pop SK.I (fun v o => (o, v.2)) <|
      .branch (fun v => v.1.isSome)
        (.push SK.D (fun v => v.1.getD false) <|
          .goto (fun v => bif v.1.getD false then .AD else .AV))
        (.goto (fun _ => .OUT))
  | .AD => .pop SK.I (fun v o => (o, v.2)) <| .push SK.D (fun v => v.1.getD false) <|
      .goto (fun _ => .A)
  | .AV => .pop SK.I (fun v o => (o, v.2.1, o.getD false, v.2.2.2)) <| .goto (fun _ => .MV)
  | .MV => .pop SK.D (fun v o => (o, v.2.1, v.2.2.1, true, v.2.2.2.2)) <|
      .branch (fun v => v.1.isSome)
        (.push SK.C (fun v => v.1.getD false) <| .goto (fun _ => .MV))
        (.goto (fun _ => .L1))
  | .L1 => .pop SK.I (fun v o => (o, o.getD false, v.2.2)) <|
      .branch (fun v => v.1.isSome)
        (.push SK.T (fun v => v.1.getD false) <| .goto (fun _ => .L2))
        (.goto (fun _ => .ES))
  | .L2 => .pop SK.C (fun v o => (o, v.2)) <| .push SK.D (fun v => v.1.getD false) <|
      .goto (fun v => bif v.1.getD false then (bif v.2.1 then .L3 else .L7)
        else (bif v.2.1 then .SR else .L5))
  | .L3 => .pop SK.I (fun v o => (o, o.getD false, v.2.2)) <|
      .push SK.T (fun v => v.1.getD false) <| .goto (fun _ => .L4)
  | .L4 => .pop SK.C (fun v o => (o, v.2.1, v.2.2.1, v.2.2.2.1 && (o.getD false == v.2.1),
        v.2.2.2.2)) <|
      .push SK.D (fun v => v.1.getD false) <| .goto (fun _ => .L1)
  | .L5 => .pop SK.I (fun v o => (o, v.2.1, v.2.2.1, v.2.2.2.1,
        v.2.2.2.2 || (v.2.2.2.1 && (o.getD false != v.2.2.1)))) <|
      .push SK.T (fun v => v.1.getD false) <| .goto (fun _ => .MV)
  | .L7 => .pop SK.I (fun v o => (o, v.2)) <| .push SK.T (fun v => v.1.getD false) <|
      .goto (fun _ => .SC)
  | .SC => mv SK.C SK.D .SC .MV
  | .SR => .pop SK.I (fun v o => (o, v.2)) <| .push SK.T (fun v => v.1.getD false) <|
      .goto (fun _ => .SR2)
  | .SR2 => .pop SK.I (fun v o => (o, v.2)) <| .push SK.T (fun v => v.1.getD false) <|
      .goto (fun v => bif v.1.getD false then .SR else .SRv)
  | .SRv => .pop SK.I (fun v o => (o, v.2)) <| .push SK.T (fun v => v.1.getD false) <|
      .goto (fun _ => .MV)
  | .ES => mv SK.T SK.I .ES .CL
  | .CL => clr SK.C .CL .A
  | .OUT => .push SK.R (fun v => !v.2.2.2.2) <| .load (fun _ => initV) .halt

/-- The machine. -/
abbrev machine : FinTM2 where
  K := SK
  k₀ := SK.I
  k₁ := SK.R
  Γ := ΓL
  Λ := Lbl
  main := Lbl.A
  σ := Var
  initialState := initV
  Γk₀Fin := (inferInstance : Fintype Bool)
  m := program

/-- Configurations. -/
abbrev CfgL : Type := TM2.Cfg ΓL Lbl Var

/-- One step. -/
abbrev advance : Option CfgL → Option CfgL := fun s => s.bind machine.step

/-- The stacks from five lists. -/
def stk (I C D T R : List Bool) : ∀ k, List (ΓL k)
  | .I => I | .C => C | .D => D | .T => T | .R => R

/-- A configuration. -/
def cfg (l : Option Lbl) (v : Var) (I C D T R : List Bool) : CfgL :=
  ⟨l, v, stk I C D T R⟩

theorem cfg_eq {l : Option Lbl} {v : Var} {t : ∀ k, List (ΓL k)} {I C D T R : List Bool}
    (h : t = stk I C D T R) : (⟨l, v, t⟩ : CfgL) = cfg l v I C D T R := by
  subst h
  rfl

theorem iter_step {α : Type*} {f : α → α} {x y z : α} {n : ℕ} (h₁ : f x = y) (h₂ : f^[n] y = z) :
    f^[n + 1] x = z := by
  rw [Function.iterate_succ_apply, h₁, h₂]

/-! #### Single steps -/

theorem A_true (I C D T R : List Bool) (v : Var) :
    advance (some (cfg (some .A) v (true :: I) C D T R)) =
      some (cfg (some .AD) (some true, v.2) I C (true :: D) T R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem A_false (I C D T R : List Bool) (v : Var) :
    advance (some (cfg (some .A) v (false :: I) C D T R)) =
      some (cfg (some .AV) (some false, v.2) I C (false :: D) T R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem A_nil (C D T R : List Bool) (v : Var) :
    advance (some (cfg (some .A) v [] C D T R)) =
      some (cfg (some .OUT) (none, v.2) [] C D T R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem AD_cons (I C D T R : List Bool) (v : Var) (b : Bool) :
    advance (some (cfg (some .AD) v (b :: I) C D T R)) =
      some (cfg (some .A) (some b, v.2) I C (b :: D) T R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem AV_cons (I C D T R : List Bool) (v : Var) (b : Bool) :
    advance (some (cfg (some .AV) v (b :: I) C D T R)) =
      some (cfg (some .MV) (some b, v.2.1, b, v.2.2.2) I C D T R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem MV_cons (I C D T R : List Bool) (v : Var) (b : Bool) :
    advance (some (cfg (some .MV) v I C (b :: D) T R)) =
      some (cfg (some .MV) (some b, v.2.1, v.2.2.1, true, v.2.2.2.2) I (b :: C) D T R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem MV_nil (I C T R : List Bool) (v : Var) :
    advance (some (cfg (some .MV) v I C [] T R)) =
      some (cfg (some .L1) (none, v.2.1, v.2.2.1, true, v.2.2.2.2) I C [] T R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem L1_cons (I C D T R : List Bool) (v : Var) (b : Bool) :
    advance (some (cfg (some .L1) v (b :: I) C D T R)) =
      some (cfg (some .L2) (some b, b, v.2.2) I C D (b :: T) R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem L1_nil (C D T R : List Bool) (v : Var) :
    advance (some (cfg (some .L1) v [] C D T R)) =
      some (cfg (some .ES) (none, false, v.2.2) [] C D T R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem L2_tt (I C D T R : List Bool) (o : Option Bool) (w : Bool × Bool × Bool) :
    advance (some (cfg (some .L2) (o, true, w) I (true :: C) D T R)) =
      some (cfg (some .L3) (some true, true, w) I C (true :: D) T R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem L2_tf (I C D T R : List Bool) (o : Option Bool) (w : Bool × Bool × Bool) :
    advance (some (cfg (some .L2) (o, false, w) I (true :: C) D T R)) =
      some (cfg (some .L7) (some true, false, w) I C (true :: D) T R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem L2_ft (I C D T R : List Bool) (o : Option Bool) (w : Bool × Bool × Bool) :
    advance (some (cfg (some .L2) (o, true, w) I (false :: C) D T R)) =
      some (cfg (some .SR) (some false, true, w) I C (false :: D) T R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem L2_ff (I C D T R : List Bool) (o : Option Bool) (w : Bool × Bool × Bool) :
    advance (some (cfg (some .L2) (o, false, w) I (false :: C) D T R)) =
      some (cfg (some .L5) (some false, false, w) I C (false :: D) T R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem L3_cons (I C D T R : List Bool) (v : Var) (b : Bool) :
    advance (some (cfg (some .L3) v (b :: I) C D T R)) =
      some (cfg (some .L4) (some b, b, v.2.2) I C D (b :: T) R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem L4_cons (I C D T R : List Bool) (v : Var) (b : Bool) :
    advance (some (cfg (some .L4) v I (b :: C) D T R)) =
      some (cfg (some .L1) (some b, v.2.1, v.2.2.1, v.2.2.2.1 && (b == v.2.1), v.2.2.2.2)
        I C (b :: D) T R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem L5_cons (I C D T R : List Bool) (v : Var) (b : Bool) :
    advance (some (cfg (some .L5) v (b :: I) C D T R)) =
      some (cfg (some .MV) (some b, v.2.1, v.2.2.1, v.2.2.2.1,
        v.2.2.2.2 || (v.2.2.2.1 && (b != v.2.2.1))) I C D (b :: T) R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem L7_cons (I C D T R : List Bool) (v : Var) (b : Bool) :
    advance (some (cfg (some .L7) v (b :: I) C D T R)) =
      some (cfg (some .SC) (some b, v.2) I C D (b :: T) R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem SC_cons (I C D T R : List Bool) (v : Var) (b : Bool) :
    advance (some (cfg (some .SC) v I (b :: C) D T R)) =
      some (cfg (some .SC) (some b, v.2) I C (b :: D) T R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem SC_nil (I D T R : List Bool) (v : Var) :
    advance (some (cfg (some .SC) v I [] D T R)) =
      some (cfg (some .MV) (none, v.2) I [] D T R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem SR_cons (I C D T R : List Bool) (v : Var) (b : Bool) :
    advance (some (cfg (some .SR) v (b :: I) C D T R)) =
      some (cfg (some .SR2) (some b, v.2) I C D (b :: T) R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem SR2_true (I C D T R : List Bool) (v : Var) :
    advance (some (cfg (some .SR2) v (true :: I) C D T R)) =
      some (cfg (some .SR) (some true, v.2) I C D (true :: T) R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem SR2_false (I C D T R : List Bool) (v : Var) :
    advance (some (cfg (some .SR2) v (false :: I) C D T R)) =
      some (cfg (some .SRv) (some false, v.2) I C D (false :: T) R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem SRv_cons (I C D T R : List Bool) (v : Var) (b : Bool) :
    advance (some (cfg (some .SRv) v (b :: I) C D T R)) =
      some (cfg (some .MV) (some b, v.2) I C D (b :: T) R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem ES_cons (I C D T R : List Bool) (v : Var) (b : Bool) :
    advance (some (cfg (some .ES) v I C D (b :: T) R)) =
      some (cfg (some .ES) (some b, v.2) (b :: I) C D T R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem ES_nil (I C D R : List Bool) (v : Var) :
    advance (some (cfg (some .ES) v I C D [] R)) =
      some (cfg (some .CL) (none, v.2) I C D [] R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem CL_cons (I C D T R : List Bool) (v : Var) (b : Bool) :
    advance (some (cfg (some .CL) v I (b :: C) D T R)) =
      some (cfg (some .CL) (some b, v.2) I C D T R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem CL_nil (I D T R : List Bool) (v : Var) :
    advance (some (cfg (some .CL) v I [] D T R)) =
      some (cfg (some .A) (none, v.2) I [] D T R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem OUT_step (I C D T R : List Bool) (v : Var) :
    advance (some (cfg (some .OUT) v I C D T R)) =
      some (cfg none initV I C D T ((!v.2.2.2.2) :: R)) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl

/-! #### Moving and clearing stacks -/

theorem MV_run (I T R : List Bool) : ∀ (D C : List Bool) (v : Var),
    advance^[D.length + 1] (some (cfg (some .MV) v I C D T R)) =
      some (cfg (some .L1) (none, v.2.1, v.2.2.1, true, v.2.2.2.2) I (D.reverse ++ C) [] T R)
  | [], C, v => iter_step (MV_nil I C T R v) rfl
  | b :: D, C, v => by
    rw [List.reverse_cons, List.append_assoc]
    exact iter_step (MV_cons I C D T R v b)
      (MV_run I T R D (b :: C) (some b, v.2.1, v.2.2.1, true, v.2.2.2.2))

theorem SC_run (I T R : List Bool) : ∀ (C D : List Bool) (v : Var),
    advance^[C.length + 1] (some (cfg (some .SC) v I C D T R)) =
      some (cfg (some .MV) (none, v.2) I [] (C.reverse ++ D) T R)
  | [], D, v => iter_step (SC_nil I D T R v) rfl
  | b :: C, D, v => by
    rw [List.reverse_cons, List.append_assoc]
    exact iter_step (SC_cons I C D T R v b) (SC_run I T R C (b :: D) (some b, v.2))

theorem ES_run (C D R : List Bool) : ∀ (T I : List Bool) (v : Var),
    advance^[T.length + 1] (some (cfg (some .ES) v I C D T R)) =
      some (cfg (some .CL) (none, v.2) (T.reverse ++ I) C D [] R)
  | [], I, v => iter_step (ES_nil I C D R v) rfl
  | b :: T, I, v => by
    rw [List.reverse_cons, List.append_assoc]
    exact iter_step (ES_cons I C D T R v b) (ES_run C D R T (b :: I) (some b, v.2))

theorem CL_run (I D T R : List Bool) : ∀ (C : List Bool) (v : Var),
    advance^[C.length + 1] (some (cfg (some .CL) v I C D T R)) =
      some (cfg (some .A) (none, v.2) I [] D T R)
  | [], v => iter_step (CL_nil I D T R v) rfl
  | b :: C, v => iter_step (CL_cons I C D T R v b) (CL_run I D T R C (some b, v.2))

/-! #### Reading a record -/

theorem read_run (b : Bool) (rest C T R : List Bool) : ∀ (ds D : List Bool) (v : Var),
    ∃ n, n ≤ 2 * ds.length + 2 ∧
      advance^[n] (some (cfg (some .A) v (encName ds ++ b :: rest) C D T R)) =
        some (cfg (some .MV) (some b, v.2.1, b, v.2.2.2) rest C ((encName ds).reverse ++ D) T R)
  | [], D, v => ⟨0 + 1 + 1, by simp, iter_step (A_false (b :: rest) C D T R v)
      (iter_step (AV_cons rest C (false :: D) T R (some false, v.2) b) rfl)⟩
  | d :: ds, D, v => by
    obtain ⟨n, hn, h⟩ := read_run b rest C T R ds (d :: true :: D) (some d, v.2)
    rw [show (encName (d :: ds)).reverse ++ D = (encName ds).reverse ++ d :: true :: D by
      simp [encName, List.reverse_cons, List.append_assoc]]
    exact ⟨n + 1 + 1, by simp only [List.length_cons]; all_goals omega,
      iter_step (A_true (d :: (encName ds ++ b :: rest)) C D T R v)
        (iter_step (AD_cons (encName ds ++ b :: rest) C (true :: D) T R (some true, v.2) d) h)⟩

/-! #### Comparing two names -/

theorem skip_run (b : Bool) (rest C D R : List Bool) : ∀ (c : List Bool) (d : Bool)
    (T : List Bool) (v : Var),
    ∃ n, n ≤ 2 * c.length + 3 ∧
      advance^[n] (some (cfg (some .SR) v (d :: (encName c ++ b :: rest)) C D T R)) =
        some (cfg (some .MV) (some b, v.2) rest C D ((d :: (encName c ++ [b])).reverse ++ T) R)
  | [], d, T, v => ⟨0 + 1 + 1 + 1, by simp, iter_step (SR_cons (false :: b :: rest) C D T R v d)
      (iter_step (SR2_false (b :: rest) C D (d :: T) R (some d, v.2))
        (iter_step (SRv_cons rest C D (false :: d :: T) R (some false, v.2) b) rfl))⟩
  | d' :: c, d, T, v => by
    obtain ⟨n, hn, h⟩ := skip_run b rest C D R c d' (true :: d :: T) (some true, v.2)
    rw [show (d :: (encName (d' :: c) ++ [b])).reverse ++ T =
        (d' :: (encName c ++ [b])).reverse ++ true :: d :: T by
      simp [encName, List.reverse_cons, List.append_assoc]]
    exact ⟨n + 1 + 1, by simp only [List.length_cons]; all_goals omega,
      iter_step (SR_cons (true :: d' :: (encName c ++ b :: rest)) C D T R v d)
        (iter_step (SR2_true (d' :: (encName c ++ b :: rest)) C D (d :: T) R (some d, v.2)) h)⟩

theorem fl_cc (bad e x q y : Bool) :
    (bad || ((e && (x && q)) && y)) = (bad || (((e && x) && q) && y)) := by
  cases bad <;> cases e <;> cases x <;> cases q <;> cases y <;> rfl

theorem fl_scan (bad x y z : Bool) :
    (bad || ((x && y) || z)) = ((bad || ((true && x) && y)) || z) := by
  cases bad <;> cases x <;> cases y <;> cases z <;> rfl

/-- Comparison of the name in `C` with the name of the next record of the input. -/
theorem cmp_run (b0 b : Bool) (rest R : List Bool) : ∀ (a c D T : List Bool) (o : Option Bool)
    (s e bad : Bool),
    ∃ n, n ≤ 2 * a.length + 2 * c.length + 5 ∧ ∃ (o' : Option Bool) (s' e' : Bool),
      advance^[n] (some (cfg (some .L1) (o, s, b0, e, bad) (encName c ++ b :: rest) (encName a)
        D T R)) =
        some (cfg (some .MV) (o', s', b0, e', bad || ((e && eqF a c) && (b != b0))) rest []
          ((encName a).reverse ++ D) ((encName c ++ [b]).reverse ++ T) R)
  | [], [], D, T, o, s, e, bad => by
    rw [show (bad || ((e && eqF [] []) && (b != b0))) = (bad || (e && (b != b0))) by
      cases bad <;> cases e <;> rfl]
    exact ⟨0 + 1 + 1 + 1, by simp, _, _, _,
      iter_step (L1_cons (b :: rest) [false] D T R (o, s, b0, e, bad) false)
        (iter_step (L2_ff (b :: rest) [] D (false :: T) R (some false) (b0, e, bad))
          (iter_step (L5_cons rest [] (false :: D) (false :: T) R (some false, false, b0, e, bad) b)
            rfl))⟩
  | d0 :: a, d :: c, D, T, o, s, e, bad => by
    obtain ⟨n, hn, o', s', e', h⟩ :=
      cmp_run b0 b rest R a c (d0 :: true :: D) (d :: true :: T) (some d0) d (e && (d0 == d)) bad
    rw [show (bad || ((e && eqF (d0 :: a) (d :: c)) && (b != b0))) =
        (bad || (((e && (d0 == d)) && eqF a c) && (b != b0))) from
      fl_cc bad e (d0 == d) (eqF a c) (b != b0)]
    rw [show (encName (d0 :: a)).reverse ++ D = (encName a).reverse ++ d0 :: true :: D by
      simp [encName, List.reverse_cons, List.append_assoc]]
    rw [show (encName (d :: c) ++ [b]).reverse ++ T = (encName c ++ [b]).reverse ++ d :: true :: T by
      simp [encName, List.reverse_cons, List.append_assoc]]
    exact ⟨n + 1 + 1 + 1 + 1, by simp only [List.length_cons]; all_goals omega, o', s', e',
      iter_step (L1_cons (d :: (encName c ++ b :: rest)) (encName (d0 :: a)) D T R
          (o, s, b0, e, bad) true)
        (iter_step (L2_tt (d :: (encName c ++ b :: rest)) (d0 :: encName a) D (true :: T) R
            (some true) (b0, e, bad))
          (iter_step (L3_cons (encName c ++ b :: rest) (d0 :: encName a) (true :: D) (true :: T) R
              (some true, true, b0, e, bad) d)
            (iter_step (L4_cons (encName c ++ b :: rest) (encName a) (true :: D) (d :: true :: T) R
              (some d, d, b0, e, bad) d0) h)))⟩
  | d0 :: a, [], D, T, o, s, e, bad => by
    rw [show (bad || ((e && eqF (d0 :: a) []) && (b != b0))) = bad by
      cases bad <;> cases e <;> rfl]
    rw [show (encName (d0 :: a)).reverse ++ D = (d0 :: encName a).reverse ++ true :: D by
      simp [encName, List.reverse_cons, List.append_assoc]]
    refine ⟨_, ?_, _, _, _,
      iter_step (L1_cons (b :: rest) (encName (d0 :: a)) D T R (o, s, b0, e, bad) false)
        (iter_step (L2_tf (b :: rest) (d0 :: encName a) D (false :: T) R (some false) (b0, e, bad))
          (iter_step (L7_cons rest (d0 :: encName a) (true :: D) (false :: T) R
              (some true, false, b0, e, bad) b)
            (SC_run rest (b :: false :: T) R (d0 :: encName a) (true :: D)
              (some b, false, b0, e, bad))))⟩
    simp only [List.length_cons, List.length_nil, encName_len]
    all_goals omega
  | [], d :: c, D, T, o, s, e, bad => by
    obtain ⟨n, hn, h⟩ := skip_run b rest [] (false :: D) R c d (true :: T) (some false, true, b0, e, bad)
    rw [show (bad || ((e && eqF [] (d :: c)) && (b != b0))) = bad by
      cases bad <;> cases e <;> rfl]
    rw [show (encName (d :: c) ++ [b]).reverse ++ T = (d :: (encName c ++ [b])).reverse ++ true :: T by
      simp [encName, List.reverse_cons, List.append_assoc]]
    exact ⟨n + 1 + 1, by simp only [List.length_cons, List.length_nil]; all_goals omega, _, _, _,
      iter_step (L1_cons (d :: (encName c ++ b :: rest)) [false] D T R (o, s, b0, e, bad) true)
        (iter_step (L2_ft (d :: (encName c ++ b :: rest)) [] D (true :: T) R (some true)
          (b0, e, bad)) h)⟩

/-! #### Scanning the later records and the outer loop -/

/-- Comparison of the record `(ds0, b0)` with all later records. -/
theorem scan_run (ds0 : List Bool) (b0 : Bool) (R : List Bool) :
    ∀ (rs : List (List Bool × Bool)) (T : List Bool) (o : Option Bool) (s bad : Bool),
    ∃ n, n ≤ (4 * ds0.length + 6) * rs.length + (encRaw rs).length + 1 ∧
      ∃ (o' : Option Bool) (s' e' : Bool),
        advance^[n] (some (cfg (some .L1) (o, s, b0, true, bad) (encRaw rs) (encName ds0) [] T R)) =
          some (cfg (some .ES) (o', s', b0, e', bad || rs.any (pr ds0 b0)) [] (encName ds0) []
            ((encRaw rs).reverse ++ T) R)
  | [], T, o, s, bad => by
    rw [show (bad || List.any [] (pr ds0 b0)) = bad by cases bad <;> rfl]
    exact ⟨0 + 1, by simp [encRaw], _, _, _, iter_step (L1_nil (encName ds0) [] T R (o, s, b0, true, bad))
      rfl⟩
  | r :: rs, T, o, s, bad => by
    obtain ⟨n1, hn1, o1, s1, e1, h1⟩ := cmp_run b0 r.2 (encRaw rs) R ds0 r.1 [] T o s true bad
    simp only [List.append_nil] at h1
    have h2 := MV_run (encRaw rs) ((encName r.1 ++ [r.2]).reverse ++ T) R (encName ds0).reverse []
      (o1, s1, b0, e1, bad || ((true && eqF ds0 r.1) && (r.2 != b0)))
    simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at h2
    obtain ⟨n3, hn3, o3, s3, e3, h3⟩ := scan_run ds0 b0 R rs ((encName r.1 ++ [r.2]).reverse ++ T)
      none s1 (bad || ((true && eqF ds0 r.1) && (r.2 != b0)))
    rw [show (bad || (r :: rs).any (pr ds0 b0)) =
        ((bad || ((true && eqF ds0 r.1) && (r.2 != b0))) || rs.any (pr ds0 b0)) from
      fl_scan bad (eqF ds0 r.1) (r.2 != b0) (rs.any (pr ds0 b0))]
    rw [show (encRaw (r :: rs)).reverse ++ T =
        (encRaw rs).reverse ++ ((encName r.1 ++ [r.2]).reverse ++ T) by
      simp [encRaw, List.reverse_append, List.append_assoc]]
    refine ⟨_, ?_, o3, s3, e3, iter_trans (iter_trans h1 h2) h3⟩
    simp only [List.length_cons, encName_len, encRaw_cons_len]
    all_goals nlinarith [hn1, hn3]

/-- The outer loop over all records. -/
theorem outer_run : ∀ (rs : List (List Bool × Bool)) (o : Option Bool) (s b0 e bad : Bool),
    ∃ n, n ≤ 2 * (encRaw rs).length ^ 2 + 3 * (encRaw rs).length + 2 ∧
      advance^[n] (some (cfg (some .A) (o, s, b0, e, bad) (encRaw rs) [] [] [] [])) =
        some (cfg none initV [] [] [] [] [!(bad || badF rs)])
  | [], o, s, b0, e, bad => by
    rw [show (bad || badF []) = bad by cases bad <;> rfl]
    exact ⟨0 + 1 + 1, by simp [encRaw], iter_step (A_nil [] [] [] [] (o, s, b0, e, bad))
      (iter_step (OUT_step [] [] [] [] [] (none, s, b0, e, bad)) rfl)⟩
  | r :: rs, o, s, b0, e, bad => by
    obtain ⟨n1, hn1, h1⟩ := read_run r.2 (encRaw rs) [] [] [] r.1 [] (o, s, b0, e, bad)
    simp only [List.append_nil] at h1
    have h2 := MV_run (encRaw rs) [] [] (encName r.1).reverse [] (some r.2, s, r.2, e, bad)
    simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at h2
    obtain ⟨n3, hn3, o3, s3, e3, h3⟩ := scan_run r.1 r.2 [] rs [] none s bad
    simp only [List.append_nil] at h3
    have h4 := ES_run (encName r.1) [] [] (encRaw rs).reverse []
      (o3, s3, r.2, e3, bad || rs.any (pr r.1 r.2))
    simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at h4
    have h5 := CL_run (encRaw rs) [] [] [] (encName r.1)
      (none, s3, r.2, e3, bad || rs.any (pr r.1 r.2))
    obtain ⟨n6, hn6, h6⟩ := outer_run rs none s3 r.2 e3 (bad || rs.any (pr r.1 r.2))
    rw [show (bad || badF (r :: rs)) = ((bad || rs.any (pr r.1 r.2)) || badF rs) by
      cases bad <;> rfl]
    refine ⟨_, ?_, iter_trans (iter_trans (iter_trans (iter_trans (iter_trans h1 h2) h3) h4) h5) h6⟩
    have hk := two_len_le rs
    have hp : r.1.length * (2 * rs.length) ≤ r.1.length * (encRaw rs).length :=
      Nat.mul_le_mul_left _ hk
    have hq : 0 ≤ r.1.length * (encRaw rs).length := Nat.zero_le _
    have hq2 : 0 ≤ r.1.length * r.1.length := Nat.zero_le _
    simp only [encName_len, encRaw_cons_len]
    all_goals nlinarith [hn1, hn3, hn6, hk, hp, hq, hq2]

/-- The run of the machine on `encRaw rs`, with a step count bounded by `2n² + 3n + 2`. -/
theorem run_all (rs : List (List Bool × Bool)) :
    ∃ N : ℕ, N ≤ 2 * (encRaw rs).length ^ 2 + 3 * (encRaw rs).length + 2 ∧
      advance^[N] (some (cfg (some .A) initV (encRaw rs) [] [] [] [])) =
        some (cfg none initV [] [] [] [] [chkF rs]) :=
  outer_run rs none false false true false

/-- The machine computes `chkF` in polynomial time. -/
theorem computable : Nonempty (TM2ComputableInPolyTime encRaw boolEncoding chkF) := by
  refine ⟨{ tm := machine, inputAlphabet := Equiv.refl Bool, outputAlphabet := Equiv.refl Bool,
            time := 2 * Polynomial.X ^ 2 + 3 * Polynomial.X + 2, outputsFun := ?_ }⟩
  intro rs
  have e := run_all rs
  have hi : initList machine (encRaw rs) = cfg (some .A) initV (encRaw rs) [] [] [] [] := by
    apply cfg_eq; funext k; cases k <;> rfl
  have ho : haltList machine [chkF rs] = cfg none initV [] [] [] [] [chkF rs] := by
    apply cfg_eq; funext k; cases k <;> rfl
  refine ⟨⟨e.choose, ?_⟩, ?_⟩
  · change advance^[_] (some (initList machine ((encRaw rs).map id))) =
      some (haltList machine ([chkF rs].map id))
    rw [List.map_id, List.map_id, hi, ho]
    exact e.choose_spec.2
  · refine le_trans e.choose_spec.1 (le_of_eq ?_)
    simp

end PNPMission.Link.Checker

end

/-! ## Inlined from `Theorems/Lemmas/SatAssembly.lean` -/

section

/-
Proof of `PNPMission.sat_in_np` from the first stage (`SatStage1.lean`) and the consistency
checker (`Thm_PNPMission_consistency_checker.lean`).

The output of the first stage is always the encoding `encRaw` of a list of records with names
(`stage1_wf`, `gRaw`), so the first stage also computes `gRaw` (`retarget`). The verifier accepts
`pairBits x w` when the checker accepts `gRaw (pairBits x w)`. A record `(v, b)` is the record
`(bitsOf v, b)` with a name (`rawOf`, `recsBits_rawOf`).
* On `x = formulaBits φ`, the first stage writes the records `(v, b)` of the literal occurrences
  of `φ`, `b` being the next value of `w` (`mproc_formula`, `semF`), and checks that every clause
  has a literal `(v, s)` with `b xor s = true`.
* Completeness: for an assignment `σ` satisfying `φ`, the witness `w` lists `σ v` at every
  occurrence; the records `(v, σ v)` are consistent (`semF_sigma`, `consistent_map`).
* Soundness: consistent records define an assignment (`sigOf_spec`) that satisfies every clause
  (`semF_sound`); a rejected input gives the inconsistent records `badBits`.
-/
open PNP.Gadget PNP.Semantics
open PNPMission

namespace PNPMission.Link.SatProof

open PNPMission.Link.Sat (recsBits Consistent recsBits_append encName encRaw ConsistentRaw)
open PNPMission.Link.Dfa (St dfaStep dfaRun)
open PNPMission.Link.SatStage1 (cpLit mproc mproc_nil mproc_false mproc_true mproc_true_fst
  cpLit_len splitQ badBits stage1)
open PNPMission.Link.OccValue (split split_pairs)

/-! #### Reading literals and formulas -/

theorem natBits_eq (v : ℕ) : natBits v = Dfa.digitPairs (Nat.digits 2 v) ++ [false] := rfl

theorem cpLit_pairs (s : Bool) (t : List Bool) : ∀ ds : List ℕ,
    cpLit (Dfa.digitPairs ds ++ false :: s :: t) = (Dfa.digitPairs ds ++ [false], s, t)
  | [] => rfl
  | d :: ds => by
    rw [Dfa.digitPairs_cons]
    show (true :: decide (d = 1) :: (cpLit (Dfa.digitPairs ds ++ false :: s :: t)).1,
        (cpLit (Dfa.digitPairs ds ++ false :: s :: t)).2.1,
        (cpLit (Dfa.digitPairs ds ++ false :: s :: t)).2.2) =
      ((true :: decide (d = 1) :: Dfa.digitPairs ds) ++ [false], s, t)
    simp only [cpLit_pairs s t ds, List.cons_append]

theorem cpLit_natBits (v : ℕ) (s : Bool) (t : List Bool) :
    cpLit (natBits v ++ s :: t) = (natBits v, s, t) := by
  rw [natBits_eq, List.append_assoc]
  exact cpLit_pairs s t _

theorem mproc_lit (l : ℕ × Bool) (T L : List Bool) (c k : Bool) :
    mproc (litBits l ++ T) L c k =
      (natBits l.1 ++ L.head?.getD false ::
          (mproc T L.tail (c || (L.head?.getD false ^^ l.2)) k).1,
        (mproc T L.tail (c || (L.head?.getD false ^^ l.2)) k).2) := by
  simp only [Dfa.litBits_append, mproc_true, cpLit_natBits]

/-- The records of a clause, the remaining values and the clause flag. -/
def semC : List (ℕ × Bool) → List Bool → Bool → List (ℕ × Bool) × List Bool × Bool
  | [], L, c => ([], L, c)
  | l :: ls, L, c =>
    ((l.1, L.head?.getD false) :: (semC ls L.tail (c || (L.head?.getD false ^^ l.2))).1,
      (semC ls L.tail (c || (L.head?.getD false ^^ l.2))).2.1,
      (semC ls L.tail (c || (L.head?.getD false ^^ l.2))).2.2)

/-- The records of a formula and the all-clauses flag. -/
def semF : List (List (ℕ × Bool)) → List Bool → Bool → List (ℕ × Bool) × Bool
  | [], _, k => ([], k)
  | cl :: φ, L, k =>
    ((semC cl L false).1 ++ (semF φ (semC cl L false).2.1 (k && (semC cl L false).2.2)).1,
      (semF φ (semC cl L false).2.1 (k && (semC cl L false).2.2)).2)

theorem mproc_clause : ∀ (cl : List (ℕ × Bool)) (T L : List Bool) (c k : Bool),
    mproc (cl.flatMap litBits ++ false :: T) L c k =
      (recsBits (semC cl L c).1 ++ (mproc T (semC cl L c).2.1 false (k && (semC cl L c).2.2)).1,
        (mproc T (semC cl L c).2.1 false (k && (semC cl L c).2.2)).2)
  | [], T, L, c, k => by
    show mproc (false :: T) L c k = _
    rw [mproc_false]
    simp only [semC, recsBits, List.nil_append, Prod.mk.eta]
  | l :: ls, T, L, c, k => by
    rw [List.flatMap_cons, List.append_assoc, mproc_lit,
      mproc_clause ls T L.tail (c || (L.head?.getD false ^^ l.2)) k]
    refine Prod.ext ?_ ?_ <;> simp only [semC, recsBits, List.append_assoc, List.cons_append]

theorem mproc_formula : ∀ (φ : List (List (ℕ × Bool))) (L : List Bool) (k : Bool),
    mproc (formulaBits φ) L false k = (recsBits (semF φ L k).1, (semF φ L k).2)
  | [], L, k => by
    show mproc [] L false k = _
    simp only [mproc_nil, semF, recsBits]
  | cl :: φ, L, k => by
    rw [Dfa.formulaBits_cons, Dfa.clauseBits_append, mproc_clause, mproc_formula φ]
    refine Prod.ext ?_ ?_ <;> simp only [semF, recsBits_append]

/-! #### Completeness -/

theorem semC_sigma (σ : ℕ → Bool) (L : List Bool) : ∀ (cl : List (ℕ × Bool)) (c : Bool),
    semC cl (cl.map (fun l => σ l.1) ++ L) c =
      (cl.map (fun l => (l.1, σ l.1)), L, c || cl.any (fun l => litVal σ l))
  | [], c => by
    simp only [semC, List.map_nil, List.nil_append, List.any_nil, Bool.or_false]
  | l :: ls, c => by
    have ih := semC_sigma σ L ls (c || (σ l.1 ^^ l.2))
    show ((l.1, σ l.1) :: (semC ls (ls.map (fun l => σ l.1) ++ L) (c || (σ l.1 ^^ l.2))).1,
        (semC ls (ls.map (fun l => σ l.1) ++ L) (c || (σ l.1 ^^ l.2))).2.1,
        (semC ls (ls.map (fun l => σ l.1) ++ L) (c || (σ l.1 ^^ l.2))).2.2) = _
    rw [ih]
    simp only [List.map_cons, List.any_cons, litVal, Bool.or_assoc]

theorem semF_sigma (σ : ℕ → Bool) : ∀ (φ : List (List (ℕ × Bool))) (L : List Bool) (k : Bool),
    semF φ ((φ.flatten).map (fun l => σ l.1) ++ L) k =
      ((φ.flatten).map (fun l => (l.1, σ l.1)),
        k && φ.all (fun cl => cl.any (fun l => litVal σ l)))
  | [], L, k => by
    simp only [semF, List.flatten_nil, List.map_nil, List.all_nil, Bool.and_true]
  | cl :: φ, L, k => by
    have e : ((cl :: φ).flatten).map (fun l => σ l.1) ++ L =
        cl.map (fun l => σ l.1) ++ ((φ.flatten).map (fun l => σ l.1) ++ L) := by
      simp only [List.flatten_cons, List.map_append, List.append_assoc]
    rw [e]
    simp only [semF, semC_sigma, semF_sigma σ φ, List.flatten_cons, List.map_append, List.all_cons,
      Bool.false_or, Bool.and_assoc]

theorem consistent_map (σ : ℕ → Bool) (φ : List (List (ℕ × Bool))) :
    Consistent ((φ.flatten).map (fun l => (l.1, σ l.1))) := by
  intro r hr r' hr' h
  obtain ⟨l, -, rfl⟩ := List.mem_map.1 hr
  obtain ⟨l', -, rfl⟩ := List.mem_map.1 hr'
  simp only at h ⊢
  rw [h]

theorem lits_len : ∀ cl : List (ℕ × Bool), cl.length ≤ (cl.flatMap litBits).length
  | [] => by simp
  | l :: ls => by
    have ih := lits_len ls
    have h1 : 1 ≤ (litBits l).length := by
      simp only [litBits, List.length_append, List.length_cons, List.length_nil]
      omega
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    omega

theorem flatten_len_le : ∀ φ : List (List (ℕ × Bool)), (φ.flatten).length ≤ (formulaBits φ).length
  | [] => by simp [formulaBits]
  | cl :: φ => by
    have ih := flatten_len_le φ
    have hc := lits_len cl
    rw [Dfa.formulaBits_cons, Dfa.clauseBits_append, List.flatten_cons]
    simp only [List.length_append, List.length_cons]
    omega

/-! #### Soundness -/

theorem semC_sound : ∀ (cl : List (ℕ × Bool)) (L : List Bool) (c : Bool),
    (semC cl L c).2.2 = true →
      c = true ∨ ∃ l ∈ cl, ∃ b, (l.1, b) ∈ (semC cl L c).1 ∧ (b ^^ l.2) = true
  | [], L, c, h => Or.inl h
  | l :: ls, L, c, h => by
    have h' : (semC ls L.tail (c || (L.head?.getD false ^^ l.2))).2.2 = true := h
    rcases semC_sound ls L.tail _ h' with hc | ⟨l', hl', b, hb, hv⟩
    · rw [Bool.or_eq_true] at hc
      rcases hc with hc | hv
      · exact Or.inl hc
      · exact Or.inr ⟨l, List.mem_cons_self, L.head?.getD false, List.mem_cons_self, hv⟩
    · exact Or.inr ⟨l', List.mem_cons_of_mem _ hl', b, List.mem_cons_of_mem _ hb, hv⟩

theorem semF_k : ∀ (φ : List (List (ℕ × Bool))) (L : List Bool) (k : Bool),
    (semF φ L k).2 = true → k = true
  | [], L, k, h => h
  | cl :: φ, L, k, h => by
    have h' : (semF φ (semC cl L false).2.1 (k && (semC cl L false).2.2)).2 = true := h
    have hk := semF_k φ _ _ h'
    rw [Bool.and_eq_true] at hk
    exact hk.1

theorem semF_sound : ∀ (φ : List (List (ℕ × Bool))) (L : List Bool) (k : Bool),
    (semF φ L k).2 = true →
      ∀ cl ∈ φ, ∃ l ∈ cl, ∃ b, (l.1, b) ∈ (semF φ L k).1 ∧ (b ^^ l.2) = true
  | [], L, k, _, cl, hcl => by simp at hcl
  | cl :: φ, L, k, h, cl', hcl' => by
    have h' : (semF φ (semC cl L false).2.1 (k && (semC cl L false).2.2)).2 = true := h
    have hk := semF_k φ _ _ h'
    rw [Bool.and_eq_true] at hk
    rcases List.mem_cons.mp hcl' with heq | hmem
    · rw [heq]
      rcases semC_sound cl L false hk.2 with hf | ⟨l, hl, b, hb, hv⟩
      · exact absurd hf Bool.false_ne_true
      · exact ⟨l, hl, b, List.mem_append_left _ hb, hv⟩
    · obtain ⟨l, hl, b, hb, hv⟩ := semF_sound φ _ _ h' cl' hmem
      exact ⟨l, hl, b, List.mem_append_right _ hb, hv⟩

/-- The assignment read from records: the value of the first record of each variable. -/
def sigOf (rs : List (ℕ × Bool)) (v : ℕ) : Bool :=
  ((rs.find? (fun r => decide (r.1 = v))).map Prod.snd).getD false

theorem sigOf_spec (rs : List (ℕ × Bool)) (hc : Consistent rs) :
    ∀ r ∈ rs, sigOf rs r.1 = r.2 := by
  intro r hr
  unfold sigOf
  cases hf : rs.find? (fun r' => decide (r'.1 = r.1)) with
  | none =>
    exfalso
    have := List.find?_eq_none.mp hf r hr
    simp at this
  | some r0 =>
    have hm := List.mem_of_find?_eq_some hf
    have hp := List.find?_some hf
    simp only [decide_eq_true_eq] at hp
    have := hc r0 hm r hr hp
    simpa using this

/-! #### The verifier -/

theorem split_pair (x w : List Bool) :
    (split (pairBits x w) []).1.reverse = x ∧ (split (pairBits x w) []).2 = w := by
  have e : pairBits x w = x.flatMap (fun b => [true, b]) ++ false :: w := by
    simp [pairBits]
  rw [e, split_pairs]
  simp

theorem dfa_split : ∀ (I acc : List Bool) (q : St),
    dfaRun q (split I acc).1.reverse = splitQ I (dfaRun q acc.reverse)
  | true :: b :: I, acc, q => by
    show dfaRun q (split I (b :: acc)).1.reverse = splitQ I (dfaStep (dfaRun q acc.reverse) b)
    rw [dfa_split I (b :: acc) q, List.reverse_cons, Dfa.dfaRun_append]
    rfl
  | [true], acc, q => by
    show dfaRun q (false :: acc).reverse = dfaStep (dfaRun q acc.reverse) false
    rw [List.reverse_cons, Dfa.dfaRun_append]
    rfl
  | false :: I, acc, q => rfl
  | [], acc, q => rfl

theorem stage1_pair (x w : List Bool) :
    stage1 (pairBits x w) =
      bif decide (dfaRun St.A x = St.A) && (mproc x w false true).2
      then (mproc x w false true).1 else badBits := by
  have h := dfa_split (pairBits x w) [] St.A
  have hq : splitQ (pairBits x w) St.A = dfaRun St.A x :=
    h.symm.trans (congrArg (dfaRun St.A) (split_pair x w).1)
  have h1 := (split_pair x w).1
  have h2 := (split_pair x w).2
  simp only [stage1, hq, h1, h2]

theorem badBits_eq : badBits = recsBits [(0, false), (0, true)] := by
  simp [badBits, recsBits, natBits]

theorem badBits_inconsistent : ¬ Consistent [(0, false), (0, true)] := by
  intro h
  have := h (0, false) (by simp) (0, true) (by simp) rfl
  simp at this

/-! #### Records with names -/

theorem cpLit_wf : ∀ X : List Bool, ∃ ds, (cpLit X).1 = encName ds
  | true :: d :: X => by
    obtain ⟨ds, h⟩ := cpLit_wf X
    exact ⟨d :: ds, by show true :: d :: (cpLit X).1 = true :: d :: encName ds; rw [h]⟩
  | [true] => ⟨[false], rfl⟩
  | false :: _ :: _ => ⟨[], rfl⟩
  | [false] => ⟨[], rfl⟩
  | [] => ⟨[], rfl⟩

theorem mproc_wf (n : ℕ) : ∀ (X L : List Bool) (c k : Bool), X.length ≤ n →
    ∃ rs, encRaw rs = (mproc X L c k).1 := by
  induction n with
  | zero =>
    intro X L c k hX
    rw [List.eq_nil_of_length_eq_zero (by omega : X.length = 0), mproc_nil]
    exact ⟨[], rfl⟩
  | succ n ih =>
    intro X L c k hX
    rcases X with _ | ⟨_ | _, X⟩
    · rw [mproc_nil]
      exact ⟨[], rfl⟩
    · rw [mproc_false]
      exact ih X L false (k && c) (by simp at hX; omega)
    · rw [mproc_true_fst]
      obtain ⟨ds, hds⟩ := cpLit_wf X
      obtain ⟨rs, hrs⟩ := ih (cpLit X).2.2 L.tail (c || (L.head?.getD false ^^ (cpLit X).2.1)) k
        (le_trans (cpLit_len X) (by simp at hX; omega))
      refine ⟨(ds, L.head?.getD false) :: rs, ?_⟩
      show encName ds ++ L.head?.getD false :: encRaw rs = _
      rw [hds, hrs]

theorem cond_wf (b : Bool) (x : List Bool) (hx : ∃ rs, encRaw rs = x) :
    ∃ rs, encRaw rs = (bif b then x else badBits) := by
  cases b
  · exact ⟨[([], false), ([], true)], rfl⟩
  · exact hx

/-- The output of the first stage encodes a list of records with names. -/
theorem stage1_wf (z : List Bool) : ∃ rs, encRaw rs = stage1 z :=
  cond_wf _ _ (mproc_wf _ (split z []).1.reverse (split z []).2 false true le_rfl)

/-- The records with names written by the first stage. -/
noncomputable def gRaw (z : List Bool) : List (List Bool × Bool) := (stage1_wf z).choose

theorem gRaw_spec (z : List Bool) : encRaw (gRaw z) = stage1 z := (stage1_wf z).choose_spec

/-- A machine computing `f` computes every `g` with `encRaw (g x) = f x`. -/
theorem retarget {g : List Bool → List (List Bool × Bool)} {f : List Bool → List Bool}
    (hfg : ∀ x, encRaw (g x) = f x)
    (m : Turing.TM2ComputableInPolyTime bitStringEncoding bitStringEncoding f) :
    Nonempty (Turing.TM2ComputableInPolyTime bitStringEncoding encRaw g) :=
  ⟨{ tm := m.tm, inputAlphabet := m.inputAlphabet, outputAlphabet := m.outputAlphabet,
     time := m.time,
     outputsFun := fun a => by
       rw [hfg a]
       exact m.outputsFun a }⟩

/-- The bits of a variable. -/
def bitsOf (v : ℕ) : List Bool := (Nat.digits 2 v).map (fun d => decide (d = 1))

/-- Records with variables as records with names. -/
def rawOf (rs : List (ℕ × Bool)) : List (List Bool × Bool) :=
  rs.map (fun r => (bitsOf r.1, r.2))

theorem pairs_encName : ∀ ds : List ℕ,
    Dfa.digitPairs ds ++ [false] = encName (ds.map (fun d => decide (d = 1)))
  | [] => rfl
  | d :: ds => by
    rw [Dfa.digitPairs_cons]
    show true :: decide (d = 1) :: (Dfa.digitPairs ds ++ [false]) =
      true :: decide (d = 1) :: encName (ds.map (fun d => decide (d = 1)))
    rw [pairs_encName ds]

theorem natBits_encName (v : ℕ) : natBits v = encName (bitsOf v) :=
  (natBits_eq v).trans (pairs_encName _)

theorem recsBits_rawOf : ∀ rs : List (ℕ × Bool), recsBits rs = encRaw (rawOf rs)
  | [] => rfl
  | r :: rs => by
    show natBits r.1 ++ r.2 :: recsBits rs = encName (bitsOf r.1) ++ r.2 :: encRaw (rawOf rs)
    rw [natBits_encName, recsBits_rawOf rs]

theorem encName_prefix : ∀ (ds ds' t t' : List Bool), encName ds ++ t = encName ds' ++ t' →
    ds = ds' ∧ t = t'
  | [], [], t, t', h => by
    have h' : false :: t = false :: t' := h
    exact ⟨rfl, (List.cons.inj h').2⟩
  | [], d' :: ds', t, t', h => by
    have h' : false :: t = true :: d' :: (encName ds' ++ t') := h
    exact absurd (List.cons.inj h').1 (by decide)
  | d :: ds, [], t, t', h => by
    have h' : true :: d :: (encName ds ++ t) = false :: t' := h
    exact absurd (List.cons.inj h').1 (by decide)
  | d :: ds, d' :: ds', t, t', h => by
    have h' : true :: d :: (encName ds ++ t) = true :: d' :: (encName ds' ++ t') := h
    obtain ⟨-, h2⟩ := List.cons.inj h'
    obtain ⟨hd, h3⟩ := List.cons.inj h2
    obtain ⟨hds, ht⟩ := encName_prefix ds ds' t t' h3
    exact ⟨by rw [hd, hds], ht⟩

theorem encName_ne (t : List Bool) (ds : List Bool) : encName ds ++ t ≠ [] := by
  cases ds <;> simp [encName]

theorem encRaw_inj : ∀ a b : List (List Bool × Bool), encRaw a = encRaw b → a = b
  | [], [], _ => rfl
  | [], r :: b, h => absurd h.symm (encName_ne (r.2 :: encRaw b) r.1)
  | r :: a, [], h => absurd h (encName_ne (r.2 :: encRaw a) r.1)
  | r :: a, r' :: b, h => by
    obtain ⟨h1, h2⟩ := encName_prefix r.1 r'.1 (r.2 :: encRaw a) (r'.2 :: encRaw b) h
    obtain ⟨h3, h4⟩ := List.cons.inj h2
    have hr : r = r' := Prod.ext h1 h3
    rw [hr, encRaw_inj a b h4]

theorem bitsOf_inj {v v' : ℕ} (h : bitsOf v = bitsOf v') : v = v' := by
  have h2 : natBits v ++ [] = natBits v' ++ [] := by
    rw [natBits_encName, natBits_encName, h]
  exact (Dfa.nat_prefix h2).1

theorem rawOf_consistent (rs : List (ℕ × Bool)) (h : Consistent rs) :
    ConsistentRaw (rawOf rs) := by
  intro x hx y hy he
  unfold rawOf at hx hy
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
  obtain ⟨r', hr', rfl⟩ := List.mem_map.1 hy
  exact h r hr r' hr' (bitsOf_inj he)

theorem consistent_of_rawOf (rs : List (ℕ × Bool)) (h : ConsistentRaw (rawOf rs)) :
    Consistent rs := by
  intro r hr r' hr' he
  have := h (bitsOf r.1, r.2) (List.mem_map_of_mem (f := fun r : ℕ × Bool => (bitsOf r.1, r.2)) hr)
    (bitsOf r'.1, r'.2) (List.mem_map_of_mem (f := fun r : ℕ × Bool => (bitsOf r.1, r.2)) hr')
    (show bitsOf r.1 = bitsOf r'.1 by rw [he])
  exact this

/-- The records written when the input is rejected. -/
def badRaw : List (List Bool × Bool) := [([], false), ([], true)]

theorem badRaw_inconsistent : ¬ ConsistentRaw badRaw := by
  intro h
  have := h ([], false) (by simp [badRaw]) ([], true) (by simp [badRaw]) rfl
  simp at this

/-- `SAT ∈ NP` from the consistency checker. -/
theorem sat_in_np_of_parts
    (hchk : ∃ chk : List (List Bool × Bool) → Bool,
      Nonempty (Turing.TM2ComputableInPolyTime encRaw boolEncoding chk) ∧
        ∀ rs : List (List Bool × Bool), chk rs = true ↔ ConsistentRaw rs) :
    InNP SatLang := by
  obtain ⟨chk, ⟨mc⟩, hc⟩ := hchk
  obtain ⟨ms⟩ := SatStage1.computable
  obtain ⟨mg⟩ := retarget gRaw_spec ms
  refine ⟨{z | chk (gRaw z) = true}, Polynomial.X,
    ⟨chk ∘ gRaw, fun z => Iff.rfl, Turing.TM2ComputableInPolyTime.comp_of_polytime mg mc⟩, ?_⟩
  intro x
  simp only [Polynomial.eval_X, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨φ, rfl, σ, hσ⟩
    refine ⟨(φ.flatten).map (fun l => σ l.1), ?_, ?_⟩
    · rw [List.length_map]
      exact flatten_len_le φ
    · have hall : (φ.all (fun cl => cl.any (fun l => litVal σ l))) = true := by
        simp only [List.all_eq_true, List.any_eq_true]
        intro cl hcl
        exact hσ cl hcl
      have hst : stage1 (pairBits (formulaBits φ) ((φ.flatten).map (fun l => σ l.1))) =
          encRaw (rawOf ((φ.flatten).map (fun l => (l.1, σ l.1)))) := by
        rw [stage1_pair, mproc_formula]
        have hs := semF_sigma σ φ [] true
        rw [List.append_nil] at hs
        rw [hs, Dfa.run_formulaBits, hall, ← recsBits_rawOf]
        all_goals rfl
      have hg : gRaw (pairBits (formulaBits φ) ((φ.flatten).map (fun l => σ l.1))) =
          rawOf ((φ.flatten).map (fun l => (l.1, σ l.1))) :=
        encRaw_inj _ _ ((gRaw_spec _).trans hst)
      rw [hg]
      exact (hc _).2 (rawOf_consistent _ (consistent_map σ φ))
  · rintro ⟨w, -, hw⟩
    cases hb : (decide (dfaRun St.A x = St.A) && (mproc x w false true).2) with
    | false =>
      exfalso
      have hst : stage1 (pairBits x w) = encRaw badRaw := by
        rw [stage1_pair, hb]
        all_goals rfl
      have hg : gRaw (pairBits x w) = badRaw := encRaw_inj _ _ ((gRaw_spec _).trans hst)
      rw [hg] at hw
      exact badRaw_inconsistent ((hc _).1 hw)
    | true =>
      have hb2 := hb
      rw [Bool.and_eq_true, decide_eq_true_eq] at hb2
      obtain ⟨φ, rfl⟩ := (Dfa.accepts_iff x).1 hb2.1
      have hst : stage1 (pairBits (formulaBits φ) w) = encRaw (rawOf (semF φ w true).1) := by
        rw [stage1_pair, hb, mproc_formula, ← recsBits_rawOf]
        all_goals rfl
      have hg : gRaw (pairBits (formulaBits φ) w) = rawOf (semF φ w true).1 :=
        encRaw_inj _ _ ((gRaw_spec _).trans hst)
      rw [hg] at hw
      have hcons : Consistent (semF φ w true).1 := consistent_of_rawOf _ ((hc _).1 hw)
      rw [mproc_formula] at hb2
      refine ⟨φ, rfl, sigOf (semF φ w true).1, ?_⟩
      intro cl hcl
      obtain ⟨l, hl, b, hmem, hv⟩ := semF_sound φ w true hb2.2 cl hcl
      refine ⟨l, hl, ?_⟩
      show (sigOf (semF φ w true).1 l.1 ^^ l.2) = true
      have hs := sigOf_spec _ hcons (l.1, b) hmem
      simp only at hs
      rw [hs]
      exact hv

end PNPMission.Link.SatProof

end

/-! ## Inlined from `Theorems/Lemmas/Thm_PNPMission_consistency_checker.lean` -/

section

/-
Part of `PNPMission.sat_in_np`, proved in Lean (`Theorems/Lemmas/Checker.lean`): a
polynomial-time two-stack machine that decides, on the encoding `encRaw rs` of a list of records
`(ds, b)` (a name `ds`, a list of bits, and a value `b`), whether records with the same name have
the same value. It compares the name of every record with the names of all later records, bit by
bit.
-/
open PNPMission PNPMission.Link.Sat

theorem PNPMission.consistency_checker :
    ∃ chk : List (List Bool × Bool) → Bool,
      Nonempty (Turing.TM2ComputableInPolyTime encRaw boolEncoding chk) ∧
        ∀ rs : List (List Bool × Bool), chk rs = true ↔ ConsistentRaw rs :=
  ⟨PNPMission.Link.Checker.chkF, PNPMission.Link.Checker.computable,
    PNPMission.Link.Checker.chk_spec⟩

end

/-! ## Inlined from `Theorems/Lemmas/Thm_PNPMission_sat_in_np.lean` -/

section

/-
Part of `PNPMission.sat_np_complete`: satisfiability of CNF formulas is in NP. Proved in
`Theorems/Lemmas/SatAssembly.lean` from the first stage of the verifier
(`Theorems/Lemmas/SatStage1.lean`, proved in Lean) and the consistency checker
`PNPMission.consistency_checker` (`Theorems/Lemmas/Thm_PNPMission_consistency_checker.lean`).
A witness lists one value per literal occurrence of the formula, so its length is at most the
length of the formula encoding.
-/
open PNP.Gadget PNP.Semantics
open PNPMission

theorem PNPMission.sat_in_np : InNP SatLang :=
  PNPMission.Link.SatProof.sat_in_np_of_parts PNPMission.consistency_checker

end

open PNP.Gadget PNP.Semantics
open PNPMission

theorem solution :
    InNP SatLang ∧
      ∀ L : Set (List Bool), InNP L →
        ∃ f : List Bool → List Bool, PolyTimeComputable f ∧ ∀ x : List Bool, x ∈ L ↔ f x ∈ SatLang :=
  ⟨PNPMission.sat_in_np, PNPMission.cook_levin_hardness⟩

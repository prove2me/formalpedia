-- Prove2me | solution 1 for PNPMission.bhpz_verdicts
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Frank Vega
-- created : 2026-12-03T00:40:33.248235+00:00
-- url     : https://prove2.me/submissions/23ce921f-66fd-4e2f-be14-a1163b99880e
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_94.hex_29.Def_PNP_ThmMain_Defs
import Definitions.hex_94.hex_59.Def_PNPMission_Complexity
import Definitions.hex_8c.hex_4c.Def_PNPMission_Instances
import Definitions.hex_ee.hex_f1.Def_PNPMission_BHPZRelaxation
import Theorems.hex_5b.hex_3f.Thm_Turing_TM2ComputableInPolyTime_comp_of_polytime
import Theorems.hex_18.hex_5c.Thm_PNPMission_bhpz_sdp_solver
import Theorems.hex_03.hex_48.Thm_PNPMission_bhpz_rounding

/-
Proof of `PNPMission.bhpz_verdicts` from the two cited parts `PNPMission.bhpz_sdp_solver` and
`PNPMission.bhpz_rounding`. The machines that link them (`LinkMachines`, `OccValue`) and the
assembly (`BHPZAssembly`) are inlined from `prove2me/mission_goal/Theorems/Lemmas/`.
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

/-! ## Inlined from `Theorems/Lemmas/BHPZAssembly.lean` -/

section

/-
Proof of `PNPMission.bhpz_verdicts` from its parts.

* `core_of_parts`: the semidefinite solver `S` and the rounding `R` give a machine
  `K = R ∘ (x ↦ pairBits x (S x))` that writes the values of an assignment `σ` at the literal
  occurrences, with `val(Ψ, σ) ≥ 0.9086·sdpVal ≥ 0.9086·0.9999·OPT ≥ 0.908·OPT`.
* `bhpz_of_parts`: the occurrence-value machine (`OccValue.lean`) and the verdict transducer turn
  the output of `K` into one not-all-equal verdict per clause.
-/
open PNP.Gadget PNP.Semantics
open PNPMission

namespace PNPMission.BHPZLink

/-- The solver and the rounding give the values of an assignment of ratio `0.908` at the literal
occurrences. -/
theorem core_of_parts
    (hS : ∃ S : List Bool → List Bool, PolyTimeComputable S ∧
      ∀ (m : ℕ) (Ψ : Fin m → Clause ℕ), (∀ i, Distinct (Ψ i)) →
        ∃ X : Matrix (Fin (3 * m)) (Fin (3 * m)) ℚ,
          S (instanceBits (List.ofFn Ψ)) = matBits X ∧ Feasible X Ψ ∧
            ∀ σ : ℕ → Bool, (9999 / 10000 : ℚ) * (naeVal Ψ σ : ℚ) ≤ sdpVal X Ψ)
    (hR : ∃ R : List Bool → List Bool, PolyTimeComputable R ∧
      ∀ (m : ℕ) (Ψ : Fin m → Clause ℕ), (∀ i, Distinct (Ψ i)) →
        ∀ X : Matrix (Fin (3 * m)) (Fin (3 * m)) ℚ, Feasible X Ψ →
          ∃ σ : ℕ → Bool,
            R (pairBits (instanceBits (List.ofFn Ψ)) (matBits X)) = (occVars Ψ).map σ ∧
              (9086 / 10000 : ℚ) * sdpVal X Ψ ≤ (naeVal Ψ σ : ℚ)) :
    ∃ K : List Bool → List Bool, PolyTimeComputable K ∧
      ∀ (m : ℕ) (Ψ : Fin m → Clause ℕ), (∀ i, Distinct (Ψ i)) →
        ∃ σ : ℕ → Bool, K (instanceBits (List.ofFn Ψ)) = (occVars Ψ).map σ ∧
          ∀ o : ℕ, NaeOpt Ψ o → (908 / 1000 : ℚ) * (o : ℚ) ≤ (naeVal Ψ σ : ℚ) := by
  obtain ⟨S, hSc, hSspec⟩ := hS
  obtain ⟨R, ⟨mR⟩, hRspec⟩ := hR
  obtain ⟨mP⟩ := Link.Pairing.pairing_closed S hSc
  refine ⟨R ∘ (fun z => pairBits z (S z)),
    Turing.TM2ComputableInPolyTime.comp_of_polytime mP mR, ?_⟩
  intro m Ψ hd
  obtain ⟨X, hSX, hX, hval⟩ := hSspec m Ψ hd
  obtain ⟨σ, hRσ, hratio⟩ := hRspec m Ψ hd X hX
  refine ⟨σ, ?_, ?_⟩
  · show R (pairBits (instanceBits (List.ofFn Ψ)) (S (instanceBits (List.ofFn Ψ)))) = _
    rw [hSX]
    exact hRσ
  · intro o ho
    obtain ⟨τ, hτ⟩ := ho.1
    have h1 := hval τ
    have h3 : (0 : ℚ) ≤ (naeVal Ψ τ : ℚ) := Nat.cast_nonneg _
    rw [← hτ]
    linarith

private theorem verdict_eq : ∀ a b c : Bool,
    (!(a == b && b == c)) = decide ((if a = b ∧ b = c then 0 else 1) = 1) := by
  decide

/-- `bhpz_verdicts` from the machine `K`, the occurrence-value machine and the verdict
transducer. -/
theorem bhpz_of_parts
    (hK : ∃ K : List Bool → List Bool, PolyTimeComputable K ∧
      ∀ (m : ℕ) (Ψ : Fin m → Clause ℕ), (∀ i, Distinct (Ψ i)) →
        ∃ σ : ℕ → Bool, K (instanceBits (List.ofFn Ψ)) = (occVars Ψ).map σ ∧
          ∀ o : ℕ, NaeOpt Ψ o → (908 / 1000 : ℚ) * (o : ℚ) ≤ (naeVal Ψ σ : ℚ)) :
    ∃ (ρ : ℚ) (A : List Bool → List Bool), 908 / 1000 ≤ ρ ∧ PolyTimeComputable A ∧
      ∀ (m : ℕ) (Φ : Fin m → Clause ℕ), (∀ i, Distinct (Φ i)) →
        ∃ σ : ℕ → Bool,
          A (instanceBits (List.ofFn Φ)) = List.ofFn (fun i => decide (naeClause σ (Φ i) = 1)) ∧
          ∀ o : ℕ, NaeOpt Φ o → ρ * (o : ℚ) ≤ (naeVal Φ σ : ℚ) := by
  obtain ⟨K, hKc, hKspec⟩ := hK
  obtain ⟨mP⟩ := Link.Pairing.pairing_closed K hKc
  obtain ⟨mv⟩ := Link.OccValue.computable
  obtain ⟨mn⟩ := Link.NaeFst.computable
  obtain ⟨m1⟩ := Turing.TM2ComputableInPolyTime.comp_of_polytime mP mv
  obtain ⟨m2⟩ := Turing.TM2ComputableInPolyTime.comp_of_polytime m1 mn
  refine ⟨908 / 1000,
    Link.NaeFst.nfrun ∘ (Link.OccValue.occValues ∘ (fun z => pairBits z (K z))),
    le_refl _, ⟨m2⟩, ?_⟩
  intro m Φ hd
  obtain ⟨σ, hKσ, hratio⟩ := hKspec m Φ hd
  refine ⟨σ, ?_, hratio⟩
  show Link.NaeFst.nfrun (Link.OccValue.occValues
    (pairBits (instanceBits (List.ofFn Φ)) (K (instanceBits (List.ofFn Φ))))) = _
  have hocc : (occVars Φ).map σ =
      (((List.ofFn Φ).flatMap (fun c : Clause ℕ => [c.1, c.2.1, c.2.2])).map Prod.fst).map σ :=
    rfl
  rw [hKσ, hocc, Link.OccValue.spec, Link.NaeFst.nfrun_spec, List.map_ofFn]
  refine congrArg List.ofFn (funext fun i => ?_)
  exact verdict_eq (litVal σ (Φ i).1) (litVal σ (Φ i).2.1) (litVal σ (Φ i).2.2)

end PNPMission.BHPZLink

end

open PNP.Gadget PNP.Semantics
open PNPMission

theorem solution :
    ∃ (ρ : ℚ) (A : List Bool → List Bool), 908 / 1000 ≤ ρ ∧ PolyTimeComputable A ∧
      ∀ (m : ℕ) (Φ : Fin m → Clause ℕ), (∀ i, Distinct (Φ i)) →
        ∃ σ : ℕ → Bool,
          A (instanceBits (List.ofFn Φ)) = List.ofFn (fun i => decide (naeClause σ (Φ i) = 1)) ∧
          ∀ o : ℕ, NaeOpt Φ o → ρ * (o : ℚ) ≤ (naeVal Φ σ : ℚ) :=
  PNPMission.BHPZLink.bhpz_of_parts
    (PNPMission.BHPZLink.core_of_parts PNPMission.bhpz_sdp_solver PNPMission.bhpz_rounding)

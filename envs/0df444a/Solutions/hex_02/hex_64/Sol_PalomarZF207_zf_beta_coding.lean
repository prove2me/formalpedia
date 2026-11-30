-- Prove2me | solution 1 for PalomarZF207.zf_beta_coding
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-11-29T17:04:33.594176+00:00
-- url     : https://prove2.me/submissions/ea19e737-5247-4ead-8612-4682ad9bfba5

import Definitions.hex_ad.hex_83.Def_palomar_zf207_history
import Definitions.hex_eb.hex_f3.Def_palomar_zf207_zf
import Definitions.hex_13.hex_74.Def_palomar_zf207_internal_prov
import Definitions.hex_25.hex_ed.Def_palomar_zf207_chi_gate

open PalomarZF207
open PalomarZF207History

namespace SigmaBridgeDev

/-! ### Part 0: General Formula evaluation lemmas and Separation / Omega Induction -/

theorem pushValue_comp_lift {V : Type} (σ : Nat → Nat) (s : Nat → V) (x : V) :
    (fun i => pushValue s x (lift σ i)) = pushValue (fun i => s (σ i)) x := by
  funext i
  cases i <;> rfl

theorem eval_rename {V : Type} (E : V → V → Prop) :
    ∀ (f : Formula) (σ : Nat → Nat) (s : Nat → V),
      eval E (rename σ f) s ↔ eval E f (fun i => s (σ i))
  | .bot, _, _ => Iff.rfl
  | .mem _ _, _, _ => Iff.rfl
  | .eq _ _, _, _ => Iff.rfl
  | .and p q, σ, s => by
    simp only [rename, eval, eval_rename E p σ s, eval_rename E q σ s]
  | .or p q, σ, s => by
    simp only [rename, eval, eval_rename E p σ s, eval_rename E q σ s]
  | .imp p q, σ, s => by
    simp only [rename, eval, eval_rename E p σ s, eval_rename E q σ s]
  | .all p, σ, s => by
    constructor
    · intro h x
      have hx := (eval_rename E p (lift σ) (pushValue s x)).mp (h x)
      rwa [pushValue_comp_lift] at hx
    · intro h x
      apply (eval_rename E p (lift σ) (pushValue s x)).mpr
      rw [pushValue_comp_lift]
      exact h x
  | .ex p, σ, s => by
    constructor
    · rintro ⟨x, hx⟩
      have hx' := (eval_rename E p (lift σ) (pushValue s x)).mp hx
      rw [pushValue_comp_lift] at hx'
      exact ⟨x, hx'⟩
    · rintro ⟨x, hx⟩
      refine ⟨x, (eval_rename E p (lift σ) (pushValue s x)).mpr ?_⟩
      rw [pushValue_comp_lift]
      exact hx

theorem eval_congr_bound {V : Type} (E : V → V → Prop) :
    ∀ (f : Formula) (n : Nat) (s₁ s₂ : Nat → V),
      Bound f n → (∀ i < n, s₁ i = s₂ i) → (eval E f s₁ ↔ eval E f s₂)
  | .bot, _, _, _, _, _ => Iff.rfl
  | .mem i j, n, s₁, s₂, ⟨hi, hj⟩, h => by
    simp only [eval, h i hi, h j hj]
  | .eq i j, n, s₁, s₂, ⟨hi, hj⟩, h => by
    simp only [eval, h i hi, h j hj]
  | .and p q, n, s₁, s₂, ⟨hp, hq⟩, h => by
    simp only [eval, eval_congr_bound E p n s₁ s₂ hp h, eval_congr_bound E q n s₁ s₂ hq h]
  | .or p q, n, s₁, s₂, ⟨hp, hq⟩, h => by
    simp only [eval, eval_congr_bound E p n s₁ s₂ hp h, eval_congr_bound E q n s₁ s₂ hq h]
  | .imp p q, n, s₁, s₂, ⟨hp, hq⟩, h => by
    simp only [eval, eval_congr_bound E p n s₁ s₂ hp h, eval_congr_bound E q n s₁ s₂ hq h]
  | .all p, n, s₁, s₂, hp, h => by
    constructor
    · intro h1 x
      exact (eval_congr_bound E p (n + 1) (pushValue s₁ x) (pushValue s₂ x) hp (fun i hi => by
        cases i with
        | zero => rfl
        | succ k => exact h k (Nat.lt_of_succ_lt_succ hi))).mp (h1 x)
    · intro h2 x
      exact (eval_congr_bound E p (n + 1) (pushValue s₁ x) (pushValue s₂ x) hp (fun i hi => by
        cases i with
        | zero => rfl
        | succ k => exact h k (Nat.lt_of_succ_lt_succ hi))).mpr (h2 x)
  | .ex p, n, s₁, s₂, hp, h => by
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨x, (eval_congr_bound E p (n + 1) (pushValue s₁ x) (pushValue s₂ x) hp (fun i hi => by
        cases i with
        | zero => rfl
        | succ k => exact h k (Nat.lt_of_succ_lt_succ hi))).mp hx⟩
    · rintro ⟨x, hx⟩
      exact ⟨x, (eval_congr_bound E p (n + 1) (pushValue s₁ x) (pushValue s₂ x) hp (fun i hi => by
        cases i with
        | zero => rfl
        | succ k => exact h k (Nat.lt_of_succ_lt_succ hi))).mpr hx⟩

def pushParams {V : Type} (s : Nat → V) : List V → Nat → V
  | [] => s
  | x :: xs => pushParams (pushValue s x) xs

def mkParams {V : Type} (env : Nat → V) : Nat → List V
  | 0 => []
  | n + 1 => env n :: mkParams env n

theorem mkParams_length {V : Type} (env : Nat → V) : ∀ n, (mkParams env n).length = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (mkParams_length env n)

theorem pushParams_mkParams_ge {V : Type} (env s : Nat → V) :
    ∀ n k, pushParams s (mkParams env n) (n + k) = s k
  | 0, k => by simp [mkParams, pushParams]
  | n + 1, k => by
    rw [show n + 1 + k = n + (k + 1) by omega]
    show pushParams (pushValue s (env n)) (mkParams env n) (n + (k + 1)) = s k
    rw [pushParams_mkParams_ge env (pushValue s (env n)) n (k + 1)]
    rfl

theorem pushParams_mkParams_lt {V : Type} (env s : Nat → V) :
    ∀ n i, i < n → pushParams s (mkParams env n) i = env i
  | 0, _, hi => False.elim (Nat.not_lt_zero _ hi)
  | n + 1, i, hi => by
    show pushParams (pushValue s (env n)) (mkParams env n) i = env i
    by_cases hlt : i < n
    · exact pushParams_mkParams_lt env (pushValue s (env n)) n i hlt
    · have heq : i = n := by omega
      rw [heq]
      have h := pushParams_mkParams_ge env (pushValue s (env n)) n 0
      simpa [pushValue] using h

theorem eval_allPrefix {V : Type} (E : V → V → Prop) :
    ∀ (n : Nat) (f : Formula) (s : Nat → V) (xs : List V),
      xs.length = n → eval E (allPrefix n f) s → eval E f (pushParams s xs)
  | 0, _, _, [], _, h => h
  | n + 1, f, s, x :: xs, hlen, h =>
    eval_allPrefix E n f (pushValue s x) xs (Nat.succ.inj hlen) (h x)

/-! ### Part 1: Extracting ZF Axioms and Model Arithmetic -/

section ZFModel

variable {V : Type} {E : V → V → Prop}

theorem ax_ext (hM : Model E) (hNE : Nonempty V) {a b : V}
    (h1 : ∀ z, E z a → E z b) (h2 : ∀ z, E z b → E z a) : a = b := by
  have hAx : Axiom fixedExt := Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  exact hM fixedExt hAx (fun _ => Classical.choice hNE) a b h1 h2

theorem ax_empty (hM : Model E) (hNE : Nonempty V) : ∃ z, Empty E z := by
  have hAx : Axiom fixedEmpty :=
    Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  exact hM fixedEmpty hAx (fun _ => Classical.choice hNE)

theorem ax_pair (hM : Model E) (hNE : Nonempty V) (a b : V) : ∃ p, Pair E a b p := by
  have hAx : Axiom fixedPair :=
    Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
  obtain ⟨p, hp⟩ := hM fixedPair hAx (fun _ => Classical.choice hNE) a b
  exact ⟨p, fun x => ⟨(hp x).1, (hp x).2⟩⟩

theorem ax_union (hM : Model E) (hNE : Nonempty V) (u : V) :
    ∃ v, ∀ x, E x v ↔ ∃ y, E y u ∧ E x y := by
  have hAx : Axiom fixedUnion :=
    Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
  obtain ⟨v, hv⟩ := hM fixedUnion hAx (fun _ => Classical.choice hNE) u
  exact ⟨v, fun x => ⟨(hv x).1, (hv x).2⟩⟩

theorem ax_omega (hM : Model E) (hNE : Nonempty V) : ∃ w, Omega E w := by
  have hAx : Axiom fixedOmega :=
    Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
  obtain ⟨w, ⟨⟨z, hz, hzw⟩, hstep⟩, hmin⟩ := hM fixedOmega hAx (fun _ => Classical.choice hNE)
  refine ⟨w, ⟨⟨z, hz, hzw⟩, ?_⟩, ?_⟩
  · intro x hxw
    obtain ⟨y, hy, hyw⟩ := hstep x hxw
    exact ⟨y, fun t => ⟨(hy t).1, (hy t).2⟩, hyw⟩
  · intro a ⟨⟨za, hza, hzaa⟩, hstepa⟩ x hxw
    apply hmin a ⟨⟨za, hza, hzaa⟩, ?_⟩ x hxw
    intro u hua
    obtain ⟨y, hy, hya⟩ := hstepa u hua
    exact ⟨y, fun t => ⟨(hy t).mp, (hy t).mpr⟩, hya⟩

theorem ax_foundation (hM : Model E) (hNE : Nonempty V) {a : V} (hne : ∃ x, E x a) :
    ∃ x, E x a ∧ ∀ y, E y x → ¬ E y a := by
  have hAx : Axiom fixedFoundation :=
    Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))))
  exact hM fixedFoundation hAx (fun _ => Classical.choice hNE) a hne

theorem ax_sep (hM : Model E) (hNE : Nonempty V) (n : Nat) (body : Formula)
    (hB : Bound body (n + 1)) (env : Nat → V) (dom : V) :
    ∃ sub, ∀ x, E x sub ↔ E x dom ∧ eval E body (pushValue env x) := by
  have hAx : Axiom (separationSchema n body) := Or.inr (Or.inl ⟨n, body, hB, rfl⟩)
  let s₀ : Nat → V := fun _ => Classical.choice hNE
  have hAll := hM (separationSchema n body) hAx s₀
  have hSep := eval_allPrefix E n (separationFormula (rename sepIndex body)) s₀
    (mkParams env n) (mkParams_length env n) hAll
  obtain ⟨sub, hsub⟩ := hSep dom
  refine ⟨sub, fun x => ?_⟩
  have hx := hsub x
  have hEq : eval E (rename sepIndex body)
      (pushValue (pushValue (pushValue (pushParams s₀ (mkParams env n)) dom) sub) x) ↔
      eval E body (pushValue env x) := by
    rw [eval_rename]
    apply eval_congr_bound E body (n + 1) _ _ hB
    intro i hi
    cases i with
    | zero => rfl
    | succ k =>
      have hk : k < n := Nat.lt_of_succ_lt_succ hi
      show pushValue (pushValue (pushValue (pushParams s₀ (mkParams env n)) dom) sub) x (k + 3) = env k
      exact pushParams_mkParams_lt env s₀ n k hk
  exact ⟨fun h => let ⟨h1, h2⟩ := hx.1 h; ⟨h1, hEq.mp h2⟩,
         fun ⟨h1, h2⟩ => hx.2 ⟨h1, hEq.mpr h2⟩⟩

/-! Basic uniqueness & set constructors -/

theorem empty_unique (hM : Model E) (hNE : Nonempty V) {a b : V}
    (ha : Empty E a) (hb : Empty E b) : a = b :=
  ax_ext hM hNE (fun z hz => False.elim (ha z hz)) (fun z hz => False.elim (hb z hz))

theorem succ_unique (hM : Model E) (hNE : Nonempty V) {a b₁ b₂ : V}
    (h1 : Succ E a b₁) (h2 : Succ E a b₂) : b₁ = b₂ :=
  ax_ext hM hNE (fun z hz => (h2 z).mpr ((h1 z).mp hz)) (fun z hz => (h1 z).mpr ((h2 z).mp hz))

theorem pair_unique (hM : Model E) (hNE : Nonempty V) {a b p₁ p₂ : V}
    (h1 : Pair E a b p₁) (h2 : Pair E a b p₂) : p₁ = p₂ :=
  ax_ext hM hNE (fun z hz => (h2 z).mpr ((h1 z).mp hz)) (fun z hz => (h1 z).mpr ((h2 z).mp hz))

theorem omega_unique (hM : Model E) (hNE : Nonempty V) {w₁ w₂ : V}
    (h1 : Omega E w₁) (h2 : Omega E w₂) : w₁ = w₂ :=
  ax_ext hM hNE (fun x hx => h1.2 w₂ h2.1 x hx) (fun x hx => h2.2 w₁ h1.1 x hx)

theorem exists_insert (hM : Model E) (hNE : Nonempty V) (s x : V) :
    ∃ t, ∀ y, E y t ↔ E y s ∨ y = x := by
  obtain ⟨sx, hsx⟩ := ax_pair hM hNE x x
  obtain ⟨p, hp⟩ := ax_pair hM hNE s sx
  obtain ⟨u, hu⟩ := ax_union hM hNE p
  refine ⟨u, fun y => ?_⟩
  rw [hu]
  constructor
  · rintro ⟨w, hwp, hyw⟩
    rcases (hp w).mp hwp with rfl | rfl
    · exact Or.inl hyw
    · rcases (hsx y).mp hyw with rfl | rfl <;> exact Or.inr rfl
  · intro h
    rcases h with hys | rfl
    · exact ⟨s, (hp s).mpr (Or.inl rfl), hys⟩
    · exact ⟨sx, (hp sx).mpr (Or.inr rfl), (hsx y).mpr (Or.inl rfl)⟩

theorem exists_succ (hM : Model E) (hNE : Nonempty V) (a : V) : ∃ b, Succ E a b :=
  exists_insert hM hNE a a

theorem exists_orderedPair (hM : Model E) (hNE : Nonempty V) (a b : V) :
    ∃ p, OrderedPair E a b p := by
  obtain ⟨aa, haa⟩ := ax_pair hM hNE a a
  obtain ⟨ab, hab⟩ := ax_pair hM hNE a b
  obtain ⟨p, hp⟩ := ax_pair hM hNE aa ab
  exact ⟨p, aa, ab, haa, hab, hp⟩

theorem orderedPair_unique (hM : Model E) (hNE : Nonempty V) {a b p₁ p₂ : V}
    (h1 : OrderedPair E a b p₁) (h2 : OrderedPair E a b p₂) : p₁ = p₂ := by
  rcases h1 with ⟨aa1, ab1, haa1, hab1, hp1⟩
  rcases h2 with ⟨aa2, ab2, haa2, hab2, hp2⟩
  have haa : aa1 = aa2 := pair_unique hM hNE haa1 haa2
  have hab : ab1 = ab2 := pair_unique hM hNE hab1 hab2
  subst haa; subst hab
  exact pair_unique hM hNE hp1 hp2

theorem orderedPair_inj {a b a' b' p : V}
    (h1 : OrderedPair E a b p) (h2 : OrderedPair E a' b' p) : a = a' ∧ b = b' := by
  rcases h1 with ⟨aa, ab, haa, hab, hp1⟩
  rcases h2 with ⟨aa', ab', haa', hab', hp2⟩
  have hmem_aa : aa = aa' ∨ aa = ab' := (hp2 aa).mp ((hp1 aa).mpr (Or.inl rfl))
  have ha_eq : a = a' := by
    rcases hmem_aa with h | h
    · rw [h] at haa
      rcases (haa' a).mp ((haa a).mpr (Or.inl rfl)) with rfl | rfl <;> rfl
    · rw [h] at haa
      rcases (haa a').mp ((hab' a').mpr (Or.inl rfl)) with rfl | rfl <;> rfl
  refine ⟨ha_eq, ?_⟩
  subst ha_eq
  have hmem_ab : ab = aa' ∨ ab = ab' := (hp2 ab).mp ((hp1 ab).mpr (Or.inr rfl))
  rcases hmem_ab with h | h
  · rw [h] at hab
    have hb_eq : b = a := by
      rcases (haa' b).mp ((hab b).mpr (Or.inr rfl)) with rfl | rfl <;> rfl
    have hmem_ab' : ab' = aa ∨ ab' = ab := (hp1 ab').mp ((hp2 ab').mpr (Or.inr rfl))
    rcases hmem_ab' with h' | h'
    · rw [h'] at hab'
      have hb' : b' = a := by
        rcases (haa b').mp ((hab' b').mpr (Or.inr rfl)) with rfl | rfl <;> rfl
      exact hb_eq.trans hb'.symm
    · rw [h', h] at hab'
      have hb' : b' = a := by
        rcases (haa' b').mp ((hab' b').mpr (Or.inr rfl)) with rfl | rfl <;> rfl
      exact hb_eq.trans hb'.symm
  · rw [h] at hab
    rcases (hab' b).mp ((hab b).mpr (Or.inr rfl)) with hba | hbb'
    · by_cases hb'a : b' = a
      · exact hba.trans hb'a.symm
      · rcases (hab b').mp ((hab' b').mpr (Or.inr rfl)) with h1 | h2
        · exact False.elim (hb'a h1)
        · exact h2.symm
    · exact hbb'

theorem mem_irrefl (hM : Model E) (hNE : Nonempty V) (x : V) : ¬ E x x := by
  intro hxx
  obtain ⟨s, hs⟩ := ax_pair hM hNE x x
  obtain ⟨y, hys, hmin⟩ := ax_foundation hM hNE ⟨x, (hs x).mpr (Or.inl rfl)⟩
  rcases (hs y).mp hys with rfl | rfl
  · exact hmin y hxx ((hs y).mpr (Or.inl rfl))
  · exact hmin y hxx ((hs y).mpr (Or.inl rfl))

theorem mem_asymm (hM : Model E) (hNE : Nonempty V) {x y : V} (hxy : E x y) : ¬ E y x := by
  intro hyx
  obtain ⟨s, hs⟩ := ax_pair hM hNE x y
  obtain ⟨z, hzs, hmin⟩ := ax_foundation hM hNE ⟨x, (hs x).mpr (Or.inl rfl)⟩
  rcases (hs z).mp hzs with rfl | rfl
  · exact hmin y hyx ((hs y).mpr (Or.inr rfl))
  · exact hmin x hxy ((hs x).mpr (Or.inl rfl))

/-! Omega induction for any first-order definable predicate -/

theorem omega_induction (hM : Model E) (hNE : Nonempty V) (n : Nat) (body : Formula)
    (hB : Bound body (n + 1)) (env : Nat → V)
    (hbase : ∀ z, Empty E z → eval E body (pushValue env z))
    (hstep : ∀ x y, NatObject E x → Succ E x y →
      eval E body (pushValue env x) → eval E body (pushValue env y)) :
    ∀ x, NatObject E x → eval E body (pushValue env x) := by
  intro x ⟨w, hw, hxw⟩
  obtain ⟨sub, hsub⟩ := ax_sep hM hNE n body hB env w
  have hind : Inductive E sub := by
    constructor
    · obtain ⟨z, hz, hzw⟩ := hw.1.1
      exact ⟨z, hz, (hsub z).mpr ⟨hzw, hbase z hz⟩⟩
    · intro u husub
      have ⟨huw, hubody⟩ := (hsub u).mp husub
      obtain ⟨y, huy, hyw⟩ := hw.1.2 u huw
      exact ⟨y, huy, (hsub y).mpr ⟨hyw, hstep u y ⟨w, hw, huw⟩ huy hubody⟩⟩
  exact ((hsub x).mp (hw.2 sub hind x hxw)).2

/-! Basic syntactic formula builders for induction predicates -/

def fNot (p : Formula) : Formula := .imp p .bot
def fIff (p q : Formula) : Formula := .and (.imp p q) (.imp q p)
def fEmpty (a : Nat) : Formula := .all (fNot (.mem 0 (a + 1)))
def fSucc (a b : Nat) : Formula :=
  .all (fIff (.mem 0 (b + 1)) (.or (.mem 0 (a + 1)) (.eq 0 (a + 1))))
def fPair (a b p : Nat) : Formula :=
  .all (fIff (.mem 0 (p + 1)) (.or (.eq 0 (a + 1)) (.eq 0 (b + 1))))
def fOrderedPair (a b p : Nat) : Formula :=
  .ex (.ex (.and (fPair (a + 2) (a + 2) 1)
    (.and (fPair (a + 2) (b + 2) 0) (fPair 1 0 (p + 2)))))
def fAt (f x y : Nat) : Formula :=
  .ex (.and (.mem 0 (f + 1)) (fOrderedPair (x + 1) (y + 1) 0))
def fFunctionOn (f dom : Nat) : Formula :=
  .and
    (.all (.imp (.mem 0 (dom + 1))
      (.ex (.and (fAt (f + 2) 1 0) (.all (.imp (fAt (f + 3) 2 0) (.eq 0 1)))))))
    (.all (.imp (.mem 0 (f + 1))
      (.ex (.ex (.and (.mem 1 (dom + 3)) (fOrderedPair 1 0 2))))))
def fInductive (a : Nat) : Formula :=
  .and (.ex (.and (fEmpty 0) (.mem 0 (a + 1))))
    (.all (.imp (.mem 0 (a + 1)) (.ex (.and (fSucc 1 0) (.mem 0 (a + 2))))))
def fOmega (w : Nat) : Formula :=
  .and (fInductive w) (.all (.imp (fInductive 0) (.all (.imp (.mem 0 (w + 2)) (.mem 0 1)))))
def fNatObject (x : Nat) : Formula := .ex (.and (fOmega 0) (.mem (x + 1) 0))
def fAdd (a b c : Nat) : Formula :=
  .and (fNatObject a) (.and (fNatObject b) (.and (fNatObject c)
    (.ex (.ex (.ex
      (.and (fEmpty 2)
      (.and (fSucc (b + 3) 1)
      (.and (fFunctionOn 0 1)
      (.and (fAt 0 2 (a + 3))
      (.and (fAt 0 (b + 3) (c + 3))
      (.and (.all (.all (.imp (.mem 1 3) (.imp (fAt 2 1 0) (fNatObject 0)))))
        (.all (.imp (.mem 0 (b + 4))
          (.ex (.ex (.ex
            (.and (fSucc 3 2)
            (.and (fAt 4 3 1)
            (.and (fAt 4 2 0) (fSucc 1 0))))))))))))))))))))
def fMul (a b c : Nat) : Formula :=
  .and (fNatObject a) (.and (fNatObject b) (.and (fNatObject c)
    (.ex (.ex (.ex
      (.and (fEmpty 2)
      (.and (fSucc (b + 3) 1)
      (.and (fFunctionOn 0 1)
      (.and (fAt 0 2 2)
      (.and (fAt 0 (b + 3) (c + 3))
      (.and (.all (.all (.imp (.mem 1 3) (.imp (fAt 2 1 0) (fNatObject 0)))))
        (.all (.imp (.mem 0 (b + 4))
          (.ex (.ex (.ex
            (.and (fSucc 3 2)
            (.and (fAt 4 3 1)
            (.and (fAt 4 2 0) (fAdd 1 (a + 7) 0))))))))))))))))))))

theorem bound_fNot {p : Formula} {n : Nat} (hp : Bound p n) : Bound (fNot p) n := ⟨hp, trivial⟩
theorem bound_fIff {p q : Formula} {n : Nat} (hp : Bound p n) (hq : Bound q n) :
    Bound (fIff p q) n := ⟨⟨hp, hq⟩, ⟨hq, hp⟩⟩
theorem bound_fEmpty {a n : Nat} (ha : a < n) : Bound (fEmpty a) n := ⟨⟨by omega, by omega⟩, trivial⟩
theorem bound_fSucc {a b n : Nat} (ha : a < n) (hb : b < n) : Bound (fSucc a b) n :=
  bound_fIff ⟨by omega, by omega⟩ ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
theorem bound_fPair {a b p n : Nat} (ha : a < n) (hb : b < n) (hp : p < n) : Bound (fPair a b p) n :=
  bound_fIff ⟨by omega, by omega⟩ ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
theorem bound_fOrderedPair {a b p n : Nat} (ha : a < n) (hb : b < n) (hp : p < n) :
    Bound (fOrderedPair a b p) n :=
  ⟨bound_fPair (by omega) (by omega) (by omega),
   ⟨bound_fPair (by omega) (by omega) (by omega), bound_fPair (by omega) (by omega) (by omega)⟩⟩
theorem bound_fAt {f x y n : Nat} (hf : f < n) (hx : x < n) (hy : y < n) : Bound (fAt f x y) n :=
  ⟨⟨by omega, by omega⟩, bound_fOrderedPair (by omega) (by omega) (by omega)⟩
theorem bound_fFunctionOn {f d n : Nat} (hf : f < n) (hd : d < n) : Bound (fFunctionOn f d) n :=
  ⟨⟨⟨by omega, by omega⟩, ⟨bound_fAt (by omega) (by omega) (by omega),
    ⟨bound_fAt (by omega) (by omega) (by omega), ⟨by omega, by omega⟩⟩⟩⟩,
   ⟨⟨by omega, by omega⟩, ⟨⟨by omega, by omega⟩, bound_fOrderedPair (by omega) (by omega) (by omega)⟩⟩⟩
theorem bound_fInductive {a n : Nat} (ha : a < n) : Bound (fInductive a) n :=
  ⟨⟨bound_fEmpty (by omega), ⟨by omega, by omega⟩⟩,
   ⟨⟨by omega, by omega⟩, ⟨bound_fSucc (by omega) (by omega), ⟨by omega, by omega⟩⟩⟩⟩
theorem bound_fOmega {w n : Nat} (hw : w < n) : Bound (fOmega w) n :=
  ⟨bound_fInductive hw, ⟨bound_fInductive (by omega), ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩⟩⟩
theorem bound_fNatObject {x n : Nat} (hx : x < n) : Bound (fNatObject x) n :=
  ⟨bound_fOmega (by omega), ⟨by omega, by omega⟩⟩
theorem bound_fAdd {a b c n : Nat} (ha : a < n) (hb : b < n) (hc : c < n) : Bound (fAdd a b c) n :=
  ⟨bound_fNatObject ha, bound_fNatObject hb, bound_fNatObject hc,
   bound_fEmpty (by omega), bound_fSucc (by omega) (by omega),
   bound_fFunctionOn (by omega) (by omega), bound_fAt (by omega) (by omega) (by omega),
   bound_fAt (by omega) (by omega) (by omega),
   ⟨⟨by omega, by omega⟩, ⟨bound_fAt (by omega) (by omega) (by omega), bound_fNatObject (by omega)⟩⟩,
   ⟨⟨by omega, by omega⟩, bound_fSucc (by omega) (by omega), bound_fAt (by omega) (by omega) (by omega),
    bound_fAt (by omega) (by omega) (by omega), bound_fSucc (by omega) (by omega)⟩⟩
theorem bound_fMul {a b c n : Nat} (ha : a < n) (hb : b < n) (hc : c < n) : Bound (fMul a b c) n :=
  ⟨bound_fNatObject ha, bound_fNatObject hb, bound_fNatObject hc,
   bound_fEmpty (by omega), bound_fSucc (by omega) (by omega),
   bound_fFunctionOn (by omega) (by omega), bound_fAt (by omega) (by omega) (by omega),
   bound_fAt (by omega) (by omega) (by omega),
   ⟨⟨by omega, by omega⟩, ⟨bound_fAt (by omega) (by omega) (by omega), bound_fNatObject (by omega)⟩⟩,
   ⟨⟨by omega, by omega⟩, bound_fSucc (by omega) (by omega), bound_fAt (by omega) (by omega) (by omega),
    bound_fAt (by omega) (by omega) (by omega), bound_fAdd (by omega) (by omega) (by omega)⟩⟩

theorem eval_fNot (p : Formula) (s : Nat → V) : eval E (fNot p) s ↔ ¬ eval E p s := Iff.rfl
theorem eval_fIff (p q : Formula) (s : Nat → V) : eval E (fIff p q) s ↔ (eval E p s ↔ eval E q s) :=
  ⟨fun ⟨h1, h2⟩ => ⟨h1, h2⟩, fun h => ⟨h.mp, h.mpr⟩⟩
theorem eval_fEmpty (a : Nat) (s : Nat → V) : eval E (fEmpty a) s ↔ Empty E (s a) := Iff.rfl
theorem eval_fSucc (a b : Nat) (s : Nat → V) : eval E (fSucc a b) s ↔ Succ E (s a) (s b) :=
  ⟨fun h x => (eval_fIff _ _ _).mp (h x), fun h x => (eval_fIff _ _ _).mpr (h x)⟩
theorem eval_fPair (a b p : Nat) (s : Nat → V) : eval E (fPair a b p) s ↔ Pair E (s a) (s b) (s p) :=
  ⟨fun h x => (eval_fIff _ _ _).mp (h x), fun h x => (eval_fIff _ _ _).mpr (h x)⟩
theorem eval_fOrderedPair (a b p : Nat) (s : Nat → V) :
    eval E (fOrderedPair a b p) s ↔ OrderedPair E (s a) (s b) (s p) :=
  ⟨fun ⟨aa, ab, h1, h2, h3⟩ =>
     ⟨aa, ab, (eval_fPair _ _ _ _).mp h1, (eval_fPair _ _ _ _).mp h2, (eval_fPair _ _ _ _).mp h3⟩,
   fun ⟨aa, ab, h1, h2, h3⟩ =>
     ⟨aa, ab, (eval_fPair _ _ _ _).mpr h1, (eval_fPair _ _ _ _).mpr h2, (eval_fPair _ _ _ _).mpr h3⟩⟩
theorem eval_fAt (f x y : Nat) (s : Nat → V) : eval E (fAt f x y) s ↔ At E (s f) (s x) (s y) :=
  ⟨fun ⟨p, h1, h2⟩ => ⟨p, h1, (eval_fOrderedPair _ _ _ _).mp h2⟩,
   fun ⟨p, h1, h2⟩ => ⟨p, h1, (eval_fOrderedPair _ _ _ _).mpr h2⟩⟩
theorem eval_fFunctionOn (f d : Nat) (s : Nat → V) :
    eval E (fFunctionOn f d) s ↔ FunctionOn E (s f) (s d) := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun x hx => ?_, fun p hp => ?_⟩
    · obtain ⟨y, hy, hu⟩ := h1 x hx
      exact ⟨y, (eval_fAt _ _ _ _).mp hy, fun z hz => hu z ((eval_fAt _ _ _ _).mpr hz)⟩
    · obtain ⟨x, y, hx, hp'⟩ := h2 p hp
      exact ⟨x, y, hx, (eval_fOrderedPair _ _ _ _).mp hp'⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun x hx => ?_, fun p hp => ?_⟩
    · obtain ⟨y, hy, hu⟩ := h1 x hx
      exact ⟨y, (eval_fAt _ _ _ _).mpr hy, fun z hz => hu z ((eval_fAt _ _ _ _).mp hz)⟩
    · obtain ⟨x, y, hx, hp'⟩ := h2 p hp
      exact ⟨x, y, hx, (eval_fOrderedPair _ _ _ _).mpr hp'⟩
theorem eval_fInductive (a : Nat) (s : Nat → V) : eval E (fInductive a) s ↔ Inductive E (s a) :=
  ⟨fun ⟨⟨z, hz, hza⟩, hs⟩ =>
     ⟨⟨z, hz, hza⟩, fun x hx => let ⟨y, hy, hya⟩ := hs x hx; ⟨y, (eval_fSucc _ _ _).mp hy, hya⟩⟩,
   fun ⟨⟨z, hz, hza⟩, hs⟩ =>
     ⟨⟨z, hz, hza⟩, fun x hx => let ⟨y, hy, hya⟩ := hs x hx; ⟨y, (eval_fSucc _ _ _).mpr hy, hya⟩⟩⟩
theorem eval_fOmega (w : Nat) (s : Nat → V) : eval E (fOmega w) s ↔ Omega E (s w) :=
  ⟨fun ⟨hw, hm⟩ => ⟨(eval_fInductive _ _).mp hw, fun a ha x hx => hm a ((eval_fInductive _ _).mpr ha) x hx⟩,
   fun ⟨hw, hm⟩ => ⟨(eval_fInductive _ _).mpr hw, fun a ha x hx => hm a ((eval_fInductive _ _).mp ha) x hx⟩⟩
theorem eval_fNatObject (x : Nat) (s : Nat → V) : eval E (fNatObject x) s ↔ NatObject E (s x) :=
  ⟨fun ⟨w, hw, hxw⟩ => ⟨w, (eval_fOmega _ _).mp hw, hxw⟩,
   fun ⟨w, hw, hxw⟩ => ⟨w, (eval_fOmega _ _).mpr hw, hxw⟩⟩
theorem eval_fAdd (a b c : Nat) (s : Nat → V) : eval E (fAdd a b c) s ↔ Add E (s a) (s b) (s c) := by
  constructor
  · rintro ⟨ha, hb, hc, z, dom, f, hz, hdom, hfun, hf0, hfb, hnat, hstep⟩
    refine ⟨(eval_fNatObject _ _).mp ha, (eval_fNatObject _ _).mp hb, (eval_fNatObject _ _).mp hc,
      z, dom, f, hz, (eval_fSucc _ _ _).mp hdom, (eval_fFunctionOn _ _ _).mp hfun,
      (eval_fAt _ _ _ _).mp hf0, (eval_fAt _ _ _ _).mp hfb,
      fun i x hi hfx => (eval_fNatObject _ _).mp (hnat i x hi ((eval_fAt _ _ _ _).mpr hfx)),
      fun i hi => let ⟨j, x, y, h1, h2, h3, h4⟩ := hstep i hi
        ⟨j, x, y, (eval_fSucc _ _ _).mp h1, (eval_fAt _ _ _ _).mp h2,
         (eval_fAt _ _ _ _).mp h3, (eval_fSucc _ _ _).mp h4⟩⟩
  · rintro ⟨ha, hb, hc, z, dom, f, hz, hdom, hfun, hf0, hfb, hnat, hstep⟩
    refine ⟨(eval_fNatObject _ _).mpr ha, (eval_fNatObject _ _).mpr hb, (eval_fNatObject _ _).mpr hc,
      z, dom, f, hz, (eval_fSucc _ _ _).mpr hdom, (eval_fFunctionOn _ _ _).mpr hfun,
      (eval_fAt _ _ _ _).mpr hf0, (eval_fAt _ _ _ _).mpr hfb,
      fun i x hi hfx => (eval_fNatObject _ _).mpr (hnat i x hi ((eval_fAt _ _ _ _).mp hfx)),
      fun i hi => let ⟨j, x, y, h1, h2, h3, h4⟩ := hstep i hi
        ⟨j, x, y, (eval_fSucc _ _ _).mpr h1, (eval_fAt _ _ _ _).mpr h2,
         (eval_fAt _ _ _ _).mpr h3, (eval_fSucc _ _ _).mpr h4⟩⟩
theorem eval_fMul (a b c : Nat) (s : Nat → V) : eval E (fMul a b c) s ↔ Mul E (s a) (s b) (s c) := by
  constructor
  · rintro ⟨ha, hb, hc, z, dom, f, hz, hdom, hfun, hf0, hfb, hnat, hstep⟩
    refine ⟨(eval_fNatObject _ _).mp ha, (eval_fNatObject _ _).mp hb, (eval_fNatObject _ _).mp hc,
      z, dom, f, hz, (eval_fSucc _ _ _).mp hdom, (eval_fFunctionOn _ _ _).mp hfun,
      (eval_fAt _ _ _ _).mp hf0, (eval_fAt _ _ _ _).mp hfb,
      fun i x hi hfx => (eval_fNatObject _ _).mp (hnat i x hi ((eval_fAt _ _ _ _).mpr hfx)),
      fun i hi => let ⟨j, x, y, h1, h2, h3, h4⟩ := hstep i hi
        ⟨j, x, y, (eval_fSucc _ _ _).mp h1, (eval_fAt _ _ _ _).mp h2,
         (eval_fAt _ _ _ _).mp h3, (eval_fAdd _ _ _ _).mp h4⟩⟩
  · rintro ⟨ha, hb, hc, z, dom, f, hz, hdom, hfun, hf0, hfb, hnat, hstep⟩
    refine ⟨(eval_fNatObject _ _).mpr ha, (eval_fNatObject _ _).mpr hb, (eval_fNatObject _ _).mpr hc,
      z, dom, f, hz, (eval_fSucc _ _ _).mpr hdom, (eval_fFunctionOn _ _ _).mpr hfun,
      (eval_fAt _ _ _ _).mpr hf0, (eval_fAt _ _ _ _).mpr hfb,
      fun i x hi hfx => (eval_fNatObject _ _).mpr (hnat i x hi ((eval_fAt _ _ _ _).mp hfx)),
      fun i hi => let ⟨j, x, y, h1, h2, h3, h4⟩ := hstep i hi
        ⟨j, x, y, (eval_fSucc _ _ _).mpr h1, (eval_fAt _ _ _ _).mpr h2,
         (eval_fAt _ _ _ _).mpr h3, (eval_fAdd _ _ _ _).mpr h4⟩⟩

/-! ### Part 2: Order, Succ, Add, Mul inside any ZF Model -/

theorem nat_zero (hM : Model E) (hNE : Nonempty V) {z : V} (hz : Empty E z) : NatObject E z := by
  obtain ⟨w, hw⟩ := ax_omega hM hNE
  obtain ⟨z', hz', hz'w⟩ := hw.1.1
  have : z = z' := empty_unique hM hNE hz hz'
  subst this
  exact ⟨w, hw, hz'w⟩

theorem nat_succ (hM : Model E) (hNE : Nonempty V) {x y : V}
    (hx : NatObject E x) (hxy : Succ E x y) : NatObject E y := by
  rcases hx with ⟨w, hw, hxw⟩
  obtain ⟨y', huy', hy'w⟩ := hw.1.2 x hxw
  have : y = y' := succ_unique hM hNE hxy huy'
  subst this
  exact ⟨w, hw, hy'w⟩

theorem nat_mem_is_nat (hM : Model E) (hNE : Nonempty V) :
    ∀ x, NatObject E x → ∀ y, E y x → NatObject E y := by
  let body : Formula := .all (.imp (.mem 0 1) (fNatObject 0))
  have hB : Bound body 1 := ⟨⟨by omega, by omega⟩, bound_fNatObject (by omega)⟩
  have h := omega_induction hM hNE 0 body hB (fun _ => Classical.choice hNE)
    (fun z hz y hy => False.elim (hz y hy))
    (fun x y hx hxy ih u hu => by
      rcases (hxy u).mp hu with hux | rfl
      · exact (eval_fNatObject _ _).mpr (ih u hux |> (eval_fNatObject _ _).mp)
      · exact (eval_fNatObject _ _).mpr hx)
  intro x hx y hy
  exact (eval_fNatObject _ _).mp (h x hx y hy)

theorem nat_lt_trans (hM : Model E) (hNE : Nonempty V) :
    ∀ z, NatObject E z → ∀ x y, E x y → E y z → E x z := by
  let body : Formula := .all (.all (.imp (.mem 1 0) (.imp (.mem 0 2) (.mem 1 2))))
  have hB : Bound body 1 := ⟨⟨by omega, by omega⟩, ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩⟩
  have h := omega_induction hM hNE 0 body hB (fun _ => Classical.choice hNE)
    (fun z hz x y _ hyz => False.elim (hz y hyz))
    (fun z z' _ hzz' ih x y hxy hyz' => by
      rcases (hzz' y).mp hyz' with hyz | rfl
      · exact (hzz' x).mpr (Or.inl (ih x y hxy hyz))
      · exact (hzz' x).mpr (Or.inl hxy))
  exact h

theorem nat_zero_le (hM : Model E) (hNE : Nonempty V) {z : V} (hz : Empty E z) :
    ∀ x, NatObject E x → z = x ∨ E z x := by
  let body : Formula := .or (.eq 1 0) (.mem 1 0)
  have hB : Bound body 2 := ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  exact omega_induction hM hNE 1 body hB (fun _ => z)
    (fun z' hz' => Or.inl (empty_unique hM hNE hz hz'))
    (fun x y _ hxy ih => by
      dsimp only [body, eval, pushValue] at ih ⊢
      rcases ih with hzx | hzx
      · exact Or.inr ((hxy z).mpr (Or.inr hzx))
      · exact Or.inr ((hxy z).mpr (Or.inl hzx)))

theorem nat_succ_le_iff (hM : Model E) (hNE : Nonempty V) {x x' : V}
    (_hx : NatObject E x) (hxx' : Succ E x x') :
    ∀ y, NatObject E y → (E x y ↔ x' = y ∨ E x' y) := by
  let body : Formula := fIff (.mem 1 0) (.or (.eq 2 0) (.mem 2 0))
  have hB : Bound body 3 :=
    bound_fIff ⟨by omega, by omega⟩ ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  let env : Nat → V := fun i => if i = 0 then x else x'
  have h := omega_induction hM hNE 2 body hB env
    (fun z hz => by
      apply (eval_fIff _ _ _).mpr
      dsimp only [eval, pushValue, env]
      constructor
      · intro hxz; exact False.elim (hz x hxz)
      · rintro (heq | hx'z)
        · exact False.elim (hz x (heq ▸ (hxx' x).mpr (Or.inr rfl)))
        · exact False.elim (hz x' hx'z))
    (fun y y' hy hyy' ih => by
      have ih' := (eval_fIff _ _ _).mp ih
      apply (eval_fIff _ _ _).mpr
      dsimp only [eval, pushValue, env] at ih' ⊢
      constructor
      · intro hxy'
        rcases (hyy' x).mp hxy' with hxy | hxy
        · rcases ih'.mp hxy with heq | hx'y
          · exact Or.inr ((hyy' x').mpr (Or.inr heq))
          · exact Or.inr ((hyy' x').mpr (Or.inl hx'y))
        · exact Or.inl (succ_unique hM hNE hxx' (hxy ▸ hyy'))
      · rintro (heq | hx'y')
        · exact heq ▸ (hxx' x).mpr (Or.inr rfl)
        · rcases (hyy' x').mp hx'y' with hx'y | heq
          · exact (hyy' x).mpr (Or.inl (ih'.mpr (Or.inr hx'y)))
          · exact (hyy' x).mpr (Or.inl (ih'.mpr (Or.inl heq))))
  intro y hy
  exact (eval_fIff _ _ _).mp (h y hy)

theorem nat_trichotomy (hM : Model E) (hNE : Nonempty V) :
    ∀ x, NatObject E x → ∀ y, NatObject E y → E x y ∨ x = y ∨ E y x := by
  intro x hx
  let body : Formula := .or (.mem 1 0) (.or (.eq 1 0) (.mem 0 1))
  have hB : Bound body 2 := ⟨⟨by omega, by omega⟩, ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩⟩
  exact omega_induction hM hNE 1 body hB (fun _ => x)
    (fun z hz => by
      dsimp only [body, eval, pushValue]
      rcases nat_zero_le hM hNE hz x hx with hzx | hzx
      · exact Or.inr (Or.inl hzx.symm)
      · exact Or.inr (Or.inr hzx))
    (fun y y' hy hyy' ih => by
      dsimp only [body, eval, pushValue] at ih ⊢
      rcases ih with hxy | hxy | hyx
      · exact Or.inl ((hyy' x).mpr (Or.inl hxy))
      · exact Or.inl ((hyy' x).mpr (Or.inr hxy))
      · rcases (nat_succ_le_iff hM hNE hy hyy' x hx).mp hyx with hy'x | hy'x
        · exact Or.inr (Or.inl hy'x.symm)
        · exact Or.inr (Or.inr hy'x))

theorem succ_inj (hM : Model E) (hNE : Nonempty V) {x y z : V}
    (hx : NatObject E x) (hy : NatObject E y) (hxz : Succ E x z) (hyz : Succ E y z) : x = y := by
  rcases nat_trichotomy hM hNE x hx y hy with hxy | hxy | hyx
  · have hyz' : E y z := (hyz y).mpr (Or.inr rfl)
    rcases (hxz y).mp hyz' with hyx | hyx
    · exact False.elim (mem_asymm hM hNE hxy hyx)
    · exact False.elim (mem_irrefl hM hNE x (hyx ▸ hxy))
  · exact hxy
  · have hxz' : E x z := (hxz x).mpr (Or.inr rfl)
    rcases (hyz x).mp hxz' with hxy | hxy
    · exact False.elim (mem_asymm hM hNE hyx hxy)
    · exact False.elim (mem_irrefl hM hNE y (hxy ▸ hyx))

theorem bound_rename {f : Formula} {k m : Nat} {σ : Nat → Nat}
    (hf : Bound f k) (hσ : ∀ i < k, σ i < m) : Bound (rename σ f) m := by
  induction f generalizing k m σ with
  | bot => trivial
  | mem i j => exact ⟨hσ i hf.1, hσ j hf.2⟩
  | eq i j => exact ⟨hσ i hf.1, hσ j hf.2⟩
  | and p q ihp ihq => exact ⟨ihp hf.1 hσ, ihq hf.2 hσ⟩
  | or p q ihp ihq => exact ⟨ihp hf.1 hσ, ihq hf.2 hσ⟩
  | imp p q ihp ihq => exact ⟨ihp hf.1 hσ, ihq hf.2 hσ⟩
  | all p ihp =>
    exact ihp hf (fun i hi => by
      cases i with
      | zero => exact Nat.zero_lt_succ m
      | succ j => exact Nat.succ_lt_succ (hσ j (Nat.lt_of_succ_lt_succ hi)))
  | ex p ihp =>
    exact ihp hf (fun i hi => by
      cases i with
      | zero => exact Nat.zero_lt_succ m
      | succ j => exact Nat.succ_lt_succ (hσ j (Nat.lt_of_succ_lt_succ hi)))

theorem omega_strong_induction (hM : Model E) (hNE : Nonempty V) (n : Nat) (body : Formula)
    (hB : Bound body (n + 1)) (env : Nat → V)
    (hstep : ∀ x, NatObject E x →
      (∀ y, E y x → eval E body (pushValue env y)) → eval E body (pushValue env x)) :
    ∀ x, NatObject E x → eval E body (pushValue env x) := by
  let qBody : Formula := .all (.imp (.mem 0 1) (rename (fun i => if i = 0 then 0 else i + 1) body))
  have hB' : Bound (rename (fun i => if i = 0 then 0 else i + 1) body) (n + 2) :=
    bound_rename hB (fun i hi => by split <;> omega)
  have hqB : Bound qBody (n + 1) := ⟨⟨by omega, by omega⟩, hB'⟩
  have hRen : ∀ x y, eval E (rename (fun i => if i = 0 then 0 else i + 1) body)
      (pushValue (pushValue env x) y) ↔ eval E body (pushValue env y) := by
    intro x y
    rw [eval_rename]
    apply eval_congr_bound E body (n + 1) _ _ hB
    intro i _
    cases i <;> rfl
  have hQ : ∀ x, NatObject E x → eval E qBody (pushValue env x) :=
    omega_induction hM hNE n qBody hqB env
      (fun z hz y hy => False.elim (hz y hy))
      (fun x x' hx hxx' ih y hy => by
        apply (hRen x' y).mpr
        rcases (hxx' y).mp hy with hyx | hyx
        · exact (hRen x y).mp (ih y hyx)
        · rw [hyx]
          exact hstep x hx (fun u hu => (hRen x u).mp (ih u hu)))
  intro x hx
  obtain ⟨x', hxx'⟩ := exists_succ hM hNE x
  exact (hRen x' x).mp (hQ x' (nat_succ hM hNE hx hxx') x ((hxx' x).mpr (Or.inr rfl)))

/-! ### Part 3A: Add, Mul totality/functionality and Arithmetic Laws -/

theorem functionOn_singleton (hM : Model E) (hNE : Nonempty V) {z dom a : V}
    (hz : Empty E z) (hdom : Succ E z dom) :
    ∃ f, FunctionOn E f dom ∧ At E f z a ∧ ∀ x y, At E f x y → x = z ∧ y = a := by
  obtain ⟨p, hp⟩ := exists_orderedPair hM hNE z a
  obtain ⟨f, hf⟩ := ax_pair hM hNE p p
  have hAt : ∀ x y, At E f x y ↔ x = z ∧ y = a := by
    intro x y
    constructor
    · rintro ⟨q, hqf, hq⟩
      rcases (hf q).mp hqf with rfl | rfl
      · exact orderedPair_inj hq hp
      · exact orderedPair_inj hq hp
    · rintro ⟨rfl, rfl⟩
      exact ⟨p, (hf p).mpr (Or.inl rfl), hp⟩
  refine ⟨f, ⟨?_, ?_⟩, (hAt z a).mpr ⟨rfl, rfl⟩, fun x y h => (hAt x y).mp h⟩
  · intro x hx
    rcases (hdom x).mp hx with hxz | rfl
    · exact False.elim (hz x hxz)
    · exact ⟨a, (hAt x a).mpr ⟨rfl, rfl⟩, fun w hw => ((hAt x w).mp hw).2⟩
  · intro q hq
    rcases (hf q).mp hq with rfl | rfl
    · exact ⟨z, a, (hdom z).mpr (Or.inr rfl), hp⟩
    · exact ⟨z, a, (hdom z).mpr (Or.inr rfl), hp⟩

theorem functionOn_extend (hM : Model E) (hNE : Nonempty V) {f dom dom' y : V}
    (hfun : FunctionOn E f dom) (hdom' : Succ E dom dom') :
    ∃ f', FunctionOn E f' dom' ∧
      (∀ x w, At E f' x w ↔ At E f x w ∨ (x = dom ∧ w = y)) := by
  obtain ⟨p, hp⟩ := exists_orderedPair hM hNE dom y
  obtain ⟨f', hf'⟩ := exists_insert hM hNE f p
  have hAt : ∀ x w, At E f' x w ↔ At E f x w ∨ (x = dom ∧ w = y) := by
    intro x w
    constructor
    · rintro ⟨q, hqf', hq⟩
      rcases (hf' q).mp hqf' with hqf | rfl
      · exact Or.inl ⟨q, hqf, hq⟩
      · exact Or.inr (orderedPair_inj hq hp)
    · rintro (⟨q, hqf, hq⟩ | ⟨rfl, rfl⟩)
      · exact ⟨q, (hf' q).mpr (Or.inl hqf), hq⟩
      · exact ⟨p, (hf' p).mpr (Or.inr rfl), hp⟩
  refine ⟨f', ⟨?_, ?_⟩, hAt⟩
  · intro x hx
    rcases (hdom' x).mp hx with hxdom | hxeq
    · obtain ⟨w, hfw, huniq⟩ := hfun.1 x hxdom
      refine ⟨w, (hAt x w).mpr (Or.inl hfw), fun z hz => ?_⟩
      rcases (hAt x z).mp hz with hfz | ⟨hxd, _⟩
      · exact huniq z hfz
      · exact False.elim (mem_irrefl hM hNE x (hxd ▸ hxdom))
    · rw [hxeq]
      refine ⟨y, (hAt dom y).mpr (Or.inr ⟨rfl, rfl⟩), fun z hz => ?_⟩
      rcases (hAt dom z).mp hz with ⟨q, hqf, hq⟩ | ⟨_, hzy⟩
      · obtain ⟨u, v, hudom, huv⟩ := hfun.2 q hqf
        have hdu := (orderedPair_inj hq huv).1
        exact False.elim (mem_irrefl hM hNE dom (hdu ▸ hudom))
      · exact hzy
  · intro q hq
    rcases (hf' q).mp hq with hqf | rfl
    · obtain ⟨u, v, hudom, huv⟩ := hfun.2 q hqf
      exact ⟨u, v, (hdom' u).mpr (Or.inl hudom), huv⟩
    · exact ⟨dom, y, (hdom' dom).mpr (Or.inr rfl), hp⟩

theorem add_zero (hM : Model E) (hNE : Nonempty V) {a z : V}
    (ha : NatObject E a) (hz : Empty E z) : Add E a z a := by
  have hzNat : NatObject E z := nat_zero hM hNE hz
  obtain ⟨dom, hdom⟩ := exists_succ hM hNE z
  obtain ⟨f, hfun, hfza, hfat⟩ := functionOn_singleton hM hNE hz hdom
  refine ⟨ha, hzNat, ha, z, dom, f, hz, hdom, hfun, hfza, hfza, ?_, ?_⟩
  · intro i x _ hfix
    have ⟨_, hxa⟩ := hfat i x hfix
    rw [hxa]; exact ha
  · intro i hi
    exact False.elim (hz i hi)

theorem add_succ (hM : Model E) (hNE : Nonempty V) {a b b' c c' : V}
    (habc : Add E a b c) (hbb' : Succ E b b') (hcc' : Succ E c c') : Add E a b' c' := by
  rcases habc with ⟨ha, hb, hc, z, dom, f, hz, hdom, hfun, hf0, hfb, hnat, hstep⟩
  have hb' : NatObject E b' := nat_succ hM hNE hb hbb'
  have hc' : NatObject E c' := nat_succ hM hNE hc hcc'
  have hdom_eq : dom = b' := succ_unique hM hNE hdom hbb'
  subst hdom_eq
  obtain ⟨dom', hdom'⟩ := exists_succ hM hNE dom
  obtain ⟨f', hfun', hf'at⟩ := functionOn_extend hM hNE hfun hdom'
  refine ⟨ha, hb', hc', z, dom', f', hz, hdom', hfun',
    (hf'at z a).mpr (Or.inl hf0), (hf'at dom c').mpr (Or.inr ⟨rfl, rfl⟩), ?_, ?_⟩
  · intro i x _ hfix
    rcases (hf'at i x).mp hfix with hfx | ⟨_, rfl⟩
    · obtain ⟨q, hqf, hq⟩ := hfx
      obtain ⟨u, v, hudom, huv⟩ := hfun.2 q hqf
      have ⟨_, h2⟩ := orderedPair_inj hq huv
      rw [h2]
      exact hnat u v hudom ⟨q, hqf, huv⟩
    · exact hc'
  · intro i hi
    rcases (hbb' i).mp hi with hib | rfl
    · obtain ⟨j, x, y, hij, hfix, hfjy, hxy⟩ := hstep i hib
      exact ⟨j, x, y, hij, (hf'at i x).mpr (Or.inl hfix), (hf'at j y).mpr (Or.inl hfjy), hxy⟩
    · exact ⟨dom, c, c', hbb', (hf'at i c).mpr (Or.inl hfb),
        (hf'at dom c').mpr (Or.inr ⟨rfl, rfl⟩), hcc'⟩

theorem add_exists (hM : Model E) (hNE : Nonempty V) {a : V} (ha : NatObject E a) :
    ∀ b, NatObject E b → ∃ c, Add E a b c := by
  let body : Formula := .ex (fAdd 2 1 0)
  have hB : Bound body 2 := bound_fAdd (by omega) (by omega) (by omega)
  have h := omega_induction hM hNE 1 body hB (fun _ => a)
    (fun z hz => ⟨a, (eval_fAdd _ _ _ _).mpr (add_zero hM hNE ha hz)⟩)
    (fun b b' _ hbb' ih => by
      obtain ⟨c, hc⟩ := ih
      have habc : Add E a b c := (eval_fAdd _ _ _ _).mp hc
      obtain ⟨c', hcc'⟩ := exists_succ hM hNE c
      exact ⟨c', (eval_fAdd _ _ _ _).mpr (add_succ hM hNE habc hbb' hcc')⟩)
  intro b hb
  obtain ⟨c, hc⟩ := h b hb
  exact ⟨c, (eval_fAdd _ _ _ _).mp hc⟩

theorem add_unique (hM : Model E) (hNE : Nonempty V) {a b c₁ c₂ : V}
    (h1 : Add E a b c₁) (h2 : Add E a b c₂) : c₁ = c₂ := by
  rcases h1 with ⟨_, hb, _, z1, dom1, f1, hz1, hdom1, hfun1, hf10, hf1b, _, hstep1⟩
  rcases h2 with ⟨_, _, _, z2, dom2, f2, hz2, hdom2, hfun2, hf20, hf2b, _, hstep2⟩
  have hz : z1 = z2 := empty_unique hM hNE hz1 hz2
  have hdom : dom1 = dom2 := succ_unique hM hNE hdom1 hdom2
  subst hz; subst hdom
  -- Induct on i ∈ ω: i ∈ dom1 → ∀ x y, At f1 i x → At f2 i y → x = y
  let body : Formula :=
    .imp (.mem 0 1) (.all (.all (.imp (fAt 4 2 1) (.imp (fAt 5 2 0) (.eq 1 0)))))
  have hB : Bound body 4 :=
    ⟨⟨by omega, by omega⟩, ⟨bound_fAt (by omega) (by omega) (by omega),
      ⟨bound_fAt (by omega) (by omega) (by omega), ⟨by omega, by omega⟩⟩⟩⟩
  let env : Nat → V := fun k => if k = 0 then dom1 else if k = 1 then f1 else f2
  have hAgree := omega_induction hM hNE 3 body hB env
    (fun z hz _ x y hx hy => by
      have hzeq : z = z1 := empty_unique hM hNE hz hz1
      subst hzeq
      have hxa : x = a := by
        obtain ⟨w, hfw, huniq⟩ := hfun1.1 z ((hdom1 z).mpr (by
          rcases nat_zero_le hM hNE hz b hb with rfl | hzb
          · exact Or.inr rfl
          · exact Or.inl hzb))
        exact (huniq x ((eval_fAt _ _ _ _).mp hx)).trans (huniq a hf10).symm
      have hya : y = a := by
        obtain ⟨w, hfw, huniq⟩ := hfun2.1 z ((hdom1 z).mpr (by
          rcases nat_zero_le hM hNE hz b hb with rfl | hzb
          · exact Or.inr rfl
          · exact Or.inl hzb))
        exact (huniq y ((eval_fAt _ _ _ _).mp hy)).trans (huniq a hf20).symm
      exact hxa.trans hya.symm)
    (fun i j hi hij ih hjdom x y hx hy => by
      have hib : E i b := by
        rcases (hdom1 j).mp hjdom with hjb | hjb
        · exact nat_lt_trans hM hNE b hb i j ((hij i).mpr (Or.inr rfl)) hjb
        · rw [← hjb]; exact (hij i).mpr (Or.inr rfl)
      have hidom : E i dom1 := (hdom1 i).mpr (Or.inl hib)
      obtain ⟨j1, x1, y1, hij1, hf1x1, hf1y1, hx1y1⟩ := hstep1 i hib
      obtain ⟨j2, x2, y2, hij2, hf2x2, hf2y2, hx2y2⟩ := hstep2 i hib
      have hj1 : j1 = j := succ_unique hM hNE hij1 hij
      have hj2 : j2 = j := succ_unique hM hNE hij2 hij
      rw [hj1] at hf1y1
      rw [hj2] at hf2y2
      have hx12 : x1 = x2 := ih hidom x1 x2 ((eval_fAt _ _ _ _).mpr hf1x1) ((eval_fAt _ _ _ _).mpr hf2x2)
      rw [hx12] at hx1y1
      have hy12 : y1 = y2 := succ_unique hM hNE hx1y1 hx2y2
      have hxy1 : x = y1 := by
        obtain ⟨w, _, huniq⟩ := hfun1.1 j hjdom
        exact (huniq x ((eval_fAt _ _ _ _).mp hx)).trans (huniq y1 hf1y1).symm
      have hyy2 : y = y2 := by
        obtain ⟨w, _, huniq⟩ := hfun2.1 j hjdom
        exact (huniq y ((eval_fAt _ _ _ _).mp hy)).trans (huniq y2 hf2y2).symm
      exact hxy1.trans (hy12.trans hyy2.symm))
  exact hAgree b hb ((hdom1 b).mpr (Or.inr rfl)) c₁ c₂
    ((eval_fAt _ _ _ _).mpr hf1b) ((eval_fAt _ _ _ _).mpr hf2b)

theorem mul_zero (hM : Model E) (hNE : Nonempty V) {a z : V}
    (ha : NatObject E a) (hz : Empty E z) : Mul E a z z := by
  have hzNat : NatObject E z := nat_zero hM hNE hz
  obtain ⟨dom, hdom⟩ := exists_succ hM hNE z
  obtain ⟨f, hfun, hfzz, hfat⟩ := functionOn_singleton hM hNE hz hdom
  refine ⟨ha, hzNat, hzNat, z, dom, f, hz, hdom, hfun, hfzz, hfzz, ?_, ?_⟩
  · intro i x _ hfix
    have ⟨_, hxz⟩ := hfat i x hfix
    rw [hxz]; exact hzNat
  · intro i hi
    exact False.elim (hz i hi)

theorem mul_succ (hM : Model E) (hNE : Nonempty V) {a b b' c c' : V}
    (habc : Mul E a b c) (hbb' : Succ E b b') (hadd : Add E c a c') : Mul E a b' c' := by
  rcases habc with ⟨ha, hb, hc, z, dom, f, hz, hdom, hfun, hf0, hfb, hnat, hstep⟩
  have hb' : NatObject E b' := nat_succ hM hNE hb hbb'
  have hc' : NatObject E c' := hadd.2.2.1
  have hdom_eq : dom = b' := succ_unique hM hNE hdom hbb'
  subst hdom_eq
  obtain ⟨dom', hdom'⟩ := exists_succ hM hNE dom
  obtain ⟨f', hfun', hf'at⟩ := functionOn_extend hM hNE hfun hdom'
  refine ⟨ha, hb', hc', z, dom', f', hz, hdom', hfun',
    (hf'at z z).mpr (Or.inl hf0), (hf'at dom c').mpr (Or.inr ⟨rfl, rfl⟩), ?_, ?_⟩
  · intro i x _ hfix
    rcases (hf'at i x).mp hfix with hfx | ⟨_, rfl⟩
    · obtain ⟨q, hqf, hq⟩ := hfx
      obtain ⟨u, v, hudom, huv⟩ := hfun.2 q hqf
      have ⟨_, h2⟩ := orderedPair_inj hq huv
      rw [h2]
      exact hnat u v hudom ⟨q, hqf, huv⟩
    · exact hc'
  · intro i hi
    rcases (hbb' i).mp hi with hib | rfl
    · obtain ⟨j, x, y, hij, hfix, hfjy, hxy⟩ := hstep i hib
      exact ⟨j, x, y, hij, (hf'at i x).mpr (Or.inl hfix), (hf'at j y).mpr (Or.inl hfjy), hxy⟩
    · exact ⟨dom, c, c', hbb', (hf'at i c).mpr (Or.inl hfb),
        (hf'at dom c').mpr (Or.inr ⟨rfl, rfl⟩), hadd⟩

theorem mul_exists (hM : Model E) (hNE : Nonempty V) {a : V} (ha : NatObject E a) :
    ∀ b, NatObject E b → ∃ c, Mul E a b c := by
  let body : Formula := .ex (fMul 2 1 0)
  have hB : Bound body 2 := bound_fMul (by omega) (by omega) (by omega)
  have h := omega_induction hM hNE 1 body hB (fun _ => a)
    (fun z hz => ⟨z, (eval_fMul _ _ _ _).mpr (mul_zero hM hNE ha hz)⟩)
    (fun b b' _ hbb' ih => by
      obtain ⟨c, hc⟩ := ih
      have habc : Mul E a b c := (eval_fMul _ _ _ _).mp hc
      obtain ⟨c', hc'⟩ := add_exists hM hNE habc.2.2.1 a ha
      exact ⟨c', (eval_fMul _ _ _ _).mpr (mul_succ hM hNE habc hbb' hc')⟩)
  intro b hb
  obtain ⟨c, hc⟩ := h b hb
  exact ⟨c, (eval_fMul _ _ _ _).mp hc⟩

theorem mul_unique (hM : Model E) (hNE : Nonempty V) {a b c₁ c₂ : V}
    (h1 : Mul E a b c₁) (h2 : Mul E a b c₂) : c₁ = c₂ := by
  rcases h1 with ⟨_, hb, _, z1, dom1, f1, hz1, hdom1, hfun1, hf10, hf1b, _, hstep1⟩
  rcases h2 with ⟨_, _, _, z2, dom2, f2, hz2, hdom2, hfun2, hf20, hf2b, _, hstep2⟩
  have hz : z1 = z2 := empty_unique hM hNE hz1 hz2
  have hdom : dom1 = dom2 := succ_unique hM hNE hdom1 hdom2
  subst hz; subst hdom
  let body : Formula :=
    .imp (.mem 0 1) (.all (.all (.imp (fAt 4 2 1) (.imp (fAt 5 2 0) (.eq 1 0)))))
  have hB : Bound body 4 :=
    ⟨⟨by omega, by omega⟩, ⟨bound_fAt (by omega) (by omega) (by omega),
      ⟨bound_fAt (by omega) (by omega) (by omega), ⟨by omega, by omega⟩⟩⟩⟩
  let env : Nat → V := fun k => if k = 0 then dom1 else if k = 1 then f1 else f2
  have hAgree := omega_induction hM hNE 3 body hB env
    (fun z hz _ x y hx hy => by
      have hzeq : z = z1 := empty_unique hM hNE hz hz1
      subst hzeq
      have hzdom : E z dom1 := (hdom1 z).mpr (by
        rcases nat_zero_le hM hNE hz b hb with rfl | hzb
        · exact Or.inr rfl
        · exact Or.inl hzb)
      have hxz : x = z := by
        obtain ⟨w, _, huniq⟩ := hfun1.1 z hzdom
        exact (huniq x ((eval_fAt _ _ _ _).mp hx)).trans (huniq z hf10).symm
      have hyz : y = z := by
        obtain ⟨w, _, huniq⟩ := hfun2.1 z hzdom
        exact (huniq y ((eval_fAt _ _ _ _).mp hy)).trans (huniq z hf20).symm
      exact hxz.trans hyz.symm)
    (fun i j _ hij ih hjdom x y hx hy => by
      have hib : E i b := by
        rcases (hdom1 j).mp hjdom with hjb | hjb
        · exact nat_lt_trans hM hNE b hb i j ((hij i).mpr (Or.inr rfl)) hjb
        · rw [← hjb]; exact (hij i).mpr (Or.inr rfl)
      have hidom : E i dom1 := (hdom1 i).mpr (Or.inl hib)
      obtain ⟨j1, x1, y1, hij1, hf1x1, hf1y1, hx1y1⟩ := hstep1 i hib
      obtain ⟨j2, x2, y2, hij2, hf2x2, hf2y2, hx2y2⟩ := hstep2 i hib
      have hj1 : j1 = j := succ_unique hM hNE hij1 hij
      have hj2 : j2 = j := succ_unique hM hNE hij2 hij
      rw [hj1] at hf1y1
      rw [hj2] at hf2y2
      have hx12 : x1 = x2 := ih hidom x1 x2 ((eval_fAt _ _ _ _).mpr hf1x1) ((eval_fAt _ _ _ _).mpr hf2x2)
      rw [hx12] at hx1y1
      have hy12 : y1 = y2 := add_unique hM hNE hx1y1 hx2y2
      have hxy1 : x = y1 := by
        obtain ⟨w, _, huniq⟩ := hfun1.1 j hjdom
        exact (huniq x ((eval_fAt _ _ _ _).mp hx)).trans (huniq y1 hf1y1).symm
      have hyy2 : y = y2 := by
        obtain ⟨w, _, huniq⟩ := hfun2.1 j hjdom
        exact (huniq y ((eval_fAt _ _ _ _).mp hy)).trans (huniq y2 hf2y2).symm
      exact hxy1.trans (hy12.trans hyy2.symm))
  exact hAgree b hb ((hdom1 b).mpr (Or.inr rfl)) c₁ c₂
    ((eval_fAt _ _ _ _).mpr hf1b) ((eval_fAt _ _ _ _).mpr hf2b)

/-! Functional wrappers for arithmetic in a fixed ZF model -/

noncomputable def zeroV (hM : Model E) (hNE : Nonempty V) : V :=
  Classical.choose (ax_empty hM hNE)

theorem zeroV_empty (hM : Model E) (hNE : Nonempty V) : Empty E (zeroV hM hNE) :=
  Classical.choose_spec (ax_empty hM hNE)

theorem zeroV_nat (hM : Model E) (hNE : Nonempty V) : NatObject E (zeroV hM hNE) :=
  nat_zero hM hNE (zeroV_empty hM hNE)

noncomputable def succV (hM : Model E) (hNE : Nonempty V) (a : V) : V :=
  Classical.choose (exists_succ hM hNE a)

theorem succV_spec (hM : Model E) (hNE : Nonempty V) (a : V) : Succ E a (succV hM hNE a) :=
  Classical.choose_spec (exists_succ hM hNE a)

theorem succV_nat (hM : Model E) (hNE : Nonempty V) {a : V} (ha : NatObject E a) :
    NatObject E (succV hM hNE a) :=
  nat_succ hM hNE ha (succV_spec hM hNE a)

open Classical in
noncomputable def addV (hM : Model E) (hNE : Nonempty V) (a b : V) : V :=
  if h : NatObject E a ∧ NatObject E b then
    Classical.choose (add_exists hM hNE h.1 b h.2)
  else
    zeroV hM hNE

theorem addV_spec (hM : Model E) (hNE : Nonempty V) {a b : V}
    (ha : NatObject E a) (hb : NatObject E b) : Add E a b (addV hM hNE a b) := by
  classical
  unfold addV
  rw [dif_pos ⟨ha, hb⟩]
  exact Classical.choose_spec (add_exists hM hNE ha b hb)

theorem addV_nat (hM : Model E) (hNE : Nonempty V) {a b : V}
    (ha : NatObject E a) (hb : NatObject E b) : NatObject E (addV hM hNE a b) :=
  (addV_spec hM hNE ha hb).2.2.1

theorem add_iff_eq (hM : Model E) (hNE : Nonempty V) {a b c : V}
    (ha : NatObject E a) (hb : NatObject E b) : Add E a b c ↔ c = addV hM hNE a b :=
  ⟨fun h => add_unique hM hNE h (addV_spec hM hNE ha hb), fun h => h ▸ addV_spec hM hNE ha hb⟩

theorem addV_zero (hM : Model E) (hNE : Nonempty V) {a : V} (ha : NatObject E a) :
    addV hM hNE a (zeroV hM hNE) = a :=
  add_unique hM hNE (addV_spec hM hNE ha (zeroV_nat hM hNE))
    (add_zero hM hNE ha (zeroV_empty hM hNE))

theorem addV_succ (hM : Model E) (hNE : Nonempty V) {a b : V}
    (ha : NatObject E a) (hb : NatObject E b) :
    addV hM hNE a (succV hM hNE b) = succV hM hNE (addV hM hNE a b) :=
  add_unique hM hNE (addV_spec hM hNE ha (succV_nat hM hNE hb))
    (add_succ hM hNE (addV_spec hM hNE ha hb) (succV_spec hM hNE b) (succV_spec hM hNE _))

open Classical in
noncomputable def mulV (hM : Model E) (hNE : Nonempty V) (a b : V) : V :=
  if h : NatObject E a ∧ NatObject E b then
    Classical.choose (mul_exists hM hNE h.1 b h.2)
  else
    zeroV hM hNE

theorem mulV_spec (hM : Model E) (hNE : Nonempty V) {a b : V}
    (ha : NatObject E a) (hb : NatObject E b) : Mul E a b (mulV hM hNE a b) := by
  classical
  unfold mulV
  rw [dif_pos ⟨ha, hb⟩]
  exact Classical.choose_spec (mul_exists hM hNE ha b hb)

theorem mulV_nat (hM : Model E) (hNE : Nonempty V) {a b : V}
    (ha : NatObject E a) (hb : NatObject E b) : NatObject E (mulV hM hNE a b) :=
  (mulV_spec hM hNE ha hb).2.2.1

theorem mul_iff_eq (hM : Model E) (hNE : Nonempty V) {a b c : V}
    (ha : NatObject E a) (hb : NatObject E b) : Mul E a b c ↔ c = mulV hM hNE a b :=
  ⟨fun h => mul_unique hM hNE h (mulV_spec hM hNE ha hb), fun h => h ▸ mulV_spec hM hNE ha hb⟩

theorem mulV_zero (hM : Model E) (hNE : Nonempty V) {a : V} (ha : NatObject E a) :
    mulV hM hNE a (zeroV hM hNE) = zeroV hM hNE :=
  mul_unique hM hNE (mulV_spec hM hNE ha (zeroV_nat hM hNE))
    (mul_zero hM hNE ha (zeroV_empty hM hNE))

theorem mulV_succ (hM : Model E) (hNE : Nonempty V) {a b : V}
    (ha : NatObject E a) (hb : NatObject E b) :
    mulV hM hNE a (succV hM hNE b) = addV hM hNE (mulV hM hNE a b) a :=
  mul_unique hM hNE (mulV_spec hM hNE ha (succV_nat hM hNE hb))
    (mul_succ hM hNE (mulV_spec hM hNE ha hb) (succV_spec hM hNE b)
      (addV_spec hM hNE (mulV_nat hM hNE ha hb) ha))

/-! Algebraic laws on ω via omega_induction -/

theorem zero_addV (hM : Model E) (hNE : Nonempty V) :
    ∀ a, NatObject E a → addV hM hNE (zeroV hM hNE) a = a := by
  let body : Formula := fAdd 1 0 0
  have hB : Bound body 2 := bound_fAdd (by omega) (by omega) (by omega)
  have h := omega_induction hM hNE 1 body hB (fun _ => zeroV hM hNE)
    (fun z hz => by
      have : z = zeroV hM hNE := empty_unique hM hNE hz (zeroV_empty hM hNE)
      subst this
      exact (eval_fAdd _ _ _ _).mpr (add_zero hM hNE (zeroV_nat hM hNE) (zeroV_empty hM hNE)))
    (fun x y hx hxy ih => by
      have h1 : Add E (zeroV hM hNE) x x := (eval_fAdd _ _ _ _).mp ih
      exact (eval_fAdd _ _ _ _).mpr (add_succ hM hNE h1 hxy hxy))
  intro a ha
  exact (add_iff_eq hM hNE (zeroV_nat hM hNE) ha).mp ((eval_fAdd _ _ _ _).mp (h a ha)) |>.symm

theorem succ_addV (hM : Model E) (hNE : Nonempty V) {a : V} (ha : NatObject E a) :
    ∀ b, NatObject E b → addV hM hNE (succV hM hNE a) b = succV hM hNE (addV hM hNE a b) := by
  let body : Formula := .ex (.and (fAdd 2 1 0) (.ex (.and (fSucc 1 0) (fAdd 4 2 0))))
  have hB : Bound body 3 :=
    ⟨bound_fAdd (by omega) (by omega) (by omega),
     bound_fSucc (by omega) (by omega), bound_fAdd (by omega) (by omega) (by omega)⟩
  let env : Nat → V := fun i => if i = 0 then a else succV hM hNE a
  have h := omega_induction hM hNE 2 body hB env
    (fun z hz => by
      have : z = zeroV hM hNE := empty_unique hM hNE hz (zeroV_empty hM hNE)
      subst this
      refine ⟨a, (eval_fAdd _ _ _ _).mpr (add_zero hM hNE ha (zeroV_empty hM hNE)),
        succV hM hNE a, (eval_fSucc _ _ _).mpr (succV_spec hM hNE a),
        (eval_fAdd _ _ _ _).mpr (add_zero hM hNE (succV_nat hM hNE ha) (zeroV_empty hM hNE))⟩)
    (fun x y hx hxy ih => by
      rcases ih with ⟨s, hs, s', hss', hadd'⟩
      have hs' : Add E a x s := (eval_fAdd _ _ _ _).mp hs
      have hss'' : Succ E s s' := (eval_fSucc _ _ _).mp hss'
      have hadd'' : Add E (succV hM hNE a) x s' := (eval_fAdd _ _ _ _).mp hadd'
      obtain ⟨s'', hs's''⟩ := exists_succ hM hNE s'
      exact ⟨s', (eval_fAdd _ _ _ _).mpr (add_succ hM hNE hs' hxy hss''),
        s'', (eval_fSucc _ _ _).mpr hs's'',
        (eval_fAdd _ _ _ _).mpr (add_succ hM hNE hadd'' hxy hs's'')⟩)
  intro b hb
  rcases h b hb with ⟨s, hs, s', hss', hadd'⟩
  have h1 : s = addV hM hNE a b := (add_iff_eq hM hNE ha hb).mp ((eval_fAdd _ _ _ _).mp hs)
  subst h1
  have h2 : s' = succV hM hNE (addV hM hNE a b) :=
    succ_unique hM hNE ((eval_fSucc _ _ _).mp hss') (succV_spec hM hNE _)
  subst h2
  exact ((add_iff_eq hM hNE (succV_nat hM hNE ha) hb).mp ((eval_fAdd _ _ _ _).mp hadd')).symm

theorem addV_comm (hM : Model E) (hNE : Nonempty V) {a : V} (ha : NatObject E a) :
    ∀ b, NatObject E b → addV hM hNE a b = addV hM hNE b a := by
  let body : Formula := .ex (.and (fAdd 2 1 0) (fAdd 1 2 0))
  have hB : Bound body 2 := ⟨bound_fAdd (by omega) (by omega) (by omega), bound_fAdd (by omega) (by omega) (by omega)⟩
  have h := omega_induction hM hNE 1 body hB (fun _ => a)
    (fun z hz => by
      have : z = zeroV hM hNE := empty_unique hM hNE hz (zeroV_empty hM hNE)
      subst this
      refine ⟨a, (eval_fAdd _ _ _ _).mpr (add_zero hM hNE ha (zeroV_empty hM hNE)),
        (eval_fAdd _ _ _ _).mpr ?_⟩
      show Add E (zeroV hM hNE) a a
      have := addV_spec hM hNE (zeroV_nat hM hNE) ha
      rwa [zero_addV hM hNE a ha] at this)
    (fun x y hx hxy ih => by
      have hy : y = succV hM hNE x := succ_unique hM hNE hxy (succV_spec hM hNE x)
      subst hy
      rcases ih with ⟨s, h1, h2⟩
      have hs1 : s = addV hM hNE a x := (add_iff_eq hM hNE ha hx).mp ((eval_fAdd _ _ _ _).mp h1)
      have hs2 : s = addV hM hNE x a := (add_iff_eq hM hNE hx ha).mp ((eval_fAdd _ _ _ _).mp h2)
      refine ⟨succV hM hNE s, ?_, ?_⟩
      · apply (eval_fAdd _ _ _ _).mpr
        rw [hs1, ← addV_succ hM hNE ha hx]
        exact addV_spec hM hNE ha (succV_nat hM hNE hx)
      · apply (eval_fAdd _ _ _ _).mpr
        rw [hs2, ← succ_addV hM hNE hx a ha]
        exact addV_spec hM hNE (succV_nat hM hNE hx) ha)
  intro b hb
  rcases h b hb with ⟨s, h1, h2⟩
  exact ((add_iff_eq hM hNE ha hb).mp ((eval_fAdd _ _ _ _).mp h1)).symm.trans
    ((add_iff_eq hM hNE hb ha).mp ((eval_fAdd _ _ _ _).mp h2))

theorem addV_assoc (hM : Model E) (hNE : Nonempty V) {a b : V}
    (ha : NatObject E a) (hb : NatObject E b) :
    ∀ c, NatObject E c → addV hM hNE (addV hM hNE a b) c = addV hM hNE a (addV hM hNE b c) := by
  let body : Formula :=
    .ex (.ex (.ex (.and (fAdd 4 5 2) (.and (fAdd 5 3 1) (.and (fAdd 2 3 0) (fAdd 4 1 0))))))
  have hB : Bound body 3 :=
    ⟨bound_fAdd (by omega) (by omega) (by omega),
     bound_fAdd (by omega) (by omega) (by omega),
     bound_fAdd (by omega) (by omega) (by omega),
     bound_fAdd (by omega) (by omega) (by omega)⟩
  let env : Nat → V := fun i => if i = 0 then a else b
  have h := omega_induction hM hNE 2 body hB env
    (fun z hz => by
      have : z = zeroV hM hNE := empty_unique hM hNE hz (zeroV_empty hM hNE)
      subst this
      refine ⟨addV hM hNE a b, b, addV hM hNE a b,
        (eval_fAdd _ _ _ _).mpr (addV_spec hM hNE ha hb),
        (eval_fAdd _ _ _ _).mpr (add_zero hM hNE hb (zeroV_empty hM hNE)),
        (eval_fAdd _ _ _ _).mpr (add_zero hM hNE (addV_nat hM hNE ha hb) (zeroV_empty hM hNE)),
        (eval_fAdd _ _ _ _).mpr (addV_spec hM hNE ha hb)⟩)
    (fun c c' hc hcc' ih => by
      have hc' : c' = succV hM hNE c := succ_unique hM hNE hcc' (succV_spec hM hNE c)
      subst hc'
      rcases ih with ⟨ab, bc, tot, hab, hbc, h1, h2⟩
      have hab' : ab = addV hM hNE a b := (add_iff_eq hM hNE ha hb).mp ((eval_fAdd _ _ _ _).mp hab)
      have hbc' : bc = addV hM hNE b c := (add_iff_eq hM hNE hb hc).mp ((eval_fAdd _ _ _ _).mp hbc)
      have h1' : tot = addV hM hNE ab c := (add_iff_eq hM hNE (hab' ▸ addV_nat hM hNE ha hb) hc).mp ((eval_fAdd _ _ _ _).mp h1)
      have h2' : tot = addV hM hNE a bc := (add_iff_eq hM hNE ha (hbc' ▸ addV_nat hM hNE hb hc)).mp ((eval_fAdd _ _ _ _).mp h2)
      subst hab'; subst hbc'
      refine ⟨addV hM hNE a b, succV hM hNE (addV hM hNE b c), succV hM hNE tot,
        (eval_fAdd _ _ _ _).mpr (addV_spec hM hNE ha hb),
        (eval_fAdd _ _ _ _).mpr (by
          show Add E b (succV hM hNE c) (succV hM hNE (addV hM hNE b c))
          rw [← addV_succ hM hNE hb hc]; exact addV_spec hM hNE hb (succV_nat hM hNE hc)),
        (eval_fAdd _ _ _ _).mpr (by
          show Add E (addV hM hNE a b) (succV hM hNE c) (succV hM hNE tot)
          rw [h1', ← addV_succ hM hNE (addV_nat hM hNE ha hb) hc]
          exact addV_spec hM hNE (addV_nat hM hNE ha hb) (succV_nat hM hNE hc)),
        (eval_fAdd _ _ _ _).mpr (by
          show Add E a (succV hM hNE (addV hM hNE b c)) (succV hM hNE tot)
          rw [h2', ← addV_succ hM hNE ha (addV_nat hM hNE hb hc)]
          exact addV_spec hM hNE ha (succV_nat hM hNE (addV_nat hM hNE hb hc)))⟩)
  intro c hc
  rcases h c hc with ⟨ab, bc, tot, hab, hbc, h1, h2⟩
  have hab' : ab = addV hM hNE a b := (add_iff_eq hM hNE ha hb).mp ((eval_fAdd _ _ _ _).mp hab)
  have hbc' : bc = addV hM hNE b c := (add_iff_eq hM hNE hb hc).mp ((eval_fAdd _ _ _ _).mp hbc)
  subst hab'; subst hbc'
  exact ((add_iff_eq hM hNE (addV_nat hM hNE ha hb) hc).mp ((eval_fAdd _ _ _ _).mp h1)).symm.trans
    ((add_iff_eq hM hNE ha (addV_nat hM hNE hb hc)).mp ((eval_fAdd _ _ _ _).mp h2))

theorem addV_cancel_right (hM : Model E) (hNE : Nonempty V) {a b : V}
    (ha : NatObject E a) (hb : NatObject E b) :
    ∀ c, NatObject E c → addV hM hNE a c = addV hM hNE b c → a = b := by
  let body : Formula := .imp (.ex (.and (fAdd 2 1 0) (fAdd 3 1 0))) (.eq 1 2)
  have hB : Bound body 3 :=
    ⟨⟨bound_fAdd (by omega) (by omega) (by omega), bound_fAdd (by omega) (by omega) (by omega)⟩,
     ⟨by omega, by omega⟩⟩
  let env : Nat → V := fun i => if i = 0 then a else b
  have h := omega_induction hM hNE 2 body hB env
    (fun z hz ⟨s, h1, h2⟩ => by
      have : z = zeroV hM hNE := empty_unique hM hNE hz (zeroV_empty hM hNE)
      subst this
      have ha1 := (add_iff_eq hM hNE ha (zeroV_nat hM hNE)).mp ((eval_fAdd _ _ _ _).mp h1)
      have hb1 := (add_iff_eq hM hNE hb (zeroV_nat hM hNE)).mp ((eval_fAdd _ _ _ _).mp h2)
      rw [addV_zero hM hNE ha] at ha1
      rw [addV_zero hM hNE hb] at hb1
      exact ha1.symm.trans hb1)
    (fun c c' hc hcc' ih ⟨s, h1, h2⟩ => by
      have hc' : c' = succV hM hNE c := succ_unique hM hNE hcc' (succV_spec hM hNE c)
      subst hc'
      have h1' := (add_iff_eq hM hNE ha (succV_nat hM hNE hc)).mp ((eval_fAdd _ _ _ _).mp h1)
      have h2' := (add_iff_eq hM hNE hb (succV_nat hM hNE hc)).mp ((eval_fAdd _ _ _ _).mp h2)
      rw [addV_succ hM hNE ha hc] at h1'
      rw [addV_succ hM hNE hb hc] at h2'
      have heq : addV hM hNE a c = addV hM hNE b c :=
        succ_inj hM hNE (addV_nat hM hNE ha hc) (addV_nat hM hNE hb hc)
          (succV_spec hM hNE _) (h1'.symm.trans h2' ▸ succV_spec hM hNE _)
      exact ih ⟨addV hM hNE a c, (eval_fAdd _ _ _ _).mpr (addV_spec hM hNE ha hc),
        (eval_fAdd _ _ _ _).mpr (heq ▸ addV_spec hM hNE hb hc)⟩)
  intro c hc heq
  exact h c hc ⟨addV hM hNE a c, (eval_fAdd _ _ _ _).mpr (addV_spec hM hNE ha hc),
    (eval_fAdd _ _ _ _).mpr (heq ▸ addV_spec hM hNE hb hc)⟩

theorem addV_left_distrib (hM : Model E) (hNE : Nonempty V) {a b : V}
    (ha : NatObject E a) (hb : NatObject E b) :
    ∀ c, NatObject E c → mulV hM hNE a (addV hM hNE b c) = addV hM hNE (mulV hM hNE a b) (mulV hM hNE a c) := by
  let body : Formula :=
    .ex (.ex (.ex (.ex (.and (fAdd 6 4 3) (.and (fMul 5 6 2) (.and (fMul 5 4 1)
      (.and (fMul 5 3 0) (fAdd 2 1 0))))))))
  have hB : Bound body 3 :=
    ⟨bound_fAdd (by omega) (by omega) (by omega),
     bound_fMul (by omega) (by omega) (by omega),
     bound_fMul (by omega) (by omega) (by omega),
     bound_fMul (by omega) (by omega) (by omega),
     bound_fAdd (by omega) (by omega) (by omega)⟩
  let env : Nat → V := fun i => if i = 0 then a else b
  have h := omega_induction hM hNE 2 body hB env
    (fun z hz => by
      have : z = zeroV hM hNE := empty_unique hM hNE hz (zeroV_empty hM hNE)
      subst this
      refine ⟨b, mulV hM hNE a b, zeroV hM hNE, mulV hM hNE a b,
        (eval_fAdd _ _ _ _).mpr (add_zero hM hNE hb (zeroV_empty hM hNE)),
        (eval_fMul _ _ _ _).mpr (mulV_spec hM hNE ha hb),
        (eval_fMul _ _ _ _).mpr (mul_zero hM hNE ha (zeroV_empty hM hNE)),
        (eval_fMul _ _ _ _).mpr (mulV_spec hM hNE ha hb),
        (eval_fAdd _ _ _ _).mpr (add_zero hM hNE (mulV_nat hM hNE ha hb) (zeroV_empty hM hNE))⟩)
    (fun c c' hc hcc' ih => by
      have hc' : c' = succV hM hNE c := succ_unique hM hNE hcc' (succV_spec hM hNE c)
      subst hc'
      rcases ih with ⟨bc, ab, ac, tot, hbc, hab, hac, h1, h2⟩
      have hbc' : bc = addV hM hNE b c := (add_iff_eq hM hNE hb hc).mp ((eval_fAdd _ _ _ _).mp hbc)
      have hab' : ab = mulV hM hNE a b := (mul_iff_eq hM hNE ha hb).mp ((eval_fMul _ _ _ _).mp hab)
      have hac' : ac = mulV hM hNE a c := (mul_iff_eq hM hNE ha hc).mp ((eval_fMul _ _ _ _).mp hac)
      have h1' : tot = mulV hM hNE a bc := (mul_iff_eq hM hNE ha (hbc' ▸ addV_nat hM hNE hb hc)).mp ((eval_fMul _ _ _ _).mp h1)
      have h2' : tot = addV hM hNE ab ac := (add_iff_eq hM hNE (hab' ▸ mulV_nat hM hNE ha hb) (hac' ▸ mulV_nat hM hNE ha hc)).mp ((eval_fAdd _ _ _ _).mp h2)
      subst hbc'; subst hab'; subst hac'
      have hEq : addV hM hNE (mulV hM hNE a (addV hM hNE b c)) a =
          addV hM hNE (mulV hM hNE a b) (addV hM hNE (mulV hM hNE a c) a) := by
        rw [← h1', h2', addV_assoc hM hNE (mulV_nat hM hNE ha hb) (mulV_nat hM hNE ha hc) a ha]
      refine ⟨succV hM hNE (addV hM hNE b c), mulV hM hNE a b, addV hM hNE (mulV hM hNE a c) a,
        addV hM hNE (mulV hM hNE a (addV hM hNE b c)) a,
        (eval_fAdd _ _ _ _).mpr (addV_succ hM hNE hb hc ▸ addV_spec hM hNE hb (succV_nat hM hNE hc)),
        (eval_fMul _ _ _ _).mpr (mulV_spec hM hNE ha hb),
        (eval_fMul _ _ _ _).mpr (mulV_succ hM hNE ha hc ▸ mulV_spec hM hNE ha (succV_nat hM hNE hc)),
        (eval_fMul _ _ _ _).mpr (mulV_succ hM hNE ha (addV_nat hM hNE hb hc) ▸ mulV_spec hM hNE ha (succV_nat hM hNE (addV_nat hM hNE hb hc))),
        (eval_fAdd _ _ _ _).mpr (hEq ▸ addV_spec hM hNE (mulV_nat hM hNE ha hb) (addV_nat hM hNE (mulV_nat hM hNE ha hc) ha))⟩)
  intro c hc
  rcases h c hc with ⟨bc, ab, ac, tot, hbc, hab, hac, h1, h2⟩
  have hbc' : bc = addV hM hNE b c := (add_iff_eq hM hNE hb hc).mp ((eval_fAdd _ _ _ _).mp hbc)
  have hab' : ab = mulV hM hNE a b := (mul_iff_eq hM hNE ha hb).mp ((eval_fMul _ _ _ _).mp hab)
  have hac' : ac = mulV hM hNE a c := (mul_iff_eq hM hNE ha hc).mp ((eval_fMul _ _ _ _).mp hac)
  subst hbc'; subst hab'; subst hac'
  exact ((mul_iff_eq hM hNE ha (addV_nat hM hNE hb hc)).mp ((eval_fMul _ _ _ _).mp h1)).symm.trans
    ((add_iff_eq hM hNE (mulV_nat hM hNE ha hb) (mulV_nat hM hNE ha hc)).mp ((eval_fAdd _ _ _ _).mp h2))

theorem zero_mulV (hM : Model E) (hNE : Nonempty V) :
    ∀ b, NatObject E b → mulV hM hNE (zeroV hM hNE) b = zeroV hM hNE := by
  let body : Formula := fMul 1 0 1
  have hB : Bound body 2 := bound_fMul (by omega) (by omega) (by omega)
  have h := omega_induction hM hNE 1 body hB (fun _ => zeroV hM hNE)
    (fun z hz => by
      have : z = zeroV hM hNE := empty_unique hM hNE hz (zeroV_empty hM hNE)
      subst this
      exact (eval_fMul _ _ _ _).mpr (mul_zero hM hNE (zeroV_nat hM hNE) (zeroV_empty hM hNE)))
    (fun b b' hb hbb' ih => by
      have h1 := (eval_fMul _ _ _ _).mp ih
      exact (eval_fMul _ _ _ _).mpr (mul_succ hM hNE h1 hbb' (add_zero hM hNE (zeroV_nat hM hNE) (zeroV_empty hM hNE))))
  intro b hb
  exact ((mul_iff_eq hM hNE (zeroV_nat hM hNE) hb).mp ((eval_fMul _ _ _ _).mp (h b hb))).symm

theorem succ_mulV (hM : Model E) (hNE : Nonempty V) {a : V} (ha : NatObject E a) :
    ∀ b, NatObject E b → mulV hM hNE (succV hM hNE a) b = addV hM hNE (mulV hM hNE a b) b := by
  let body : Formula := .ex (.ex (.and (fMul 3 2 1) (.and (fAdd 1 2 0) (fMul 4 2 0))))
  have hB : Bound body 3 :=
    ⟨bound_fMul (by omega) (by omega) (by omega),
     bound_fAdd (by omega) (by omega) (by omega), bound_fMul (by omega) (by omega) (by omega)⟩
  let env : Nat → V := fun i => if i = 0 then a else succV hM hNE a
  have h := omega_induction hM hNE 2 body hB env
    (fun z hz => by
      have : z = zeroV hM hNE := empty_unique hM hNE hz (zeroV_empty hM hNE)
      subst this
      refine ⟨zeroV hM hNE, zeroV hM hNE,
        (eval_fMul _ _ _ _).mpr (mul_zero hM hNE ha (zeroV_empty hM hNE)),
        (eval_fAdd _ _ _ _).mpr (add_zero hM hNE (zeroV_nat hM hNE) (zeroV_empty hM hNE)),
        (eval_fMul _ _ _ _).mpr (mul_zero hM hNE (succV_nat hM hNE ha) (zeroV_empty hM hNE))⟩)
    (fun b b' hb hbb' ih => by
      have hb' : b' = succV hM hNE b := succ_unique hM hNE hbb' (succV_spec hM hNE b)
      subst hb'
      rcases ih with ⟨ab, tot, hab, htot, hsb⟩
      have hab' : ab = mulV hM hNE a b := (mul_iff_eq hM hNE ha hb).mp ((eval_fMul _ _ _ _).mp hab)
      have htot' : tot = addV hM hNE ab b := (add_iff_eq hM hNE (hab' ▸ mulV_nat hM hNE ha hb) hb).mp ((eval_fAdd _ _ _ _).mp htot)
      have hsb' : tot = mulV hM hNE (succV hM hNE a) b := (mul_iff_eq hM hNE (succV_nat hM hNE ha) hb).mp ((eval_fMul _ _ _ _).mp hsb)
      subst hab'
      have hNatAB : NatObject E (mulV hM hNE a b) := mulV_nat hM hNE ha hb
      have hEq : addV hM hNE (addV hM hNE (mulV hM hNE a b) a) (succV hM hNE b) =
          addV hM hNE tot (succV hM hNE a) := by
        rw [htot', addV_succ hM hNE (addV_nat hM hNE hNatAB ha) hb,
            addV_succ hM hNE (addV_nat hM hNE hNatAB hb) ha,
            addV_assoc hM hNE hNatAB ha b hb, addV_comm hM hNE ha b hb,
            ← addV_assoc hM hNE hNatAB hb a ha]
      refine ⟨addV hM hNE (mulV hM hNE a b) a, addV hM hNE tot (succV hM hNE a),
        (eval_fMul _ _ _ _).mpr (mulV_succ hM hNE ha hb ▸ mulV_spec hM hNE ha (succV_nat hM hNE hb)),
        (eval_fAdd _ _ _ _).mpr (hEq ▸ addV_spec hM hNE (addV_nat hM hNE hNatAB ha) (succV_nat hM hNE hb)),
        (eval_fMul _ _ _ _).mpr (hsb' ▸ mulV_succ hM hNE (succV_nat hM hNE ha) hb ▸ mulV_spec hM hNE (succV_nat hM hNE ha) (succV_nat hM hNE hb))⟩)
  intro b hb
  rcases h b hb with ⟨ab, tot, hab, htot, hsb⟩
  have hab' : ab = mulV hM hNE a b := (mul_iff_eq hM hNE ha hb).mp ((eval_fMul _ _ _ _).mp hab)
  subst hab'
  exact ((mul_iff_eq hM hNE (succV_nat hM hNE ha) hb).mp ((eval_fMul _ _ _ _).mp hsb)).symm.trans
    ((add_iff_eq hM hNE (mulV_nat hM hNE ha hb) hb).mp ((eval_fAdd _ _ _ _).mp htot))

theorem mulV_comm (hM : Model E) (hNE : Nonempty V) {a : V} (ha : NatObject E a) :
    ∀ b, NatObject E b → mulV hM hNE a b = mulV hM hNE b a := by
  let body : Formula := .ex (.and (fMul 2 1 0) (fMul 1 2 0))
  have hB : Bound body 2 := ⟨bound_fMul (by omega) (by omega) (by omega), bound_fMul (by omega) (by omega) (by omega)⟩
  have h := omega_induction hM hNE 1 body hB (fun _ => a)
    (fun z hz => by
      have : z = zeroV hM hNE := empty_unique hM hNE hz (zeroV_empty hM hNE)
      subst this
      refine ⟨zeroV hM hNE, (eval_fMul _ _ _ _).mpr (mul_zero hM hNE ha (zeroV_empty hM hNE)),
        (eval_fMul _ _ _ _).mpr (by
          show Mul E (zeroV hM hNE) a (zeroV hM hNE)
          have := mulV_spec hM hNE (zeroV_nat hM hNE) ha
          rwa [zero_mulV hM hNE a ha] at this)⟩)
    (fun b b' hb hbb' ih => by
      have hb' : b' = succV hM hNE b := succ_unique hM hNE hbb' (succV_spec hM hNE b)
      subst hb'
      rcases ih with ⟨p, h1, h2⟩
      have h1' : p = mulV hM hNE a b := (mul_iff_eq hM hNE ha hb).mp ((eval_fMul _ _ _ _).mp h1)
      have h2' : p = mulV hM hNE b a := (mul_iff_eq hM hNE hb ha).mp ((eval_fMul _ _ _ _).mp h2)
      refine ⟨addV hM hNE p a,
        (eval_fMul _ _ _ _).mpr (h1' ▸ mulV_succ hM hNE ha hb ▸ mulV_spec hM hNE ha (succV_nat hM hNE hb)),
        (eval_fMul _ _ _ _).mpr (h2' ▸ succ_mulV hM hNE hb a ha ▸ mulV_spec hM hNE (succV_nat hM hNE hb) ha)⟩)
  intro b hb
  rcases h b hb with ⟨p, h1, h2⟩
  exact ((mul_iff_eq hM hNE ha hb).mp ((eval_fMul _ _ _ _).mp h1)).symm.trans
    ((mul_iff_eq hM hNE hb ha).mp ((eval_fMul _ _ _ _).mp h2))

theorem mulV_right_distrib (hM : Model E) (hNE : Nonempty V) {a b c : V}
    (ha : NatObject E a) (hb : NatObject E b) (hc : NatObject E c) :
    mulV hM hNE (addV hM hNE a b) c = addV hM hNE (mulV hM hNE a c) (mulV hM hNE b c) := by
  rw [mulV_comm hM hNE (addV_nat hM hNE ha hb) c hc,
      addV_left_distrib hM hNE hc ha b hb,
      mulV_comm hM hNE hc a ha, mulV_comm hM hNE hc b hb]

theorem mulV_assoc (hM : Model E) (hNE : Nonempty V) {a b : V}
    (ha : NatObject E a) (hb : NatObject E b) :
    ∀ c, NatObject E c → mulV hM hNE (mulV hM hNE a b) c = mulV hM hNE a (mulV hM hNE b c) := by
  let body : Formula :=
    .ex (.ex (.ex (.and (fMul 4 5 2) (.and (fMul 5 3 1) (.and (fMul 2 3 0) (fMul 4 1 0))))))
  have hB : Bound body 3 :=
    ⟨bound_fMul (by omega) (by omega) (by omega),
     bound_fMul (by omega) (by omega) (by omega),
     bound_fMul (by omega) (by omega) (by omega),
     bound_fMul (by omega) (by omega) (by omega)⟩
  let env : Nat → V := fun i => if i = 0 then a else b
  have h := omega_induction hM hNE 2 body hB env
    (fun z hz => by
      have : z = zeroV hM hNE := empty_unique hM hNE hz (zeroV_empty hM hNE)
      subst this
      refine ⟨mulV hM hNE a b, zeroV hM hNE, zeroV hM hNE,
        (eval_fMul _ _ _ _).mpr (mulV_spec hM hNE ha hb),
        (eval_fMul _ _ _ _).mpr (mul_zero hM hNE hb (zeroV_empty hM hNE)),
        (eval_fMul _ _ _ _).mpr (mul_zero hM hNE (mulV_nat hM hNE ha hb) (zeroV_empty hM hNE)),
        (eval_fMul _ _ _ _).mpr (mul_zero hM hNE ha (zeroV_empty hM hNE))⟩)
    (fun c c' hc hcc' ih => by
      have hc' : c' = succV hM hNE c := succ_unique hM hNE hcc' (succV_spec hM hNE c)
      subst hc'
      rcases ih with ⟨ab, bc, tot, hab, hbc, h1, h2⟩
      have hab' : ab = mulV hM hNE a b := (mul_iff_eq hM hNE ha hb).mp ((eval_fMul _ _ _ _).mp hab)
      have hbc' : bc = mulV hM hNE b c := (mul_iff_eq hM hNE hb hc).mp ((eval_fMul _ _ _ _).mp hbc)
      have h1' : tot = mulV hM hNE ab c := (mul_iff_eq hM hNE (hab' ▸ mulV_nat hM hNE ha hb) hc).mp ((eval_fMul _ _ _ _).mp h1)
      have h2' : tot = mulV hM hNE a bc := (mul_iff_eq hM hNE ha (hbc' ▸ mulV_nat hM hNE hb hc)).mp ((eval_fMul _ _ _ _).mp h2)
      subst hab'; subst hbc'
      have hEq : addV hM hNE tot (mulV hM hNE a b) =
          mulV hM hNE a (addV hM hNE (mulV hM hNE b c) b) := by
        rw [addV_left_distrib hM hNE ha (mulV_nat hM hNE hb hc) b hb, h2']
      refine ⟨mulV hM hNE a b, addV hM hNE (mulV hM hNE b c) b, addV hM hNE tot (mulV hM hNE a b),
        (eval_fMul _ _ _ _).mpr (mulV_spec hM hNE ha hb),
        (eval_fMul _ _ _ _).mpr (by
          show Mul E b (succV hM hNE c) (addV hM hNE (mulV hM hNE b c) b)
          rw [← mulV_succ hM hNE hb hc]; exact mulV_spec hM hNE hb (succV_nat hM hNE hc)),
        (eval_fMul _ _ _ _).mpr (by
          show Mul E (mulV hM hNE a b) (succV hM hNE c) (addV hM hNE tot (mulV hM hNE a b))
          rw [h1', ← mulV_succ hM hNE (mulV_nat hM hNE ha hb) hc]
          exact mulV_spec hM hNE (mulV_nat hM hNE ha hb) (succV_nat hM hNE hc)),
        (eval_fMul _ _ _ _).mpr (by
          show Mul E a (addV hM hNE (mulV hM hNE b c) b) (addV hM hNE tot (mulV hM hNE a b))
          rw [hEq]; exact mulV_spec hM hNE ha (addV_nat hM hNE (mulV_nat hM hNE hb hc) hb))⟩)
  intro c hc
  rcases h c hc with ⟨ab, bc, tot, hab, hbc, h1, h2⟩
  have hab' : ab = mulV hM hNE a b := (mul_iff_eq hM hNE ha hb).mp ((eval_fMul _ _ _ _).mp hab)
  have hbc' : bc = mulV hM hNE b c := (mul_iff_eq hM hNE hb hc).mp ((eval_fMul _ _ _ _).mp hbc)
  subst hab'; subst hbc'
  exact ((mul_iff_eq hM hNE (mulV_nat hM hNE ha hb) hc).mp ((eval_fMul _ _ _ _).mp h1)).symm.trans
    ((mul_iff_eq hM hNE ha (mulV_nat hM hNE hb hc)).mp ((eval_fMul _ _ _ _).mp h2))

theorem mulV_one (hM : Model E) (hNE : Nonempty V) {a : V} (ha : NatObject E a) :
    mulV hM hNE a (succV hM hNE (zeroV hM hNE)) = a := by
  rw [mulV_succ hM hNE ha (zeroV_nat hM hNE), mulV_zero hM hNE ha, zero_addV hM hNE a ha]

theorem one_mulV (hM : Model E) (hNE : Nonempty V) {a : V} (ha : NatObject E a) :
    mulV hM hNE (succV hM hNE (zeroV hM hNE)) a = a := by
  rw [mulV_comm hM hNE (succV_nat hM hNE (zeroV_nat hM hNE)) a ha, mulV_one hM hNE ha]

/-! Order + Addition + Subtraction + Euclidean Division -/

theorem addV_le_left (hM : Model E) (hNE : Nonempty V) {a : V} (ha : NatObject E a) :
    ∀ b, NatObject E b → (a = addV hM hNE a b ∨ E a (addV hM hNE a b)) := by
  let body : Formula := .ex (.and (fAdd 2 1 0) (.or (.eq 2 0) (.mem 2 0)))
  have hB : Bound body 2 := ⟨bound_fAdd (by omega) (by omega) (by omega), ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩⟩
  have h := omega_induction hM hNE 1 body hB (fun _ => a)
    (fun z hz => by
      have : z = zeroV hM hNE := empty_unique hM hNE hz (zeroV_empty hM hNE)
      subst this
      exact ⟨a, (eval_fAdd _ _ _ _).mpr (add_zero hM hNE ha (zeroV_empty hM hNE)), Or.inl rfl⟩)
    (fun b b' hb hbb' ih => by
      have hb' : b' = succV hM hNE b := succ_unique hM hNE hbb' (succV_spec hM hNE b)
      subst hb'
      rcases ih with ⟨s, hs, hle⟩
      have hs' : s = addV hM hNE a b := (add_iff_eq hM hNE ha hb).mp ((eval_fAdd _ _ _ _).mp hs)
      subst hs'
      refine ⟨succV hM hNE (addV hM hNE a b),
        (eval_fAdd _ _ _ _).mpr (addV_succ hM hNE ha hb ▸ addV_spec hM hNE ha (succV_nat hM hNE hb)),
        Or.inr ?_⟩
      rcases hle with heq | hlt
      · exact (succV_spec hM hNE _ a).mpr (Or.inr heq)
      · exact (succV_spec hM hNE _ a).mpr (Or.inl hlt))
  intro b hb
  rcases h b hb with ⟨s, hs, hle⟩
  have hs' : s = addV hM hNE a b := (add_iff_eq hM hNE ha hb).mp ((eval_fAdd _ _ _ _).mp hs)
  subst hs'
  exact hle

theorem addV_lt_addV_left (hM : Model E) (hNE : Nonempty V) {a b c : V}
    (ha : NatObject E a) (hb : NatObject E b) (hc : NatObject E c) (hbc : E b c) :
    E (addV hM hNE a b) (addV hM hNE a c) := by
  suffices ∀ x, NatObject E x → E (addV hM hNE b x) (addV hM hNE c x) by
    rw [addV_comm hM hNE ha b hb, addV_comm hM hNE ha c hc]
    exact this a ha
  let body2 : Formula := .ex (.ex (.and (fAdd 3 2 1) (.and (fAdd 4 2 0) (.mem 1 0))))
  have hB2 : Bound body2 3 :=
    ⟨bound_fAdd (by omega) (by omega) (by omega),
     bound_fAdd (by omega) (by omega) (by omega), ⟨by omega, by omega⟩⟩
  let env : Nat → V := fun i => if i = 0 then b else c
  have h := omega_induction hM hNE 2 body2 hB2 env
    (fun z hz => by
      have : z = zeroV hM hNE := empty_unique hM hNE hz (zeroV_empty hM hNE)
      subst this
      exact ⟨b, c, (eval_fAdd _ _ _ _).mpr (add_zero hM hNE hb (zeroV_empty hM hNE)),
        (eval_fAdd _ _ _ _).mpr (add_zero hM hNE hc (zeroV_empty hM hNE)), hbc⟩)
    (fun x x' hx hxx' ih => by
      have hx' : x' = succV hM hNE x := succ_unique hM hNE hxx' (succV_spec hM hNE x)
      subst hx'
      rcases ih with ⟨bx, cx, hbx, hcx, hlt⟩
      have hbx' : bx = addV hM hNE b x := (add_iff_eq hM hNE hb hx).mp ((eval_fAdd _ _ _ _).mp hbx)
      have hcx' : cx = addV hM hNE c x := (add_iff_eq hM hNE hc hx).mp ((eval_fAdd _ _ _ _).mp hcx)
      subst hbx'; subst hcx'
      have hslt : E (succV hM hNE (addV hM hNE b x)) (succV hM hNE (addV hM hNE c x)) := by
        rcases (nat_succ_le_iff hM hNE (addV_nat hM hNE hb hx) (succV_spec hM hNE _) _ (addV_nat hM hNE hc hx)).mp hlt with heq | hlt'
        · exact (succV_spec hM hNE _ _).mpr (Or.inr heq)
        · exact (succV_spec hM hNE _ _).mpr (Or.inl hlt')
      exact ⟨succV hM hNE (addV hM hNE b x), succV hM hNE (addV hM hNE c x),
        (eval_fAdd _ _ _ _).mpr (addV_succ hM hNE hb hx ▸ addV_spec hM hNE hb (succV_nat hM hNE hx)),
        (eval_fAdd _ _ _ _).mpr (addV_succ hM hNE hc hx ▸ addV_spec hM hNE hc (succV_nat hM hNE hx)),
        hslt⟩)
  intro x hx
  rcases h x hx with ⟨bx, cx, hbx, hcx, hlt⟩
  have hbx' : bx = addV hM hNE b x := (add_iff_eq hM hNE hb hx).mp ((eval_fAdd _ _ _ _).mp hbx)
  have hcx' : cx = addV hM hNE c x := (add_iff_eq hM hNE hc hx).mp ((eval_fAdd _ _ _ _).mp hcx)
  subst hbx'; subst hcx'
  exact hlt

theorem sub_exists (hM : Model E) (hNE : Nonempty V) {a : V} (ha : NatObject E a) :
    ∀ b, NatObject E b → (a = b ∨ E a b) → ∃ d, NatObject E d ∧ addV hM hNE a d = b := by
  let body : Formula := .imp (.or (.eq 1 0) (.mem 1 0)) (.ex (fAdd 2 0 1))
  have hB : Bound body 2 := ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, bound_fAdd (by omega) (by omega) (by omega)⟩
  have h := omega_induction hM hNE 1 body hB (fun _ => a)
    (fun z hz hle => by
      have : z = zeroV hM hNE := empty_unique hM hNE hz (zeroV_empty hM hNE)
      subst this
      dsimp only [eval, pushValue] at hle
      rcases hle with heq | hlt
      · refine ⟨zeroV hM hNE, (eval_fAdd 2 0 1 _).mpr ?_⟩
        show Add E a (zeroV hM hNE) (zeroV hM hNE)
        rw [heq]; exact add_zero hM hNE (zeroV_nat hM hNE) (zeroV_empty hM hNE)
      · exact False.elim (zeroV_empty hM hNE a hlt))
    (fun b b' hb hbb' ih hle => by
      have hb' : b' = succV hM hNE b := succ_unique hM hNE hbb' (succV_spec hM hNE b)
      subst hb'
      dsimp only [eval, pushValue] at hle
      rcases hle with heq | hlt
      · refine ⟨zeroV hM hNE, (eval_fAdd 2 0 1 _).mpr ?_⟩
        show Add E a (zeroV hM hNE) (succV hM hNE b)
        rw [← heq]; exact add_zero hM hNE ha (zeroV_empty hM hNE)
      · rcases (succV_spec hM hNE b a).mp hlt with hab | hab
        · obtain ⟨d, hd⟩ := ih (Or.inr hab)
          have hd' : Add E a d b := (eval_fAdd _ _ _ _).mp hd
          exact ⟨succV hM hNE d, (eval_fAdd _ _ _ _).mpr (add_succ hM hNE hd' (succV_spec hM hNE d) (succV_spec hM hNE b))⟩
        · obtain ⟨d, hd⟩ := ih (Or.inl hab)
          have hd' : Add E a d b := (eval_fAdd _ _ _ _).mp hd
          exact ⟨succV hM hNE d, (eval_fAdd _ _ _ _).mpr (add_succ hM hNE hd' (succV_spec hM hNE d) (succV_spec hM hNE b))⟩)
  intro b hb hle
  obtain ⟨d, hd⟩ := h b hb hle
  have hd' : Add E a d b := (eval_fAdd _ _ _ _).mp hd
  exact ⟨d, hd'.2.1, ((add_iff_eq hM hNE ha hd'.2.1).mp hd').symm⟩

theorem div_mod_exists (hM : Model E) (hNE : Nonempty V) {m : V}
    (hm : NatObject E m) (hm_pos : E (zeroV hM hNE) m) :
    ∀ a, NatObject E a → ∃ q r, NatObject E q ∧ NatObject E r ∧
      a = addV hM hNE (mulV hM hNE q m) r ∧ E r m := by
  let body : Formula :=
    .ex (.ex (.ex (.and (fMul 2 4 0) (.and (fAdd 0 1 3) (.mem 1 4)))))
  have hB : Bound body 2 :=
    ⟨bound_fMul (by omega) (by omega) (by omega),
     bound_fAdd (by omega) (by omega) (by omega), ⟨by omega, by omega⟩⟩
  have h := omega_induction hM hNE 1 body hB (fun _ => m)
    (fun z hz => by
      have : z = zeroV hM hNE := empty_unique hM hNE hz (zeroV_empty hM hNE)
      subst this
      refine ⟨zeroV hM hNE, zeroV hM hNE, zeroV hM hNE,
        (eval_fMul _ _ _ _).mpr (by
          show Mul E (zeroV hM hNE) m (zeroV hM hNE)
          have := mulV_spec hM hNE (zeroV_nat hM hNE) hm
          rwa [zero_mulV hM hNE m hm] at this),
        (eval_fAdd _ _ _ _).mpr (add_zero hM hNE (zeroV_nat hM hNE) (zeroV_empty hM hNE)),
        hm_pos⟩)
    (fun a a' ha haa' ih => by
      have ha' : a' = succV hM hNE a := succ_unique hM hNE haa' (succV_spec hM hNE a)
      subst ha'
      rcases ih with ⟨q, r, qm, hqm, hadd, hrm⟩
      have hqm' : Mul E q m qm := (eval_fMul _ _ _ _).mp hqm
      have hadd' : Add E qm r a := (eval_fAdd _ _ _ _).mp hadd
      have hq : NatObject E q := hqm'.1
      have hr : NatObject E r := hadd'.2.1
      have hqm_eq : qm = mulV hM hNE q m := (mul_iff_eq hM hNE hq hm).mp hqm'
      have ha_eq : a = addV hM hNE qm r := (add_iff_eq hM hNE hqm'.2.2.1 hr).mp hadd'
      rcases (nat_succ_le_iff hM hNE hr (succV_spec hM hNE r) m hm).mp hrm with hsr_eq | hsr_lt
      · have hEq : succV hM hNE a = mulV hM hNE (succV hM hNE q) m := by
          rw [ha_eq, ← addV_succ hM hNE hqm'.2.2.1 hr, hsr_eq, hqm_eq, ← succ_mulV hM hNE hq m hm]
        refine ⟨succV hM hNE q, zeroV hM hNE, succV hM hNE a,
          (eval_fMul 2 4 0 _).mpr (by
            show Mul E (succV hM hNE q) m (succV hM hNE a)
            rw [hEq]; exact mulV_spec hM hNE (succV_nat hM hNE hq) hm),
          (eval_fAdd 0 1 3 _).mpr (add_zero hM hNE (succV_nat hM hNE ha) (zeroV_empty hM hNE)),
          hm_pos⟩
      · refine ⟨q, succV hM hNE r, qm, (eval_fMul 2 4 0 _).mpr hqm',
          (eval_fAdd 0 1 3 _).mpr (add_succ hM hNE hadd' (succV_spec hM hNE r) (succV_spec hM hNE a)),
          hsr_lt⟩)
  intro a ha
  rcases h a ha with ⟨q, r, qm, hqm, hadd, hrm⟩
  have hqm' : Mul E q m qm := (eval_fMul _ _ _ _).mp hqm
  have hadd' : Add E qm r a := (eval_fAdd _ _ _ _).mp hadd
  have hqm_eq : qm = mulV hM hNE q m := (mul_iff_eq hM hNE hqm'.1 hm).mp hqm'
  have ha_eq : a = addV hM hNE qm r := (add_iff_eq hM hNE hqm'.2.2.1 hadd'.2.1).mp hadd'
  exact ⟨q, r, hqm'.1, hadd'.2.1, hqm_eq ▸ ha_eq, hrm⟩

theorem div_mod_unique (hM : Model E) (hNE : Nonempty V) {m q₁ r₁ q₂ r₂ : V}
    (hm : NatObject E m) (hq1 : NatObject E q₁) (hr1 : NatObject E r₁)
    (hq2 : NatObject E q₂) (hr2 : NatObject E r₂)
    (h1 : E r₁ m) (h2 : E r₂ m)
    (heq : addV hM hNE (mulV hM hNE q₁ m) r₁ = addV hM hNE (mulV hM hNE q₂ m) r₂) :
    q₁ = q₂ ∧ r₁ = r₂ := by
  have hlt_contra : ∀ q r q' r', NatObject E q → NatObject E r → NatObject E q' → NatObject E r' →
      E r m → E q q' → addV hM hNE (mulV hM hNE q m) r ≠ addV hM hNE (mulV hM hNE q' m) r' := by
    intro q r q' r' hq hr hq' hr' hrm hqq' heq'
    have hsq_le : succV hM hNE q = q' ∨ E (succV hM hNE q) q' :=
      (nat_succ_le_iff hM hNE hq (succV_spec hM hNE q) q' hq').mp hqq'
    obtain ⟨d, hd, hd_eq⟩ := sub_exists hM hNE (succV_nat hM hNE hq) q' hq' hsq_le
    have hq'_mul : mulV hM hNE q' m = addV hM hNE (addV hM hNE (mulV hM hNE q m) m) (mulV hM hNE d m) := by
      rw [← hd_eq, mulV_right_distrib hM hNE (succV_nat hM hNE hq) hd hm, succ_mulV hM hNE hq m hm]
    have h1lt : E (addV hM hNE (mulV hM hNE q m) r) (addV hM hNE (mulV hM hNE q m) m) :=
      addV_lt_addV_left hM hNE (mulV_nat hM hNE hq hm) hr hm hrm
    have h2le : addV hM hNE (mulV hM hNE q m) m = addV hM hNE (mulV hM hNE q' m) r' ∨
        E (addV hM hNE (mulV hM hNE q m) m) (addV hM hNE (mulV hM hNE q' m) r') := by
      rw [hq'_mul, addV_assoc hM hNE (addV_nat hM hNE (mulV_nat hM hNE hq hm) hm) (mulV_nat hM hNE hd hm) r' hr']
      exact addV_le_left hM hNE (addV_nat hM hNE (mulV_nat hM hNE hq hm) hm) _ (addV_nat hM hNE (mulV_nat hM hNE hd hm) hr')
    rw [heq'] at h1lt
    rcases h2le with h | h
    · exact mem_irrefl hM hNE _ (h ▸ h1lt)
    · exact mem_asymm hM hNE h1lt h
  rcases nat_trichotomy hM hNE q₁ hq1 q₂ hq2 with hlt | rfl | hgt
  · exact False.elim (hlt_contra q₁ r₁ q₂ r₂ hq1 hr1 hq2 hr2 h1 hlt heq)
  · refine ⟨rfl, ?_⟩
    rw [addV_comm hM hNE (mulV_nat hM hNE hq1 hm) r₁ hr1,
        addV_comm hM hNE (mulV_nat hM hNE hq1 hm) r₂ hr2] at heq
    exact addV_cancel_right hM hNE hr1 hr2 (mulV hM hNE q₁ m) (mulV_nat hM hNE hq1 hm) heq
  · exact False.elim (hlt_contra q₂ r₂ q₁ r₁ hq2 hr2 hq1 hr1 h2 hgt heq.symm)

/-! ### Part 3B: Divisibility, Coprimality, Bezout, CRT, and Gödel's β-function -/

noncomputable abbrev oneV (hM : Model E) (hNE : Nonempty V) : V := succV hM hNE (zeroV hM hNE)

theorem oneV_nat (hM : Model E) (hNE : Nonempty V) : NatObject E (oneV hM hNE) :=
  succV_nat hM hNE (zeroV_nat hM hNE)

theorem zero_lt_succV (hM : Model E) (hNE : Nonempty V) {x : V} (hx : NatObject E x) :
    E (zeroV hM hNE) (succV hM hNE x) := by
  rcases nat_zero_le hM hNE (zeroV_empty hM hNE) x hx with h | h
  · exact (succV_spec hM hNE x _).mpr (Or.inr h)
  · exact (succV_spec hM hNE x _).mpr (Or.inl h)

theorem mulV_pos (hM : Model E) (hNE : Nonempty V) {a b : V}
    (ha : NatObject E a) (hb : NatObject E b)
    (ha_pos : E (zeroV hM hNE) a) (hb_pos : E (zeroV hM hNE) b) :
    E (zeroV hM hNE) (mulV hM hNE a b) := by
  have h1a : oneV hM hNE = a ∨ E (oneV hM hNE) a :=
    (nat_succ_le_iff hM hNE (zeroV_nat hM hNE) (succV_spec hM hNE _) a ha).mp ha_pos
  have h1b : oneV hM hNE = b ∨ E (oneV hM hNE) b :=
    (nat_succ_le_iff hM hNE (zeroV_nat hM hNE) (succV_spec hM hNE _) b hb).mp hb_pos
  obtain ⟨a', ha', ha_eq⟩ := sub_exists hM hNE (oneV_nat hM hNE) a ha h1a
  obtain ⟨b', hb', hb_eq⟩ := sub_exists hM hNE (oneV_nat hM hNE) b hb h1b
  rw [← hb_eq, addV_left_distrib hM hNE ha (oneV_nat hM hNE) b' hb', mulV_one hM hNE ha]
  rcases addV_le_left hM hNE ha (mulV hM hNE a b') (mulV_nat hM hNE ha hb') with heq | hlt
  · exact heq ▸ ha_pos
  · exact nat_lt_trans hM hNE _ (addV_nat hM hNE ha (mulV_nat hM hNE ha hb')) _ _ ha_pos hlt

theorem addV_eq_zero_iff (hM : Model E) (hNE : Nonempty V) {a b : V}
    (ha : NatObject E a) (hb : NatObject E b) :
    addV hM hNE a b = zeroV hM hNE ↔ a = zeroV hM hNE ∧ b = zeroV hM hNE := by
  constructor
  · intro hab
    have hle1 := addV_le_left hM hNE ha b hb
    rw [hab] at hle1
    have ha0 : a = zeroV hM hNE := by
      rcases hle1 with h | h
      · exact h
      · exact False.elim (zeroV_empty hM hNE a h)
    rw [ha0, zero_addV hM hNE b hb] at hab
    exact ⟨ha0, hab⟩
  · rintro ⟨rfl, rfl⟩
    exact addV_zero hM hNE (zeroV_nat hM hNE)

def DividesV (hM : Model E) (hNE : Nonempty V) (d a : V) : Prop :=
  NatObject E d ∧ NatObject E a ∧ ∃ q, NatObject E q ∧ a = mulV hM hNE q d

theorem dividesV_zero (hM : Model E) (hNE : Nonempty V) {d : V} (hd : NatObject E d) :
    DividesV hM hNE d (zeroV hM hNE) :=
  ⟨hd, zeroV_nat hM hNE, zeroV hM hNE, zeroV_nat hM hNE, (zero_mulV hM hNE d hd).symm⟩

theorem dividesV_refl (hM : Model E) (hNE : Nonempty V) {a : V} (ha : NatObject E a) :
    DividesV hM hNE a a :=
  ⟨ha, ha, oneV hM hNE, oneV_nat hM hNE, (one_mulV hM hNE ha).symm⟩

theorem dividesV_trans (hM : Model E) (hNE : Nonempty V) {a b c : V}
    (h1 : DividesV hM hNE a b) (h2 : DividesV hM hNE b c) : DividesV hM hNE a c := by
  rcases h1 with ⟨ha, hb, q1, hq1, hb_eq⟩
  rcases h2 with ⟨_, hc, q2, hq2, hc_eq⟩
  refine ⟨ha, hc, mulV hM hNE q2 q1, mulV_nat hM hNE hq2 hq1, ?_⟩
  rw [hc_eq, hb_eq, mulV_assoc hM hNE hq2 hq1 a ha]

theorem dividesV_mul_left (hM : Model E) (hNE : Nonempty V) {d a b : V}
    (h : DividesV hM hNE d a) (hb : NatObject E b) : DividesV hM hNE d (mulV hM hNE b a) := by
  rcases h with ⟨hd, ha, q, hq, ha_eq⟩
  refine ⟨hd, mulV_nat hM hNE hb ha, mulV hM hNE b q, mulV_nat hM hNE hb hq, ?_⟩
  rw [ha_eq, mulV_assoc hM hNE hb hq d hd]

theorem dividesV_mul_right (hM : Model E) (hNE : Nonempty V) {d a b : V}
    (h : DividesV hM hNE d a) (hb : NatObject E b) : DividesV hM hNE d (mulV hM hNE a b) := by
  rw [mulV_comm hM hNE h.2.1 b hb]
  exact dividesV_mul_left hM hNE h hb

theorem dividesV_add (hM : Model E) (hNE : Nonempty V) {d a b : V}
    (h1 : DividesV hM hNE d a) (h2 : DividesV hM hNE d b) : DividesV hM hNE d (addV hM hNE a b) := by
  rcases h1 with ⟨hd, ha, q1, hq1, ha_eq⟩
  rcases h2 with ⟨_, hb, q2, hq2, hb_eq⟩
  refine ⟨hd, addV_nat hM hNE ha hb, addV hM hNE q1 q2, addV_nat hM hNE hq1 hq2, ?_⟩
  rw [ha_eq, hb_eq, mulV_right_distrib hM hNE hq1 hq2 hd]

theorem dividesV_of_add_right (hM : Model E) (hNE : Nonempty V) {d a b : V}
    (ha : NatObject E a) (hb : NatObject E b)
    (h1 : DividesV hM hNE d a) (h2 : DividesV hM hNE d (addV hM hNE a b)) :
    DividesV hM hNE d b := by
  rcases h1 with ⟨hd, _, q1, hq1, ha_eq⟩
  rcases h2 with ⟨_, _, q2, hq2, hab_eq⟩
  rcases nat_zero_le hM hNE (zeroV_empty hM hNE) d hd with hd0 | hd_pos
  · rw [← hd0, mulV_zero hM hNE hq2] at hab_eq
    have hb0 := (addV_eq_zero_iff hM hNE ha hb).mp hab_eq |>.2
    rw [hb0]; exact dividesV_zero hM hNE hd
  · rcases nat_trichotomy hM hNE q1 hq1 q2 hq2 with hlt | heq | hgt
    · obtain ⟨q, hq, hq_eq⟩ := sub_exists hM hNE hq1 q2 hq2 (Or.inr hlt)
      refine ⟨hd, hb, q, hq, ?_⟩
      rw [← hq_eq, mulV_right_distrib hM hNE hq1 hq hd, ← ha_eq] at hab_eq
      rw [addV_comm hM hNE ha b hb, addV_comm hM hNE ha (mulV hM hNE q d) (mulV_nat hM hNE hq hd)] at hab_eq
      exact addV_cancel_right hM hNE hb (mulV_nat hM hNE hq hd) a ha hab_eq
    · rw [← heq, ← ha_eq] at hab_eq
      have : addV hM hNE a b = addV hM hNE a (zeroV hM hNE) := by rw [addV_zero hM hNE ha]; exact hab_eq
      rw [addV_comm hM hNE ha b hb, addV_comm hM hNE ha (zeroV hM hNE) (zeroV_nat hM hNE)] at this
      have hb0 := addV_cancel_right hM hNE hb (zeroV_nat hM hNE) a ha this
      rw [hb0]; exact dividesV_zero hM hNE hd
    · obtain ⟨q, hq, hq_eq⟩ := sub_exists hM hNE hq2 q1 hq1 (Or.inr hgt)
      have hq_pos : E (zeroV hM hNE) q := by
        rcases nat_zero_le hM hNE (zeroV_empty hM hNE) q hq with hq0 | hqp
        · rw [← hq0, addV_zero hM hNE hq2] at hq_eq
          exact False.elim (mem_irrefl hM hNE q1 (hq_eq ▸ hgt))
        · exact hqp
      rw [← hq_eq, mulV_right_distrib hM hNE hq2 hq hd] at ha_eq
      rw [ha_eq, addV_assoc hM hNE (mulV_nat hM hNE hq2 hd) (mulV_nat hM hNE hq hd) b hb] at hab_eq
      have : addV hM hNE (mulV hM hNE q2 d) (addV hM hNE (mulV hM hNE q d) b) =
          addV hM hNE (mulV hM hNE q2 d) (zeroV hM hNE) := by rw [addV_zero hM hNE (mulV_nat hM hNE hq2 hd)]; exact hab_eq
      rw [addV_comm hM hNE (mulV_nat hM hNE hq2 hd) _ (addV_nat hM hNE (mulV_nat hM hNE hq hd) hb),
          addV_comm hM hNE (mulV_nat hM hNE hq2 hd) _ (zeroV_nat hM hNE)] at this
      have hsum0 := addV_cancel_right hM hNE (addV_nat hM hNE (mulV_nat hM hNE hq hd) hb) (zeroV_nat hM hNE) _ (mulV_nat hM hNE hq2 hd) this
      have hqd0 := (addV_eq_zero_iff hM hNE (mulV_nat hM hNE hq hd) hb).mp hsum0 |>.1
      have hqd_pos := mulV_pos hM hNE hq hd hq_pos hd_pos
      exact False.elim (zeroV_empty hM hNE (zeroV hM hNE) (hqd0 ▸ hqd_pos))

theorem dividesV_one_eq (hM : Model E) (hNE : Nonempty V) {d : V}
    (h : DividesV hM hNE d (oneV hM hNE)) : d = oneV hM hNE := by
  rcases h with ⟨hd, _, q, hq, h1⟩
  rcases nat_zero_le hM hNE (zeroV_empty hM hNE) d hd with hd0 | hd_pos
  · rw [← hd0, mulV_zero hM hNE hq] at h1
    have hlt := zero_lt_succV hM hNE (zeroV_nat hM hNE)
    rw [oneV] at h1
    rw [h1] at hlt
    exact False.elim (zeroV_empty hM hNE _ hlt)
  · rcases nat_zero_le hM hNE (zeroV_empty hM hNE) q hq with hq0 | hq_pos
    · rw [← hq0, zero_mulV hM hNE d hd] at h1
      have hlt := zero_lt_succV hM hNE (zeroV_nat hM hNE)
      rw [oneV] at h1
      rw [h1] at hlt
      exact False.elim (zeroV_empty hM hNE _ hlt)
    · have h1q := (nat_succ_le_iff hM hNE (zeroV_nat hM hNE) (succV_spec hM hNE _) q hq).mp hq_pos
      obtain ⟨q', hq', hq_eq⟩ := sub_exists hM hNE (oneV_nat hM hNE) q hq h1q
      rw [← hq_eq, mulV_right_distrib hM hNE (oneV_nat hM hNE) hq' hd, one_mulV hM hNE hd] at h1
      have hd_le := addV_le_left hM hNE hd (mulV hM hNE q' d) (mulV_nat hM hNE hq' hd)
      rw [← h1] at hd_le
      have h1d := (nat_succ_le_iff hM hNE (zeroV_nat hM hNE) (succV_spec hM hNE _) d hd).mp hd_pos
      rcases hd_le with hdeq | hdlt
      · exact hdeq
      · rcases h1d with h1eq | h1lt
        · exact h1eq.symm
        · exact False.elim (mem_asymm hM hNE hdlt h1lt)

def CoprimeV (hM : Model E) (hNE : Nonempty V) (a b : V) : Prop :=
  ∀ g, NatObject E g → DividesV hM hNE g a → DividesV hM hNE g b → g = oneV hM hNE

def BezoutV (hM : Model E) (hNE : Nonempty V) (a b : V) : Prop :=
  ∃ u v, NatObject E u ∧ NatObject E v ∧
    (mulV hM hNE u a = succV hM hNE (mulV hM hNE v b) ∨
     mulV hM hNE v b = succV hM hNE (mulV hM hNE u a))

def fOne (x : Nat) : Formula := .ex (.and (fEmpty 0) (fSucc 0 (x + 1)))
def fDivides (d a : Nat) : Formula := .and (fNatObject d) (.and (fNatObject a) (.ex (fMul 0 (d + 1) (a + 1))))
def fCoprime (a b : Nat) : Formula :=
  .all (.imp (fNatObject 0) (.imp (fDivides 0 (a + 1)) (.imp (fDivides 0 (b + 1)) (fOne 0))))
def fBezout (a b : Nat) : Formula :=
  .ex (.ex (.ex (.ex
    (.and (fMul 3 (a + 4) 1) (.and (fMul 2 (b + 4) 0) (.or (fSucc 0 1) (fSucc 1 0)))))))

theorem bound_fOne {x n : Nat} (hx : x < n) : Bound (fOne x) n :=
  ⟨bound_fEmpty (by omega), bound_fSucc (by omega) (by omega)⟩
theorem bound_fDivides {d a n : Nat} (hd : d < n) (ha : a < n) : Bound (fDivides d a) n :=
  ⟨bound_fNatObject hd, bound_fNatObject ha, bound_fMul (by omega) (by omega) (by omega)⟩
theorem bound_fCoprime {a b n : Nat} (ha : a < n) (hb : b < n) : Bound (fCoprime a b) n :=
  ⟨bound_fNatObject (by omega), ⟨bound_fDivides (by omega) (by omega),
    ⟨bound_fDivides (by omega) (by omega), bound_fOne (by omega)⟩⟩⟩
theorem bound_fBezout {a b n : Nat} (ha : a < n) (hb : b < n) : Bound (fBezout a b) n :=
  ⟨bound_fMul (by omega) (by omega) (by omega), bound_fMul (by omega) (by omega) (by omega),
   ⟨bound_fSucc (by omega) (by omega), bound_fSucc (by omega) (by omega)⟩⟩

theorem eval_fOne (hM : Model E) (hNE : Nonempty V) (x : Nat) (s : Nat → V) :
    eval E (fOne x) s ↔ s x = oneV hM hNE := by
  constructor
  · rintro ⟨z, hz, hzx⟩
    have hz' : z = zeroV hM hNE := empty_unique hM hNE hz (zeroV_empty hM hNE)
    have hzx' : Succ E z (s x) := (eval_fSucc 0 (x + 1) _).mp hzx
    rw [hz'] at hzx'
    exact succ_unique hM hNE hzx' (succV_spec hM hNE _)
  · intro hx
    refine ⟨zeroV hM hNE, zeroV_empty hM hNE, (eval_fSucc 0 (x + 1) _).mpr ?_⟩
    show Succ E (zeroV hM hNE) (s x)
    rw [hx]; exact succV_spec hM hNE _

theorem eval_fDivides (hM : Model E) (hNE : Nonempty V) (d a : Nat) (s : Nat → V) :
    eval E (fDivides d a) s ↔ DividesV hM hNE (s d) (s a) := by
  constructor
  · rintro ⟨hd, ha, q, hq⟩
    have hd' := (eval_fNatObject _ _).mp hd
    have ha' := (eval_fNatObject _ _).mp ha
    have hq' := (eval_fMul _ _ _ _).mp hq
    exact ⟨hd', ha', q, hq'.1, (mul_iff_eq hM hNE hq'.1 hd').mp hq'⟩
  · rintro ⟨hd, ha, q, hq, heq⟩
    refine ⟨(eval_fNatObject _ _).mpr hd, (eval_fNatObject _ _).mpr ha, q, (eval_fMul 0 (d + 1) (a + 1) _).mpr ?_⟩
    show Mul E q (s d) (s a)
    rw [heq]; exact mulV_spec hM hNE hq hd

theorem eval_fCoprime (hM : Model E) (hNE : Nonempty V) (a b : Nat) (s : Nat → V) :
    eval E (fCoprime a b) s ↔ CoprimeV hM hNE (s a) (s b) := by
  constructor
  · intro h g hg hga hgb
    exact (eval_fOne hM hNE 0 _).mp (h g ((eval_fNatObject _ _).mpr hg)
      ((eval_fDivides hM hNE 0 (a + 1) _).mpr hga) ((eval_fDivides hM hNE 0 (b + 1) _).mpr hgb))
  · intro h g hg hga hgb
    exact (eval_fOne hM hNE 0 _).mpr (h g ((eval_fNatObject _ _).mp hg)
      ((eval_fDivides hM hNE 0 (a + 1) _).mp hga) ((eval_fDivides hM hNE 0 (b + 1) _).mp hgb))

theorem eval_fBezout (hM : Model E) (hNE : Nonempty V) (a b : Nat) (s : Nat → V)
    (ha : NatObject E (s a)) (hb : NatObject E (s b)) :
    eval E (fBezout a b) s ↔ BezoutV hM hNE (s a) (s b) := by
  constructor
  · rintro ⟨u, v, ua, vb, hua, hvb, hsucc⟩
    have hua' := (eval_fMul _ _ _ _).mp hua
    have hvb' := (eval_fMul _ _ _ _).mp hvb
    have hua_eq : ua = mulV hM hNE u (s a) := (mul_iff_eq hM hNE hua'.1 ha).mp hua'
    have hvb_eq : vb = mulV hM hNE v (s b) := (mul_iff_eq hM hNE hvb'.1 hb).mp hvb'
    refine ⟨u, v, hua'.1, hvb'.1, ?_⟩
    rcases hsucc with h | h
    · left; rw [← hua_eq, ← hvb_eq]; exact succ_unique hM hNE ((eval_fSucc _ _ _).mp h) (succV_spec hM hNE vb)
    · right; rw [← hua_eq, ← hvb_eq]; exact succ_unique hM hNE ((eval_fSucc _ _ _).mp h) (succV_spec hM hNE ua)
  · rintro ⟨u, v, hu, hv, h⟩
    refine ⟨u, v, mulV hM hNE u (s a), mulV hM hNE v (s b),
      (eval_fMul 3 (a + 4) 1 _).mpr (mulV_spec hM hNE hu ha),
      (eval_fMul 2 (b + 4) 0 _).mpr (mulV_spec hM hNE hv hb), ?_⟩
    rcases h with h | h
    · left; apply (eval_fSucc 0 1 _).mpr; show Succ E (mulV hM hNE v (s b)) (mulV hM hNE u (s a))
      rw [h]; exact succV_spec hM hNE _
    · right; apply (eval_fSucc 1 0 _).mpr; show Succ E (mulV hM hNE u (s a)) (mulV hM hNE v (s b))
      rw [h]; exact succV_spec hM hNE _

theorem coprime_implies_bezout (hM : Model E) (hNE : Nonempty V) :
    ∀ a b, NatObject E a → NatObject E b → CoprimeV hM hNE a b → BezoutV hM hNE a b := by
  suffices h : ∀ s, NatObject E s →
      ∀ a b, Add E a b s → CoprimeV hM hNE a b → BezoutV hM hNE a b by
    intro a b ha hb hcop
    exact h (addV hM hNE a b) (addV_nat hM hNE ha hb) a b (addV_spec hM hNE ha hb) hcop
  let body : Formula := .all (.all (.imp (fAdd 1 0 2) (.imp (fCoprime 1 0) (fBezout 1 0))))
  have hB : Bound body 1 :=
    ⟨bound_fAdd (by omega) (by omega) (by omega),
     ⟨bound_fCoprime (by omega) (by omega), bound_fBezout (by omega) (by omega)⟩⟩
  have hInd := omega_strong_induction hM hNE 0 body hB (fun _ => Classical.choice hNE) (by
    intro s hs ih a b hab hcopF
    have hab' : Add E a b s := (eval_fAdd 1 0 2 _).mp hab
    have ha : NatObject E a := hab'.1
    have hb : NatObject E b := hab'.2.1
    have hs_eq : s = addV hM hNE a b := (add_iff_eq hM hNE ha hb).mp hab'
    have hcop : CoprimeV hM hNE a b := (eval_fCoprime hM hNE 1 0 _).mp hcopF
    apply (eval_fBezout hM hNE 1 0 _ ha hb).mpr
    show BezoutV hM hNE a b
    rcases nat_zero_le hM hNE (zeroV_empty hM hNE) b hb with hb0 | hb_pos
    · have ha1 : a = oneV hM hNE :=
        hcop a ha (dividesV_refl hM hNE ha) (hb0 ▸ dividesV_zero hM hNE ha)
      refine ⟨oneV hM hNE, zeroV hM hNE, oneV_nat hM hNE, zeroV_nat hM hNE, Or.inl ?_⟩
      rw [ha1, ← hb0, mulV_one hM hNE (oneV_nat hM hNE), mulV_zero hM hNE (zeroV_nat hM hNE)]
    · rcases nat_zero_le hM hNE (zeroV_empty hM hNE) a ha with ha0 | ha_pos
      · have hb1 : b = oneV hM hNE :=
          hcop b hb (ha0 ▸ dividesV_zero hM hNE hb) (dividesV_refl hM hNE hb)
        refine ⟨zeroV hM hNE, oneV hM hNE, zeroV_nat hM hNE, oneV_nat hM hNE, Or.inr ?_⟩
        rw [hb1, ← ha0, mulV_one hM hNE (oneV_nat hM hNE), mulV_zero hM hNE (zeroV_nat hM hNE)]
      · rcases nat_trichotomy hM hNE a ha b hb with hab_lt | hab_eq | hba_lt
        · obtain ⟨b', hb', hb_eq⟩ := sub_exists hM hNE ha b hb (Or.inr hab_lt)
          have hb_lt_s : E b s := by
            rw [hs_eq, addV_comm hM hNE ha b hb]
            have := addV_lt_addV_left hM hNE hb (zeroV_nat hM hNE) ha ha_pos
            rwa [addV_zero hM hNE hb] at this
          have hcop' : CoprimeV hM hNE a b' := by
            intro g hg hga hgb'
            exact hcop g hg hga (hb_eq ▸ dividesV_add hM hNE hga hgb')
          have ih' := ih b hb_lt_s a b' ((eval_fAdd 1 0 2 _).mpr (hb_eq ▸ addV_spec hM hNE ha hb'))
            ((eval_fCoprime hM hNE 1 0 _).mpr hcop')
          obtain ⟨u, v, hu, hv, huv⟩ := (eval_fBezout hM hNE 1 0 _ ha hb').mp ih'
          dsimp only [pushValue] at huv
          refine ⟨addV hM hNE u v, v, addV_nat hM hNE hu hv, hv, ?_⟩
          rw [mulV_right_distrib hM hNE hu hv ha, ← hb_eq, addV_left_distrib hM hNE hv ha b' hb']
          rcases huv with h1 | h2
          · left
            rw [h1, addV_comm hM hNE (succV_nat hM hNE (mulV_nat hM hNE hv hb')) (mulV hM hNE v a) (mulV_nat hM hNE hv ha),
                addV_succ hM hNE (mulV_nat hM hNE hv ha) (mulV_nat hM hNE hv hb')]
          · right
            rw [h2, addV_comm hM hNE (mulV_nat hM hNE hv ha) (succV hM hNE (mulV hM hNE u a)) (succV_nat hM hNE (mulV_nat hM hNE hu ha)),
                succ_addV hM hNE (mulV_nat hM hNE hu ha) (mulV hM hNE v a) (mulV_nat hM hNE hv ha)]
        · have ha1 : a = oneV hM hNE :=
            hcop a ha (dividesV_refl hM hNE ha) (hab_eq ▸ dividesV_refl hM hNE ha)
          refine ⟨oneV hM hNE, zeroV hM hNE, oneV_nat hM hNE, zeroV_nat hM hNE, Or.inl ?_⟩
          rw [ha1, mulV_one hM hNE (oneV_nat hM hNE), zero_mulV hM hNE b hb]
        · obtain ⟨a', ha', ha_eq⟩ := sub_exists hM hNE hb a ha (Or.inr hba_lt)
          have ha_lt_s : E a s := by
            rw [hs_eq]
            have := addV_lt_addV_left hM hNE ha (zeroV_nat hM hNE) hb hb_pos
            rwa [addV_zero hM hNE ha] at this
          have hcop' : CoprimeV hM hNE a' b := by
            intro g hg hga' hgb
            exact hcop g hg (ha_eq ▸ dividesV_add hM hNE hgb hga') hgb
          have ih' := ih a ha_lt_s a' b ((eval_fAdd 1 0 2 _).mpr (by
            show Add E a' b a
            rw [← ha_eq, addV_comm hM hNE hb a' ha']
            exact addV_spec hM hNE ha' hb)) ((eval_fCoprime hM hNE 1 0 _).mpr hcop')
          obtain ⟨u, v, hu, hv, huv⟩ := (eval_fBezout hM hNE 1 0 _ ha' hb).mp ih'
          dsimp only [pushValue] at huv
          refine ⟨u, addV hM hNE u v, hu, addV_nat hM hNE hu hv, ?_⟩
          rw [← ha_eq, addV_left_distrib hM hNE hu hb a' ha', mulV_right_distrib hM hNE hu hv hb]
          rcases huv with h1 | h2
          · left
            rw [h1, addV_succ hM hNE (mulV_nat hM hNE hu hb) (mulV_nat hM hNE hv hb)]
          · right
            rw [h2, addV_succ hM hNE (mulV_nat hM hNE hu hb) (mulV_nat hM hNE hu ha')])
  intro s hs a b hab hcop
  have h1 := hInd s hs a b ((eval_fAdd 1 0 2 _).mpr hab) ((eval_fCoprime hM hNE 1 0 _).mpr hcop)
  exact (eval_fBezout hM hNE 1 0 _ hab.1 hab.2.1).mp h1

theorem coprimeV_mul_left (hM : Model E) (hNE : Nonempty V) {a b m : V}
    (ha : NatObject E a) (hb : NatObject E b) (hm : NatObject E m)
    (h1 : CoprimeV hM hNE a m) (h2 : CoprimeV hM hNE b m) :
    CoprimeV hM hNE (mulV hM hNE a b) m := by
  obtain ⟨u, v, hu, hv, huv⟩ := coprime_implies_bezout hM hNE a m ha hm h1
  intro g hg hgab hgm
  have hgb : DividesV hM hNE g b := by
    have h1' : DividesV hM hNE g (mulV hM hNE (mulV hM hNE u a) b) := by
      rw [mulV_assoc hM hNE hu ha b hb]
      exact dividesV_mul_left hM hNE hgab hu
    have h2' : DividesV hM hNE g (mulV hM hNE (mulV hM hNE v m) b) := by
      rw [mulV_assoc hM hNE hv hm b hb, mulV_comm hM hNE hm b hb, ← mulV_assoc hM hNE hv hb m hm]
      exact dividesV_mul_left hM hNE hgm (mulV_nat hM hNE hv hb)
    rcases huv with heq | heq
    · rw [heq, succ_mulV hM hNE (mulV_nat hM hNE hv hm) b hb] at h1'
      exact dividesV_of_add_right hM hNE (mulV_nat hM hNE (mulV_nat hM hNE hv hm) hb) hb h2' h1'
    · rw [heq, succ_mulV hM hNE (mulV_nat hM hNE hu ha) b hb] at h2'
      exact dividesV_of_add_right hM hNE (mulV_nat hM hNE (mulV_nat hM hNE hu ha) hb) hb h1' h2'
  exact h2 g hg hgb hgm

theorem le_of_mul_le_mul_right (hM : Model E) (hNE : Nonempty V) {a b m : V}
    (ha : NatObject E a) (hb : NatObject E b) (hm : NatObject E m)
    (hm_pos : E (zeroV hM hNE) m)
    (hle : mulV hM hNE a m = mulV hM hNE b m ∨ E (mulV hM hNE a m) (mulV hM hNE b m)) :
    a = b ∨ E a b := by
  rcases nat_trichotomy hM hNE a ha b hb with hlt | heq | hgt
  · exact Or.inr hlt
  · exact Or.inl heq
  · exfalso
    obtain ⟨d, hd, hd_eq⟩ := sub_exists hM hNE hb a ha (Or.inr hgt)
    have hd_pos : E (zeroV hM hNE) d := by
      rcases nat_zero_le hM hNE (zeroV_empty hM hNE) d hd with hd0 | hdp
      · rw [← hd0, addV_zero hM hNE hb] at hd_eq
        exact False.elim (mem_irrefl hM hNE b (hd_eq ▸ hgt))
      · exact hdp
    have hdm_pos := mulV_pos hM hNE hd hm hd_pos hm_pos
    have hgt' : E (mulV hM hNE b m) (mulV hM hNE a m) := by
      rw [← hd_eq, mulV_right_distrib hM hNE hb hd hm]
      have := addV_lt_addV_left hM hNE (mulV_nat hM hNE hb hm) (zeroV_nat hM hNE)
        (mulV_nat hM hNE hd hm) hdm_pos
      rwa [addV_zero hM hNE (mulV_nat hM hNE hb hm)] at this
    rcases hle with heq' | hlt'
    · exact mem_irrefl hM hNE _ (heq' ▸ hgt')
    · exact mem_asymm hM hNE hlt' hgt'

theorem crt2_one (hM : Model E) (hNE : Nonempty V) {m₁ m₂ r₁ r₂ u v : V}
    (hm1 : NatObject E m₁) (hm2 : NatObject E m₂) (hr1 : NatObject E r₁) (hr2 : NatObject E r₂)
    (hu : NatObject E u) (hv : NatObject E v)
    (hm1_pos : E (zeroV hM hNE) m₁) (hm2_pos : E (zeroV hM hNE) m₂)
    (hr1_lt : E r₁ m₁) (hr2_lt : E r₂ m₂)
    (hbez : mulV hM hNE u m₁ = succV hM hNE (mulV hM hNE v m₂)) :
    ∃ c, NatObject E c ∧ E c (mulV hM hNE m₁ m₂) ∧
      (∃ q₁, NatObject E q₁ ∧ c = addV hM hNE (mulV hM hNE q₁ m₁) r₁) ∧
      (∃ q₂, NatObject E q₂ ∧ c = addV hM hNE (mulV hM hNE q₂ m₂) r₂) := by
  obtain ⟨q, v0, hq, hv0, hv_eq, hv0_lt⟩ := div_mod_exists hM hNE hm1 hm1_pos v hv
  have h1m1 : DividesV hM hNE m₁ (succV hM hNE (mulV hM hNE v0 m₂)) := by
    have htot : DividesV hM hNE m₁ (addV hM hNE (mulV hM hNE (mulV hM hNE q m₂) m₁)
        (succV hM hNE (mulV hM hNE v0 m₂))) := by
      have hEq : addV hM hNE (mulV hM hNE (mulV hM hNE q m₂) m₁) (succV hM hNE (mulV hM hNE v0 m₂)) =
          mulV hM hNE u m₁ := by
        rw [hbez, addV_succ hM hNE (mulV_nat hM hNE (mulV_nat hM hNE hq hm2) hm1) (mulV_nat hM hNE hv0 hm2),
            hv_eq, mulV_right_distrib hM hNE (mulV_nat hM hNE hq hm1) hv0 hm2,
            mulV_assoc hM hNE hq hm1 m₂ hm2, mulV_comm hM hNE hm1 m₂ hm2, ← mulV_assoc hM hNE hq hm2 m₁ hm1]
      rw [hEq]
      exact ⟨hm1, mulV_nat hM hNE hu hm1, u, hu, rfl⟩
    exact dividesV_of_add_right hM hNE (mulV_nat hM hNE (mulV_nat hM hNE hq hm2) hm1)
      (succV_nat hM hNE (mulV_nat hM hNE hv0 hm2))
      ⟨hm1, mulV_nat hM hNE (mulV_nat hM hNE hq hm2) hm1, mulV hM hNE q m₂, mulV_nat hM hNE hq hm2, rfl⟩ htot
  obtain ⟨_, _, u', hu', hu'_eq⟩ := h1m1
  obtain ⟨d, hd, hm1_eq⟩ := sub_exists hM hNE hv0 m₁ hm1 (Or.inr hv0_lt)
  have hd_pos : E (zeroV hM hNE) d := by
    rcases nat_zero_le hM hNE (zeroV_empty hM hNE) d hd with hd0 | hdp
    · rw [← hd0, addV_zero hM hNE hv0] at hm1_eq
      exact False.elim (mem_irrefl hM hNE v0 (hm1_eq ▸ hv0_lt))
    · exact hdp
  have h1_le_dm2 : oneV hM hNE = mulV hM hNE d m₂ ∨ E (oneV hM hNE) (mulV hM hNE d m₂) :=
    (nat_succ_le_iff hM hNE (zeroV_nat hM hNE) (succV_spec hM hNE _) _ (mulV_nat hM hNE hd hm2)).mp
      (mulV_pos hM hNE hd hm2 hd_pos hm2_pos)
  have hu'm1_le : mulV hM hNE u' m₁ = mulV hM hNE m₂ m₁ ∨ E (mulV hM hNE u' m₁) (mulV hM hNE m₂ m₁) := by
    rw [← hu'_eq, mulV_comm hM hNE hm2 m₁ hm1, ← hm1_eq, mulV_right_distrib hM hNE hv0 hd hm2]
    have hsucc_eq : succV hM hNE (mulV hM hNE v0 m₂) = addV hM hNE (mulV hM hNE v0 m₂) (oneV hM hNE) := by
      rw [oneV, addV_succ hM hNE (mulV_nat hM hNE hv0 hm2) (zeroV_nat hM hNE),
          addV_zero hM hNE (mulV_nat hM hNE hv0 hm2)]
    rw [hsucc_eq]
    rcases h1_le_dm2 with heq | hlt
    · exact Or.inl (heq ▸ rfl)
    · exact Or.inr (addV_lt_addV_left hM hNE (mulV_nat hM hNE hv0 hm2) (oneV_nat hM hNE) (mulV_nat hM hNE hd hm2) hlt)
  have hu'_le_m2 : u' = m₂ ∨ E u' m₂ :=
    le_of_mul_le_mul_right hM hNE hu' hm2 hm1 hm1_pos hu'm1_le
  obtain ⟨w, hw, hm2_eq⟩ := sub_exists hM hNE hu' m₂ hm2 hu'_le_m2
  -- e₁ := d * m₂ = w * m₁ + 1
  have he1_eq : mulV hM hNE d m₂ = succV hM hNE (mulV hM hNE w m₁) := by
    have hsum : addV hM hNE (mulV hM hNE d m₂) (mulV hM hNE v0 m₂) =
        addV hM hNE (succV hM hNE (mulV hM hNE w m₁)) (mulV hM hNE v0 m₂) := by
      calc addV hM hNE (mulV hM hNE d m₂) (mulV hM hNE v0 m₂)
          = mulV hM hNE (addV hM hNE d v0) m₂ :=
              (mulV_right_distrib hM hNE hd hv0 hm2).symm
        _ = mulV hM hNE m₁ m₂ := by rw [addV_comm hM hNE hd v0 hv0, hm1_eq]
        _ = mulV hM hNE m₂ m₁ := mulV_comm hM hNE hm1 m₂ hm2
        _ = mulV hM hNE (addV hM hNE u' w) m₁ := by rw [hm2_eq]
        _ = addV hM hNE (mulV hM hNE u' m₁) (mulV hM hNE w m₁) :=
              mulV_right_distrib hM hNE hu' hw hm1
        _ = addV hM hNE (succV hM hNE (mulV hM hNE v0 m₂)) (mulV hM hNE w m₁) := by rw [← hu'_eq]
        _ = addV hM hNE (mulV hM hNE w m₁) (succV hM hNE (mulV hM hNE v0 m₂)) :=
              addV_comm hM hNE (succV_nat hM hNE (mulV_nat hM hNE hv0 hm2)) (mulV hM hNE w m₁) (mulV_nat hM hNE hw hm1)
        _ = succV hM hNE (addV hM hNE (mulV hM hNE w m₁) (mulV hM hNE v0 m₂)) :=
              addV_succ hM hNE (mulV_nat hM hNE hw hm1) (mulV_nat hM hNE hv0 hm2)
        _ = addV hM hNE (succV hM hNE (mulV hM hNE w m₁)) (mulV hM hNE v0 m₂) :=
              (succ_addV hM hNE (mulV_nat hM hNE hw hm1) (mulV hM hNE v0 m₂) (mulV_nat hM hNE hv0 hm2)).symm
    exact addV_cancel_right hM hNE (mulV_nat hM hNE hd hm2) (succV_nat hM hNE (mulV_nat hM hNE hw hm1))
      (mulV hM hNE v0 m₂) (mulV_nat hM hNE hv0 hm2) hsum
  let e1 := mulV hM hNE d m₂
  let e2 := mulV hM hNE u m₁
  have he1_nat : NatObject E e1 := mulV_nat hM hNE hd hm2
  have he2_nat : NatObject E e2 := mulV_nat hM hNE hu hm1
  let X := addV hM hNE (mulV hM hNE r₁ e1) (mulV hM hNE r₂ e2)
  have hX_nat : NatObject E X := addV_nat hM hNE (mulV_nat hM hNE hr1 he1_nat) (mulV_nat hM hNE hr2 he2_nat)
  obtain ⟨Q, c, hQ, hc, hX_eq, hc_lt⟩ := div_mod_exists hM hNE (mulV_nat hM hNE hm1 hm2)
    (mulV_pos hM hNE hm1 hm2 hm1_pos hm2_pos) X hX_nat
  refine ⟨c, hc, hc_lt, ?_, ?_⟩
  · -- c ≡ r₁ (mod m₁)
    obtain ⟨q1, r1', hq1, hr1', hc_eq1, hr1'_lt⟩ := div_mod_exists hM hNE hm1 hm1_pos c hc
    have hX1 : X = addV hM hNE (mulV hM hNE (addV hM hNE (mulV hM hNE Q m₂) q1) m₁) r1' := by
      rw [hX_eq, hc_eq1, ← addV_assoc hM hNE (mulV_nat hM hNE hQ (mulV_nat hM hNE hm1 hm2)) (mulV_nat hM hNE hq1 hm1) r1' hr1',
          mulV_right_distrib hM hNE (mulV_nat hM hNE hQ hm2) hq1 hm1,
          mulV_assoc hM hNE hQ hm2 m₁ hm1, mulV_comm hM hNE hm2 m₁ hm1]
    have hX2 : X = addV hM hNE (mulV hM hNE (addV hM hNE (mulV hM hNE r₁ w) (mulV hM hNE r₂ u)) m₁) r₁ := by
      show addV hM hNE (mulV hM hNE r₁ e1) (mulV hM hNE r₂ e2) = _
      have he1' : mulV hM hNE r₁ e1 = addV hM hNE (mulV hM hNE (mulV hM hNE r₁ w) m₁) r₁ := by
        show mulV hM hNE r₁ (mulV hM hNE d m₂) = _
        rw [he1_eq, mulV_succ hM hNE hr1 (mulV_nat hM hNE hw hm1), mulV_assoc hM hNE hr1 hw m₁ hm1]
      have he2' : mulV hM hNE r₂ e2 = mulV hM hNE (mulV hM hNE r₂ u) m₁ := by
        show mulV hM hNE r₂ (mulV hM hNE u m₁) = _
        rw [mulV_assoc hM hNE hr2 hu m₁ hm1]
      rw [he1', he2', mulV_right_distrib hM hNE (mulV_nat hM hNE hr1 hw) (mulV_nat hM hNE hr2 hu) hm1,
          addV_assoc hM hNE (mulV_nat hM hNE (mulV_nat hM hNE hr1 hw) hm1) hr1 (mulV hM hNE (mulV hM hNE r₂ u) m₁) (mulV_nat hM hNE (mulV_nat hM hNE hr2 hu) hm1),
          addV_comm hM hNE hr1 _ (mulV_nat hM hNE (mulV_nat hM hNE hr2 hu) hm1),
          ← addV_assoc hM hNE (mulV_nat hM hNE (mulV_nat hM hNE hr1 hw) hm1) (mulV_nat hM hNE (mulV_nat hM hNE hr2 hu) hm1) r₁ hr1]
    have ⟨_, hrr⟩ := div_mod_unique hM hNE hm1
      (addV_nat hM hNE (mulV_nat hM hNE hQ hm2) hq1) hr1'
      (addV_nat hM hNE (mulV_nat hM hNE hr1 hw) (mulV_nat hM hNE hr2 hu)) hr1
      hr1'_lt hr1_lt (hX1.symm.trans hX2)
    exact ⟨q1, hq1, hrr ▸ hc_eq1⟩
  · -- c ≡ r₂ (mod m₂)
    obtain ⟨q2, r2', hq2, hr2', hc_eq2, hr2'_lt⟩ := div_mod_exists hM hNE hm2 hm2_pos c hc
    have hX1 : X = addV hM hNE (mulV hM hNE (addV hM hNE (mulV hM hNE Q m₁) q2) m₂) r2' := by
      rw [hX_eq, hc_eq2, ← addV_assoc hM hNE (mulV_nat hM hNE hQ (mulV_nat hM hNE hm1 hm2)) (mulV_nat hM hNE hq2 hm2) r2' hr2',
          mulV_right_distrib hM hNE (mulV_nat hM hNE hQ hm1) hq2 hm2,
          mulV_assoc hM hNE hQ hm1 m₂ hm2]
    have hX2 : X = addV hM hNE (mulV hM hNE (addV hM hNE (mulV hM hNE r₁ d) (mulV hM hNE r₂ v)) m₂) r₂ := by
      show addV hM hNE (mulV hM hNE r₁ e1) (mulV hM hNE r₂ e2) = _
      have he1' : mulV hM hNE r₁ e1 = mulV hM hNE (mulV hM hNE r₁ d) m₂ := by
        show mulV hM hNE r₁ (mulV hM hNE d m₂) = _
        rw [mulV_assoc hM hNE hr1 hd m₂ hm2]
      have he2' : mulV hM hNE r₂ e2 = addV hM hNE (mulV hM hNE (mulV hM hNE r₂ v) m₂) r₂ := by
        show mulV hM hNE r₂ (mulV hM hNE u m₁) = _
        rw [hbez, mulV_succ hM hNE hr2 (mulV_nat hM hNE hv hm2), mulV_assoc hM hNE hr2 hv m₂ hm2]
      rw [he1', he2', mulV_right_distrib hM hNE (mulV_nat hM hNE hr1 hd) (mulV_nat hM hNE hr2 hv) hm2,
          ← addV_assoc hM hNE (mulV_nat hM hNE (mulV_nat hM hNE hr1 hd) hm2) (mulV_nat hM hNE (mulV_nat hM hNE hr2 hv) hm2) r₂ hr2]
    have ⟨_, hrr⟩ := div_mod_unique hM hNE hm2
      (addV_nat hM hNE (mulV_nat hM hNE hQ hm1) hq2) hr2'
      (addV_nat hM hNE (mulV_nat hM hNE hr1 hd) (mulV_nat hM hNE hr2 hv)) hr2
      hr2'_lt hr2_lt (hX1.symm.trans hX2)
    exact ⟨q2, hq2, hrr ▸ hc_eq2⟩

theorem crt2 (hM : Model E) (hNE : Nonempty V) {m₁ m₂ r₁ r₂ : V}
    (hm1 : NatObject E m₁) (hm2 : NatObject E m₂) (hr1 : NatObject E r₁) (hr2 : NatObject E r₂)
    (hm1_pos : E (zeroV hM hNE) m₁) (hm2_pos : E (zeroV hM hNE) m₂)
    (hr1_lt : E r₁ m₁) (hr2_lt : E r₂ m₂)
    (hcop : CoprimeV hM hNE m₁ m₂) :
    ∃ c, NatObject E c ∧ E c (mulV hM hNE m₁ m₂) ∧
      (∃ q₁, NatObject E q₁ ∧ c = addV hM hNE (mulV hM hNE q₁ m₁) r₁) ∧
      (∃ q₂, NatObject E q₂ ∧ c = addV hM hNE (mulV hM hNE q₂ m₂) r₂) := by
  obtain ⟨u, v, hu, hv, huv⟩ := coprime_implies_bezout hM hNE m₁ m₂ hm1 hm2 hcop
  rcases huv with h1 | h2
  · exact crt2_one hM hNE hm1 hm2 hr1 hr2 hu hv hm1_pos hm2_pos hr1_lt hr2_lt h1
  · obtain ⟨c, hc, hc_lt, hq2, hq1⟩ := crt2_one hM hNE hm2 hm1 hr2 hr1 hv hu hm2_pos hm1_pos hr2_lt hr1_lt h2
    rw [mulV_comm hM hNE hm2 m₁ hm1] at hc_lt
    exact ⟨c, hc, hc_lt, hq1, hq2⟩

theorem exists_common_multiple (hM : Model E) (hNE : Nonempty V) :
    ∀ M, NatObject E M → ∃ d, NatObject E d ∧ E (zeroV hM hNE) d ∧
      ∀ k, NatObject E k → E (zeroV hM hNE) k → (k = M ∨ E k M) → DividesV hM hNE k d := by
  let body : Formula :=
    .ex (.and (fNatObject 0) (.and (.ex (.and (fEmpty 0) (.mem 0 1)))
      (.all (.imp (fNatObject 0) (.imp (.ex (.and (fEmpty 0) (.mem 0 1)))
        (.imp (.or (.eq 0 2) (.mem 0 2)) (fDivides 0 1)))))))
  have hB : Bound body 1 :=
    ⟨bound_fNatObject (by omega), ⟨⟨bound_fEmpty (by omega), ⟨by omega, by omega⟩⟩,
     ⟨bound_fNatObject (by omega), ⟨⟨bound_fEmpty (by omega), ⟨by omega, by omega⟩⟩,
      ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, bound_fDivides (by omega) (by omega)⟩⟩⟩⟩⟩
  have hInd := omega_induction hM hNE 0 body hB (fun _ => Classical.choice hNE)
    (fun z hz => by
      have hz' : z = zeroV hM hNE := empty_unique hM hNE hz (zeroV_empty hM hNE)
      subst hz'
      refine ⟨oneV hM hNE, (eval_fNatObject _ _).mpr (oneV_nat hM hNE),
        ⟨zeroV hM hNE, zeroV_empty hM hNE, zero_lt_succV hM hNE (zeroV_nat hM hNE)⟩,
        fun k _ ⟨z', hz', hz'k⟩ hkle => ?_⟩
      have : z' = zeroV hM hNE := empty_unique hM hNE hz' (zeroV_empty hM hNE)
      subst this
      dsimp only [eval, pushValue] at hkle
      rcases hkle with rfl | hlt
      · exact False.elim (zeroV_empty hM hNE _ hz'k)
      · exact False.elim (zeroV_empty hM hNE _ hlt))
    (fun M M' hM_nat hMM' ih => by
      have hM' : M' = succV hM hNE M := succ_unique hM hNE hMM' (succV_spec hM hNE M)
      subst hM'
      rcases ih with ⟨d, hdF, ⟨z0, hz0, hz0d⟩, hdiv⟩
      have hd : NatObject E d := (eval_fNatObject _ _).mp hdF
      have : z0 = zeroV hM hNE := empty_unique hM hNE hz0 (zeroV_empty hM hNE)
      subst this
      let d' := mulV hM hNE d (succV hM hNE M)
      have hd' : NatObject E d' := mulV_nat hM hNE hd (succV_nat hM hNE hM_nat)
      refine ⟨d', (eval_fNatObject _ _).mpr hd',
        ⟨zeroV hM hNE, zeroV_empty hM hNE, mulV_pos hM hNE hd (succV_nat hM hNE hM_nat) hz0d (zero_lt_succV hM hNE hM_nat)⟩,
        fun k hkF ⟨z1, hz1, hz1k⟩ hkle => ?_⟩
      have hk : NatObject E k := (eval_fNatObject _ _).mp hkF
      have : z1 = zeroV hM hNE := empty_unique hM hNE hz1 (zeroV_empty hM hNE)
      subst this
      apply (eval_fDivides hM hNE 0 1 _).mpr
      show DividesV hM hNE k d'
      dsimp only [eval, pushValue] at hkle
      rcases hkle with hkeq | hklt
      · rw [hkeq]
        exact dividesV_mul_left hM hNE (dividesV_refl hM hNE (succV_nat hM hNE hM_nat)) hd
      · rcases (succV_spec hM hNE M k).mp hklt with hkM | hkM
        · have hkdiv : DividesV hM hNE k d :=
            (eval_fDivides hM hNE 0 1 _).mp (hdiv k hkF ⟨zeroV hM hNE, zeroV_empty hM hNE, hz1k⟩ (Or.inr hkM))
          exact dividesV_mul_right hM hNE hkdiv (succV_nat hM hNE hM_nat)
        · have hkdiv : DividesV hM hNE k d :=
            (eval_fDivides hM hNE 0 1 _).mp (hdiv k hkF ⟨zeroV hM hNE, zeroV_empty hM hNE, hz1k⟩ (Or.inl hkM))
          exact dividesV_mul_right hM hNE hkdiv (succV_nat hM hNE hM_nat))
  intro M hMn
  rcases hInd M hMn with ⟨d, hdF, ⟨z0, hz0, hz0d⟩, hdiv⟩
  have hd : NatObject E d := (eval_fNatObject _ _).mp hdF
  have : z0 = zeroV hM hNE := empty_unique hM hNE hz0 (zeroV_empty hM hNE)
  subst this
  refine ⟨d, hd, hz0d, fun k hk hk_pos hkle => ?_⟩
  exact (eval_fDivides hM hNE 0 1 _).mp
    (hdiv k ((eval_fNatObject _ _).mpr hk) ⟨zeroV hM hNE, zeroV_empty hM hNE, hk_pos⟩ hkle)

theorem beta_moduli_coprime (hM : Model E) (hNE : Nonempty V) {M d i j : V}
    (hMn : NatObject E M) (hd : NatObject E d)
    (hd_mult : ∀ k, NatObject E k → E (zeroV hM hNE) k → (k = M ∨ E k M) → DividesV hM hNE k d)
    (hi : NatObject E i) (hj : NatObject E j) (hij : E i j) (hjM : j = M ∨ E j M) :
    CoprimeV hM hNE (succV hM hNE (mulV hM hNE (succV hM hNE i) d))
      (succV hM hNE (mulV hM hNE (succV hM hNE j) d)) := by
  let mi := succV hM hNE (mulV hM hNE (succV hM hNE i) d)
  let mj := succV hM hNE (mulV hM hNE (succV hM hNE j) d)
  have hsi : NatObject E (succV hM hNE i) := succV_nat hM hNE hi
  have hsj : NatObject E (succV hM hNE j) := succV_nat hM hNE hj
  have hmi : NatObject E mi := succV_nat hM hNE (mulV_nat hM hNE hsi hd)
  have hmj : NatObject E mj := succV_nat hM hNE (mulV_nat hM hNE hsj hd)
  intro g hg hgmi hgmj
  obtain ⟨diff, hdiff, hdiff_eq⟩ := sub_exists hM hNE hi j hj (Or.inr hij)
  have hdiff_pos : E (zeroV hM hNE) diff := by
    rcases nat_zero_le hM hNE (zeroV_empty hM hNE) diff hdiff with h0 | hp
    · rw [← h0, addV_zero hM hNE hi] at hdiff_eq
      exact False.elim (mem_irrefl hM hNE i (hdiff_eq ▸ hij))
    · exact hp
  have hdiff_le_M : diff = M ∨ E diff M := by
    have hdiff_le_j : diff = j ∨ E diff j := by
      have := addV_le_left hM hNE hdiff i hi
      rwa [addV_comm hM hNE hdiff i hi, hdiff_eq] at this
    rcases hdiff_le_j with h1 | h1
    · rw [h1]; exact hjM
    · rcases hjM with h2 | h2
      · rw [← h2]; exact Or.inr h1
      · exact Or.inr (nat_lt_trans hM hNE M hMn diff j h1 h2)
  have hdiff_div_d : DividesV hM hNE diff d := hd_mult diff hdiff hdiff_pos hdiff_le_M
  -- mj = mi + diff * d
  have hmj_eq : mj = addV hM hNE mi (mulV hM hNE diff d) := by
    show succV hM hNE (mulV hM hNE (succV hM hNE j) d) =
      addV hM hNE (succV hM hNE (mulV hM hNE (succV hM hNE i) d)) (mulV hM hNE diff d)
    rw [succ_addV hM hNE (mulV_nat hM hNE hsi hd) _ (mulV_nat hM hNE hdiff hd),
        ← mulV_right_distrib hM hNE hsi hdiff hd,
        succ_addV hM hNE hi diff hdiff, hdiff_eq]
  have hg_diffd : DividesV hM hNE g (mulV hM hNE diff d) :=
    dividesV_of_add_right hM hNE hmi (mulV_nat hM hNE hdiff hd) hgmi (hmj_eq ▸ hgmj)
  have hg_dd : DividesV hM hNE g (mulV hM hNE d d) := by
    rcases hdiff_div_d with ⟨_, _, q, hq, hd_eq⟩
    have hdiffd_div_dd : DividesV hM hNE (mulV hM hNE diff d) (mulV hM hNE d d) :=
      ⟨mulV_nat hM hNE hdiff hd, mulV_nat hM hNE hd hd, q, hq, by
        rw [← mulV_assoc hM hNE hq hdiff d hd, ← hd_eq]⟩
    exact dividesV_trans hM hNE hg_diffd hdiffd_div_dd
  -- Let kd = (i + 1) * d. g ∣ 1 + kd and g ∣ d*d → g ∣ kd * (1 + kd) = kd + kd^2 → g ∣ kd → g ∣ 1
  let kd := mulV hM hNE (succV hM hNE i) d
  have hkd : NatObject E kd := mulV_nat hM hNE hsi hd
  have hg_kdsq : DividesV hM hNE g (mulV hM hNE kd kd) := by
    have hEq : mulV hM hNE kd kd = mulV hM hNE (mulV hM hNE (succV hM hNE i) (succV hM hNE i)) (mulV hM hNE d d) := by
      show mulV hM hNE (mulV hM hNE (succV hM hNE i) d) (mulV hM hNE (succV hM hNE i) d) = _
      rw [mulV_assoc hM hNE hsi hd _ hkd, ← mulV_assoc hM hNE hd hsi d hd,
          mulV_comm hM hNE hd (succV hM hNE i) hsi, mulV_assoc hM hNE hsi hd d hd,
          ← mulV_assoc hM hNE hsi hsi (mulV hM hNE d d) (mulV_nat hM hNE hd hd)]
    rw [hEq]
    exact dividesV_mul_left hM hNE hg_dd (mulV_nat hM hNE hsi hsi)
  have hg_kd_mi : DividesV hM hNE g (addV hM hNE (mulV hM hNE kd kd) kd) := by
    have hEq : addV hM hNE (mulV hM hNE kd kd) kd = mulV hM hNE kd mi := by
      show _ = mulV hM hNE kd (succV hM hNE kd)
      rw [mulV_succ hM hNE hkd hkd]
    rw [hEq]
    exact dividesV_mul_left hM hNE hgmi hkd
  have hg_kd : DividesV hM hNE g kd :=
    dividesV_of_add_right hM hNE (mulV_nat hM hNE hkd hkd) hkd hg_kdsq hg_kd_mi
  have hmi_add : mi = addV hM hNE kd (oneV hM hNE) := by
    show succV hM hNE kd = addV hM hNE kd (succV hM hNE (zeroV hM hNE))
    rw [addV_succ hM hNE hkd (zeroV_nat hM hNE), addV_zero hM hNE hkd]
  have hg_one : DividesV hM hNE g (oneV hM hNE) :=
    dividesV_of_add_right hM hNE hkd (oneV_nat hM hNE) hg_kd (hmi_add ▸ hgmi)
  exact dividesV_one_eq hM hNE hg_one

def BetaV (hM : Model E) (hNE : Nonempty V) (c d i x : V) : Prop :=
  NatObject E c ∧ NatObject E d ∧ NatObject E i ∧ NatObject E x ∧
  ∃ q, NatObject E q ∧
    c = addV hM hNE (mulV hM hNE q (succV hM hNE (mulV hM hNE (succV hM hNE i) d))) x ∧
    E x (succV hM hNE (mulV hM hNE (succV hM hNE i) d))

def fBeta (c d i x : Nat) : Formula :=
  .and (fNatObject c) (.and (fNatObject d) (.and (fNatObject i) (.and (fNatObject x)
    (.ex (.ex (.ex (.ex (.ex
      (.and (fSucc (i + 5) 4)
      (.and (fMul 4 (d + 5) 3)
      (.and (fSucc 3 2)
      (.and (fMul 1 2 0)
      (.and (fAdd 0 (x + 5) (c + 5)) (.mem (x + 5) 2))))))))))))))

theorem bound_fBeta {c d i x n : Nat} (hc : c < n) (hd : d < n) (hi : i < n) (hx : x < n) :
    Bound (fBeta c d i x) n :=
  ⟨bound_fNatObject hc, bound_fNatObject hd, bound_fNatObject hi, bound_fNatObject hx,
   bound_fSucc (by omega) (by omega), bound_fMul (by omega) (by omega) (by omega),
   bound_fSucc (by omega) (by omega), bound_fMul (by omega) (by omega) (by omega),
   bound_fAdd (by omega) (by omega) (by omega), ⟨by omega, by omega⟩⟩

theorem eval_fBeta (hM : Model E) (hNE : Nonempty V) (c d i x : Nat) (s : Nat → V) :
    eval E (fBeta c d i x) s ↔ BetaV hM hNE (s c) (s d) (s i) (s x) := by
  constructor
  · rintro ⟨hcF, hdF, hiF, hxF, si, sid, m, q, qm, hsi, hsid, hm, hqm, hadd, hxm⟩
    have hc := (eval_fNatObject _ _).mp hcF
    have hd := (eval_fNatObject _ _).mp hdF
    have hi := (eval_fNatObject _ _).mp hiF
    have hx := (eval_fNatObject _ _).mp hxF
    have hsi' : si = succV hM hNE (s i) := succ_unique hM hNE ((eval_fSucc _ _ _).mp hsi) (succV_spec hM hNE _)
    have hsid' : sid = mulV hM hNE (succV hM hNE (s i)) (s d) :=
      (mul_iff_eq hM hNE (succV_nat hM hNE hi) hd).mp (hsi' ▸ (eval_fMul _ _ _ _).mp hsid)
    have hm' : m = succV hM hNE (mulV hM hNE (succV hM hNE (s i)) (s d)) :=
      succ_unique hM hNE (hsid' ▸ (eval_fSucc _ _ _).mp hm) (succV_spec hM hNE _)
    have hqmF := (eval_fMul _ _ _ _).mp hqm
    have hq := hqmF.1
    have hqm' : qm = mulV hM hNE q m := (mul_iff_eq hM hNE hq (hm' ▸ succV_nat hM hNE (mulV_nat hM hNE (succV_nat hM hNE hi) hd))).mp hqmF
    have haddF := (eval_fAdd _ _ _ _).mp hadd
    have hc_eq : s c = addV hM hNE qm (s x) := (add_iff_eq hM hNE hqmF.2.2.1 hx).mp haddF
    exact ⟨hc, hd, hi, hx, q, hq, hm' ▸ hqm' ▸ hc_eq, hm' ▸ hxm⟩
  · rintro ⟨hc, hd, hi, hx, q, hq, hc_eq, hxm⟩
    let si := succV hM hNE (s i)
    let sid := mulV hM hNE si (s d)
    let m := succV hM hNE sid
    let qm := mulV hM hNE q m
    have hsi : NatObject E si := succV_nat hM hNE hi
    have hsid : NatObject E sid := mulV_nat hM hNE hsi hd
    have hm : NatObject E m := succV_nat hM hNE hsid
    refine ⟨(eval_fNatObject _ _).mpr hc, (eval_fNatObject _ _).mpr hd,
      (eval_fNatObject _ _).mpr hi, (eval_fNatObject _ _).mpr hx,
      si, sid, m, q, qm,
      (eval_fSucc (i + 5) 4 _).mpr (succV_spec hM hNE (s i)),
      (eval_fMul 4 (d + 5) 3 _).mpr (mulV_spec hM hNE hsi hd),
      (eval_fSucc 3 2 _).mpr (succV_spec hM hNE sid),
      (eval_fMul 1 2 0 _).mpr (mulV_spec hM hNE hq hm),
      (eval_fAdd 0 (x + 5) (c + 5) _).mpr (by
        show Add E qm (s x) (s c)
        rw [hc_eq]; exact addV_spec hM hNE (mulV_nat hM hNE hq hm) hx),
      hxm⟩

theorem betaV_exists_val (hM : Model E) (hNE : Nonempty V) {c d i : V}
    (hc : NatObject E c) (hd : NatObject E d) (hi : NatObject E i) :
    ∃ x, BetaV hM hNE c d i x := by
  let m := succV hM hNE (mulV hM hNE (succV hM hNE i) d)
  have hm : NatObject E m := succV_nat hM hNE (mulV_nat hM hNE (succV_nat hM hNE hi) hd)
  obtain ⟨q, x, hq, hx, hc_eq, hxm⟩ :=
    div_mod_exists hM hNE hm (zero_lt_succV hM hNE (mulV_nat hM hNE (succV_nat hM hNE hi) hd)) c hc
  exact ⟨x, hc, hd, hi, hx, q, hq, hc_eq, hxm⟩

theorem betaV_unique (hM : Model E) (hNE : Nonempty V) {c d i x₁ x₂ : V}
    (h1 : BetaV hM hNE c d i x₁) (h2 : BetaV hM hNE c d i x₂) : x₁ = x₂ := by
  rcases h1 with ⟨_, hd, hi, hx1, q1, hq1, hc1, hlt1⟩
  rcases h2 with ⟨_, _, _, hx2, q2, hq2, hc2, hlt2⟩
  let m := succV hM hNE (mulV hM hNE (succV hM hNE i) d)
  have hm : NatObject E m := succV_nat hM hNE (mulV_nat hM hNE (succV_nat hM hNE hi) hd)
  exact (div_mod_unique hM hNE hm hq1 hx1 hq2 hx2 hlt1 hlt2 (hc1.symm.trans hc2)).2

theorem functionOn_exists_of_beta (hM : Model E) (hNE : Nonempty V) {c d : V}
    (hc : NatObject E c) (hd : NatObject E d) :
    ∀ dom, NatObject E dom →
      ∃ f, FunctionOn E f dom ∧ ∀ i x, E i dom → (At E f i x ↔ BetaV hM hNE c d i x) := by
  let body : Formula :=
    .ex (.and (fFunctionOn 0 1)
      (.all (.all (.imp (.mem 1 3) (fIff (fAt 2 1 0) (fBeta 4 5 1 0))))))
  have hB : Bound body 3 :=
    ⟨bound_fFunctionOn (by omega) (by omega),
     ⟨⟨by omega, by omega⟩, bound_fIff (bound_fAt (by omega) (by omega) (by omega))
       (bound_fBeta (by omega) (by omega) (by omega) (by omega))⟩⟩
  let env : Nat → V := fun k => if k = 0 then c else d
  have hInd := omega_induction hM hNE 2 body hB env
    (fun z hz => by
      refine ⟨z, (eval_fFunctionOn 0 1 _).mpr ⟨fun x hx => False.elim (hz x hx), fun p hp => False.elim (hz p hp)⟩,
        fun i x hi => False.elim (hz i hi)⟩)
    (fun k k' hk hkk' ih => by
      rcases ih with ⟨f, hfunF, hat⟩
      have hfun : FunctionOn E f k := (eval_fFunctionOn 0 1 _).mp hfunF
      obtain ⟨y, hy⟩ := betaV_exists_val hM hNE hc hd hk
      obtain ⟨f', hfun', hf'at⟩ := functionOn_extend hM hNE hfun hkk'
      refine ⟨f', (eval_fFunctionOn 0 1 _).mpr hfun', fun i x hi => ?_⟩
      apply (eval_fIff _ _ _).mpr
      show eval E (fAt 2 1 0) (pushValue (pushValue (pushValue (pushValue env k') f') i) x) ↔
           eval E (fBeta 4 5 1 0) (pushValue (pushValue (pushValue (pushValue env k') f') i) x)
      rw [eval_fAt, eval_fBeta hM hNE]
      show At E f' i x ↔ BetaV hM hNE c d i x
      rw [hf'at]
      rcases (hkk' i).mp hi with hik | hik
      · have hprev := (eval_fIff _ _ _).mp (hat i x hik)
        rw [eval_fAt, eval_fBeta hM hNE] at hprev
        constructor
        · rintro (hfx | ⟨rfl, rfl⟩)
          · exact hprev.mp hfx
          · exact False.elim (mem_irrefl hM hNE i hik)
        · intro hb; exact Or.inl (hprev.mpr hb)
      · rw [hik]
        constructor
        · rintro (⟨q, hqf, hq⟩ | ⟨_, rfl⟩)
          · obtain ⟨u, v, huk, huv⟩ := hfun.2 q hqf
            have hku := (orderedPair_inj hq huv).1
            exact False.elim (mem_irrefl hM hNE k (hku ▸ huk))
          · exact hy
        · intro hb; exact Or.inr ⟨rfl, betaV_unique hM hNE hb hy⟩)
  intro dom hdom
  rcases hInd dom hdom with ⟨f, hfunF, hat⟩
  refine ⟨f, (eval_fFunctionOn 0 1 _).mp hfunF, fun i x hi => ?_⟩
  have h1 := (eval_fIff _ _ _).mp (hat i x hi)
  rwa [eval_fAt, eval_fBeta hM hNE] at h1

theorem exists_functionOn_bound (hM : Model E) (hNE : Nonempty V) {f dom : V}
    (hdom : NatObject E dom) (hfun : FunctionOn E f dom)
    (hnat : ∀ i x, E i dom → At E f i x → NatObject E x) :
    ∀ k, NatObject E k → (k = dom ∨ E k dom) →
      ∃ M, NatObject E M ∧ (dom = M ∨ E dom M) ∧ ∀ i x, E i k → At E f i x → E x M := by
  let body : Formula :=
    .imp (.or (.eq 0 1) (.mem 0 1))
      (.ex (.and (fNatObject 0) (.and (.or (.eq 2 0) (.mem 2 0))
        (.all (.all (.imp (.mem 1 3) (.imp (fAt 5 1 0) (.mem 0 2))))))))
  have hB : Bound body 3 :=
    ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩,
     ⟨bound_fNatObject (by omega), ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩,
      ⟨⟨by omega, by omega⟩, ⟨bound_fAt (by omega) (by omega) (by omega), ⟨by omega, by omega⟩⟩⟩⟩⟩⟩
  let env : Nat → V := fun i => if i = 0 then dom else f
  have hInd := omega_induction hM hNE 2 body hB env
    (fun z hz _ => by
      refine ⟨dom, (eval_fNatObject _ _).mpr hdom, Or.inl rfl, fun i x hi _ => False.elim (hz i hi)⟩)
    (fun k k' hk hkk' ih hkle => by
      simp only [eval, pushValue, env, ↓reduceIte] at hkle
      have hk_lt_dom : E k dom := by
        rcases hkle with hkeq | hklt
        · rw [← hkeq]; exact (hkk' k).mpr (Or.inr rfl)
        · exact nat_lt_trans hM hNE dom hdom k k' ((hkk' k).mpr (Or.inr rfl)) hklt
      rcases ih (Or.inr hk_lt_dom) with ⟨M, hMF, hdomM, hbound⟩
      have hMn : NatObject E M := (eval_fNatObject _ _).mp hMF
      obtain ⟨y, hfky, huniq⟩ := hfun.1 k hk_lt_dom
      have hy : NatObject E y := hnat k y hk_lt_dom hfky
      let M' := succV hM hNE (addV hM hNE M y)
      have hM'n : NatObject E M' := succV_nat hM hNE (addV_nat hM hNE hMn hy)
      have hM_lt_M' : E M M' := by
        rcases addV_le_left hM hNE hMn y hy with h | h
        · exact (succV_spec hM hNE _ M).mpr (Or.inr h)
        · exact (succV_spec hM hNE _ M).mpr (Or.inl h)
      have hy_lt_M' : E y M' := by
        have hyle := addV_le_left hM hNE hy M hMn
        rw [addV_comm hM hNE hy M hMn] at hyle
        rcases hyle with h | h
        · exact (succV_spec hM hNE _ y).mpr (Or.inr h)
        · exact (succV_spec hM hNE _ y).mpr (Or.inl h)
      have hdomM' : dom = M' ∨ E dom M' := by
        simp only [eval, pushValue, env, ↓reduceIte] at hdomM
        rcases hdomM with h | h
        · exact Or.inr (h ▸ hM_lt_M')
        · exact Or.inr (nat_lt_trans hM hNE M' hM'n dom M h hM_lt_M')
      refine ⟨M', (eval_fNatObject _ _).mpr hM'n, hdomM', fun i x hi hfix => ?_⟩
      rcases (hkk' i).mp hi with hik | hik
      · have hxM : E x M := hbound i x hik hfix
        exact nat_lt_trans hM hNE M' hM'n x M hxM hM_lt_M'
      · have hfix' : At E f k x := hik ▸ ((eval_fAt _ _ _ _).mp hfix)
        have hxy : x = y := huniq x hfix'
        exact hxy ▸ hy_lt_M')
  intro k hk hkle
  rcases hInd k hk hkle with ⟨M, hMF, hdomM, hbound⟩
  refine ⟨M, (eval_fNatObject _ _).mp hMF, hdomM, fun i x hi hfix => ?_⟩
  exact hbound i x hi ((eval_fAt _ _ _ _).mpr hfix)

theorem beta_exists_of_functionOn (hM : Model E) (hNE : Nonempty V) {f code dom : V}
    (hcode : NatObject E code) (hdom : Succ E code dom) (hfun : FunctionOn E f dom)
    (hnat : ∀ i x, E i dom → At E f i x → NatObject E x) :
    ∃ c d, NatObject E c ∧ NatObject E d ∧
      ∀ i x, E i dom → At E f i x → BetaV hM hNE c d i x := by
  have hdom_nat : NatObject E dom := nat_succ hM hNE hcode hdom
  obtain ⟨M, hMn, hdomM, hbound⟩ :=
    exists_functionOn_bound hM hNE hdom_nat hfun hnat dom hdom_nat (Or.inl rfl)
  obtain ⟨d, hd, hd_pos, hd_mult⟩ := exists_common_multiple hM hNE M hMn
  -- Induct on k ≤ dom: ∃ P c, 0 < P ∧ c < P ∧
  --   (∀ i ∈ k, ∀ x, At f i x → Beta c d i x) ∧
  --   (∀ i ∈ k, Divides (1 + (i+1)*d) P) ∧
  --   (∀ j ∈ dom, (k = j ∨ k < j) → Coprime P (1 + (j+1)*d))
  -- Parameters: env 0 = dom, env 1 = f, env 2 = d
  -- Wait: inside body, var 0 is k, var 1 = dom, var 2 = f, var 3 = d
  let fMod (j dIdx mIdx : Nat) : Formula :=
    .ex (.ex (.and (fSucc (j + 2) 1) (.and (fMul 1 (dIdx + 2) 0) (fSucc 0 (mIdx + 2)))))
  have bound_fMod : ∀ j dIdx mIdx n, j < n → dIdx < n → mIdx < n → Bound (fMod j dIdx mIdx) n :=
    fun _ _ _ _ hj hd' hm =>
      ⟨bound_fSucc (by omega) (by omega), bound_fMul (by omega) (by omega) (by omega),
       bound_fSucc (by omega) (by omega)⟩
  have eval_fMod : ∀ j dIdx mIdx (s : Nat → V), NatObject E (s j) → NatObject E (s dIdx) →
      (eval E (fMod j dIdx mIdx) s ↔ s mIdx = succV hM hNE (mulV hM hNE (succV hM hNE (s j)) (s dIdx))) := by
    intro j dIdx mIdx s hj' hd'
    constructor
    · rintro ⟨sj, sjd, hsj, hsjd, hm⟩
      have hsj' := succ_unique hM hNE ((eval_fSucc _ _ _).mp hsj) (succV_spec hM hNE (s j))
      have hsjd' := (mul_iff_eq hM hNE (succV_nat hM hNE hj') hd').mp (hsj' ▸ (eval_fMul _ _ _ _).mp hsjd)
      exact succ_unique hM hNE (hsjd' ▸ (eval_fSucc _ _ _).mp hm) (succV_spec hM hNE _)
    · intro heq
      refine ⟨succV hM hNE (s j), mulV hM hNE (succV hM hNE (s j)) (s dIdx),
        (eval_fSucc (j + 2) 1 _).mpr (succV_spec hM hNE (s j)),
        (eval_fMul 1 (dIdx + 2) 0 _).mpr (mulV_spec hM hNE (succV_nat hM hNE hj') hd'),
        (eval_fSucc 0 (mIdx + 2) _).mpr (by
          show Succ E (mulV hM hNE (succV hM hNE (s j)) (s dIdx)) (s mIdx)
          rw [heq]; exact succV_spec hM hNE _)⟩
  let body : Formula :=
    .imp (.or (.eq 0 1) (.mem 0 1))
      (.ex (.ex
        (.and (fNatObject 1) (.and (fNatObject 0)
        (.and (.ex (.and (fEmpty 0) (.mem 0 2)))
        (.and (.mem 0 1)
        (.and (.all (.all (.imp (.mem 1 4) (.imp (fAt 6 1 0) (fBeta 2 7 1 0)))))
        (.and (.all (.imp (.mem 0 3) (.all (.imp (fMod 1 7 0) (fDivides 0 3)))))
          (.all (.imp (.mem 0 4) (.imp (.or (.eq 3 0) (.mem 3 0))
            (.all (.imp (fMod 1 7 0) (fCoprime 3 0))))))))))))))
  have hB : Bound body 4 :=
    ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩,
     ⟨bound_fNatObject (by omega), bound_fNatObject (by omega),
      ⟨bound_fEmpty (by omega), ⟨by omega, by omega⟩⟩,
      ⟨by omega, by omega⟩,
      ⟨⟨by omega, by omega⟩, ⟨bound_fAt (by omega) (by omega) (by omega),
        bound_fBeta (by omega) (by omega) (by omega) (by omega)⟩⟩,
      ⟨⟨by omega, by omega⟩, ⟨bound_fMod _ _ _ _ (by omega) (by omega) (by omega),
        bound_fDivides (by omega) (by omega)⟩⟩,
      ⟨⟨by omega, by omega⟩, ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩,
        ⟨bound_fMod _ _ _ _ (by omega) (by omega) (by omega),
          bound_fCoprime (by omega) (by omega)⟩⟩⟩⟩⟩
  let env : Nat → V := fun i => if i = 0 then dom else if i = 1 then f else d
  have hInd := omega_induction hM hNE 3 body hB env
    (fun z hz _ => by
      have hz' : z = zeroV hM hNE := empty_unique hM hNE hz (zeroV_empty hM hNE)
      subst hz'
      refine ⟨oneV hM hNE, zeroV hM hNE,
        (eval_fNatObject _ _).mpr (oneV_nat hM hNE),
        (eval_fNatObject _ _).mpr (zeroV_nat hM hNE),
        ⟨zeroV hM hNE, zeroV_empty hM hNE, zero_lt_succV hM hNE (zeroV_nat hM hNE)⟩,
        zero_lt_succV hM hNE (zeroV_nat hM hNE),
        fun i _ hi _ => False.elim (zeroV_empty hM hNE i hi),
        fun i hi => False.elim (zeroV_empty hM hNE i hi),
        fun j _ _ m _ => (eval_fCoprime hM hNE 3 0 _).mpr (fun g _ hg1 _ => dividesV_one_eq hM hNE hg1)⟩)
    (fun k k' hk hkk' ih hkle => by
      simp only [eval, pushValue, env, ↓reduceIte] at hkle
      have hk_lt_dom : E k dom := by
        rcases hkle with hkeq | hklt
        · rw [← hkeq]; exact (hkk' k).mpr (Or.inr rfl)
        · exact nat_lt_trans hM hNE dom hdom_nat k k' ((hkk' k).mpr (Or.inr rfl)) hklt
      rcases ih (Or.inr hk_lt_dom) with ⟨P, c, hPF, hcF, ⟨z0, hz0, hz0P⟩, hcP, hbeta, hdivP, hcopP⟩
      have hPn : NatObject E P := (eval_fNatObject _ _).mp hPF
      have hcn : NatObject E c := (eval_fNatObject _ _).mp hcF
      have : z0 = zeroV hM hNE := empty_unique hM hNE hz0 (zeroV_empty hM hNE)
      subst this
      obtain ⟨yk, hfkyk, huniq_yk⟩ := hfun.1 k hk_lt_dom
      have hyk : NatObject E yk := hnat k yk hk_lt_dom hfkyk
      let mk := succV hM hNE (mulV hM hNE (succV hM hNE k) d)
      have hmk : NatObject E mk := succV_nat hM hNE (mulV_nat hM hNE (succV_nat hM hNE hk) hd)
      have hmk_pos : E (zeroV hM hNE) mk := zero_lt_succV hM hNE (mulV_nat hM hNE (succV_nat hM hNE hk) hd)
      -- yk < M ≤ d < 1 + (k+1)*d = mk
      have hyk_lt_mk : E yk mk := by
        have hyk_lt_M : E yk M := hbound k yk hk_lt_dom hfkyk
        have hM_le_d : M = d ∨ E M d := by
          rcases nat_zero_le hM hNE (zeroV_empty hM hNE) M hMn with hM0 | hMpos
          · exact Or.inr (hM0 ▸ hd_pos)
          · obtain ⟨_, _, q, hq, hd_eq⟩ := hd_mult M hMn hMpos (Or.inl rfl)
            rcases nat_zero_le hM hNE (zeroV_empty hM hNE) q hq with hq0 | hqpos
            · rw [← hq0, zero_mulV hM hNE M hMn] at hd_eq
              exact False.elim (zeroV_empty hM hNE _ (hd_eq ▸ hd_pos))
            · have h1q := (nat_succ_le_iff hM hNE (zeroV_nat hM hNE) (succV_spec hM hNE _) q hq).mp hqpos
              obtain ⟨q', hq', hq_eq⟩ := sub_exists hM hNE (oneV_nat hM hNE) q hq h1q
              rw [← hq_eq, mulV_right_distrib hM hNE (oneV_nat hM hNE) hq' hMn, one_mulV hM hNE hMn] at hd_eq
              rw [hd_eq]
              exact addV_le_left hM hNE hMn (mulV hM hNE q' M) (mulV_nat hM hNE hq' hMn)
        have hd_lt_mk : E d mk := by
          have hd_le_skd : d = mulV hM hNE (succV hM hNE k) d ∨ E d (mulV hM hNE (succV hM hNE k) d) := by
            rw [succ_mulV hM hNE hk d hd, addV_comm hM hNE (mulV_nat hM hNE hk hd) d hd]
            exact addV_le_left hM hNE hd (mulV hM hNE k d) (mulV_nat hM hNE hk hd)
          rcases hd_le_skd with h | h
          · exact (succV_spec hM hNE _ d).mpr (Or.inr h)
          · exact (succV_spec hM hNE _ d).mpr (Or.inl h)
        have hyk_lt_d : E yk d := by
          rcases hM_le_d with h | h
          · exact h ▸ hyk_lt_M
          · exact nat_lt_trans hM hNE d hd yk M hyk_lt_M h
        exact nat_lt_trans hM hNE mk hmk yk d hyk_lt_d hd_lt_mk
      have hcop_P_mk : CoprimeV hM hNE P mk := by
        have h1 := hcopP k hk_lt_dom (Or.inl rfl) mk ((eval_fMod 1 7 0 _ hk hd).mpr rfl)
        exact (eval_fCoprime hM hNE 3 0 _).mp h1
      obtain ⟨c', hc', hc'_lt, ⟨qP, hqP, hc'_eqP⟩, ⟨qmk, hqmk, hc'_eqmk⟩⟩ :=
        crt2 hM hNE hPn hmk hcn hyk hz0P hmk_pos hcP hyk_lt_mk hcop_P_mk
      let P' := mulV hM hNE P mk
      have hP'n : NatObject E P' := mulV_nat hM hNE hPn hmk
      refine ⟨P', c', (eval_fNatObject _ _).mpr hP'n, (eval_fNatObject _ _).mpr hc',
        ⟨zeroV hM hNE, zeroV_empty hM hNE, mulV_pos hM hNE hPn hmk hz0P hmk_pos⟩,
        hc'_lt, ?_, ?_, ?_⟩
      · -- Beta agrees on all i ∈ k'
        intro i x hi hfix
        rw [eval_fBeta hM hNE]
        show BetaV hM hNE c' d i x
        have hfix' : At E f i x := (eval_fAt _ _ _ _).mp hfix
        rcases (hkk' i).mp hi with hik | hik
        · have hbi : BetaV hM hNE c d i x :=
            (eval_fBeta hM hNE 2 7 1 0 _).mp (hbeta i x hik hfix)
          rcases hbi with ⟨_, _, hi_nat, hx_nat, qi, hqi, hc_eq_i, hx_lt_mi⟩
          let mi := succV hM hNE (mulV hM hNE (succV hM hNE i) d)
          have hmi_nat : NatObject E mi := succV_nat hM hNE (mulV_nat hM hNE (succV_nat hM hNE hi_nat) hd)
          have hmi_div_P : DividesV hM hNE mi P :=
            (eval_fDivides hM hNE 0 3 _).mp (hdivP i hik mi ((eval_fMod 1 7 0 _ hi_nat hd).mpr rfl))
          obtain ⟨_, _, qmi, hqmi, hP_eq_mi⟩ := hmi_div_P
          refine ⟨hc', hd, hi_nat, hx_nat, addV hM hNE (mulV hM hNE qP qmi) qi,
            addV_nat hM hNE (mulV_nat hM hNE hqP hqmi) hqi, ?_, hx_lt_mi⟩
          rw [hc'_eqP, hc_eq_i, hP_eq_mi, mulV_right_distrib hM hNE (mulV_nat hM hNE hqP hqmi) hqi hmi_nat,
              mulV_assoc hM hNE hqP hqmi mi hmi_nat,
              addV_assoc hM hNE (mulV_nat hM hNE hqP (mulV_nat hM hNE hqmi hmi_nat)) (mulV_nat hM hNE hqi hmi_nat) x hx_nat]
        · rw [hik] at hfix' ⊢
          have hxyk : x = yk := huniq_yk x hfix'
          rw [hxyk]
          exact ⟨hc', hd, hk, hyk, qmk, hqmk, hc'_eqmk, hyk_lt_mk⟩
      · -- Divisibility of P' by m_i for i ∈ k'
        intro i hi m hmF
        have hi_nat : NatObject E i := nat_mem_is_nat hM hNE k' (nat_succ hM hNE hk hkk') i hi
        have hm_eq : m = succV hM hNE (mulV hM hNE (succV hM hNE i) d) :=
          (eval_fMod 1 7 0 _ hi_nat hd).mp hmF
        apply (eval_fDivides hM hNE 0 3 _).mpr
        show DividesV hM hNE m P'
        rcases (hkk' i).mp hi with hik | hik
        · have hmi_div_P : DividesV hM hNE m P :=
            (eval_fDivides hM hNE 0 3 _).mp (hdivP i hik m ((eval_fMod 1 7 0 _ hi_nat hd).mpr hm_eq))
          exact dividesV_mul_right hM hNE hmi_div_P hmk
        · rw [hm_eq, hik]
          exact dividesV_mul_left hM hNE (dividesV_refl hM hNE hmk) hPn
      · -- Coprimality of P' with m_j for k' ≤ j < dom
        intro j hjdom hjge m hmF
        have hj_nat : NatObject E j := nat_mem_is_nat hM hNE dom hdom_nat j hjdom
        have hm_eq : m = succV hM hNE (mulV hM hNE (succV hM hNE j) d) :=
          (eval_fMod 1 7 0 _ hj_nat hd).mp hmF
        dsimp only [eval, pushValue, env] at hjge
        have hkj : E k j := (nat_succ_le_iff hM hNE hk hkk' j hj_nat).mpr hjge
        have hcop_P_m : CoprimeV hM hNE P m :=
          (eval_fCoprime hM hNE 3 0 _).mp (hcopP j hjdom (Or.inr hkj) m ((eval_fMod 1 7 0 _ hj_nat hd).mpr hm_eq))
        have hjM : j = M ∨ E j M := by
          rcases hdomM with h | h
          · exact Or.inr (h ▸ hjdom)
          · exact Or.inr (nat_lt_trans hM hNE M hMn j dom hjdom h)
        have hcop_mk_m : CoprimeV hM hNE mk m :=
          hm_eq ▸ beta_moduli_coprime hM hNE hMn hd hd_mult hk hj_nat hkj hjM
        apply (eval_fCoprime hM hNE 3 0 _).mpr
        show CoprimeV hM hNE P' m
        exact coprimeV_mul_left hM hNE hPn hmk (hm_eq ▸ succV_nat hM hNE (mulV_nat hM hNE (succV_nat hM hNE hj_nat) hd))
          hcop_P_m hcop_mk_m)
  rcases hInd dom hdom_nat (Or.inl rfl) with ⟨_, c, _, hcF, _, _, hbeta, _, _⟩
  refine ⟨c, d, (eval_fNatObject _ _).mp hcF, hd, fun i x hi hfix => ?_⟩
  exact (eval_fBeta hM hNE 2 7 1 0 _).mp (hbeta i x hi ((eval_fAt _ _ _ _).mpr hfix))


/-! ### Part 4: Exact `fBeta` Equivalence and Internal Derivation Closure -/

theorem fBeta_eq_chiGate (c d i x : Nat) :
    SigmaBridgeDev.fBeta c d i x = PalomarZF207ChiGate.fBeta c d i x := rfl

theorem nat_zero_or_succ (hM : Model E) (hNE : Nonempty V) :
    ∀ x, NatObject E x → Empty E x ∨ ∃ p, NatObject E p ∧ Succ E p x := by
  let body : Formula := .or (fEmpty 0) (.ex (.and (fNatObject 0) (fSucc 0 1)))
  have hB : Bound body 1 := ⟨bound_fEmpty (by omega), ⟨bound_fNatObject (by omega), bound_fSucc (by omega) (by omega)⟩⟩
  have hInd := omega_induction hM hNE 0 body hB (fun _ => zeroV hM hNE)
    (fun z hz => Or.inl ((eval_fEmpty 0 _).mpr hz))
    (fun k k' hk hkk' _ =>
      Or.inr ⟨k, (eval_fNatObject 0 _).mpr hk, (eval_fSucc 0 1 _).mpr hkk'⟩)
  intro x hx
  rcases hInd x hx with hz | ⟨p, hp, hpx⟩
  · exact Or.inl ((eval_fEmpty 0 _).mp hz)
  · exact Or.inr ⟨p, (eval_fNatObject 0 _).mp hp, (eval_fSucc 0 1 _).mp hpx⟩

theorem functionOn_concat (hM : Model E) (hNE : Nonempty V) {len1 f1 len2 f2 : V}
    (hlen1 : NatObject E len1) (hlen2 : NatObject E len2)
    (hf1 : FunctionOn E f1 len1) (hf2 : FunctionOn E f2 len2) :
    ∃ g, FunctionOn E g (addV hM hNE len1 len2) ∧
      (∀ i x, E i len1 → (At E g i x ↔ At E f1 i x)) ∧
      (∀ j x, E j len2 → (At E g (addV hM hNE len1 j) x ↔ At E f2 j x)) := by
  let body : Formula :=
    .imp (.or (.eq 0 3) (.mem 0 3))
      (.ex (.ex
        (.and (fAdd 3 2 1)
        (.and (fFunctionOn 0 1)
        (.and (.all (.all (.imp (.mem 1 5) (fIff (fAt 2 1 0) (fAt 6 1 0)))))
          (.all (.all (.imp (.mem 1 4) (.ex (.and (fAdd 6 2 0) (fIff (fAt 3 0 1) (fAt 9 2 1))))))))))))
  have hB : Bound body 5 := by
    refine ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩,
      bound_fAdd (by omega) (by omega) (by omega),
      bound_fFunctionOn (by omega) (by omega),
      ⟨⟨by omega, by omega⟩, bound_fIff (bound_fAt (by omega) (by omega) (by omega)) (bound_fAt (by omega) (by omega) (by omega))⟩,
      ⟨⟨by omega, by omega⟩, bound_fAdd (by omega) (by omega) (by omega),
        bound_fIff (bound_fAt (by omega) (by omega) (by omega)) (bound_fAt (by omega) (by omega) (by omega))⟩⟩
  let env : Nat → V := fun idx => match idx with | 0 => len1 | 1 => f1 | 2 => len2 | _ => f2
  have hInd := omega_induction hM hNE 4 body hB env
    (fun z hz _ => by
      have hz0 : z = zeroV hM hNE := empty_unique hM hNE hz (zeroV_empty hM hNE)
      subst hz0
      refine ⟨len1, f1, (eval_fAdd _ _ _ _).mpr (add_zero hM hNE hlen1 (zeroV_empty hM hNE)),
        (eval_fFunctionOn _ _ _).mpr hf1,
        fun i x _ => (eval_fIff _ _ _).mpr Iff.rfl,
        fun j _ hj => False.elim (zeroV_empty hM hNE j hj)⟩)
    (fun k k' hk hkk' ih hk'le => by
      have hk' : k' = succV hM hNE k := succ_unique hM hNE hkk' (succV_spec hM hNE k)
      subst hk'
      dsimp only [eval, pushValue, env] at hk'le
      have hkl2 : E k len2 := by
        rcases hk'le with heq | hlt
        · have heq' : succV hM hNE k = len2 := heq
          exact heq' ▸ (succV_spec hM hNE k k).mpr (Or.inr rfl)
        · exact nat_lt_trans hM hNE len2 hlen2 k (succV hM hNE k) ((succV_spec hM hNE k k).mpr (Or.inr rfl)) hlt
      rcases ih (Or.inr hkl2) with ⟨dom, g, hdomF, hgF, hpart1, hpart2⟩
      have hdom_eq : dom = addV hM hNE len1 k := (add_iff_eq hM hNE hlen1 hk).mp ((eval_fAdd _ _ _ _).mp hdomF)
      subst hdom_eq
      have hg : FunctionOn E g (addV hM hNE len1 k) := (eval_fFunctionOn _ _ _).mp hgF
      obtain ⟨yk, hf2k, hf2k_uniq⟩ := hf2.1 k hkl2
      let dom' := addV hM hNE len1 (succV hM hNE k)
      have hdom'_succ : Succ E (addV hM hNE len1 k) dom' := by
        show Succ E (addV hM hNE len1 k) (addV hM hNE len1 (succV hM hNE k))
        rw [addV_succ hM hNE hlen1 hk]; exact succV_spec hM hNE _
      obtain ⟨g', hg', hg'at⟩ := functionOn_extend hM hNE hg hdom'_succ (y := yk)
      refine ⟨dom', g', (eval_fAdd _ _ _ _).mpr (addV_spec hM hNE hlen1 (succV_nat hM hNE hk)),
        (eval_fFunctionOn _ _ _).mpr hg', ?_, ?_⟩
      · intro i x hi
        apply (eval_fIff _ _ _).mpr
        rw [eval_fAt, eval_fAt]
        show At E g' i x ↔ At E f1 i x
        have hne : i ≠ addV hM hNE len1 k := by
          intro heq
          rcases addV_le_left hM hNE hlen1 k hk with h0 | hlt
          · rw [← h0] at heq; exact mem_irrefl hM hNE i (heq ▸ hi)
          · exact mem_irrefl hM hNE i (nat_lt_trans hM hNE (addV hM hNE len1 k) (addV_nat hM hNE hlen1 hk) i len1 hi hlt |> fun h => heq ▸ h)
        rw [hg'at i x]
        have h1 : At E g i x ↔ At E f1 i x := by
          have := (eval_fIff _ _ _).mp (hpart1 i x hi)
          simpa [eval_fAt, pushValue, env] using this
        exact ⟨fun h => h.elim h1.mp (fun ⟨hc, _⟩ => False.elim (hne hc)), fun h => Or.inl (h1.mpr h)⟩
      · intro j x hj
        have hj_nat : NatObject E j := nat_mem_is_nat hM hNE (succV hM hNE k) (succV_nat hM hNE hk) j hj
        refine ⟨addV hM hNE len1 j, (eval_fAdd _ _ _ _).mpr (addV_spec hM hNE hlen1 hj_nat), ?_⟩
        apply (eval_fIff _ _ _).mpr
        rw [eval_fAt, eval_fAt]
        show At E g' (addV hM hNE len1 j) x ↔ At E f2 j x
        rw [hg'at]
        rcases (succV_spec hM hNE k j).mp hj with hjk | rfl
        · have hne : addV hM hNE len1 j ≠ addV hM hNE len1 k := by
            intro heq
            have hlt := addV_lt_addV_left hM hNE hlen1 hj_nat hk hjk
            rw [heq] at hlt
            exact mem_irrefl hM hNE _ hlt
          rcases hpart2 j x hjk with ⟨idx, hidxF, hiff⟩
          have hidx : idx = addV hM hNE len1 j := (add_iff_eq hM hNE hlen1 hj_nat).mp ((eval_fAdd _ _ _ _).mp hidxF)
          subst hidx
          have h2 : At E g (addV hM hNE len1 j) x ↔ At E f2 j x := by
            have := (eval_fIff _ _ _).mp hiff
            simpa [eval_fAt, pushValue, env] using this
          exact ⟨fun h => h.elim h2.mp (fun ⟨hc, _⟩ => False.elim (hne hc)), fun h => Or.inl (h2.mpr h)⟩
        · constructor
          · rintro (hgat | ⟨_, rfl⟩)
            · rcases hgat with ⟨p, hpg, hop⟩
              rcases hg.2 p hpg with ⟨u, v, hud, hop'⟩
              have hu := (orderedPair_inj hop hop').1
              exact False.elim (mem_irrefl hM hNE _ (hu ▸ hud))
            · exact hf2k
          · intro hfx
            exact Or.inr ⟨rfl, hf2k_uniq x hfx⟩)
  rcases hInd len2 hlen2 (Or.inl rfl) with ⟨dom, g, hdomF, hgF, hpart1, hpart2⟩
  have hdom_eq : dom = addV hM hNE len1 len2 := (add_iff_eq hM hNE hlen1 hlen2).mp ((eval_fAdd _ _ _ _).mp hdomF)
  subst hdom_eq
  refine ⟨g, (eval_fFunctionOn _ _ _).mp hgF, ?_, ?_⟩
  · intro i x hi
    have := (eval_fIff _ _ _).mp (hpart1 i x hi)
    simpa [eval_fAt, pushValue, env] using this
  · intro j x hj
    have hj_nat : NatObject E j := nat_mem_is_nat hM hNE len2 hlen2 j hj
    rcases hpart2 j x hj with ⟨idx, hidxF, hiff⟩
    have hidx : idx = addV hM hNE len1 j := (add_iff_eq hM hNE hlen1 hj_nat).mp ((eval_fAdd _ _ _ _).mp hidxF)
    subst hidx
    have := (eval_fIff _ _ _).mp hiff
    simpa [eval_fAt, pushValue, env] using this

theorem internalProvC_of_axiom (hM : Model E) (hNE : Nonempty V) {x : V}
    (hx : NatObject E x) (hax : PalomarZF207Internal.CalcAxiom E x) :
    PalomarZF207ChiGate.InternalProvC E x := by
  let z := zeroV hM hNE
  let one := succV hM hNE z
  obtain ⟨f, hfun, hf0, hfat⟩ := functionOn_singleton hM hNE (zeroV_empty hM hNE) (succV_spec hM hNE z) (a := x)
  refine ⟨one, f, z, ⟨succV_nat hM hNE (zeroV_nat hM hNE), ?_, hfun, ?_, ?_⟩, succV_spec hM hNE z, hf0⟩
  · intro hem; exact hem z ((succV_spec hM hNE z z).mpr (Or.inr rfl))
  · intro i y _ hiy; rw [(hfat i y hiy).2]; exact hx
  · intro i y _ hiy; rw [(hfat i y hiy).2]; exact Or.inl hax

theorem internalProvC_mp (hM : Model E) (hNE : Nonempty V) {a b imp : V}
    (hb : NatObject E b) (hic : PalomarZF207Internal.CalcIc E a b imp)
    (himp : PalomarZF207ChiGate.InternalProvC E imp)
    (ha : PalomarZF207ChiGate.InternalProvC E a) :
    PalomarZF207ChiGate.InternalProvC E b := by
  rcases himp with ⟨len1, f1, last1, ⟨hlen1, _, hf1, hnat1, hstep1⟩, hlast1, hf1_last⟩
  rcases ha with ⟨len2, f2, last2, ⟨hlen2, _, hf2, hnat2, hstep2⟩, hlast2, hf2_last⟩
  obtain ⟨g, hg, hg1, hg2⟩ := functionOn_concat hM hNE hlen1 hlen2 hf1 hf2
  let sum := addV hM hNE len1 len2
  let len3 := succV hM hNE sum
  have hsum : NatObject E sum := addV_nat hM hNE hlen1 hlen2
  obtain ⟨f3, hf3, hf3at⟩ := functionOn_extend hM hNE hg (succV_spec hM hNE sum) (y := b)
  have hlast1_lt : E last1 len1 := (hlast1 last1).mpr (Or.inr rfl)
  have hlast2_lt : E last2 len2 := (hlast2 last2).mpr (Or.inr rfl)
  have hlast2_nat : NatObject E last2 := nat_mem_is_nat hM hNE len2 hlen2 last2 hlast2_lt
  have h1_le_sum : len1 = sum ∨ E len1 sum := addV_le_left hM hNE hlen1 len2 hlen2
  have hlt1_sum : ∀ i, E i len1 → E i sum := fun i hi =>
    h1_le_sum.elim (fun h => h ▸ hi) (fun h => nat_lt_trans hM hNE sum hsum i len1 hi h)
  have hf3_1 : ∀ i x, E i len1 → (At E f3 i x ↔ At E f1 i x) := fun i x hi => by
    rw [hf3at, hg1 i x hi]
    exact ⟨fun h => h.elim id (fun ⟨heq, _⟩ => False.elim (mem_irrefl hM hNE i (heq ▸ hlt1_sum i hi))), Or.inl⟩
  have hf3_2 : ∀ j x, E j len2 → (At E f3 (addV hM hNE len1 j) x ↔ At E f2 j x) := fun j x hj => by
    have hj_nat : NatObject E j := nat_mem_is_nat hM hNE len2 hlen2 j hj
    have hlt : E (addV hM hNE len1 j) sum := addV_lt_addV_left hM hNE hlen1 hj_nat hlen2 hj
    rw [hf3at, hg2 j x hj]
    exact ⟨fun h => h.elim id (fun ⟨heq, _⟩ => False.elim (mem_irrefl hM hNE _ (heq ▸ hlt))), Or.inl⟩
  have hsub_lt : ∀ i j, NatObject E j → E i sum → addV hM hNE len1 j = i → E j len2 := by
    intro i j hj_nat hisum hjeq
    rcases nat_trichotomy hM hNE j hj_nat len2 hlen2 with h | h | h
    · exact h
    · have hi_eq : i = sum := by rw [← hjeq, h]
      rw [hi_eq] at hisum
      exact False.elim (mem_irrefl hM hNE sum hisum)
    · have hlt := addV_lt_addV_left hM hNE hlen1 hlen2 hj_nat h
      rw [hjeq] at hlt
      exact False.elim (mem_irrefl hM hNE sum (nat_lt_trans hM hNE sum hsum sum i hlt hisum))
  have hf3_sum : ∀ x, At E f3 sum x → x = b := by
    intro x hix
    rcases (hf3at sum x).mp hix with ⟨p, hpg, hop⟩ | ⟨_, rfl⟩
    · rcases hg.2 p hpg with ⟨u, v, hud, hop'⟩
      have hu : sum = u := (orderedPair_inj hop hop').1
      rw [← hu] at hud
      exact False.elim (mem_irrefl hM hNE sum hud)
    · rfl
  refine ⟨len3, f3, sum, ⟨succV_nat hM hNE hsum, ?_, hf3, ?_, ?_⟩, succV_spec hM hNE sum, (hf3at sum b).mpr (Or.inr ⟨rfl, rfl⟩)⟩
  · intro hem; exact hem sum ((succV_spec hM hNE sum sum).mpr (Or.inr rfl))
  · intro i x hi hix
    rcases (succV_spec hM hNE sum i).mp hi with hisum | hi_eq
    · have hi_nat : NatObject E i := nat_mem_is_nat hM hNE sum hsum i hisum
      rcases nat_trichotomy hM hNE i hi_nat len1 hlen1 with hil1 | hge1
      · exact hnat1 i x hil1 ((hf3_1 i x hil1).mp hix)
      · have hle1 : len1 = i ∨ E len1 i := hge1.elim (fun h => Or.inl h.symm) Or.inr
        obtain ⟨j, hj_nat, hjeq⟩ := sub_exists hM hNE hlen1 i hi_nat hle1
        have hjl2 := hsub_lt i j hj_nat hisum hjeq
        exact hnat2 j x hjl2 ((hf3_2 j x hjl2).mp (hjeq.symm ▸ hix))
    · rw [hi_eq] at hix
      rw [hf3_sum x hix]; exact hb
  · intro i x hi hix
    rcases (succV_spec hM hNE sum i).mp hi with hisum | hi_eq
    · have hi_nat : NatObject E i := nat_mem_is_nat hM hNE sum hsum i hisum
      rcases nat_trichotomy hM hNE i hi_nat len1 hlen1 with hil1 | hge1
      · rcases hstep1 i x hil1 ((hf3_1 i x hil1).mp hix) with hax | ⟨j, k, a0, imp0, hji, hki, hfj, hic0, hfk⟩ | ⟨j, a0, b0, hji, ha0, hfj, huc0⟩
        · exact Or.inl hax
        · have hj1 := nat_lt_trans hM hNE len1 hlen1 j i hji hil1
          have hk1 := nat_lt_trans hM hNE len1 hlen1 k i hki hil1
          exact Or.inr (Or.inl ⟨j, k, a0, imp0, hji, hki, (hf3_1 j a0 hj1).mpr hfj, hic0, (hf3_1 k imp0 hk1).mpr hfk⟩)
        · have hj1 := nat_lt_trans hM hNE len1 hlen1 j i hji hil1
          exact Or.inr (Or.inr ⟨j, a0, b0, hji, ha0, (hf3_1 j b0 hj1).mpr hfj, huc0⟩)
      · have hle1 : len1 = i ∨ E len1 i := hge1.elim (fun h => Or.inl h.symm) Or.inr
        obtain ⟨j, hj_nat, hjeq⟩ := sub_exists hM hNE hlen1 i hi_nat hle1
        have hjl2 := hsub_lt i j hj_nat hisum hjeq
        have hf2jx : At E f2 j x := (hf3_2 j x hjl2).mp (hjeq.symm ▸ hix)
        rcases hstep2 j x hjl2 hf2jx with hax | ⟨j1, k1, a0, imp0, hj1j, hk1j, hfj1, hic0, hfk1⟩ | ⟨j1, a0, b0, hj1j, ha0, hfj1, huc0⟩
        · exact Or.inl hax
        · have hj1_l2 := nat_lt_trans hM hNE len2 hlen2 j1 j hj1j hjl2
          have hk1_l2 := nat_lt_trans hM hNE len2 hlen2 k1 j hk1j hjl2
          have hj1_nat := nat_mem_is_nat hM hNE len2 hlen2 j1 hj1_l2
          have hk1_nat := nat_mem_is_nat hM hNE len2 hlen2 k1 hk1_l2
          exact Or.inr (Or.inl ⟨addV hM hNE len1 j1, addV hM hNE len1 k1, a0, imp0,
            hjeq ▸ addV_lt_addV_left hM hNE hlen1 hj1_nat hj_nat hj1j,
            hjeq ▸ addV_lt_addV_left hM hNE hlen1 hk1_nat hj_nat hk1j,
            (hf3_2 j1 a0 hj1_l2).mpr hfj1, hic0, (hf3_2 k1 imp0 hk1_l2).mpr hfk1⟩)
        · have hj1_l2 := nat_lt_trans hM hNE len2 hlen2 j1 j hj1j hjl2
          have hj1_nat := nat_mem_is_nat hM hNE len2 hlen2 j1 hj1_l2
          exact Or.inr (Or.inr ⟨addV hM hNE len1 j1, a0, b0,
            hjeq ▸ addV_lt_addV_left hM hNE hlen1 hj1_nat hj_nat hj1j, ha0,
            (hf3_2 j1 b0 hj1_l2).mpr hfj1, huc0⟩)
    · rw [hi_eq] at hix ⊢
      rw [hf3_sum x hix]
      exact Or.inr (Or.inl ⟨addV hM hNE len1 last2, last1, a, imp,
        addV_lt_addV_left hM hNE hlen1 hlast2_nat hlen2 hlast2_lt,
        hlt1_sum last1 hlast1_lt,
        (hf3_2 last2 a hlast2_lt).mpr hf2_last, hic,
        (hf3_1 last1 imp hlast1_lt).mpr hf1_last⟩)

theorem internalProvC_gen (hM : Model E) (hNE : Nonempty V) {a b u : V}
    (ha : NatObject E a) (hu : NatObject E u) (huc : PalomarZF207Internal.CalcUc E a b u)
    (hb : PalomarZF207ChiGate.InternalProvC E b) :
    PalomarZF207ChiGate.InternalProvC E u := by
  rcases hb with ⟨len, f, last, ⟨hlen, _, hf, hnat, hstep⟩, hlast, hf_last⟩
  let len' := succV hM hNE len
  obtain ⟨f', hf', hf'at⟩ := functionOn_extend hM hNE hf (succV_spec hM hNE len) (y := u)
  have hlast_lt : E last len := (hlast last).mpr (Or.inr rfl)
  have hf'_old : ∀ i x, E i len → (At E f' i x ↔ At E f i x) := fun i x hi => by
    rw [hf'at]
    exact ⟨fun h => h.elim id (fun ⟨heq, _⟩ => False.elim (mem_irrefl hM hNE i (heq ▸ hi))), Or.inl⟩
  have hf'_len : ∀ x, At E f' len x → x = u := by
    intro x hix
    rcases (hf'at len x).mp hix with ⟨p, hpf, hop⟩ | ⟨_, rfl⟩
    · rcases hf.2 p hpf with ⟨u0, v0, hud, hop'⟩
      have hu0 : len = u0 := (orderedPair_inj hop hop').1
      rw [← hu0] at hud
      exact False.elim (mem_irrefl hM hNE len hud)
    · rfl
  refine ⟨len', f', len, ⟨succV_nat hM hNE hlen, ?_, hf', ?_, ?_⟩, succV_spec hM hNE len, (hf'at len u).mpr (Or.inr ⟨rfl, rfl⟩)⟩
  · intro hem; exact hem len ((succV_spec hM hNE len len).mpr (Or.inr rfl))
  · intro i x hi hix
    rcases (succV_spec hM hNE len i).mp hi with hilen | hi_eq
    · exact hnat i x hilen ((hf'_old i x hilen).mp hix)
    · rw [hi_eq] at hix; rw [hf'_len x hix]; exact hu
  · intro i x hi hix
    rcases (succV_spec hM hNE len i).mp hi with hilen | hi_eq
    · rcases hstep i x hilen ((hf'_old i x hilen).mp hix) with hax | ⟨j, k, a0, imp0, hji, hki, hfj, hic0, hfk⟩ | ⟨j, a0, b0, hji, ha0, hfj, huc0⟩
      · exact Or.inl hax
      · have hj := nat_lt_trans hM hNE len hlen j i hji hilen
        have hk := nat_lt_trans hM hNE len hlen k i hki hilen
        exact Or.inr (Or.inl ⟨j, k, a0, imp0, hji, hki, (hf'_old j a0 hj).mpr hfj, hic0, (hf'_old k imp0 hk).mpr hfk⟩)
      · have hj := nat_lt_trans hM hNE len hlen j i hji hilen
        exact Or.inr (Or.inr ⟨j, a0, b0, hji, ha0, (hf'_old j b0 hj).mpr hfj, huc0⟩)
    · rw [hi_eq] at hix ⊢; rw [hf'_len x hix]
      exact Or.inr (Or.inr ⟨last, a, b, hlast_lt, ha, (hf'_old last b hlast_lt).mpr hf_last, huc⟩)

end ZFModel

theorem zf_beta_coding_aux :
    (∀ (V : Type) (E : V → V → Prop), Nonempty V → Model E →
      ∀ (len : V), PalomarZF207History.NatObject E len →
      (∀ (c d : V), PalomarZF207History.NatObject E c → PalomarZF207History.NatObject E d →
        ∃ f, PalomarZF207History.FunctionOn E f len ∧
          ∀ i x, E i len → (PalomarZF207History.At E f i x ↔
            eval E (PalomarZF207ChiGate.fBeta 3 2 1 0)
              (pushValue (pushValue (pushValue (pushValue (fun _ => len) c) d) i) x))) ∧
      (∀ f, PalomarZF207History.FunctionOn E f len →
        (∀ i x, E i len → PalomarZF207History.At E f i x → PalomarZF207History.NatObject E x) →
        ∃ c d, PalomarZF207History.NatObject E c ∧ PalomarZF207History.NatObject E d ∧
          ∀ i x, E i len → (PalomarZF207History.At E f i x ↔
            eval E (PalomarZF207ChiGate.fBeta 3 2 1 0)
              (pushValue (pushValue (pushValue (pushValue (fun _ => len) c) d) i) x)))) ∧
    (∀ (V : Type) (E : V → V → Prop), Nonempty V → Model E →
      ∀ x, PalomarZF207History.NatObject E x → PalomarZF207Internal.CalcAxiom E x →
      PalomarZF207ChiGate.InternalProvC E x) ∧
    (∀ (V : Type) (E : V → V → Prop), Nonempty V → Model E →
      ∀ a b imp, PalomarZF207History.NatObject E b →
      PalomarZF207Internal.CalcIc E a b imp →
      PalomarZF207ChiGate.InternalProvC E imp →
      PalomarZF207ChiGate.InternalProvC E a →
      PalomarZF207ChiGate.InternalProvC E b) ∧
    (∀ (V : Type) (E : V → V → Prop), Nonempty V → Model E →
      ∀ a b u, PalomarZF207History.NatObject E a →
      PalomarZF207History.NatObject E u →
      PalomarZF207Internal.CalcUc E a b u →
      PalomarZF207ChiGate.InternalProvC E b →
      PalomarZF207ChiGate.InternalProvC E u) := by
  refine ⟨?_, fun V E hNE hM x hx hax => internalProvC_of_axiom hM hNE hx hax,
    fun V E hNE hM a b imp hb hic himp ha => internalProvC_mp hM hNE hb hic himp ha,
    fun V E hNE hM a b u ha hu huc hb => internalProvC_gen hM hNE ha hu huc hb⟩
  intro V E hNE hM len hlen
  constructor
  · intro c d hc hd
    obtain ⟨f, hf, hfat⟩ := functionOn_exists_of_beta hM hNE hc hd len hlen
    refine ⟨f, hf, fun i x hi => (hfat i x hi).trans ?_⟩
    rw [← fBeta_eq_chiGate]
    exact (eval_fBeta hM hNE 3 2 1 0 (pushValue (pushValue (pushValue (pushValue (fun _ => len) c) d) i) x)).symm
  · intro f hf hnat
    rcases nat_zero_or_succ hM hNE len hlen with hem | ⟨code, hcode, hsucc⟩
    · exact ⟨zeroV hM hNE, zeroV hM hNE, zeroV_nat hM hNE, zeroV_nat hM hNE,
        fun i _ hi => False.elim (hem i hi)⟩
    · obtain ⟨c, d, hc, hd, hcd⟩ := beta_exists_of_functionOn hM hNE hcode hsucc hf hnat
      refine ⟨c, d, hc, hd, fun i x hi => ?_⟩
      rw [← fBeta_eq_chiGate, eval_fBeta hM hNE 3 2 1 0]
      constructor
      · exact hcd i x hi
      · intro hbeta
        obtain ⟨y, hfy, _⟩ := hf.1 i hi
        have hybeta := hcd i y hi hfy
        have hxy : x = y := betaV_unique hM hNE hbeta hybeta
        exact hxy ▸ hfy

end SigmaBridgeDev

theorem solution :
    (∀ (V : Type) (E : V → V → Prop), Nonempty V → Model E →
      ∀ (len : V), PalomarZF207History.NatObject E len →
      (∀ (c d : V), PalomarZF207History.NatObject E c → PalomarZF207History.NatObject E d →
        ∃ f, PalomarZF207History.FunctionOn E f len ∧
          ∀ i x, E i len → (PalomarZF207History.At E f i x ↔
            eval E (PalomarZF207ChiGate.fBeta 3 2 1 0)
              (pushValue (pushValue (pushValue (pushValue (fun _ => len) c) d) i) x))) ∧
      (∀ f, PalomarZF207History.FunctionOn E f len →
        (∀ i x, E i len → PalomarZF207History.At E f i x → PalomarZF207History.NatObject E x) →
        ∃ c d, PalomarZF207History.NatObject E c ∧ PalomarZF207History.NatObject E d ∧
          ∀ i x, E i len → (PalomarZF207History.At E f i x ↔
            eval E (PalomarZF207ChiGate.fBeta 3 2 1 0)
              (pushValue (pushValue (pushValue (pushValue (fun _ => len) c) d) i) x)))) ∧
    (∀ (V : Type) (E : V → V → Prop), Nonempty V → Model E →
      ∀ x, PalomarZF207History.NatObject E x → PalomarZF207Internal.CalcAxiom E x →
      PalomarZF207ChiGate.InternalProvC E x) ∧
    (∀ (V : Type) (E : V → V → Prop), Nonempty V → Model E →
      ∀ a b imp, PalomarZF207History.NatObject E b →
      PalomarZF207Internal.CalcIc E a b imp →
      PalomarZF207ChiGate.InternalProvC E imp →
      PalomarZF207ChiGate.InternalProvC E a →
      PalomarZF207ChiGate.InternalProvC E b) ∧
    (∀ (V : Type) (E : V → V → Prop), Nonempty V → Model E →
      ∀ a b u, PalomarZF207History.NatObject E a →
      PalomarZF207History.NatObject E u →
      PalomarZF207Internal.CalcUc E a b u →
      PalomarZF207ChiGate.InternalProvC E b →
      PalomarZF207ChiGate.InternalProvC E u) :=
  SigmaBridgeDev.zf_beta_coding_aux

-- Prove2me | solution 1 for PalomarZF207.gate_model_absorption
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-11-29T21:36:44.754225+00:00
-- url     : https://prove2.me/submissions/04d78304-4c99-4fd9-bb63-8369682a3e61

import Definitions.hex_eb.hex_f3.Def_palomar_zf207_zf
import Definitions.hex_ab.hex_6b.Def_palomar_zf207_calc
import Definitions.hex_25.hex_ed.Def_palomar_zf207_chi_gate
import Theorems.hex_cb.hex_8e.Thm_PalomarZF207_provC_fol_and_gate_sent

open PalomarZF207
open PalomarZF207Calc
open PalomarZF207ChiGate

namespace SolGateModelAbsorption

attribute [local instance] Classical.propDecidable

/-! ### Part 1: Henkin Completeness for `GateTheory` -/

private theorem lift_id : ∀ i, lift id i = i
  | 0 => rfl
  | _ + 1 => rfl

private theorem rename_id : ∀ f : Formula, rename id f = f
  | .bot => rfl
  | .mem _ _ => rfl
  | .eq _ _ => rfl
  | .and a b => by simp [rename, rename_id a, rename_id b]
  | .or a b => by simp [rename, rename_id a, rename_id b]
  | .imp a b => by simp [rename, rename_id a, rename_id b]
  | .all a => by
    have h : lift id = id := funext lift_id
    simp [rename, h, rename_id a]
  | .ex a => by
    have h : lift id = id := funext lift_id
    simp [rename, h, rename_id a]

private theorem lift_comp (σ τ : Nat → Nat) : ∀ i, lift σ (lift τ i) = lift (fun k => σ (τ k)) i
  | 0 => rfl
  | _ + 1 => rfl

private theorem rename_comp (σ τ : Nat → Nat) :
    ∀ f : Formula, rename σ (rename τ f) = rename (fun i => σ (τ i)) f
  | .bot => rfl
  | .mem _ _ => rfl
  | .eq _ _ => rfl
  | .and a b => by simp [rename, rename_comp σ τ a, rename_comp σ τ b]
  | .or a b => by simp [rename, rename_comp σ τ a, rename_comp σ τ b]
  | .imp a b => by simp [rename, rename_comp σ τ a, rename_comp σ τ b]
  | .all a => by
    have h : (fun i => lift σ (lift τ i)) = lift (fun k => σ (τ k)) := funext (lift_comp σ τ)
    simp [rename, rename_comp (lift σ) (lift τ) a, h]
  | .ex a => by
    have h : (fun i => lift σ (lift τ i)) = lift (fun k => σ (τ k)) := funext (lift_comp σ τ)
    simp [rename, rename_comp (lift σ) (lift τ) a, h]

private theorem rename_congr_bound :
    ∀ (f : Formula) (n : Nat) (σ τ : Nat → Nat),
      Bound f n → (∀ i < n, σ i = τ i) → rename σ f = rename τ f
  | .bot, _, _, _, _, _ => rfl
  | .mem i j, _, _, _, ⟨hi, hj⟩, h => by simp [rename, h i hi, h j hj]
  | .eq i j, _, _, _, ⟨hi, hj⟩, h => by simp [rename, h i hi, h j hj]
  | .and a b, n, σ, τ, ⟨ha, hb⟩, h => by
    simp [rename, rename_congr_bound a n σ τ ha h, rename_congr_bound b n σ τ hb h]
  | .or a b, n, σ, τ, ⟨ha, hb⟩, h => by
    simp [rename, rename_congr_bound a n σ τ ha h, rename_congr_bound b n σ τ hb h]
  | .imp a b, n, σ, τ, ⟨ha, hb⟩, h => by
    simp [rename, rename_congr_bound a n σ τ ha h, rename_congr_bound b n σ τ hb h]
  | .all a, n, σ, τ, ha, h => by
    simp only [rename]
    congr 1
    apply rename_congr_bound a (n + 1) (lift σ) (lift τ) ha
    intro i hi
    cases i with
    | zero => rfl
    | succ k => simp [lift, h k (Nat.lt_of_succ_lt_succ hi)]
  | .ex a, n, σ, τ, ha, h => by
    simp only [rename]
    congr 1
    apply rename_congr_bound a (n + 1) (lift σ) (lift τ) ha
    intro i hi
    cases i with
    | zero => rfl
    | succ k => simp [lift, h k (Nat.lt_of_succ_lt_succ hi)]

private theorem bound_mono : ∀ (f : Formula) {m n : Nat}, Bound f m → m ≤ n → Bound f n
  | .bot, _, _, _, _ => trivial
  | .mem _ _, _, _, ⟨h1, h2⟩, hle => ⟨Nat.lt_of_lt_of_le h1 hle, Nat.lt_of_lt_of_le h2 hle⟩
  | .eq _ _, _, _, ⟨h1, h2⟩, hle => ⟨Nat.lt_of_lt_of_le h1 hle, Nat.lt_of_lt_of_le h2 hle⟩
  | .and a b, _, _, ⟨h1, h2⟩, hle => ⟨bound_mono a h1 hle, bound_mono b h2 hle⟩
  | .or a b, _, _, ⟨h1, h2⟩, hle => ⟨bound_mono a h1 hle, bound_mono b h2 hle⟩
  | .imp a b, _, _, ⟨h1, h2⟩, hle => ⟨bound_mono a h1 hle, bound_mono b h2 hle⟩
  | .all a, _, _, h1, hle => bound_mono a h1 (Nat.succ_le_succ hle)
  | .ex a, _, _, h1, hle => bound_mono a h1 (Nat.succ_le_succ hle)

private theorem bound_rename :
    ∀ (f : Formula) (m n : Nat) (σ : Nat → Nat),
      Bound f m → (∀ i < m, σ i < n) → Bound (rename σ f) n
  | .bot, _, _, _, _, _ => trivial
  | .mem i j, _, _, _, ⟨hi, hj⟩, h => ⟨h i hi, h j hj⟩
  | .eq i j, _, _, _, ⟨hi, hj⟩, h => ⟨h i hi, h j hj⟩
  | .and a b, m, n, σ, ⟨ha, hb⟩, h =>
    ⟨bound_rename a m n σ ha h, bound_rename b m n σ hb h⟩
  | .or a b, m, n, σ, ⟨ha, hb⟩, h =>
    ⟨bound_rename a m n σ ha h, bound_rename b m n σ hb h⟩
  | .imp a b, m, n, σ, ⟨ha, hb⟩, h =>
    ⟨bound_rename a m n σ ha h, bound_rename b m n σ hb h⟩
  | .all a, m, n, σ, ha, h => by
    apply bound_rename a (m + 1) (n + 1) (lift σ) ha
    intro i hi
    cases i with
    | zero => exact Nat.zero_lt_succ n
    | succ k => exact Nat.succ_lt_succ (h k (Nat.lt_of_succ_lt_succ hi))
  | .ex a, m, n, σ, ha, h => by
    apply bound_rename a (m + 1) (n + 1) (lift σ) ha
    intro i hi
    cases i with
    | zero => exact Nat.zero_lt_succ n
    | succ k => exact Nat.succ_lt_succ (h k (Nat.lt_of_succ_lt_succ hi))

private theorem bound_allPrefix : ∀ (n m : Nat) (f : Formula), Bound f (m + n) → Bound (allPrefix n f) m
  | 0, _, _, h => h
  | n + 1, m, f, h => bound_allPrefix n (m + 1) f (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h)

private theorem bound_gateTheory {p : Formula} (h : GateTheory p) : Bound p 0 := by
  rcases h with rfl | rfl | rfl | rfl | ⟨n, θ, hbd, rfl⟩
  · simp [fixedRefl, Bound]
  · simp [fixedSym, Bound]
  · simp [fixedTrans, Bound]
  · simp [fixedEqElem, Bound]
  · unfold gateSent
    apply bound_allPrefix n 0
    have h0 : Bound (rename gateRen0 θ) (0 + n + 1 + 1 + 1) := by
      apply bound_rename θ (n + 2) (0 + n + 1 + 1 + 1) gateRen0 hbd
      intro i hi
      cases i with
      | zero => simp [gateRen0]
      | succ i =>
        cases i with
        | zero => simp [gateRen0]
        | succ k => simp [gateRen0]; omega
    have h1 : Bound (rename gateRen1 θ) (0 + n + 1 + 1 + 1 + 1 + 1) := by
      apply bound_rename θ (n + 2) (0 + n + 1 + 1 + 1 + 1 + 1) gateRen1 hbd
      intro i hi
      cases i with
      | zero => simp [gateRen1]
      | succ i =>
        cases i with
        | zero => simp [gateRen1]
        | succ k => simp [gateRen1]; omega
    have h2 : Bound (rename gateRen2 θ) (0 + n + 1 + 1 + 1 + 1 + 1 + 1) := by
      apply bound_rename θ (n + 2) (0 + n + 1 + 1 + 1 + 1 + 1 + 1) gateRen2 hbd
      intro i hi
      cases i with
      | zero => simp [gateRen2]
      | succ i =>
        cases i with
        | zero => simp [gateRen2]
        | succ k => simp [gateRen2]; omega
    refine ⟨⟨h0, ⟨by omega, by omega⟩⟩,
      ⟨⟨by omega, by omega⟩,
        ⟨h1,
          ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩,
            ⟨h2, ⟨h2, ⟨by omega, by omega⟩⟩⟩⟩⟩⟩⟩

private def boundOf : Formula → Nat
  | .bot => 0
  | .mem i j => max (i + 1) (j + 1)
  | .eq i j => max (i + 1) (j + 1)
  | .and a b => max (boundOf a) (boundOf b)
  | .or a b => max (boundOf a) (boundOf b)
  | .imp a b => max (boundOf a) (boundOf b)
  | .all a => boundOf a
  | .ex a => boundOf a

private theorem bound_boundOf : ∀ f : Formula, Bound f (boundOf f)
  | .bot => trivial
  | .mem i j => ⟨Nat.lt_of_lt_of_le (Nat.lt_succ_self i) (Nat.le_max_left _ _),
      Nat.lt_of_lt_of_le (Nat.lt_succ_self j) (Nat.le_max_right _ _)⟩
  | .eq i j => ⟨Nat.lt_of_lt_of_le (Nat.lt_succ_self i) (Nat.le_max_left _ _),
      Nat.lt_of_lt_of_le (Nat.lt_succ_self j) (Nat.le_max_right _ _)⟩
  | .and a b => ⟨bound_mono a (bound_boundOf a) (Nat.le_max_left _ _),
      bound_mono b (bound_boundOf b) (Nat.le_max_right _ _)⟩
  | .or a b => ⟨bound_mono a (bound_boundOf a) (Nat.le_max_left _ _),
      bound_mono b (bound_boundOf b) (Nat.le_max_right _ _)⟩
  | .imp a b => ⟨bound_mono a (bound_boundOf a) (Nat.le_max_left _ _),
      bound_mono b (bound_boundOf b) (Nat.le_max_right _ _)⟩
  | .all a => bound_mono a (bound_boundOf a) (Nat.le_succ _)
  | .ex a => bound_mono a (bound_boundOf a) (Nat.le_succ _)

private def listBound : List Formula → Nat
  | [] => 0
  | f :: fs => max (boundOf f) (listBound fs)

private theorem bound_of_mem_listBound :
    ∀ {Γ : List Formula} {g : Formula}, g ∈ Γ → Bound g (listBound Γ)
  | f :: _, _, .head _ => bound_mono f (bound_boundOf f) (Nat.le_max_left _ _)
  | _ :: _, g, .tail _ h => bound_mono g (bound_of_mem_listBound h) (Nat.le_max_right _ _)

private def renameRow (σ : Nat → Nat) : Row → Row
  | .seq Γ a => .seq (Γ.map (rename σ)) (rename σ a)
  | .branches Γ a b c => .branches (Γ.map (rename σ)) (rename σ a) (rename σ b) (rename σ c)

private theorem shift_rename (σ : Nat → Nat) (f : Formula) :
    rename (lift σ) (shift f) = shift (rename σ f) := by
  unfold shift; rw [rename_comp, rename_comp]; rfl

private theorem shiftContext_map_rename (σ : Nat → Nat) (Γ : Context) :
    (shiftContext Γ).map (rename (lift σ)) = shiftContext (Γ.map (rename σ)) := by
  induction Γ with
  | nil => rfl
  | cons g gs ih => simp only [shiftContext, List.map_cons] at ih ⊢; rw [shift_rename, ih]

private theorem rename_subst (σ : Nat → Nat) (t : Nat) (f : Formula) :
    rename σ (subst t f) = subst (σ t) (rename (lift σ) f) := by
  unfold subst; rw [rename_comp, rename_comp]
  have hfn : (fun i => σ (substMap t i)) = (fun i => substMap (σ t) (lift σ i)) := by
    funext i; cases i <;> rfl
  rw [hfn]

private theorem nd_rename : ∀ {r : Row} (σ : Nat → Nat), ND r → ND (renameRow σ r)
  | _, σ, .ctx hmem => ND.ctx (List.mem_map_of_mem hmem)
  | _, σ, .pc _ a b => ND.pc _ (rename σ a) (rename σ b)
  | _, σ, .ii h => ND.ii (nd_rename σ h)
  | _, σ, .ie h1 h2 => ND.ie (nd_rename σ h1) (nd_rename σ h2)
  | _, σ, .exp h => ND.exp (nd_rename σ h)
  | _, σ, .ci h1 h2 => ND.ci (nd_rename σ h1) (nd_rename σ h2)
  | _, σ, .ce1 h => ND.ce1 (nd_rename σ h)
  | _, σ, .ce2 h => ND.ce2 (nd_rename σ h)
  | _, σ, .di1 h => ND.di1 (nd_rename σ h)
  | _, σ, .di2 h => ND.di2 (nd_rename σ h)
  | _, σ, .branchPair h1 h2 => ND.branchPair (nd_rename σ h1) (nd_rename σ h2)
  | _, σ, .de h1 h2 => ND.de (nd_rename σ h1) (nd_rename σ h2)
  | _, σ, .wk hsub h =>
    ND.wk (fun a ha => by
      rcases List.mem_map.mp ha with ⟨g, hg, rfl⟩
      exact List.mem_map_of_mem (hsub g hg)) (nd_rename σ h)
  | _, σ, .allI h => by
    apply ND.allI; rw [← shiftContext_map_rename]; exact nd_rename (lift σ) h
  | _, σ, .allE t h => by
    change ND (.seq _ (rename σ (subst t _)))
    rw [rename_subst]; exact ND.allE (σ t) (nd_rename σ h)
  | _, σ, .exI t h => by
    apply ND.exI (σ t); rw [← rename_subst]; exact nd_rename σ h
  | _, σ, .exE h1 h2 => by
    apply ND.exE (nd_rename σ h1)
    have h2' := nd_rename (lift σ) h2
    change ND (.seq (rename (lift σ) _ :: (shiftContext _).map (rename (lift σ)))
      (rename (lift σ) (shift _))) at h2'
    rw [shiftContext_map_rename, shift_rename] at h2'
    exact h2'

private theorem nd_dne {Γ : Context} {a : Formula}
    (h : ND (.seq ((.imp a .bot) :: Γ) .bot)) : ND (.seq Γ a) :=
  ND.ie (ND.pc Γ a .bot) (ND.ii (ND.exp h))

private theorem nd_not_all_imp_ex_not {Γ : Context} {a : Formula}
    (h : ND (.seq Γ (.imp (.all a) .bot))) : ND (.seq Γ (.ex (.imp a .bot))) := by
  apply nd_dne
  have hAll : ND (.seq ((.imp (.ex (.imp a .bot)) .bot) :: Γ) (.all a)) := by
    apply ND.allI
    apply nd_dne
    have hEx : ND (.seq ((.imp a .bot) :: shiftContext ((.imp (.ex (.imp a .bot)) .bot) :: Γ))
        (shift (.ex (.imp a .bot)))) := by
      have hsubst : subst 0 (rename (lift Nat.succ) (.imp a .bot)) = .imp a .bot := by
        unfold subst; rw [rename_comp]
        have hfn : (fun i => substMap 0 (lift Nat.succ i)) = id := by funext i; cases i <;> rfl
        rw [hfn, rename_id]
      change ND (.seq _ (.ex (rename (lift Nat.succ) (.imp a .bot))))
      apply ND.exI 0; rw [hsubst]; exact ND.ctx (.head _)
    have hNegEx : ND (.seq ((.imp a .bot) :: shiftContext ((.imp (.ex (.imp a .bot)) .bot) :: Γ))
        (.imp (shift (.ex (.imp a .bot))) .bot)) :=
      ND.ctx (.tail _ (.head _))
    exact ND.ie hNegEx hEx
  exact ND.ie (ND.wk (fun g hg => .tail _ hg) h) hAll

private def unpairAux : Nat → Nat → Nat → Nat × Nat
  | 0, s, n => (s - n, n)
  | fuel + 1, s, n =>
    if n ≤ s then (s - n, n) else unpairAux fuel (s + 1) (n - (s + 1))

private def unpair (n : Nat) : Nat × Nat := unpairAux n 0 n

private theorem tri_step (s : Nat) : (s + 1) * (s + 1 + 1) / 2 = s * (s + 1) / 2 + (s + 1) := by
  have h1 : (s + 1) * (s + 1 + 1) = (s + 1) * s + (s + 1) * 2 := Nat.mul_add (s + 1) s 2
  have h2 : (s + 1) * s = s * (s + 1) := Nat.mul_comm (s + 1) s
  omega

private theorem unpairAux_spec : ∀ fuel s n,
    (∀ a b, n + s * (s + 1) / 2 = cantor a b → a + b ≥ s → a + b ≤ s + fuel →
      unpairAux fuel s n = (a, b))
  | 0, s, n, a, b, heq, hge, hle => by
    have hab : a + b = s := by omega
    have hns : n = b := by unfold cantor at heq; rw [hab] at heq; omega
    simp [unpairAux, hns, show s - b = a by omega]
  | fuel + 1, s, n, a, b, heq, hge, hle => by
    unfold unpairAux
    by_cases h : n ≤ s
    · have hab : a + b = s := by
        apply Classical.byContradiction; intro hne
        have hgt : a + b ≥ s + 1 := by omega
        unfold cantor at heq
        have htri : (a + b) * (a + b + 1) / 2 ≥ (s + 1) * (s + 1 + 1) / 2 :=
          Nat.div_le_div_right (Nat.mul_le_mul hgt (Nat.succ_le_succ hgt))
        have hstep := tri_step s
        omega
      have hnb : n = b := by unfold cantor at heq; rw [hab] at heq; omega
      rw [if_pos h, hnb, show s - b = a by omega]
    · rw [if_neg h]
      have hgt : a + b ≥ s + 1 := by
        apply Classical.byContradiction; intro hlt
        have hab : a + b = s := by omega
        unfold cantor at heq; rw [hab] at heq; omega
      apply unpairAux_spec fuel (s + 1) (n - (s + 1)) a b _ hgt (by omega)
      have hstep := tri_step s
      omega

private theorem cantor_ge_sum (a b : Nat) : a + b ≤ cantor a b := by
  unfold cantor
  cases h : a + b with
  | zero => omega
  | succ k =>
    have hle : 2 ≤ k + 1 + 1 := by omega
    have := Nat.mul_le_mul_left (k + 1) hle
    omega

private theorem unpair_cantor (a b : Nat) : unpair (cantor a b) = (a, b) := by
  apply unpairAux_spec (cantor a b) 0 (cantor a b) a b
  · simp
  · omega
  · simpa using cantor_ge_sum a b

private def encodeFormula : Formula → Nat
  | .bot => 0
  | .mem i j => 1 + 8 * cantor i j
  | .eq i j => 2 + 8 * cantor i j
  | .and a b => 3 + 8 * cantor (encodeFormula a) (encodeFormula b)
  | .or a b => 4 + 8 * cantor (encodeFormula a) (encodeFormula b)
  | .imp a b => 5 + 8 * cantor (encodeFormula a) (encodeFormula b)
  | .all a => 6 + 8 * encodeFormula a
  | .ex a => 7 + 8 * encodeFormula a

private def decodeFormulaAux : Nat → Nat → Formula
  | 0, _ => .bot
  | fuel + 1, n =>
    let tag := n % 8
    let payload := n / 8
    match tag with
    | 0 => .bot
    | 1 => let p := unpair payload; .mem p.1 p.2
    | 2 => let p := unpair payload; .eq p.1 p.2
    | 3 => let p := unpair payload; .and (decodeFormulaAux fuel p.1) (decodeFormulaAux fuel p.2)
    | 4 => let p := unpair payload; .or (decodeFormulaAux fuel p.1) (decodeFormulaAux fuel p.2)
    | 5 => let p := unpair payload; .imp (decodeFormulaAux fuel p.1) (decodeFormulaAux fuel p.2)
    | 6 => .all (decodeFormulaAux fuel payload)
    | _ => .ex (decodeFormulaAux fuel payload)

private def decodeFormula (n : Nat) : Formula := decodeFormulaAux (n + 1) n

private theorem decodeFormulaAux_encode :
    ∀ (f : Formula) (fuel : Nat), encodeFormula f < fuel → decodeFormulaAux fuel (encodeFormula f) = f
  | .bot, fuel + 1, _ => rfl
  | .mem i j, fuel + 1, _ => by
    simp [encodeFormula, decodeFormulaAux, show (1 + 8 * cantor i j) % 8 = 1 by omega,
      show (1 + 8 * cantor i j) / 8 = cantor i j by omega, unpair_cantor]
  | .eq i j, fuel + 1, _ => by
    simp [encodeFormula, decodeFormulaAux, show (2 + 8 * cantor i j) % 8 = 2 by omega,
      show (2 + 8 * cantor i j) / 8 = cantor i j by omega, unpair_cantor]
  | .and a b, fuel + 1, hlt => by
    have h1 : encodeFormula a < fuel := by
      have := cantor_ge_sum (encodeFormula a) (encodeFormula b); simp only [encodeFormula] at hlt; omega
    have h2 : encodeFormula b < fuel := by
      have := cantor_ge_sum (encodeFormula a) (encodeFormula b); simp only [encodeFormula] at hlt; omega
    simp only [encodeFormula, decodeFormulaAux,
      show (3 + 8 * cantor (encodeFormula a) (encodeFormula b)) % 8 = 3 by omega,
      show (3 + 8 * cantor (encodeFormula a) (encodeFormula b)) / 8 = cantor (encodeFormula a) (encodeFormula b) by omega,
      unpair_cantor]
    rw [decodeFormulaAux_encode a fuel h1, decodeFormulaAux_encode b fuel h2]
  | .or a b, fuel + 1, hlt => by
    have h1 : encodeFormula a < fuel := by
      have := cantor_ge_sum (encodeFormula a) (encodeFormula b); simp only [encodeFormula] at hlt; omega
    have h2 : encodeFormula b < fuel := by
      have := cantor_ge_sum (encodeFormula a) (encodeFormula b); simp only [encodeFormula] at hlt; omega
    simp only [encodeFormula, decodeFormulaAux,
      show (4 + 8 * cantor (encodeFormula a) (encodeFormula b)) % 8 = 4 by omega,
      show (4 + 8 * cantor (encodeFormula a) (encodeFormula b)) / 8 = cantor (encodeFormula a) (encodeFormula b) by omega,
      unpair_cantor]
    rw [decodeFormulaAux_encode a fuel h1, decodeFormulaAux_encode b fuel h2]
  | .imp a b, fuel + 1, hlt => by
    have h1 : encodeFormula a < fuel := by
      have := cantor_ge_sum (encodeFormula a) (encodeFormula b); simp only [encodeFormula] at hlt; omega
    have h2 : encodeFormula b < fuel := by
      have := cantor_ge_sum (encodeFormula a) (encodeFormula b); simp only [encodeFormula] at hlt; omega
    simp only [encodeFormula, decodeFormulaAux,
      show (5 + 8 * cantor (encodeFormula a) (encodeFormula b)) % 8 = 5 by omega,
      show (5 + 8 * cantor (encodeFormula a) (encodeFormula b)) / 8 = cantor (encodeFormula a) (encodeFormula b) by omega,
      unpair_cantor]
    rw [decodeFormulaAux_encode a fuel h1, decodeFormulaAux_encode b fuel h2]
  | .all a, fuel + 1, hlt => by
    have h1 : encodeFormula a < fuel := by simp only [encodeFormula] at hlt; omega
    simp only [encodeFormula, decodeFormulaAux,
      show (6 + 8 * encodeFormula a) % 8 = 6 by omega,
      show (6 + 8 * encodeFormula a) / 8 = encodeFormula a by omega]
    rw [decodeFormulaAux_encode a fuel h1]
  | .ex a, fuel + 1, hlt => by
    have h1 : encodeFormula a < fuel := by simp only [encodeFormula] at hlt; omega
    simp only [encodeFormula, decodeFormulaAux,
      show (7 + 8 * encodeFormula a) % 8 = 7 by omega,
      show (7 + 8 * encodeFormula a) / 8 = encodeFormula a by omega]
    rw [decodeFormulaAux_encode a fuel h1]

private theorem decodeFormula_encode (f : Formula) : decodeFormula (encodeFormula f) = f :=
  decodeFormulaAux_encode f (encodeFormula f + 1) (Nat.lt_succ_self _)

private def ConsList (Δ : List Formula) : Prop :=
  ∀ Γ : Context, (∀ g, g ∈ Γ → GateTheory g ∨ g ∈ Δ) → ¬ ND (.seq Γ .bot)

private theorem consList_singleton (φ : Formula) (hNotNeg : ¬ GateProvable (Neg φ)) : ConsList [φ] := by
  intro Γ hΓ hBot
  let Γ' : Context := Γ.filter (fun g => decide (g ≠ φ))
  have hSub : ContextSub Γ (φ :: Γ') := by
    intro g hg
    by_cases heq : g = φ
    · subst heq; exact .head _
    · exact .tail _ (List.mem_filter.mpr ⟨hg, by simp [heq]⟩)
  have hImp : ND (.seq Γ' (Neg φ)) := ND.ii (ND.wk hSub hBot)
  apply hNotNeg
  refine ⟨Γ', fun q hq => ?_, hImp⟩
  have hqΓ : q ∈ Γ := (List.mem_filter.mp hq).1
  rcases hΓ q hqΓ with hAx | hMem
  · exact hAx
  · cases hMem with
    | head => exact absurd rfl (of_decide_eq_true (List.mem_filter.mp hq).2)
    | tail _ h => cases h

private def freshSwap (N : Nat) (i : Nat) : Nat :=
  if i = N then 0 else if i < N then i + 1 else i

private theorem rename_freshSwap_bound (N : Nat) (g : Formula) (hg : Bound g N) :
    rename (freshSwap N) g = shift g := by
  unfold shift
  apply rename_congr_bound g N (freshSwap N) Nat.succ hg
  intro i hi; unfold freshSwap
  have hne : i ≠ N := by omega
  simp [hne, hi]

private theorem rename_freshSwap_subst (N : Nat) (a : Formula) (ha : Bound a (N + 1)) :
    rename (freshSwap N) (subst N a) = a := by
  unfold subst; rw [rename_comp]
  conv => rhs; rw [← rename_id a]
  apply rename_congr_bound a (N + 1) (fun i => freshSwap N (substMap N i)) id ha
  intro i hi
  cases i with
  | zero => simp [substMap, freshSwap]
  | succ k =>
    have hk : k < N := Nat.lt_of_succ_lt_succ hi
    have hne : k ≠ N := by omega
    simp [substMap, freshSwap, hne, hk]

private theorem consList_add_witness {Δ : List Formula} {a : Formula}
    (hCons : ConsList (.ex a :: Δ)) :
    let N := max (boundOf (.ex a)) (listBound Δ)
    ConsList (subst N a :: .ex a :: Δ) := by
  intro N Γ hΓ hBot
  let Γ' : Context := Γ.filter (fun g => decide (g ≠ subst N a))
  have hSub : ContextSub Γ (subst N a :: .ex a :: Γ') := by
    intro g hg
    by_cases heq : g = subst N a
    · subst heq; exact .head _
    · exact .tail _ (.tail _ (List.mem_filter.mpr ⟨hg, by simp [heq]⟩))
  have hBot1 : ND (.seq (subst N a :: .ex a :: Γ') .bot) := ND.wk hSub hBot
  have hBdΓ' : ∀ g, g ∈ .ex a :: Γ' → Bound g N := by
    intro g hg
    cases hg with
    | head => exact bound_mono (.ex a) (bound_boundOf (.ex a)) (Nat.le_max_left _ _)
    | tail _ hg' =>
      have hgΓ : g ∈ Γ := (List.mem_filter.mp hg').1
      rcases hΓ g hgΓ with hAx | hMem
      · exact bound_mono g (bound_gateTheory hAx) (Nat.zero_le N)
      · cases hMem with
        | head => exact absurd rfl (of_decide_eq_true (List.mem_filter.mp hg').2)
        | tail _ hMem2 =>
          cases hMem2 with
          | head => exact bound_mono (.ex a) (bound_boundOf (.ex a)) (Nat.le_max_left _ _)
          | tail _ hΔ => exact bound_mono g (bound_of_mem_listBound hΔ) (Nat.le_max_right _ _)
  have haN : Bound a (N + 1) := bound_mono (.ex a) (bound_boundOf (.ex a)) (Nat.le_max_left _ _)
  have hRen := nd_rename (freshSwap N) hBot1
  have hmap : ((.ex a :: Γ').map (rename (freshSwap N))) = shiftContext (.ex a :: Γ') := by
    unfold shiftContext; apply List.map_congr_left
    intro g hg; exact rename_freshSwap_bound N g (hBdΓ' g hg)
  change ND (.seq (rename (freshSwap N) (subst N a) :: (.ex a :: Γ').map (rename (freshSwap N)))
      (rename (freshSwap N) .bot)) at hRen
  rw [rename_freshSwap_subst N a haN, hmap] at hRen
  have hBot2 : ND (.seq (.ex a :: Γ') .bot) := ND.exE (ND.ctx (.head _)) hRen
  apply hCons (.ex a :: Γ') _ hBot2
  intro g hg
  cases hg with
  | head => exact Or.inr (.head _)
  | tail _ hg' =>
    have hgΓ : g ∈ Γ := (List.mem_filter.mp hg').1
    rcases hΓ g hgΓ with hAx | hMem
    · exact Or.inl hAx
    · cases hMem with
      | head => exact absurd rfl (of_decide_eq_true (List.mem_filter.mp hg').2)
      | tail _ hMem2 => exact Or.inr hMem2

private noncomputable def henkinChain (φ : Formula) : Nat → List Formula
  | 0 => [φ]
  | n + 1 =>
    let Δ := henkinChain φ n
    let ψ := decodeFormula n
    if ConsList (ψ :: Δ) then
      match ψ with
      | .ex a => subst (max (boundOf (.ex a)) (listBound Δ)) a :: .ex a :: Δ
      | _ => ψ :: Δ
    else Δ

private theorem henkinChain_mono {φ : Formula} {n : Nat} {f : Formula} (h : f ∈ henkinChain φ n) :
    f ∈ henkinChain φ (n + 1) := by
  unfold henkinChain; dsimp only; split
  · split
    · exact .tail _ (.tail _ h)
    · exact .tail _ h
  · exact h

private theorem henkinChain_mono_le {φ : Formula} {m n : Nat} (hle : m ≤ n) {f : Formula}
    (h : f ∈ henkinChain φ m) : f ∈ henkinChain φ n := by
  induction hle with
  | refl => exact h
  | step _ ih => exact henkinChain_mono ih

private theorem henkinChain_cons (φ : Formula) (hNotNeg : ¬ GateProvable (Neg φ)) :
    ∀ n, ConsList (henkinChain φ n)
  | 0 => consList_singleton φ hNotNeg
  | n + 1 => by
    unfold henkinChain; dsimp only; split
    · rename_i hc; split
      · rename_i a heq; rw [heq] at hc; exact consList_add_witness hc
      · exact hc
    · exact henkinChain_cons φ hNotNeg n

private def MSet (φ : Formula) (f : Formula) : Prop := ∃ n, f ∈ henkinChain φ n

private theorem mset_finite_stage (φ : Formula) :
    ∀ Γ : Context, (∀ g, g ∈ Γ → MSet φ g) → ∃ n, ∀ g, g ∈ Γ → g ∈ henkinChain φ n
  | [], _ => ⟨0, fun _ h => nomatch h⟩
  | g :: gs, h => by
    obtain ⟨n1, hn1⟩ := h g (.head _)
    obtain ⟨n2, hn2⟩ := mset_finite_stage φ gs (fun x hx => h x (.tail _ hx))
    refine ⟨max n1 n2, fun x hx => ?_⟩
    cases hx with
    | head => exact henkinChain_mono_le (Nat.le_max_left _ _) hn1
    | tail _ hxs => exact henkinChain_mono_le (Nat.le_max_right _ _) (hn2 x hxs)

private theorem mset_cons (φ : Formula) (hNotNeg : ¬ GateProvable (Neg φ)) {Γ : Context}
    (hΓ : ∀ g, g ∈ Γ → GateTheory g ∨ MSet φ g) : ¬ ND (.seq Γ .bot) := by
  let ΓM := Γ.filter (fun g => decide (MSet φ g))
  have hΓM : ∀ g, g ∈ ΓM → MSet φ g := fun g hg => of_decide_eq_true (List.mem_filter.mp hg).2
  obtain ⟨n, hn⟩ := mset_finite_stage φ ΓM hΓM
  intro hBot
  apply henkinChain_cons φ hNotNeg n Γ _ hBot
  intro g hg
  rcases hΓ g hg with hAx | hM
  · exact Or.inl hAx
  · exact Or.inr (hn g (List.mem_filter.mpr ⟨hg, decide_eq_true hM⟩))

private theorem mset_closed (φ : Formula) (hNotNeg : ¬ GateProvable (Neg φ)) {Γ : Context} {f : Formula}
    (hΓ : ∀ g, g ∈ Γ → GateTheory g ∨ MSet φ g) (hDer : ND (.seq Γ f)) : MSet φ f := by
  let n := encodeFormula f
  have hdec : decodeFormula n = f := decodeFormula_encode f
  have hcf : ConsList (f :: henkinChain φ n) := by
    intro Δ hΔ hBot
    let Δ' := Δ.filter (fun g => decide (g ≠ f))
    have hSub : ContextSub Δ (f :: Δ') := by
      intro g hg
      by_cases heq : g = f
      · subst heq; exact .head _
      · exact .tail _ (List.mem_filter.mpr ⟨hg, by simp [heq]⟩)
    have hImp : ND (.seq Δ' (.imp f .bot)) := ND.ii (ND.wk hSub hBot)
    have hBotAll : ND (.seq (Γ ++ Δ') .bot) :=
      ND.ie (ND.wk (fun g hg => List.mem_append_right Γ hg) hImp)
            (ND.wk (fun g hg => List.mem_append_left Δ' hg) hDer)
    apply mset_cons φ hNotNeg (Γ := Γ ++ Δ') _ hBotAll
    intro g hg
    rcases List.mem_append.mp hg with hg1 | hg2
    · exact hΓ g hg1
    · have hgΔ : g ∈ Δ := (List.mem_filter.mp hg2).1
      rcases hΔ g hgΔ with hAx | hMem
      · exact Or.inl hAx
      · cases hMem with
        | head => exact absurd rfl (of_decide_eq_true (List.mem_filter.mp hg2).2)
        | tail _ hhn => exact Or.inr ⟨n, hhn⟩
  refine ⟨n + 1, ?_⟩
  unfold henkinChain; dsimp only; rw [hdec, if_pos hcf]
  split
  · exact .tail _ (.head _)
  · exact .head _

private theorem mset_axiom (φ : Formula) (hNotNeg : ¬ GateProvable (Neg φ)) {p : Formula} (hAx : GateTheory p) :
    MSet φ p :=
  mset_closed φ hNotNeg (Γ := [p])
    (fun g hg => by cases hg with | head => exact Or.inl hAx | tail _ h => cases h)
    (ND.ctx (.head _))

private theorem mset_not_mem_iff (φ : Formula) (hNotNeg : ¬ GateProvable (Neg φ)) (f : Formula) :
    ¬ MSet φ f ↔ MSet φ (.imp f .bot) := by
  constructor
  · intro hnf
    let n := encodeFormula f
    have hdec : decodeFormula n = f := decodeFormula_encode f
    have hnc : ¬ ConsList (f :: henkinChain φ n) := by
      intro hcf; apply hnf; refine ⟨n + 1, ?_⟩
      unfold henkinChain; dsimp only; rw [hdec, if_pos hcf]
      split
      · exact .tail _ (.head _)
      · exact .head _
    have hex : ∃ Γ, (∀ g, g ∈ Γ → GateTheory g ∨ g ∈ f :: henkinChain φ n) ∧ ND (.seq Γ .bot) := by
      apply Classical.byContradiction; intro hall; apply hnc
      intro Γ hΓ hBot; exact hall ⟨Γ, hΓ, hBot⟩
    obtain ⟨Γ, hΓ, hBot⟩ := hex
    let Γ' := Γ.filter (fun g => decide (g ≠ f))
    have hSub : ContextSub Γ (f :: Γ') := by
      intro g hg
      by_cases heq : g = f
      · subst heq; exact .head _
      · exact .tail _ (List.mem_filter.mpr ⟨hg, by simp [heq]⟩)
    have hImp : ND (.seq Γ' (.imp f .bot)) := ND.ii (ND.wk hSub hBot)
    apply mset_closed φ hNotNeg (Γ := Γ') _ hImp
    intro g hg
    have hgΓ : g ∈ Γ := (List.mem_filter.mp hg).1
    rcases hΓ g hgΓ with hAx | hMem
    · exact Or.inl hAx
    · cases hMem with
      | head => exact absurd rfl (of_decide_eq_true (List.mem_filter.mp hg).2)
      | tail _ hhn => exact Or.inr ⟨n, hhn⟩
  · intro hNeg hf
    exact mset_cons φ hNotNeg (Γ := [.imp f .bot, f])
      (fun g hg => by
        cases hg with
        | head => exact Or.inr hNeg
        | tail _ h2 => cases h2 with | head => exact Or.inr hf | tail _ h3 => cases h3)
      (ND.ie (ND.ctx (.head _)) (ND.ctx (.tail _ (.head _))))

private theorem mset_ex_witness (φ : Formula) (hNotNeg : ¬ GateProvable (Neg φ)) {a : Formula}
    (h : MSet φ (.ex a)) : ∃ t : Nat, MSet φ (subst t a) := by
  let n := encodeFormula (.ex a)
  have hdec : decodeFormula n = .ex a := decodeFormula_encode (.ex a)
  have hcf : ConsList (.ex a :: henkinChain φ n) := by
    intro Δ hΔ hBot
    apply mset_cons φ hNotNeg (Γ := Δ) _ hBot
    intro g hg
    rcases hΔ g hg with hAx | hMem
    · exact Or.inl hAx
    · cases hMem with
      | head => exact Or.inr h
      | tail _ hhn => exact Or.inr ⟨n, hhn⟩
  refine ⟨max (boundOf (.ex a)) (listBound (henkinChain φ n)), n + 1, ?_⟩
  change subst (max (boundOf (.ex a)) (listBound (henkinChain φ n))) a ∈ henkinChain φ (n + 1)
  rw [henkinChain.eq_def]; dsimp only; rw [hdec, if_pos hcf]; exact .head _

private def Eqv (φ : Formula) (i j : Nat) : Prop := MSet φ (.eq i j)

private theorem eqv_refl (φ : Formula) (hNotNeg : ¬ GateProvable (Neg φ)) (i : Nat) : Eqv φ i i := by
  have hAx : GateTheory fixedRefl := Or.inl rfl
  have hDer : ND (.seq [fixedRefl] (subst i (.eq 0 0))) := ND.allE i (ND.ctx (.head _))
  exact mset_closed φ hNotNeg (Γ := [fixedRefl])
    (fun g hg => by cases hg with | head => exact Or.inl hAx | tail _ h => cases h) hDer

private theorem eqv_sym (φ : Formula) (hNotNeg : ¬ GateProvable (Neg φ)) {i j : Nat}
    (h : Eqv φ i j) : Eqv φ j i := by
  have hAx : GateTheory fixedSym := Or.inr (Or.inl rfl)
  have h1 : ND (.seq [fixedSym] (.all (.imp (.eq (i + 1) 0) (.eq 0 (i + 1))))) :=
    ND.allE i (ND.ctx (.head _) : ND (.seq [fixedSym] fixedSym))
  have h2 : ND (.seq [fixedSym] (.imp (.eq i j) (.eq j i))) := ND.allE j h1
  exact mset_closed φ hNotNeg (Γ := [fixedSym, .eq i j])
    (fun g hg => by
      cases hg with
      | head => exact Or.inl hAx
      | tail _ h' => cases h' with | head => exact Or.inr h | tail _ h'' => cases h'')
    (ND.ie (ND.wk (fun g hg => by cases hg with | head => exact .head _ | tail _ h' => cases h') h2)
      (ND.ctx (.tail _ (.head _))))

private theorem eqv_trans (φ : Formula) (hNotNeg : ¬ GateProvable (Neg φ)) {i j k : Nat}
    (h1 : Eqv φ i j) (h2 : Eqv φ j k) : Eqv φ i k := by
  have hAx : GateTheory fixedTrans := Or.inr (Or.inr (Or.inl rfl))
  have d0 : ND (.seq [fixedTrans] fixedTrans) := ND.ctx (.head _)
  have d1 := ND.allE i d0
  have d2 := ND.allE j d1
  have d3 : ND (.seq [fixedTrans] (.imp (.eq i j) (.imp (.eq j k) (.eq i k)))) := ND.allE k d2
  have d3' : ND (.seq [fixedTrans, .eq i j, .eq j k] (.imp (.eq i j) (.imp (.eq j k) (.eq i k)))) :=
    ND.wk (fun g hg => by cases hg with | head => exact .head _ | tail _ h' => cases h') d3
  have dFin : ND (.seq [fixedTrans, .eq i j, .eq j k] (.eq i k)) :=
    ND.ie (ND.ie d3' (ND.ctx (.tail _ (.head _)))) (ND.ctx (.tail _ (.tail _ (.head _))))
  exact mset_closed φ hNotNeg (Γ := [fixedTrans, .eq i j, .eq j k])
    (fun g hg => by
      cases hg with
      | head => exact Or.inl hAx
      | tail _ h' => cases h' with
        | head => exact Or.inr h1
        | tail _ h'' => cases h'' with | head => exact Or.inr h2 | tail _ h''' => cases h''')
    dFin

private theorem eqv_mem_congr (φ : Formula) (hNotNeg : ¬ GateProvable (Neg φ)) {i1 i2 j1 j2 : Nat}
    (hi : Eqv φ i1 i2) (hj : Eqv φ j1 j2) (hm : MSet φ (.mem i1 j1)) : MSet φ (.mem i2 j2) := by
  have hAx : GateTheory fixedEqElem := Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  have d0 : ND (.seq [fixedEqElem] fixedEqElem) := ND.ctx (.head _)
  have d1 := ND.allE i1 d0
  have d2 := ND.allE j1 d1
  have d3 := ND.allE i2 d2
  have d4 : ND (.seq [fixedEqElem] (.imp (.eq i1 i2) (.imp (.eq j1 j2) (.imp (.mem i1 j1) (.mem i2 j2))))) :=
    ND.allE j2 d3
  have d4' : ND (.seq [fixedEqElem, .eq i1 i2, .eq j1 j2, .mem i1 j1]
      (.imp (.eq i1 i2) (.imp (.eq j1 j2) (.imp (.mem i1 j1) (.mem i2 j2))))) :=
    ND.wk (fun g hg => by cases hg with | head => exact .head _ | tail _ h' => cases h') d4
  have dFin : ND (.seq [fixedEqElem, .eq i1 i2, .eq j1 j2, .mem i1 j1] (.mem i2 j2)) :=
    ND.ie (ND.ie (ND.ie d4' (ND.ctx (.tail _ (.head _))))
      (ND.ctx (.tail _ (.tail _ (.head _)))))
      (ND.ctx (.tail _ (.tail _ (.tail _ (.head _)))))
  exact mset_closed φ hNotNeg (Γ := [fixedEqElem, .eq i1 i2, .eq j1 j2, .mem i1 j1])
    (fun g hg => by
      cases hg with
      | head => exact Or.inl hAx
      | tail _ h' => cases h' with
        | head => exact Or.inr hi
        | tail _ h'' => cases h'' with
          | head => exact Or.inr hj
          | tail _ h''' => cases h''' with | head => exact Or.inr hm | tail _ h4 => cases h4)
    dFin

private def henkinSetoid (φ : Formula) (hNotNeg : ¬ GateProvable (Neg φ)) : Setoid Nat where
  r := Eqv φ
  iseqv := ⟨eqv_refl φ hNotNeg, fun h => eqv_sym φ hNotNeg h, fun h1 h2 => eqv_trans φ hNotNeg h1 h2⟩

private abbrev HenkinV (φ : Formula) (hNotNeg : ¬ GateProvable (Neg φ)) : Type :=
  Quotient (henkinSetoid φ hNotNeg)

private def HenkinE (φ : Formula) (hNotNeg : ¬ GateProvable (Neg φ)) :
    HenkinV φ hNotNeg → HenkinV φ hNotNeg → Prop :=
  Quotient.lift₂ (fun i j => MSet φ (.mem i j)) (fun _ _ _ _ hi hj => propext
    ⟨fun h => eqv_mem_congr φ hNotNeg hi hj h,
     fun h => eqv_mem_congr φ hNotNeg (eqv_sym φ hNotNeg hi) (eqv_sym φ hNotNeg hj) h⟩)

private def pushNat (σ : Nat → Nat) (t : Nat) : Nat → Nat
  | 0 => t
  | n + 1 => σ n

private theorem pushValue_mk (φ : Formula) (hNotNeg : ¬ GateProvable (Neg φ)) (σ : Nat → Nat) (t : Nat) :
    pushValue (fun i => Quotient.mk (henkinSetoid φ hNotNeg) (σ i))
      (Quotient.mk (henkinSetoid φ hNotNeg) t) =
    (fun i => Quotient.mk (henkinSetoid φ hNotNeg) (pushNat σ t i)) := by
  funext i; cases i <;> rfl

private theorem subst_rename_lift (σ : Nat → Nat) (t : Nat) (p : Formula) :
    subst t (rename (lift σ) p) = rename (pushNat σ t) p := by
  unfold subst; rw [rename_comp]
  have hfn : (fun i => substMap t (lift σ i)) = pushNat σ t := by funext i; cases i <;> rfl
  rw [hfn]

private theorem truth_lemma (φ : Formula) (hNotNeg : ¬ GateProvable (Neg φ)) :
    ∀ (f : Formula) (σ : Nat → Nat),
      eval (HenkinE φ hNotNeg) f (fun i => Quotient.mk (henkinSetoid φ hNotNeg) (σ i)) ↔
        MSet φ (rename σ f)
  | .bot, _ => by
    constructor
    · intro h; exact False.elim h
    · intro h
      exact mset_cons φ hNotNeg (Γ := [.bot])
        (fun g hg => by cases hg with | head => exact Or.inr h | tail _ h' => cases h')
        (ND.ctx (.head _))
  | .mem i j, σ => Iff.rfl
  | .eq i j, σ => by
    change Quotient.mk (henkinSetoid φ hNotNeg) (σ i) = Quotient.mk (henkinSetoid φ hNotNeg) (σ j) ↔
      MSet φ (.eq (σ i) (σ j))
    exact ⟨fun h => Quotient.exact h, fun h => Quotient.sound (s := henkinSetoid φ hNotNeg) h⟩
  | .and a b, σ => by
    simp only [eval, truth_lemma φ hNotNeg a σ, truth_lemma φ hNotNeg b σ]
    constructor
    · rintro ⟨ha, hb⟩
      exact mset_closed φ hNotNeg (Γ := [rename σ a, rename σ b])
        (fun g hg => by
          cases hg with
          | head => exact Or.inr ha
          | tail _ h' => cases h' with | head => exact Or.inr hb | tail _ h'' => cases h'')
        (ND.ci (ND.ctx (.head _)) (ND.ctx (.tail _ (.head _))))
    · intro hab
      constructor
      · exact mset_closed φ hNotNeg (Γ := [.and (rename σ a) (rename σ b)])
          (fun g hg => by cases hg with | head => exact Or.inr hab | tail _ h' => cases h')
          (ND.ce1 (ND.ctx (.head _)))
      · exact mset_closed φ hNotNeg (Γ := [.and (rename σ a) (rename σ b)])
          (fun g hg => by cases hg with | head => exact Or.inr hab | tail _ h' => cases h')
          (ND.ce2 (ND.ctx (.head _)))
  | .or a b, σ => by
    simp only [eval, truth_lemma φ hNotNeg a σ, truth_lemma φ hNotNeg b σ]
    constructor
    · intro h
      cases h with
      | inl ha =>
        exact mset_closed φ hNotNeg (Γ := [rename σ a])
          (fun g hg => by cases hg with | head => exact Or.inr ha | tail _ h' => cases h')
          (ND.di1 (ND.ctx (.head _)))
      | inr hb =>
        exact mset_closed φ hNotNeg (Γ := [rename σ b])
          (fun g hg => by cases hg with | head => exact Or.inr hb | tail _ h' => cases h')
          (ND.di2 (ND.ctx (.head _)))
    · intro hor
      apply Classical.byContradiction; intro hnot
      have hna : MSet φ (.imp (rename σ a) .bot) :=
        (mset_not_mem_iff φ hNotNeg _).mp (fun ha => hnot (Or.inl ha))
      have hnb : MSet φ (.imp (rename σ b) .bot) :=
        (mset_not_mem_iff φ hNotNeg _).mp (fun hb => hnot (Or.inr hb))
      have hBot : ND (.seq [.or (rename σ a) (rename σ b), .imp (rename σ a) .bot, .imp (rename σ b) .bot] .bot) :=
        ND.de (ND.ctx (.head _))
          (ND.branchPair
            (ND.ie (ND.ctx (.tail _ (.tail _ (.head _)))) (ND.ctx (.head _)))
            (ND.ie (ND.ctx (.tail _ (.tail _ (.tail _ (.head _))))) (ND.ctx (.head _))))
      exact mset_cons φ hNotNeg (Γ := [.or (rename σ a) (rename σ b), .imp (rename σ a) .bot, .imp (rename σ b) .bot])
        (fun g hg => by
          cases hg with
          | head => exact Or.inr hor
          | tail _ h1 => cases h1 with
            | head => exact Or.inr hna
            | tail _ h2 => cases h2 with | head => exact Or.inr hnb | tail _ h3 => cases h3)
        hBot
  | .imp a b, σ => by
    simp only [eval, truth_lemma φ hNotNeg a σ, truth_lemma φ hNotNeg b σ]
    constructor
    · intro h
      cases Classical.em (MSet φ (rename σ a)) with
      | inl ha =>
        have hb := h ha
        exact mset_closed φ hNotNeg (Γ := [rename σ b])
          (fun g hg => by cases hg with | head => exact Or.inr hb | tail _ h' => cases h')
          (ND.ii (ND.ctx (.tail _ (.head _))))
      | inr hna =>
        have hna' := (mset_not_mem_iff φ hNotNeg _).mp hna
        exact mset_closed φ hNotNeg (Γ := [.imp (rename σ a) .bot])
          (fun g hg => by cases hg with | head => exact Or.inr hna' | tail _ h' => cases h')
          (ND.ii (ND.exp (ND.ie (ND.ctx (.tail _ (.head _))) (ND.ctx (.head _)))))
    · intro hab ha
      exact mset_closed φ hNotNeg (Γ := [.imp (rename σ a) (rename σ b), rename σ a])
        (fun g hg => by
          cases hg with
          | head => exact Or.inr hab
          | tail _ h' => cases h' with | head => exact Or.inr ha | tail _ h'' => cases h'')
        (ND.ie (ND.ctx (.head _)) (ND.ctx (.tail _ (.head _))))
  | .all p, σ => by
    constructor
    · intro h
      apply Classical.byContradiction; intro hna
      have hNeg := (mset_not_mem_iff φ hNotNeg _).mp hna
      have hExNeg : MSet φ (.ex (.imp (rename (lift σ) p) .bot)) :=
        mset_closed φ hNotNeg (Γ := [.imp (.all (rename (lift σ) p)) .bot])
          (fun g hg => by cases hg with | head => exact Or.inr hNeg | tail _ h' => cases h')
          (nd_not_all_imp_ex_not (ND.ctx (.head _)))
      obtain ⟨t, ht⟩ := mset_ex_witness φ hNotNeg hExNeg
      have ht' : MSet φ (.imp (rename (pushNat σ t) p) .bot) := by
        have hEq : subst t (.imp (rename (lift σ) p) .bot) = .imp (rename (pushNat σ t) p) .bot := by
          change Formula.imp (subst t (rename (lift σ) p)) .bot = _
          rw [subst_rename_lift]
        rwa [hEq] at ht
      have hp := h (Quotient.mk (henkinSetoid φ hNotNeg) t)
      rw [pushValue_mk] at hp
      have hpt := (truth_lemma φ hNotNeg p (pushNat σ t)).mp hp
      exact (mset_not_mem_iff φ hNotNeg _).mpr ht' hpt
    · intro hall x
      refine Quotient.inductionOn x (fun t => ?_)
      rw [pushValue_mk, truth_lemma φ hNotNeg p (pushNat σ t), ← subst_rename_lift]
      exact mset_closed φ hNotNeg (Γ := [.all (rename (lift σ) p)])
        (fun g hg => by cases hg with | head => exact Or.inr hall | tail _ h' => cases h')
        (ND.allE t (ND.ctx (.head _)))
  | .ex p, σ => by
    constructor
    · rintro ⟨x, hx⟩
      refine Quotient.inductionOn x (fun t ht => ?_) hx
      rw [pushValue_mk, truth_lemma φ hNotNeg p (pushNat σ t), ← subst_rename_lift] at ht
      exact mset_closed φ hNotNeg (Γ := [subst t (rename (lift σ) p)])
        (fun g hg => by cases hg with | head => exact Or.inr ht | tail _ h' => cases h')
        (ND.exI t (ND.ctx (.head _)))
    · intro hex
      obtain ⟨t, ht⟩ := mset_ex_witness φ hNotNeg hex
      refine ⟨Quotient.mk (henkinSetoid φ hNotNeg) t, ?_⟩
      rw [pushValue_mk, truth_lemma φ hNotNeg p (pushNat σ t), ← subst_rename_lift]
      exact ht

private theorem eval_congr_bound {V : Type} (E : V → V → Prop) :
    ∀ (f : Formula) (n : Nat) (s₁ s₂ : Nat → V),
      Bound f n → (∀ i < n, s₁ i = s₂ i) → (eval E f s₁ ↔ eval E f s₂)
  | .bot, _, _, _, _, _ => Iff.rfl
  | .mem i j, _, _, _, ⟨hi, hj⟩, h => by simp [eval, h i hi, h j hj]
  | .eq i j, _, _, _, ⟨hi, hj⟩, h => by simp [eval, h i hi, h j hj]
  | .and a b, n, s₁, s₂, ⟨ha, hb⟩, h => by
    simp [eval, eval_congr_bound E a n s₁ s₂ ha h, eval_congr_bound E b n s₁ s₂ hb h]
  | .or a b, n, s₁, s₂, ⟨ha, hb⟩, h => by
    simp [eval, eval_congr_bound E a n s₁ s₂ ha h, eval_congr_bound E b n s₁ s₂ hb h]
  | .imp a b, n, s₁, s₂, ⟨ha, hb⟩, h => by
    simp [eval, eval_congr_bound E a n s₁ s₂ ha h, eval_congr_bound E b n s₁ s₂ hb h]
  | .all a, n, s₁, s₂, ha, h => by
    constructor
    · intro h1 x
      exact (eval_congr_bound E a (n + 1) (pushValue s₁ x) (pushValue s₂ x) ha (fun i hi => by
        cases i with | zero => rfl | succ k => exact h k (Nat.lt_of_succ_lt_succ hi))).mp (h1 x)
    · intro h2 x
      exact (eval_congr_bound E a (n + 1) (pushValue s₁ x) (pushValue s₂ x) ha (fun i hi => by
        cases i with | zero => rfl | succ k => exact h k (Nat.lt_of_succ_lt_succ hi))).mpr (h2 x)
  | .ex a, n, s₁, s₂, ha, h => by
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨x, (eval_congr_bound E a (n + 1) (pushValue s₁ x) (pushValue s₂ x) ha (fun i hi => by
        cases i with | zero => rfl | succ k => exact h k (Nat.lt_of_succ_lt_succ hi))).mp hx⟩
    · rintro ⟨x, hx⟩
      exact ⟨x, (eval_congr_bound E a (n + 1) (pushValue s₁ x) (pushValue s₂ x) ha (fun i hi => by
        cases i with | zero => rfl | succ k => exact h k (Nat.lt_of_succ_lt_succ hi))).mpr hx⟩

private def GateModel {M : Type} (R : M → M → Prop) : Prop :=
  ∀ q, GateTheory q → ∀ s : Nat → M, eval R q s

private theorem gate_henkin_model (φ : Formula) (hClosed : Closed φ) :
    ¬ GateProvable (Neg φ) →
    ∃ (M : Type) (R : M → M → Prop), Nonempty M ∧ GateModel R ∧ ∀ s : Nat → M, eval R φ s := by
  intro hNotNeg
  refine ⟨HenkinV φ hNotNeg, HenkinE φ hNotNeg, ⟨Quotient.mk (henkinSetoid φ hNotNeg) 0⟩, ?_, ?_⟩
  · intro p hAx s
    have h0 : eval (HenkinE φ hNotNeg) p (fun i => Quotient.mk (henkinSetoid φ hNotNeg) (id i)) := by
      rw [truth_lemma φ hNotNeg p id, rename_id]; exact mset_axiom φ hNotNeg hAx
    exact (eval_congr_bound (HenkinE φ hNotNeg) p 0 s _ (bound_gateTheory hAx) (fun _ h => nomatch h)).mpr h0
  · intro s
    have h0 : eval (HenkinE φ hNotNeg) φ (fun i => Quotient.mk (henkinSetoid φ hNotNeg) (id i)) := by
      rw [truth_lemma φ hNotNeg φ id, rename_id]; exact ⟨0, .head _⟩
    exact (eval_congr_bound (HenkinE φ hNotNeg) φ 0 s _ hClosed (fun _ h => nomatch h)).mpr h0

private theorem gate_complete (ψ : Formula) (hClosed : Closed ψ)
    (hVal : ∀ (M : Type) (R : M → M → Prop), Nonempty M → GateModel R → ∀ s : Nat → M, eval R ψ s) :
    GateProvable ψ := by
  apply Classical.byContradiction
  intro hNotProv
  have hNotNegNeg : ¬ GateProvable (Neg (Neg ψ)) := by
    rintro ⟨Γ, hΓ, hDer⟩
    apply hNotProv
    refine ⟨Γ, hΓ, nd_dne ?_⟩
    exact ND.ie (ND.wk (fun g hg => .tail _ hg) hDer) (ND.ctx (.head _))
  have hNegCl : Closed (Neg ψ) := ⟨hClosed, trivial⟩
  obtain ⟨M, R, hNE, hGM, hEval⟩ := gate_henkin_model (Neg ψ) hNegCl hNotNegNeg
  obtain ⟨m0⟩ := hNE
  exact hEval (fun _ => m0) (hVal M R ⟨m0⟩ hGM (fun _ => m0))

/-! ### Part 2: `eval` / `Bound` Helpers and Local ND Soundness -/

private theorem eval_rename {V : Type} (E : V → V → Prop) :
    ∀ (f : Formula) (σ : Nat → Nat) (s : Nat → V),
      eval E (rename σ f) s ↔ eval E f (fun i => s (σ i))
  | .bot, _, _ => Iff.rfl
  | .mem _ _, _, _ => Iff.rfl
  | .eq _ _, _, _ => Iff.rfl
  | .and a b, σ, s => by simp [rename, eval, eval_rename E a σ s, eval_rename E b σ s]
  | .or a b, σ, s => by simp [rename, eval, eval_rename E a σ s, eval_rename E b σ s]
  | .imp a b, σ, s => by simp [rename, eval, eval_rename E a σ s, eval_rename E b σ s]
  | .all a, σ, s => by
    simp only [rename, eval]
    constructor
    · intro h x
      have hx := (eval_rename E a (lift σ) (pushValue s x)).mp (h x)
      have hfn : (fun i => pushValue s x (lift σ i)) = pushValue (fun i => s (σ i)) x := by
        funext i; cases i <;> rfl
      rwa [hfn] at hx
    · intro h x
      apply (eval_rename E a (lift σ) (pushValue s x)).mpr
      have hfn : (fun i => pushValue s x (lift σ i)) = pushValue (fun i => s (σ i)) x := by
        funext i; cases i <;> rfl
      rw [hfn]; exact h x
  | .ex a, σ, s => by
    simp only [rename, eval]
    constructor
    · rintro ⟨x, hx⟩
      have hx' := (eval_rename E a (lift σ) (pushValue s x)).mp hx
      have hfn : (fun i => pushValue s x (lift σ i)) = pushValue (fun i => s (σ i)) x := by
        funext i; cases i <;> rfl
      exact ⟨x, hfn ▸ hx'⟩
    · rintro ⟨x, hx⟩
      refine ⟨x, (eval_rename E a (lift σ) (pushValue s x)).mpr ?_⟩
      have hfn : (fun i => pushValue s x (lift σ i)) = pushValue (fun i => s (σ i)) x := by
        funext i; cases i <;> rfl
      rw [hfn]; exact hx

private theorem eval_shift {V : Type} (E : V → V → Prop) (f : Formula) (s : Nat → V) (x : V) :
    eval E (shift f) (pushValue s x) ↔ eval E f s := by
  unfold shift; rw [eval_rename]; rfl

private theorem eval_subst {V : Type} (E : V → V → Prop) (t : Nat) (f : Formula) (s : Nat → V) :
    eval E (subst t f) s ↔ eval E f (pushValue s (s t)) := by
  unfold subst; rw [eval_rename]
  have hfn : (fun i => s (substMap t i)) = pushValue s (s t) := by funext i; cases i <;> rfl
  rw [hfn]

private def RowValid {V : Type} (E : V → V → Prop) : Row → Prop
  | .seq Γ a => ∀ s : Nat → V, (∀ g, g ∈ Γ → eval E g s) → eval E a s
  | .branches Γ a b c =>
      ∀ s : Nat → V, (∀ g, g ∈ Γ → eval E g s) → (eval E a s ∨ eval E b s) → eval E c s

private theorem nd_sound_row {V : Type} (E : V → V → Prop) {r : Row} (h : ND r) : RowValid E r := by
  induction h with
  | ctx hmem => intro s hΓ; exact hΓ _ hmem
  | pc _ a b =>
    intro s _ h1
    by_cases ha : eval E a s
    · exact ha
    · exact h1 (fun ha' => False.elim (ha ha'))
  | ii _ ih =>
    intro s hΓ ha
    exact ih s (fun g hg => by cases hg with | head => exact ha | tail _ h => exact hΓ g h)
  | ie _ _ ih1 ih2 => intro s hΓ; exact ih1 s hΓ (ih2 s hΓ)
  | exp _ ih => intro s hΓ; exact False.elim (ih s hΓ)
  | ci _ _ ih1 ih2 => intro s hΓ; exact ⟨ih1 s hΓ, ih2 s hΓ⟩
  | ce1 _ ih => intro s hΓ; exact (ih s hΓ).1
  | ce2 _ ih => intro s hΓ; exact (ih s hΓ).2
  | di1 _ ih => intro s hΓ; exact Or.inl (ih s hΓ)
  | di2 _ ih => intro s hΓ; exact Or.inr (ih s hΓ)
  | branchPair _ _ ih1 ih2 =>
    intro s hΓ hor
    cases hor with
    | inl ha => exact ih1 s (fun g hg => by cases hg with | head => exact ha | tail _ h => exact hΓ g h)
    | inr hb => exact ih2 s (fun g hg => by cases hg with | head => exact hb | tail _ h => exact hΓ g h)
  | de _ _ ih1 ih2 => intro s hΓ; exact ih2 s hΓ (ih1 s hΓ)
  | wk hsub _ ih => intro s hΓ; exact ih s (fun g hg => hΓ g (hsub g hg))
  | allI _ ih =>
    intro s hΓ x
    apply ih (pushValue s x)
    intro g hg
    rcases List.mem_map.mp hg with ⟨g0, hg0, rfl⟩
    exact (eval_shift E g0 s x).mpr (hΓ g0 hg0)
  | allE t _ ih =>
    intro s hΓ
    exact (eval_subst E t _ s).mpr (ih s hΓ (s t))
  | exI t _ ih =>
    intro s hΓ
    exact ⟨s t, (eval_subst E t _ s).mp (ih s hΓ)⟩
  | exE _ _ ih1 ih2 =>
    intro s hΓ
    obtain ⟨x, hx⟩ := ih1 s hΓ
    have hshift := ih2 (pushValue s x) (fun g hg => by
      cases hg with
      | head => exact hx
      | tail _ hg' =>
        rcases List.mem_map.mp hg' with ⟨g0, hg0, rfl⟩
        exact (eval_shift E g0 s x).mpr (hΓ g0 hg0))
    exact (eval_shift E _ s x).mp hshift

private theorem nd_sound_local {V : Type} (E : V → V → Prop) (hM : Model E)
    {φ : Formula} (hProv : Provable φ) (s : Nat → V) : eval E φ s := by
  obtain ⟨Γ, hΓ, hDer⟩ := hProv
  exact nd_sound_row E hDer s (fun g hg => hM g (hΓ g hg) s)

private theorem eval_allPrefix {V : Type} (E : V → V → Prop) :
    ∀ (n : Nat) (f : Formula) (s : Nat → V),
      eval E (allPrefix n f) s → ∀ t : Nat → V, (∀ i, i ≥ n → t i = s (i - n)) → eval E f t
  | 0, f, s, h, t, ht => by
    have heq : t = s := funext (fun i => by simpa using ht i (Nat.zero_le i))
    rwa [heq]
  | n + 1, f, s, h, t, ht => by
    have h1 := eval_allPrefix E n f (pushValue s (t n)) (h (t n)) t
    apply h1
    intro i hi
    by_cases hEq : i = n
    · subst hEq; simp [pushValue]
    · have hgt : i ≥ n + 1 := by omega
      have hsub : i - n = (i - (n + 1)) + 1 := by omega
      rw [hsub]; simp only [pushValue]; exact ht i hgt

private theorem eval_allPrefix_iff {V : Type} (E : V → V → Prop) :
    ∀ (n : Nat) (f : Formula) (s : Nat → V),
      eval E (allPrefix n f) s ↔ ∀ p : Fin n → V,
        eval E f (fun i => if h : i < n then p ⟨i, h⟩ else s (i - n))
  | 0, f, s => by
    simp only [allPrefix]
    constructor
    · intro h p
      have heq : (fun i => if h : i < 0 then p ⟨i, h⟩ else s (i - 0)) = s := by
        funext i; simp
      rwa [heq]
    · intro h
      have h0 := h Fin.elim0
      have heq : (fun i => if h : i < 0 then (Fin.elim0 ⟨i, h⟩ : V) else s (i - 0)) = s := by
        funext i; simp
      rwa [heq] at h0
  | n + 1, f, s => by
    constructor
    · intro h p
      have hrec := (eval_allPrefix_iff E n f (pushValue s (p ⟨n, Nat.lt_succ_self n⟩))).mp
        (h (p ⟨n, Nat.lt_succ_self n⟩))
        (fun j => p ⟨j.val, Nat.lt_trans j.isLt (Nat.lt_succ_self n)⟩)
      have heq : (fun i => if hi : i < n then p ⟨i, Nat.lt_trans hi (Nat.lt_succ_self n)⟩
          else pushValue s (p ⟨n, Nat.lt_succ_self n⟩) (i - n)) =
          (fun i => if hi : i < n + 1 then p ⟨i, hi⟩ else s (i - (n + 1))) := by
        funext i
        by_cases hlt : i < n
        · have hlt' : i < n + 1 := Nat.lt_trans hlt (Nat.lt_succ_self n)
          simp [hlt, hlt']
        · by_cases heqn : i = n
          · subst heqn; simp [pushValue]
          · have hgt : ¬ i < n + 1 := by omega
            have hsub : i - n = (i - (n + 1)) + 1 := by omega
            simp [hlt, hgt, hsub, pushValue]
      rwa [heq] at hrec
    · intro h x
      apply (eval_allPrefix_iff E n f (pushValue s x)).mpr
      intro p
      let p' : Fin (n + 1) → V := fun j =>
        if hj : j.val < n then p ⟨j.val, hj⟩ else x
      have hp' := h p'
      have heq : (fun i => if hi : i < n + 1 then p' ⟨i, hi⟩ else s (i - (n + 1))) =
          (fun i => if hi : i < n then p ⟨i, hi⟩ else pushValue s x (i - n)) := by
        funext i
        by_cases hlt : i < n
        · have hlt' : i < n + 1 := Nat.lt_trans hlt (Nat.lt_succ_self n)
          simp [hlt, hlt', p']
        · by_cases heqn : i = n
          · subst heqn; simp [p', pushValue]
          · have hgt : ¬ i < n + 1 := by omega
            have hsub : i - n = (i - (n + 1)) + 1 := by omega
            simp [hlt, hgt, hsub, pushValue]
      rwa [heq] at hp'

private theorem pointed_hull {M : Type} {R : M → M → Prop} (hGM : GateModel R)
    (n : Nat) (θ : Formula) (hbd : Bound θ (n + 2)) (s : Nat → M) (u v : M) :
    ∃ C : M,
      (eval R θ (pushValue (pushValue s u) v) → R v C) ∧
      ∀ z : M, R z C →
        (∃ p : M, eval R θ (pushValue (pushValue s p) z)) ∧
        ∀ w : M, (∀ t : M, R t w → R t z) →
          (∃ r : M, eval R θ (pushValue (pushValue s w) r)) →
          (∃ q : M, eval R θ (pushValue (pushValue s w) q) ∧ R q C) := by
  have hAx : GateTheory (gateSent n θ) := Or.inr (Or.inr (Or.inr (Or.inr ⟨n, θ, hbd, rfl⟩)))
  have hSat2 := hGM (gateSent n θ) hAx (fun i => s (i + n))
  unfold gateSent at hSat2
  have hInst2 := eval_allPrefix R n _ (fun i => s (i + n)) hSat2 s
    (fun i hi => by have : i - n + n = i := Nat.sub_add_cancel hi; rw [this])
  obtain ⟨C, h1, h2⟩ := hInst2 u v
  refine ⟨C, ?_, ?_⟩
  · intro hθ
    apply h1
    rw [eval_rename]
    have hfn : (fun i => pushValue (pushValue (pushValue s u) v) C (gateRen0 i)) =
        pushValue (pushValue s u) v := by
      funext i
      cases i with
      | zero => rfl
      | succ i => cases i <;> rfl
    rwa [hfn]
  · intro z hz
    obtain ⟨⟨p, hp⟩, hstep⟩ := h2 z hz
    constructor
    · refine ⟨p, ?_⟩
      rw [eval_rename] at hp
      have hfn : (fun i => pushValue (pushValue (pushValue (pushValue (pushValue s u) v) C) z) p (gateRen1 i)) =
          pushValue (pushValue s p) z := by
        funext i
        cases i with
        | zero => rfl
        | succ i => cases i <;> rfl
      rwa [hfn] at hp
    · intro w hsub ⟨r, hr⟩
      have hstep' := hstep w hsub
      have hex : ∃ r', eval R (rename gateRen2 θ)
          (pushValue (pushValue (pushValue (pushValue (pushValue (pushValue s u) v) C) z) w) r') := by
        refine ⟨r, ?_⟩
        rw [eval_rename]
        have hfn : (fun i => pushValue (pushValue (pushValue (pushValue (pushValue (pushValue s u) v) C) z) w) r (gateRen2 i)) =
            pushValue (pushValue s w) r := by
          funext i
          cases i with
          | zero => rfl
          | succ i => cases i <;> rfl
        rwa [hfn]
      obtain ⟨q, hq1, hq2⟩ := hstep' hex
      refine ⟨q, ?_, hq2⟩
      rw [eval_rename] at hq1
      have hfn : (fun i => pushValue (pushValue (pushValue (pushValue (pushValue (pushValue s u) v) C) z) w) q (gateRen2 i)) =
          pushValue (pushValue s w) q := by
        funext i
        cases i with
        | zero => rfl
        | succ i => cases i <;> rfl
      rwa [hfn] at hq1

/-! ### Part 3: Semantic `GateModel` Inner-ZF Construction `N_e` -/

private def EmptyR {M : Type} (R : M → M → Prop) (a : M) : Prop :=
  ∀ y, ¬ R y a

private def SingR {M : Type} (R : M → M → Prop) (x s : M) : Prop :=
  ∀ y, R y s ↔ y = x

private def TagR {M : Type} (R : M → M → Prop) (e x t : M) : Prop :=
  ∃ s, SingR R x s ∧ ∀ y, R y t ↔ y = e ∨ y = s

private def MemER {M : Type} (R : M → M → Prop) (e x a : M) : Prop :=
  ∃ t, TagR R e x t ∧ R t a

private def PairER {M : Type} (R : M → M → Prop) (e a b p : M) : Prop :=
  ∀ y, MemER R e y p ↔ y = a ∨ y = b

private def OPER {M : Type} (R : M → M → Prop) (e a b p : M) : Prop :=
  ∃ aa ab, PairER R e a a aa ∧ PairER R e a b ab ∧ PairER R e aa ab p

private def InRelER {M : Type} (R : M → M → Prop) (e r a b : M) : Prop :=
  ∃ p, OPER R e a b p ∧ MemER R e p r

private def IsBisimR {M : Type} (R : M → M → Prop) (e r : M) : Prop :=
  ∀ a b, InRelER R e r a b →
    (∀ x, MemER R e x a → ∃ y, MemER R e y b ∧ InRelER R e r x y) ∧
    (∀ y, MemER R e y b → ∃ x, MemER R e x a ∧ InRelER R e r x y)

private def EqER {M : Type} (R : M → M → Prop) (e a b : M) : Prop :=
  ∃ r, IsBisimR R e r ∧ InRelER R e r a b

private def MemNeR {M : Type} (R : M → M → Prop) (e a b : M) : Prop :=
  ∃ z, EqER R e a z ∧ MemER R e z b

private def IsTransER {M : Type} (R : M → M → Prop) (e t : M) : Prop :=
  ∀ x y, MemER R e x t → MemER R e y x → MemER R e y t

private def WellFoundedER {M : Type} (R : M → M → Prop) (e t : M) : Prop :=
  ∀ y, (∃ z, MemER R e z y ∧ MemER R e z t) →
    ∃ z, MemER R e z y ∧ MemER R e z t ∧ ∀ w, MemER R e w z → ¬ MemER R e w y

private def DomER {M : Type} (R : M → M → Prop) (e x : M) : Prop :=
  ∃ t, IsTransER R e t ∧ MemER R e x t ∧ WellFoundedER R e t

private def SuccER {M : Type} (R : M → M → Prop) (e a b : M) : Prop :=
  ∀ y, MemER R e y b ↔ MemER R e y a ∨ y = a

private def fSuccE (e a b : Nat) : Formula :=
  .all (fIff (fMemE (e + 1) 0 (b + 1)) (.or (fMemE (e + 1) 0 (a + 1)) (.eq 0 (a + 1))))

/-! #### `eval` and `Bound` lemmas for the `GateModel` formula builders -/

private theorem eval_fNot {M : Type} (R : M → M → Prop) (p : Formula) (s : Nat → M) :
    eval R (fNot p) s ↔ ¬ eval R p s := Iff.rfl

private theorem eval_fIff {M : Type} (R : M → M → Prop) (p q : Formula) (s : Nat → M) :
    eval R (fIff p q) s ↔ (eval R p s ↔ eval R q s) :=
  ⟨fun ⟨h1, h2⟩ => ⟨h1, h2⟩, fun h => ⟨h.mp, h.mpr⟩⟩

private theorem eval_fEmpty {M : Type} (R : M → M → Prop) (a : Nat) (s : Nat → M) :
    eval R (fEmpty a) s ↔ EmptyR R (s a) := by
  simp [fEmpty, eval, fNot, EmptyR, pushValue]

private theorem eval_fSing {M : Type} (R : M → M → Prop) (x a : Nat) (s : Nat → M) :
    eval R (fSing x a) s ↔ SingR R (s x) (s a) := by
  simp [fSing, eval, eval_fIff, SingR, pushValue]

private theorem eval_fTag {M : Type} (R : M → M → Prop) (e x t : Nat) (s : Nat → M) :
    eval R (fTag e x t) s ↔ TagR R (s e) (s x) (s t) := by
  simp [fTag, eval, eval_fSing, eval_fIff, TagR, pushValue]

private theorem eval_fMemE {M : Type} (R : M → M → Prop) (e x a : Nat) (s : Nat → M) :
    eval R (fMemE e x a) s ↔ MemER R (s e) (s x) (s a) := by
  simp [fMemE, eval, eval_fTag, MemER, pushValue]

private theorem eval_fPairE {M : Type} (R : M → M → Prop) (e a b p : Nat) (s : Nat → M) :
    eval R (fPairE e a b p) s ↔ PairER R (s e) (s a) (s b) (s p) := by
  simp [fPairE, eval, eval_fIff, eval_fMemE, PairER, pushValue]

private theorem eval_fOPE {M : Type} (R : M → M → Prop) (e a b p : Nat) (s : Nat → M) :
    eval R (fOPE e a b p) s ↔ OPER R (s e) (s a) (s b) (s p) := by
  simp [fOPE, eval, eval_fPairE, OPER, pushValue]

private theorem eval_fInRelE {M : Type} (R : M → M → Prop) (e r a b : Nat) (s : Nat → M) :
    eval R (fInRelE e r a b) s ↔ InRelER R (s e) (s r) (s a) (s b) := by
  simp [fInRelE, eval, eval_fOPE, eval_fMemE, InRelER, pushValue]

private theorem eval_fIsBisim {M : Type} (R : M → M → Prop) (e r : Nat) (s : Nat → M) :
    eval R (fIsBisim e r) s ↔ IsBisimR R (s e) (s r) := by
  simp [fIsBisim, eval, eval_fInRelE, eval_fMemE, IsBisimR, pushValue]

private theorem eval_fEqE {M : Type} (R : M → M → Prop) (e a b : Nat) (s : Nat → M) :
    eval R (fEqE e a b) s ↔ EqER R (s e) (s a) (s b) := by
  simp [fEqE, eval, eval_fIsBisim, eval_fInRelE, EqER, pushValue]

private theorem eval_fMemNe {M : Type} (R : M → M → Prop) (e a b : Nat) (s : Nat → M) :
    eval R (fMemNe e a b) s ↔ MemNeR R (s e) (s a) (s b) := by
  simp [fMemNe, eval, eval_fEqE, eval_fMemE, MemNeR, pushValue]

private theorem eval_fIsTransE {M : Type} (R : M → M → Prop) (e t : Nat) (s : Nat → M) :
    eval R (fIsTransE e t) s ↔ IsTransER R (s e) (s t) := by
  simp [fIsTransE, eval, eval_fMemE, IsTransER, pushValue]

private theorem eval_fDomE {M : Type} (R : M → M → Prop) (e x : Nat) (s : Nat → M) :
    eval R (fDomE e x) s ↔ DomER R (s e) (s x) := by
  simp [fDomE, eval, eval_fIsTransE, eval_fMemE, eval_fNot, DomER, WellFoundedER, pushValue]

private theorem eval_fSuccE {M : Type} (R : M → M → Prop) (e a b : Nat) (s : Nat → M) :
    eval R (fSuccE e a b) s ↔ SuccER R (s e) (s a) (s b) := by
  simp [fSuccE, eval, eval_fIff, eval_fMemE, SuccER, pushValue]

private theorem bound_fEmpty {a n : Nat} (ha : a < n) : Bound (fEmpty a) n := by
  simp [fEmpty, fNot, Bound]; omega

private theorem bound_fSing {x s n : Nat} (hx : x < n) (hs : s < n) : Bound (fSing x s) n := by
  simp [fSing, fIff, Bound]; omega

private theorem bound_fTag {e x t n : Nat} (he : e < n) (hx : x < n) (ht : t < n) : Bound (fTag e x t) n := by
  refine ⟨bound_fSing (by omega) (by omega), ?_⟩
  simp [fIff, Bound]; omega

private theorem bound_fMemE {e x a n : Nat} (he : e < n) (hx : x < n) (ha : a < n) : Bound (fMemE e x a) n :=
  ⟨bound_fTag (by omega) (by omega) (by omega), by omega, by omega⟩

private theorem bound_fPairE {e a b p n : Nat} (he : e < n) (ha : a < n) (hb : b < n) (hp : p < n) :
    Bound (fPairE e a b p) n := by
  have hm := bound_fMemE (e := e + 1) (x := 0) (a := p + 1) (n := n + 1) (by omega) (by omega) (by omega)
  refine ⟨⟨hm, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, hm⟩⟩

private theorem bound_fOPE {e a b p n : Nat} (he : e < n) (ha : a < n) (hb : b < n) (hp : p < n) :
    Bound (fOPE e a b p) n :=
  ⟨bound_fPairE (by omega) (by omega) (by omega) (by omega),
   bound_fPairE (by omega) (by omega) (by omega) (by omega),
   bound_fPairE (by omega) (by omega) (by omega) (by omega)⟩

private theorem bound_fInRelE {e r a b n : Nat} (he : e < n) (hr : r < n) (ha : a < n) (hb : b < n) :
    Bound (fInRelE e r a b) n :=
  ⟨bound_fOPE (by omega) (by omega) (by omega) (by omega),
   bound_fMemE (by omega) (by omega) (by omega)⟩

private theorem bound_fIsBisim {e r n : Nat} (he : e < n) (hr : r < n) :
    Bound (fIsBisim e r) n :=
  ⟨bound_fInRelE (by omega) (by omega) (by omega) (by omega),
   ⟨bound_fMemE (by omega) (by omega) (by omega),
    bound_fMemE (by omega) (by omega) (by omega),
    bound_fInRelE (by omega) (by omega) (by omega) (by omega)⟩,
   ⟨bound_fMemE (by omega) (by omega) (by omega),
    bound_fMemE (by omega) (by omega) (by omega),
    bound_fInRelE (by omega) (by omega) (by omega) (by omega)⟩⟩

private theorem bound_fEqE {e a b n : Nat} (he : e < n) (ha : a < n) (hb : b < n) :
    Bound (fEqE e a b) n :=
  ⟨bound_fIsBisim (by omega) (by omega),
   bound_fInRelE (by omega) (by omega) (by omega) (by omega)⟩

private theorem bound_fMemNe {e a b n : Nat} (he : e < n) (ha : a < n) (hb : b < n) :
    Bound (fMemNe e a b) n :=
  ⟨bound_fEqE (by omega) (by omega) (by omega),
   bound_fMemE (by omega) (by omega) (by omega)⟩

private theorem bound_fIsTransE {e t n : Nat} (he : e < n) (ht : t < n) :
    Bound (fIsTransE e t) n :=
  ⟨bound_fMemE (by omega) (by omega) (by omega),
   bound_fMemE (by omega) (by omega) (by omega),
   bound_fMemE (by omega) (by omega) (by omega)⟩

private theorem bound_fDomE {e x n : Nat} (he : e < n) (hx : x < n) :
    Bound (fDomE e x) n :=
  ⟨bound_fIsTransE (by omega) (by omega),
   bound_fMemE (by omega) (by omega) (by omega),
   ⟨⟨bound_fMemE (by omega) (by omega) (by omega), bound_fMemE (by omega) (by omega) (by omega)⟩,
    ⟨bound_fMemE (by omega) (by omega) (by omega),
     bound_fMemE (by omega) (by omega) (by omega),
     ⟨bound_fMemE (by omega) (by omega) (by omega),
      ⟨bound_fMemE (by omega) (by omega) (by omega), trivial⟩⟩⟩⟩⟩

private theorem bound_fSuccE {e a b n : Nat} (he : e < n) (ha : a < n) (hb : b < n) :
    Bound (fSuccE e a b) n := by
  have h1 := bound_fMemE (e := e + 1) (x := 0) (a := b + 1) (n := n + 1) (by omega) (by omega) (by omega)
  have h2 := bound_fMemE (e := e + 1) (x := 0) (a := a + 1) (n := n + 1) (by omega) (by omega) (by omega)
  refine ⟨⟨h1, h2, by omega, by omega⟩, ⟨⟨h2, by omega, by omega⟩, h1⟩⟩

private theorem bound_J_trans : ∀ (φ : Formula) (k : Nat), Bound φ k → Bound (J_trans k φ) (k + 1)
  | .bot, _, _ => trivial
  | .mem _ _, _, ⟨hi, hj⟩ => bound_fMemNe (by omega) (by omega) (by omega)
  | .eq _ _, _, ⟨hi, hj⟩ => bound_fEqE (by omega) (by omega) (by omega)
  | .and a b, k, ⟨ha, hb⟩ => ⟨bound_J_trans a k ha, bound_J_trans b k hb⟩
  | .or a b, k, ⟨ha, hb⟩ => ⟨bound_J_trans a k ha, bound_J_trans b k hb⟩
  | .imp a b, k, ⟨ha, hb⟩ => ⟨bound_J_trans a k ha, bound_J_trans b k hb⟩
  | .all a, k, ha => ⟨bound_fDomE (by omega) (by omega), bound_J_trans a (k + 1) ha⟩
  | .ex a, k, ha => ⟨bound_fDomE (by omega) (by omega), bound_J_trans a (k + 1) ha⟩

private theorem closed_kappa {φ : Formula} (hCl : Closed φ) : Closed (kappa φ) :=
  ⟨bound_fEmpty (by omega), bound_J_trans φ 0 hCl⟩

/-! #### Basic constructions inside any nonempty `GateModel` -/

private theorem exists_empty {M : Type} {R : M → M → Prop} (hNE : Nonempty M) (hGM : GateModel R) :
    ∃ e : M, EmptyR R e := by
  obtain ⟨m0⟩ := hNE
  obtain ⟨C, _, h2⟩ := pointed_hull hGM 0 .bot trivial (fun _ => m0) m0 m0
  refine ⟨C, fun z hz => ?_⟩
  obtain ⟨⟨_, hp⟩, _⟩ := h2 z hz
  exact hp

private theorem exists_sing {M : Type} {R : M → M → Prop} (hGM : GateModel R) (x : M) :
    ∃ s : M, SingR R x s := by
  have hbd : Bound (.eq 0 2) 3 := ⟨by omega, by omega⟩
  obtain ⟨C, h1, h2⟩ := pointed_hull hGM 1 (.eq 0 2) hbd (fun _ => x) x x
  have hxC : R x C := h1 rfl
  refine ⟨C, fun y => ⟨fun hy => ?_, fun hy => hy ▸ hxC⟩⟩
  obtain ⟨⟨_, hp⟩, _⟩ := h2 y hy
  exact hp

private theorem exists_pairR {M : Type} {R : M → M → Prop} (hGM : GateModel R)
    {e : M} (he : EmptyR R e) (a b : M) :
    ∃ p : M, ∀ z, R z p ↔ z = a ∨ z = b := by
  obtain ⟨sa, hsa⟩ := exists_sing hGM a
  have hne : sa ≠ e := fun h => he a ((hsa a).mpr rfl |> fun ha => h ▸ ha)
  let θ : Formula := .or (.and (.eq 0 2) (.eq 1 4)) (.and (.eq 0 3) (.eq 1 5))
  have hbd : Bound θ 6 := ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩⟩
  let s : Nat → M := fun i => match i with | 0 => a | 1 => b | 2 => sa | _ => e
  obtain ⟨C, h1, h2⟩ := pointed_hull hGM 4 θ hbd s sa a
  have haC : R a C := h1 (Or.inl ⟨rfl, rfl⟩)
  have hbC : R b C := by
    obtain ⟨_, hstep⟩ := h2 a haC
    have hsub : ∀ t, R t e → R t a := fun t ht => False.elim (he t ht)
    have hex : ∃ r, eval R θ (pushValue (pushValue s e) r) := ⟨b, Or.inr ⟨rfl, rfl⟩⟩
    obtain ⟨q, hq1, hq2⟩ := hstep e hsub hex
    rcases hq1 with ⟨_, hEq⟩ | ⟨hqb, _⟩
    · exact False.elim (hne hEq.symm)
    · change q = b at hqb; exact hqb ▸ hq2
  refine ⟨C, fun z => ⟨fun hz => ?_, fun h => h.elim (fun h => h ▸ haC) (fun h => h ▸ hbC)⟩⟩
  obtain ⟨⟨_, hp⟩, _⟩ := h2 z hz
  rcases hp with ⟨hza, _⟩ | ⟨hzb, _⟩
  · exact Or.inl hza
  · exact Or.inr hzb

private theorem exists_tag {M : Type} {R : M → M → Prop} (hGM : GateModel R)
    {e : M} (he : EmptyR R e) (x : M) :
    ∃ t : M, TagR R e x t := by
  obtain ⟨s, hs⟩ := exists_sing hGM x
  obtain ⟨t, ht⟩ := exists_pairR hGM he e s
  exact ⟨t, s, hs, ht⟩

private theorem tag_inj {M : Type} {R : M → M → Prop} {e : M} (he : EmptyR R e)
    {x y t : M} (hx : TagR R e x t) (hy : TagR R e y t) : x = y := by
  obtain ⟨sx, hsx, htx⟩ := hx
  obtain ⟨sy, hsy, hty⟩ := hy
  have hsx_in : R sx t := (htx sx).mpr (Or.inr rfl)
  rcases (hty sx).mp hsx_in with hse | hss
  · exact False.elim (he x (hse ▸ (hsx x).mpr rfl))
  · exact (hsy x).mp (hss ▸ (hsx x).mpr rfl)

private theorem not_memE_of_tag {M : Type} {R : M → M → Prop} {e : M} (he : EmptyR R e)
    {x0 A : M} (hA : TagR R e x0 A) : ∀ x, ¬ MemER R e x A := by
  rintro x ⟨t, ⟨sx, hsx, htx⟩, htA⟩
  obtain ⟨s0, hs0, ht0⟩ := hA
  rcases (ht0 t).mp htA with hte | hts
  · exact he e (hte ▸ (htx e).mpr (Or.inl rfl))
  · have he0 : e = x0 := (hs0 e).mp (hts ▸ (htx e).mpr (Or.inl rfl))
    have hsx0 : sx = x0 := (hs0 sx).mp (hts ▸ (htx sx).mpr (Or.inr rfl))
    exact he x ((hsx0.trans he0.symm) ▸ (hsx x).mpr rfl)

private theorem exists_nonSing {M : Type} {R : M → M → Prop} (hGM : GateModel R)
    {e : M} (he : EmptyR R e) : ∃ ed : M, ∀ t, ¬ SingR R t ed := by
  obtain ⟨s0, hs0⟩ := exists_sing hGM e
  obtain ⟨ed, hed⟩ := exists_pairR hGM he e s0
  refine ⟨ed, fun t ht => ?_⟩
  have he_t : e = t := (ht e).mp ((hed e).mpr (Or.inl rfl))
  have hs0_t : s0 = t := (ht s0).mp ((hed s0).mpr (Or.inr rfl))
  exact he e ((hs0_t.trans he_t.symm) ▸ (hs0 e).mpr rfl)

private theorem exists_pairE {M : Type} {R : M → M → Prop} (hGM : GateModel R)
    {e : M} (he : EmptyR R e) (a b : M) : ∃ p : M, PairER R e a b p := by
  obtain ⟨ta, hta⟩ := exists_tag hGM he a
  obtain ⟨tb, htb⟩ := exists_tag hGM he b
  obtain ⟨p, hp⟩ := exists_pairR hGM he ta tb
  refine ⟨p, fun y => ⟨?_, ?_⟩⟩
  · rintro ⟨t, hty, htp⟩
    rcases (hp t).mp htp with rfl | rfl
    · exact Or.inl (tag_inj he hty hta)
    · exact Or.inr (tag_inj he hty htb)
  · rintro (rfl | rfl)
    · exact ⟨ta, hta, (hp ta).mpr (Or.inl rfl)⟩
    · exact ⟨tb, htb, (hp tb).mpr (Or.inr rfl)⟩

private theorem exists_opE {M : Type} {R : M → M → Prop} (hGM : GateModel R)
    {e : M} (he : EmptyR R e) (a b : M) : ∃ p : M, OPER R e a b p := by
  obtain ⟨aa, haa⟩ := exists_pairE hGM he a a
  obtain ⟨ab, hab⟩ := exists_pairE hGM he a b
  obtain ⟨p, hp⟩ := exists_pairE hGM he aa ab
  exact ⟨p, aa, ab, haa, hab, hp⟩

private theorem opE_inj {M : Type} {R : M → M → Prop} {e a b a' b' p : M}
    (h1 : OPER R e a b p) (h2 : OPER R e a' b' p) : a = a' ∧ b = b' := by
  obtain ⟨aa, ab, haa, hab, hp⟩ := h1
  obtain ⟨aa', ab', haa', hab', hp'⟩ := h2
  have haa_in : aa = aa' ∨ aa = ab' := (hp' aa).mp ((hp aa).mpr (Or.inl rfl))
  have ha' : a' = a := by
    rcases haa_in with rfl | rfl
    · have : a' = a ∨ a' = a := (haa a').mp ((haa' a').mpr (Or.inl rfl))
      exact this.elim id id
    · have : a' = a ∨ a' = a := (haa a').mp ((hab' a').mpr (Or.inl rfl))
      exact this.elim id id
  subst ha'
  refine ⟨rfl, ?_⟩
  by_cases hEq : a' = b
  · subst hEq
    have hab'_in : ab' = aa ∨ ab' = ab := (hp ab').mp ((hp' ab').mpr (Or.inr rfl))
    rcases hab'_in with rfl | rfl
    · have h := (haa b').mp ((hab' b').mpr (Or.inr rfl))
      exact h.elim Eq.symm Eq.symm
    · have h := (hab b').mp ((hab' b').mpr (Or.inr rfl))
      exact h.elim Eq.symm Eq.symm
  · have hab_in : ab = aa' ∨ ab = ab' := (hp' ab).mp ((hp ab).mpr (Or.inr rfl))
    rcases hab_in with rfl | rfl
    · have h := (haa' b).mp ((hab b).mpr (Or.inr rfl))
      exact False.elim (hEq (h.elim Eq.symm Eq.symm))
    · have h := (hab' b).mp ((hab b).mpr (Or.inr rfl))
      exact h.elim (fun h => False.elim (hEq h.symm)) id

/-! #### Tagged Collection, Separation, Union, Cartesian Product, Power, and Infinity -/

private def collRen : Nat → Nat
  | 0 => 0
  | 1 => 1
  | k + 2 => k + 8

private theorem tagged_collection {M : Type} {R : M → M → Prop} (hGM : GateModel R)
    {e : M} (he : EmptyR R e) (A : M) (n : Nat) (φ : Formula) (hbd : Bound φ (n + 2))
    (params : Nat → M) :
    ∃ B : M,
      (∀ y, MemER R e y B → ∃ x, MemER R e x A ∧ eval R φ (pushValue (pushValue params x) y)) ∧
      (∀ x, MemER R e x A → (∃ y, eval R φ (pushValue (pushValue params x) y)) →
        ∃ y, eval R φ (pushValue (pushValue params x) y) ∧ MemER R e y B) := by
  by_cases hTag : ∃ x0, TagR R e x0 A
  · obtain ⟨x0, hx0⟩ := hTag
    refine ⟨e, fun y hy => ?_, fun x hx => False.elim (not_memE_of_tag he hx0 x hx)⟩
    rcases hy with ⟨t, _, hte⟩; exact False.elim (he t hte)
  · obtain ⟨ed, hed⟩ := exists_nonSing hGM he
    let θ : Formula :=
      .or (.and (.eq 0 3) (.eq 1 4))
        (.ex (.ex (.ex
          (.and (fSing 2 4)
          (.and (fTag 5 1 2)
          (.and (.mem 2 6)
          (.and (rename collRen φ) (fTag 5 0 3))))))))
    have hbdθ : Bound θ ((n + 3) + 2) := by
      refine ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, ?_⟩
      refine ⟨bound_fSing (by omega) (by omega),
        ⟨bound_fTag (by omega) (by omega) (by omega),
        ⟨⟨by omega, by omega⟩,
        ⟨bound_rename φ (n + 2) (((n + 3) + 2) + 1 + 1 + 1) collRen hbd (fun i hi => by
            cases i with
            | zero => simp [collRen]
            | succ i => cases i with | zero => simp [collRen] | succ k => simp [collRen]; omega),
          bound_fTag (by omega) (by omega) (by omega)⟩⟩⟩⟩
    let s : Nat → M := fun i => match i with
      | 0 => e | 1 => A | 2 => ed | k + 3 => params k
    have eval_coll : ∀ z w, eval R θ (pushValue (pushValue s w) z) ↔
        (z = A ∧ w = ed) ∨
        (∃ t x y, SingR R t w ∧ TagR R e x t ∧ R t A ∧
          eval R φ (pushValue (pushValue params x) y) ∧ TagR R e y z) := by
      intro z w
      simp only [θ, eval, eval_fSing, eval_fTag, eval_rename]
      constructor
      · rintro (h | ⟨t, x, y, hs, ht, hm, hφ, htz⟩)
        · exact Or.inl h
        · right
          refine ⟨t, x, y, hs, ht, hm, ?_, htz⟩
          have hfn : (fun i => pushValue (pushValue (pushValue (pushValue (pushValue s w) z) t) x) y (collRen i)) =
              pushValue (pushValue params x) y := by
            funext i
            cases i with
            | zero => rfl
            | succ i => cases i <;> rfl
          rwa [hfn] at hφ
      · rintro (h | ⟨t, x, y, hs, ht, hm, hφ, htz⟩)
        · exact Or.inl h
        · right
          refine ⟨t, x, y, hs, ht, hm, ?_, htz⟩
          have hfn : (fun i => pushValue (pushValue (pushValue (pushValue (pushValue s w) z) t) x) y (collRen i)) =
              pushValue (pushValue params x) y := by
            funext i
            cases i with
            | zero => rfl
            | succ i => cases i <;> rfl
          rwa [hfn]
    obtain ⟨H, h1, h2⟩ := pointed_hull hGM (n + 3) θ hbdθ s ed A
    have hAH : R A H := h1 ((eval_coll A ed).mpr (Or.inl ⟨rfl, rfl⟩))
    refine ⟨H, ?_, ?_⟩
    · rintro y ⟨z, hzy, hzH⟩
      obtain ⟨⟨w, hw⟩, _⟩ := h2 z hzH
      rcases (eval_coll z w).mp hw with ⟨rfl, _⟩ | ⟨t, x, y', _, hxt, htA, hφ, hty'⟩
      · exact False.elim (hTag ⟨y, hzy⟩)
      · have hyEq : y = y' := tag_inj he hzy hty'
        exact ⟨x, ⟨t, hxt, htA⟩, hyEq ▸ hφ⟩
    · rintro x ⟨t, hxt, htA⟩ ⟨y, hφ⟩
      obtain ⟨_, hstep⟩ := h2 A hAH
      obtain ⟨st, hst⟩ := exists_sing hGM t
      have hsub : ∀ u, R u st → R u A := fun u hu => ((hst u).mp hu) ▸ htA
      obtain ⟨tz, htz⟩ := exists_tag hGM he y
      have hex : ∃ r, eval R θ (pushValue (pushValue s st) r) :=
        ⟨tz, (eval_coll tz st).mpr (Or.inr ⟨t, x, y, hst, hxt, htA, hφ, htz⟩)⟩
      obtain ⟨q, hq1, hq2⟩ := hstep st hsub hex
      rcases (eval_coll q st).mp hq1 with ⟨_, hsted⟩ | ⟨t', x', y', hst', hxt', _, hφ', hty'⟩
      · exact False.elim (hed t (hsted ▸ hst))
      · have htt' : t = t' := (hst' t).mp ((hst t).mpr rfl)
        have hxx' : x = x' := tag_inj he hxt (htt' ▸ hxt')
        exact ⟨y', hxx' ▸ hφ', ⟨q, hty', hq2⟩⟩

private def sepWrapRen : Nat → Nat
  | 0 => 1
  | k + 1 => k + 2

private theorem tagged_separation {M : Type} {R : M → M → Prop} (hGM : GateModel R)
    {e : M} (he : EmptyR R e) (A : M) (n : Nat) (ψ : Formula) (hbd : Bound ψ (n + 1))
    (params : Nat → M) :
    ∃ B : M, ∀ y, MemER R e y B ↔ MemER R e y A ∧ eval R ψ (pushValue params y) := by
  let φ : Formula := .and (.eq 0 1) (rename sepWrapRen ψ)
  have hbdφ : Bound φ (n + 2) :=
    ⟨⟨by omega, by omega⟩, bound_rename ψ (n + 1) (n + 2) sepWrapRen hbd (fun i hi => by
      cases i <;> simp [sepWrapRen] <;> omega)⟩
  obtain ⟨B, hB1, hB2⟩ := tagged_collection hGM he A n φ hbdφ params
  have eval_φ : ∀ x y, eval R φ (pushValue (pushValue params x) y) ↔ y = x ∧ eval R ψ (pushValue params x) := by
    intro x y
    simp only [φ, eval, eval_rename]
    have hfn : (fun i => pushValue (pushValue params x) y (sepWrapRen i)) = pushValue params x := by
      funext i; cases i <;> rfl
    rw [hfn]; rfl
  refine ⟨B, fun y => ⟨fun hy => ?_, fun ⟨hyA, hyψ⟩ => ?_⟩⟩
  · obtain ⟨x, hxA, hφ⟩ := hB1 y hy
    obtain ⟨rfl, hψ⟩ := (eval_φ x y).mp hφ
    exact ⟨hxA, hψ⟩
  · obtain ⟨y', hφ, hy'B⟩ := hB2 y hyA ⟨y, (eval_φ y y).mpr ⟨rfl, hyψ⟩⟩
    obtain ⟨rfl, _⟩ := (eval_φ y y').mp hφ
    exact hy'B

private theorem tagged_union {M : Type} {R : M → M → Prop} (hGM : GateModel R)
    {e : M} (he : EmptyR R e) (A : M) :
    ∃ U : M, ∀ y, MemER R e y U ↔ ∃ x, MemER R e x A ∧ MemER R e y x := by
  obtain ⟨ed, hed⟩ := exists_nonSing hGM he
  -- Step 1: H1 contains A and all x ∈_e A as R-elements
  let θ1 : Formula := .or (.and (.eq 0 3) (.eq 1 4)) (.ex (.and (fSing 0 2) (.and (.mem 0 4) (fTag 3 1 0))))
  have hbd1 : Bound θ1 5 :=
    ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩,
     ⟨bound_fSing (by omega) (by omega), ⟨⟨by omega, by omega⟩, bound_fTag (by omega) (by omega) (by omega)⟩⟩⟩
  let s1 : Nat → M := fun i => match i with | 0 => e | 1 => A | _ => ed
  obtain ⟨H1, h1a, h1b⟩ := pointed_hull hGM 3 θ1 hbd1 s1 ed A
  have hAH1 : R A H1 := h1a (Or.inl ⟨rfl, rfl⟩)
  have hMemH1 : ∀ x, MemER R e x A → R x H1 := by
    rintro x ⟨t, hxt, htA⟩
    obtain ⟨_, hstep⟩ := h1b A hAH1
    obtain ⟨st, hst⟩ := exists_sing hGM t
    have hsub : ∀ u, R u st → R u A := fun u hu => ((hst u).mp hu) ▸ htA
    have hex : ∃ r, eval R θ1 (pushValue (pushValue s1 st) r) := by
      refine ⟨x, Or.inr ⟨t, ?_⟩⟩
      simp only [eval, eval_fSing, eval_fTag, pushValue, s1]
      exact ⟨hst, htA, hxt⟩
    obtain ⟨q, hq1, hq2⟩ := hstep st hsub hex
    rcases hq1 with ⟨_, hsted⟩ | ⟨t', hst', _, hqt'⟩
    · change st = ed at hsted; exact False.elim (hed t (hsted ▸ hst))
    · simp only [eval_fSing, eval_fTag, pushValue, s1] at hst' hqt'
      have htt' : t = t' := (hst' t).mp ((hst t).mpr rfl)
      have hxq : x = q := tag_inj he hxt (htt' ▸ hqt')
      exact hxq ▸ hq2
  -- Step 2: H2 contains H1, all non-tag x ∈_e A, and all tags t_y ∈_R x for x ∈_e A
  let θ2 : Formula :=
    .or (.and (.eq 0 5) (.eq 1 4))
    (.or (.and (fSing 0 1) (.and (.mem 0 5) (.and (fMemE 2 0 3) (.all (fNot (fTag 3 0 1))))))
         (.and (fSing 0 1) (.and (.ex (fTag 3 0 1)) (.ex (.and (fMemE 3 0 4) (.mem 1 0))))))
  have hbd2 : Bound θ2 6 :=
    ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩,
     ⟨⟨bound_fSing (by omega) (by omega),
       ⟨⟨by omega, by omega⟩,
        ⟨bound_fMemE (by omega) (by omega) (by omega),
         ⟨bound_fTag (by omega) (by omega) (by omega), trivial⟩⟩⟩⟩,
      ⟨bound_fSing (by omega) (by omega),
       ⟨bound_fTag (by omega) (by omega) (by omega),
        ⟨bound_fMemE (by omega) (by omega) (by omega), ⟨by omega, by omega⟩⟩⟩⟩⟩⟩
  let s2 : Nat → M := fun i => match i with | 0 => e | 1 => A | 2 => ed | _ => H1
  obtain ⟨H2, h2a, h2b⟩ := pointed_hull hGM 4 θ2 hbd2 s2 ed H1
  have hH1H2 : R H1 H2 := h2a (Or.inl ⟨rfl, rfl⟩)
  have hSuper : ∀ y, (∃ x, MemER R e x A ∧ MemER R e y x) → MemER R e y H2 := by
    rintro y ⟨x, hxA, ⟨ty, hty, htyx⟩⟩
    have hxNotTag : ∀ u, ¬ TagR R e u x := fun u hu => not_memE_of_tag he hu y ⟨ty, hty, htyx⟩
    have hxH2 : R x H2 := by
      obtain ⟨_, hstep⟩ := h2b H1 hH1H2
      obtain ⟨sx, hsx⟩ := exists_sing hGM x
      have hsub : ∀ u, R u sx → R u H1 := fun u hu => ((hsx u).mp hu) ▸ hMemH1 x hxA
      have hex : ∃ r, eval R θ2 (pushValue (pushValue s2 sx) r) := by
        refine ⟨x, Or.inr (Or.inl ?_)⟩
        simp only [eval, eval_fSing, eval_fMemE, eval_fNot, eval_fTag, pushValue, s2]
        exact ⟨hsx, hMemH1 x hxA, hxA, hxNotTag⟩
      obtain ⟨q, hq1, hq2⟩ := hstep sx hsub hex
      rcases hq1 with ⟨_, hsxed⟩ | (⟨hqsx, _⟩ | ⟨hqsx, ⟨u, hqu⟩, _⟩)
      · change sx = ed at hsxed; exact False.elim (hed x (hsxed ▸ hsx))
      · simp only [eval_fSing, pushValue] at hqsx
        have : x = q := (hqsx x).mp ((hsx x).mpr rfl)
        exact this ▸ hq2
      · simp only [eval_fSing, eval_fTag, pushValue, s2] at hqsx hqu
        have : x = q := (hqsx x).mp ((hsx x).mpr rfl)
        exact False.elim (hxNotTag u (this ▸ hqu))
    have htyH2 : R ty H2 := by
      obtain ⟨_, hstep⟩ := h2b x hxH2
      obtain ⟨sty, hsty⟩ := exists_sing hGM ty
      have hsub : ∀ u, R u sty → R u x := fun u hu => ((hsty u).mp hu) ▸ htyx
      have hex : ∃ r, eval R θ2 (pushValue (pushValue s2 sty) r) := by
        refine ⟨ty, Or.inr (Or.inr ?_)⟩
        simp only [eval, eval_fSing, eval_fTag, eval_fMemE, pushValue, s2]
        exact ⟨hsty, ⟨y, hty⟩, ⟨x, hxA, htyx⟩⟩
      obtain ⟨q, hq1, hq2⟩ := hstep sty hsub hex
      rcases hq1 with ⟨_, hstyed⟩ | (⟨hqsty, _, _, hqNotTag⟩ | ⟨hqsty, _⟩)
      · change sty = ed at hstyed; exact False.elim (hed ty (hstyed ▸ hsty))
      · simp only [eval, eval_fSing, eval_fNot, eval_fTag, pushValue, s2] at hqsty hqNotTag
        have : ty = q := (hqsty ty).mp ((hsty ty).mpr rfl)
        exact False.elim (hqNotTag y (this ▸ hty))
      · simp only [eval_fSing, pushValue] at hqsty
        have : ty = q := (hqsty ty).mp ((hsty ty).mpr rfl)
        exact this ▸ hq2
    exact ⟨ty, hty, htyH2⟩
  -- Step 3: Clean up H2 via Tagged Separation
  let ψ : Formula := .ex (.and (fMemE 2 0 3) (fMemE 2 1 0))
  have hbdψ : Bound ψ 3 := ⟨bound_fMemE (by omega) (by omega) (by omega), bound_fMemE (by omega) (by omega) (by omega)⟩
  let ps : Nat → M := fun i => match i with | 0 => e | _ => A
  obtain ⟨U, hU⟩ := tagged_separation hGM he H2 2 ψ hbdψ ps
  refine ⟨U, fun y => ?_⟩
  rw [hU y]
  simp only [ψ, eval, eval_fMemE, pushValue, ps]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hSuper y h, h⟩⟩

private theorem exists_binUnionE {M : Type} {R : M → M → Prop} (hGM : GateModel R)
    {e : M} (he : EmptyR R e) (A B : M) :
    ∃ U : M, ∀ y, MemER R e y U ↔ MemER R e y A ∨ MemER R e y B := by
  obtain ⟨P, hP⟩ := exists_pairE hGM he A B
  obtain ⟨U, hU⟩ := tagged_union hGM he P
  refine ⟨U, fun y => ?_⟩
  rw [hU y]
  constructor
  · rintro ⟨x, hxP, hyx⟩
    rcases (hP x).mp hxP with rfl | rfl
    · exact Or.inl hyx
    · exact Or.inr hyx
  · rintro (hyA | hyB)
    · exact ⟨A, (hP A).mpr (Or.inl rfl), hyA⟩
    · exact ⟨B, (hP B).mpr (Or.inr rfl), hyB⟩

private theorem exists_succE {M : Type} {R : M → M → Prop} (hGM : GateModel R)
    {e : M} (he : EmptyR R e) (a : M) : ∃ b : M, SuccER R e a b := by
  obtain ⟨sa, hsa⟩ := exists_pairE hGM he a a
  obtain ⟨b, hb⟩ := exists_binUnionE hGM he a sa
  refine ⟨b, fun y => ?_⟩
  rw [hb y, hsa y]
  exact ⟨fun h => h.elim Or.inl (fun h' => Or.inr (h'.elim id id)),
         fun h => h.elim Or.inl (fun h' => Or.inr (Or.inl h'))⟩

private theorem exists_cartProdE {M : Type} {R : M → M → Prop} (hGM : GateModel R)
    {e : M} (he : EmptyR R e) (X Y : M) :
    ∃ P : M,
      (∀ p, MemER R e p P → ∃ x y, MemER R e x X ∧ MemER R e y Y ∧ OPER R e x y p) ∧
      (∀ x y, MemER R e x X → MemER R e y Y → InRelER R e P x y) := by
  -- 0 = S, 1 = x, 2 = e, 3 = Y
  let ψS : Formula :=
    .and
      (.all (.imp (fMemE 3 0 1) (.ex (.and (fMemE 4 0 5) (fOPE 4 3 0 1)))))
      (.all (.imp (fMemE 3 0 4) (fInRelE 3 1 2 0)))
  have hbdS : Bound ψS 4 :=
    ⟨⟨bound_fMemE (by omega) (by omega) (by omega),
      ⟨bound_fMemE (by omega) (by omega) (by omega), bound_fOPE (by omega) (by omega) (by omega) (by omega)⟩⟩,
     ⟨bound_fMemE (by omega) (by omega) (by omega),
      bound_fInRelE (by omega) (by omega) (by omega) (by omega)⟩⟩
  let ps : Nat → M := fun i => match i with | 0 => e | _ => Y
  have hRow : ∀ x, ∃ S, eval R ψS (pushValue (pushValue ps x) S) := by
    intro x
    let φp : Formula := fOPE 2 3 1 0
    have hbdp : Bound φp 4 := bound_fOPE (by omega) (by omega) (by omega) (by omega)
    let psp : Nat → M := fun i => match i with | 0 => e | _ => x
    obtain ⟨S, hS1, hS2⟩ := tagged_collection hGM he Y 2 φp hbdp psp
    refine ⟨S, ?_, ?_⟩
    · intro p hp
      simp only [eval_fMemE, pushValue, ps] at hp
      obtain ⟨y, hyY, hop⟩ := hS1 p hp
      simp only [φp, eval_fOPE, pushValue, psp] at hop
      refine ⟨y, ?_⟩
      simp only [eval, eval_fMemE, eval_fOPE, pushValue, ps]
      exact ⟨hyY, hop⟩
    · intro y hyY
      simp only [eval_fMemE, pushValue, ps] at hyY
      obtain ⟨p0, hp0⟩ := exists_opE hGM he x y
      obtain ⟨p, hop, hpS⟩ := hS2 y hyY ⟨p0, by simp [φp, eval_fOPE, pushValue, psp, hp0]⟩
      simp only [φp, eval_fOPE, pushValue, psp] at hop
      simp only [eval_fInRelE, pushValue, ps]
      exact ⟨p, hop, hpS⟩
  obtain ⟨C, hC1, hC2⟩ := tagged_collection hGM he X 2 ψS hbdS ps
  obtain ⟨P, hP⟩ := tagged_union hGM he C
  refine ⟨P, ?_, ?_⟩
  · intro p hp
    obtain ⟨S, hSC, hpS⟩ := (hP p).mp hp
    obtain ⟨x, hxX, hψ1, _⟩ := hC1 S hSC
    obtain ⟨y, hyY, hop⟩ := hψ1 p (by simpa [eval_fMemE, pushValue, ps] using hpS)
    simp only [eval_fMemE, eval_fOPE, pushValue, ps] at hyY hop
    exact ⟨x, y, hxX, hyY, hop⟩
  · intro x y hxX hyY
    obtain ⟨S, ⟨_, hψ2⟩, hSC⟩ := hC2 x hxX (hRow x)
    have hIn : InRelER R e S x y := by
      simpa [eval_fMemE, eval_fInRelE, pushValue, ps] using hψ2 y (by simpa [eval_fMemE, pushValue, ps] using hyY)
    obtain ⟨p, hop, hpS⟩ := hIn
    exact ⟨p, hop, (hP p).mpr ⟨S, hSC, hpS⟩⟩

/-! #### Properties of `DomER` and `EqER` -/

private theorem domE_down {M : Type} {R : M → M → Prop} {e x y : M}
    (hx : DomER R e x) (hyx : MemER R e y x) : DomER R e y := by
  obtain ⟨T, hTr, hxT, hWF⟩ := hx
  exact ⟨T, hTr, hTr x y hxT hyx, hWF⟩

private theorem domE_empty {M : Type} {R : M → M → Prop} (hGM : GateModel R)
    {e : M} (he : EmptyR R e) : DomER R e e := by
  obtain ⟨T, hT⟩ := exists_pairE hGM he e e
  refine ⟨T, ?_, (hT e).mpr (Or.inl rfl), ?_⟩
  · intro x y hxT hyx
    have hxe : x = e := ((hT x).mp hxT).elim id id
    subst hxe
    rcases hyx with ⟨t, _, hte⟩; exact False.elim (he t hte)
  · rintro Y ⟨z, hzY, hzT⟩
    have hze : z = e := ((hT z).mp hzT).elim id id
    subst hze
    refine ⟨z, hzY, hzT, fun w hwe => ?_⟩
    rcases hwe with ⟨t, _, hte⟩; exact False.elim (he t hte)

private theorem domE_intro {M : Type} {R : M → M → Prop} (hGM : GateModel R)
    {e x : M} (he : EmptyR R e) (hAll : ∀ y, MemER R e y x → DomER R e y) : DomER R e x := by
  -- Collect transitive well-founded sets T_y with y ∈_e T_y for each y ∈_e x
  -- 0 = T, 1 = y, 2 = e
  let φ : Formula :=
    .and (fIsTransE 2 0) (.and (fMemE 2 1 0)
      (.all (.imp (.ex (.and (fMemE 4 0 1) (fMemE 4 0 2)))
        (.ex (.and (fMemE 4 0 1) (.and (fMemE 4 0 2)
          (.all (.imp (fMemE 5 0 1) (fNot (fMemE 5 0 2))))))))))
  have hbdφ : Bound φ 3 :=
    ⟨bound_fIsTransE (by omega) (by omega),
     ⟨bound_fMemE (by omega) (by omega) (by omega),
      ⟨⟨bound_fMemE (by omega) (by omega) (by omega), bound_fMemE (by omega) (by omega) (by omega)⟩,
       ⟨bound_fMemE (by omega) (by omega) (by omega),
        ⟨bound_fMemE (by omega) (by omega) (by omega),
         ⟨bound_fMemE (by omega) (by omega) (by omega), ⟨bound_fMemE (by omega) (by omega) (by omega), trivial⟩⟩⟩⟩⟩⟩⟩
  have eval_φ : ∀ y T, eval R φ (pushValue (pushValue (fun _ => e) y) T) ↔
      IsTransER R e T ∧ MemER R e y T ∧ WellFoundedER R e T := by
    intro y T
    simp [φ, eval, eval_fIsTransE, eval_fMemE, eval_fNot, WellFoundedER, pushValue]
  obtain ⟨C, hC1, hC2⟩ := tagged_collection hGM he x 1 φ hbdφ (fun _ => e)
  obtain ⟨U, hU⟩ := tagged_union hGM he C
  obtain ⟨sx, hsx⟩ := exists_pairE hGM he x x
  obtain ⟨T, hT⟩ := exists_binUnionE hGM he U sx
  have hMemT : ∀ z, MemER R e z T ↔ MemER R e z U ∨ z = x := by
    intro z; rw [hT z, hsx z]
    exact ⟨fun h => h.elim Or.inl (fun h' => Or.inr (h'.elim id id)),
           fun h => h.elim Or.inl (fun h' => Or.inr (Or.inl h'))⟩
  have hxSubU : ∀ y, MemER R e y x → MemER R e y U := by
    intro y hyx
    obtain ⟨Ty, hTy⟩ := hAll y hyx
    obtain ⟨Ty', hTy', hTy'C⟩ := hC2 y hyx ⟨Ty, (eval_φ y Ty).mpr hTy⟩
    obtain ⟨_, hyTy', _⟩ := (eval_φ y Ty').mp hTy'
    exact (hU y).mpr ⟨Ty', hTy'C, hyTy'⟩
  refine ⟨T, ?_, (hMemT x).mpr (Or.inr rfl), ?_⟩
  · intro a b haT hba
    rcases (hMemT a).mp haT with haU | rfl
    · obtain ⟨Ty, hTyC, haTy⟩ := (hU a).mp haU
      obtain ⟨y, _, hφy⟩ := hC1 Ty hTyC
      obtain ⟨hTrTy, _, _⟩ := (eval_φ y Ty).mp hφy
      exact (hMemT b).mpr (Or.inl ((hU b).mpr ⟨Ty, hTyC, hTrTy a b haTy hba⟩))
    · exact (hMemT b).mpr (Or.inl (hxSubU b hba))
  · rintro Y ⟨z, hzY, hzT⟩
    by_cases hIntU : ∃ u, MemER R e u Y ∧ MemER R e u U
    · obtain ⟨u, huY, huU⟩ := hIntU
      obtain ⟨Ty, hTyC, huTy⟩ := (hU u).mp huU
      obtain ⟨y, _, hφy⟩ := hC1 Ty hTyC
      obtain ⟨_, _, hWFTy⟩ := (eval_φ y Ty).mp hφy
      obtain ⟨z0, hz0Y, hz0Ty, hmin⟩ := hWFTy Y ⟨u, huY, huTy⟩
      exact ⟨z0, hz0Y, (hMemT z0).mpr (Or.inl ((hU z0).mpr ⟨Ty, hTyC, hz0Ty⟩)), hmin⟩
    · have hzx : z = x := by
        rcases (hMemT z).mp hzT with hzU | rfl
        · exact False.elim (hIntU ⟨z, hzY, hzU⟩)
        · rfl
      subst hzx
      refine ⟨z, hzY, hzT, fun w hwz hwY => hIntU ⟨w, hwY, hxSubU w hwz⟩⟩

private theorem not_memE_self_of_domE {M : Type} {R : M → M → Prop} (hGM : GateModel R)
    {e A : M} (he : EmptyR R e) (hDom : DomER R e A) : ¬ MemER R e A A := by
  intro hAA
  obtain ⟨T, _, hAT, hWF⟩ := hDom
  obtain ⟨sA, hsA⟩ := exists_pairE hGM he A A
  have hAsA : MemER R e A sA := (hsA A).mpr (Or.inl rfl)
  obtain ⟨z, hzsA, _, hmin⟩ := hWF sA ⟨A, hAsA, hAT⟩
  have hzA : z = A := ((hsA z).mp hzsA).elim id id
  subst hzA
  exact hmin z hAA hAsA

private theorem eqE_refl {M : Type} {R : M → M → Prop} (hGM : GateModel R)
    {e a : M} (he : EmptyR R e) (hDom : DomER R e a) : EqER R e a a := by
  obtain ⟨T, hTr, haT, _⟩ := hDom
  let φ : Formula := fOPE 2 1 1 0
  have hbdφ : Bound φ 3 := bound_fOPE (by omega) (by omega) (by omega) (by omega)
  obtain ⟨r, hr1, hr2⟩ := tagged_collection hGM he T 1 φ hbdφ (fun _ => e)
  have hIn : ∀ u v, InRelER R e r u v ↔ u = v ∧ MemER R e u T := by
    intro u v
    constructor
    · rintro ⟨p, hop, hpr⟩
      obtain ⟨x, hxT, hop'⟩ := hr1 p hpr
      simp only [φ, eval_fOPE, pushValue] at hop'
      obtain ⟨rfl, rfl⟩ := opE_inj hop hop'
      exact ⟨rfl, hxT⟩
    · rintro ⟨rfl, huT⟩
      obtain ⟨p0, hp0⟩ := exists_opE hGM he u u
      obtain ⟨p, hop, hpr⟩ := hr2 u huT ⟨p0, by simpa [φ, eval_fOPE, pushValue] using hp0⟩
      simp only [φ, eval_fOPE, pushValue] at hop
      exact ⟨p, hop, hpr⟩
  refine ⟨r, ?_, (hIn a a).mpr ⟨rfl, haT⟩⟩
  intro u v huv
  obtain ⟨rfl, huT⟩ := (hIn u v).mp huv
  exact ⟨fun x hxu => ⟨x, hxu, (hIn x x).mpr ⟨rfl, hTr u x huT hxu⟩⟩,
         fun y hyu => ⟨y, hyu, (hIn y y).mpr ⟨rfl, hTr u y huT hyu⟩⟩⟩

private theorem eqE_sym {M : Type} {R : M → M → Prop} (hGM : GateModel R)
    {e a b : M} (he : EmptyR R e) (hab : EqER R e a b) : EqER R e b a := by
  obtain ⟨r, hBis, hIn⟩ := hab
  -- 0 = p', 1 = p, 2 = e
  let φ : Formula := .ex (.ex (.and (fOPE 4 1 0 3) (fOPE 4 0 1 2)))
  have hbdφ : Bound φ 3 := ⟨bound_fOPE (by omega) (by omega) (by omega) (by omega),
                             bound_fOPE (by omega) (by omega) (by omega) (by omega)⟩
  obtain ⟨r', hr1, hr2⟩ := tagged_collection hGM he r 1 φ hbdφ (fun _ => e)
  have hIn' : ∀ u v, InRelER R e r' u v ↔ InRelER R e r v u := by
    intro u v
    constructor
    · rintro ⟨p', hop', hp'r⟩
      obtain ⟨p, hpr, ⟨x, y, hxy, hyx⟩⟩ := hr1 p' hp'r
      simp only [eval_fOPE, pushValue] at hxy hyx
      obtain ⟨rfl, rfl⟩ := opE_inj hop' hyx
      exact ⟨p, hxy, hpr⟩
    · rintro ⟨p, hop, hpr⟩
      obtain ⟨p0, hp0⟩ := exists_opE hGM he u v
      have hex : ∃ p', eval R φ (pushValue (pushValue (fun _ => e) p) p') := by
        refine ⟨p0, v, u, ?_⟩
        simp only [eval, eval_fOPE, pushValue]
        exact ⟨hop, hp0⟩
      obtain ⟨p', ⟨x, y, hxy, hyx⟩, hp'r⟩ := hr2 p hpr hex
      simp only [eval_fOPE, pushValue] at hxy hyx
      obtain ⟨rfl, rfl⟩ := opE_inj hop hxy
      exact ⟨p', hyx, hp'r⟩
  refine ⟨r', ?_, (hIn' b a).mpr hIn⟩
  intro u v huv
  obtain ⟨hfwd, hbwd⟩ := hBis v u ((hIn' u v).mp huv)
  exact ⟨fun x hxu => by obtain ⟨y, hyv, hxy⟩ := hbwd x hxu; exact ⟨y, hyv, (hIn' x y).mpr hxy⟩,
         fun y hyv => by obtain ⟨x, hxu, hxy⟩ := hfwd y hyv; exact ⟨x, hxu, (hIn' x y).mpr hxy⟩⟩

private theorem eqE_trans {M : Type} {R : M → M → Prop} (hGM : GateModel R)
    {e a b c : M} (he : EmptyR R e) (hab : EqER R e a b) (hbc : EqER R e b c) : EqER R e a c := by
  obtain ⟨r1, hBis1, hIn1⟩ := hab
  obtain ⟨r2, hBis2, hIn2⟩ := hbc
  -- dom(r1) and ran(r2)
  let φDom : Formula := .ex (fOPE 3 1 0 2) -- 0=u, 1=p, 2=e; under ex v=0, u=1, p=2, e=3
  have hbdDom : Bound φDom 3 := bound_fOPE (by omega) (by omega) (by omega) (by omega)
  obtain ⟨D1, hD1a, hD1b⟩ := tagged_collection hGM he r1 1 φDom hbdDom (fun _ => e)
  let φRan : Formula := .ex (fOPE 3 0 1 2) -- 0=w, 1=p, 2=e; under ex v=0, w=1, p=2, e=3
  have hbdRan : Bound φRan 3 := bound_fOPE (by omega) (by omega) (by omega) (by omega)
  obtain ⟨R2, hR2a, hR2b⟩ := tagged_collection hGM he r2 1 φRan hbdRan (fun _ => e)
  obtain ⟨P, hP1, hP2⟩ := exists_cartProdE hGM he D1 R2
  -- Filter P to pairs (u, w) with ∃ v, InRel r1 u v ∧ InRel r2 v w
  -- 0 = p, params: 0=e, 1=r1, 2=r2 -> shifted: 1=e, 2=r1, 3=r2
  let ψC : Formula := .ex (.ex (.ex (.and (fOPE 4 2 0 3) (.and (fInRelE 4 5 2 1) (fInRelE 4 6 1 0)))))
  have hbdC : Bound ψC 4 :=
    ⟨bound_fOPE (by omega) (by omega) (by omega) (by omega),
     ⟨bound_fInRelE (by omega) (by omega) (by omega) (by omega),
      bound_fInRelE (by omega) (by omega) (by omega) (by omega)⟩⟩
  let ps : Nat → M := fun i => match i with | 0 => e | 1 => r1 | _ => r2
  obtain ⟨r12, hr12⟩ := tagged_separation hGM he P 3 ψC hbdC ps
  have hIn12 : ∀ u w, InRelER R e r12 u w ↔ ∃ v, InRelER R e r1 u v ∧ InRelER R e r2 v w := by
    intro u w
    constructor
    · rintro ⟨p, hop, hpr12⟩
      obtain ⟨_, ⟨u', v, w', hop', h1, h2⟩⟩ := (hr12 p).mp hpr12
      simp only [eval_fOPE, eval_fInRelE, pushValue, ps] at hop' h1 h2
      obtain ⟨rfl, rfl⟩ := opE_inj hop hop'
      exact ⟨v, h1, h2⟩
    · rintro ⟨v, ⟨p1, hop1, hp1r1⟩, ⟨p2, hop2, hp2r2⟩⟩
      have huD1 : MemER R e u D1 := by
        obtain ⟨u', hu', hu'D1⟩ := hD1b p1 hp1r1 ⟨u, ⟨v, by simpa [eval_fOPE, pushValue] using hop1⟩⟩
        obtain ⟨v', hop1'⟩ := hu'
        simp only [eval_fOPE, pushValue] at hop1'
        obtain ⟨rfl, _⟩ := opE_inj hop1 hop1'
        exact hu'D1
      have hwR2 : MemER R e w R2 := by
        obtain ⟨w', hw', hw'R2⟩ := hR2b p2 hp2r2 ⟨w, ⟨v, by simpa [eval_fOPE, pushValue] using hop2⟩⟩
        obtain ⟨v', hop2'⟩ := hw'
        simp only [eval_fOPE, pushValue] at hop2'
        obtain ⟨_, rfl⟩ := opE_inj hop2 hop2'
        exact hw'R2
      obtain ⟨p, hop, hpP⟩ := hP2 u w huD1 hwR2
      refine ⟨p, hop, (hr12 p).mpr ⟨hpP, ⟨u, v, w, ?_⟩⟩⟩
      simp only [eval, eval_fOPE, eval_fInRelE, pushValue, ps]
      exact ⟨hop, ⟨p1, hop1, hp1r1⟩, ⟨p2, hop2, hp2r2⟩⟩
  refine ⟨r12, ?_, (hIn12 a c).mpr ⟨b, hIn1, hIn2⟩⟩
  intro u w huw
  obtain ⟨v, h1, h2⟩ := (hIn12 u w).mp huw
  constructor
  · intro x hxu
    obtain ⟨y, hyv, hxy⟩ := (hBis1 u v h1).1 x hxu
    obtain ⟨z, hzw, hyz⟩ := (hBis2 v w h2).1 y hyv
    exact ⟨z, hzw, (hIn12 x z).mpr ⟨y, hxy, hyz⟩⟩
  · intro z hzw
    obtain ⟨y, hyv, hyz⟩ := (hBis2 v w h2).2 z hzw
    obtain ⟨x, hxu, hxy⟩ := (hBis1 u v h1).2 y hyv
    exact ⟨x, hxu, (hIn12 x z).mpr ⟨y, hxy, hyz⟩⟩

private theorem memNe_congr {M : Type} {R : M → M → Prop} (hGM : GateModel R)
    {e a a' b b' : M} (he : EmptyR R e)
    (ha : EqER R e a a') (hb : EqER R e b b') (hm : MemNeR R e a b) : MemNeR R e a' b' := by
  obtain ⟨z, haz, hzb⟩ := hm
  obtain ⟨r, hBis, hIn⟩ := hb
  obtain ⟨z', hz'b', hzz'⟩ := (hBis b b' hIn).1 z hzb
  have hEqzz' : EqER R e z z' := ⟨r, hBis, hzz'⟩
  have h1 : EqER R e a' z := eqE_trans hGM he (eqE_sym hGM he ha) haz
  exact ⟨z', eqE_trans hGM he h1 hEqzz', hz'b'⟩

private theorem eqE_ext {M : Type} {R : M → M → Prop} (hGM : GateModel R)
    {e a b : M} (he : EmptyR R e) (hDa : DomER R e a) (hDb : DomER R e b)
    (hExt : ∀ x, DomER R e x → (MemNeR R e x a ↔ MemNeR R e x b)) : EqER R e a b := by
  obtain ⟨P, hP1, hP2⟩ := exists_cartProdE hGM he a b
  -- For each p ∈_e P representing (x, y) with EqE x y, collect a bisimulation witnessing (x, y)
  -- 0 = r, 1 = p, 2 = e
  let φ : Formula := .ex (.ex (.and (fOPE 4 1 0 3) (.and (fIsBisim 4 2) (fInRelE 4 2 1 0))))
  have hbdφ : Bound φ 3 :=
    ⟨bound_fOPE (by omega) (by omega) (by omega) (by omega),
     ⟨bound_fIsBisim (by omega) (by omega), bound_fInRelE (by omega) (by omega) (by omega) (by omega)⟩⟩
  obtain ⟨C, hC1, hC2⟩ := tagged_collection hGM he P 1 φ hbdφ (fun _ => e)
  obtain ⟨U, hU⟩ := tagged_union hGM he C
  obtain ⟨pab, hpab⟩ := exists_opE hGM he a b
  obtain ⟨sab, hsab⟩ := exists_pairE hGM he pab pab
  obtain ⟨Rtot, hRtot⟩ := exists_binUnionE hGM he U sab
  have hInTot : ∀ u v, InRelER R e Rtot u v ↔ (u = a ∧ v = b) ∨ ∃ r, MemER R e r C ∧ InRelER R e r u v := by
    intro u v
    constructor
    · rintro ⟨p, hop, hpR⟩
      rcases (hRtot p).mp hpR with hpU | hpsab
      · obtain ⟨r, hrC, hpr⟩ := (hU p).mp hpU
        exact Or.inr ⟨r, hrC, ⟨p, hop, hpr⟩⟩
      · have hpeq : p = pab := ((hsab p).mp hpsab).elim id id
        exact Or.inl (opE_inj hop (hpeq ▸ hpab))
    · rintro (⟨rfl, rfl⟩ | ⟨r, hrC, ⟨p, hop, hpr⟩⟩)
      · exact ⟨pab, hpab, (hRtot pab).mpr (Or.inr ((hsab pab).mpr (Or.inl rfl)))⟩
      · exact ⟨p, hop, (hRtot p).mpr (Or.inl ((hU p).mpr ⟨r, hrC, hpr⟩))⟩
  refine ⟨Rtot, ?_, (hInTot a b).mpr (Or.inl ⟨rfl, rfl⟩)⟩
  intro u v huv
  rcases (hInTot u v).mp huv with ⟨rfl, rfl⟩ | ⟨r, hrC, huvr⟩
  · constructor
    · intro x hxa
      have hDx : DomER R e x := domE_down hDa hxa
      have hxNa : MemNeR R e x u := ⟨x, eqE_refl hGM he hDx, hxa⟩
      obtain ⟨y, hxy, hyb⟩ := (hExt x hDx).mp hxNa
      obtain ⟨r0, hBis0, hIn0⟩ := hxy
      obtain ⟨p, hop, hpP⟩ := hP2 x y hxa hyb
      have hex : ∃ r', eval R φ (pushValue (pushValue (fun _ => e) p) r') := by
        refine ⟨r0, x, y, ?_⟩
        simp only [eval, eval_fOPE, eval_fIsBisim, eval_fInRelE, pushValue]
        exact ⟨hop, hBis0, hIn0⟩
      obtain ⟨r', ⟨x', y', hop', _, hIn'⟩, hr'C⟩ := hC2 p hpP hex
      simp only [eval_fOPE, eval_fInRelE, pushValue] at hop' hIn'
      obtain ⟨rfl, rfl⟩ := opE_inj hop hop'
      exact ⟨y, hyb, (hInTot x y).mpr (Or.inr ⟨r', hr'C, hIn'⟩)⟩
    · intro y hyb
      have hDy : DomER R e y := domE_down hDb hyb
      have hyNb : MemNeR R e y v := ⟨y, eqE_refl hGM he hDy, hyb⟩
      obtain ⟨x, hyx, hxa⟩ := (hExt y hDy).mpr hyNb
      have hxy : EqER R e x y := eqE_sym hGM he hyx
      obtain ⟨r0, hBis0, hIn0⟩ := hxy
      obtain ⟨p, hop, hpP⟩ := hP2 x y hxa hyb
      have hex : ∃ r', eval R φ (pushValue (pushValue (fun _ => e) p) r') := by
        refine ⟨r0, x, y, ?_⟩
        simp only [eval, eval_fOPE, eval_fIsBisim, eval_fInRelE, pushValue]
        exact ⟨hop, hBis0, hIn0⟩
      obtain ⟨r', ⟨x', y', hop', _, hIn'⟩, hr'C⟩ := hC2 p hpP hex
      simp only [eval_fOPE, eval_fInRelE, pushValue] at hop' hIn'
      obtain ⟨rfl, rfl⟩ := opE_inj hop hop'
      exact ⟨x, hxa, (hInTot x y).mpr (Or.inr ⟨r', hr'C, hIn'⟩)⟩
  · obtain ⟨_, _, ⟨_, _, _, hBisr, _⟩⟩ := hC1 r hrC
    simp only [eval_fIsBisim, pushValue] at hBisr
    obtain ⟨hfwd, hbwd⟩ := hBisr u v huvr
    exact ⟨fun x hxu => by obtain ⟨y, hyv, hxy⟩ := hfwd x hxu; exact ⟨y, hyv, (hInTot x y).mpr (Or.inr ⟨r, hrC, hxy⟩)⟩,
           fun y hyv => by obtain ⟨x, hxu, hxy⟩ := hbwd y hyv; exact ⟨x, hxu, (hInTot x y).mpr (Or.inr ⟨r, hrC, hxy⟩)⟩⟩

private theorem eqE_of_same_memE {M : Type} {R : M → M → Prop} (hGM : GateModel R)
    {e a b : M} (he : EmptyR R e) (hDa : DomER R e a)
    (hSame : ∀ y, MemER R e y a ↔ MemER R e y b) : EqER R e a b := by
  have hDb : DomER R e b := domE_intro hGM he (fun y hy => domE_down hDa ((hSame y).mpr hy))
  apply eqE_ext hGM he hDa hDb
  intro x _
  constructor
  · rintro ⟨z, hxz, hza⟩; exact ⟨z, hxz, (hSame z).mp hza⟩
  · rintro ⟨z, hxz, hzb⟩; exact ⟨z, hxz, (hSame z).mpr hzb⟩

/-! #### Power Set and Inductive Set in `(M, ∈_e)` -/

private theorem tagged_power {M : Type} {R : M → M → Prop} (hGM : GateModel R)
    {e A : M} (he : EmptyR R e) (hDomA : DomER R e A) :
    ∃ P : M,
      (∀ w, MemER R e w P → ∀ y, MemER R e y w → MemER R e y A) ∧
      (∀ B, (∀ y, MemER R e y B → MemER R e y A) → ∃ W, MemER R e W P ∧ ∀ y, MemER R e y W ↔ MemER R e y B) := by
  by_cases hTag : ∃ x0, TagR R e x0 A
  · obtain ⟨x0, hx0⟩ := hTag
    obtain ⟨P, hP⟩ := exists_pairE hGM he e e
    refine ⟨P, ?_, ?_⟩
    · intro w hw y hy
      have hwe : w = e := ((hP w).mp hw).elim id id
      subst hwe
      rcases hy with ⟨t, _, hte⟩; exact False.elim (he t hte)
    · intro B hBA
      refine ⟨e, (hP e).mpr (Or.inl rfl), fun y => ⟨fun hy => ?_, fun hy => ?_⟩⟩
      · rcases hy with ⟨t, _, hte⟩; exact False.elim (he t hte)
      · exact False.elim (not_memE_of_tag he hx0 y (hBA y hy))
  · obtain ⟨ed, hed⟩ := exists_nonSing hGM he
    -- Step 1: A+ with R z A+ ↔ z = A ∨ R z A
    let θPlus : Formula := .or (.and (.eq 0 2) (.eq 1 3)) (.and (fSing 0 1) (.mem 0 2))
    have hbdPlus : Bound θPlus 4 :=
      ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, ⟨bound_fSing (by omega) (by omega), ⟨by omega, by omega⟩⟩⟩
    let sPlus : Nat → M := fun i => match i with | 0 => A | _ => ed
    obtain ⟨Aplus, hp1, hp2⟩ := pointed_hull hGM 2 θPlus hbdPlus sPlus ed A
    have hAAplus : R A Aplus := hp1 (Or.inl ⟨rfl, rfl⟩)
    have hRsubAplus : ∀ t, R t A → R t Aplus := by
      intro t htA
      obtain ⟨_, hstep⟩ := hp2 A hAAplus
      obtain ⟨st, hst⟩ := exists_sing hGM t
      have hsub : ∀ u, R u st → R u A := fun u hu => ((hst u).mp hu) ▸ htA
      have hex : ∃ r, eval R θPlus (pushValue (pushValue sPlus st) r) :=
        ⟨t, Or.inr ⟨by simpa [eval_fSing, pushValue] using hst, htA⟩⟩
      obtain ⟨q, hq1, hq2⟩ := hstep st hsub hex
      rcases hq1 with ⟨_, hsted⟩ | ⟨hqst, _⟩
      · change st = ed at hsted; exact False.elim (hed t (hsted ▸ hst))
      · simp only [eval_fSing, pushValue] at hqst
        exact ((hqst t).mp ((hst t).mpr rfl)) ▸ hq2
    -- Step 2: u0 = {A}_e (not a subset of A since ¬ A ∈_e A by DomER A)
    obtain ⟨u0, hu0⟩ := exists_pairE hGM he A A
    have hu0NotSub : ¬ ∀ y, MemER R e y u0 → MemER R e y A :=
      fun h => not_memE_self_of_domE hGM he hDomA (h A ((hu0 A).mpr (Or.inl rfl)))
    -- Step 3: Hpow contains Aplus and tags of all w ⊆_R Aplus with (∀ y ∈_e w, y ∈_e A)
    let θPow : Formula :=
      .or (.and (.eq 0 4) (.eq 1 5))
          (.and (.all (.imp (fMemE 3 0 2) (fMemE 3 0 4))) (fTag 2 1 0))
    have hbdPow : Bound θPow 6 :=
      ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩,
       ⟨⟨bound_fMemE (by omega) (by omega) (by omega), bound_fMemE (by omega) (by omega) (by omega)⟩,
        bound_fTag (by omega) (by omega) (by omega)⟩⟩
    let sPow : Nat → M := fun i => match i with | 0 => e | 1 => A | 2 => Aplus | _ => u0
    obtain ⟨Hpow, hpow1, hpow2⟩ := pointed_hull hGM 4 θPow hbdPow sPow u0 Aplus
    have hAplusH : R Aplus Hpow := hpow1 (Or.inl ⟨rfl, rfl⟩)
    -- Clean up Hpow by separation
    let ψClean : Formula := .all (.imp (fMemE 2 0 1) (fMemE 2 0 3))
    have hbdClean : Bound ψClean 3 :=
      ⟨bound_fMemE (by omega) (by omega) (by omega), bound_fMemE (by omega) (by omega) (by omega)⟩
    let psClean : Nat → M := fun i => match i with | 0 => e | _ => A
    obtain ⟨P, hP⟩ := tagged_separation hGM he Hpow 2 ψClean hbdClean psClean
    refine ⟨P, ?_, ?_⟩
    · intro w hw y hy
      have hsub := ((hP w).mp hw).2
      simp only [ψClean, eval, eval_fMemE, pushValue, psClean] at hsub
      exact hsub y hy
    · intro B hBA
      -- Build W ⊆_R Aplus with ∀ y, MemER e y W ↔ MemER e y B
      let θSub : Formula :=
        .or (.and (.eq 0 3) (.eq 1 4))
            (.and (fSing 0 1) (.and (.mem 0 3) (.ex (.and (fTag 3 0 1) (fMemE 3 0 6)))))
      have hbdSub : Bound θSub 6 :=
        ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩,
         ⟨bound_fSing (by omega) (by omega),
          ⟨⟨by omega, by omega⟩,
           ⟨bound_fTag (by omega) (by omega) (by omega), bound_fMemE (by omega) (by omega) (by omega)⟩⟩⟩⟩
      let sSub : Nat → M := fun i => match i with | 0 => e | 1 => A | 2 => ed | _ => B
      obtain ⟨W, hw1, hw2⟩ := pointed_hull hGM 4 θSub hbdSub sSub ed A
      have hAW : R A W := hw1 (Or.inl ⟨rfl, rfl⟩)
      have hWsubAplus : ∀ t, R t W → R t Aplus := by
        intro t htW
        obtain ⟨⟨w, hw⟩, _⟩ := hw2 t htW
        rcases hw with ⟨htA, _⟩ | ⟨_, htA, _⟩
        · change t = A at htA; exact htA ▸ hAAplus
        · exact hRsubAplus t htA
      have hWsameB : ∀ y, MemER R e y W ↔ MemER R e y B := by
        intro y
        constructor
        · rintro ⟨t, hyt, htW⟩
          obtain ⟨⟨w, hw⟩, _⟩ := hw2 t htW
          rcases hw with ⟨htA, _⟩ | ⟨_, _, ⟨y', hy't, hy'B⟩⟩
          · change t = A at htA; exact False.elim (hTag ⟨y, htA ▸ hyt⟩)
          · simp only [eval_fTag, eval_fMemE, pushValue, sSub] at hy't hy'B
            exact (tag_inj he hyt hy't) ▸ hy'B
        · intro hyB
          obtain ⟨t, hyt, htA⟩ := hBA y hyB
          obtain ⟨_, hstep⟩ := hw2 A hAW
          obtain ⟨st, hst⟩ := exists_sing hGM t
          have hsub : ∀ u, R u st → R u A := fun u hu => ((hst u).mp hu) ▸ htA
          have hex : ∃ r, eval R θSub (pushValue (pushValue sSub st) r) := by
            refine ⟨t, Or.inr ⟨?_, htA, ⟨y, ?_⟩⟩⟩
            · simpa [eval_fSing, pushValue] using hst
            · simp only [eval, eval_fTag, eval_fMemE, pushValue, sSub]; exact ⟨hyt, hyB⟩
          obtain ⟨q, hq1, hq2⟩ := hstep st hsub hex
          rcases hq1 with ⟨_, hsted⟩ | ⟨hqst, _⟩
          · change st = ed at hsted; exact False.elim (hed t (hsted ▸ hst))
          · simp only [eval_fSing, pushValue] at hqst
            exact ⟨t, hyt, ((hqst t).mp ((hst t).mpr rfl)) ▸ hq2⟩
      have hWsubA : ∀ y, MemER R e y W → MemER R e y A := fun y hy => hBA y ((hWsameB y).mp hy)
      have hWne : W ≠ u0 := fun h => hu0NotSub (h ▸ hWsubA)
      obtain ⟨_, hstep⟩ := hpow2 Aplus hAplusH
      obtain ⟨tW, htW⟩ := exists_tag hGM he W
      have hex : ∃ r, eval R θPow (pushValue (pushValue sPow W) r) := by
        refine ⟨tW, Or.inr ⟨?_, ?_⟩⟩
        · simpa [eval, eval_fMemE, pushValue, sPow] using hWsubA
        · simpa [eval_fTag, pushValue, sPow] using htW
      obtain ⟨q, hq1, hq2⟩ := hstep W hWsubAplus hex
      rcases hq1 with ⟨_, hWu0⟩ | ⟨_, hqtW⟩
      · exact False.elim (hWne hWu0)
      · simp only [eval_fTag, pushValue, sPow] at hqtW
        have hWHpow : MemER R e W Hpow := ⟨q, hqtW, hq2⟩
        refine ⟨W, (hP W).mpr ⟨hWHpow, ?_⟩, hWsameB⟩
        simpa [ψClean, eval, eval_fMemE, pushValue, psClean] using hWsubA

private theorem exists_inductiveE {M : Type} {R : M → M → Prop} (hGM : GateModel R)
    {e : M} (he : EmptyR R e) :
    ∃ H : M, DomER R e H ∧ MemER R e e H ∧
      ∀ a, MemER R e a H → ∃ b, SuccER R e a b ∧ MemER R e b H := by
  let θInf : Formula :=
    .or (.and (fTag 2 2 0) (.eq 1 2))
        (.ex (.ex (.and (fDomE 4 1) (.and (fTag 4 1 3) (.and (fSuccE 4 1 0) (fTag 4 0 2))))))
  have hbdInf : Bound θInf 3 :=
    ⟨⟨bound_fTag (by omega) (by omega) (by omega), ⟨by omega, by omega⟩⟩,
     ⟨bound_fDomE (by omega) (by omega),
      ⟨bound_fTag (by omega) (by omega) (by omega),
       ⟨bound_fSuccE (by omega) (by omega) (by omega),
        bound_fTag (by omega) (by omega) (by omega)⟩⟩⟩⟩
  obtain ⟨te, hte⟩ := exists_tag hGM he e
  obtain ⟨H, h1, h2⟩ := pointed_hull hGM 1 θInf hbdInf (fun _ => e) e te
  have hteH : R te H := h1 (Or.inl ⟨by simpa [eval_fTag, pushValue] using hte, rfl⟩)
  have hDomMem : ∀ x, MemER R e x H → DomER R e x := by
    rintro x ⟨t, hxt, htH⟩
    obtain ⟨⟨w, hw⟩, _⟩ := h2 t htH
    rcases hw with ⟨htet, _⟩ | ⟨a, b, hDa, _, hSab, hbt⟩
    · simp only [eval_fTag, pushValue] at htet
      exact (tag_inj he hxt htet).symm ▸ domE_empty hGM he
    · simp only [eval_fDomE, eval_fSuccE, eval_fTag, pushValue] at hDa hSab hbt
      have hxb : x = b := tag_inj he hxt hbt
      subst hxb
      apply domE_intro hGM he
      intro y hyx
      rcases (hSab y).mp hyx with hya | rfl
      · exact domE_down hDa hya
      · exact hDa
  refine ⟨H, domE_intro hGM he hDomMem, ⟨te, hte, hteH⟩, ?_⟩
  rintro a ⟨ta, hta, htaH⟩
  have hDa : DomER R e a := hDomMem a ⟨ta, hta, htaH⟩
  obtain ⟨b, hSab⟩ := exists_succE hGM he a
  obtain ⟨tb, htb⟩ := exists_tag hGM he b
  obtain ⟨_, hstep⟩ := h2 ta htaH
  have hsub : ∀ u, R u ta → R u ta := fun _ h => h
  have hex : ∃ r, eval R θInf (pushValue (pushValue (fun _ => e) ta) r) := by
    refine ⟨tb, Or.inr ⟨a, b, ?_⟩⟩
    simp only [eval, eval_fDomE, eval_fTag, eval_fSuccE, pushValue]
    exact ⟨hDa, hta, hSab, htb⟩
  obtain ⟨q, hq1, hq2⟩ := hstep ta hsub hex
  rcases hq1 with ⟨_, htae⟩ | ⟨a', b', _, hta', hSa'b', hqb'⟩
  · obtain ⟨sa, _, hta_mem⟩ := hta
    change ta = e at htae
    exact False.elim (he e (htae ▸ (hta_mem e).mpr (Or.inl rfl)))
  · simp only [eval_fTag, eval_fSuccE, pushValue] at hta' hSa'b' hqb'
    have haEq : a = a' := tag_inj he hta hta'
    exact ⟨b', haEq ▸ hSa'b', ⟨q, hqb', hq2⟩⟩

/-! #### Quotient ZF Model `(NeV, NeE)` and `J_trans` Satisfaction Lemma -/

private def NeSetoid {M : Type} {R : M → M → Prop} (hGM : GateModel R)
    {e : M} (he : EmptyR R e) : Setoid { x : M // DomER R e x } where
  r a b := EqER R e a.val b.val
  iseqv := ⟨fun a => eqE_refl hGM he a.property,
            fun h => eqE_sym hGM he h,
            fun h1 h2 => eqE_trans hGM he h1 h2⟩

private abbrev NeV {M : Type} {R : M → M → Prop} (hGM : GateModel R)
    {e : M} (he : EmptyR R e) : Type :=
  Quotient (NeSetoid hGM he)

private def NeE {M : Type} {R : M → M → Prop} (hGM : GateModel R)
    {e : M} (he : EmptyR R e) : NeV hGM he → NeV hGM he → Prop :=
  Quotient.lift₂ (fun a b => MemNeR R e a.val b.val)
    (fun _ _ _ _ ha hb => propext
      ⟨fun h => memNe_congr hGM he ha hb h,
       fun h => memNe_congr hGM he (eqE_sym hGM he ha) (eqE_sym hGM he hb) h⟩)

private theorem eval_J_trans {M : Type} {R : M → M → Prop} (hGM : GateModel R)
    {e : M} (he : EmptyR R e) :
    ∀ (φ : Formula) (k : Nat) (env : Nat → { x : M // DomER R e x }) (s : Nat → M),
      Bound φ k → s k = e → (∀ i < k, s i = (env i).val) →
      (eval (NeE hGM he) φ (fun i => Quotient.mk (NeSetoid hGM he) (env i)) ↔
        eval R (J_trans k φ) s)
  | .bot, _, _, _, _, _, _ => Iff.rfl
  | .mem i j, k, env, s, ⟨hi, hj⟩, hsk, hsi => by
    simp only [J_trans, eval, eval_fMemNe, hsk, hsi i hi, hsi j hj]
    rfl
  | .eq i j, k, env, s, ⟨hi, hj⟩, hsk, hsi => by
    simp only [J_trans, eval, eval_fEqE, hsk, hsi i hi, hsi j hj]
    exact ⟨fun h => Quotient.exact h, fun h => Quotient.sound (s := NeSetoid hGM he) h⟩
  | .and a b, k, env, s, ⟨ha, hb⟩, hsk, hsi => by
    simp only [J_trans, eval, eval_J_trans hGM he a k env s ha hsk hsi,
      eval_J_trans hGM he b k env s hb hsk hsi]
  | .or a b, k, env, s, ⟨ha, hb⟩, hsk, hsi => by
    simp only [J_trans, eval, eval_J_trans hGM he a k env s ha hsk hsi,
      eval_J_trans hGM he b k env s hb hsk hsi]
  | .imp a b, k, env, s, ⟨ha, hb⟩, hsk, hsi => by
    simp only [J_trans, eval, eval_J_trans hGM he a k env s ha hsk hsi,
      eval_J_trans hGM he b k env s hb hsk hsi]
  | .all a, k, env, s, ha, hsk, hsi => by
    simp only [J_trans, eval, eval_fDomE]
    constructor
    · intro hall x hx
      have hDx : DomER R e x := by simpa [pushValue, hsk] using hx
      have h1 := hall (Quotient.mk (NeSetoid hGM he) ⟨x, hDx⟩)
      have hfn : pushValue (fun i => Quotient.mk (NeSetoid hGM he) (env i))
          (Quotient.mk (NeSetoid hGM he) ⟨x, hDx⟩) =
          (fun i => Quotient.mk (NeSetoid hGM he) (pushValue env ⟨x, hDx⟩ i)) := by
        funext i; cases i <;> rfl
      rw [hfn] at h1
      exact (eval_J_trans hGM he a (k + 1) (pushValue env ⟨x, hDx⟩) (pushValue s x) ha
        (by simpa [pushValue] using hsk)
        (fun i hi => by
          cases i with
          | zero => rfl
          | succ j => exact hsi j (Nat.lt_of_succ_lt_succ hi))).mp h1
    · intro hall q
      refine Quotient.inductionOn q (fun x => ?_)
      have hfn : pushValue (fun i => Quotient.mk (NeSetoid hGM he) (env i))
          (Quotient.mk (NeSetoid hGM he) x) =
          (fun i => Quotient.mk (NeSetoid hGM he) (pushValue env x i)) := by
        funext i; cases i <;> rfl
      rw [hfn]
      exact (eval_J_trans hGM he a (k + 1) (pushValue env x) (pushValue s x.val) ha
        (by simpa [pushValue] using hsk)
        (fun i hi => by
          cases i with
          | zero => rfl
          | succ j => exact hsi j (Nat.lt_of_succ_lt_succ hi))).mpr
        (hall x.val (by simpa [pushValue, hsk] using x.property))
  | .ex a, k, env, s, ha, hsk, hsi => by
    simp only [J_trans, eval, eval_fDomE]
    constructor
    · rintro ⟨q, hq⟩
      refine Quotient.inductionOn q (fun x hx => ?_) hq
      have hfn : pushValue (fun i => Quotient.mk (NeSetoid hGM he) (env i))
          (Quotient.mk (NeSetoid hGM he) x) =
          (fun i => Quotient.mk (NeSetoid hGM he) (pushValue env x i)) := by
        funext i; cases i <;> rfl
      rw [hfn] at hx
      refine ⟨x.val, by simpa [pushValue, hsk] using x.property, ?_⟩
      exact (eval_J_trans hGM he a (k + 1) (pushValue env x) (pushValue s x.val) ha
        (by simpa [pushValue] using hsk)
        (fun i hi => by
          cases i with
          | zero => rfl
          | succ j => exact hsi j (Nat.lt_of_succ_lt_succ hi))).mp hx
    · rintro ⟨x, hx, ha'⟩
      have hDx : DomER R e x := by simpa [pushValue, hsk] using hx
      refine ⟨Quotient.mk (NeSetoid hGM he) ⟨x, hDx⟩, ?_⟩
      have hfn : pushValue (fun i => Quotient.mk (NeSetoid hGM he) (env i))
          (Quotient.mk (NeSetoid hGM he) ⟨x, hDx⟩) =
          (fun i => Quotient.mk (NeSetoid hGM he) (pushValue env ⟨x, hDx⟩ i)) := by
        funext i; cases i <;> rfl
      rw [hfn]
      exact (eval_J_trans hGM he a (k + 1) (pushValue env ⟨x, hDx⟩) (pushValue s x) ha
        (by simpa [pushValue] using hsk)
        (fun i hi => by
          cases i with
          | zero => rfl
          | succ j => exact hsi j (Nat.lt_of_succ_lt_succ hi))).mpr ha'

/-! #### Verification of all ZF Axioms in `(NeV, NeE)` -/

private theorem ne_sep {M : Type} {R : M → M → Prop} (hGM : GateModel R)
    {e : M} (he : EmptyR R e) (n : Nat) (body : Formula) (hbd : Bound body (n + 1))
    (s : Nat → NeV hGM he) : eval (NeE hGM he) (separationSchema n body) s := by
  unfold separationSchema
  rw [eval_allPrefix_iff]
  intro p
  intro A
  refine Quotient.inductionOn A (fun a => ?_)
  have hChoice : ∀ j : Fin n, ∃ x : { x : M // DomER R e x }, Quotient.mk (NeSetoid hGM he) x = p j :=
    fun j => Quotient.exists_rep (p j)
  let pRep : Fin n → { x : M // DomER R e x } := fun j => Classical.choose (hChoice j)
  have hpRep : ∀ j : Fin n, Quotient.mk (NeSetoid hGM he) (pRep j) = p j :=
    fun j => Classical.choose_spec (hChoice j)
  -- Translate `body` via `J_trans (n + 1) body`, which has `Bound ... (n + 2)`:
  -- index 0 = x, indices 1..n = pRep 0..n-1, index n+1 = e
  let ψ : Formula := J_trans (n + 1) body
  have hbdψ : Bound ψ ((n + 1) + 1) := bound_J_trans body (n + 1) hbd
  let params : Nat → M := fun i =>
    if hi : i < n then (pRep ⟨i, hi⟩).val else e
  obtain ⟨B, hB⟩ := tagged_separation hGM he a.val (n + 1) ψ hbdψ params
  have hDomB : DomER R e B := domE_intro hGM he (fun y hy => domE_down a.property ((hB y).mp hy).1)
  refine ⟨Quotient.mk (NeSetoid hGM he) ⟨B, hDomB⟩, fun X => ?_⟩
  refine Quotient.inductionOn X (fun x => ?_)
  have hBodyEquiv : ∀ (z : { x : M // DomER R e x }),
      eval R ψ (pushValue params z.val) ↔
      eval (NeE hGM he) (rename sepIndex body)
        (pushValue (pushValue (pushValue
          (fun i => if h : i < n then p ⟨i, h⟩ else s (i - n))
          (Quotient.mk (NeSetoid hGM he) a))
          (Quotient.mk (NeSetoid hGM he) ⟨B, hDomB⟩))
          (Quotient.mk (NeSetoid hGM he) z)) := by
    intro z
    rw [eval_rename]
    let env : Nat → { x : M // DomER R e x } := fun i =>
      match i with
      | 0 => z
      | k + 1 => if hk : k < n then pRep ⟨k, hk⟩ else ⟨e, domE_empty hGM he⟩
    have h1 := eval_J_trans hGM he body (n + 1) env (pushValue params z.val) hbd
      (by simp [pushValue, params])
      (fun i hi => by
        cases i with
        | zero => rfl
        | succ k =>
          have hk : k < n := Nat.lt_of_succ_lt_succ hi
          simp [pushValue, params, env, hk])
    rw [← h1]
    apply eval_congr_bound (NeE hGM he) body (n + 1) _ _ hbd
    intro i hi
    cases i with
    | zero => rfl
    | succ k =>
      have hk : k < n := Nat.lt_of_succ_lt_succ hi
      simp [env, sepIndex, pushValue, hk, hpRep]
  -- Evaluate `sourceIff (.mem 0 1) (.and (.mem 0 2) (rename sepIndex body))`
  simp only [sourceIff, eval, pushValue]
  constructor
  · intro hxB
    obtain ⟨z, hxz, hzB⟩ := hxB
    have hDz : DomER R e z := domE_down hDomB hzB
    obtain ⟨hza, hψz⟩ := (hB z).mp hzB
    refine ⟨⟨z, hxz, hza⟩, ?_⟩
    have hEqQ : Quotient.mk (NeSetoid hGM he) x = Quotient.mk (NeSetoid hGM he) ⟨z, hDz⟩ :=
      Quotient.sound (s := NeSetoid hGM he) hxz
    rw [hEqQ]
    exact (hBodyEquiv ⟨z, hDz⟩).mp hψz
  · rintro ⟨⟨z, hxz, hza⟩, hbody⟩
    have hDz : DomER R e z := domE_down a.property hza
    have hEqQ : Quotient.mk (NeSetoid hGM he) x = Quotient.mk (NeSetoid hGM he) ⟨z, hDz⟩ :=
      Quotient.sound (s := NeSetoid hGM he) hxz
    rw [hEqQ] at hbody
    exact ⟨z, hxz, (hB z).mpr ⟨hza, (hBodyEquiv ⟨z, hDz⟩).mpr hbody⟩⟩

private theorem ne_rep {M : Type} {R : M → M → Prop} (hGM : GateModel R)
    {e : M} (he : EmptyR R e) (n : Nat) (body : Formula) (hbd : Bound body (n + 2))
    (s : Nat → NeV hGM he) : eval (NeE hGM he) (replacementSchema n body) s := by
  unfold replacementSchema
  rw [eval_allPrefix_iff]
  intro p hFunc A
  refine Quotient.inductionOn A (fun a => ?_)
  have hChoice : ∀ j : Fin n, ∃ x : { x : M // DomER R e x }, Quotient.mk (NeSetoid hGM he) x = p j :=
    fun j => Quotient.exists_rep (p j)
  let pRep : Fin n → { x : M // DomER R e x } := fun j => Classical.choose (hChoice j)
  have hpRep : ∀ j : Fin n, Quotient.mk (NeSetoid hGM he) (pRep j) = p j :=
    fun j => Classical.choose_spec (hChoice j)
  -- In `tagged_collection`, index 0 = y, index 1 = x, indices 2..(n+1) = pRep 0..(n-1), index n+2 = e
  -- In `body` (`repCIndex`): 0 = x, 1 = y, k+2 = p k! So swap 0 and 1 before J_trans!
  let swap01 : Nat → Nat := fun | 0 => 1 | 1 => 0 | k + 2 => k + 2
  let bodySwapped : Formula := rename swap01 body
  have hbdSw : Bound bodySwapped (n + 2) :=
    bound_rename body (n + 2) (n + 2) swap01 hbd (fun i hi => by
      cases i with
      | zero => simp [swap01]
      | succ i => cases i with | zero => simp [swap01] | succ k => simp [swap01]; omega)
  let φ : Formula := .and (fDomE (n + 2) 0) (J_trans (n + 2) bodySwapped)
  have hbdφ : Bound φ ((n + 1) + 2) :=
    ⟨bound_fDomE (by omega) (by omega), bound_J_trans bodySwapped (n + 2) hbdSw⟩
  let params : Nat → M := fun i => if hi : i < n then (pRep ⟨i, hi⟩).val else e
  obtain ⟨B, hB1, hB2⟩ := tagged_collection hGM he a.val (n + 1) φ hbdφ params
  have hDomB : DomER R e B := domE_intro hGM he (fun y hy => by
    obtain ⟨x, _, hφ⟩ := hB1 y hy
    simpa [φ, eval, eval_fDomE, pushValue, params] using hφ.1)
  let pEnv : Nat → NeV hGM he := fun i => if h : i < n then p ⟨i, h⟩ else s (i - n)
  have hBodyEval : ∀ (x y : { x : M // DomER R e x }),
      eval R (J_trans (n + 2) bodySwapped) (pushValue (pushValue params x.val) y.val) ↔
      eval (NeE hGM he) body
        (pushValue (pushValue pEnv (Quotient.mk (NeSetoid hGM he) y))
          (Quotient.mk (NeSetoid hGM he) x)) := by
    intro x y
    let env : Nat → { x : M // DomER R e x } := fun i =>
      match i with
      | 0 => y
      | 1 => x
      | k + 2 => if hk : k < n then pRep ⟨k, hk⟩ else ⟨e, domE_empty hGM he⟩
    have h1 := eval_J_trans hGM he bodySwapped (n + 2) env (pushValue (pushValue params x.val) y.val) hbdSw
      (by simp [pushValue, params])
      (fun i hi => by
        cases i with
        | zero => rfl
        | succ i =>
          cases i with
          | zero => rfl
          | succ k =>
            have hk : k < n := by omega
            simp [pushValue, params, env, hk])
    rw [← h1]
    simp only [bodySwapped, eval_rename]
    apply eval_congr_bound (NeE hGM he) body (n + 2) _ _ hbd
    intro i hi
    cases i with
    | zero => rfl
    | succ i =>
      cases i with
      | zero => rfl
      | succ k =>
        have hk : k < n := by omega
        simp [env, swap01, pushValue, pEnv, hk, hpRep]
  have hFunc' : ∀ (x y1 y2 : NeV hGM he),
      eval (NeE hGM he) body (pushValue (pushValue pEnv y1) x) →
      eval (NeE hGM he) body (pushValue (pushValue pEnv y2) x) → y1 = y2 := by
    intro x y1 y2 h1 h2
    have hf := hFunc x y1 y2
    apply hf
    · rw [eval_rename]
      exact (eval_congr_bound (NeE hGM he) body (n + 2) _ _ hbd (fun i hi => by
        cases i with
        | zero => rfl
        | succ i =>
          cases i with
          | zero => rfl
          | succ k => simp [repAIndex, pushValue, pEnv])).mpr h1
    · rw [eval_rename]
      exact (eval_congr_bound (NeE hGM he) body (n + 2) _ _ hbd (fun i hi => by
        cases i with
        | zero => rfl
        | succ i =>
          cases i with
          | zero => rfl
          | succ k => simp [repBIndex, pushValue, pEnv])).mpr h2
  refine ⟨Quotient.mk (NeSetoid hGM he) ⟨B, hDomB⟩, fun Y => ?_⟩
  refine Quotient.inductionOn Y (fun y => ?_)
  have hRepC : ∀ (X : NeV hGM he),
      eval (NeE hGM he) (rename repCIndex body)
        (pushValue (pushValue (pushValue (pushValue pEnv (Quotient.mk (NeSetoid hGM he) a))
          (Quotient.mk (NeSetoid hGM he) ⟨B, hDomB⟩)) (Quotient.mk (NeSetoid hGM he) y)) X) ↔
      eval (NeE hGM he) body (pushValue (pushValue pEnv (Quotient.mk (NeSetoid hGM he) y)) X) := by
    intro X
    rw [eval_rename]
    apply eval_congr_bound (NeE hGM he) body (n + 2) _ _ hbd
    intro i hi
    cases i with
    | zero => rfl
    | succ i =>
      cases i with
      | zero => rfl
      | succ k => simp [repCIndex, pushValue]
  simp only [sourceIff, eval, pushValue]
  constructor
  · intro hyB
    obtain ⟨y', hyy', hy'B⟩ := hyB
    obtain ⟨x, hxa, hφ⟩ := hB1 y' hy'B
    have hDx : DomER R e x := domE_down a.property hxa
    have hDy' : DomER R e y' := domE_down hDomB hy'B
    have hbody' := (hBodyEval ⟨x, hDx⟩ ⟨y', hDy'⟩).mp hφ.2
    have hEqY : Quotient.mk (NeSetoid hGM he) y = Quotient.mk (NeSetoid hGM he) ⟨y', hDy'⟩ :=
      Quotient.sound (s := NeSetoid hGM he) hyy'
    refine ⟨Quotient.mk (NeSetoid hGM he) ⟨x, hDx⟩, ⟨x, eqE_refl hGM he hDx, hxa⟩, ?_⟩
    rw [hRepC, hEqY]
    exact hbody'
  · rintro ⟨X, hXA, hbody⟩
    refine Quotient.inductionOn X (fun x hxa hbdx => ?_) hXA hbody
    obtain ⟨x', hxx', hx'a⟩ := hxa
    have hDx' : DomER R e x' := domE_down a.property hx'a
    have hEqX : Quotient.mk (NeSetoid hGM he) x = Quotient.mk (NeSetoid hGM he) ⟨x', hDx'⟩ :=
      Quotient.sound (s := NeSetoid hGM he) hxx'
    rw [hRepC, hEqX] at hbdx
    have hex : ∃ z, eval R φ (pushValue (pushValue params x') z) := by
      refine ⟨y.val, ?_, (hBodyEval ⟨x', hDx'⟩ y).mpr hbdx⟩
      simpa [φ, eval, eval_fDomE, pushValue, params] using y.property
    obtain ⟨y', hφ', hy'B⟩ := hB2 x' hx'a hex
    have hDy' : DomER R e y' := domE_down hDomB hy'B
    have hbody' := (hBodyEval ⟨x', hDx'⟩ ⟨y', hDy'⟩).mp hφ'.2
    have hEqY : Quotient.mk (NeSetoid hGM he) y = Quotient.mk (NeSetoid hGM he) ⟨y', hDy'⟩ :=
      hFunc' (Quotient.mk (NeSetoid hGM he) ⟨x', hDx'⟩)
        (Quotient.mk (NeSetoid hGM he) y) (Quotient.mk (NeSetoid hGM he) ⟨y', hDy'⟩) hbdx hbody'
    exact ⟨y', Quotient.exact hEqY, hy'B⟩

private theorem ne_model {M : Type} {R : M → M → Prop} (hGM : GateModel R)
    {e : M} (he : EmptyR R e) : Model (NeE hGM he) := by
  intro q hAx s
  rcases hAx with hFix | ⟨n, body, hbd, rfl⟩ | ⟨n, body, hbd, rfl⟩
  · rcases hFix with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · -- fixedRefl
      intro x; rfl
    · -- fixedSym
      intro x y h; exact h.symm
    · -- fixedTrans
      intro x y z h1 h2; exact h1.trans h2
    · -- fixedEqElem
      intro x1 y1 x2 y2 h1 h2 hm
      simp only [eval, pushValue] at h1 h2 hm ⊢
      rw [← h1, ← h2]; exact hm
    · -- fixedExt
      intro A B
      refine Quotient.inductionOn₂ A B (fun a b h1 h2 => ?_)
      apply Quotient.sound (s := NeSetoid hGM he)
      apply eqE_ext hGM he a.property b.property
      intro x hDx
      exact ⟨fun hx => h1 (Quotient.mk (NeSetoid hGM he) ⟨x, hDx⟩) hx,
             fun hx => h2 (Quotient.mk (NeSetoid hGM he) ⟨x, hDx⟩) hx⟩
    · -- fixedEmpty
      refine ⟨Quotient.mk (NeSetoid hGM he) ⟨e, domE_empty hGM he⟩, fun X hXe => ?_⟩
      refine Quotient.inductionOn X (fun x hx => ?_) hXe
      obtain ⟨z, _, ⟨t, _, hte⟩⟩ := hx
      exact he t hte
    · -- fixedPair
      intro A B
      refine Quotient.inductionOn₂ A B (fun a b => ?_)
      obtain ⟨p, hp⟩ := exists_pairE hGM he a.val b.val
      have hDp : DomER R e p := domE_intro hGM he (fun y hy => by
        rcases (hp y).mp hy with rfl | rfl
        · exact a.property
        · exact b.property)
      refine ⟨Quotient.mk (NeSetoid hGM he) ⟨p, hDp⟩, fun X => ?_⟩
      refine Quotient.inductionOn X (fun x => ?_)
      constructor
      · rintro ⟨z, hxz, hzp⟩
        rcases (hp z).mp hzp with rfl | rfl
        · exact Or.inl (Quotient.sound (s := NeSetoid hGM he) hxz)
        · exact Or.inr (Quotient.sound (s := NeSetoid hGM he) hxz)
      · rintro (hxa | hxb)
        · exact ⟨a.val, Quotient.exact hxa, (hp a.val).mpr (Or.inl rfl)⟩
        · exact ⟨b.val, Quotient.exact hxb, (hp b.val).mpr (Or.inr rfl)⟩
    · -- fixedUnion
      intro A
      refine Quotient.inductionOn A (fun a => ?_)
      obtain ⟨U, hU⟩ := tagged_union hGM he a.val
      have hDU : DomER R e U := domE_intro hGM he (fun y hy => by
        obtain ⟨z, hza, hyz⟩ := (hU y).mp hy
        exact domE_down (domE_down a.property hza) hyz)
      refine ⟨Quotient.mk (NeSetoid hGM he) ⟨U, hDU⟩, fun X => ?_⟩
      refine Quotient.inductionOn X (fun x => ?_)
      constructor
      · rintro ⟨y, hxy, hyU⟩
        obtain ⟨z, hza, hyz⟩ := (hU y).mp hyU
        have hDz : DomER R e z := domE_down a.property hza
        exact ⟨Quotient.mk (NeSetoid hGM he) ⟨z, hDz⟩, ⟨z, eqE_refl hGM he hDz, hza⟩, ⟨y, hxy, hyz⟩⟩
      · rintro ⟨Z, hZa, hxZ⟩
        refine Quotient.inductionOn Z (fun z hza hxz => ?_) hZa hxZ
        obtain ⟨z', hzz', hz'a⟩ := hza
        have hxz' : MemNeR R e x.val z' := memNe_congr hGM he (eqE_refl hGM he x.property) hzz' hxz
        obtain ⟨y, hxy, hyz'⟩ := hxz'
        exact ⟨y, hxy, (hU y).mpr ⟨z', hz'a, hyz'⟩⟩
    · -- fixedPower
      intro A
      refine Quotient.inductionOn A (fun a => ?_)
      obtain ⟨P, hP1, hP2⟩ := tagged_power hGM he a.property
      have hDP : DomER R e P := domE_intro hGM he (fun w hw =>
        domE_intro hGM he (fun y hy => domE_down a.property (hP1 w hw y hy)))
      refine ⟨Quotient.mk (NeSetoid hGM he) ⟨P, hDP⟩, fun B => ?_⟩
      refine Quotient.inductionOn B (fun b => ?_)
      constructor
      · rintro ⟨w, hbw, hwP⟩ X hxB
        refine Quotient.inductionOn X (fun x hxb => ?_) hxB
        have hxw : MemNeR R e x.val w := memNe_congr hGM he (eqE_refl hGM he x.property) hbw hxb
        obtain ⟨y, hxy, hyw⟩ := hxw
        exact ⟨y, hxy, hP1 w hwP y hyw⟩
      · intro hSub
        -- Build b' = { z ∈_e a | z ∈_N b }
        let ψb : Formula := fMemNe 1 0 2
        have hbdb : Bound ψb 3 := bound_fMemNe (by omega) (by omega) (by omega)
        let psb : Nat → M := fun i => match i with | 0 => e | _ => b.val
        obtain ⟨b', hb'⟩ := tagged_separation hGM he a.val 2 ψb hbdb psb
        have hb'Sub : ∀ y, MemER R e y b' → MemER R e y a.val := fun y hy => ((hb' y).mp hy).1
        have hDb' : DomER R e b' := domE_intro hGM he (fun y hy => domE_down a.property (hb'Sub y hy))
        have hEqb' : EqER R e b.val b' := by
          apply eqE_ext hGM he b.property hDb'
          intro x hDx
          constructor
          · intro hxb
            have hxa : MemNeR R e x a.val := hSub (Quotient.mk (NeSetoid hGM he) ⟨x, hDx⟩) hxb
            obtain ⟨z, hxz, hza⟩ := hxa
            have hzb : MemNeR R e z b.val := memNe_congr hGM he hxz (eqE_refl hGM he b.property) hxb
            exact ⟨z, hxz, (hb' z).mpr ⟨hza, by simpa [ψb, eval_fMemNe, pushValue, psb] using hzb⟩⟩
          · rintro ⟨z, hxz, hzb'⟩
            have hzb : MemNeR R e z b.val := by
              simpa [ψb, eval_fMemNe, pushValue, psb] using ((hb' z).mp hzb').2
            exact memNe_congr hGM he (eqE_sym hGM he hxz) (eqE_refl hGM he b.property) hzb
        obtain ⟨W, hWP, hWsame⟩ := hP2 b' hb'Sub
        have hEqW : EqER R e b' W := eqE_of_same_memE hGM he hDb' (fun y => (hWsame y).symm)
        exact ⟨W, eqE_trans hGM he hEqb' hEqW, hWP⟩
    · -- fixedOmega
      obtain ⟨H, hDH, heH, hHsucc⟩ := exists_inductiveE hGM he
      -- Separate ω = { x ∈_N H | ∀ A, Inductive A → x ∈_N A } using `ne_sep`
      let indBody : Formula := .all (.imp (fInductive 0) (.mem 1 0))
      have hbdInd : Bound indBody 1 := by
        have hInd : Bound (fInductive 0) 1 := by
          simp [fInductive, fEmpty, fNot, fSucc, fIff, Bound]
        exact ⟨bound_mono (fInductive 0) hInd (by omega), ⟨by omega, by omega⟩⟩
      have hSep := ne_sep hGM he 0 indBody hbdInd s (Quotient.mk (NeSetoid hGM he) ⟨H, hDH⟩)
      obtain ⟨W, hW⟩ := hSep
      have hIndEquiv : ∀ (A : NeV hGM he),
          eval (NeE hGM he) (fInductive 0) (fun _ => A) ↔
          (∃ z : NeV hGM he, (∀ t : NeV hGM he, ¬ NeE hGM he t z) ∧ NeE hGM he z A) ∧
          (∀ x : NeV hGM he, NeE hGM he x A →
            ∃ y : NeV hGM he, (∀ t : NeV hGM he, (NeE hGM he t y ↔ NeE hGM he t x ∨ t = x)) ∧ NeE hGM he y A) := by
        intro A
        simp only [fInductive, fEmpty, fNot, fSucc, fIff, eval, pushValue]
        constructor
        · rintro ⟨⟨z, hz1, hz2⟩, hstep⟩
          exact ⟨⟨z, hz1, hz2⟩, fun x hx => by
            obtain ⟨y, hy1, hy2⟩ := hstep x hx
            exact ⟨y, fun t => ⟨(hy1 t).1, (hy1 t).2⟩, hy2⟩⟩
        · rintro ⟨⟨z, hz1, hz2⟩, hstep⟩
          exact ⟨⟨z, hz1, hz2⟩, fun x hx => by
            obtain ⟨y, hy1, hy2⟩ := hstep x hx
            exact ⟨y, fun t => ⟨(hy1 t).mp, (hy1 t).mpr⟩, hy2⟩⟩
      have hWmem : ∀ x : NeV hGM he, NeE hGM he x W ↔
          NeE hGM he x (Quotient.mk (NeSetoid hGM he) ⟨H, hDH⟩) ∧
          ∀ A : NeV hGM he,
            ((∃ z, (∀ t, ¬ NeE hGM he t z) ∧ NeE hGM he z A) ∧
             (∀ u, NeE hGM he u A → ∃ v, (∀ t, (NeE hGM he t v ↔ NeE hGM he t u ∨ t = u)) ∧ NeE hGM he v A)) →
            NeE hGM he x A := by
        intro x
        have hx := hW x
        have hIff : NeE hGM he x W ↔
            NeE hGM he x (Quotient.mk (NeSetoid hGM he) ⟨H, hDH⟩) ∧
            eval (NeE hGM he) (rename sepIndex indBody)
              (pushValue (pushValue (pushValue s (Quotient.mk (NeSetoid hGM he) ⟨H, hDH⟩)) W) x) :=
          ⟨hx.1, hx.2⟩
        rw [hIff]
        apply and_congr_right
        intro _
        rw [eval_rename]
        have hEqInd : eval (NeE hGM he) indBody
            (fun i => pushValue (pushValue (pushValue s (Quotient.mk (NeSetoid hGM he) ⟨H, hDH⟩)) W) x (sepIndex i)) ↔
            ∀ A : NeV hGM he, eval (NeE hGM he) (fInductive 0) (fun _ => A) → NeE hGM he x A := by
          simp only [indBody, eval]
          constructor
          · intro h A hA
            apply h A
            exact (eval_congr_bound (NeE hGM he) (fInductive 0) 1 _ _
              (by simp [fInductive, fEmpty, fNot, fSucc, fIff, Bound])
              (fun i hi => by cases i <;> simp [pushValue] at hi ⊢)).mpr hA
          · intro h A hA
            apply h A
            exact (eval_congr_bound (NeE hGM he) (fInductive 0) 1 _ _
              (by simp [fInductive, fEmpty, fNot, fSucc, fIff, Bound])
              (fun i hi => by cases i <;> simp [pushValue] at hi ⊢)).mp hA
        rw [hEqInd]
        constructor
        · intro h A hA; exact h A ((hIndEquiv A).mpr hA)
        · intro h A hA; exact h A ((hIndEquiv A).mp hA)
      -- Helper: extensionality on NeV
      have hExtQ : ∀ X Y : NeV hGM he, (∀ t, NeE hGM he t X ↔ NeE hGM he t Y) → X = Y := by
        intro X Y hXY
        refine Quotient.inductionOn₂ X Y (fun x y hxy => ?_) hXY
        apply Quotient.sound (s := NeSetoid hGM he)
        apply eqE_ext hGM he x.property y.property
        intro t hDt
        exact hxy (Quotient.mk (NeSetoid hGM he) ⟨t, hDt⟩)
      -- Now prove `fixedOmega` witnessed by `W`
      refine ⟨W, ⟨?_, ?_⟩, ?_⟩
      · -- Empty element in W
        let eQ : NeV hGM he := Quotient.mk (NeSetoid hGM he) ⟨e, domE_empty hGM he⟩
        have heEmpty : ∀ t : NeV hGM he, ¬ NeE hGM he t eQ := fun t ht => by
          refine Quotient.inductionOn t (fun x hx => ?_) ht
          obtain ⟨z, _, ⟨u, _, hue⟩⟩ := hx; exact he u hue
        refine ⟨eQ, heEmpty, (hWmem eQ).mpr ⟨⟨e, eqE_refl hGM he (domE_empty hGM he), heH⟩, ?_⟩⟩
        rintro A ⟨⟨z, hzEmpty, hzA⟩, _⟩
        have hez : eQ = z := hExtQ eQ z (fun t => ⟨fun h => False.elim (heEmpty t h), fun h => False.elim (hzEmpty t h)⟩)
        exact hez.symm ▸ hzA
      · -- Successor closure of W
        intro X hXW
        obtain ⟨hXH, hXall⟩ := (hWmem X).mp hXW
        refine Quotient.inductionOn X (fun x hxh hxall => ?_) hXH hXall
        obtain ⟨a, hxa, haH⟩ := hxh
        obtain ⟨b, hSab, hbH⟩ := hHsucc a haH
        have hDb : DomER R e b := domE_down hDH hbH
        let bQ : NeV hGM he := Quotient.mk (NeSetoid hGM he) ⟨b, hDb⟩
        have hbSucc : ∀ t : NeV hGM he, NeE hGM he t bQ ↔ NeE hGM he t (Quotient.mk (NeSetoid hGM he) x) ∨ t = Quotient.mk (NeSetoid hGM he) x := by
          intro t
          refine Quotient.inductionOn t (fun u => ?_)
          have hEqxa : Quotient.mk (NeSetoid hGM he) x = Quotient.mk (NeSetoid hGM he) ⟨a, domE_down hDH haH⟩ :=
            Quotient.sound (s := NeSetoid hGM he) hxa
          rw [hEqxa]
          constructor
          · rintro ⟨z, huz, hzb⟩
            rcases (hSab z).mp hzb with hza | rfl
            · exact Or.inl ⟨z, huz, hza⟩
            · exact Or.inr (Quotient.sound (s := NeSetoid hGM he) huz)
          · rintro (⟨z, huz, hza⟩ | hua)
            · exact ⟨z, huz, (hSab z).mpr (Or.inl hza)⟩
            · exact ⟨a, Quotient.exact hua, (hSab a).mpr (Or.inr rfl)⟩
        refine ⟨bQ, fun t => ⟨(hbSucc t).mp, (hbSucc t).mpr⟩, (hWmem bQ).mpr ⟨⟨b, eqE_refl hGM he hDb, hbH⟩, ?_⟩⟩
        intro A hA
        have hxA := hxall A hA
        obtain ⟨v, hvSucc, hvA⟩ := hA.2 (Quotient.mk (NeSetoid hGM he) x) hxA
        have hbv : bQ = v := hExtQ bQ v (fun t => (hbSucc t).trans (hvSucc t).symm)
        exact hbv.symm ▸ hvA
      · -- Minimality of W
        rintro A ⟨⟨z, hzEmpty, hzA⟩, hAstep⟩ X hXW
        have hAind : (∃ z, (∀ t, ¬ NeE hGM he t z) ∧ NeE hGM he z A) ∧
            (∀ u, NeE hGM he u A → ∃ v, (∀ t, (NeE hGM he t v ↔ NeE hGM he t u ∨ t = u)) ∧ NeE hGM he v A) :=
          ⟨⟨z, hzEmpty, hzA⟩, fun u hu => by
            obtain ⟨v, hv1, hv2⟩ := hAstep u hu
            exact ⟨v, fun t => ⟨(hv1 t).1, (hv1 t).2⟩, hv2⟩⟩
        exact ((hWmem X).mp hXW).2 A hAind
    · -- fixedFoundation
      intro A hNonEmpty
      refine Quotient.inductionOn A (fun a hne => ?_) hNonEmpty
      obtain ⟨T, hTr, haT, hWF⟩ := a.property
      obtain ⟨X, hXa⟩ := hne
      refine Quotient.inductionOn X (fun x ⟨z0, _, hz0a⟩ => ?_) hXa
      -- Saturate a ∩ T by `EqER`: Y = { z ∈_e T | z ∈_N a }
      let ψY : Formula := fMemNe 1 0 2
      have hbdY : Bound ψY 3 := bound_fMemNe (by omega) (by omega) (by omega)
      let psY : Nat → M := fun i => match i with | 0 => e | _ => a.val
      obtain ⟨Y, hY⟩ := tagged_separation hGM he T 2 ψY hbdY psY
      have hz0T : MemER R e z0 T := hTr a.val z0 haT hz0a
      have hz0Y : MemER R e z0 Y := (hY z0).mpr ⟨hz0T, by
        simp only [ψY, eval_fMemNe, pushValue, psY]
        exact ⟨z0, eqE_refl hGM he (domE_down a.property hz0a), hz0a⟩⟩
      obtain ⟨m, hmY, hmT, hmin⟩ := hWF Y ⟨z0, hz0Y, hz0T⟩
      have hDm' : DomER R e m := ⟨T, hTr, hmT, hWF⟩
      have hmNa : MemNeR R e m a.val := by
        simpa [ψY, eval_fMemNe, pushValue, psY] using ((hY m).mp hmY).2
      refine ⟨Quotient.mk (NeSetoid hGM he) ⟨m, hDm'⟩, hmNa, fun W hWm hWa => ?_⟩
      refine Quotient.inductionOn W (fun w hwm hwa => ?_) hWm hWa
      obtain ⟨u, hwu, hum⟩ := hwm
      have huT : MemER R e u T := hTr m u hmT hum
      have huNa : MemNeR R e u a.val := memNe_congr hGM he hwu (eqE_refl hGM he a.property) hwa
      have huY : MemER R e u Y := (hY u).mpr ⟨huT, by simpa [ψY, eval_fMemNe, pushValue, psY] using huNa⟩
      exact hmin u hum huY
  · exact ne_sep hGM he n body hbd s
  · exact ne_rep hGM he n body hbd s

private theorem gateModel_eval_kappa_of_provable {M : Type} {R : M → M → Prop}
    (hGM : GateModel R) {φ : Formula} (hCl : Closed φ) (hProv : Provable φ) (s : Nat → M) :
    eval R (kappa φ) s := by
  intro e he
  have heR : EmptyR R e := by simpa [eval_fEmpty, pushValue] using he
  have hMod : Model (NeE hGM heR) := ne_model hGM heR
  let env : Nat → { x : M // DomER R e x } := fun _ => ⟨e, domE_empty hGM heR⟩
  have hEvalNe : eval (NeE hGM heR) φ (fun i => Quotient.mk (NeSetoid hGM heR) (env i)) :=
    nd_sound_local (NeE hGM heR) hMod hProv _
  exact (eval_J_trans hGM heR φ 0 env (pushValue s e) hCl rfl (fun _ h => nomatch h)).mp hEvalNe

end SolGateModelAbsorption

theorem solution :
    (∀ φ : Formula, Closed φ → Provable φ →
      PalomarZF207ChiGate.ProvCB (PalomarZF207ChiGate.chi0 (PalomarZF207ChiGate.kappa φ))) ∧
    PalomarZF207ChiGate.ProvCB (PalomarZF207Calc.Ic (PalomarZF207ChiGate.chi0 (PalomarZF207ChiGate.kappa .bot)) 1) ∧
    (∀ φ ψ : Formula, Closed φ → Closed ψ →
      PalomarZF207ChiGate.ProvCB
        (PalomarZF207Calc.Ic
          (PalomarZF207ChiGate.chi0 (PalomarZF207ChiGate.kappa (.imp φ ψ)))
          (PalomarZF207Calc.Ic
            (PalomarZF207ChiGate.chi0 (PalomarZF207ChiGate.kappa φ))
            (PalomarZF207ChiGate.chi0 (PalomarZF207ChiGate.kappa ψ))))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro φ hCl hProv
    have hClK : Closed (kappa φ) := SolGateModelAbsorption.closed_kappa hCl
    have hGP : GateProvable (kappa φ) :=
      SolGateModelAbsorption.gate_complete (kappa φ) hClK
        (fun _ _ _ hGM s => SolGateModelAbsorption.gateModel_eval_kappa_of_provable hGM hCl hProv s)
    exact provC_fol_and_gate_sent.2 (kappa φ) hClK hGP
  · have hClK : Closed (.imp (kappa .bot) .bot) := ⟨SolGateModelAbsorption.closed_kappa trivial, trivial⟩
    have hGP : GateProvable (.imp (kappa .bot) .bot) :=
      SolGateModelAbsorption.gate_complete (.imp (kappa .bot) .bot) hClK (fun _ R hNE hGM s hk => by
        obtain ⟨e, he⟩ := SolGateModelAbsorption.exists_empty hNE hGM
        exact hk e (by simpa [SolGateModelAbsorption.eval_fEmpty, pushValue] using he))
    exact provC_fol_and_gate_sent.2 (.imp (kappa .bot) .bot) hClK hGP
  · intro φ ψ hφ hψ
    let f : Formula := .imp (kappa (.imp φ ψ)) (.imp (kappa φ) (kappa ψ))
    have hClF : Closed f :=
      ⟨SolGateModelAbsorption.closed_kappa ⟨hφ, hψ⟩,
       SolGateModelAbsorption.closed_kappa hφ,
       SolGateModelAbsorption.closed_kappa hψ⟩
    have hGP : GateProvable f :=
      SolGateModelAbsorption.gate_complete f hClF (fun _ _ _ _ _ h1 h2 e he => h1 e he (h2 e he))
    exact provC_fol_and_gate_sent.2 f hClF hGP



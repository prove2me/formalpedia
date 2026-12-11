-- Prove2me | Definitions.hex_d8.hex_77.Def_ZF209Chunk22_g2u
-- name    : ZF209Chunk22_g2u
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T07:28:21.203385+00:00
-- url     : https://prove2.me/theorems/d87727a0-d19f-5200-8ee4-0d5586444ebd
-- title:
--   ZF209Chunk22_g2u
-- statement:
--   ZF209Chunk22_g2u is a chunk in the ZF209 development, following the published Def_ZF209Chunk21_g2u chunk. It continues the predecessor argument in the staged cont-26 sequence.

module

public import Definitions.hex_fd.hex_8e.Def_ZF209Chunk21_g2u

set_option autoImplicit false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false
@[expose] public section

section
/-! unit: NumericTranslation (from ProofSources/NumericTranslation.lean) -/
section
namespace ZFR
open C209Soundness

theorem unpair_cantor (a b : Nat) : unpair (cantor a b) = (a,b) := by
  have h := cantor_injective (unpair_spec (cantor a b))
  exact Prod.ext h.1 h.2

theorem decode_allCode (a i : Nat) :
    decodeNat (4 * cantor a i + 2) = .all i (decodeNat a) := by
  rw [decodeNat]
  have hn : 4 * cantor a i + 2 ≠ 0 := by omega
  simp only [hn, dite_false]
  have hq : (4 * cantor a i + 2) / 4 = cantor a i := by omega
  have ht : (4 * cantor a i + 2) % 4 = 2 := by omega
  simp [hq, ht, unpair_cantor]

theorem decode_impCode_pos (a b : Nat) (h : 4 * cantor a b ≠ 0) :
    decodeNat (4 * cantor a b) = .imp (decodeNat a) (decodeNat b) := by
  rw [decodeNat]
  simp only [h, dite_false]
  have hq : (4 * cantor a b) / 4 = cantor a b := by omega
  have ht : (4 * cantor a b) % 4 = 0 := by omega
  simp [hq, ht, unpair_cantor]

def translateCode (ρ : Nat → Nat) (n : Nat) : ZFR.Formula :=
  translate ρ (decodeNat n)

theorem translateCode_all (ρ : Nat → Nat) (a i : Nat) :
    translateCode ρ (4*cantor a i+2) =
      ZFR.Formula.all (translateCode (bindName i ρ) a) := by
  simp [translateCode, decode_allCode, translate]

theorem translateCode_imp_pos (ρ : Nat → Nat) (a b : Nat) (h : 4*cantor a b≠0) :
    translateCode ρ (4*cantor a b) =
      ZFR.Formula.imp (translateCode ρ a) (translateCode ρ b) := by
  simp [translateCode, decode_impCode_pos a b h, translate]

theorem translateCode_zero (ρ : Nat → Nat) :
    translateCode ρ 0 = ZFR.Formula.imp .bot .bot := by
  simp [translateCode, decodeNat, translate]

theorem translateCode_gen (i n : Nat) :
    translateCode id (4*cantor n i+2) =
      ZFR.Formula.all (rename (generalizeMap i) (translateCode id n)) := by
  rw [translateCode_all]
  congr 1
  exact (generalize_translation i (decodeNat n)).symm

end ZFR
end

section
/-! unit: GeneralizationBridge (from ProofSources/GeneralizationBridge.lean) -/
section
namespace ZFR

def Bound : Formula → Nat → Prop
  | .bot, _ => True
  | .mem i j, n => i < n ∧ j < n
  | .eq i j, n => i < n ∧ j < n
  | .and p q, n => Bound p n ∧ Bound q n
  | .or p q, n => Bound p n ∧ Bound q n
  | .imp p q, n => Bound p n ∧ Bound q n
  | .all p, n => Bound p (n+1)
  | .ex p, n => Bound p (n+1)

theorem rename_agree (p : Formula) (n : Nat) (h : Bound p n)
    (σ τ : Nat → Nat) (agree : ∀ i, i < n → σ i = τ i) :
    rename σ p = rename τ p := by
  induction p generalizing n σ τ with
  | bot => rfl
  | mem i j => simp [rename, agree i h.1, agree j h.2]
  | eq i j => simp [rename, agree i h.1, agree j h.2]
  | and p q ihp ihq => simp only [rename, ihp n h.1 σ τ agree, ihq n h.2 σ τ agree]
  | or p q ihp ihq => simp only [rename, ihp n h.1 σ τ agree, ihq n h.2 σ τ agree]
  | imp p q ihp ihq => simp only [rename, ihp n h.1 σ τ agree, ihq n h.2 σ τ agree]
  | all p ih =>
      simp only [rename]
      congr 1
      apply ih (n+1) h (lift σ) (lift τ)
      intro i hi
      cases i with
      | zero => rfl
      | succ i => simpa only [lift] using congrArg Nat.succ (agree i (by omega))
  | ex p ih =>
      simp only [rename]
      congr 1
      apply ih (n+1) h (lift σ) (lift τ)
      intro i hi
      cases i with
      | zero => rfl
      | succ i => simpa only [lift] using congrArg Nat.succ (agree i (by omega))

theorem rename_closed (p : Formula) (h : Bound p 0) (σ : Nat → Nat) : rename σ p = p := by
  rw [rename_agree p 0 h σ id (by intro i hi; omega), rename_id]

def ClosedContext (Γ : Context) : Prop := ∀ p, p ∈ Γ → Bound p 0

theorem renameContext_closed {Γ : Context} (h : ClosedContext Γ) (σ : Nat → Nat) :
    renameContext σ Γ = Γ := by
  induction Γ with
  | nil => rfl
  | cons p ps ih =>
      have hp := h p (by simp)
      have ht : ClosedContext ps := by
        intro q hq
        exact h q (by simp [hq])
      simp only [renameContext, List.map_cons, rename_closed p hp σ]
      exact congrArg (List.cons p) (ih ht)

theorem shiftContext_closed {Γ : Context} (h : ClosedContext Γ) : shiftContext Γ = Γ :=
  renameContext_closed h Nat.succ

/-- A concrete derivation of the named C-GEN rule using only the exact source
    ND renaming theorem and eigenvariable-respecting AllI. -/
theorem nd_generalize_code {Γ : Context} (closed : ClosedContext Γ) (i n : Nat)
    (proof : ND (.seq Γ (translateCode id n))) :
    ND (.seq Γ (translateCode id (4*C209Soundness.cantor n i+2))) := by
  rw [translateCode_gen]
  apply ND.allI
  have renamed := proof.rename (generalizeMap i)
  simp only [renameRow, renameContext_closed closed] at renamed
  simpa only [shiftContext_closed closed] using renamed

end ZFR
end

section
/-! unit: NumericBounds (from ProofSources/NumericBounds.lean) -/
section
namespace ZFR
open C209Soundness

def sourceBound (k n : Nat) : Prop :=
 if h : n = 0 then True else
 let t := n % 8
 let p := unpair (n/8)
 ((t=1 ∨ t=2) ∧ p.1 < k ∧ p.2 < k) ∨
 ((t=3 ∨ t=4 ∨ t=5) ∧ sourceBound k p.1 ∧ sourceBound k p.2) ∨
 ((t=6 ∨ t=7) ∧ p.2=0 ∧ sourceBound (k+1) p.1)
termination_by n
decreasing_by
 all_goals
  have hq : n/8 < n := Nat.div_lt_self (by omega) (by omega)
  have := unpair_left_le (n/8)
  have := unpair_right_le (n/8)
  omega

theorem sourceBound_zero (k : Nat) : sourceBound k 0 ↔ True := by
 rw [sourceBound]; simp

theorem sourceBound_node (k t a b : Nat) (ht : t < 8) (hp : 0 < t) :
 sourceBound k (sourceNode t a b) ↔
 ((t=1 ∨ t=2) ∧ a < k ∧ b < k) ∨
 ((t=3 ∨ t=4 ∨ t=5) ∧ sourceBound k a ∧ sourceBound k b) ∨
 ((t=6 ∨ t=7) ∧ b=0 ∧ sourceBound (k+1) a) := by
 rw [sourceBound]
 simp only [sourceNode_ne_zero hp, dite_false, sourceNode_tag ht,
   sourceNode_payload ht, sourceUnpair_pair, Prod.fst, Prod.snd]

theorem sourceBound_encode (p : Formula) (k : Nat) :
 sourceBound k (encodeFormula p) ↔ Bound p k := by
 induction p generalizing k <;> simp only [encodeFormula,Bound]
 · exact sourceBound_zero k
 all_goals rw [sourceBound_node _ _ _ _ (by decide) (by decide)]
 all_goals simp_all

end ZFR
end

section
/-! unit: RuleTranslation (from ProofSources/RuleTranslation.lean) -/
section
namespace ZFR
open C209Soundness

theorem nd_truth (Γ : Context) : ND (.seq Γ (.imp .bot .bot)) :=
  ND.ii (ND.ctx (by simp))

/-- Exact C-MP translation, including the numerical collision Imp(0,0)=0. -/
theorem nd_mp_code {Γ : Context} (a b : Nat)
    (pa : ND (.seq Γ (translateCode id a)))
    (pab : ND (.seq Γ (translateCode id (4*cantor a b)))) :
    ND (.seq Γ (translateCode id b)) := by
  by_cases h : 4*cantor a b = 0
  · have hb := cantor_ge_right a b
    have bz : b = 0 := by omega
    rw [bz, translateCode_zero]
    exact nd_truth Γ
  · rw [translateCode_imp_pos id a b h] at pab
    exact ND.ie pab pa

end ZFR
end

section
/-! unit: PropositionalTemplates (from ProofSources/PropositionalTemplates.lean) -/
section
namespace ZFR
open C209Soundness

theorem nd_imp_code_intro {Γ : Context} (a b : Nat)
    (p : ND (.seq (translateCode id a :: Γ) (translateCode id b))) :
    ND (.seq Γ (translateCode id (4*cantor a b))) := by
  by_cases h : 4*cantor a b = 0
  · rw [h, translateCode_zero]; exact nd_truth Γ
  · rw [translateCode_imp_pos id a b h]; exact ND.ii p

/-- Exact rho8 numerical schema, with no side condition needed for this
propositional tautology. All nested zero-code aliases are handled. -/
theorem nd_rho8_code (Γ : Context) (a d h v : Nat) :
    ND (.seq Γ (translateCode id
      (4*cantor (4*cantor (4*cantor h v) d)
        (4*cantor (4*cantor d h) (4*cantor a h))))) := by
  apply nd_imp_code_intro
  apply nd_imp_code_intro
  apply nd_imp_code_intro
  apply ND.ie (ND.pc _ (translateCode id h) (translateCode id v))
  apply ND.ii
  apply nd_mp_code d h
  · apply nd_mp_code (4*cantor h v) d
    · apply nd_imp_code_intro
      apply ND.ie (a := translateCode id h)
      · exact ND.ctx (by simp)
      · exact ND.ctx (by simp)
    · exact ND.ctx (by simp)
  · exact ND.ctx (by simp)

end ZFR
end

section
/-! unit: QuantifierTemplates (from ProofSources/QuantifierTemplates.lean) -/
section
namespace ZFR

theorem subst_lift_shift (p : Formula) :
    subst 0 (rename (lift Nat.succ) p) = p := by
  unfold subst
  rw [rename_comp]
  have h : substMap 0 ∘ lift Nat.succ = id := by
    funext n; cases n <;> rfl
  rw [h, rename_id]

/-- Universal distribution derived using the source eigenvariable rule.
No validity-to-provability principle or logical axiom has been added. -/
theorem nd_all_distribution (Γ : Context) (p q : Formula) :
    ND (.seq Γ (.imp (.all p) (.imp (.all (.imp p q)) (.all q)))) := by
  apply ND.ii
  apply ND.ii
  apply ND.allI
  have hp : ND (.seq (shiftContext (.all (.imp p q) :: .all p :: Γ)) p) := by
    have h := ND.allE 0 (ND.ctx (Γ := shiftContext (.all (.imp p q) :: .all p :: Γ))
      (a := .all (rename (lift Nat.succ) p)) (by simp [shiftContext, shift, rename]))
    simpa only [subst_lift_shift] using h
  have hi : ND (.seq (shiftContext (.all (.imp p q) :: .all p :: Γ)) (.imp p q)) := by
    have h := ND.allE 0 (ND.ctx (Γ := shiftContext (.all (.imp p q) :: .all p :: Γ))
      (a := .all (rename (lift Nat.succ) (.imp p q))) (by simp [shiftContext, shift, rename]))
    simpa only [subst_lift_shift] using h
  exact ND.ie hi hp

end ZFR
end

section
/-! unit: HeadOneTemplate (from ProofSources/HeadOneTemplate.lean) -/
section
namespace ZFR
open C209Soundness

/-- The exact numerical first C axiom family, directly derived in source ND. -/
theorem nd_head1_code (Γ : Context) (a d h : Nat) :
    ND (.seq Γ (translateCode id
      (4*cantor (4*cantor a d+2)
        (4*cantor (4*cantor (4*cantor a h) d+2) (4*cantor h d+2))))) := by
  by_cases hi : 4*cantor a h = 0
  · have hh := cantor_ge_right a h
    have hz : h = 0 := by omega
    apply nd_imp_code_intro
    apply nd_imp_code_intro
    simp only [hz, translateCode_all, translateCode_zero]
    exact ND.allI (nd_truth _)
  · have hp : 4*cantor (4*cantor (4*cantor a h) d+2) (4*cantor h d+2) ≠ 0 := by
      have := cantor_ge_right (4*cantor (4*cantor a h) d+2) (4*cantor h d+2)
      omega
    have hq : 4*cantor (4*cantor a d+2)
        (4*cantor (4*cantor (4*cantor a h) d+2) (4*cantor h d+2)) ≠ 0 := by
      have := cantor_ge_left (4*cantor a d+2)
        (4*cantor (4*cantor (4*cantor a h) d+2) (4*cantor h d+2))
      omega
    rw [translateCode_imp_pos _ _ _ hq, translateCode_imp_pos _ _ _ hp]
    simp only [translateCode_all, translateCode_imp_pos _ _ _ hi]
    exact nd_all_distribution Γ _ _

end ZFR
end

section
/-! unit: EqualityTemplates (from ProofSources/EqualityTemplates.lean) -/
section
namespace ZFR

/-- Exact zfcRefl and zfcEqElem from zfc_fixed.mm0, not added ND rules. -/
def zfrRefl : Formula := .all (.eq 0 0)
def zfrEqElem : Formula := .all (.all (.all (.all
  (.imp (.eq 3 1) (.imp (.eq 2 0) (.imp (.mem 3 2) (.mem 1 0)))))))

theorem nd_refl_instance {Γ : Context} (h : zfrRefl ∈ Γ) (a : Nat) :
    ND (.seq Γ (.eq a a)) := by
  exact ND.allE a (ND.ctx h)

theorem nd_eqElem_instance {Γ : Context} (h : zfrEqElem ∈ Γ) (a b c d : Nat) :
    ND (.seq Γ (.imp (.eq a c) (.imp (.eq b d) (.imp (.mem a b) (.mem c d))))) := by
  have ht := ND.allE d (ND.allE c (ND.allE b (ND.allE a (ND.ctx h))))
  simpa [zfrEqElem, subst, rename, lift, substMap] using ht

theorem nd_mem_container_eq {Γ : Context}
    (hr : zfrRefl ∈ Γ) (he : zfrEqElem ∈ Γ) (a h d : Nat) :
    ND (.seq Γ (.imp (.eq h d) (.imp (.mem a h) (.mem a d)))) := by
  have ht := nd_eqElem_instance he a h a d
  exact ND.ie ht (nd_refl_instance hr a)

theorem nd_mem_element_eq {Γ : Context}
    (hr : zfrRefl ∈ Γ) (he : zfrEqElem ∈ Γ) (h d a : Nat) :
    ND (.seq Γ (.imp (.mem h d) (.imp (.eq h a) (.mem a d)))) := by
  apply ND.ii
  apply ND.ii
  have ht := nd_eqElem_instance (Γ := .eq h a :: .mem h d :: Γ)
    (by simp [he]) h d a d
  exact ND.ie (ND.ie (ND.ie ht (ND.ctx (by simp)))
    (nd_refl_instance (by simp [hr]) d)) (ND.ctx (by simp))

end ZFR
end

section
/-! unit: FoundationTemplate (from ProofSources/FoundationTemplate.lean) -/
section
namespace ZFR

def zfrSym : Formula := .all (.all (.imp (.eq 1 0) (.eq 0 1)))
def zfrPair : Formula := .all (.all (.ex (.all (.and
 (.imp (.mem 0 1) (.or (.eq 0 3) (.eq 0 2)))
 (.imp (.or (.eq 0 3) (.eq 0 2)) (.mem 0 1))))))
def zfrFoundation : Formula := .all (.imp (.ex (.mem 0 1))
 (.ex (.and (.mem 0 1) (.all (.imp (.mem 0 1) (.imp (.mem 0 2) .bot))))))

def singletonSpec (i s : Nat) : Formula := .all (.and
 (.imp (.mem 0 (s+1)) (.or (.eq 0 (i+1)) (.eq 0 (i+1))))
 (.imp (.or (.eq 0 (i+1)) (.eq 0 (i+1))) (.mem 0 (s+1))))
def minimalSpec (s : Nat) : Formula := .and (.mem 0 (s+1))
 (.all (.imp (.mem 0 1) (.imp (.mem 0 (s+2)) .bot)))

@[simp] theorem shift_zfrRefl : shift zfrRefl = zfrRefl := rfl
@[simp] theorem shift_zfrEqElem : shift zfrEqElem = zfrEqElem := rfl
@[simp] theorem shift_zfrSym : shift zfrSym = zfrSym := rfl
@[simp] theorem shift_zfrPair : shift zfrPair = zfrPair := rfl
@[simp] theorem shift_zfrFoundation : shift zfrFoundation = zfrFoundation := rfl

theorem shifted_member {a : Formula} {Γ : Context} (ha : a ∈ Γ) (h : shift a = a) : a ∈ shiftContext Γ := by
 exact List.mem_map.mpr ⟨a,ha,h⟩

theorem nd_sym_instance {Γ : Context} (h : zfrSym ∈ Γ) (a b : Nat) :
 ND (.seq Γ (.imp (.eq a b) (.eq b a))) := by
 have ht := ND.allE b (ND.allE a (ND.ctx h))
 simpa [zfrSym, subst, rename, lift, substMap] using ht

theorem nd_pair_singleton {Γ : Context} (h : zfrPair ∈ Γ) (i : Nat) :
 ND (.seq Γ (.ex (singletonSpec (i+1) 0))) := by
 have ht := ND.allE i (ND.allE i (ND.ctx h))
 simpa [zfrPair, singletonSpec, subst, rename, lift, substMap, Nat.add_assoc] using ht

theorem nd_foundation_instance {Γ : Context} (h : zfrFoundation ∈ Γ) (s : Nat) :
 ND (.seq Γ (.imp (.ex (.mem 0 (s+1))) (.ex (minimalSpec s)))) := by
 have ht := ND.allE s (ND.ctx h)
 simpa [zfrFoundation, minimalSpec, subst, rename, lift, substMap, Nat.add_assoc] using ht

theorem nd_singleton_instance {Γ : Context} {i s : Nat}
 (h : ND (.seq Γ (singletonSpec i s))) (a : Nat) :
 ND (.seq Γ (.and
 (.imp (.mem a s) (.or (.eq a i) (.eq a i)))
 (.imp (.or (.eq a i) (.eq a i)) (.mem a s)))) := by
 simpa [singletonSpec, subst, rename, lift, substMap] using ND.allE a h

theorem nd_or_self {Γ : Context} {a : Formula} (h : ND (.seq Γ (.or a a))) : ND (.seq Γ a) := by
 exact ND.de h (ND.branchPair (ND.ctx (by simp)) (ND.ctx (by simp)))

theorem nd_weaken_head {Γ : Context} {a b : Formula} (h : ND (.seq Γ a)) : ND (.seq (b::Γ) a) :=
 ND.wk (by intro x hx; simp [hx]) h

theorem shift_singletonSpec (i s : Nat) : shift (singletonSpec i s) = singletonSpec (i+1) (s+1) := by
 simp [singletonSpec, shift, rename, lift, Nat.add_assoc]

theorem nd_shift {Γ : Context} {a : Formula} (h : ND (.seq Γ a)) :
 ND (.seq (shiftContext Γ) (shift a)) := h.rename Nat.succ

theorem nd_singleton_foundation_contra {Γ : Context}
 (hr : zfrRefl ∈ Γ) (he : zfrEqElem ∈ Γ) (hs : zfrSym ∈ Γ)
 (hf : zfrFoundation ∈ Γ) (i s : Nat)
 (hsg : ND (.seq Γ (singletonSpec i s))) (hii : ND (.seq Γ (.mem i i))) :
 ND (.seq Γ .bot) := by
 have his : ND (.seq Γ (.mem i s)) := ND.ie
   (ND.ce2 (nd_singleton_instance hsg i)) (ND.di1 (nd_refl_instance hr i))
 have hn : ND (.seq Γ (.ex (.mem 0 (s+1)))) := by
   simpa [subst, rename, substMap] using
     (ND.exI (a := .mem 0 (s+1)) i (by simpa [subst, rename, substMap] using his))
 have hm := ND.ie (nd_foundation_instance hf s) hn
 apply ND.exE hm
 let Δ := minimalSpec s :: shiftContext Γ
 have hr' : zfrRefl ∈ Δ := List.mem_cons_of_mem _ (shifted_member hr shift_zfrRefl)
 have he' : zfrEqElem ∈ Δ := List.mem_cons_of_mem _ (shifted_member he shift_zfrEqElem)
 have hs' : zfrSym ∈ Δ := List.mem_cons_of_mem _ (shifted_member hs shift_zfrSym)
 have hsg' : ND (.seq Δ (singletonSpec (i+1) (s+1))) := by
   have hh := nd_weaken_head (b := minimalSpec s) (nd_shift hsg)
   simpa only [shift_singletonSpec] using hh
 have hii' : ND (.seq Δ (.mem (i+1) (i+1))) := nd_weaken_head (nd_shift hii)
 have hm' : ND (.seq Δ (minimalSpec s)) := ND.ctx (by simp [Δ])
 have hyS : ND (.seq Δ (.mem 0 (s+1))) := ND.ce1 hm'
 have hyi : ND (.seq Δ (.eq 0 (i+1))) :=
   nd_or_self (ND.ie (ND.ce1 (nd_singleton_instance hsg' 0)) hyS)
 have hiy := ND.ie (nd_sym_instance hs' 0 (i+1)) hyi
 have hiY : ND (.seq Δ (.mem (i+1) 0)) :=
   ND.ie (ND.ie (nd_mem_container_eq hr' he' (i+1) (i+1) 0) hiy) hii'
 have hiS : ND (.seq Δ (.mem (i+1) (s+1))) :=
   ND.ie (ND.ce2 (nd_singleton_instance hsg' (i+1))) (ND.di1 (nd_refl_instance hr' (i+1)))
 have hmin : ND (.seq Δ (.imp (.mem (i+1) 0) (.imp (.mem (i+1) (s+1)) .bot))) := by
   have hh := ND.allE (i+1) (ND.ce2 hm')
   simpa [minimalSpec, subst, rename, lift, substMap, Nat.add_assoc] using hh
 exact ND.ie (ND.ie hmin hiY) hiS

theorem nd_irreflexivity {Γ : Context}
 (hr : zfrRefl ∈ Γ) (he : zfrEqElem ∈ Γ) (hs : zfrSym ∈ Γ)
 (hp : zfrPair ∈ Γ) (hf : zfrFoundation ∈ Γ) (i : Nat) :
 ND (.seq Γ (.imp (.mem i i) .bot)) := by
 apply ND.ii
 let Δ := .mem i i :: Γ
 have hpair : ND (.seq Δ (.ex (singletonSpec (i+1) 0))) :=
   nd_pair_singleton (List.mem_cons_of_mem _ hp) i
 apply ND.exE hpair
 let Θ := singletonSpec (i+1) 0 :: shiftContext Δ
 have hr' : zfrRefl ∈ Θ := List.mem_cons_of_mem _
   (shifted_member (List.mem_cons_of_mem _ hr) shift_zfrRefl)
 have he' : zfrEqElem ∈ Θ := List.mem_cons_of_mem _
   (shifted_member (List.mem_cons_of_mem _ he) shift_zfrEqElem)
 have hs' : zfrSym ∈ Θ := List.mem_cons_of_mem _
   (shifted_member (List.mem_cons_of_mem _ hs) shift_zfrSym)
 have hf' : zfrFoundation ∈ Θ := List.mem_cons_of_mem _
   (shifted_member (List.mem_cons_of_mem _ hf) shift_zfrFoundation)
 have hsg : ND (.seq Θ (singletonSpec (i+1) 0)) := ND.ctx (by simp [Θ])
 have hii : ND (.seq Θ (.mem (i+1) (i+1))) :=
   nd_weaken_head (nd_shift (ND.ctx (Γ := Δ) (a := .mem i i) (by simp [Δ])))
 exact nd_singleton_foundation_contra hr' he' hs' hf' (i+1) 0 hsg hii

end ZFR
end

section
/-! unit: AtomicTranslation (from ProofSources/AtomicTranslation.lean) -/
section
namespace ZFR
open C209Soundness

theorem translateCode_mem (ρ : Nat → Nat) (a b : Nat) :
    translateCode ρ (4*cantor a b+1) = .mem (ρ a) (ρ b) := by
  unfold translateCode
  rw [decodeNat]
  have hn : 4*cantor a b+1 ≠ 0 := by omega
  have hq : (4*cantor a b+1)/4 = cantor a b := by omega
  have ht : (4*cantor a b+1)%4 = 1 := by omega
  simp [hn,hq,ht,unpair_cantor,translate]

theorem translateCode_eq (ρ : Nat → Nat) (a b : Nat) :
    translateCode ρ (4*cantor a b+3) = .eq (ρ a) (ρ b) := by
  unfold translateCode
  rw [decodeNat]
  have hn : 4*cantor a b+3 ≠ 0 := by omega
  have hq : (4*cantor a b+3)/4 = cantor a b := by omega
  have ht : (4*cantor a b+3)%4 = 3 := by omega
  simp [hn,hq,ht,unpair_cantor,translate]
end ZFR
end



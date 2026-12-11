-- Prove2me | Definitions.hex_0a.hex_d2.Def_ZF209Chunk26_g2u
-- name    : ZF209Chunk26_g2u
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T07:42:38.034837+00:00
-- url     : https://prove2.me/theorems/0ad2b013-42da-5f9d-b087-75e74e7d99b2
-- title:
--   ZF209Chunk26_g2u
-- statement:
--   ZF209Chunk26_g2u is a chunk in the ZF209 development, following the published Def_ZF209Chunk25_g2u chunk. It continues the predecessor argument in the cont-26 sequence (context shift natural numbers, sentences, rank hull and source bounds).

module

public import Definitions.hex_81.hex_b7.Def_ZF209Chunk25_g2u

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
/-! unit: ExactContextShiftNat (from ProofSources/ExactContextShiftNat.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZFR.ArithmeticRepresentation

lemma modelSourceContextShift_nat (n : Nat) : modelSourceContextShift n=sourceContextShift n := by
 induction n using Nat.strong_induction_on with
 | h n ih =>
   by_cases hn : n=0
   · subst n
     rw [modelSourceContextShift_zero,sourceContextShift_zero]
   have hp : 0<n := by omega
   have he := (modelList_reconstruct n hp).symm
   have he' : n=sourceCons (modelListHead n) (modelListTail n) := by
     simpa only [modelListCons,modelCantor_nat,sourceCons] using he
   have h := modelSourceContextShift_cons (modelListHead n) (modelListTail n)
   rw [←he,modelSourceShift_nat,ih _ (modelListTail_lt n hp)] at h
   have hc := sourceContextShift_cons (modelListHead n) (modelListTail n)
   rw [←he'] at hc
   rw [hc]
   simpa only [modelListCons,modelCantor_nat,sourceCons] using h

end ZFR.ArithmeticRepresentation
end

section
/-! unit: ExactContextShiftSentences (from ProofSources/ExactContextShiftSentences.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

lemma sourceContextShiftGraph_defined : 𝚺ᴬ₁.DefinedFunction₁ (modelSourceContextShift (M := M)) sourceContextShiftGraph := .mk (by
 intro v
 have hv : v=![v 0,v 1] := by funext i; refine Fin.cases rfl (fun i => ?_) i; exact Fin.cases rfl (fun x => Fin.elim0 x) i
 rw [hv]
 exact sourceContextShiftGraph_eval _ _)

instance modelSourceContextShift_definable : 𝚺ᴬ₁-Function₁ (modelSourceContextShift (M := M)) :=
 sourceContextShiftGraph_defined.to_definable

end ZFR.ArithmeticRepresentation
end

section
/-! unit: RankHullParameterSpecialization (from ProofSources/RankHullParameterSpecialization.lean) -/
section
namespace ZFR

/-- Instantiate the outermost parameter first, preserving all original free
indices below n. This is an actual repeated AllE construction. -/
def restoreParameters : Nat → Formula → Formula
 | 0, a => a
 | n+1, a => restoreParameters n (rename (liftN n (substMap n)) a)

def restoreIndex : Nat → Nat → Nat
 | 0, i => i
 | n+1, i => restoreIndex n (liftN n (substMap n) i)

theorem liftN_index (n : Nat) (σ : Nat → Nat) (i : Nat) :
 liftN n σ i = if i<n then i else n+σ (i-n) := by
 induction n generalizing i with
 | zero => simp [liftN]
 | succ n ih =>
   cases i with
   | zero => simp [liftN, lift]
   | succ i =>
     simp only [liftN, lift, ih]
     split <;> rename_i hi
     · simp [show i+1<n+1 by omega] <;> omega
     · simp [show ¬i+1<n+1 by omega, show i+1-(n+1)=i-n by omega] <;> omega

theorem restoreIndex_eq (n i : Nat) : restoreIndex n i = if i<n then i else i-n := by
 induction n generalizing i with
 | zero => simp [restoreIndex]
 | succ n ih =>
   rw [restoreIndex, ih, liftN_index]
   by_cases hi : i<n
   · simp [hi, show i<n+1 by omega]
   · by_cases he : i=n
     · subst i
       simp [substMap, show ¬n+n<n by omega]
     · have hh : i-n = (i-n-1)+1 := by omega
       rw [if_neg hi, hh, substMap]
       split <;> split <;> omega

theorem restoreParameters_rename (n : Nat) (a : Formula) :
 restoreParameters n a = rename (restoreIndex n) a := by
 induction n generalizing a with
 | zero => exact (rename_id a).symm
 | succ n ih =>
   rw [restoreParameters, ih, rename_comp]
   rfl

theorem restoreParameters_bound (n : Nat) (a : Formula) (h : Bound a n) :
 restoreParameters n a = a := by
 rw [restoreParameters_rename, rename_agree a n h (restoreIndex n) id]
 · exact rename_id a
 · intro i hi; simp [restoreIndex_eq, hi]

theorem nd_restoreParameters {Γ : Context} (n : Nat) (a : Formula)
 (h : ND (.seq Γ (allPrefix n a))) : ND (.seq Γ (restoreParameters n a)) := by
 induction n generalizing a with
 | zero => exact h
 | succ n ih =>
   apply ih
   have hh := ND.allE n h
   simpa only [allPrefix, subst, rename_allPrefix] using hh

theorem nd_declose {Γ : Context} (n : Nat) (a : Formula) (ha : Bound a n)
 (h : ND (.seq Γ (allPrefix n a))) : ND (.seq Γ a) := by
 have hh := nd_restoreParameters n a h
 simpa only [restoreParameters_bound n a ha] using hh

theorem nd_separation_declose {Γ : Context} (n : Nat) (phi : Formula)
 (hphi : Bound phi (n+1)) (hs : separationSchema n phi ∈ Γ) :
 ND (.seq Γ (separationFormula (rename sepIndex phi))) := by
 apply nd_declose n
 · simpa only [Nat.zero_add] using (bound_allPrefix n 0 _).mp (separationSchema_closed n phi hphi)
 · exact ND.ctx hs

theorem nd_replacement_declose {Γ : Context} (n : Nat) (phi : Formula)
 (hphi : Bound phi (n+2)) (hs : replacementSchema n phi ∈ Γ) :
 ND (.seq Γ (replacementFormula (rename repAIndex phi) (rename repBIndex phi) (rename repCIndex phi))) := by
 apply nd_declose n
 · simpa only [Nat.zero_add] using (bound_allPrefix n 0 _).mp (replacementSchema_closed n phi hphi)
 · exact ND.ctx hs

end ZFR
end

section
/-! unit: RankHullEqualLabel (from ProofSources/RankHullEqualLabel.lean) -/
section
namespace ZFR

def separatedSpec (s b : Nat) (phi : Formula) : Formula := .all
 (sourceIff (.mem 0 (b+1)) (.and (.mem 0 (s+1)) phi))

theorem nd_separated_instance {Γ : Context} (s b : Nat) (phi : Formula)
 (h : ND (.seq Γ (separatedSpec s b phi))) (i : Nat) :
 ND (.seq Γ (sourceIff (.mem i b) (.and (.mem i s) (subst i phi)))) := by
 simpa [separatedSpec, sourceIff, subst, rename, lift, substMap] using ND.allE i h

end ZFR
end

section
/-! unit: RankHullParameterizedSingleton (from ProofSources/RankHullParameterizedSingleton.lean) -/
section
namespace ZFR

def bumpPredicate (phi : Formula) := rename (lift Nat.succ) phi

theorem bumpPredicate_comm (phi : Formula) :
 rename (lift (lift Nat.succ)) (bumpPredicate phi) = bumpPredicate (bumpPredicate phi) := by
 simp only [bumpPredicate, rename_comp]
 congr 1
 funext i; cases i <;> rfl

theorem bumpPredicate_subst (phi : Formula) :
 subst 0 (bumpPredicate phi) = phi := by
 simp only [subst, bumpPredicate, rename_comp]
 have he : substMap 0 ∘ lift Nat.succ = id := by funext j; cases j <;> rfl
 rw [he, rename_id]

theorem shift_separationFormula (phi : Formula) :
 shift (separationFormula (rename sepIndex phi)) =
 separationFormula (rename sepIndex (bumpPredicate phi)) := by
 have he : lift (lift (lift Nat.succ)) ∘ sepIndex = sepIndex ∘ lift Nat.succ := by
   funext i; cases i <;> simp [lift,sepIndex,Function.comp_def]
 simp [shift,separationFormula,sourceIff,rename,bumpPredicate,rename_comp,he,lift]

theorem nd_parameterized_separation {Γ : Context} (phi : Formula)
 (hsep : ND (.seq Γ (separationFormula (rename sepIndex phi)))) (s : Nat) :
 ND (.seq Γ (.ex (separatedSpec (s+1) 0 (bumpPredicate phi)))) := by
 have h := ND.allE s hsep
 have he : lift (lift (substMap s)) ∘ sepIndex = lift Nat.succ := by
   funext i; cases i <;> simp [lift,sepIndex,substMap,Function.comp_def, Nat.add_assoc]
 simpa only [separationFormula, sourceIff, separatedSpec, subst, rename,
   rename_comp, he, bumpPredicate, lift, substMap] using h

theorem shift_separatedSpec_general (s b : Nat) (phi : Formula) :
 shift (separatedSpec s b phi) = separatedSpec (s+1) (b+1) (bumpPredicate phi) := by
 simp [shift,separatedSpec,sourceIff,rename,lift,bumpPredicate,Nat.add_assoc]

def parameterizedPointedBody (i : Nat) (phi : Formula) := Formula.and
 (.all (.imp (.mem 0 1) (bumpPredicate phi)))
 (.imp (subst (i+1) (bumpPredicate phi)) (.mem (i+1) 0))

theorem shift_parameterizedPointedEx (i : Nat) (phi : Formula) :
 shift (.ex (parameterizedPointedBody i phi)) =
 .ex (parameterizedPointedBody (i+1) (bumpPredicate phi)) := by
 simp only [shift,parameterizedPointedBody,rename,rename_subst,bumpPredicate_comm]
 simp [lift,Nat.add_assoc]

theorem subst_parameterizedPointedBody (i : Nat) (phi : Formula) :
 subst 0 (parameterizedPointedBody i phi) =
 .and (.all (.imp (.mem 0 1) phi)) (.imp (subst i phi) (.mem i 0)) := by
 have he : rename (lift (substMap 0)) (bumpPredicate phi) = phi := by
   simp only [bumpPredicate, rename_comp]
   have hm : lift (substMap 0) ∘ lift Nat.succ = id := by
     funext j; cases j <;> rfl
   rw [hm, rename_id]
 change rename (substMap 0) (parameterizedPointedBody i phi) = _
 simp only [parameterizedPointedBody,rename,rename_subst,he]
 simp [lift,substMap]

theorem nd_parameterized_singleton {Γ : Context} (n : Nat) (phi : Formula)
 (hphi : Bound phi (n+1)) (hr : zfrRefl ∈ Γ) (hp : zfrPair ∈ Γ)
 (hs : separationSchema n phi ∈ Γ) (i : Nat) :
 ND (.seq Γ (.ex (parameterizedPointedBody i phi))) := by
 have hsep := nd_separation_declose n phi hphi hs
 have hpair := nd_pair_singleton hp i
 apply ND.exE hpair
 let Δ := singletonSpec (i+1) 0 :: shiftContext Γ
 have hr' : zfrRefl ∈ Δ := List.mem_cons_of_mem _ (shifted_member hr shift_zfrRefl)
 have hsg : ND (.seq Δ (singletonSpec (i+1) 0)) := ND.ctx (by simp [Δ])
 have his : ND (.seq Δ (.mem (i+1) 0)) := ND.ie
   (ND.ce2 (nd_singleton_instance hsg (i+1))) (ND.di1 (nd_refl_instance hr' (i+1)))
 have hsep' : ND (.seq Δ (separationFormula (rename sepIndex (bumpPredicate phi)))) := by
   have hh := nd_weaken_head (b := singletonSpec (i+1) 0) (nd_shift hsep)
   simpa only [shift_separationFormula] using hh
 have hse := nd_parameterized_separation (bumpPredicate phi) hsep' 0
 apply ND.exE hse
 let P := bumpPredicate (bumpPredicate phi)
 let Θ := separatedSpec 1 0 P :: shiftContext Δ
 have hspec : ND (.seq Θ (separatedSpec 1 0 P)) := ND.ctx (by simp [Θ])
 have his' : ND (.seq Θ (.mem (i+2) 1)) := by
   simpa [Θ, shift, rename, Nat.add_assoc] using nd_weaken_head (b := separatedSpec 1 0 P) (nd_shift his)
 have hgood : ND (.seq Θ (.all (.imp (.mem 0 1) P))) := by
   apply ND.allI
   apply ND.ii
   have ht : ND (.seq (.mem 0 1 :: shiftContext Θ) (separatedSpec 2 1 (bumpPredicate P))) := by
     have hh := nd_weaken_head (b := .mem 0 1) (nd_shift hspec)
     simpa only [shift_separatedSpec_general] using hh
   have hh := nd_separated_instance 2 1 (bumpPredicate P) ht 0
   have hh' := ND.ce2 (ND.ie (ND.ce1 hh) (ND.ctx (by simp)))
   simpa only [bumpPredicate_subst] using hh'
 have hpoint : ND (.seq Θ (.imp (subst (i+2) P) (.mem (i+2) 0))) := by
   apply ND.ii
   have hh := nd_weaken_head (b := subst (i+2) P)
     (ND.ce2 (nd_separated_instance 1 0 P hspec (i+2)))
   exact ND.ie hh (ND.ci (nd_weaken_head his') (ND.ctx (by simp)))
 have hout : ND (.seq Θ (.ex (parameterizedPointedBody (i+2) P))) := by
   apply ND.exI 0
   rw [subst_parameterizedPointedBody]
   exact ND.ci hgood hpoint
 simpa only [shift_parameterizedPointedEx, Nat.add_assoc] using hout

def parameterizedSeparationContext (n : Nat) (phi : Formula) : Context :=
 [zfrRefl,zfrPair,separationSchema n phi]

theorem parameterizedSeparationContext_closed (n : Nat) (phi : Formula) (hphi : Bound phi (n+1)) :
 ClosedContext (parameterizedSeparationContext n phi) := by
 intro a ha
 simp only [parameterizedSeparationContext,List.mem_cons,List.not_mem_nil,or_false] at ha
 rcases ha with rfl | rfl | rfl
 · simp [zfrRefl, Bound]
 · simp [zfrPair, Bound]
 · exact separationSchema_closed n phi hphi

theorem parameterized_singleton_certificate (n : Nat) (phi : Formula) (hphi : Bound phi (n+1)) (i : Nat) :
 ClosedSeparation (separationSchema n phi) ∧
 ClosedContext (parameterizedSeparationContext n phi) ∧
 ND (.seq (parameterizedSeparationContext n phi) (.ex (parameterizedPointedBody i phi))) := by
 refine ⟨separationSchema_recognized n phi hphi,parameterizedSeparationContext_closed n phi hphi,?_⟩
 exact nd_parameterized_singleton n phi hphi
   (by simp [parameterizedSeparationContext]) (by simp [parameterizedSeparationContext])
   (by simp [parameterizedSeparationContext]) i

end ZFR
end

section
/-! unit: RankHullDiagonalLogic (from ProofSources/RankHullDiagonalLogic.lean) -/
section
namespace ZFR

def bumpN : Nat → Formula → Formula
 | 0, p => p
 | n+1, p => bumpPredicate (bumpN n p)

def diagonalBody (psi : Formula) : Formula := .all (.imp (.mem 0 1)
 (.ex (.and (bumpPredicate psi)
   (.all (.imp (.all (.imp (.mem 0 1) (.mem 0 1)))
     (.all (.imp (bumpN 3 psi) (.ex (.and (bumpN 4 psi) (.mem 0 5))))))))))

theorem nd_vacuous_double (Γ : Context) (A B F : Formula) (h : ND (.seq Γ F)) :
 ND (.seq Γ (.all (.imp A (.all (.imp B (shift (shift F))))))) := by
 apply ND.allI
 apply ND.ii
 apply ND.allI
 apply ND.ii
 exact nd_weaken_head (nd_shift (nd_weaken_head (b := A) (nd_shift h)))

theorem diagonal_witness_subst (psi : Formula) :
 subst 0 (.and (bumpPredicate psi)
   (.all (.imp (.all (.imp (.mem 0 1) (.mem 0 1)))
     (.all (.imp (bumpN 3 psi) (.ex (.and (bumpN 4 psi) (.mem 0 5)))))))) =
 .and psi (.all (.imp (.all (.imp (.mem 0 1) (.mem 0 1)))
   (.all (.imp (bumpN 2 psi) (shift (shift (.ex (.and (bumpPredicate psi) (.mem 0 2))))))))) := by
 unfold subst
 simp only [rename,bumpN,bumpPredicate,shift,rename_comp]
 congr 4
 all_goals try rfl
 · have he : substMap 0 ∘ lift Nat.succ = id := by funext i; cases i <;> rfl
   rw [he,rename_id]
 · congr 1
   · apply congrArg (fun σ => rename σ psi)
     funext i; cases i <;> rfl
   · congr 2
     apply congrArg (fun σ => rename σ psi)
     funext i; cases i <;> rfl


theorem nd_diagonalBody {Γ : Context} (psi : Formula)
 (h : ND (.seq Γ (.all (.imp (.mem 0 1) psi)))) : ND (.seq Γ (diagonalBody psi)) := by
 apply ND.allI
 apply ND.ii
 let Δ := .mem 0 1 :: shiftContext Γ
 have hh : ND (.seq Δ (.all (.imp (.mem 0 2) (bumpPredicate psi)))) :=
   nd_weaken_head (nd_shift h)
 have hp : ND (.seq Δ psi) := by
   have ht := ND.ie (ND.allE 0 hh) (ND.ctx (a := .mem 0 1) (by simp [Δ]))
   change ND (.seq Δ (subst 0 (bumpPredicate psi))) at ht
   simpa only [bumpPredicate_subst] using ht
 have hm : ND (.seq Δ (.mem 0 1)) := ND.ctx (by simp [Δ])
 have he : ND (.seq Δ (.ex (.and (bumpPredicate psi) (.mem 0 2)))) := by
   apply ND.exI 0
   change ND (.seq Δ (.and (subst 0 (bumpPredicate psi)) (.mem 0 1)))
   rw [bumpPredicate_subst]
   exact ND.ci hp hm
 apply ND.exI 0
 rw [diagonal_witness_subst]
 exact ND.ci hp (nd_vacuous_double Δ _ _ _ he)

def diagonalPointedBody (i : Nat) (phi : Formula) := Formula.and
 (diagonalBody (bumpPredicate phi))
 (.imp (subst (i+1) (bumpPredicate phi)) (.mem (i+1) 0))

theorem shift_diagonalPointedEx (i : Nat) (phi : Formula) :
 shift (.ex (diagonalPointedBody i phi)) =
 .ex (diagonalPointedBody (i+1) (bumpPredicate phi)) := by
 simp only [shift,diagonalPointedBody,diagonalBody,rename,rename_subst,bumpN,
   bumpPredicate,rename_comp]
 simp only [Formula.ex.injEq,Formula.and.injEq,Formula.all.injEq,Formula.imp.injEq]
 all_goals repeat constructor
 all_goals repeat constructor
 all_goals repeat constructor
 all_goals repeat constructor
 all_goals repeat constructor
 all_goals repeat constructor
 all_goals repeat constructor
 all_goals repeat constructor
 all_goals try {apply congrArg (fun σ => rename σ phi); funext j; cases j <;> rfl}
 all_goals try {congr 1; apply congrArg (fun σ => rename σ phi); funext j; cases j <;> rfl}

theorem subst_diagonalPointedBody (i : Nat) (phi : Formula) :
 subst 0 (diagonalPointedBody i phi) =
 .and (diagonalBody phi) (.imp (subst i phi) (.mem i 0)) := by
 simp only [subst,diagonalPointedBody,diagonalBody,rename,bumpN,bumpPredicate,rename_comp]
 simp only [Formula.ex.injEq,Formula.and.injEq,Formula.all.injEq,Formula.imp.injEq]
 all_goals repeat constructor
 all_goals repeat constructor
 all_goals repeat constructor
 all_goals repeat constructor
 all_goals repeat constructor
 all_goals repeat constructor
 all_goals repeat constructor
 all_goals repeat constructor
 all_goals try {apply congrArg (fun σ => rename σ phi); funext j; cases j <;> rfl}

theorem nd_pointed_to_diagonal {Γ : Context} (i : Nat) (phi : Formula)
 (h : ND (.seq Γ (.ex (parameterizedPointedBody i phi)))) :
 ND (.seq Γ (.ex (diagonalPointedBody i phi))) := by
 apply ND.exE h
 let Δ := parameterizedPointedBody i phi :: shiftContext Γ
 have hh : ND (.seq Δ (parameterizedPointedBody i phi)) := ND.ctx (by simp [Δ])
 have hd := nd_diagonalBody (bumpPredicate phi) (ND.ce1 hh)
 have hp := ND.ce2 hh
 rw [shift_diagonalPointedEx]
 apply ND.exI 0
 rw [subst_diagonalPointedBody]
 exact ND.ci hd hp

theorem parameterized_diagonal_certificate (n : Nat) (phi : Formula) (hphi : Bound phi (n+1)) (i : Nat) :
 ClosedSeparation (separationSchema n phi) ∧
 ClosedContext (parameterizedSeparationContext n phi) ∧
 ND (.seq (parameterizedSeparationContext n phi) (.ex (diagonalPointedBody i phi))) := by
 obtain ⟨ha,hc,hd⟩ := parameterized_singleton_certificate n phi hphi i
 exact ⟨ha,hc,nd_pointed_to_diagonal i phi hd⟩

end ZFR
end

section
/-! unit: RankHullFiniteParameters (from ProofSources/RankHullFiniteParameters.lean) -/
section
namespace ZFR

def parameterBound : Formula → Nat
 | .bot => 0
 | .mem i j => max i j + 1
 | .eq i j => max i j + 1
 | .and a b => max (parameterBound a) (parameterBound b)
 | .or a b => max (parameterBound a) (parameterBound b)
 | .imp a b => max (parameterBound a) (parameterBound b)
 | .all a => parameterBound a
 | .ex a => parameterBound a

theorem Bound.mono {a : Formula} {n m : Nat} (h : Bound a n) (hnm : n ≤ m) : Bound a m := by
 induction a generalizing n m with
 | bot => trivial
 | mem i j => exact ⟨Nat.lt_of_lt_of_le h.1 hnm,Nat.lt_of_lt_of_le h.2 hnm⟩
 | eq i j => exact ⟨Nat.lt_of_lt_of_le h.1 hnm,Nat.lt_of_lt_of_le h.2 hnm⟩
 | and a b ia ib => exact ⟨ia h.1 hnm,ib h.2 hnm⟩
 | or a b ia ib => exact ⟨ia h.1 hnm,ib h.2 hnm⟩
 | imp a b ia ib => exact ⟨ia h.1 hnm,ib h.2 hnm⟩
 | all a ia => exact ia h (by omega)
 | ex a ia => exact ia h (by omega)

theorem parameterBound_valid (a : Formula) : Bound a (parameterBound a) := by
 induction a with
 | bot => trivial
 | mem i j => simp [Bound,parameterBound] <;> omega
 | eq i j => simp [Bound,parameterBound] <;> omega
 | and a b ia ib => exact ⟨ia.mono (Nat.le_max_left _ _),ib.mono (Nat.le_max_right _ _)⟩
 | or a b ia ib => exact ⟨ia.mono (Nat.le_max_left _ _),ib.mono (Nat.le_max_right _ _)⟩
 | imp a b ia ib => exact ⟨ia.mono (Nat.le_max_left _ _),ib.mono (Nat.le_max_right _ _)⟩
 | all a ia => exact ia.mono (by simp [parameterBound])
 | ex a ia => exact ia.mono (by simp [parameterBound])

theorem all_formula_diagonal_certificate (phi : Formula) (i : Nat) :
 ClosedSeparation (separationSchema (parameterBound phi) phi) ∧
 ClosedContext (parameterizedSeparationContext (parameterBound phi) phi) ∧
 ND (.seq (parameterizedSeparationContext (parameterBound phi) phi)
   (.ex (diagonalPointedBody i phi))) :=
 parameterized_diagonal_certificate (parameterBound phi) phi
   ((parameterBound_valid phi).mono (by omega)) i

end ZFR
end

section
/-! unit: SourceVariableBounds (from ProofSources/SourceVariableBounds.lean) -/
section
namespace ZFR

end ZFR
end

section
/-! unit: SourceFormulaDecode (from ProofSources/SourceFormulaDecode.lean) -/
section
namespace ZFR
open C209Soundness

theorem sourceNode_rebuild (n : Nat) :
 sourceNode (n%8) (unpair (n/8)).1 (unpair (n/8)).2 = n := by
 unfold sourceNode
 rw [unpair_spec]
 omega

theorem sourceWf_exists_formula (n : Nat) (h : sourceWf n) :
 ∃ a : Formula, encodeFormula a = n := by
 induction n using Nat.strongRecOn with
 | ind n ih =>
   by_cases hz : n=0
   · subst n; exact ⟨.bot,rfl⟩
   have hq : n/8<n := Nat.div_lt_self (by omega) (by omega)
   have hl := unpair_left_le (n/8)
   have hr := unpair_right_le (n/8)
   have rebuild := sourceNode_rebuild n
   rw [sourceWf] at h
   simp only [hz, dite_false] at h
   rcases h with (ht|ht) | ⟨ht,ha,hb⟩ | ⟨ht,hb,ha⟩
   · exact ⟨.mem (unpair (n/8)).1 (unpair (n/8)).2, by simpa [encodeFormula,ht] using rebuild⟩
   · exact ⟨.eq (unpair (n/8)).1 (unpair (n/8)).2, by simpa [encodeFormula,ht] using rebuild⟩
   · obtain ⟨a,ea⟩ := ih _ (by omega) ha
     obtain ⟨b,eb⟩ := ih _ (by omega) hb
     rcases ht with ht|ht|ht
     · exact ⟨.and a b, by simpa [encodeFormula,ea,eb,ht] using rebuild⟩
     · exact ⟨.or a b, by simpa [encodeFormula,ea,eb,ht] using rebuild⟩
     · exact ⟨.imp a b, by simpa [encodeFormula,ea,eb,ht] using rebuild⟩
   · obtain ⟨a,ea⟩ := ih _ (by omega) ha
     rcases ht with ht|ht
     · exact ⟨.all a, by simpa [encodeFormula,ea,hb,ht] using rebuild⟩
     · exact ⟨.ex a, by simpa [encodeFormula,ea,hb,ht] using rebuild⟩

end ZFR
end

section
/-! unit: SourceBoundByShift (from ProofSources/SourceBoundByShift.lean) -/
section
namespace ZFR
open C209Soundness

theorem shiftIndex_fixed_iff (k i : Nat) : sourceShiftIndex k i=i ↔ i<k := by
 unfold sourceShiftIndex
 split <;> omega

theorem rename_shift_fixed_iff (a : Formula) (k : Nat) :
 rename (sourceShiftIndex k) a=a ↔ Bound a k := by
 induction a generalizing k with
 | bot => simp [rename,Bound]
 | mem i j => simp [rename,Bound,shiftIndex_fixed_iff]
 | eq i j => simp [rename,Bound,shiftIndex_fixed_iff]
 | and a b ia ib => simp [rename,Bound,ia,ib]
 | or a b ia ib => simp [rename,Bound,ia,ib]
 | imp a b ia ib => simp [rename,Bound,ia,ib]
 | all a ia => simp [rename,Bound,← sourceShiftIndex_lift,ia]
 | ex a ia => simp [rename,Bound,← sourceShiftIndex_lift,ia]

theorem bound_implies_wf (n k : Nat) (h : sourceBound k n) : sourceWf n := by
 induction n using Nat.strongRecOn generalizing k with
 | ind n ih =>
   rw [sourceBound] at h
   rw [sourceWf]
   by_cases hn : n=0
   · simp [hn]
   · simp only [hn,dite_false] at h ⊢
     have hq : n/8<n := Nat.div_lt_self (by omega) (by decide)
     have hl := unpair_left_le (n/8)
     have hr := unpair_right_le (n/8)
     rcases h with ⟨ht,_,_⟩ | ⟨ht,ha,hb⟩ | ⟨ht,hz,ha⟩
     · exact Or.inl ht
     · exact Or.inr (Or.inl ⟨ht,ih _ (by omega) k ha,ih _ (by omega) k hb⟩)
     · exact Or.inr (Or.inr ⟨ht,hz,ih _ (by omega) (k+1) ha⟩)

theorem sourceBound_iff_shift_fixed (k n : Nat) :
 sourceBound k n ↔ sourceWf n ∧ sourceShift k n=n := by
 constructor
 · intro h
   have hw := bound_implies_wf n k h
   refine ⟨hw,?_⟩
   obtain ⟨a,rfl⟩ := sourceWf_exists_formula n hw
   have ha := (sourceBound_encode a k).mp h
   have he := (rename_shift_fixed_iff a k).mpr ha
   exact (sourceTransform_encode sourceShiftIndex sourceShiftIndex_lift k a).trans (congrArg encodeFormula he)
 · rintro ⟨hw,he⟩
   obtain ⟨a,rfl⟩ := sourceWf_exists_formula n hw
   change sourceTransform sourceShiftIndex k (encodeFormula a)=encodeFormula a at he
   rw [sourceTransform_encode sourceShiftIndex sourceShiftIndex_lift] at he
   exact (sourceBound_encode a k).mpr ((rename_shift_fixed_iff a k).mp (encodeFormula_injective he))
end ZFR
end



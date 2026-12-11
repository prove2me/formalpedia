-- Prove2me | Definitions.hex_12.hex_66.Def_ZF209Chunk43_g2u
-- name    : ZF209Chunk43_g2u
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T08:49:41.994406+00:00
-- url     : https://prove2.me/theorems/12660653-1292-5e28-827d-b710c1dcf105
-- title:
--   ZF209Chunk43_g2u
-- statement:
--   ZF209Chunk43_g2u is a chunk in the ZF209 exact-theory development, the 43 successor importing the published Def_ZF209Chunk42_g2u module (public) and Def_ZF209AesopInit. It continues the kernel, codes, connectives, model and halting machinery required for the 209-stage construction.

module

public import Definitions.hex_7e.hex_d6.Def_ZF209AesopInit
public import Definitions.hex_0c.hex_b3.Def_ZF209Chunk42_g2u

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
/-! unit: Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Term.Functions (from Vendor/Foundation/FirstOrder/Arithmetic/Bootstrapping/Syntax/Term/Functions.lean) -/


section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
namespace FFL.FirstOrder.Arithmetic.Bootstrapping

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

section

variable {L : Language} [L.Encodable] [L.LORDefinable]

namespace TermSubst

def blueprint : Language.TermRec.Blueprint 1 where
  bvar := .mkSigma (nthDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))))
  fvar := .mkSigma (qqFvarDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![]))))
  func := .mkSigma (qqFuncDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> (![]))))))

omit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
theorem liftSwapArguments (φ : 𝚺ᴬ₁.Semisentence 3) (f : V → V → V)
    (h : 𝚺ᴬ₁-Function₂ f via φ) :
    𝚺ᴬ₁.DefinedFunction (fun (v : Fin 2 → V) => f (v 1) (v 0))
      (.mkSigma (φ ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))))) := .mk fun v => by
  simp only [Bounding.HierarchySymbol.Semiformula.val_mkSigma, Semiformula.eval_substs]
  exact h.iff

noncomputable def construction : Language.TermRec.Construction V blueprint where
  bvar (param z)        := (param 1).[z]
  fvar (_     x)        := ^&x
  func (_     k f _ v') := ^func k f v'
  bvar_defined := liftSwapArguments nthDef nth nth_defined
  fvar_defined := .mk fun v ↦ by simp [blueprint]
  func_defined := .mk fun v ↦ by simp [blueprint]

end TermSubst

section termSubst

open TermSubst

variable (L)

noncomputable def termSubst (w t : V) : V := construction.result L ![w] t

noncomputable def termSubstVec (k w v : V) : V := construction.resultVec L ![w] k v

noncomputable def termSubstGraph : 𝚺ᴬ₁.Semisentence 3 :=
  (blueprint.result L).rew <| Rew.subst ![#0, #2, #1]

noncomputable def termSubstVecGraph : 𝚺ᴬ₁.Semisentence 4 :=
  (blueprint.resultVec L).rew <| Rew.subst ![#0, #1, #3, #2]

variable {L}

variable {n m w : V}

@[simp] lemma termSubst_bvar (z) :
    termSubst L w ^#z = w.[z] := by simp [termSubst, construction]

@[simp] lemma termSubst_fvar (x) :
    termSubst L w ^&x = ^&x := by simp [termSubst, construction]

@[simp] lemma termSubst_func {k f v} (hkf : L.IsFunc k f) (hv : IsUTermVec L k v) :
    termSubst L w (^func k f v) = ^func k f (termSubstVec L k w v) := by
  simp [termSubst, construction, hkf, hv]; rfl

section

instance termSubst.defined : 𝚺ᴬ₁-Function₂ termSubst (V := V) L via termSubstGraph L :=
  .mk fun v ↦ by
    simpa [termSubstGraph, termSubst, Matrix.constant_eq_singleton, Matrix.comp_vecCons']
      using construction.result_defined.defined ![v 0, v 2, v 1]

instance termSubst.definable : 𝚺ᴬ₁-Function₂ termSubst (V := V) L := termSubst.defined.to_definable

instance termSubst.definable' (Γ k) : Γᴬ_[k + 1]-Function₂ termSubst (V := V) L :=
  termSubst.definable.of_sigmaOne

instance termSubstVec.defined : 𝚺ᴬ₁-Function₃ termSubstVec (V := V) L via termSubstVecGraph L :=
  .mk fun v ↦ by
    simpa [termSubstVecGraph, termSubstVec, Matrix.constant_eq_singleton, Matrix.comp_vecCons']
      using construction.resultVec_defined.defined ![v 0, v 1, v 3, v 2]

instance termSubstVec.definable : 𝚺ᴬ₁-Function₃ termSubstVec (V := V) L :=
  termSubstVec.defined.to_definable

instance termSubstVec.definable' (Γ i) : Γᴬ_[i + 1]-Function₃ termSubstVec (V := V) L :=
  termSubstVec.definable.of_sigmaOne

end

@[simp] lemma len_termSubstVec {k ts : V} (hts : IsUTermVec L k ts) :
    len (termSubstVec L k w ts) = k := construction.resultVec_lh L _ hts

@[simp] lemma nth_termSubstVec {k ts i : V} (hts : IsUTermVec L k ts) (hi : i < k) :
    (termSubstVec L k w ts).[i] = termSubst L w ts.[i] :=
  construction.nth_resultVec L _ hts hi

@[simp] lemma termSubstVec_nil (w : V) : termSubstVec L 0 w 0 = 0 := construction.resultVec_nil L _

lemma termSubstVec_cons {k t ts : V} (ht : IsUTerm L t) (hts : IsUTermVec L k ts) :
    termSubstVec L (k + 1) w (t ∷ ts) = termSubst L w t ∷ termSubstVec L k w ts :=
  construction.resultVec_cons L ![w] hts ht

@[simp] lemma termSubstVec_cons₁ {t : V} (ht : IsUTerm L t) :
    termSubstVec L 1 w (adjoin (t) (0)) = (adjoin (termSubst L w t) (0)) := by
  rw [show (1 : V) = 0 + 1  by simp, termSubstVec_cons] <;> simp [*]

@[simp] lemma termSubstVec_cons₂ {t₁ t₂ : V} (ht₁ : IsUTerm L t₁) (ht₂ : IsUTerm L t₂) :
    termSubstVec L 2 w (adjoin (t₁) ((adjoin (t₂) (0)))) = (adjoin (termSubst L w t₁) ((adjoin (termSubst L w t₂) (0)))) := by
  rw [show (2 : V) = 0 + 1 + 1  by simp [one_add_one_eq_two], termSubstVec_cons] <;> simp [*]

@[simp] lemma IsSemitermVec.termSubst {t} (hw : IsSemitermVec L n m w) (ht : IsSemiterm L n t) :
    IsSemiterm L m (termSubst L w t) := by
  apply IsSemiterm.induction 𝚺 ?_ ?_ ?_ ?_ t ht
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  · intro z hz; simpa using hw.nth hz
  · intro x; simp
  · intro k f v hkf hv ih
    simp only [hkf, hv.isUTerm, termSubst_func, IsSemiterm.func, true_and]
    exact IsSemitermVec.iff.mpr
      ⟨by simp [hv.isUTerm], fun i hi ↦ by rw [nth_termSubstVec hv.isUTerm hi]; exact ih i hi⟩

@[simp] lemma IsUTermVec.termSubst {t} (hw : IsUTermVec L n w) (ht : IsSemiterm L n t) :
    IsUTerm L (termSubst L w t) :=
  IsSemitermVec.termSubst hw.isSemitermVec ht |>.isUTerm

@[simp] lemma IsSemitermVec.termSubstVec {k n m v}
    (hw : IsSemitermVec L n m w) (hv : IsSemitermVec L k n v) :
    IsSemitermVec L k m (termSubstVec L k w v) :=
  IsSemitermVec.iff.mpr
    ⟨by simp [hv.isUTerm], fun i hi ↦ by
      rw [nth_termSubstVec hv.isUTerm hi]; exact hw.termSubst (hv.nth hi)⟩

@[simp] lemma substs_nil {t : V} (ht : IsSemiterm L 0 t) : termSubst L 0 t = t := by
  apply IsSemiterm.induction 𝚺 ?_ ?_ ?_ ?_ t ht
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  · intro z; simp
  · intro x; simp
  · intro k f v hf hv ih
    simp only [hf, hv.isUTerm, termSubst_func, qqFunc_inj, true_and]
    apply nth_ext' k (by simp [hv.isUTerm]) (by simp [hv.lh])
    intro i hi
    simp [nth_termSubstVec hv.isUTerm hi, ih i hi]

lemma termSubst_termSubst {l n w v t : V} (hv : IsSemitermVec L l n v) (ht : IsSemiterm L l t) :
    termSubst L w (termSubst L v t) = termSubst L (termSubstVec L l w v) t := by
  apply IsSemiterm.induction 𝚺 ?_ ?_ ?_ ?_ t ht
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  · intro z hz
    rw [termSubst_bvar z, termSubst_bvar z, nth_termSubstVec hv.isUTerm hz]
  · intro x; simp
  · intro k f ts hf hts ih
    rw [termSubst_func hf hts.isUTerm,
      termSubst_func hf (hv.termSubstVec hts).isUTerm,
      termSubst_func hf hts.isUTerm]
    simp only [qqFunc_inj, true_and]
    apply nth_ext' k (by rw [len_termSubstVec (hv.termSubstVec hts).isUTerm])
      (by rw [len_termSubstVec hts.isUTerm])
    intro i hi
    rw [nth_termSubstVec (hv.termSubstVec hts).isUTerm hi,
      nth_termSubstVec hts.isUTerm hi, nth_termSubstVec hts.isUTerm hi, ih i hi]

lemma termSubst_eq_self {n w t : V} (ht : IsSemiterm L n t) (H : ∀ i < n, w.[i] = ^#i) :
    termSubst L w t = t := by
  apply IsSemiterm.induction 𝚺 ?_ ?_ ?_ ?_ t ht
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  · intro z hz; simp [hz, H]
  · intro x; simp
  · intro k f v hf hv ih
    rw [termSubst_func hf hv.isUTerm]
    simp only [qqFunc_inj, true_and]
    apply nth_ext' k (by rw [len_termSubstVec hv.isUTerm]) (by simp [hv.lh])
    intro i hi
    rw [nth_termSubstVec hv.isUTerm hi, ih i hi]

end termSubst

namespace TermShift

def blueprint : Language.TermRec.Blueprint 0 where
  bvar := .mkSigma (qqBvarDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![]))))
  fvar := .mkSigma (qqFvarDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((Semiterm.Operator.Add.add.operator ![(FFL.FirstOrder.Semiterm.bvar 1), (FFL.FirstOrder.Semiterm.numeral 1)]) :> (![]))))
  func := .mkSigma (qqFuncDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> (![]))))))

noncomputable def construction : Language.TermRec.Construction V blueprint where
  bvar (_ z)        := ^#z
  fvar (_ x)        := ^&(x + 1)
  func (_ k f _ v') := ^func k f v'
  bvar_defined := .mk fun v ↦ by simp [blueprint]
  fvar_defined := .mk fun v ↦ by simp [blueprint]
  func_defined := .mk fun v ↦ by simp [blueprint]

end TermShift

section termShift

open TermShift

variable (L)

noncomputable def termShift (t : V) : V := construction.result L ![] t

noncomputable def termShiftVec (k v : V) : V := construction.resultVec L ![] k v

noncomputable def termShiftGraph : 𝚺ᴬ₁.Semisentence 2 := blueprint.result L

noncomputable def termShiftVecGraph : 𝚺ᴬ₁.Semisentence 3 := blueprint.resultVec L

variable {L}

variable {n : V}

@[simp] lemma termShift_bvar (z : V) :
    termShift L ^#z = ^#z := by simp [termShift, construction]

@[simp] lemma termShift_fvar (x : V) :
    termShift L ^&x = ^&(x + 1) := by simp [termShift, construction]

@[simp] lemma termShift_func {k f v : V} (hkf : L.IsFunc k f) (hv : IsUTermVec L k v) :
    termShift L (^func k f v) = ^func k f (termShiftVec L k v) := by
  simp [termShift, construction, hkf, hv]; rfl

section

instance termShift.defined : 𝚺ᴬ₁-Function₁ termShift (V := V) L via termShiftGraph L :=
  .mk fun v ↦ by simpa [termShiftGraph, termShift] using! construction.result_defined.defined v

instance termShift.definable : 𝚺ᴬ₁-Function₁ termShift (V := V) L := termShift.defined.to_definable

instance termShift.definable' (Γ i) : Γᴬ_[i + 1]-Function₁ termShift (V := V) L :=
  termShift.definable.of_sigmaOne

instance termShiftVec.defined : 𝚺ᴬ₁-Function₂ termShiftVec (V := V) L via termShiftVecGraph L :=
  .mk fun v ↦ by
    simpa [termShiftVecGraph, termShiftVec] using! construction.resultVec_defined.defined v

instance termShiftVec.definable : 𝚺ᴬ₁-Function₂ termShiftVec (V := V) L :=
  termShiftVec.defined.to_definable

instance termShiftVec.definable' (Γ i) : Γᴬ_[i + 1]-Function₂ termShiftVec (V := V) L :=
  termShiftVec.definable.of_sigmaOne

end

@[simp] lemma len_termShiftVec {k ts : V} (hts : IsUTermVec L k ts) :
    len (termShiftVec L k ts) = k := construction.resultVec_lh L _ hts

@[simp] lemma nth_termShiftVec {k ts i : V} (hts : IsUTermVec L k ts) (hi : i < k) :
    (termShiftVec L k ts).[i] = termShift L ts.[i] := construction.nth_resultVec L _ hts hi

@[simp] lemma termShiftVec_nil : termShiftVec (V := V) L 0 0 = 0 := construction.resultVec_nil L ![]

lemma termShiftVec_cons {k t ts : V} (ht : IsUTerm L t) (hts : IsUTermVec L k ts) :
    termShiftVec L (k + 1) (t ∷ ts) = termShift L t ∷ termShiftVec L k ts :=
  construction.resultVec_cons L ![] hts ht

@[simp] lemma termShiftVec_cons₁ {t₁ : V} (ht₁ : IsUTerm L t₁) :
    termShiftVec L 1 ((adjoin (t₁) (0)) : V) = (adjoin (termShift L t₁) (0)) := by
  rw [show (1 : V) = 0 + 1  by simp, termShiftVec_cons] <;> simp [*]

@[simp] lemma termShiftVec_cons₂ {t₁ t₂ : V} (ht₁ : IsUTerm L t₁) (ht₂ : IsUTerm L t₂) :
    termShiftVec L 2 ((adjoin (t₁) ((adjoin (t₂) (0)))) : V) = (adjoin (termShift L t₁) ((adjoin (termShift L t₂) (0)))) := by
  rw [show (2 : V) = 0 + 1 + 1  by simp [one_add_one_eq_two], termShiftVec_cons] <;> simp [ht₁, ht₂]

@[simp] lemma IsUTerm.termShift {t} (ht : IsUTerm L t) : IsUTerm L (termShift L t : V) := by
  apply IsUTerm.induction 𝚺 ?_ ?_ ?_ ?_ t ht
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  · intro z; simp
  · intro x; simp
  · intro k f v hkf hv ih;
    simp only [hkf, hv, termShift_func, func_iff, true_and]
    exact ⟨by simp [hv], by intro i hi; rw [nth_termShiftVec hv hi]; exact ih i hi⟩

@[simp] lemma IsSemiterm.termShift {t : V} (ht : IsSemiterm L n t) :
    IsSemiterm L n (termShift L t) := by
  apply IsSemiterm.induction 𝚺 ?_ ?_ ?_ ?_ t ht
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  · intro z hz; simp [hz]
  · intro x; simp
  · intro k f v hkf hv ih;
    simp only [hkf, hv.isUTerm, termShift_func, func, true_and]
    refine IsSemitermVec.iff.mpr ⟨?_, ?_⟩
    · simp [termShiftVec, hv.isUTerm]
    · intro i hi
      rw [nth_termShiftVec hv.isUTerm hi]
      exact ih i hi

@[simp] lemma IsUTermVec.termShiftVec {k v : V} (hv : IsUTermVec L k v) :
    IsUTermVec L k (termShiftVec L k v) :=
    ⟨by simp [hv], fun i hi ↦ by rw [nth_termShiftVec hv hi]; exact (hv.nth hi).termShift⟩

@[simp] lemma IsSemitermVec.termShiftVec {k n v : V} (hv : IsSemitermVec L k n v) :
    IsSemitermVec L k n (termShiftVec L k v) :=
  IsSemitermVec.iff.mpr
    ⟨by simp [hv.isUTerm], fun i hi ↦ by
      rw [nth_termShiftVec hv.isUTerm hi]; exact (hv.nth hi).termShift⟩

@[simp] lemma IsUTerm.termBVtermShift {t : V} (ht : IsUTerm L t) :
    termBV L (Bootstrapping.termShift L t) = termBV L t := by
  apply IsUTerm.induction 𝚺 ?_ ?_ ?_ ?_ t ht
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  · simp
  · simp
  · intro k f v hf hv ih
    rw [termShift_func hf hv,
      termBV_func hf hv.termShiftVec,
      termBV_func hf hv]
    congr 1
    apply nth_ext' k (by simp [*]) (by simp [*])
    intro i hi
    simp [*]

@[simp] lemma IsUTermVec.termBVVectermShiftVec {k v : V} (hv : IsUTermVec L k v) :
    termBVVec L k (Bootstrapping.termShiftVec L k v) = termBVVec L k v := by
  apply nth_ext' k (by simp [*]) (by simp [*])
  intro i hi
  simp [*, IsUTerm.termBVtermShift (hv.nth hi)]

end termShift

namespace TermBShift

def blueprint : Language.TermRec.Blueprint 0 where
  bvar := .mkSigma (qqBvarDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((Semiterm.Operator.Add.add.operator ![(FFL.FirstOrder.Semiterm.bvar 1), (FFL.FirstOrder.Semiterm.numeral 1)]) :> (![]))))
  fvar := .mkSigma (qqFvarDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![]))))
  func := .mkSigma (qqFuncDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> (![]))))))

noncomputable def construction : Language.TermRec.Construction V blueprint where
  bvar (_ z)        := ^#(z + 1)
  fvar (_ x)        := ^&x
  func (_ k f _ v') := ^func k f v'
  bvar_defined := .mk fun v ↦ by simp [blueprint]
  fvar_defined := .mk fun v ↦ by simp [blueprint]
  func_defined := .mk fun v ↦ by simp [blueprint]

end TermBShift

section termBShift

open TermBShift

variable (L)

noncomputable def termBShift (t : V) : V := construction.result L ![] t

noncomputable def termBShiftVec (k v : V) : V := construction.resultVec L ![] k v

noncomputable def termBShiftGraph : 𝚺ᴬ₁.Semisentence 2 := blueprint.result L

noncomputable def termBShiftVecGraph : 𝚺ᴬ₁.Semisentence 3 := blueprint.resultVec L

variable {L}

@[simp] lemma termBShift_bvar (z : V) :
    termBShift L ^#z = ^#(z + 1) := by simp [termBShift, construction]

@[simp] lemma termBShift_fvar (x : V) :
    termBShift L ^&x = ^&x := by simp [termBShift, construction]

@[simp] lemma termBShift_func {k f v : V} (hkf : L.IsFunc k f) (hv : IsUTermVec L k v) :
    termBShift L (^func k f v) = ^func k f (termBShiftVec L k v) := by
  simp [termBShift, construction, hkf, hv]; rfl

section

instance termBShift.defined : 𝚺ᴬ₁-Function₁ termBShift (V := V) L via termBShiftGraph L :=
  .mk fun v ↦ by simpa using! construction.result_defined.defined v

instance termBShift.definable : 𝚺ᴬ₁-Function₁ termBShift (V := V) L :=
  termBShift.defined.to_definable

instance termBShift.definable' (Γ i) : Γᴬ_[i + 1]-Function₁ termBShift (V := V) L :=
  termBShift.definable.of_sigmaOne

instance termBShiftVec.defined : 𝚺ᴬ₁-Function₂ termBShiftVec (V := V) L via termBShiftVecGraph L :=
  .mk fun v ↦ by simpa using! construction.resultVec_defined.defined v

instance termBShiftVec.definable : 𝚺ᴬ₁-Function₂ termBShiftVec (V := V) L :=
  termBShiftVec.defined.to_definable

instance termBShiftVec.definable' (Γ i) : Γᴬ_[i + 1]-Function₂ termBShiftVec (V := V) L :=
  termBShiftVec.definable.of_sigmaOne

end

@[simp] lemma len_termBShiftVec {k ts : V} (hts : IsUTermVec L k ts) :
    len (termBShiftVec L k ts) = k := construction.resultVec_lh L _ hts

@[simp] lemma nth_termBShiftVec {k ts i : V} (hts : IsUTermVec L k ts) (hi : i < k) :
    (termBShiftVec L k ts).[i] = termBShift L ts.[i] :=
  construction.nth_resultVec L _ hts hi

@[simp] lemma termBShiftVec_nil : termBShiftVec (V := V) L 0 0 = 0 :=
  construction.resultVec_nil L ![]

lemma termBShiftVec_cons {k t ts : V} (ht : IsUTerm L t) (hts : IsUTermVec L k ts) :
    termBShiftVec L (k + 1) (t ∷ ts) = termBShift L t ∷ termBShiftVec L k ts :=
  construction.resultVec_cons L ![] hts ht

@[simp] lemma termBShiftVec_cons₁ {t₁ : V} (ht₁ : IsUTerm L t₁) :
    termBShiftVec L 1 ((adjoin (t₁) (0)) : V) = (adjoin (termBShift L t₁) (0)) := by
  rw [show (1 : V) = 0 + 1  by simp, termBShiftVec_cons] <;> simp [*]

@[simp] lemma termBShiftVec_cons₂ {t₁ t₂ : V} (ht₁ : IsUTerm L t₁) (ht₂ : IsUTerm L t₂) :
    termBShiftVec L 2 ((adjoin (t₁) ((adjoin (t₂) (0)))) : V) = (adjoin (termBShift L t₁) ((adjoin (termBShift L t₂) (0)))) := by
  rw [show (2 : V) = 0 + 1 + 1  by simp [one_add_one_eq_two], termBShiftVec_cons] <;> simp [*]

@[simp] lemma IsSemiterm.termBShift {n t : V} (ht : IsSemiterm L n t) :
    IsSemiterm L (n + 1) (termBShift L t) := by
  apply IsSemiterm.induction 𝚺 ?_ ?_ ?_ ?_ t ht
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  · intro z hz; simp [hz]
  · intro x; simp
  · intro k f v hkf hv ih;
    simp only [hkf, hv.isUTerm, termBShift_func, func, true_and]
    refine IsSemitermVec.iff.mpr ⟨?_, ?_⟩
    · simp [hv.isUTerm]
    · intro i hi
      rw [nth_termBShiftVec hv.isUTerm hi]
      exact ih i hi

@[simp] lemma IsSemitermVec.termBShiftVec {k n v : V} (hv : IsSemitermVec L k n v) :
    IsSemitermVec L k (n + 1) (termBShiftVec L k v) :=
  IsSemitermVec.iff.mpr
  ⟨by simp [hv.isUTerm], fun i hi ↦ by
    rw [nth_termBShiftVec hv.isUTerm hi]; exact (hv.nth hi).termBShift⟩

lemma termBShift_termShift {n t : V} (ht : IsSemiterm L n t) :
    termBShift L (termShift L t) = termShift L (termBShift L t) := by
  apply IsSemiterm.induction 𝚺 ?_ ?_ ?_ ?_ t ht
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  · intro z hz; simp
  · intro x; simp
  · intro k f v hkf hv ih
    rw [termShift_func hkf hv.isUTerm,
      termBShift_func hkf hv.termShiftVec.isUTerm,
      termBShift_func hkf hv.isUTerm,
      termShift_func hkf hv.termBShiftVec.isUTerm]
    simp only [qqFunc_inj, true_and]
    apply nth_ext' k
      (by rw [len_termBShiftVec hv.termShiftVec.isUTerm])
      (by rw [len_termShiftVec hv.termBShiftVec.isUTerm])
    intro i hi
    rw [nth_termBShiftVec hv.termShiftVec.isUTerm hi, nth_termShiftVec hv.isUTerm hi,
      nth_termShiftVec hv.termBShiftVec.isUTerm hi, nth_termBShiftVec hv.isUTerm hi, ih i hi]

lemma le_termBShift {t : V} (ht : IsUTerm L t) : t ≤ termBShift L t := by
  apply IsUTerm.induction 𝚺 (P := fun t ↦ t ≤ termBShift L t) ?_ ?_ ?_ ?_ t ht
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  · intro z
    rw [termBShift_bvar]
    simp only [qqBvar]
    exact add_le_add (pair_le_pair_right (0 : V) le_self_add) (le_refl 1)
  · intro x; simp
  · intro k f v hf hv ih
    rw [termBShift_func hf hv]
    have hvle : v ≤ termBShiftVec L k v := by
      apply le_of_nth_le_nth
      · rw [len_termBShiftVec hv]; exact hv.1.symm
      · intro i hi
        rw [← hv.1] at hi
        rw [nth_termBShiftVec hv hi]
        exact ih i hi
    simp only [qqFunc]
    exact add_le_add
      (pair_le_pair_right 2 (pair_le_pair_right k (pair_le_pair_right f hvle))) (le_refl 1)

lemma IsUTerm.termBShift {t : V} (ht : IsUTerm L t) : IsUTerm L (termBShift L t) :=
  (ht.isSemiterm.termBShift).isUTerm

lemma IsUTermVec.termBShiftVec {k v : V} (hv : IsUTermVec L k v) :
    IsUTermVec L k (termBShiftVec L k v) :=
  ⟨(len_termBShiftVec hv).symm, fun i hi ↦ by
    rw [nth_termBShiftVec hv hi]; exact (hv.nth hi).termBShift⟩

lemma termBV_termBShift_le {t : V} (ht : IsUTerm L t) (m : V) :
    termBV L (termBShift L t) ≤ m + 1 ↔ termBV L t ≤ m := by
  apply IsUTerm.induction 𝚺 (P := fun t ↦ termBV L (termBShift L t) ≤ m + 1 ↔ termBV L t ≤ m)
    ?_ ?_ ?_ ?_ t ht
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  · intro z; simp only [termBShift_bvar, termBV_bvar]; exact add_le_add_iff_right 1
  · intro x; simp only [termBShift_fvar, termBV_fvar]; exact iff_of_true zero_le zero_le
  · intro k f v hf hv ih
    rw [termBShift_func hf hv, termBV_func hf hv.termBShiftVec, termBV_func hf hv,
      listMaxss_le_iff, listMaxss_le_iff]
    constructor
    · intro H i hi
      rw [len_termBVVec hv] at hi
      rw [nth_termBVVec hv hi, ← ih i hi]
      have := H i (by rw [len_termBVVec hv.termBShiftVec]; exact hi)
      rwa [nth_termBVVec hv.termBShiftVec hi, nth_termBShiftVec hv hi] at this
    · intro H i hi
      rw [len_termBVVec hv.termBShiftVec] at hi
      rw [nth_termBVVec hv.termBShiftVec hi, nth_termBShiftVec hv hi, ih i hi]
      have := H i (by rw [len_termBVVec hv]; exact hi)
      rwa [nth_termBVVec hv hi] at this

end termBShift

/-
namespace TermFreeAt

def blueprint : Language.TermRec.Blueprint 1 where
  bvar := .mkSigma (@HWedge.hWedge _ _ _ Wedge.instHWedge (@HArrow.hArrow _ _ _ Arrow.instHArrow (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.LT.lt ![(FFL.FirstOrder.Semiterm.bvar 1), (FFL.FirstOrder.Semiterm.bvar 2)]) (qqBvarDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![]))))) (@HArrow.hArrow _ _ _ Arrow.instHArrow (@HTilde.hTilde _ _ Tilde.instHTilde (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.LT.lt ![(FFL.FirstOrder.Semiterm.bvar 1), (FFL.FirstOrder.Semiterm.bvar 2)])) (qqFvarDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.numeral 0) :> (![]))))))
  fvar := .mkSigma (qqFvarDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((Semiterm.Operator.Add.add.operator ![(FFL.FirstOrder.Semiterm.bvar 1), (FFL.FirstOrder.Semiterm.numeral 1)]) :> (![]))))
  func := .mkSigma (qqFuncDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> (![]))))))

noncomputable def construction : Language.TermRec.Construction V blueprint where
  bvar param z        := if z < param 0 then ^#z else ^&0
  fvar param x        := ^&(x + 1)
  func param k f _ v' := ^func k f v'
  bvar_defined := by
    intro v
    by_cases C : v 1 < v 2 <;> simp [blueprint, C]
  fvar_defined := by intro v; simp [blueprint]
  func_defined := by intro v; simp [blueprint]

end TermFreeAt

section termFreeAt

open TermFreeAt

variable (L)

noncomputable def termFreeAt (m t : V) : V := construction.result L ![m] t

noncomputable def termFreeAtVec (m k v : V) : V := construction.resultVec L ![m] k v

def termFreeAtGraph : 𝚺ᴬ₁.Semisentence 3 := (blueprint.result L).rew <| Rew.subst ![#0, #2, #1]

def termFreeAtVecGraph : 𝚺ᴬ₁.Semisentence 4 :=
  (blueprint.resultVec L).rew <| Rew.subst ![#0, #1, #3, #2]

variable {L}

@[simp] lemma termFreeAt_bvar (m z : V) :
    termFreeAt L m ^#z = if z < m then ^#z else ^&0 := by simp [termFreeAt, construction]

@[simp] lemma termFreeAt_fvar (m x : V) :
    termFreeAt L m ^&x = ^&(x + 1) := by simp [termFreeAt, construction]

@[simp] lemma termFreeAt_func {m k f v : V} (hkf : L.IsFunc k f) (hv : IsUTermVec L k v) :
    termFreeAt L m (^func k f v) = ^func k f (termFreeAtVec L m k v) := by
  simp [termFreeAt, construction, hkf, hv]; rfl

section

lemma termFreeAt.defined : 𝚺ᴬ₁-Function₂[V] termFreeAt L via termFreeAtGraph L := by
  intro v
  simpa [termFreeAtGraph, termFreeAt, Matrix.constant_eq_singleton, Matrix.comp_vecCons']
    using construction.result_defined (L := L) ![v 0, v 2, v 1]

end

end termFreeAt
-/
variable (L)

noncomputable def qVec (w : V) : V := ^#0 ∷ termBShiftVec L (len w) w

noncomputable def qVecGraph : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (lenDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 2) :> (![])))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((termBShiftVecGraph L) ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 1) :> ((Semiterm.bvar 3) :> (![]))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (qqBvarDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.numeral 0) :> (![])))) (adjoinDef ⇜ ((Semiterm.bvar 3) :> ((Semiterm.bvar 0) :> ((Semiterm.bvar 1) :> (![])))))))))))

variable {L}

section

instance qVec.defined : 𝚺ᴬ₁-Function₁[V] qVec L via qVecGraph L :=
  .mk fun v ↦ by simp [qVecGraph]; rfl

instance qVec.definable : 𝚺ᴬ₁-Function₁[V] qVec L := qVec.defined.to_definable

instance qVec.definable' (Γ m) : Γᴬ_[m + 1]-Function₁[V] qVec L := qVec.definable.of_sigmaOne

end

@[simp] lemma len_qVec {k w : V} (h : IsUTermVec L k w) : len (qVec L w) = k + 1 := by
  rcases h.lh; simp [qVec, h]

lemma IsSemitermVec.qVec {k n w : V} (h : IsSemitermVec L k n w) :
    IsSemitermVec L (k + 1) (n + 1) (qVec L w) := by
  rcases h.lh
  refine IsSemitermVec.iff.mpr ⟨?_, ?_⟩
  · simp [h.isUTerm, Bootstrapping.qVec]
  · intro i hi
    rcases zero_or_succ i with (rfl | ⟨i, rfl⟩)
    · simp [Bootstrapping.qVec]
    · simpa [Bootstrapping.qVec, nth_termBShiftVec h.isUTerm (by simpa using hi)] using
        h.nth (by simpa using hi) |>.termBShift

lemma substs_cons_bShift {n u t w : V} (ht : IsSemiterm L n t) :
    termSubst L (u ∷ w) (termBShift L t) = termSubst L w t := by
  apply IsSemiterm.induction 𝚺 ?_ ?_ ?_ ?_ t ht
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  · intro z hz; simp
  · intro x; simp
  · intro k f v hf hv ih
    rw [termBShift_func hf hv.isUTerm,
      termSubst_func hf hv.termBShiftVec.isUTerm,
      termSubst_func hf hv.isUTerm]
    simp only [qqFunc_inj, true_and]
    apply nth_ext' k
      (by rw [len_termSubstVec hv.termBShiftVec.isUTerm])
      (by rw [len_termSubstVec hv.isUTerm])
    intro i hi
    rw [nth_termSubstVec hv.termBShiftVec.isUTerm hi,
      nth_termSubstVec hv.isUTerm hi,
      nth_termBShiftVec hv.isUTerm hi,
      ih i hi]

lemma termShift_termSubsts {n m w t : V} (ht : IsSemiterm L n t) (hw : IsSemitermVec L n m w) :
    termShift L (termSubst L w t) = termSubst L (termShiftVec L n w) (termShift L t) := by
  apply IsSemiterm.induction 𝚺 ?_ ?_ ?_ ?_ t ht
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  · intro z hz; simp [nth_termShiftVec hw.isUTerm hz]
  · intro x; simp
  · intro k f v hf hv ih
    rw [termSubst_func hf hv.isUTerm,
      termShift_func hf (hw.termSubstVec hv).isUTerm,
      termShift_func hf hv.isUTerm,
      termSubst_func hf hv.termShiftVec.isUTerm]
    simp only [qqFunc_inj, true_and]
    apply nth_ext' k
      (by rw [len_termShiftVec (hw.termSubstVec hv).isUTerm])
      (by rw [len_termSubstVec hv.termShiftVec.isUTerm])
    intro i hi
    rw [nth_termShiftVec (hw.termSubstVec hv).isUTerm hi,
      nth_termSubstVec hv.isUTerm hi,
      nth_termSubstVec hv.termShiftVec.isUTerm hi,
      nth_termShiftVec hv.isUTerm hi, ih i hi]

lemma bShift_substs {n m w t : V} (ht : IsSemiterm L n t) (hw : IsSemitermVec L n m w) :
    termBShift L (termSubst L w t) = termSubst L (termBShiftVec L n w) t := by
  apply IsSemiterm.induction 𝚺 ?_ ?_ ?_ ?_ t ht
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  · intro z hz; simp [nth_termBShiftVec hw.isUTerm hz]
  · intro x; simp
  · intro k f v hf hv ih
    rw [termSubst_func hf hv.isUTerm,
      termBShift_func hf (hw.termSubstVec hv).isUTerm,
      termSubst_func hf hv.isUTerm]
    simp only [qqFunc_inj, true_and]
    apply nth_ext' k
      (by rw [len_termBShiftVec (hw.termSubstVec hv).isUTerm])
      (by rw [len_termSubstVec hv.isUTerm])
    intro i hi
    simp [nth_termBShiftVec (hw.termSubstVec hv).isUTerm hi, nth_termSubstVec hv.isUTerm hi,
      ih i hi]

lemma substs_qVec_bShift {n t m w : V} (ht : IsSemiterm L n t) (hw : IsSemitermVec L n m w) :
    termSubst L (qVec L w) (termBShift L t) = termBShift L (termSubst L w t) := by
  rcases hw.lh
  simp [qVec, substs_cons_bShift ht, bShift_substs ht hw]

lemma termSubstVec_qVec_qVec {l n m v w : V}
    (hv : IsSemitermVec L l n v) (hw : IsSemitermVec L n m w) :
    termSubstVec L (l + 1) (qVec L w) (qVec L v) = qVec L (termSubstVec L l w v) := by
  apply nth_ext' (len v + 1)
    (by rw [len_termSubstVec hv.qVec.isUTerm, hv.lh])
    (by rw [len_qVec (hw.termSubstVec hv).isUTerm, hv.lh])
  intro i hi
  unfold qVec
  rcases hv.lh; rcases hw.lh
  rw [(hw.termSubstVec hv).lh]
  rw [termSubstVec_cons (by simp) (by rcases hv.lh; exact hv.termBShiftVec.isUTerm)]
  rcases zero_or_succ i with (rfl | ⟨i, rfl⟩)
  · simp
  · have hi : i < len v := by simpa using hi
    simp [nth_termSubstVec hv.termBShiftVec.isUTerm hi,
      nth_termBShiftVec hv.isUTerm hi,
      nth_termBShiftVec (hw.termSubstVec hv).isUTerm hi,
      nth_termSubstVec hv.isUTerm hi,
      substs_cons_bShift (hv.nth hi),
      bShift_substs (hv.nth hi) hw]

lemma termShift_qVec {n m w : V} (hw : IsSemitermVec L n m w) :
    termShiftVec L (n + 1) (qVec L w) = qVec L (termShiftVec L n w) := by
  apply nth_ext' (n + 1)
    (by rw [len_termShiftVec hw.qVec.isUTerm])
    (by rw [len_qVec hw.termShiftVec.isUTerm])
  intro i hi
  rw [nth_termShiftVec hw.qVec.isUTerm hi]
  unfold qVec
  rcases zero_or_succ i with (rfl | ⟨i, rfl⟩)
  · simp
  · rcases hw.lh
    rw [nth_adjoin_succ, nth_adjoin_succ,
      nth_termBShiftVec hw.isUTerm (by simpa using hi),
      nth_termBShiftVec (by simp [hw.isUTerm]) (by simpa [hw.isUTerm] using hi),
      nth_termShiftVec hw.isUTerm (by simpa using hi),
      termBShift_termShift (hw.nth (by simpa using hi))]

section fvfree

variable (L)

def IsTermFVFree (n t : V) : Prop := IsSemiterm L n t ∧ termShift L t = t

variable {L}

@[simp] lemma IsTermFVFree.bvar {n : V} (x : V) : IsTermFVFree L n ^#x ↔ x < n := by
  simp [IsTermFVFree]

@[simp] lemma IsTermFVFree.fvar {n : V} (x : V) : ¬IsTermFVFree L n ^&x := by
  simp [IsTermFVFree]

end fvfree

end

namespace Arithmetic

-- `Arithmetic` is intentionally re-opened here even though the ambient namespace
-- already contains it; renaming would break the widely-used public API
-- (`Bootstrapping.Arithmetic.*`). Suppress the new dupNamespace linter for the
-- declarations in this namespace (the option is scoped by `namespace`/`end` and
-- reverts automatically at `end Arithmetic`).
set_option linter.dupNamespace false

protected def zero : ℕ := qqFuncN 0 zeroIndex 0

protected def one : ℕ := qqFuncN 0 oneIndex 0

noncomputable def qqAdd (x y : V) : V := ^func 2 (addIndex : V) (adjoin (x) ((adjoin (y) (0))))

noncomputable def qqMul (x y : V) : V := ^func 2 (mulIndex : V) (adjoin (x) ((adjoin (y) (0))))

notation "𝟎" => Arithmetic.zero

notation "𝟏" => Arithmetic.one

infixl:80 " ^+ " => qqAdd

infixl:82 " ^* " => qqMul

section

def qqAddGraph : 𝚺ᴬ₁.Semisentence 3 :=
  .mkSigma (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (mkVec₂Def ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> (![]))))) (qqFuncDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.numeral 2) :> ((FFL.FirstOrder.Semiterm.numeral addIndex) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))))))))

def qqMulGraph : 𝚺ᴬ₁.Semisentence 3 :=
  .mkSigma (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (mkVec₂Def ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> (![]))))) (qqFuncDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.numeral 2) :> ((FFL.FirstOrder.Semiterm.numeral mulIndex) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))))))))

instance qqAdd_defined : 𝚺ᴬ₁-Function₂ (qqAdd : V → V → V) via qqAddGraph := .mk fun v ↦ by
  simp [qqAddGraph, numeral_eq_natCast, qqAdd]

instance qqMul_defined : 𝚺ᴬ₁-Function₂ (qqMul : V → V → V) via qqMulGraph := .mk fun v ↦ by
  simp [qqMulGraph, numeral_eq_natCast, qqMul]

instance (Γ m) : Γᴬ_[m + 1]-Function₂ (qqAdd : V → V → V) := .of_sigmaOne qqAdd_defined.to_definable

instance (Γ m) : Γᴬ_[m + 1]-Function₂ (qqMul : V → V → V) := .of_sigmaOne qqMul_defined.to_definable

end

@[simp] lemma lt_qqAdd_left (x y : V) : x < x ^+ y := by
  simpa using! nth_lt_qqFunc_of_lt (i := 0) (k := 2) (f := (addIndex : V)) (v := (adjoin (x) ((adjoin (y) (0))))) (by simp)

@[simp] lemma lt_qqAdd_right (x y : V) : y < x ^+ y := by
  simpa using! nth_lt_qqFunc_of_lt (i := 1) (k := 2) (f := (addIndex : V)) (v := (adjoin (x) ((adjoin (y) (0))))) (by simp)

@[simp] lemma lt_qqMul_left (x y : V) : x < x ^* y := by
  simpa using! nth_lt_qqFunc_of_lt (i := 0) (k := 2) (f := (mulIndex : V)) (v := (adjoin (x) ((adjoin (y) (0))))) (by simp)

@[simp] lemma lt_qqMul_right (x y : V) : y < x ^* y := by
  simpa using! nth_lt_qqFunc_of_lt (i := 1) (k := 2) (f := (mulIndex : V)) (v := (adjoin (x) ((adjoin (y) (0))))) (by simp)

set_option backward.isDefEq.respectTransparency false in
lemma qqFunc_absolute (k f v : ℕ) : ((^func k f v : ℕ) : V) = ^func (k : V) (f : V) (v : V) := by
  simp [qqFunc, nat_cast_pair]

@[simp] lemma zero_semiterm {n : V} : IsSemiterm ℒₒᵣ n (𝟎 : V) := by
  simp [Arithmetic.zero, qqFunc_absolute, qqFuncN_eq_qqFunc]

@[simp] lemma one_semiterm {n : V} : IsSemiterm ℒₒᵣ n (𝟏 : V) := by
  simp [Arithmetic.one, qqFunc_absolute, qqFuncN_eq_qqFunc]

set_option backward.isDefEq.respectTransparency false in
lemma coe_zero_eq : (𝟎 : V) = (^func 0 ⌜(Language.Zero.zero : (ℒₒᵣ).Func 0)⌝ 0) := by
  simp [Arithmetic.zero, qqFuncN_eq_qqFunc, qqFunc, nat_cast_pair]; rfl

set_option backward.isDefEq.respectTransparency false in
lemma coe_one_eq : (𝟏 : V) = (^func 0 ⌜(Language.One.one : (ℒₒᵣ).Func 0)⌝ 0) := by
  simp [Arithmetic.one, qqFuncN_eq_qqFunc, qqFunc, nat_cast_pair]; rfl

lemma qqZero_eq_qqFunc : (𝟎 : V) = ^func 0 (zeroIndex : V) 0 := coe_zero_eq

lemma qqOne_eq_qqFunc : (𝟏 : V) = ^func 0 (oneIndex : V) 0 := coe_one_eq

namespace Numeral

def blueprint : PR.Blueprint 0 where
  zero := .mkSigma (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 0), (FFL.FirstOrder.Semiterm.numeral Arithmetic.one)])
  succ := .mkSigma (qqAddGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.numeral Arithmetic.one) :> (![])))))

noncomputable def construction : PR.Construction V blueprint where
  zero := fun _ ↦ 𝟏
  succ := fun _ _ t ↦ t ^+ 𝟏
  zero_defined := .mk fun v ↦ by simp [blueprint, numeral_eq_natCast]
  succ_defined := .mk fun v ↦ by simp [qqAdd, blueprint, numeral_eq_natCast]

noncomputable def numeralAux (x : V) : V := construction.result ![] x

@[simp] lemma numeralAux_zero : numeralAux (0 : V) = 𝟏 := by simp [numeralAux, construction]

@[simp] lemma numeralAux_succ (x : V) : numeralAux (x + 1) = numeralAux x ^+ 𝟏 := by
  simp [numeralAux, construction]

section

def numeralAuxGraph : 𝚺ᴬ₁.Semisentence 2 := blueprint.resultDef

instance numeralAux.defined : 𝚺ᴬ₁-Function₁ (numeralAux : V → V) via numeralAuxGraph := .mk
  fun v ↦ by simp [construction.result_defined_iff, numeralAuxGraph]; rfl

instance numeralAux.definable : 𝚺ᴬ_[0 + 1]-Function₁ (numeralAux : V → V) :=
  numeralAux.defined.to_definable

end

@[simp] lemma lt_numeralAux_self (n : V) : n < numeralAux n := by
    induction n using ISigma1.sigma1_succ_induction
    · aesop (config := { terminal := true }) (rule_sets := [Definability])
    case zero => simp [Arithmetic.one, qqFuncN_eq_qqFunc]
    case succ n ih =>
      refine lt_of_lt_of_le ((add_lt_add_iff_right 1).mpr ih) (by simp [succ_le_iff_lt])

@[simp] lemma numeralAux_semiterm (n x : V) : IsSemiterm ℒₒᵣ n (numeralAux x) := by
  induction x using ISigma1.sigma1_succ_induction
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  case zero => simp
  case succ x ih => simp [qqAdd, ih]

end Numeral

section numeral

open Numeral

noncomputable def numeral (x : V) : V := if x = 0 then 𝟎 else numeralAux (x - 1)

def numeralGraph : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  (@HWedge.hWedge _ _ _ Wedge.instHWedge (@HArrow.hArrow _ _ _ Arrow.instHArrow (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 1), (Semiterm.numeral 0)]) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.numeral Arithmetic.zero)])) (@HArrow.hArrow _ _ _ Arrow.instHArrow (@HTilde.hTilde _ _ Tilde.instHTilde (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 1), (Semiterm.numeral 0)])) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (subDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 2) :> ((Semiterm.numeral 1) :> (![]))))) (numeralAuxGraph ⇜ ((Semiterm.bvar 1) :> ((Semiterm.bvar 0) :> (![]))))))))

@[simp] lemma numeral_zero : numeral (0 : V) = 𝟎 := by simp [numeral]

@[simp] lemma numeral_one : numeral (1 : V) = 𝟏 := by simp [numeral]

@[simp] lemma numeral_add_two {n : V} : numeral (n + 1 + 1 : V) = numeral (n + 1) ^+ 𝟏 := by
  simp [numeral]

lemma numeral_succ_pos {n : V} (pos : 0 < n) : numeral (n + 1 : V) = numeral n ^+ 𝟏 := by
  rcases zero_or_succ n with (rfl | ⟨n, rfl⟩)
  · simp at pos
  simp [numeral]

@[simp] lemma numeral_semiterm (n x : V) : IsSemiterm ℒₒᵣ n (numeral x) := by
  by_cases hx : x = 0 <;> simp [hx, numeral]

@[simp] lemma numeral_uterm (x : V) : IsUTerm ℒₒᵣ (numeral x) := (numeral_semiterm 0 x).isUTerm

@[simp] lemma le_numeral_self (n : V) : n ≤ numeral n := by
  rcases zero_or_succ n with (rfl | ⟨n, rfl⟩)
  · simp
  · simp [numeral, succ_le_iff_lt]

section

instance numeral_defined : 𝚺ᴬ₁-Function₁ (numeral : V → V) via numeralGraph := .mk fun v ↦ by
  simp [numeralGraph, numeral_eq_natCast]
  by_cases hv1 : v 1 = 0 <;> simp [hv1, numeral]

instance numeral_definable : 𝚺ᴬ₁-Function₁ (numeral : V → V) := numeral_defined.to_definable

instance numeral_definable' (Γ m) : Γᴬ_[m + 1]-Function₁ (numeral : V → V) :=
  .of_sigmaOne numeral_definable

end

@[simp] lemma numeral_substs {n m w : V} (_ : IsSemitermVec ℒₒᵣ n m w) (x : V) :
    termSubst ℒₒᵣ w (numeral x) = numeral x := by
  induction x using ISigma1.sigma1_succ_induction
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  case zero => simp [Arithmetic.zero, qqFunc_absolute, qqFuncN_eq_qqFunc]
  case succ x ih =>
    rcases zero_or_succ x with (rfl | ⟨x, rfl⟩)
    · simp [Arithmetic.one, qqFunc_absolute, qqFuncN_eq_qqFunc]
    · simp only [numeral_add_two, qqAdd]
      rw [termSubst_func (L := ℒₒᵣ) (by simp)
        (by simp [Arithmetic.one, qqFunc_absolute, qqFuncN_eq_qqFunc])]
      simp [ih, Arithmetic.one, qqFunc_absolute, qqFuncN_eq_qqFunc]

@[simp] lemma numeral_shift (x : V) :
    termShift ℒₒᵣ (numeral x) = numeral x := by
  induction x using ISigma1.sigma1_succ_induction
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  case zero => simp [Arithmetic.zero, qqFunc_absolute, qqFuncN_eq_qqFunc]
  case succ x ih =>
    rcases zero_or_succ x with (rfl | ⟨x, rfl⟩)
    · simp [Arithmetic.one, qqFunc_absolute, qqFuncN_eq_qqFunc]
    · simp only [numeral_add_two, qqAdd]
      rw [termShift_func (L := ℒₒᵣ) (by simp)
        (by simp [Arithmetic.one, qqFunc_absolute, qqFuncN_eq_qqFunc])]
      simp [ih, Arithmetic.one, qqFunc_absolute, qqFuncN_eq_qqFunc]

@[simp] lemma numeral_bShift (x : V) :
    termBShift ℒₒᵣ (numeral x) = numeral x := by
  induction x using ISigma1.sigma1_succ_induction
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  case zero => simp [Arithmetic.zero, qqFunc_absolute, qqFuncN_eq_qqFunc]
  case succ x ih =>
    rcases zero_or_succ x with (rfl | ⟨x, rfl⟩)
    · simp [Arithmetic.one, qqFunc_absolute, qqFuncN_eq_qqFunc]
    · simp [qqAdd, ih, Arithmetic.one, qqFunc_absolute, qqFuncN_eq_qqFunc]

end numeral

end Arithmetic

end FFL.FirstOrder.Arithmetic.Bootstrapping
end

section
/-! unit: Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Term.Typed (from Vendor/Foundation/FirstOrder/Arithmetic/Bootstrapping/Syntax/Term/Typed.lean) -/


section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
/-!

# Typed Formalized IsSemiterm/Term

-/

namespace FFL.FirstOrder.Arithmetic

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

noncomputable def matrixToVec {k : ℕ} (v : Fin k → V) : V := Matrix.foldr (fun t w ↦ t ∷ w) 0 v

@[simp] lemma matrixToVec_nil (v : Fin 0 → V) : matrixToVec v = 0 := rfl

@[simp] lemma matrixToVec_succ {k : ℕ} (v : Fin (k + 1) → V) :
    matrixToVec v = Matrix.vecHead v ∷ matrixToVec (Matrix.vecTail v) := rfl

@[simp] lemma matrixToVec_len {k : ℕ} (v : Fin k → V) : len (matrixToVec v) = k := by
  induction k <;> simp [*]

@[simp] lemma matrixToVec_nth {k : ℕ} (v : Fin k → V) (i : Fin k) : (matrixToVec v).[↑i] = v i := by
  induction k
  · exact i.elim0
  · cases i using Fin.cases
    · simp; rfl
    · simp [*]; rfl

namespace Bootstrapping

variable {L : Language} [L.Encodable] [L.LORDefinable]

section typed_term

variable (V L)

structure Semiterm (n : ℕ) where
  val : V
  isSemiterm : IsSemiterm (V := V) L n val

abbrev SemitermVec (m n : ℕ) := Fin m → Semiterm V L (n : ℕ)

attribute [simp] Semiterm.isSemiterm

abbrev Term := Semiterm (V := V) L 0

abbrev TermVec (m : ℕ) := SemitermVec (V := V) L m 0

variable {V L} {k n m : ℕ}

@[ext]
lemma Semiterm.ext (t u : Semiterm V L n)
    (h : t.val = u.val) : t = u := by rcases t; rcases u; simpa using h

@[simp] lemma Semiterm.isSemiterm_zero (t : Term V L) :
   IsSemiterm L 0 t.val := by simpa using t.isSemiterm

@[simp] lemma Semiterm.isSemiterm_one (t : Semiterm V L 1) :
   IsSemiterm L 1 t.val := by simpa using t.isSemiterm

@[simp] lemma Semiterm.isSemiterm_succ (t : Semiterm V L (n + 1)) :
    IsSemiterm L (↑n + 1 : V) t.val := by simpa using t.isSemiterm

@[simp] lemma Semiterm.isUTerm (t : Semiterm V L n) : IsUTerm L t.val := t.isSemiterm.isUTerm

noncomputable def SemitermVec.val (v : SemitermVec V L k n) : V := matrixToVec ((fun t ↦ t.val)⨟ v)

@[simp] lemma SemitermVec.val_nil (v : SemitermVec V L 0 n) : v.val = 0 := rfl

@[simp] lemma SemitermVec.val_cons (t : Semiterm V L n) (v : SemitermVec V L k n) :
    SemitermVec.val (t :> v : SemitermVec V L (k + 1) n) = t.val ∷ v.val := by rfl

@[simp] lemma SemitermVec.val_succ (v : SemitermVec V L (k + 1) n) :
    SemitermVec.val (v : SemitermVec V L (k + 1) n)
      = (Matrix.vecHead v).val ∷ SemitermVec.val (Matrix.vecTail v) := by rfl

lemma SemitermVec.val_inj (v₁ v₂ : SemitermVec V L k n) : v₁ = v₂ ↔ v₁.val = v₂.val := by
    induction k
    · simp [Matrix.empty_eq]
    case succ k ih =>
      simp [← Semiterm.ext_iff, ←ih, Matrix.eq_iff_eq_vecHead_of_eq_vecTail]

@[simp] lemma SemitermVec.isSemitermVec {k} (v : SemitermVec V L k n) :
    IsSemitermVec (V := V) L k n v.val := by
  induction k <;> simp [*]

@[simp] lemma SemitermVec.isUTermVec {k} (v : SemitermVec V L k n) :
    IsUTermVec (V := V) L k v.val := by
  induction k <;> simp [*]

@[simp] lemma SemitermVec.len_eq (v : SemitermVec V L k n) : len v.val = ↑k := by
  induction k <;> simp [*]

@[simp] lemma SemitermVec.val_nth_eq (v : SemitermVec V L k n) (i : Fin k) :
    v.val.[(i : V)] = (v i).val := by
  induction k
  · apply finZeroElim i
  · cases i using Fin.cases
    · simp; rfl
    · simp [*]; rfl

noncomputable def Semiterm.bvar (z : Fin n) : Semiterm V L n := ⟨^#z, by simp⟩

noncomputable def Semiterm.fvar (x : V) : Semiterm V L n := ⟨^&x, by simp⟩

noncomputable def Semiterm.func (f : L.Func k) (v : SemitermVec V L k n) :
    Semiterm V L n := ⟨^func ↑k ⌜f⌝ v.val , by simp⟩
noncomputable abbrev Semiterm.bv (x : Fin n) : Semiterm V L n := Semiterm.bvar x
noncomputable abbrev Semiterm.fv (x : V) : Semiterm V L n := Semiterm.fvar x

@[simp] lemma Semiterm.bvar_val (z : Fin n) :
    (Semiterm.bvar z : Semiterm V L n).val = ^#(z : V) := rfl
@[simp] lemma Semiterm.fvar_val (x : V) : (Semiterm.fvar x : Semiterm V L n).val = ^&x := rfl
@[simp] lemma Semiterm.func_val (f : L.Func k) (v : SemitermVec V L k n) :
    (Semiterm.func f v).val = ^func ↑k ⌜f⌝ v.val := rfl


namespace Semiterm

@[simp] lemma bvar_inj_iff (z x : Fin n) :
    (bvar z : Semiterm V L n) = bvar x ↔ z = x :=
  ⟨by simpa [bvar] using Fin.eq_of_val_eq, by rintro rfl; rfl⟩

@[simp] lemma fvar_inj_iff (z x : V) : (fvar z : Semiterm V L n) = fvar x ↔ z = x := by simp [fvar]

@[simp] lemma func_inj_iff (f₁ f₂ : L.Func k) (v₁ v₂ : SemitermVec V L k n) :
    func f₁ v₁ = func f₂ v₂ ↔ f₁ = f₂ ∧ v₁ = v₂ := by
  simp only [func, Semiterm.ext_iff, qqFunc_inj, quote_func_inj, true_and, and_congr_right_iff]
  rintro rfl
  symm; exact SemitermVec.val_inj v₁ v₂

noncomputable def shift (t : Semiterm V L n) : Semiterm V L n :=
  ⟨termShift L t.val, IsSemiterm.termShift t.isSemiterm⟩

noncomputable def bShift (t : Semiterm V L n) : Semiterm V L (n + 1) :=
  ⟨termBShift L t.val, IsSemiterm.termBShift t.isSemiterm⟩

noncomputable def subst (w : SemitermVec V L n m) (t : Semiterm V L n) : Semiterm V L m :=
  ⟨termSubst L w.val t.val, w.isSemitermVec.termSubst t.isSemiterm⟩

noncomputable def free (t : Semiterm V L 1) : Semiterm V L 0 :=
  t.shift.subst ![fvar 0]

@[simp] lemma val_shift (t : Semiterm V L n) : t.shift.val = termShift L t.val := rfl
@[simp] lemma val_bShift (t : Semiterm V L n) : t.bShift.val = termBShift L t.val := rfl
@[simp] lemma val_substs (w : SemitermVec V L n m) (t : Semiterm V L n) :
    (t.subst w).val = termSubst L w.val t.val := rfl

end Semiterm

namespace SemitermVec

@[simp] lemma val_shift (v : SemitermVec V L k n) :
    val (Semiterm.shift⨟ v) = termShiftVec L ↑k v.val := by
  induction k <;> simp [termShiftVec_cons, *]

@[simp] lemma val_bShift (v : SemitermVec V L k n) :
    val (Semiterm.bShift⨟ v) = termBShiftVec L ↑k v.val := by
  induction k <;> simp [termBShiftVec_cons, *]

@[simp] lemma val_substs (v : SemitermVec V L k n) (w : SemitermVec V L n m) :
    val ((Semiterm.subst w)⨟ v) = termSubstVec L ↑k w.val v.val := by
  induction k <;> simp [termSubstVec_cons, *]

noncomputable def q (w : SemitermVec V L k n) : SemitermVec V L (k + 1) (n + 1) :=
  Semiterm.bvar 0 :> Semiterm.bShift⨟ w

@[simp] lemma q_zero (w : SemitermVec V L k n) : w.q 0 = Semiterm.bvar 0 := rfl

@[simp] lemma q_succ (w : SemitermVec V L k n) (i : Fin k) :
    w.q i.succ = Semiterm.bShift (w i) := rfl

@[simp] lemma q_val_eq_qVec (w : SemitermVec V L k n) : w.q.val = qVec L w.val := by simp [q, qVec]

@[simp] lemma q_vecHead (w : SemitermVec V L k n) : Matrix.vecHead w.q = Semiterm.bvar 0 := rfl

@[simp] lemma q_vecTail (w : SemitermVec V L k n) : Matrix.vecTail w.q = Semiterm.bShift⨟ w := rfl

end SemitermVec

namespace Semiterm

@[simp] lemma shift_bvar (z : Fin n) :
    shift (Semiterm.bvar z : Semiterm V L n) = Semiterm.bvar z := by
  ext; simp [Semiterm.bvar, shift]

@[simp] lemma shift_fvar (x : V) :
    shift (Semiterm.fvar x : Semiterm V L n) = Semiterm.fvar (x + 1) := by
  ext; simp [Semiterm.fvar, shift]

@[simp] lemma shift_func (f : L.Func k) (v : SemitermVec V L k n) :
    shift (func f v) = func f (shift⨟ v) := by ext; simp [Semiterm.func, shift]

@[simp] lemma bShift_bvar (z : Fin n) :
    bShift (Semiterm.bvar z : Semiterm V L n) = Semiterm.bvar z.succ := by
  ext; simp [Semiterm.bvar, bShift]

@[simp] lemma bShift_fvar (x : V) :
    bShift (Semiterm.fvar x : Semiterm V L n) = Semiterm.fvar x := by
  ext; simp [Semiterm.fvar, bShift]

@[simp] lemma bShift_func (f : L.Func k) (v : SemitermVec V L k n) :
    bShift (func f v) = func f (bShift⨟ v) := by ext; simp [Semiterm.func, bShift]

@[simp] lemma substs_bvar (z : Fin n) (w : SemitermVec V L n m) :
    (Semiterm.bvar z).subst w = w z := by ext; simp [subst]

@[simp] lemma substs_fvar (w : SemitermVec V L n m) (x : V) :
    (Semiterm.fvar x : Semiterm V L n).subst w = Semiterm.fvar x := by
  ext; simp [Semiterm.fvar, subst]

@[simp] lemma substs_func (f : L.Func k) (w : SemitermVec V L n m) (v : SemitermVec V L k n) :
    (func f v).subst w = func f ((subst w)⨟ v) := by ext; simp [Semiterm.func, subst]

@[simp] lemma free_bvar (z : Fin 1) : free (bvar z : Semiterm V L 1) = fvar 0 := by simp [free]

@[simp] lemma free_fvar (x : V) : free (Semiterm.fvar x : Semiterm V L 1) = fvar (x + 1) := by
  simp [free]

@[simp] lemma bShift_substs_q (t : Semiterm V L n) (w : SemitermVec V L n m) :
    t.bShift.subst w.q = (t.subst w).bShift := by
  ext
  simp only [subst, SemitermVec.q_val_eq_qVec, bShift,
    substs_qVec_bShift t.isSemiterm w.isSemitermVec]

@[simp] lemma bShift_substs_sing (t u : Term V L) :
    t.bShift.subst ![u] = t := by
  ext; simp [subst, bShift, substs_cons_bShift t.isSemiterm, substs_nil t.isSemiterm]

lemma bShift_substs_succ (w : SemitermVec V L (n + 1) m) (t : Semiterm V L n) :
    t.bShift.subst w = t.subst (Matrix.vecTail w) := by
  ext; simp [subst, bShift, substs_cons_bShift t.isSemiterm]

@[simp] lemma bShift_substs_zero (t : Term V L) :
    t.subst ![] = t := by
  ext; simp [subst]

lemma bShift_shift_comm (t : Semiterm V L n) :
    t.shift.bShift = t.bShift.shift := by
  ext; simp [termBShift_termShift t.isSemiterm]

lemma shift_substs (w : SemitermVec V L n m) (t : Semiterm V L n) :
    (t.subst w).shift = t.shift.subst (Semiterm.shift⨟ w) := by
  ext; simp [Bootstrapping.termShift_termSubsts t.isSemiterm w.isSemitermVec]

lemma substs_substs {n m l : ℕ} (v : SemitermVec V L m l) (w : SemitermVec V L n m)
    (t : Semiterm V L n) :
    (t.subst w).subst v = t.subst ((Semiterm.subst v)⨟ w) := by
  ext;simp [Bootstrapping.termSubst_termSubst w.isSemitermVec t.isSemiterm]

end Semiterm

end typed_term

section typed_isfvfree

variable {k n m : ℕ}

namespace Semiterm

def FVFree (t : Semiterm V L n) : Prop := IsTermFVFree L ↑n t.val

lemma FVFree.iff {t : Semiterm V L n} : t.FVFree ↔ t.shift = t := by
  simp [FVFree, IsTermFVFree, Semiterm.ext_iff]

@[simp] lemma FVFree.bvar (i : Fin n) : (Semiterm.bvar i : Semiterm V L n).FVFree := by
  simp [FVFree]

@[simp] lemma FVFree.bShift (t : Semiterm V L n) (ht : t.FVFree) :
    t.bShift.FVFree := by simp [FVFree.iff, ←bShift_shift_comm, FVFree.iff.mp ht]

end Semiterm

end typed_isfvfree

/-! ## Internal free-variable vector `fvarVec` -/

section fvarVec

def fvarVec.blueprint : PR.Blueprint 0 where
  zero := .mkSigma (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 0), (FFL.FirstOrder.Semiterm.numeral 0)])
  succ := .mkSigma (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (qqFvarDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> (![])))) (concatDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![])))))))

noncomputable def fvarVec.construction : PR.Construction V fvarVec.blueprint where
  zero := fun _ ↦ 0
  succ := fun _ n ih ↦ concat ih (^&n)
  zero_defined := .mk fun v ↦ by simp [blueprint]
  succ_defined := .mk fun v ↦ by simp [blueprint]

/-- `fvarVec k = ⟨^&0, …, ^&(k-1)⟩`. -/
noncomputable def fvarVec (k : V) : V := fvarVec.construction.result ![] k

@[simp] lemma fvarVec_zero : fvarVec (0 : V) = 0 := by simp [fvarVec, fvarVec.construction]

@[simp] lemma fvarVec_succ (k : V) : fvarVec (k + 1) = concat (fvarVec k) (^&k) := by
  simp [fvarVec, fvarVec.construction]

def _root_.FFL.FirstOrder.Arithmetic.fvarVecDef : 𝚺ᴬ₁.Semisentence 2 :=
  fvarVec.blueprint.resultDef

instance fvarVec_defined : 𝚺ᴬ₁-Function₁ (fvarVec : V → V) via fvarVecDef := .mk
  fun v ↦ by simp [fvarVec.construction.result_defined_iff, fvarVecDef]; rfl

instance fvarVec_definable : 𝚺ᴬ₁-Function₁ (fvarVec : V → V) :=
  fvarVec_defined.to_definable

instance fvarVec_definable' {Γ : Polarity} {m : ℕ} :
    Γᴬ_[m + 1]-Function₁ (fvarVec : V → V) := fvarVec_definable.of_sigmaOne

@[simp] lemma len_fvarVec (k : V) : len (fvarVec k) = k := by
  induction k using ISigma1.sigma1_succ_induction
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  case zero => simp
  case succ k ih => simp [ih]

lemma nth_fvarVec (k : V) : ∀ i < k, (fvarVec k).[i] = ^&i := by
  induction k using ISigma1.sigma1_succ_induction
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  case zero => simp
  case succ k ih =>
    intro i hi
    rcases (lt_succ_iff_le.mp hi).lt_or_eq with hlt | rfl
    · rw [fvarVec_succ, concat_nth_lt _ _ (by simpa using hlt)]; exact ih i hlt
    · rw [fvarVec_succ, concat_nth_len' _ _ (by simp)]

lemma fvarVec_val_eq (m : ℕ) :
    fvarVec ((m : ℕ) : V)
      = SemitermVec.val
          (fun i : Fin m ↦ (Semiterm.fvar (↑(i : ℕ)) : Bootstrapping.Semiterm V ℒₒᵣ 0)) := by
  apply nth_ext (by simp)
  intro i hi
  rw [len_fvarVec] at hi
  obtain ⟨j, rfl⟩ := eq_nat_of_lt_nat hi
  have hj : j < m := by exact_mod_cast hi
  rw [nth_fvarVec _ _ hi, show ((j : ℕ) : V) = ((⟨j, hj⟩ : Fin m) : ℕ) from rfl,
    SemitermVec.val_nth_eq
      (fun i : Fin m ↦ (Semiterm.fvar (↑(i : ℕ)) : Bootstrapping.Semiterm V ℒₒᵣ 0)) ⟨j, hj⟩]
  simp

end fvarVec

namespace Arithmetic

-- `Arithmetic` is intentionally re-opened here even though the ambient namespace
-- already contains it; renaming would break the widely-used public API
-- (`Bootstrapping.Arithmetic.*`). Suppress the new dupNamespace linter for the
-- declarations in this namespace (the option is scoped by `namespace`/`end` and
-- reverts automatically at `end FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic`).
set_option linter.dupNamespace false

variable {k n m : ℕ}

noncomputable def typedNumeral (m : V) : Semiterm V ℒₒᵣ n := ⟨numeral m, by simp⟩

scoped prefix:max "𝕹" => typedNumeral

noncomputable def add (t u : Semiterm V ℒₒᵣ n) : Semiterm V ℒₒᵣ n :=
  ⟨t.val ^+ u.val, by simp [qqAdd]⟩

noncomputable def mul (t u : Semiterm V ℒₒᵣ n) : Semiterm V ℒₒᵣ n :=
  ⟨t.val ^* u.val, by simp [qqMul]⟩

noncomputable instance (n : ℕ) : Add (Semiterm V ℒₒᵣ n) := ⟨add⟩

noncomputable instance (n : ℕ) : Mul (Semiterm V ℒₒᵣ n) := ⟨mul⟩

@[simp] lemma val_numeral (x : V) : (𝕹 x : Semiterm V ℒₒᵣ n).val = numeral x := rfl

@[simp] lemma val_add (t₁ t₂ : Semiterm V ℒₒᵣ n) : (t₁ + t₂).val = t₁.val ^+ t₂.val := rfl

@[simp] lemma val_mul (t₁ t₂ : Semiterm V ℒₒᵣ n) : (t₁ * t₂).val = t₁.val ^* t₂.val := rfl

@[simp] lemma zero_eq (v) :
    Semiterm.func (V := V) (n := n) (Language.Zero.zero : (ℒₒᵣ).Func 0) v = typedNumeral 0 := by
  ext; simp [coe_zero_eq]

@[simp] lemma one_eq (v) :
    Semiterm.func (V := V) (n := n) (Language.One.one : (ℒₒᵣ).Func 0) v = typedNumeral 1 := by
  ext; simp [coe_one_eq]

@[simp] lemma add_eq (v : Fin 2 → Semiterm V ℒₒᵣ n) :
    Semiterm.func (Language.Add.add : (ℒₒᵣ).Func 2) v = v 0 + v 1 := by
  ext; rfl

@[simp] lemma mul_eq (v : Fin 2 → Semiterm V ℒₒᵣ n) :
    Semiterm.func (Language.Mul.mul : (ℒₒᵣ).Func 2) v = v 0 * v 1 := by
  ext; rfl

@[simp] lemma add_inj_iff {t₁ t₂ u₁ u₂ : Semiterm V ℒₒᵣ n} :
    t₁ + t₂ = u₁ + u₂ ↔ t₁ = u₁ ∧ t₂ = u₂ := by
  simp [Semiterm.ext_iff, qqAdd]

@[simp] lemma mul_inj_iff {t₁ t₂ u₁ u₂ : Semiterm V ℒₒᵣ n} :
    t₁ * t₂ = u₁ * u₂ ↔ t₁ = u₁ ∧ t₂ = u₂ := by
  simp [Semiterm.ext_iff, qqMul]

@[simp] lemma numeral_add_two' (x : V) :
    (typedNumeral (x + 1 + 1) : Semiterm V ℒₒᵣ n) = typedNumeral (x + 1) + typedNumeral 1 := by
  ext; simp [numeral]

lemma numeral_succ_pos' {x : V} (pos : 0 < x) :
    (typedNumeral (x + 1) : Semiterm V ℒₒᵣ n) = typedNumeral x + typedNumeral 1 := by
  ext; simp [numeral_succ_pos pos]

@[simp] lemma subst_numeral (w : SemitermVec V ℒₒᵣ n m) (x : V) :
    (𝕹 x : Semiterm V ℒₒᵣ n).subst w = 𝕹 x := by
  ext; simp [Semiterm.subst, numeral_substs w.isSemitermVec]

@[simp] lemma subst_add (w : SemitermVec V ℒₒᵣ n m) (t₁ t₂ : Semiterm V ℒₒᵣ n) :
    (t₁ + t₂).subst w = t₁.subst w + t₂.subst w := by
  ext; simp [qqAdd, Semiterm.subst]

@[simp] lemma subst_mul (w : SemitermVec V ℒₒᵣ n m) (t₁ t₂ : Semiterm V ℒₒᵣ n) :
    (t₁ * t₂).subst w = t₁.subst w * t₂.subst w := by
  ext; simp [qqMul, Semiterm.subst]

@[simp] lemma shift_numeral (x : V) : (𝕹 x : Semiterm V ℒₒᵣ n).shift = 𝕹 x := by
  ext; simp [Semiterm.shift]

@[simp] lemma shift_add (t₁ t₂ : Semiterm V ℒₒᵣ n) : (t₁ + t₂).shift = t₁.shift + t₂.shift := by
  ext; simp [qqAdd, Semiterm.shift]

@[simp] lemma shift_mul (t₁ t₂ : Semiterm V ℒₒᵣ n) : (t₁ * t₂).shift = t₁.shift * t₂.shift := by
  ext; simp [qqMul, Semiterm.shift]

@[simp] lemma bShift_numeral (x : V) : (𝕹 x : Semiterm V ℒₒᵣ n).bShift = 𝕹 x := by
  ext; simp [Semiterm.bShift]

@[simp] lemma bShift_add (t₁ t₂ : Semiterm V ℒₒᵣ n) : (t₁ + t₂).bShift = t₁.bShift + t₂.bShift := by
  ext; simp [qqAdd, Semiterm.bShift]

@[simp] lemma bShift_mul (t₁ t₂ : Semiterm V ℒₒᵣ n) : (t₁ * t₂).bShift = t₁.bShift * t₂.bShift := by
  ext; simp [qqMul, Semiterm.bShift]

@[simp] lemma fvFree_numeral (x : V) : (𝕹 x : Semiterm V ℒₒᵣ n).FVFree := by
  simp [Semiterm.FVFree.iff]

@[simp] lemma fvFree_add (t₁ t₂ : Semiterm V ℒₒᵣ n) :
    (t₁ + t₂).FVFree ↔ t₁.FVFree ∧ t₂.FVFree := by simp [Semiterm.FVFree.iff]

@[simp] lemma fvFree_mul (t₁ t₂ : Semiterm V ℒₒᵣ n) :
    (t₁ * t₂).FVFree ↔ t₁.FVFree ∧ t₂.FVFree := by simp [Semiterm.FVFree.iff]

@[simp] lemma free_add (t₁ t₂ : Semiterm V ℒₒᵣ 1) : (t₁ + t₂).free = t₁.free + t₂.free := by
  simp [Semiterm.free]

@[simp] lemma free_mul (t₁ t₂ : Semiterm V ℒₒᵣ 1) : (t₁ * t₂).free = t₁.free * t₂.free := by
  simp [Semiterm.free]

@[simp] lemma free_numeral (x : V) : (𝕹 x : Semiterm V ℒₒᵣ 1).free = 𝕹 x := by simp [Semiterm.free]

/-
lemma replace {P : α → isSemiterm} {x y} (hx : P x) (h : x = y) : P y := h ▸ hx

lemma semiterm_induction (Γ) {n : V} {P : Semiterm V ℒₒᵣ n → isSemiterm}
    (hP : Γᴬ_[1]-Predicate (fun x ↦ (h : IsSemiterm ℒₒᵣ n x) → P ⟨x, h⟩))
    (hBvar : ∀ (z : V) (h : z < n), P (bvar ℒₒᵣ z h))
    (hFvar : ∀ x, P (⌜ℒₒᵣ⌝.fvar x))
    (hZero : P ((0 : V) : Semiterm V ℒₒᵣ n))
    (hOne : P ((1 : V) : Semiterm V ℒₒᵣ n))
    (hAdd : ∀ t₁ t₂, P t₁ → P t₂ → P (t₁ + t₂))
    (hMul : ∀ t₁ t₂, P t₁ → P t₂ → P (t₁ * t₂)) :
    ∀ (t : ⌜ℒₒᵣ⌝[V].Semiterm n), P t := by
  let Q := fun x ↦ (h : IsSemiterm ℒₒᵣ n x) → P ⟨x, h⟩
  suffices ∀ t, IsSemiterm ℒₒᵣ n t → Q t by intro t; exact this t.val t.isSemiterm t.isSemiterm
  apply IsSemiterm.induction Γ hP
  case hbvar => intro z hz _; exact hBvar z hz
  case hfvar => intro x _; exact hFvar x
  case hfunc =>
    intro k f v hf hv ih _
    rcases (by simpa [func_iff] using hf) with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rcases (by simpa using hv)
      exact replace hZero (by ext; simp [Formalized.zero, qqFunc_absolute])
    · rcases (by simpa using hv)
      exact replace hOne (by ext; simp [Formalized.one, qqFunc_absolute])
    · rcases IsSemitermVec.two_iff.mp hv with ⟨t₁, t₂, ht₁, ht₂, rfl⟩
      exact hAdd ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩
        (by simpa using ih 0 (by simp) (by simp [ht₁]))
        (by simpa using ih 1 (by simp) (by simp [ht₂]))
    · rcases IsSemitermVec.two_iff.mp hv with ⟨t₁, t₂, ht₁, ht₂, rfl⟩
      exact hMul ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩
        (by simpa using ih 0 (by simp) (by simp [ht₁]))
        (by simpa using ih 1 (by simp) (by simp [ht₂]))
-/

end FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
end
end

section
/-! unit: Foundation.FirstOrder.Arithmetic.Induction.Basic (from Vendor/Foundation/FirstOrder/Arithmetic/Induction/Basic.lean) -/


section
/-!
# Various induction-related principles in $\mathsf{I}\Sigma_n$
-/

namespace FFL.FirstOrder.Arithmetic

open scoped FFL.FirstOrder.Bounding

open scoped FFL.FirstOrder.Arithmetic

variable {V : Type*} [ORingStructure V]

section ISigma1

variable [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

@[elab_as_elim] lemma sigma1_pos_succ_induction
    {P : V → Prop} (hP : 𝚺ᴬ₁-Predicate P)
    (zero : P 0) (one : P 1) (succ : ∀ x, P (x + 1) → P (x + 2)) : ∀ x, P x := by
  have : ∀ x, P (x + 1) := by
    intro x
    induction x using ISigma1.sigma1_succ_induction
    · aesop (config := { terminal := true }) (rule_sets := [Definability])
    case zero => simpa
    case succ x ih =>
      simpa [add_assoc, one_add_one_eq_two] using succ x ih
  intro x
  rcases zero_or_succ x with (rfl | ⟨x, rfl⟩)
  · exact zero
  · exact this x

open Bounding.HierarchySymbol

theorem bounded_all_sigma1_order_induction {f : V → V → V} (hf : 𝚺ᴬ₁-Function₂ f)
    {P : V → V → Prop} (hP : 𝚺ᴬ₁-Relation P)
    (ind : ∀ x y, (∀ x' < x, ∀ y' ≤ f x y, P x' y') → P x y) : ∀ x y, P x y := by
  have maxf : ∀ x y, ∃ m, ∀ x' ≤ x, ∀ y' ≤ y, f x' y' ≤ m := by
    intro x y;
    rcases sigma₁_replacement₂ hf (under (x + 1)) (under (y + 1)) |>.exists with ⟨m, hm⟩
    exact ⟨m, fun x' hx' y' hy' ↦
      le_of_lt <| lt_of_mem <| hm (f x' y') |>.mpr
        ⟨x', by simpa [lt_succ_iff_le] using! hx', y', by simpa [lt_succ_iff_le] using! hy', rfl⟩⟩
  intro x y
  have : ∀ k ≤ x, ∃ W, Seq W ∧ k + 1 = lh W ∧
      (pair (0) (y)) ∈ W ∧
      ∀ l < k, ∀ m < W, ∀ m' < W, (pair (l) (m)) ∈ W → (pair (l + 1) (m')) ∈ W →
        ∀ x' ≤ x - l, ∀ y' ≤ m, f x' y' ≤ m' := by
    intro k hk
    induction k using ISigma1.sigma1_succ_induction
    · apply Definable.imp (Definable.comp₂ (by aesop (config := { terminal := true }) (rule_sets := [Definability])) (by aesop (config := { terminal := true }) (rule_sets := [Definability])))
      apply Definable.exs
      apply Definable.and (Definable.comp₁ (by aesop (config := { terminal := true }) (rule_sets := [Definability])))
      apply Definable.and
        (Definable.comp₂
          (DefinableFunction₂.comp (.var _) (.const _))
          (DefinableFunction₁.comp (.var _)))
      apply Definable.and
        (Definable.comp₂ (.var 0) (by aesop (config := { terminal := true }) (rule_sets := [Definability])))
      apply Definable.arithmetic_ball_lt (.var _)
      apply Definable.arithmetic_ball_lt (.var _)
      apply Definable.arithmetic_ball_lt (.var _)
      apply Definable.imp
        (Definable.comp₂ (.var _) (DefinableFunction₂.comp (.var _) (.var _)))
      apply Definable.imp
        (Definable.comp₂ (.var _)
          (DefinableFunction₂.comp (DefinableFunction₂.comp (.var _) (.const _)) (.var _)))
      apply Definable.arithmetic_ball_le
        (Definable.comp₂
          (.var _)
          (DefinableFunction₂.comp (.const _) (.var _)))
      apply Definable.arithmetic_ball_le (.var _)
      apply Definable.comp₂
        (DefinableFunction₂.comp
          (.var _) (.var _)) (.var _)
    case zero => exact ⟨(seqCons (∅) (y)), by simp⟩
    case succ k ih =>
      rcases ih (le_trans le_self_add hk) with ⟨W, SW, hkW, hW₀, hWₛ⟩
      let m₀ := SW.nth (show k < lh W by simp [←hkW])
      have : ∃ m₁, ∀ x' ≤ x - k, ∀ y' ≤ m₀, f x' y' ≤ m₁ := maxf (x - k) m₀
      rcases this with ⟨m₁, hm₁⟩
      exact ⟨W ⁀' m₁, SW.seqCons m₁, by simp [SW, hkW], Seq.subset_seqCons _ _ hW₀, by
        intro l hl m _ m' _ hm hm' x' hx' y' hy'
        rcases show l ≤ k from lt_succ_iff_le.mp hl with (rfl | hl)
        · have hmm₀ : m = m₀ :=
            SW.isMapping.uniq (by simpa [mem_seqCons_iff, ←hkW] using hm) (by simp [m₀])
          have hm'm₁ : m' = m₁ := by
            simpa [SW, hkW, mem_seqCons_iff] using hm'
          simpa [hm'm₁] using hm₁ x' hx' y' (by simp [←hmm₀, hy'])
        · have Hm : (pair (l) (m)) ∈ W := Seq.mem_seqCons_iff_of_lt (by simpa [←hkW]) |>.mp hm
          have Hm' : (pair (l + 1) (m')) ∈ W := Seq.mem_seqCons_iff_of_lt (by simpa [←hkW]) |>.mp hm'
          exact hWₛ l hl m (lt_of_mem_rng Hm) m' (lt_of_mem_rng Hm') Hm Hm' x' hx' y' hy'⟩
  rcases this x (by rfl) with ⟨W, SW, hxW, hW₀, hWₛ⟩
  have : ∀ i ≤ x, ∀ m < W, (pair (x - i) (m)) ∈ W → ∀ x' ≤ i, ∀ y' ≤ m, P x' y' := by
    intro i
    induction i using ISigma1.sigma1_succ_induction
    · apply Definable.imp
        (Definable.comp₂ (.var _) (.const _))
      apply Definable.arithmetic_ball_lt (.const _)
      apply Definable.imp
        (Definable.comp₂
          (.const _)
          (DefinableFunction₂.comp
            (DefinableFunction₂.comp
              (.const _) (.var _)) (.var _)))
      apply Definable.arithmetic_ball_le (.var _)
      apply Definable.arithmetic_ball_le (.var _)
      apply Definable.comp₂ (.var _) (.var _)
    case zero =>
      intro _ _ _ _ _ h y' _
      rcases nonpos_iff_eq_zero.mp h
      exact ind 0 y' (by simp)
    case succ i ih' =>
      intro hi m _ hm x' hx' y' hy'
      have ih : ∀ m < W, (pair (x - i) (m)) ∈ W → ∀ x' ≤ i, ∀ y' ≤ m, P x' y' :=
        ih' (le_trans le_self_add hi)
      refine ind x' y' ?_
      intro x'' hx'' y'' hy''
      let m₁ := SW.nth (show x - i < lh W by simp [←hxW, lt_succ_iff_le])
      have : f x' y' ≤ m₁ :=
        hWₛ (x - (i + 1)) (tsub_lt_iff_left hi |>.mpr (by simp)) m (lt_of_mem_rng hm) m₁
          (by simp [m₁]) hm
          (by
            rw [←Arithmetic.sub_sub,
              sub_add_self_of_le (show 1 ≤ x - i from le_tsub_of_add_le_left hi)]
            simp [m₁])
          x' (by simp [tsub_tsub_cancel_of_le hi, hx']) y' hy'
      exact ih m₁ (by simp [m₁]) (by simp [m₁]) x''
        (lt_succ_iff_le.mp (lt_of_lt_of_le hx'' hx')) y'' (le_trans hy'' this)
  exact this x (by rfl) y (lt_of_mem_rng hW₀) (by simpa using hW₀) x (by rfl) y (by rfl)

lemma bounded_all_sigma1_order_induction' {f : V → V} (hf : 𝚺ᴬ₁-Function₁ f)
    {P : V → V → Prop} (hP : 𝚺ᴬ₁-Relation P)
    (ind : ∀ x y, (∀ x' < x, ∀ y' ≤ f y, P x' y') → P x y) : ∀ x y, P x y :=
  have : 𝚺ᴬ₁-Function₂ (fun _ ↦ f) := DefinableFunction₁.comp (by simp)
  bounded_all_sigma1_order_induction this hP ind

lemma bounded_all_sigma1_order_induction₂ {fy fz : V → V → V → V}
    (hfy : 𝚺ᴬ₁-Function₃ fy) (hfz : 𝚺ᴬ₁-Function₃ fz) {P : V → V → V → Prop} (hP : 𝚺ᴬ₁-Relation₃ P)
    (ind : ∀ x y z, (∀ x' < x, ∀ y' ≤ fy x y z, ∀ z' ≤ fz x y z, P x' y' z') → P x y z) :
    ∀ x y z, P x y z := by
  let Q : V → V → Prop := fun x w ↦ P x (π₁ w) (π₂ w)
  have hQ : 𝚺ᴬ₁-Relation Q := by
    apply Definable.comp₃ (.var _)
      (DefinableFunction₁.comp (.var _))
      (DefinableFunction₁.comp (.var _))
  let f : V → V → V := fun x w ↦ (pair (fy x (π₁ w) (π₂ w)) (fz x (π₁ w) (π₂ w)))
  have hf : 𝚺ᴬ₁-Function₂ f := by
    simp only [f]
    apply DefinableFunction₂.comp
    · apply DefinableFunction₃.comp (.var _)
      · apply DefinableFunction₁.comp (.var _)
      · apply DefinableFunction₁.comp (.var _)
    · apply DefinableFunction₃.comp (.var _)
      · apply DefinableFunction₁.comp (.var _)
      · apply DefinableFunction₁.comp (.var _)
  intro x y z
  simpa [Q] using bounded_all_sigma1_order_induction hf hQ (fun x w ih ↦
    ind x (π₁ w) (π₂ w) (fun x' hx' y' hy' z' hz' ↦ by
      simpa [Q] using ih x' hx' (pair (y') (z')) (pair_le_pair hy' hz')))
    x (pair (y) (z))

lemma bounded_all_sigma1_order_induction₃ {fy fz fw : V → V → V → V → V}
    (hfy : 𝚺ᴬ₁-Function₄ fy) (hfz : 𝚺ᴬ₁-Function₄ fz) (hfw : 𝚺ᴬ₁-Function₄ fw)
    {P : V → V → V → V → Prop} (hP : 𝚺ᴬ₁-Relation₄ P)
    (ind : ∀ x y z w,
      (∀ x' < x, ∀ y' ≤ fy x y z w, ∀ z' ≤ fz x y z w, ∀ w' ≤ fw x y z w, P x' y' z' w') →
        P x y z w) :
    ∀ x y z w, P x y z w := by
  let Q : V → V → Prop := fun x v ↦ P x (π₁ v) (π₁ (π₂ v)) (π₂ (π₂ v))
  have hQ : 𝚺ᴬ₁-Relation Q := by
    apply Definable.comp₄
      (.var _)
      (DefinableFunction₁.comp <| .var _)
      (DefinableFunction₁.comp <| DefinableFunction₁.comp <| .var _)
      (DefinableFunction₁.comp <| DefinableFunction₁.comp <| .var _)
  let f : V → V → V := fun x v ↦
    (pair (fy x (π₁ v) (π₁ (π₂ v)) (π₂ (π₂ v))) ((pair (fz x (π₁ v) (π₁ (π₂ v)) (π₂ (π₂ v))) (fw x (π₁ v) (π₁ (π₂ v)) (π₂ (π₂ v))))))
  have hf : 𝚺ᴬ₁-Function₂ f := by
    simp only [f]
    apply DefinableFunction₂.comp
    · apply DefinableFunction₄.comp
        (.var _)
        (DefinableFunction₁.comp <| .var _)
        (DefinableFunction₁.comp <| DefinableFunction₁.comp <| .var _)
        (DefinableFunction₁.comp <| DefinableFunction₁.comp <| .var _)
    · apply DefinableFunction₂.comp
      · apply DefinableFunction₄.comp
          (.var _)
          (DefinableFunction₁.comp <| .var _)
          (DefinableFunction₁.comp <| DefinableFunction₁.comp <| .var _)
          (DefinableFunction₁.comp <| DefinableFunction₁.comp <| .var _)
      · apply DefinableFunction₄.comp
          (.var _)
          (DefinableFunction₁.comp <| .var _)
          (DefinableFunction₁.comp <| DefinableFunction₁.comp <| .var _)
          (DefinableFunction₁.comp <| DefinableFunction₁.comp <| .var _)
  intro x y z w
  have := bounded_all_sigma1_order_induction hf hQ (fun x v ih ↦
    ind x (π₁ v) (π₁ (π₂ v)) (π₂ (π₂ v)) (fun x' hx' y' hy' z' hz' w' hw' ↦ by
      simpa [Q] using ih x' hx' (pair (y') ((pair (z') (w')))) (pair_le_pair hy' <| pair_le_pair hz' hw')))
    x (pair (y) ((pair (z) (w))))
  simpa [Q] using this

lemma measured_bounded_sigma1_order_induction {m : V → V} {f : V → V} {P : V → Prop}
    (hm : 𝚺ᴬ₁-Function₁ m) (hf : 𝚺ᴬ₁-Function₁ f) (hP : 𝚺ᴬ₁-Predicate P)
    (H : ∀ a, (∀ b ≤ f a, m b < m a → P b) → P a) : ∀ a, P a := by
  let Q : V → V → Prop := fun k x ↦ m x ≤ k → P x
  have hQ : 𝚺ᴬ₁-Relation Q := by unfold Q; aesop (config := { terminal := true }) (rule_sets := [Definability])
  have : ∀ x y, Q x y := bounded_all_sigma1_order_induction' hf hQ fun k a ih hm ↦
    H a fun b hb hba ↦ ih (m b) (lt_of_le_of_lt' hm hba) b hb (by rfl)
  intro a
  exact this (m a) a (by rfl)

end ISigma1

section Induction

variable (m : ℕ) [Fact (1 ≤ m)] [V↓[ℒₒᵣ] ⊧* 𝗜𝗡𝗗 𝚺 m]

lemma sigma_or_pi_succ_induction {P Q : V → Prop} (hP : 𝚺ᴬ_[m]-Predicate P)
    (hQ : 𝚷ᴬ_[m]-Predicate Q)
    (zero : P 0 ∨ Q 0) (succ : ∀ x, P x ∨ Q x → P (x + 1) ∨ Q (x + 1)) : ∀ x, P x ∨ Q x := by
  have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := mod_ISigma_of_le (show 1 ≤ m from Fact.out)
  intro a
  have : ∃ p < Exp.exp (a + 1), ∀ x ≤ a, x ∈ p ↔ P x := by
    simpa [lt_succ_iff_le] using finset_comprehension hP (a + 1)
  rcases this with ⟨p, _, hp⟩
  have : ∃ q < Exp.exp (a + 1), ∀ x ≤ a, x ∈ q ↔ Q x := by
    simpa [lt_succ_iff_le] using finset_comprehension hQ (a + 1)
  rcases this with ⟨q, _, hq⟩
  have : ∀ x ≤ a, x ∈ p ∨ x ∈ q := by
    intro x hx
    induction x using ISigma1.sigma1_succ_induction
    · clear hp hq zero succ
      aesop (config := { terminal := true }) (rule_sets := [Definability])
    case zero => simpa [hp, hq] using zero
    case succ x ih =>
      have hx' : x ≤ a := le_trans le_self_add hx
      have : P x ∨ Q x := by simpa [hp x hx', hq x hx'] using ih hx'
      simpa [hp (x + 1) hx, hq (x + 1) hx] using succ x this
  have := this a (by rfl)
  simpa [hp, hq] using this

lemma sigma_or_pi_order_induction {P Q : V → Prop} (hP : 𝚺ᴬ_[m]-Predicate P)
    (hQ : 𝚷ᴬ_[m]-Predicate Q)
    (ind : ∀ x, (∀ y < x, P y ∨ Q y) → P x ∨ Q x) : ∀ x, P x ∨ Q x := by
  have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := mod_ISigma_of_le (show 1 ≤ m from Fact.out)
  intro a
  have : ∃ p < Exp.exp (a + 1), ∀ x ≤ a, x ∈ p ↔ P x := by
    simpa [lt_succ_iff_le] using finset_comprehension hP (a + 1)
  rcases this with ⟨p, _, hp⟩
  have : ∃ q < Exp.exp (a + 1), ∀ x ≤ a, x ∈ q ↔ Q x := by
    simpa [lt_succ_iff_le] using finset_comprehension hQ (a + 1)
  rcases this with ⟨q, _, hq⟩
  have : ∀ x ≤ a, x ∈ p ∨ x ∈ q := by
    intro x hx
    induction x using ISigma1.sigma1_order_induction
    · clear hp hq ind
      apply FFL.FirstOrder.Bounding.HierarchySymbol.Definable.imp
      · simp_all only [SigmaPiDelta.alt_sigma, Fin.isValue]
        apply FFL.FirstOrder.Bounding.HierarchySymbol.Definable.comp₂
        · simp [Fin.isValue]
        · simp
      · apply FFL.FirstOrder.Bounding.HierarchySymbol.Definable.or
        · apply FFL.FirstOrder.Bounding.HierarchySymbol.Definable.comp₂
          · simp
          · simp
        · apply FFL.FirstOrder.Bounding.HierarchySymbol.Definable.comp₂
          · simp
          · simp
    case ind z ih =>
      have : P z ∨ Q z :=
        ind z (fun y hy ↦ by
          have hya : y ≤ a := le_trans (le_of_lt hy) hx
          have : y ∈ p ∨ y ∈ q := ih y hy hya
          simpa [hp, hq, hya] using this)
      simpa [hp, hq, hx] using this
  simpa [hp, hq] using this a (by rfl)

end Induction

end FFL.FirstOrder.Arithmetic
end

section
/-! unit: Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Formula.Basic (from Vendor/Foundation/FirstOrder/Arithmetic/Bootstrapping/Syntax/Formula/Basic.lean) -/


section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FFL.FirstOrder.Arithmetic.Bootstrapping

open FFL.FirstOrder.Bounding (HierarchySymbol)

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

variable {L : Language} [L.Encodable] [L.LORDefinable]

noncomputable def qqRel (k r v : V) : V := (pair (0) ((pair (k) ((pair (r) (v)))))) + 1

noncomputable def qqNRel (k r v : V) : V := (pair (1) ((pair (k) ((pair (r) (v)))))) + 1

noncomputable def qqVerum : V := (pair (2) (0)) + 1

noncomputable def qqFalsum : V := (pair (3) (0)) + 1

noncomputable def qqAnd (p q : V) : V := (pair (4) ((pair (p) (q)))) + 1

noncomputable def qqOr (p q : V) : V := (pair (5) ((pair (p) (q)))) + 1

noncomputable def qqAll (p : V) : V := (pair (6) (p)) + 1

noncomputable def qqExs (p : V) : V := (pair (7) (p)) + 1

scoped prefix:max "^rel " => qqRel

scoped prefix:max "^nrel " => qqNRel

scoped notation "^⊤" => qqVerum

scoped notation "^⊥" => qqFalsum

scoped notation p:69 " ^⋏ " q:70 => qqAnd p q

scoped notation p:68 " ^⋎ " q:69 => qqOr p q

scoped notation "^∀ " p:64 => qqAll p

scoped notation "^∃ " p:64 => qqExs p

section

def _root_.FFL.FirstOrder.Arithmetic.qqRelDef : 𝚺ᴬ₀.Semisentence 4 :=
  .mkSigma (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 0) (@HWedge.hWedge _ _ _ Wedge.instHWedge (pair₄Def ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.numeral 0) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> (![]))))))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 1), (Semiterm.Operator.Add.add.operator ![(FFL.FirstOrder.Semiterm.bvar 0), (FFL.FirstOrder.Semiterm.numeral 1)])])))

def _root_.FFL.FirstOrder.Arithmetic.qqNRelDef : 𝚺ᴬ₀.Semisentence 4 :=
  .mkSigma (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 0) (@HWedge.hWedge _ _ _ Wedge.instHWedge (pair₄Def ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.numeral 1) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> (![]))))))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 1), (Semiterm.Operator.Add.add.operator ![(FFL.FirstOrder.Semiterm.bvar 0), (FFL.FirstOrder.Semiterm.numeral 1)])])))

def _root_.FFL.FirstOrder.Arithmetic.qqVerumDef : 𝚺ᴬ₀.Semisentence 1 :=
  .mkSigma (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 0) (@HWedge.hWedge _ _ _ Wedge.instHWedge (pairDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.numeral 2) :> ((FFL.FirstOrder.Semiterm.numeral 0) :> (![]))))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 1), (Semiterm.Operator.Add.add.operator ![(FFL.FirstOrder.Semiterm.bvar 0), (FFL.FirstOrder.Semiterm.numeral 1)])])))

def _root_.FFL.FirstOrder.Arithmetic.qqFalsumDef : 𝚺ᴬ₀.Semisentence 1 :=
  .mkSigma (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 0) (@HWedge.hWedge _ _ _ Wedge.instHWedge (pairDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.numeral 3) :> ((FFL.FirstOrder.Semiterm.numeral 0) :> (![]))))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 1), (Semiterm.Operator.Add.add.operator ![(FFL.FirstOrder.Semiterm.bvar 0), (FFL.FirstOrder.Semiterm.numeral 1)])])))

def _root_.FFL.FirstOrder.Arithmetic.qqAndDef : 𝚺ᴬ₀.Semisentence 3 :=
  .mkSigma (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 0) (@HWedge.hWedge _ _ _ Wedge.instHWedge (pair₃Def ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.numeral 4) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> (![])))))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 1), (Semiterm.Operator.Add.add.operator ![(FFL.FirstOrder.Semiterm.bvar 0), (FFL.FirstOrder.Semiterm.numeral 1)])])))

def _root_.FFL.FirstOrder.Arithmetic.qqOrDef : 𝚺ᴬ₀.Semisentence 3 :=
  .mkSigma (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 0) (@HWedge.hWedge _ _ _ Wedge.instHWedge (pair₃Def ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.numeral 5) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> (![])))))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 1), (Semiterm.Operator.Add.add.operator ![(FFL.FirstOrder.Semiterm.bvar 0), (FFL.FirstOrder.Semiterm.numeral 1)])])))

def _root_.FFL.FirstOrder.Arithmetic.qqAllDef : 𝚺ᴬ₀.Semisentence 2 :=
  .mkSigma (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 0) (@HWedge.hWedge _ _ _ Wedge.instHWedge (pairDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.numeral 6) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> (![]))))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 1), (Semiterm.Operator.Add.add.operator ![(FFL.FirstOrder.Semiterm.bvar 0), (FFL.FirstOrder.Semiterm.numeral 1)])])))

def _root_.FFL.FirstOrder.Arithmetic.qqExsDef : 𝚺ᴬ₀.Semisentence 2 :=
  .mkSigma (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 0) (@HWedge.hWedge _ _ _ Wedge.instHWedge (pairDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.numeral 7) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> (![]))))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 1), (Semiterm.Operator.Add.add.operator ![(FFL.FirstOrder.Semiterm.bvar 0), (FFL.FirstOrder.Semiterm.numeral 1)])])))

instance qqRel_defined : 𝚺ᴬ₀-Function₃ (qqRel : V → V → V → V) via qqRelDef :=
  .mk fun v ↦ by simp_all [qqRelDef, qqRel]

instance qqNRel_defined : 𝚺ᴬ₀-Function₃ (qqNRel : V → V → V → V) via qqNRelDef :=
  .mk fun v ↦ by simp_all [qqNRelDef, qqNRel]

instance qqVerum_defined : 𝚺ᴬ₀-Function₀ (qqVerum : V) via qqVerumDef :=
  .mk fun v ↦ by simp_all [qqVerumDef, qqVerum]

instance qqFalsum_defined : 𝚺ᴬ₀-Function₀ (qqFalsum : V) via qqFalsumDef :=
  .mk fun v ↦ by simp_all [qqFalsumDef, qqFalsum]

instance qqAnd_defined : 𝚺ᴬ₀-Function₂ (qqAnd : V → V → V) via qqAndDef :=
  .mk fun v ↦ by simp_all [qqAndDef, qqAnd]

instance qqOr_defined : 𝚺ᴬ₀-Function₂ (qqOr : V → V → V) via qqOrDef :=
  .mk fun v ↦ by simp_all [qqOrDef, numeral_eq_natCast, qqOr]

instance qqForall_defined : 𝚺ᴬ₀-Function₁ (qqAll : V → V) via qqAllDef :=
  .mk fun v ↦ by simp_all [qqAllDef, numeral_eq_natCast, qqAll]

instance qqExsists_defined : 𝚺ᴬ₀-Function₁ (qqExs : V → V) via qqExsDef :=
  .mk fun v ↦ by simp_all [qqExsDef, numeral_eq_natCast, qqExs]

instance (ℌ : HierarchySymbol ℬ[<, ℒₒᵣ]) :
    ℌ-Function₃ (qqRel : V → V → V → V) :=
  .of_zero qqRel_defined.to_definable

instance (ℌ : HierarchySymbol ℬ[<, ℒₒᵣ]) :
    ℌ-Function₃ (qqNRel : V → V → V → V) :=
  .of_zero qqNRel_defined.to_definable

instance (ℌ : HierarchySymbol ℬ[<, ℒₒᵣ]) :
    ℌ-Function₂ (qqAnd : V → V → V) :=
  .of_zero qqAnd_defined.to_definable

instance (ℌ : HierarchySymbol ℬ[<, ℒₒᵣ]) :
    ℌ-Function₂ (qqOr : V → V → V) :=
  .of_zero qqOr_defined.to_definable

instance (ℌ : HierarchySymbol ℬ[<, ℒₒᵣ]) :
    ℌ-Function₁ (qqAll : V → V) :=
  .of_zero qqForall_defined.to_definable

instance (ℌ : HierarchySymbol ℬ[<, ℒₒᵣ]) :
    ℌ-Function₁ (qqExs : V → V) :=
  .of_zero qqExsists_defined.to_definable

end

@[simp] lemma qqRel_inj (k₁ r₁ v₁ k₂ r₂ v₂ : V) :
    ^rel k₁ r₁ v₁ = ^rel k₂ r₂ v₂ ↔ k₁ = k₂ ∧ r₁ = r₂ ∧ v₁ = v₂ := by simp [qqRel]
@[simp] lemma qqNRel_inj (k₁ r₁ v₁ k₂ r₂ v₂ : V) :
    ^nrel k₁ r₁ v₁ = ^nrel k₂ r₂ v₂ ↔ k₁ = k₂ ∧ r₁ = r₂ ∧ v₁ = v₂ := by simp [qqNRel]
@[simp] lemma qqAnd_inj (p₁ q₁ p₂ q₂ : V) :
    p₁ ^⋏ q₁ = p₂ ^⋏ q₂ ↔ p₁ = p₂ ∧ q₁ = q₂ := by simp [qqAnd]
@[simp] lemma qqOr_inj (p₁ q₁ p₂ q₂ : V) :
    p₁ ^⋎ q₁ = p₂ ^⋎ q₂ ↔ p₁ = p₂ ∧ q₁ = q₂ := by simp [qqOr]
@[simp] lemma qqAll_inj (p₁ p₂ : V) : ^∀ p₁ = ^∀ p₂ ↔ p₁ = p₂ := by simp [qqAll]
@[simp] lemma qqExs_inj (p₁ p₂ : V) : ^∃ p₁ = ^∃ p₂ ↔ p₁ = p₂ := by simp [qqExs]

@[simp] lemma arity_lt_rel (k r v : V) : k < ^rel k r v :=
  le_iff_lt_succ.mp <| le_trans (le_pair_left k (pair (r) (v))) <| le_pair_right _ _
@[simp] lemma r_lt_rel (k r v : V) : r < ^rel k r v :=
  le_iff_lt_succ.mp <| le_trans (le_trans (le_pair_left _ _) <| le_pair_right _ _) <|
    le_pair_right _ _
@[simp] lemma v_lt_rel (k r v : V) : v < ^rel k r v :=
  le_iff_lt_succ.mp <| le_trans (le_trans (le_pair_right _ _) <| le_pair_right _ _) <|
    le_pair_right _ _

@[simp] lemma arity_lt_nrel (k r v : V) : k < ^nrel k r v :=
  le_iff_lt_succ.mp <| le_trans (le_pair_left _ _) <| le_pair_right _ _
@[simp] lemma r_lt_nrel (k r v : V) : r < ^nrel k r v :=
  le_iff_lt_succ.mp <| le_trans (le_trans (le_pair_left _ _) <| le_pair_right _ _) <|
    le_pair_right _ _
@[simp] lemma v_lt_nrel (k r v : V) : v < ^nrel k r v :=
  le_iff_lt_succ.mp <| le_trans (le_trans (le_pair_right _ _) <| le_pair_right _ _) <|
    le_pair_right _ _

lemma nth_lt_qqRel_of_lt {i k r v : V} (hi : i < len v) : v.[i] < ^rel k r v :=
  lt_trans (nth_lt_self hi) (v_lt_rel _ _ _)

lemma nth_lt_qqNRel_of_lt {i k r v : V} (hi : i < len v) : v.[i] < ^nrel k r v :=
  lt_trans (nth_lt_self hi) (v_lt_nrel _ _ _)

@[simp] lemma lt_K!_left (p q : V) : p < p ^⋏ q :=
  le_iff_lt_succ.mp <| le_trans (le_pair_left _ _) <| le_pair_right _ _
@[simp] lemma lt_K!_right (p q : V) : q < p ^⋏ q :=
  le_iff_lt_succ.mp <| le_trans (le_pair_right _ _) <| le_pair_right _ _

@[simp] lemma lt_or_left (p q : V) : p < p ^⋎ q :=
  le_iff_lt_succ.mp <| le_trans (le_pair_left _ _) <| le_pair_right _ _
@[simp] lemma lt_or_right (p q : V) : q < p ^⋎ q :=
  le_iff_lt_succ.mp <| le_trans (le_pair_right _ _) <| le_pair_right _ _

@[simp] lemma lt_forall (p : V) : p < ^∀ p := le_iff_lt_succ.mp <| le_pair_right _ _

@[simp] lemma lt_exists (p : V) : p < ^∃ p := le_iff_lt_succ.mp <| le_pair_right _ _

namespace FormalizedFormula

variable (L)

def Phi (C : Set V) (p : V) : Prop :=
  (∃ k R v, L.IsRel k R ∧ IsUTermVec L k v ∧ p = ^rel k R v) ∨
  (∃ k R v, L.IsRel k R ∧ IsUTermVec L k v ∧ p = ^nrel k R v) ∨
  (p = ^⊤) ∨
  (p = ^⊥) ∨
  (∃ p₁ p₂, p₁ ∈ C ∧ p₂ ∈ C ∧ p = p₁ ^⋏ p₂) ∨
  (∃ p₁ p₂, p₁ ∈ C ∧ p₂ ∈ C ∧ p = p₁ ^⋎ p₂) ∨
  (∃ p₁, p₁ ∈ C ∧ p = ^∀ p₁) ∨
  (∃ p₁, p₁ ∈ C ∧ p = ^∃ p₁)

private lemma phi_iff (C p : V) :
    Phi L {x | x ∈ C} p ↔
    (∃ k < p, ∃ r < p, ∃ v < p, L.IsRel k r ∧ IsUTermVec L k v ∧ p = ^rel k r v) ∨
    (∃ k < p, ∃ r < p, ∃ v < p, L.IsRel k r ∧ IsUTermVec L k v ∧ p = ^nrel k r v) ∨
    (p = ^⊤) ∨
    (p = ^⊥) ∨
    (∃ p₁ < p, ∃ p₂ < p, p₁ ∈ C ∧ p₂ ∈ C ∧ p = p₁ ^⋏ p₂) ∨
    (∃ p₁ < p, ∃ p₂ < p, p₁ ∈ C ∧ p₂ ∈ C ∧ p = p₁ ^⋎ p₂) ∨
    (∃ p₁ < p, p₁ ∈ C ∧ p = ^∀ p₁) ∨
    (∃ p₁ < p, p₁ ∈ C ∧ p = ^∃ p₁) where
  mp := by
    rintro (⟨k, r, v, hkr, hv, rfl⟩ | ⟨k, r, v, hkr, hv, rfl⟩ | rfl | rfl |
      ⟨q, r, hp, hq, rfl⟩ | ⟨q, r, hp, hq, rfl⟩ | ⟨q, h, rfl⟩ | ⟨q, h, rfl⟩)
    · left; refine ⟨k, ?_, r, ?_, v, ?_, hkr, hv, rfl⟩ <;> simp;
    · right; left; refine ⟨k, ?_, r, ?_, v, ?_, hkr, hv, rfl⟩ <;> simp;
    · right; right; left; rfl;
    · right; right; right; left; rfl;
    · right; right; right; right; (try left); refine ⟨q, ?_, r, ?_, hp, hq, rfl⟩ <;> simp;
    · right; right; right; right; right; (try left); refine ⟨q, ?_, r, ?_, hp, hq, rfl⟩ <;> simp;
    · right; right; right; right; right; right; (try left); refine ⟨q, ?_, h, rfl⟩; simp;
    · right; right; right; right; right; right; right; (try left); refine ⟨q, ?_, h, rfl⟩; simp;
  mpr := by
    unfold Phi;
    rintro (⟨k, _, r, _, v, _, hkr, hv, rfl⟩ | ⟨k, _, r, _, v, _, hkr, hv, rfl⟩ | rfl | rfl |
      ⟨q, _, r, _, hq, hr, rfl⟩ | ⟨q, _, r, _, hq, hr, rfl⟩ | ⟨q, _, hq, rfl⟩ | ⟨q, _, hq, rfl⟩)
    · left; exact ⟨k, r, v, hkr, hv, rfl⟩;
    · right; left; exact ⟨k, r, v, hkr, hv, rfl⟩;
    · right; right; left; rfl;
    · right; right; right; left; rfl;
    · right; right; right; right; (try left); exact ⟨q, r, hq, hr, rfl⟩;
    · right; right; right; right; right; (try left); exact ⟨q, r, hq, hr, rfl⟩;
    · right; right; right; right; right; right; (try left); exact ⟨q, hq, rfl⟩;
    · right; right; right; right; right; right; right; (try left); exact ⟨q, hq, rfl⟩;

def formulaAux : 𝚺ᴬ₀.Semisentence 2 := .mkSigma
  (@HVee.hVee _ _ _ Vee.instHVee (qqVerumDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))) (@HVee.hVee _ _ _ Vee.instHVee (qqFalsumDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))) (@HVee.hVee _ _ _ Vee.instHVee (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 0) (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 1) (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Mem.mem ![(FFL.FirstOrder.Semiterm.bvar 1), (FFL.FirstOrder.Semiterm.bvar 3)]) (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Mem.mem ![(FFL.FirstOrder.Semiterm.bvar 0), (FFL.FirstOrder.Semiterm.bvar 3)]) (qqAndDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))))))))) (@HVee.hVee _ _ _ Vee.instHVee (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 0) (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 1) (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Mem.mem ![(FFL.FirstOrder.Semiterm.bvar 1), (FFL.FirstOrder.Semiterm.bvar 3)]) (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Mem.mem ![(FFL.FirstOrder.Semiterm.bvar 0), (FFL.FirstOrder.Semiterm.bvar 3)]) (qqOrDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))))))))) (@HVee.hVee _ _ _ Vee.instHVee (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 0) (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Mem.mem ![(FFL.FirstOrder.Semiterm.bvar 0), (FFL.FirstOrder.Semiterm.bvar 2)]) (qqAllDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![])))))) (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 0) (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Mem.mem ![(FFL.FirstOrder.Semiterm.bvar 0), (FFL.FirstOrder.Semiterm.bvar 2)]) (qqExsDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![])))))))))))

noncomputable def blueprint : Fixpoint.Blueprint 0 := ⟨.mkDelta
  (.mkSigma
    (@HVee.hVee _ _ _ Vee.instHVee (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 0) (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 1) (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 2) (@HWedge.hWedge _ _ _ Wedge.instHWedge (L.isRel ⇜ ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge ((isUTermVec L).sigma ⇜ ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![])))) (qqRelDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))))))))))) (@HVee.hVee _ _ _ Vee.instHVee (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 0) (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 1) (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 2) (@HWedge.hWedge _ _ _ Wedge.instHWedge (L.isRel ⇜ ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge ((isUTermVec L).sigma ⇜ ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![])))) (qqNRelDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))))))))))) (formulaAux ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))))))
  (.mkPi
    (@HVee.hVee _ _ _ Vee.instHVee (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 0) (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 1) (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 2) (@HWedge.hWedge _ _ _ Wedge.instHWedge (L.isRel ⇜ ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge ((isUTermVec L).pi ⇜ ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![])))) (qqRelDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))))))))))) (@HVee.hVee _ _ _ Vee.instHVee (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 0) (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 1) (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 2) (@HWedge.hWedge _ _ _ Wedge.instHWedge (L.isRel ⇜ ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge ((isUTermVec L).pi ⇜ ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![])))) (qqNRelDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))))))))))) (formulaAux ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))))))⟩

def construction : Fixpoint.Construction V (blueprint L) where
  Φ := fun _ ↦ Phi L
  defined := .mk <| by
    constructor
    · intro v
      simp [blueprint]
    · intro v
      symm
      simpa [blueprint, formulaAux] using phi_iff L _ _
  monotone := by
    unfold Phi;
    rintro C C' hC _ x (h | h | h | h | ⟨q, r, hqC, hrC, rfl⟩ | ⟨q, r, hqC, hrC, rfl⟩ |
      ⟨q, hqC, rfl⟩ | ⟨q, hqC, rfl⟩)
    · left; exact h;
    · right; left; exact h;
    · right; right; left; exact h;
    · right; right; right; left; exact h;
    · right; right; right; right; (try left); exact ⟨q, r, hC hqC, hC hrC, rfl⟩;
    · right; right; right; right; right; (try left); exact ⟨q, r, hC hqC, hC hrC, rfl⟩;
    · right; right; right; right; right; right; (try left); exact ⟨q, hC hqC, rfl⟩;
    · right; right; right; right; right; right; right; (try left); exact ⟨q, hC hqC, rfl⟩;

instance : (construction L).StrongFinite V where
  strong_finite := by
    unfold construction Phi;
    rintro C _ x (h | h | h | h | ⟨q, r, hqC, hrC, rfl⟩ | ⟨q, r, hqC, hrC, rfl⟩ |
      ⟨q, hqC, rfl⟩ | ⟨q, hqC, rfl⟩)
    · left; exact h;
    · right; left; exact h;
    · right; right; left; exact h;
    · right; right; right; left; exact h;
    · right; right; right; right; (try left); exact ⟨q, r, by simp [hqC], by simp [hrC], rfl⟩;
    · right; right; right; right; right; (try left); exact ⟨q, r, by simp [hqC], by simp [hrC], rfl⟩;
    · right; right; right; right; right; right; (try left); exact ⟨q, by simp [hqC], rfl⟩;
    · right; right; right; right; right; right; right; (try left); exact ⟨q, by simp [hqC], rfl⟩;

end FormalizedFormula

variable (L)

def IsUFormula : V → Prop := (FormalizedFormula.construction L).Fixpoint ![]

noncomputable def isUFormula : 𝚫ᴬ₁.Semisentence 1 := (FormalizedFormula.blueprint L).fixpointDefΔ₁

variable {L}

namespace IsUFormula

open FormalizedFormula

section

instance defined : 𝚫ᴬ₁-Predicate IsUFormula (V := V) L via isUFormula L :=
  (construction L).fixpoint_definedΔ₁

instance definable : 𝚫ᴬ₁-Predicate IsUFormula (V := V) L := IsUFormula.defined.to_definable

instance definable' (Γ m) : Γᴬ_[m + 1]-Predicate IsUFormula (V := V) L :=
  IsUFormula.definable.of_deltaOne

end

lemma case_iff {p : V} :
    IsUFormula L p ↔
    (∃ k R v, L.IsRel k R ∧ IsUTermVec L k v ∧ p = ^rel k R v) ∨
    (∃ k R v, L.IsRel k R ∧ IsUTermVec L k v ∧ p = ^nrel k R v) ∨
    (p = ^⊤) ∨
    (p = ^⊥) ∨
    (∃ p₁ p₂, IsUFormula L p₁ ∧ IsUFormula L p₂ ∧ p = p₁ ^⋏ p₂) ∨
    (∃ p₁ p₂, IsUFormula L p₁ ∧ IsUFormula L p₂ ∧ p = p₁ ^⋎ p₂) ∨
    (∃ p₁, IsUFormula L p₁ ∧ p = ^∀ p₁) ∨
    (∃ p₁, IsUFormula L p₁ ∧ p = ^∃ p₁) :=
  (construction L).case

alias ⟨case, mk⟩ := case_iff

set_option linter.flexible false in
@[simp] lemma rel {k r v : V} :
    IsUFormula L (^rel k r v) ↔ L.IsRel k r ∧ IsUTermVec L k v :=
  ⟨by intro h
      rcases h.case with (⟨k, r, v, hkr, hv, h⟩ | ⟨_, _, _, _, _, h⟩ | h | h |
        ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩) <;>
          simp [qqRel, qqNRel, qqVerum, qqFalsum, qqAnd, qqOr, qqAll, qqExs] at h
      · rcases h with ⟨rfl, rfl, rfl, rfl⟩; exact ⟨hkr, hv⟩,
   by rintro ⟨hkr, hv⟩
      exact mk <| by left; exact ⟨k, r, v, hkr, hv, rfl⟩⟩

set_option linter.flexible false in
@[simp] lemma nrel {k r v : V} :
    IsUFormula L (^nrel k r v) ↔ L.IsRel k r ∧ IsUTermVec L k v :=
  ⟨by intro h
      rcases h.case with (⟨_, _, _, _, _, h⟩ | ⟨k, r, v, hkr, hv, h⟩ | h | h |
        ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩) <;>
          simp [qqRel, qqNRel, qqVerum, qqFalsum, qqAnd, qqOr, qqAll, qqExs] at h
      · rcases h with ⟨rfl, rfl, rfl, rfl⟩; exact ⟨hkr, hv⟩,
   by rintro ⟨hkr, hv⟩
      exact mk <| by right; left; exact ⟨k, r, v, hkr, hv, rfl⟩⟩

@[simp] lemma verum : IsUFormula L (^⊤ : V) :=
  mk <| by right; right; left; rfl

@[simp] lemma falsum : IsUFormula L (^⊥ : V) :=
  mk <| by right; right; right; left; rfl

set_option linter.flexible false in
@[simp] lemma and {p q : V} :
    IsUFormula L (p ^⋏ q) ↔ IsUFormula L p ∧ IsUFormula L q :=
  ⟨by intro h
      rcases h.case with (⟨_, _, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ | h | h |
        ⟨_, _, hp, hq, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩) <;>
          simp [qqRel, qqNRel, qqVerum, qqFalsum, qqAnd, qqOr, qqAll, qqExs] at h
      · rcases h with ⟨rfl, rfl, rfl, rfl⟩; exact ⟨hp, hq⟩,
   by rintro ⟨hp, hq⟩
      exact mk <| by right; right; right; right; (try left); exact ⟨p, q, hp, hq, rfl⟩⟩

set_option linter.flexible false in
@[simp] lemma or {p q : V} :
    IsUFormula L (p ^⋎ q) ↔ IsUFormula L p ∧ IsUFormula L q :=
  ⟨by intro h
      rcases h.case with (⟨_, _, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ | h | h |
        ⟨_, _, _, _, h⟩ | ⟨_, _, hp, hq, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩) <;>
          simp [qqRel, qqNRel, qqVerum, qqFalsum, qqAnd, qqOr, qqAll, qqExs] at h
      · rcases h with ⟨rfl, rfl, rfl, rfl⟩; exact ⟨hp, hq⟩,
   by rintro ⟨hp, hq⟩
      exact mk <| by right; right; right; right; right; (try left); exact ⟨p, q, hp, hq, rfl⟩⟩

set_option linter.flexible false in
@[simp] lemma all {p : V} :
    IsUFormula L (^∀ p) ↔ IsUFormula L p :=
  ⟨by intro h
      rcases h.case with (⟨_, _, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ | h | h |
        ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, hp, h⟩ | ⟨_, _, h⟩) <;>
          simp [qqRel, qqNRel, qqVerum, qqFalsum, qqAnd, qqOr, qqAll, qqExs] at h
      · rcases h with ⟨rfl, rfl, rfl, rfl⟩; exact hp,
   by rintro hp
      exact mk <| by right; right; right; right; right; right; (try left); exact ⟨p, hp, rfl⟩⟩

set_option linter.flexible false in
@[simp] lemma ex {p : V} :
    IsUFormula L (^∃ p) ↔ IsUFormula L p :=
  ⟨by intro h
      rcases h.case with (⟨_, _, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ | h | h |
        ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, hp, h⟩) <;>
          simp [qqRel, qqNRel, qqVerum, qqFalsum, qqAnd, qqOr, qqAll, qqExs] at h
      · rcases h with ⟨rfl, rfl, rfl, rfl⟩; exact hp,
   by rintro hp
      exact mk <| by right; right; right; right; right; right; right; (try left); exact ⟨p, hp, rfl⟩⟩

lemma pos {p : V} (h : IsUFormula L p) : 0 < p := by
  rcases h.case with (⟨_, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ |
    ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩) <;>
    simp [qqRel, qqNRel, qqVerum, qqFalsum, qqAnd, qqOr, qqAll, qqExs]

--lemma IsSemiformula.pos {n p : V} (h : Semiformula L n p) : 0 < p := h.1.pos

@[simp] lemma not_zero : ¬IsUFormula L (0 : V) := by intro h; simpa using h.pos

-- @[simp] lemma IsSemiformula.not_zero (m : V) : ¬Semiformula L m (0 : V) := by
--   intro h; simpa using h.pos

/-
@[simp] lemma IsSemiformula.rel {k r v : V} :
    IsUFormula L (^rel k r v) ↔ L.IsRel k r ∧ IsUTermVec L k v := by simp
@[simp] lemma IsSemiformula.nrel {n k r v : V} :
    Semiformula L n (^nrel n k r v) ↔ L.IsRel k r ∧ SemitermVec L k n v := by simp [IsSemiformula]
@[simp] lemma IsSemiformula.verum (n : V) : Semiformula L n ^⊤[n] := by simp [IsSemiformula]
@[simp] lemma IsSemiformula.falsum (n : V) : Semiformula L n ^⊥[n] := by simp [IsSemiformula]
@[simp] lemma IsSemiformula.and {n p q : V} :
    Semiformula L n (p ^⋏ q) ↔ Semiformula L n p ∧ Semiformula L n q := by simp [IsSemiformula]
@[simp] lemma IsSemiformula.or {n p q : V} :
    Semiformula L n (p ^⋎ q) ↔ Semiformula L n p ∧ Semiformula L n q := by simp [IsSemiformula]
@[simp] lemma IsSemiformula.all {n p : V} :
    Semiformula L n (^∀ p) ↔ Semiformula L (n + 1) p := by simp [IsSemiformula]
@[simp] lemma IsSemiformula.exs {n p : V} :
    Semiformula L n (^∃ p) ↔ Semiformula L (n + 1) p := by simp [IsSemiformula]
-/

lemma induction1 (Γ : Polarity) {P : V → Prop} (hP : Γᴬ_[1]-Predicate P)
    (hrel : ∀ k r v, L.IsRel k r → IsUTermVec L k v → P (^rel k r v))
    (hnrel : ∀ k r v, L.IsRel k r → IsUTermVec L k v → P (^nrel k r v))
    (hverum : P ^⊤)
    (hfalsum : P ^⊥)
    (hand : ∀ p q, IsUFormula L p → IsUFormula L q → P p → P q → P (p ^⋏ q))
    (hor : ∀ p q, IsUFormula L p → IsUFormula L q → P p → P q → P (p ^⋎ q))
    (hall : ∀ p, IsUFormula L p → P p → P (^∀ p))
    (hexs : ∀ p, IsUFormula L p → P p → P (^∃ p)) :
    ∀ p, IsUFormula L p → P p :=
  (construction L).induction (v := ![]) hP (by
    rintro C hC x (⟨k, r, v, hkr, hv, rfl⟩ | ⟨k, r, v, hkr, hv, rfl⟩ | ⟨n, rfl⟩ | ⟨n, rfl⟩ |
      ⟨p, q, hp, hq, rfl⟩ | ⟨p, q, hp, hq, rfl⟩ | ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
    · exact hrel k r v hkr hv
    · exact hnrel k r v hkr hv
    · exact hverum
    · exact hfalsum
    · exact hand p q (hC p hp).1 (hC q hq).1 (hC p hp).2 (hC q hq).2
    · exact hor p q (hC p hp).1 (hC q hq).1 (hC p hp).2 (hC q hq).2
    · exact hall p (hC p hp).1 (hC p hp).2
    · exact hexs p (hC p hp).1 (hC p hp).2)

lemma ISigma1.sigma1_succ_induction {P : V → Prop} (hP : 𝚺ᴬ₁-Predicate P)
    (hrel : ∀ k r v, L.IsRel k r → IsUTermVec L k v → P (^rel k r v))
    (hnrel : ∀ k r v, L.IsRel k r → IsUTermVec L k v → P (^nrel k r v))
    (hverum : P ^⊤)
    (hfalsum : P ^⊥)
    (hand : ∀ p q, IsUFormula L p → IsUFormula L q → P p → P q → P (p ^⋏ q))
    (hor : ∀ p q, IsUFormula L p → IsUFormula L q → P p → P q → P (p ^⋎ q))
    (hall : ∀ p, IsUFormula L p → P p → P (^∀ p))
    (hexs : ∀ p, IsUFormula L p → P p → P (^∃ p)) :
    ∀ p, IsUFormula L p → P p :=
  induction1 𝚺 hP hrel hnrel hverum hfalsum hand hor hall hexs

lemma ISigma1.pi1_succ_induction {P : V → Prop} (hP : 𝚷ᴬ₁-Predicate P)
    (hrel : ∀ k r v, L.IsRel k r → IsUTermVec L k v → P (^rel k r v))
    (hnrel : ∀ k r v, L.IsRel k r → IsUTermVec L k v → P (^nrel k r v))
    (hverum : P ^⊤)
    (hfalsum : P ^⊥)
    (hand : ∀ p q, IsUFormula L p → IsUFormula L q → P p → P q → P (p ^⋏ q))
    (hor : ∀ p q, IsUFormula L p → IsUFormula L q → P p → P q → P (p ^⋎ q))
    (hall : ∀ p, IsUFormula L p → P p → P (^∀ p))
    (hexs : ∀ p, IsUFormula L p → P p → P (^∃ p)) :
    ∀ p, IsUFormula L p → P p :=
  induction1 𝚷 hP hrel hnrel hverum hfalsum hand hor hall hexs

/-
lemma IsSemiformula.induction (Γ) {P : V → V → Prop} (hP : Γᴬ_[1]-Relation P)
    (hrel : ∀ n k r v, L.IsRel k r → SemitermVec L k n v → P n (^rel n k r v))
    (hnrel : ∀ n k r v, L.IsRel k r → SemitermVec L k n v → P n (^nrel n k r v))
    (hverum : ∀ n, P n ^⊤[n])
    (hfalsum : ∀ n, P n ^⊥[n])
    (hand : ∀ n p q, Semiformula L n p → Semiformula L n q → P n p → P n q → P n (p ^⋏ q))
    (hor : ∀ n p q, Semiformula L n p → Semiformula L n q → P n p → P n q → P n (p ^⋎ q))
    (hall : ∀ n p, Semiformula L (n + 1) p → P (n + 1) p → P n (^∀ p))
    (hexs : ∀ n p, Semiformula L (n + 1) p → P (n + 1) p → P n (^∃ p)) :
    ∀ n p, Semiformula L n p → P n p := by
  suffices ∀ p, IsUFormula L p → ∀ n ≤ p, fstIdx p = n → P n p
  by rintro n p ⟨h, rfl⟩; exact this p h (fstIdx p) (by simp) rfl
  apply IsUFormula.induction (P := fun p ↦ ∀ n ≤ p, fstIdx p = n → P n p) Γ
  · apply Bounding.HierarchySymbol.Definable.arithmetic_ball_le (by aesop (config := { terminal := true }) (rule_sets := [Definability]))
    apply Bounding.HierarchySymbol.Definable.imp (by aesop (config := { terminal := true }) (rule_sets := [Definability]))
    simp; exact hP
  · rintro n k r v hr hv _ _ rfl; simpa using hrel n k r v hr hv
  · rintro n k r v hr hv _ _ rfl; simpa using hnrel n k r v hr hv
  · rintro n _ _ rfl; simpa using hverum n
  · rintro n _ _ rfl; simpa using hfalsum n
  · rintro n p q hp hq ihp ihq _ _ rfl
    simpa using hand n p q hp hq
      (by simpa [hp.2] using ihp (fstIdx p) (by simp) rfl)
      (by simpa [hq.2] using ihq (fstIdx q) (by simp) rfl)
  · rintro n p q hp hq ihp ihq _ _ rfl
    simpa using hor n p q hp hq
      (by simpa [hp.2] using ihp (fstIdx p) (by simp) rfl)
      (by simpa [hq.2] using ihq (fstIdx q) (by simp) rfl)
  · rintro n p hp ih _ _ rfl
    simpa using hall n p hp (by simpa [hp.2] using ih (fstIdx p) (by simp) rfl)
  · rintro n p hp ih _ _ rfl
    simpa using hexs n p hp (by simpa [hp.2] using ih (fstIdx p) (by simp) rfl)

lemma IsSemiformula.induction_sigma₁ {P : V → V → Prop} (hP : 𝚺ᴬ₁-Relation P)
    (hrel : ∀ n k r v, L.IsRel k r → SemitermVec L k n v → P n (^rel n k r v))
    (hnrel : ∀ n k r v, L.IsRel k r → SemitermVec L k n v → P n (^nrel n k r v))
    (hverum : ∀ n, P n ^⊤[n])
    (hfalsum : ∀ n, P n ^⊥[n])
    (hand : ∀ n p q, Semiformula L n p → Semiformula L n q → P n p → P n q → P n (p ^⋏ q))
    (hor : ∀ n p q, Semiformula L n p → Semiformula L n q → P n p → P n q → P n (p ^⋎ q))
    (hall : ∀ n p, Semiformula L (n + 1) p → P (n + 1) p → P n (^∀ p))
    (hexs : ∀ n p, Semiformula L (n + 1) p → P (n + 1) p → P n (^∃ p)) :
    ∀ n p, Semiformula L n p → P n p :=
  IsSemiformula.induction 𝚺 hP hrel hnrel hverum hfalsum hand hor hall hexs

lemma IsSemiformula.pi1_structural_induction {P : V → V → Prop} (hP : 𝚷ᴬ₁-Relation P)
    (hrel : ∀ n k r v, L.IsRel k r → SemitermVec L k n v → P n (^rel n k r v))
    (hnrel : ∀ n k r v, L.IsRel k r → SemitermVec L k n v → P n (^nrel n k r v))
    (hverum : ∀ n, P n ^⊤[n])
    (hfalsum : ∀ n, P n ^⊥[n])
    (hand : ∀ n p q, Semiformula L n p → Semiformula L n q → P n p → P n q → P n (p ^⋏ q))
    (hor : ∀ n p q, Semiformula L n p → Semiformula L n q → P n p → P n q → P n (p ^⋎ q))
    (hall : ∀ n p, Semiformula L (n + 1) p → P (n + 1) p → P n (^∀ p))
    (hexs : ∀ n p, Semiformula L (n + 1) p → P (n + 1) p → P n (^∃ p)) :
    ∀ n p, Semiformula L n p → P n p :=
  IsSemiformula.induction 𝚷 hP hrel hnrel hverum hfalsum hand hor hall hexs
-/

end IsUFormula

namespace UformulaRec1

structure Blueprint where
  rel : 𝚺ᴬ₁.Semisentence 5
  nrel : 𝚺ᴬ₁.Semisentence 5
  verum : 𝚺ᴬ₁.Semisentence 2
  falsum : 𝚺ᴬ₁.Semisentence 2
  and : 𝚺ᴬ₁.Semisentence 6
  or : 𝚺ᴬ₁.Semisentence 6
  all : 𝚺ᴬ₁.Semisentence 4
  exs : 𝚺ᴬ₁.Semisentence 4
  allChanges : 𝚺ᴬ₁.Semisentence 3 := .mkSigma (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 0), (FFL.FirstOrder.Semiterm.bvar 1)])
  exsChanges : 𝚺ᴬ₁.Semisentence 3 := .mkSigma (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 0), (FFL.FirstOrder.Semiterm.bvar 1)])
  allSize : 𝚺ᴬ₁.Semisentence 3 := .mkSigma (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 0), (FFL.FirstOrder.Semiterm.numeral 1)])
  exsSize : 𝚺ᴬ₁.Semisentence 3 := .mkSigma (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 0), (FFL.FirstOrder.Semiterm.numeral 1)])

namespace Blueprint

variable (L) (β : Blueprint)

noncomputable def blueprint (β : Blueprint) : Fixpoint.Blueprint 0 := ⟨.mkDelta
  (.mkSigma (Semiformula.bexsLTSucc (FFL.FirstOrder.Semiterm.bvar 0) (Semiformula.bexsLTSucc (FFL.FirstOrder.Semiterm.bvar 1) (Semiformula.bexsLTSucc (FFL.FirstOrder.Semiterm.bvar 2) (@HWedge.hWedge _ _ _ Wedge.instHWedge (pair₃Def ⇜ ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![])))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge ((isUFormula L).sigma ⇜ ((FFL.FirstOrder.Semiterm.bvar 1) :> (![]))) (@HVee.hVee _ _ _ Vee.instHVee (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 1) (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 2) (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 3) (@HWedge.hWedge _ _ _ Wedge.instHWedge (qqRelDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![])))))) (β.rel ⇜ ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 5) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))))))))))) (@HVee.hVee _ _ _ Vee.instHVee (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 1) (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 2) (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 3) (@HWedge.hWedge _ _ _ Wedge.instHWedge (qqNRelDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![])))))) (β.nrel ⇜ ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 5) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))))))))))) (@HVee.hVee _ _ _ Vee.instHVee (@HWedge.hWedge _ _ _ Wedge.instHWedge (qqVerumDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 1) :> (![]))) (β.verum ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> (![]))))) (@HVee.hVee _ _ _ Vee.instHVee (@HWedge.hWedge _ _ _ Wedge.instHWedge (qqFalsumDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 1) :> (![]))) (β.falsum ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> (![]))))) (@HVee.hVee _ _ _ Vee.instHVee (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 1) (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 2) (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 6) (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 7) (@HWedge.hWedge _ _ _ Wedge.instHWedge (memRel₃Opr.operator ![(FFL.FirstOrder.Semiterm.bvar 8), (FFL.FirstOrder.Semiterm.bvar 6), (FFL.FirstOrder.Semiterm.bvar 3), (FFL.FirstOrder.Semiterm.bvar 1)]) (@HWedge.hWedge _ _ _ Wedge.instHWedge (memRel₃Opr.operator ![(FFL.FirstOrder.Semiterm.bvar 8), (FFL.FirstOrder.Semiterm.bvar 6), (FFL.FirstOrder.Semiterm.bvar 2), (FFL.FirstOrder.Semiterm.bvar 0)]) (@HWedge.hWedge _ _ _ Wedge.instHWedge (qqAndDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 5) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> (![]))))) (β.and ⇜ ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 6) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))))))))))))))) (@HVee.hVee _ _ _ Vee.instHVee (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 1) (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 2) (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 6) (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 7) (@HWedge.hWedge _ _ _ Wedge.instHWedge (memRel₃Opr.operator ![(FFL.FirstOrder.Semiterm.bvar 8), (FFL.FirstOrder.Semiterm.bvar 6), (FFL.FirstOrder.Semiterm.bvar 3), (FFL.FirstOrder.Semiterm.bvar 1)]) (@HWedge.hWedge _ _ _ Wedge.instHWedge (memRel₃Opr.operator ![(FFL.FirstOrder.Semiterm.bvar 8), (FFL.FirstOrder.Semiterm.bvar 6), (FFL.FirstOrder.Semiterm.bvar 2), (FFL.FirstOrder.Semiterm.bvar 0)]) (@HWedge.hWedge _ _ _ Wedge.instHWedge (qqOrDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 5) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> (![]))))) (β.or ⇜ ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 6) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))))))))))))))) (@HVee.hVee _ _ _ Vee.instHVee (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 1) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (β.allSize ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![]))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (repeatVecDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 7) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![]))))) (Semiformula.bexsLTSucc (FFL.FirstOrder.Semiterm.bvar 0) (@HWedge.hWedge _ _ _ Wedge.instHWedge (@HWedge.hWedge _ _ _ Wedge.instHWedge (lenDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![])))) (Semiformula.ballLT (FFL.FirstOrder.Semiterm.bvar 2) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (nthDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![]))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (β.allChanges ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 9) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> (![]))))) (memRel₃Opr.operator ![(FFL.FirstOrder.Semiterm.bvar 11), (FFL.FirstOrder.Semiterm.bvar 0), (FFL.FirstOrder.Semiterm.bvar 6), (FFL.FirstOrder.Semiterm.bvar 1)]))))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (qqAllDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 5) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> (![])))) (β.all ⇜ ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 6) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![])))))))))))))) (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 1) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (β.exsSize ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![]))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (repeatVecDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 7) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![]))))) (Semiformula.bexsLTSucc (FFL.FirstOrder.Semiterm.bvar 0) (@HWedge.hWedge _ _ _ Wedge.instHWedge (@HWedge.hWedge _ _ _ Wedge.instHWedge (lenDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![])))) (Semiformula.ballLT (FFL.FirstOrder.Semiterm.bvar 2) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (nthDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![]))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (β.exsChanges ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 9) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> (![]))))) (memRel₃Opr.operator ![(FFL.FirstOrder.Semiterm.bvar 11), (FFL.FirstOrder.Semiterm.bvar 0), (FFL.FirstOrder.Semiterm.bvar 6), (FFL.FirstOrder.Semiterm.bvar 1)]))))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (qqExsDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 5) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> (![])))) (β.exs ⇜ ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 6) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![])))))))))))))))))))))))))))
  (.mkPi (Semiformula.bexsLTSucc (FFL.FirstOrder.Semiterm.bvar 0) (Semiformula.bexsLTSucc (FFL.FirstOrder.Semiterm.bvar 1) (Semiformula.bexsLTSucc (FFL.FirstOrder.Semiterm.bvar 2) (@HWedge.hWedge _ _ _ Wedge.instHWedge (pair₃Def ⇜ ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![])))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge ((isUFormula L).pi ⇜ ((FFL.FirstOrder.Semiterm.bvar 1) :> (![]))) (@HVee.hVee _ _ _ Vee.instHVee (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 1) (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 2) (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 3) (@HWedge.hWedge _ _ _ Wedge.instHWedge (qqRelDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![])))))) (β.rel.graphDelta.pi.val ⇜ ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 5) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))))))))))) (@HVee.hVee _ _ _ Vee.instHVee (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 1) (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 2) (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 3) (@HWedge.hWedge _ _ _ Wedge.instHWedge (qqNRelDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![])))))) (β.nrel.graphDelta.pi.val ⇜ ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 5) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))))))))))) (@HVee.hVee _ _ _ Vee.instHVee (@HWedge.hWedge _ _ _ Wedge.instHWedge (qqVerumDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 1) :> (![]))) (β.verum.graphDelta.pi.val ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> (![]))))) (@HVee.hVee _ _ _ Vee.instHVee (@HWedge.hWedge _ _ _ Wedge.instHWedge (qqFalsumDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 1) :> (![]))) (β.falsum.graphDelta.pi.val ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> (![]))))) (@HVee.hVee _ _ _ Vee.instHVee (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 1) (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 2) (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 6) (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 7) (@HWedge.hWedge _ _ _ Wedge.instHWedge (memRel₃Opr.operator ![(FFL.FirstOrder.Semiterm.bvar 8), (FFL.FirstOrder.Semiterm.bvar 6), (FFL.FirstOrder.Semiterm.bvar 3), (FFL.FirstOrder.Semiterm.bvar 1)]) (@HWedge.hWedge _ _ _ Wedge.instHWedge (memRel₃Opr.operator ![(FFL.FirstOrder.Semiterm.bvar 8), (FFL.FirstOrder.Semiterm.bvar 6), (FFL.FirstOrder.Semiterm.bvar 2), (FFL.FirstOrder.Semiterm.bvar 0)]) (@HWedge.hWedge _ _ _ Wedge.instHWedge (qqAndDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 5) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> (![]))))) (β.and.graphDelta.pi.val ⇜ ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 6) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))))))))))))))) (@HVee.hVee _ _ _ Vee.instHVee (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 1) (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 2) (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 6) (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 7) (@HWedge.hWedge _ _ _ Wedge.instHWedge (memRel₃Opr.operator ![(FFL.FirstOrder.Semiterm.bvar 8), (FFL.FirstOrder.Semiterm.bvar 6), (FFL.FirstOrder.Semiterm.bvar 3), (FFL.FirstOrder.Semiterm.bvar 1)]) (@HWedge.hWedge _ _ _ Wedge.instHWedge (memRel₃Opr.operator ![(FFL.FirstOrder.Semiterm.bvar 8), (FFL.FirstOrder.Semiterm.bvar 6), (FFL.FirstOrder.Semiterm.bvar 2), (FFL.FirstOrder.Semiterm.bvar 0)]) (@HWedge.hWedge _ _ _ Wedge.instHWedge (qqOrDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 5) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> (![]))))) (β.or.graphDelta.pi.val ⇜ ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 6) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))))))))))))))) (@HVee.hVee _ _ _ Vee.instHVee (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 1) (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (β.allSize ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![]))))) (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (repeatVecDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 7) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![]))))) (Semiformula.bexsLTSucc (FFL.FirstOrder.Semiterm.bvar 0) (@HWedge.hWedge _ _ _ Wedge.instHWedge (@HWedge.hWedge _ _ _ Wedge.instHWedge (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (lenDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 3), (FFL.FirstOrder.Semiterm.bvar 0)]))) (Semiformula.ballLT (FFL.FirstOrder.Semiterm.bvar 2) (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (nthDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![]))))) (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (β.allChanges ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 9) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> (![]))))) (memRel₃Opr.operator ![(FFL.FirstOrder.Semiterm.bvar 11), (FFL.FirstOrder.Semiterm.bvar 0), (FFL.FirstOrder.Semiterm.bvar 6), (FFL.FirstOrder.Semiterm.bvar 1)]))))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (qqAllDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 5) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> (![])))) (β.all.graphDelta.pi.val ⇜ ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 6) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![])))))))))))))) (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 1) (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (β.exsSize ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![]))))) (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (repeatVecDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 7) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![]))))) (Semiformula.bexsLTSucc (FFL.FirstOrder.Semiterm.bvar 0) (@HWedge.hWedge _ _ _ Wedge.instHWedge (@HWedge.hWedge _ _ _ Wedge.instHWedge (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (lenDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 3), (FFL.FirstOrder.Semiterm.bvar 0)]))) (Semiformula.ballLT (FFL.FirstOrder.Semiterm.bvar 2) (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (nthDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![]))))) (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (β.exsChanges ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 9) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> (![]))))) (memRel₃Opr.operator ![(FFL.FirstOrder.Semiterm.bvar 11), (FFL.FirstOrder.Semiterm.bvar 0), (FFL.FirstOrder.Semiterm.bvar 6), (FFL.FirstOrder.Semiterm.bvar 1)]))))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (qqExsDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 5) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> (![])))) (β.exs.graphDelta.pi.val ⇜ ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 6) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![])))))))))))))))))))))))))))⟩

/-- Note: `noncomputable` attribute to prohibit compilation of a large term. This is necessary for
  Zoo and integration with Verso. -/
noncomputable def graph : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (pair₃Def ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> (![])))))) ((β.blueprint L).fixpointDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> (![])))))

/-- Note: `noncomputable` attribute to prohibit compilation of a large term. This is necessary for
  Zoo and integration with Verso. -/
noncomputable def result : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  (@HWedge.hWedge _ _ _ Wedge.instHWedge (@HArrow.hArrow _ _ _ Arrow.instHArrow ((isUFormula L).pi ⇜ ((FFL.FirstOrder.Semiterm.bvar 2) :> (![]))) ((β.graph L) ⇜ ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![])))))) (@HArrow.hArrow _ _ _ Arrow.instHArrow (@HTilde.hTilde _ _ Tilde.instHTilde ((isUFormula L).sigma ⇜ ((FFL.FirstOrder.Semiterm.bvar 2) :> (![])))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 0), (FFL.FirstOrder.Semiterm.numeral 0)])))

end Blueprint

omit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
lemma one_defined : 𝚺ᴬ₁-Function₂ (fun _ _ ↦ 1 : V → V → V) via .mkSigma (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 0), (FFL.FirstOrder.Semiterm.numeral 1)]) :=
  .mk fun v ↦ by simp

omit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
lemma param_defined :
    𝚺ᴬ₁-Function₂ (fun param _ ↦ param : V → V → V) via .mkSigma (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 0), (FFL.FirstOrder.Semiterm.bvar 1)]) :=
  .mk fun v ↦ by simp

variable (V)

structure Construction (φ : Blueprint) where
  rel (param k R v : V) : V
  nrel (param k R v : V) : V
  verum (param : V) : V
  falsum (param : V) : V
  and (param p₁ p₂ y₁ y₂ : V) : V
  or (param p₁ p₂ y₁ y₂ : V) : V
  all (param p₁ ys : V) : V
  exs (param p₁ ys : V) : V
  allChanges (param i : V) : V := param
  exsChanges (param i : V) : V := param
  allSize (param p₁ : V) : V := 1
  exsSize (param p₁ : V) : V := 1
  rel_defined : 𝚺ᴬ₁-Function₄ rel via φ.rel
  nrel_defined : 𝚺ᴬ₁-Function₄ nrel via φ.nrel
  verum_defined : 𝚺ᴬ₁-Function₁ verum via φ.verum
  falsum_defined : 𝚺ᴬ₁-Function₁ falsum via φ.falsum
  and_defined : 𝚺ᴬ₁-Function₅ and via φ.and
  or_defined : 𝚺ᴬ₁-Function₅ or via φ.or
  all_defined : 𝚺ᴬ₁-Function₃ all via φ.all
  exs_defined : 𝚺ᴬ₁-Function₃ exs via φ.exs
  allChanges_defined : 𝚺ᴬ₁-Function₂ allChanges via φ.allChanges := by
    exact FFL.FirstOrder.Arithmetic.Bootstrapping.UformulaRec1.param_defined
  exChanges_defined  : 𝚺ᴬ₁-Function₂ exsChanges via φ.exsChanges := by
    exact FFL.FirstOrder.Arithmetic.Bootstrapping.UformulaRec1.param_defined
  allSize_defined : 𝚺ᴬ₁-Function₂ allSize via φ.allSize := by
    exact FFL.FirstOrder.Arithmetic.Bootstrapping.UformulaRec1.one_defined
  exsSize_defined : 𝚺ᴬ₁-Function₂ exsSize via φ.exsSize := by
    exact FFL.FirstOrder.Arithmetic.Bootstrapping.UformulaRec1.one_defined
  allChanges_monotone {param i j : V} : i ≤ j → allChanges param i ≤ allChanges param j := by
    intros; exact le_rfl
  exsChanges_monotone {param i j : V} : i ≤ j → exsChanges param i ≤ exsChanges param j := by
    intros; exact le_rfl

variable {V}

namespace Construction

variable (L) {β : Blueprint} (c : Construction V β)

def Phi (C : Set V) (pr : V) : Prop :=
  ∃ param p y, pr = (pair (param) ((pair (p) (y)))) ∧
  IsUFormula L p ∧ (
  (∃ k r v, p = ^rel k r v ∧ y = c.rel param k r v) ∨
  (∃ k r v, p = ^nrel k r v ∧ y = c.nrel param k r v) ∨
  (p = ^⊤ ∧ y = c.verum param) ∨
  (p = ^⊥ ∧ y = c.falsum param) ∨
  (∃ p₁ p₂ y₁ y₂, (pair (param) ((pair (p₁) (y₁)))) ∈ C ∧ (pair (param) ((pair (p₂) (y₂)))) ∈ C ∧ p = p₁ ^⋏ p₂ ∧ y = c.and param p₁ p₂
    y₁ y₂) ∨
  (∃ p₁ p₂ y₁ y₂, (pair (param) ((pair (p₁) (y₁)))) ∈ C ∧ (pair (param) ((pair (p₂) (y₂)))) ∈ C ∧ p = p₁ ^⋎ p₂ ∧ y = c.or  param p₁ p₂
    y₁ y₂) ∨
  (∃ p₁ ys, (len ys = c.allSize param p₁ ∧
      ∀ i < c.allSize param p₁, (pair (c.allChanges param i) ((pair (p₁) (ys.[i])))) ∈ C) ∧
    p = ^∀ p₁ ∧ y = c.all param p₁ ys) ∨
  (∃ p₁ ys, (len ys = c.exsSize param p₁ ∧
      ∀ i < c.exsSize param p₁, (pair (c.exsChanges param i) ((pair (p₁) (ys.[i])))) ∈ C) ∧
    p = ^∃ p₁ ∧ y = c.exs  param p₁ ys) )

private lemma phi_iff (C pr : V) :
    c.Phi L {x | x ∈ C} pr ↔
    ∃ param ≤ pr, ∃ p ≤ pr, ∃ y ≤ pr, pr = (pair (param) ((pair (p) (y)))) ∧ IsUFormula L p ∧
    ((∃ k < p, ∃ R < p, ∃ v < p, p = ^rel k R v ∧ y = c.rel param k R v) ∨
    (∃ k < p, ∃ R < p, ∃ v < p, p = ^nrel k R v ∧ y = c.nrel param k R v) ∨
    (p = ^⊤ ∧ y = c.verum param) ∨
    (p = ^⊥ ∧ y = c.falsum param) ∨
    (∃ p₁ < p, ∃ p₂ < p, ∃ y₁ < C, ∃ y₂ < C,
      (pair (param) ((pair (p₁) (y₁)))) ∈ C ∧ (pair (param) ((pair (p₂) (y₂)))) ∈ C ∧ p = p₁ ^⋏ p₂ ∧ y = c.and param p₁ p₂ y₁ y₂) ∨
    (∃ p₁ < p, ∃ p₂ < p, ∃ y₁ < C, ∃ y₂ < C,
      (pair (param) ((pair (p₁) (y₁)))) ∈ C ∧ (pair (param) ((pair (p₂) (y₂)))) ∈ C ∧ p = p₁ ^⋎ p₂ ∧ y = c.or param p₁ p₂ y₁ y₂) ∨
    (∃ p₁ < p, ∃ ys ≤ repeatVec C (c.allSize param p₁), (c.allSize param p₁ = len ys ∧
        ∀ i < c.allSize param p₁, (pair (c.allChanges param i) ((pair (p₁) (ys.[i])))) ∈ C) ∧
      p = ^∀ p₁ ∧ y = c.all param p₁ ys) ∨
    (∃ p₁ < p, ∃ ys ≤ repeatVec C (c.exsSize param p₁), (c.exsSize param p₁ = len ys ∧
        ∀ i < c.exsSize param p₁, (pair (c.exsChanges param i) ((pair (p₁) (ys.[i])))) ∈ C) ∧
      p = ^∃ p₁ ∧ y = c.exs param p₁ ys)) := by
  have hrv {g : V → V} {p₁ ys n : V} (hl : len ys = n) (hys : ∀ i < n, (pair (g i) ((pair (p₁) (ys.[i])))) ∈ C) :
      ys ≤ repeatVec C n := by
    subst hl
    exact len_repeatVec_of_nth_le fun i hi ↦ le_of_lt <|
      lt_of_le_of_lt ((le_pair_right _ _).trans (le_pair_right _ _)) (lt_of_mem (hys i hi))
  constructor
  · rintro ⟨param, p, y, rfl, hp, H⟩
    refine ⟨param, by simp,
      p, le_trans (le_pair_left p y) (le_pair_right _ _),
      y, le_trans (le_pair_right p y) (le_pair_right _ _), rfl, hp, ?_⟩
    rcases H with (⟨k, r, v, rfl, rfl⟩ | ⟨k, r, v, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨p₁, p₂, y₁, y₂, h₁, h₂, rfl, rfl⟩ | ⟨p₁, p₂, y₁, y₂, h₁, h₂, rfl, rfl⟩ |
      ⟨p₁, ys, ⟨hl, hys⟩, rfl, rfl⟩ | ⟨p₁, ys, ⟨hl, hys⟩, rfl, rfl⟩)
    · left; exact ⟨k, by simp, r, by simp, v, by simp, rfl, rfl⟩;
    · right; left; exact ⟨k, by simp, r, by simp, v, by simp, rfl, rfl⟩;
    · right; right; left; exact ⟨rfl, rfl⟩;
    · right; right; right; left; exact ⟨rfl, rfl⟩;
    · right; right; right; right; (try left); exact ⟨p₁, by simp, p₂, by simp,
        y₁, lt_of_le_of_lt (by simp) (lt_of_mem_rng h₁), y₂, lt_of_le_of_lt (by simp)
          (lt_of_mem_rng h₂),
        h₁, h₂, rfl, rfl⟩;
    · right; right; right; right; right; (try left); exact ⟨p₁, by simp, p₂, by simp,
        y₁, lt_of_le_of_lt (by simp) (lt_of_mem_rng h₁), y₂, lt_of_le_of_lt (by simp)
          (lt_of_mem_rng h₂),
        h₁, h₂, rfl, rfl⟩;
    · right; right; right; right; right; right; (try left); exact ⟨p₁, by simp, ys, hrv hl hys, ⟨hl.symm, hys⟩, rfl, rfl⟩;
    · right; right; right; right; right; right; right; (try left); exact ⟨p₁, by simp, ys, hrv hl hys, ⟨hl.symm, hys⟩, rfl, rfl⟩;
  · rintro ⟨param, _, p, _, y, _, rfl, hp, H⟩
    refine ⟨param, p, y, rfl, hp, ?_⟩
    rcases H with (⟨k, _, r, _, v, _, rfl, rfl⟩ | ⟨k, _, r, _, v, _, rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨p₁, _, p₂, _, y₁, _, y₂, _, h₁, h₂, rfl, rfl⟩ |
      ⟨p₁, _, p₂, _, y₁, _, y₂, _, h₁, h₂, rfl, rfl⟩ |
      ⟨p₁, _, ys, _, ⟨hl, hys⟩, rfl, rfl⟩ | ⟨p₁, _, ys, _, ⟨hl, hys⟩, rfl, rfl⟩)
    · left; exact ⟨k, r, v, rfl, rfl⟩;
    · right; left; exact ⟨k, r, v, rfl, rfl⟩;
    · right; right; left; exact ⟨rfl, rfl⟩;
    · right; right; right; left; exact ⟨rfl, rfl⟩;
    · right; right; right; right; (try left); exact ⟨p₁, p₂, y₁, y₂, h₁, h₂, rfl, rfl⟩;
    · right; right; right; right; right; (try left); exact ⟨p₁, p₂, y₁, y₂, h₁, h₂, rfl, rfl⟩;
    · right; right; right; right; right; right; (try left); exact ⟨p₁, ys, ⟨hl.symm, hys⟩, rfl, rfl⟩;
    · right; right; right; right; right; right; right; (try left); exact ⟨p₁, ys, ⟨hl.symm, hys⟩, rfl, rfl⟩;

def construction : Fixpoint.Construction V (β.blueprint L) where
  Φ := fun _ ↦ c.Phi L
  defined := .mk <| by
    constructor
    · intro v
      simp [Blueprint.blueprint,
        c.rel_defined.iff, c.rel_defined.graph_delta.proper.iff',
        c.nrel_defined.iff, c.nrel_defined.graph_delta.proper.iff',
        c.verum_defined.iff, c.verum_defined.graph_delta.proper.iff',
        c.falsum_defined.iff, c.falsum_defined.graph_delta.proper.iff',
        c.and_defined.iff, c.and_defined.graph_delta.proper.iff',
        c.or_defined.iff, c.or_defined.graph_delta.proper.iff',
        c.all_defined.iff, c.all_defined.graph_delta.proper.iff',
        c.exs_defined.iff, c.exs_defined.graph_delta.proper.iff',
        c.allSize_defined.iff, c.exsSize_defined.iff,
        c.allChanges_defined.iff,
        c.exChanges_defined.iff]
    · intro v
      symm
      simpa [Blueprint.blueprint,
        c.rel_defined.iff,
        c.nrel_defined.iff,
        c.verum_defined.iff,
        c.falsum_defined.iff,
        c.and_defined.iff,
        c.or_defined.iff,
        c.all_defined.iff,
        c.exs_defined.iff,
        c.allSize_defined.iff,
        c.exsSize_defined.iff,
        c.allChanges_defined.iff,
        c.exChanges_defined.iff] using c.phi_iff L _ _
  monotone := by
    unfold Phi
    rintro C C' hC _ _ ⟨param, p, y, rfl, hp, H⟩
    refine ⟨param, p, y, rfl, hp, ?_⟩
    rcases H with (h | h | h | h | ⟨p₁, p₂, r₁, r₂, h₁, h₂, rfl, rfl⟩ |
      ⟨p₁, p₂, r₁, r₂, h₁, h₂, rfl, rfl⟩ | ⟨p₁, ys, ⟨hl, hys⟩, rfl, rfl⟩ |
      ⟨p₁, ys, ⟨hl, hys⟩, rfl, rfl⟩)
    · left; exact h;
    · right; left; exact h;
    · right; right; left; exact h;
    · right; right; right; left; exact h;
    · right; right; right; right; (try left); exact ⟨p₁, p₂, r₁, r₂, hC h₁, hC h₂, rfl, rfl⟩;
    · right; right; right; right; right; (try left); exact ⟨p₁, p₂, r₁, r₂, hC h₁, hC h₂, rfl, rfl⟩;
    · right; right; right; right; right; right; (try left); exact ⟨p₁, ys, ⟨hl, fun i hi ↦ hC (hys i hi)⟩, rfl, rfl⟩;
    · right; right; right; right; right; right; right; (try left); exact ⟨p₁, ys, ⟨hl, fun i hi ↦ hC (hys i hi)⟩, rfl, rfl⟩;

instance : (c.construction L).Finite where
  finite {C _ pr h} := by
    have hlt {a b p₁ ys i : V} (h : a ≤ b) : (pair (a) ((pair (p₁) (ys.[i])))) < (pair (b) ((pair (p₁) (ys)))) + 1 :=
      lt_succ_iff_le.mpr <| pair_le_pair h <| pair_le_pair le_rfl (by simp)
    rcases h with ⟨param, p, y, rfl, hp, (h | h | h | h |
      ⟨p₁, p₂, y₁, y₂, h₁, h₂, rfl, rfl⟩ | ⟨p₁, p₂, y₁, y₂, h₁, h₂, rfl, rfl⟩ |
      ⟨p₁, ys, ⟨hl, hys⟩, rfl, rfl⟩ | ⟨p₁, ys, ⟨hl, hys⟩, rfl, rfl⟩)⟩
    · exact ⟨0, param, _, _, rfl, hp, by left; exact h⟩
    · exact ⟨0, param, _, _, rfl, hp, by right; left; exact h⟩
    · exact ⟨0, param, _, _, rfl, hp, by right; right; left; exact h⟩
    · exact ⟨0, param, _, _, rfl, hp, by right; right; right; left; exact h⟩
    · exact ⟨Max.max (pair (param) ((pair (p₁) (y₁)))) (pair (param) ((pair (p₂) (y₂)))) + 1, param, _, _, rfl, hp, by
        right; right; right; right; (try left);
        exact ⟨p₁, p₂, y₁, y₂, by simp [h₁, lt_succ_iff_le], by simp [h₂, lt_succ_iff_le], rfl,
          rfl⟩⟩
    · exact ⟨Max.max (pair (param) ((pair (p₁) (y₁)))) (pair (param) ((pair (p₂) (y₂)))) + 1, param, _, _, rfl, hp, by
        right; right; right; right; right; (try left);
        exact ⟨p₁, p₂, y₁, y₂, by simp [h₁, lt_succ_iff_le], by simp [h₂, lt_succ_iff_le], rfl,
          rfl⟩⟩
    · exact ⟨(pair (c.allChanges param (c.allSize param p₁)) ((pair (p₁) (ys)))) + 1, param, _, _, rfl, hp, by
        right; right; right; right; right; right; (try left);
        exact ⟨p₁, ys, ⟨hl, fun i hi ↦ ⟨hys i hi, hlt (c.allChanges_monotone hi.le)⟩⟩, rfl, rfl⟩⟩
    · exact ⟨(pair (c.exsChanges param (c.exsSize param p₁)) ((pair (p₁) (ys)))) + 1, param, _, _, rfl, hp, by
        right; right; right; right; right; right; right; (try left);
        exact ⟨p₁, ys, ⟨hl, fun i hi ↦ ⟨hys i hi, hlt (c.exsChanges_monotone hi.le)⟩⟩, rfl, rfl⟩⟩

def Graph (param : V) (x y : V) : Prop := (c.construction L).Fixpoint ![] (pair (param) ((pair (x) (y))))

variable {param : V}

variable {L c}

lemma Graph.case_iff {p y : V} :
    c.Graph L param p y ↔
    IsUFormula L p ∧ (
    (∃ k R v, p = ^rel k R v ∧ y = c.rel param k R v) ∨
    (∃ k R v, p = ^nrel k R v ∧ y = c.nrel param k R v) ∨
    (p = ^⊤ ∧ y = c.verum param) ∨
    (p = ^⊥ ∧ y = c.falsum param) ∨
    (∃ p₁ p₂ y₁ y₂, c.Graph L param p₁ y₁ ∧ c.Graph L param p₂ y₂ ∧ p = p₁ ^⋏ p₂ ∧ y = c.and param
      p₁ p₂ y₁ y₂) ∨
    (∃ p₁ p₂ y₁ y₂, c.Graph L param p₁ y₁ ∧ c.Graph L param p₂ y₂ ∧ p = p₁ ^⋎ p₂ ∧ y = c.or param
      p₁ p₂ y₁ y₂) ∨
    (∃ p₁ ys, (len ys = c.allSize param p₁ ∧
        ∀ i < c.allSize param p₁, c.Graph L (c.allChanges param i) p₁ ys.[i]) ∧
      p = ^∀ p₁ ∧ y = c.all param p₁ ys) ∨
    (∃ p₁ ys, (len ys = c.exsSize param p₁ ∧
        ∀ i < c.exsSize param p₁, c.Graph L (c.exsChanges param i) p₁ ys.[i]) ∧
      p = ^∃ p₁ ∧ y = c.exs param p₁ ys) ) :=
  Iff.trans (c.construction L).case (by
    constructor
    · rintro ⟨param, p', y', e, H⟩;
      rcases show _ = param ∧ p = p' ∧ y = y' by simpa using e with ⟨rfl, rfl, rfl⟩
      refine H
    · intro H; exact ⟨_, _, _, rfl, H⟩)

variable (c β)

lemma graph_defined : 𝚺ᴬ₁-Relation₃ c.Graph L via β.graph L := .mk fun v ↦ by
  simp [Blueprint.graph, (c.construction L).fixpoint_defined.iff, Matrix.empty_eq]; rfl

@[simp] lemma eval_graphDef (v : Fin 3 → V) :
    (β.graph L).val.Evalb v ↔ c.Graph L (v 0) (v 1) (v 2) := (graph_defined β c).iff

instance graph_definable : 𝚺ᴬ_[0 + 1]-Relation₃ c.Graph L := c.graph_defined.to_definable

variable {β}

lemma graph_dom_uformula {p r} :
    c.Graph L param p r → IsUFormula L p := fun h ↦ Graph.case_iff.mp h |>.1

lemma graph_rel_iff {k r v y} (hkr : L.IsRel k r) (hv : IsUTermVec L k v) :
    c.Graph L param (^rel k r v) y ↔ y = c.rel param k r v := by
  constructor
  · intro h
    rcases Graph.case_iff.mp h with ⟨_, (⟨k, r, v, H, rfl⟩ | ⟨_, _, _, H, _⟩ | ⟨H, _⟩ | ⟨H, _⟩ |
      ⟨_, _, _, _, _, _, H, _⟩ | ⟨_, _, _, _, _, _, H, _⟩ | ⟨_, _, _, H, _⟩ | ⟨_, _, _, H, _⟩)⟩
    · rcases (by simpa [qqRel] using H) with ⟨rfl, rfl, rfl, rfl⟩; rfl
    · simp [qqRel, qqNRel] at H
    · simp [qqRel, qqVerum] at H
    · simp [qqRel, qqFalsum] at H
    · simp [qqRel, qqAnd] at H
    · simp [qqRel, qqOr] at H
    · simp [qqRel, qqAll] at H
    · simp [qqRel, qqExs] at H
  · rintro rfl; exact (Graph.case_iff).mpr ⟨by simp [hkr, hv], by left; exact ⟨k, r, v, rfl, rfl⟩⟩

lemma graph_nrel_iff {k r v y} (hkr : L.IsRel k r) (hv : IsUTermVec L k v) :
    c.Graph L param (^nrel k r v) y ↔ y = c.nrel param k r v := by
  constructor
  · intro h
    rcases Graph.case_iff.mp h with ⟨_, (⟨_, _, _, H, _⟩ | ⟨_, _, _, H, rfl⟩ | ⟨H, _⟩ | ⟨H, _⟩ |
      ⟨_, _, _, _, _, _, H, _⟩ | ⟨_, _, _, _, _, _, H, _⟩ | ⟨_, _, _, H, _⟩ | ⟨_, _, _, H, _⟩)⟩
    · simp [qqNRel, qqRel] at H
    · rcases (by simpa [qqNRel] using H) with ⟨rfl, rfl, rfl, rfl⟩; rfl
    · simp [qqNRel, qqVerum] at H
    · simp [qqNRel, qqFalsum] at H
    · simp [qqNRel, qqAnd] at H
    · simp [qqNRel, qqOr] at H
    · simp [qqNRel, qqAll] at H
    · simp [qqNRel, qqExs] at H
  · rintro rfl; exact (Graph.case_iff).mpr ⟨by simp [hkr, hv], by right; left; exact ⟨k, r, v, rfl, rfl⟩⟩

lemma graph_verum_iff {y} :
    c.Graph L param ^⊤ y ↔ y = c.verum param := by
  constructor
  · intro h
    rcases Graph.case_iff.mp h with ⟨_, (⟨_, _, _, H, _⟩ | ⟨_, _, _, H, _⟩ | ⟨H, rfl⟩ | ⟨H, _⟩ |
      ⟨_, _, _, _, _, _, H, _⟩ | ⟨_, _, _, _, _, _, H, _⟩ | ⟨_, _, _, H, _⟩ | ⟨_, _, _, H, _⟩)⟩
    · simp [qqVerum, qqRel] at H
    · simp [qqVerum, qqNRel] at H
    · rcases (by simpa [qqVerum] using H); rfl
    · simp [qqVerum, qqFalsum] at H
    · simp [qqVerum, qqAnd] at H
    · simp [qqVerum, qqOr] at H
    · simp [qqVerum, qqAll] at H
    · simp [qqVerum, qqExs] at H
  · rintro rfl; exact (Graph.case_iff).mpr ⟨by simp, by right; right; left; exact ⟨rfl, rfl⟩⟩

lemma graph_falsum_iff {y} :
    c.Graph L param ^⊥ y ↔ y = c.falsum param := by
  constructor
  · intro h
    rcases Graph.case_iff.mp h with ⟨_, (⟨_, _, _, H, _⟩ | ⟨_, _, _, H, _⟩ | ⟨H, _⟩ | ⟨H, rfl⟩ |
      ⟨_, _, _, _, _, _, H, _⟩ | ⟨_, _, _, _, _, _, H, _⟩ | ⟨_, _, _, H, _⟩ | ⟨_, _, _, H, _⟩)⟩
    · simp [qqFalsum, qqRel] at H
    · simp [qqFalsum, qqNRel] at H
    · simp [qqFalsum, qqVerum] at H
    · rcases (by simpa [qqFalsum] using H); rfl
    · simp [qqFalsum, qqAnd] at H
    · simp [qqFalsum, qqOr] at H
    · simp [qqFalsum, qqAll] at H
    · simp [qqFalsum, qqExs] at H
  · rintro rfl; exact (Graph.case_iff).mpr ⟨by simp, by right; right; right; left; exact ⟨rfl, rfl⟩⟩

lemma graph_rel {k r v} (hkr : L.IsRel k r) (hv : IsUTermVec L k v) :
    c.Graph L param (^rel k r v) (c.rel param k r v) :=
  (Graph.case_iff).mpr ⟨by simp [hkr, hv], by left; exact ⟨k, r, v, rfl, rfl⟩⟩

lemma graph_nrel {k r v} (hkr : L.IsRel k r) (hv : IsUTermVec L k v) :
    c.Graph L param (^nrel k r v) (c.nrel param k r v) :=
  (Graph.case_iff).mpr ⟨by simp [hkr, hv], by right; left; exact ⟨k, r, v, rfl, rfl⟩⟩

lemma graph_verum :
    c.Graph L param ^⊤ (c.verum param) :=
  (Graph.case_iff).mpr ⟨by simp, by right; right; left; exact ⟨rfl, rfl⟩⟩

lemma graph_falsum :
    c.Graph L param ^⊥ (c.falsum param) :=
  (Graph.case_iff).mpr ⟨by simp, by right; right; right; left; exact ⟨rfl, rfl⟩⟩

lemma graph_and {p₁ p₂ r₁ r₂ : V} (hp₁ : IsUFormula L p₁) (hp₂ : IsUFormula L p₂)
    (h₁ : c.Graph L param p₁ r₁) (h₂ : c.Graph L param p₂ r₂) :
    c.Graph L param (p₁ ^⋏ p₂) (c.and param p₁ p₂ r₁ r₂) :=
  (Graph.case_iff).mpr ⟨by simp [hp₁, hp₂], by right; right; right; right; (try left); exact ⟨p₁, p₂, r₁, r₂, h₁, h₂, rfl, rfl⟩⟩

lemma graph_and_inv {p₁ p₂ r : V} :
    c.Graph L param (p₁ ^⋏ p₂) r → ∃ r₁ r₂, c.Graph L param p₁ r₁ ∧ c.Graph L param p₂ r₂ ∧ r =
      c.and param p₁ p₂ r₁ r₂ := by
  intro h
  rcases Graph.case_iff.mp h with ⟨_, (⟨_, _, _, H, _⟩ | ⟨_, _, _, H, _⟩ | ⟨H, _⟩ | ⟨H, _⟩ |
    ⟨_, _, _, _, _, _, H, rfl⟩ | ⟨_, _, _, _, _, _, H, _⟩ | ⟨_, _, _, H, _⟩ | ⟨_, _, _, H, _⟩)⟩
  · simp [qqAnd, qqRel] at H
  · simp [qqAnd, qqNRel] at H
  · simp [qqAnd, qqVerum] at H
  · simp [qqAnd, qqFalsum] at H
  · rcases (by simpa [qqAnd] using H) with ⟨rfl, rfl, rfl⟩
    exact ⟨_, _, by assumption, by assumption, rfl⟩
  · simp [qqAnd, qqOr] at H
  · simp [qqAnd, qqAll] at H
  · simp [qqAnd, qqExs] at H

lemma graph_or {p₁ p₂ r₁ r₂ : V} (hp₁ : IsUFormula L p₁) (hp₂ : IsUFormula L p₂)
    (h₁ : c.Graph L param p₁ r₁) (h₂ : c.Graph L param p₂ r₂) :
    c.Graph L param (p₁ ^⋎ p₂) (c.or param p₁ p₂ r₁ r₂) :=
  (Graph.case_iff).mpr ⟨by simp [hp₁, hp₂], by right; right; right; right; right; (try left); exact ⟨p₁, p₂, r₁, r₂, h₁, h₂, rfl, rfl⟩⟩

lemma graph_or_inv {p₁ p₂ r : V} :
    c.Graph L param (p₁ ^⋎ p₂) r → ∃ r₁ r₂, c.Graph L param p₁ r₁ ∧ c.Graph L param p₂ r₂ ∧ r =
      c.or param p₁ p₂ r₁ r₂ := by
  intro h
  rcases Graph.case_iff.mp h with ⟨_, (⟨_, _, _, H, _⟩ | ⟨_, _, _, H, _⟩ | ⟨H, _⟩ | ⟨H, _⟩ |
    ⟨_, _, _, _, _, _, H, _⟩ | ⟨_, _, _, _, _, _, H, rfl⟩ | ⟨_, _, _, H, _⟩ | ⟨_, _, _, H, _⟩)⟩
  · simp [qqOr, qqRel] at H
  · simp [qqOr, qqNRel] at H
  · simp [qqOr, qqVerum] at H
  · simp [qqOr, qqFalsum] at H
  · simp [qqOr, qqAnd] at H
  · rcases (by simpa [qqOr] using H) with ⟨rfl, rfl, rfl⟩
    exact ⟨_, _, by assumption, by assumption, rfl⟩
  · simp [qqOr, qqAll] at H
  · simp [qqOr, qqExs] at H

lemma graph_all {p₁ ys : V} (hp₁ : IsUFormula L p₁) (hl : len ys = c.allSize param p₁)
    (h₁ : ∀ i < c.allSize param p₁, c.Graph L (c.allChanges param i) p₁ ys.[i]) :
    c.Graph L param (^∀ p₁) (c.all param p₁ ys) :=
  (Graph.case_iff).mpr ⟨by simp [hp₁], by right; right; right; right; right; right; (try left); exact ⟨p₁, ys, ⟨hl, h₁⟩, rfl, rfl⟩⟩

lemma graph_all_inv {p₁ r : V} :
    c.Graph L param (^∀ p₁) r → ∃ ys, (len ys = c.allSize param p₁ ∧
      ∀ i < c.allSize param p₁, c.Graph L (c.allChanges param i) p₁ ys.[i]) ∧ r = c.all param p₁ ys
      := by
  intro h
  rcases Graph.case_iff.mp h with ⟨_, (⟨_, _, _, H, _⟩ | ⟨_, _, _, H, _⟩ | ⟨H, _⟩ | ⟨H, _⟩ |
    ⟨_, _, _, _, _, _, H, _⟩ | ⟨_, _, _, _, _, _, H, _⟩ | ⟨_, _, _, H, rfl⟩ | ⟨_, _, _, H, _⟩)⟩
  · simp [qqAll, qqRel] at H
  · simp [qqAll, qqNRel] at H
  · simp [qqAll, qqVerum] at H
  · simp [qqAll, qqFalsum] at H
  · simp [qqAll, qqAnd] at H
  · simp [qqAll, qqOr] at H
  · rcases (by simpa [qqAll] using H) with ⟨rfl, rfl⟩
    exact ⟨_, by assumption, rfl⟩
  · simp [qqAll, qqExs] at H

lemma graph_ex {p₁ ys : V} (hp₁ : IsUFormula L p₁) (hl : len ys = c.exsSize param p₁)
    (h₁ : ∀ i < c.exsSize param p₁, c.Graph L (c.exsChanges param i) p₁ ys.[i]) :
    c.Graph L param (^∃ p₁) (c.exs param p₁ ys) :=
  (Graph.case_iff).mpr ⟨by simp [hp₁], by right; right; right; right; right; right; right; (try left); exact ⟨p₁, ys, ⟨hl, h₁⟩, rfl, rfl⟩⟩

lemma graph_ex_inv {p₁ r : V} :
    c.Graph L param (^∃ p₁) r → ∃ ys, (len ys = c.exsSize param p₁ ∧
      ∀ i < c.exsSize param p₁, c.Graph L (c.exsChanges param i) p₁ ys.[i]) ∧ r = c.exs param p₁ ys
      := by
  intro h
  rcases Graph.case_iff.mp h with ⟨_, (⟨_, _, _, H, _⟩ | ⟨_, _, _, H, _⟩ | ⟨H, _⟩ | ⟨H, _⟩ |
    ⟨_, _, _, _, _, _, H, _⟩ | ⟨_, _, _, _, _, _, H, _⟩ | ⟨_, _, _, H, _⟩ | ⟨_, _, _, H, rfl⟩)⟩
  · simp [qqExs, qqRel] at H
  · simp [qqExs, qqNRel] at H
  · simp [qqExs, qqVerum] at H
  · simp [qqExs, qqFalsum] at H
  · simp [qqExs, qqAnd] at H
  · simp [qqExs, qqOr] at H
  · simp [qqExs, qqAll] at H
  · rcases (by simpa [qqExs] using H) with ⟨rfl, rfl⟩
    exact ⟨_, by assumption, rfl⟩

variable (param)

lemma graph_exists {p : V} : IsUFormula L p → ∃ y, c.Graph L param p y := by
  have : 𝚺ᴬ₁-Function₂ c.allChanges := c.allChanges_defined.to_definable
  have : 𝚺ᴬ₁-Function₂ c.exsChanges := c.exChanges_defined.to_definable
  have : 𝚺ᴬ₁-Function₂ c.allSize := c.allSize_defined.to_definable
  have : 𝚺ᴬ₁-Function₂ c.exsSize := c.exsSize_defined.to_definable
  let f : V → V → V := fun p param ↦ Max.max param (Max.max
    (c.allChanges param (c.allSize param (π₂ (p - 1))))
    (c.exsChanges param (c.exsSize param (π₂ (p - 1)))))
  have hf : 𝚺ᴬ₁-Function₂ f := by aesop (config := { terminal := true }) (rule_sets := [Definability])
  apply bounded_all_sigma1_order_induction hf ?_ ?_ p param
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  intro p param ih hp
  rcases hp.case with
    (⟨k, r, v, hkr, hv, rfl⟩ | ⟨k, r, v, hkr, hv, rfl⟩ |
    rfl | rfl |
    ⟨p₁, p₂, hp₁, hp₂, rfl⟩ | ⟨p₁, p₂, hp₁, hp₂, rfl⟩ |
    ⟨p₁, hp₁, rfl⟩ | ⟨p₁, hp₁, rfl⟩)
  · exact ⟨c.rel param k r v, c.graph_rel hkr hv⟩
  · exact ⟨c.nrel param k r v, c.graph_nrel hkr hv⟩
  · exact ⟨c.verum param, c.graph_verum⟩
  · exact ⟨c.falsum param, c.graph_falsum⟩
  · rcases ih p₁ (by simp) param (by simp [f]) hp₁ with ⟨y₁, h₁⟩
    rcases ih p₂ (by simp) param (by simp [f]) hp₂ with ⟨y₂, h₂⟩
    exact ⟨c.and param p₁ p₂ y₁ y₂, c.graph_and hp₁ hp₂ h₁ h₂⟩
  · rcases ih p₁ (by simp) param (by simp [f]) hp₁ with ⟨y₁, h₁⟩
    rcases ih p₂ (by simp) param (by simp [f]) hp₂ with ⟨y₂, h₂⟩
    exact ⟨c.or param p₁ p₂ y₁ y₂, c.graph_or hp₁ hp₂ h₁ h₂⟩
  · obtain ⟨ys, hl, hys⟩ : ∃ ys, len ys = c.allSize param p₁ ∧
        ∀ i < c.allSize param p₁, c.Graph L (c.allChanges param i) p₁ ys.[i] :=
      sigmaOne_skolem_vec (by aesop (config := { terminal := true }) (rule_sets := [Definability])) fun i hi ↦
        ih p₁ (by simp) _ (by simp [f, qqAll, c.allChanges_monotone hi.le]) hp₁
    exact ⟨c.all param p₁ ys, c.graph_all hp₁ hl hys⟩
  · obtain ⟨ys, hl, hys⟩ : ∃ ys, len ys = c.exsSize param p₁ ∧
        ∀ i < c.exsSize param p₁, c.Graph L (c.exsChanges param i) p₁ ys.[i] :=
      sigmaOne_skolem_vec (by aesop (config := { terminal := true }) (rule_sets := [Definability])) fun i hi ↦
        ih p₁ (by simp) _ (by simp [f, qqExs, c.exsChanges_monotone hi.le]) hp₁
    exact ⟨c.exs param p₁ ys, c.graph_ex hp₁ hl hys⟩

lemma graph_unique {p : V} : IsUFormula L p → ∀ {param r r'}, c.Graph L param p r → c.Graph L param
  p r' → r = r' := by
  apply IsUFormula.ISigma1.pi1_succ_induction (P := fun p ↦ ∀ {param r r'}, c.Graph L param p r →
    c.Graph L param p r' → r = r')
    (by aesop (config := { terminal := true }) (rule_sets := [Definability]))
  case hrel =>
    intro k R v hkR hv
    simp [c.graph_rel_iff hkR hv]
  case hnrel =>
    intro k R v hkR hv
    simp [c.graph_nrel_iff hkR hv]
  case hverum =>
    simp [c.graph_verum_iff]
  case hfalsum =>
    simp [c.graph_falsum_iff]
  case hand =>
    intro p₁ p₂ _ _ ih₁ ih₂ param r r' hr hr'
    rcases c.graph_and_inv hr with ⟨r₁, r₂, h₁, h₂, rfl⟩
    rcases c.graph_and_inv hr' with ⟨r₁', r₂', h₁', h₂', rfl⟩
    rcases ih₁ h₁ h₁'; rcases ih₂ h₂ h₂'; rfl
  case hor =>
    intro p₁ p₂ _ _ ih₁ ih₂ param r r' hr hr'
    rcases c.graph_or_inv hr with ⟨r₁, r₂, h₁, h₂, rfl⟩
    rcases c.graph_or_inv hr' with ⟨r₁', r₂', h₁', h₂', rfl⟩
    rcases ih₁ h₁ h₁'; rcases ih₂ h₂ h₂'; rfl
  case hall =>
    intro p _ ih param r r' hr hr'
    rcases c.graph_all_inv hr with ⟨ys, ⟨hl, hys⟩, rfl⟩
    rcases c.graph_all_inv hr' with ⟨ys', ⟨hl', hys'⟩, rfl⟩
    rw [nth_ext (hl.trans hl'.symm) fun i hi ↦ ih (hys i (hl ▸ hi)) (hys' i (hl ▸ hi))]
  case hexs =>
    intro p _ ih param r r' hr hr'
    rcases c.graph_ex_inv hr with ⟨ys, ⟨hl, hys⟩, rfl⟩
    rcases c.graph_ex_inv hr' with ⟨ys', ⟨hl', hys'⟩, rfl⟩
    rw [nth_ext (hl.trans hl'.symm) fun i hi ↦ ih (hys i (hl ▸ hi)) (hys' i (hl ▸ hi))]

lemma exists_unique {p : V} (hp : IsUFormula L p) : ∃! r, c.Graph L param p r := by
  rcases c.graph_exists param hp with ⟨r, hr⟩
  exact ExistsUnique.intro r hr (fun r' hr' ↦ c.graph_unique hp hr' hr)

variable (L)

lemma exists_unique_all (p : V) : ∃! r, (IsUFormula L p → c.Graph L param p r) ∧ (¬IsUFormula L p →
  r = 0) := by
  by_cases hp : IsUFormula L p <;> simp [hp, exists_unique]

noncomputable def result (p : V) : V := Classical.choose! (c.exists_unique_all L param p)

variable {L}

lemma result_prop {p : V} (hp : IsUFormula L p) : c.Graph L param p (c.result L param p) :=
  Classical.choose!_spec (c.exists_unique_all L param p) |>.1 hp

lemma result_prop_not {p : V} (hp : ¬IsUFormula L p) : c.result L param p = 0 :=
  Classical.choose!_spec (c.exists_unique_all L param p) |>.2 hp

variable {param}

lemma result_eq_of_graph {p r} (h : c.Graph L param p r) : c.result L param p = r := Eq.symm <|
  Classical.choose_uniq (c.exists_unique_all L param p) (by simp [c.graph_dom_uformula h, h])

@[simp] lemma result_rel {k R v} (hR : L.IsRel k R) (hv : IsUTermVec L k v) :
    c.result L param (^rel k R v) = c.rel param k R v :=
  c.result_eq_of_graph (c.graph_rel hR hv)

@[simp] lemma result_nrel {k R v} (hR : L.IsRel k R) (hv : IsUTermVec L k v) :
    c.result L param (^nrel k R v) = c.nrel param k R v :=
  c.result_eq_of_graph (c.graph_nrel hR hv)

@[simp] lemma result_verum : c.result L param ^⊤ = c.verum param := c.result_eq_of_graph
  c.graph_verum

@[simp] lemma result_falsum : c.result L param ^⊥ = c.falsum param := c.result_eq_of_graph
  c.graph_falsum

@[simp] lemma result_and {p q}
    (hp : IsUFormula L p) (hq : IsUFormula L q) :
    c.result L param (p ^⋏ q) = c.and param p q (c.result L param p) (c.result L param q) :=
  c.result_eq_of_graph (c.graph_and hp hq (c.result_prop param hp) (c.result_prop param hq))

@[simp] lemma result_or {p q}
    (hp : IsUFormula L p) (hq : IsUFormula L q) :
    c.result L param (p ^⋎ q) = c.or param p q (c.result L param p) (c.result L param q) :=
  c.result_eq_of_graph (c.graph_or hp hq (c.result_prop param hp) (c.result_prop param hq))

@[simp] lemma result_all {p} (hp : IsUFormula L p) (hs : c.allSize param p = 1) :
    c.result L param (^∀ p) = c.all param p (adjoin (c.result L (c.allChanges param 0) p) (0)) :=
  c.result_eq_of_graph (c.graph_all hp (by simp [hs]) fun i hi ↦ by
    rcases lt_one_iff_eq_zero.mp (hs ▸ hi); simpa using c.result_prop _ hp)

@[simp] lemma result_exs {p} (hp : IsUFormula L p) (hs : c.exsSize param p = 1) :
    c.result L param (^∃ p) = c.exs param p (adjoin (c.result L (c.exsChanges param 0) p) (0)) :=
  c.result_eq_of_graph (c.graph_ex hp (by simp [hs]) fun i hi ↦ by
    rcases lt_one_iff_eq_zero.mp (hs ▸ hi); simpa using c.result_prop _ hp)

section

lemma result_defined : 𝚺ᴬ₁-Function₂ c.result L via β.result L := .mk fun v ↦ by
  simp [Blueprint.result, result, c.eval_graphDef]

instance result_definable : 𝚺ᴬ_[0 + 1]-Function₂ c.result L := c.result_defined.to_definable

end

lemma uformula_result_induction {P : V → V → V → Prop} (hP : 𝚺ᴬ₁-Relation₃ P)
    (hRel : ∀ param k R v, L.IsRel k R → IsUTermVec L k v → P param (^rel k R v) (c.rel param k R
      v))
    (hNRel : ∀ param k R v, L.IsRel k R → IsUTermVec L k v → P param (^nrel k R v) (c.nrel param k
      R v))
    (hverum : ∀ param, P param ^⊤ (c.verum param))
    (hfalsum : ∀ param, P param ^⊥ (c.falsum param))
    (hand : ∀ param p q, IsUFormula L p → IsUFormula L q →
      P param p (c.result L param p) → P param q (c.result L param q) → P param (p ^⋏ q) (c.and
        param p q (c.result L param p) (c.result L param q)))
    (hor : ∀ param p q, IsUFormula L p → IsUFormula L q →
      P param p (c.result L param p) → P param q (c.result L param q) → P param (p ^⋎ q) (c.or
        param p q (c.result L param p) (c.result L param q)))
    (hall : ∀ param p, IsUFormula L p →
      (∀ i < c.allSize param p,
        P (c.allChanges param i) p (c.result L (c.allChanges param i) p)) →
      P param (^∀ p) (c.result L param (^∀ p)))
    (hexs : ∀ param p, IsUFormula L p →
      (∀ i < c.exsSize param p,
        P (c.exsChanges param i) p (c.result L (c.exsChanges param i) p)) →
      P param (^∃ p) (c.result L param (^∃ p))) :
    ∀ {param p : V}, IsUFormula L p → P param p (c.result L param p) := by
  have : 𝚺ᴬ₁-Function₂ c.result L := c.result_definable
  have : 𝚺ᴬ₁-Function₂ c.allChanges := c.allChanges_defined.to_definable
  have : 𝚺ᴬ₁-Function₂ c.exsChanges := c.exChanges_defined.to_definable
  have : 𝚺ᴬ₁-Function₂ c.allSize := c.allSize_defined.to_definable
  have : 𝚺ᴬ₁-Function₂ c.exsSize := c.exsSize_defined.to_definable
  let f : V → V → V := fun p param ↦ Max.max param (Max.max
    (c.allChanges param (c.allSize param (π₂ (p - 1))))
    (c.exsChanges param (c.exsSize param (π₂ (p - 1)))))
  have hf : 𝚺ᴬ₁-Function₂ f := by aesop (config := { terminal := true }) (rule_sets := [Definability])
  intro param p
  apply bounded_all_sigma1_order_induction hf ?_ ?_ p param
  · apply Bounding.HierarchySymbol.Definable.imp
      (Bounding.HierarchySymbol.Definable.comp₁ (Bounding.HierarchySymbol.DefinableFunction.var _))
      (Bounding.HierarchySymbol.Definable.comp₃
        (Bounding.HierarchySymbol.DefinableFunction.var _)
        (Bounding.HierarchySymbol.DefinableFunction.var _)
        (Bounding.HierarchySymbol.DefinableFunction₂.comp
          (Bounding.HierarchySymbol.DefinableFunction.var _)
            (Bounding.HierarchySymbol.DefinableFunction.var _)))
  intro p param ih hp
  rcases hp.case with
    (⟨k, r, v, hkr, hv, rfl⟩ | ⟨k, r, v, hkr, hv, rfl⟩ | rfl | rfl | ⟨p₁, p₂, hp₁, hp₂, rfl⟩ | ⟨p₁,
      p₂, hp₁, hp₂, rfl⟩ | ⟨p₁, hp₁, rfl⟩ | ⟨p₁, hp₁, rfl⟩)
  · simpa [hkr, hv] using hRel param k r v hkr hv
  · simpa [hkr, hv] using hNRel param k r v hkr hv
  · simpa using hverum param
  · simpa using hfalsum param
  · simpa [c.result_and hp₁ hp₂] using
      hand param p₁ p₂ hp₁ hp₂ (ih p₁ (by simp) param (by simp [f]) hp₁) (ih p₂ (by simp) param (by
        simp [f]) hp₂)
  · simpa [c.result_or hp₁ hp₂] using
      hor param p₁ p₂ hp₁ hp₂ (ih p₁ (by simp) param (by simp [f]) hp₁) (ih p₂ (by simp) param (by
        simp [f]) hp₂)
  · exact hall param p₁ hp₁ fun i hi ↦
      ih p₁ (by simp) _ (by simp [f, qqAll, c.allChanges_monotone hi.le]) hp₁
  · exact hexs param p₁ hp₁ fun i hi ↦
      ih p₁ (by simp) _ (by simp [f, qqExs, c.exsChanges_monotone hi.le]) hp₁

end Construction

end UformulaRec1

variable {Γ : Polarity} {m : ℕ}

section bv

namespace BV

variable (L)

noncomputable def blueprint : UformulaRec1.Blueprint where
  rel := .mkSigma (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((termBVVecGraph L) ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 5) :> (![]))))) (listMaxDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))))))
  nrel := .mkSigma (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((termBVVecGraph L) ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 5) :> (![]))))) (listMaxDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))))))
  verum := .mkSigma (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 0), (FFL.FirstOrder.Semiterm.numeral 0)])
  falsum := .mkSigma (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 0), (FFL.FirstOrder.Semiterm.numeral 0)])
  and := .mkSigma (max.dfn ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 5) :> (![])))))
  or := .mkSigma (max.dfn ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 5) :> (![])))))
  all := .mkSigma (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (nthDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.numeral 0) :> (![]))))) (subDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.numeral 1) :> (![])))))))
  exs := .mkSigma (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (nthDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.numeral 0) :> (![]))))) (subDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.numeral 1) :> (![])))))))

noncomputable def construction : UformulaRec1.Construction V (blueprint L) where
  rel {_} := fun k _ v ↦ listMax (termBVVec L k v)
  nrel {_} := fun k _ v ↦ listMax (termBVVec L k v)
  verum {_} := 0
  falsum {_} := 0
  and {_} := fun _ _ y₁ y₂ ↦ Max.max y₁ y₂
  or {_} := fun _ _ y₁ y₂ ↦ Max.max y₁ y₂
  all {_} := fun _ ys ↦ ys.[0] - 1
  exs {_} := fun _ ys ↦ ys.[0] - 1
  rel_defined := .mk fun v ↦ by simp [blueprint]
  nrel_defined := .mk fun v ↦ by simp [blueprint]
  verum_defined := .mk fun v ↦ by simp [blueprint]
  falsum_defined := .mk fun v ↦ by simp [blueprint]
  and_defined := .mk fun v ↦ by simp [blueprint]
  or_defined := .mk fun v ↦ by simp [blueprint]
  all_defined := .mk fun v ↦ by simp [blueprint]
  exs_defined := .mk fun v ↦ by simp [blueprint]

end BV

open BV

variable (L)

noncomputable def bv (p : V) : V := (BV.construction L).result L 0 p

noncomputable def bvGraph : 𝚺ᴬ₁.Semisentence 2 := ((BV.blueprint L).result L).rew (Rew.subst ![#0,
  (FFL.FirstOrder.Semiterm.numeral 0), #1])

variable {L}

section

instance bv.defined : 𝚺ᴬ₁-Function₁ bv (V := V) L via bvGraph L := .mk fun v ↦ by
  simpa [bvGraph, Matrix.comp_vecCons', Matrix.constant_eq_singleton] using! (BV.construction
    L).result_defined.defined ![v 0, 0, v 1]

instance bv.definable : 𝚺ᴬ₁-Function₁ bv (V := V) L := bv.defined.to_definable

instance bv.definable' : Γᴬ_[m + 1]-Function₁ bv (V := V) L := bv.definable.of_sigmaOne

end

@[simp] lemma bv_rel {k R v : V} (hR : L.IsRel k R) (hv : IsUTermVec L k v) :
    bv L (^rel k R v) = listMax (termBVVec L k v) := by simp [bv, hR, hv, BV.construction]

@[simp] lemma bv_nrel {k R v : V} (hR : L.IsRel k R) (hv : IsUTermVec L k v) :
    bv L (^nrel k R v) = listMax (termBVVec L k v) := by simp [bv, hR, hv, BV.construction]

@[simp] lemma bv_verum : bv L (^⊤ : V) = 0 := by simp [bv, BV.construction]

@[simp] lemma bv_falsum : bv L (^⊥ : V) = 0 := by simp [bv, BV.construction]

@[simp] lemma bv_and {p q : V} (hp : IsUFormula L p) (hq : IsUFormula L q) :
    bv L (p ^⋏ q) = Max.max (bv L p) (bv L q) := by simp [bv, hp, hq, BV.construction]

@[simp] lemma bv_or {p q : V} (hp : IsUFormula L p) (hq : IsUFormula L q) :
    bv L (p ^⋎ q) = Max.max (bv L p) (bv L q) := by simp [bv, hp, hq, construction]

@[simp] lemma bv_all {p : V} (hp : IsUFormula L p) : bv L (^∀ p) = bv L p - 1 := by simp [bv, hp,
  construction]

@[simp] lemma bv_ex {p : V} (hp : IsUFormula L p) : bv L (^∃ p) = bv L p - 1 := by simp [bv, hp,
  construction]

lemma bv_eq_of_not_isUFormula {p : V} (h : ¬IsUFormula L p) : bv L p = 0 := (construction
  L).result_prop_not _ h

end bv

section isSemiformula

variable (L)

structure IsSemiformula (n p : V) : Prop where
  isUFormula : IsUFormula L p
  bv_le : bv L p ≤ n

abbrev IsFormula (p : V) : Prop := IsSemiformula L 0 p

noncomputable def isSemiformula : 𝚫ᴬ₁.Semisentence 2 := .mkDelta
  (.mkSigma (@HWedge.hWedge _ _ _ Wedge.instHWedge ((isUFormula L).sigma ⇜ ((FFL.FirstOrder.Semiterm.bvar 1) :> (![]))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((bvGraph L) ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> (![])))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.LE.le ![(FFL.FirstOrder.Semiterm.bvar 0), (FFL.FirstOrder.Semiterm.bvar 1)])))))
  (.mkPi (@HWedge.hWedge _ _ _ Wedge.instHWedge ((isUFormula L).pi ⇜ ((FFL.FirstOrder.Semiterm.bvar 1) :> (![]))) (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow ((bvGraph L) ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> (![])))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.LE.le ![(FFL.FirstOrder.Semiterm.bvar 0), (FFL.FirstOrder.Semiterm.bvar 1)])))))

variable {L}

lemma isSemiformula_iff {n p : V} :
    IsSemiformula L n p ↔ IsUFormula L p ∧ bv L p ≤ n :=
  ⟨fun h ↦ ⟨h.isUFormula, h.bv_le⟩, by rintro ⟨hp, h⟩; exact ⟨hp, h⟩⟩

section

instance IsSemiformula.defined : 𝚫ᴬ₁-Relation IsSemiformula (V := V) L via isSemiformula L := .mk <|
  by
  constructor
  · intro v; simp [isSemiformula, Bounding.HierarchySymbol.Semiformula.val_sigma, bv.defined.iff]
  · intro v; simp [isSemiformula, Bounding.HierarchySymbol.Semiformula.val_sigma, bv.defined.iff,
    isSemiformula_iff]

instance IsSemiformula.definable : 𝚫ᴬ₁-Relation IsSemiformula (V := V) L :=
  IsSemiformula.defined.to_definable

instance IsSemiformula.definable' : Γᴬ_[m + 1]-Relation IsSemiformula (V := V) L :=
  IsSemiformula.definable.of_deltaOne

end

@[simp] lemma IsUFormula.isSemiformula {p : V} (h : IsUFormula L p) : IsSemiformula L (bv L p) p
  where
  isUFormula := h
  bv_le := by rfl

@[simp] lemma IsSemiformula.rel {n k r v : V} :
    IsSemiformula L n (^rel k r v) ↔ L.IsRel k r ∧ IsSemitermVec L k n v := by
  constructor
  · intro h
    have hrv : L.IsRel k r ∧ IsUTermVec L k v := by simpa using h.isUFormula
    exact ⟨hrv.1, hrv.2, fun {i} hi ↦ by
      have : listMax (termBVVec L k v) ≤ n := by simpa [hrv] using h.bv_le
      exact le_trans (le_trans (by simp_all) (nth_le_listMax (i := i) (by simp_all))) this⟩
  · rintro ⟨hr, hv⟩
    exact ⟨by simp [hr, hv.isUTerm], by
      rw [bv_rel hr hv.isUTerm]
      apply listMaxss_le
      intro i hi
      have := hv.bv (i := i) (by simpa [hv.isUTerm] using hi)
      rwa [nth_termBVVec hv.isUTerm (by simpa [hv.isUTerm] using hi)]⟩

@[simp] lemma IsSemiformula.nrel {n k r v : V} :
    IsSemiformula L n (^nrel k r v) ↔ L.IsRel k r ∧ IsSemitermVec L k n v := by
  constructor
  · intro h
    have hrv : L.IsRel k r ∧ IsUTermVec L k v := by simpa using h.isUFormula
    exact ⟨hrv.1, hrv.2, fun {i} hi ↦ by
      have : listMax (termBVVec L k v) ≤ n := by simpa [hrv] using h.bv_le
      exact le_trans (le_trans (by simp_all) (nth_le_listMax (i := i) (by simp_all))) this⟩
  · rintro ⟨hr, hv⟩
    exact ⟨by simp [hr, hv.isUTerm], by
      rw [bv_nrel hr hv.isUTerm]
      apply listMaxss_le
      intro i hi
      have := hv.bv (i := i) (by simpa [hv.isUTerm] using hi)
      rwa [nth_termBVVec hv.isUTerm (by simpa [hv.isUTerm] using hi)]⟩

@[simp] lemma IsSemiformula.verum {n : V} : IsSemiformula L n ^⊤ := ⟨by simp, by simp⟩

@[simp] lemma IsSemiformula.falsum {n : V} : IsSemiformula L n ^⊥ := ⟨by simp, by simp⟩

@[simp] lemma IsSemiformula.and {n p q : V} :
    IsSemiformula L n (p ^⋏ q) ↔ IsSemiformula L n p ∧ IsSemiformula L n q := by
  constructor
  · intro h
    have hpq : IsUFormula L p ∧ IsUFormula L q := by simpa using h.isUFormula
    have hbv : bv L p ≤ n ∧ bv L q ≤ n := by simpa [hpq] using h.bv_le
    exact ⟨⟨hpq.1, hbv.1⟩, ⟨hpq.2, hbv.2⟩⟩
  · rintro ⟨hp, hq⟩
    exact ⟨by simp [hp.isUFormula, hq.isUFormula], by simp [hp.isUFormula, hq.isUFormula, hp.bv_le,
      hq.bv_le]⟩

@[simp] lemma IsSemiformula.or {n p q : V} :
    IsSemiformula L n (p ^⋎ q) ↔ IsSemiformula L n p ∧ IsSemiformula L n q := by
  constructor
  · intro h
    have hpq : IsUFormula L p ∧ IsUFormula L q := by simpa using h.isUFormula
    have hbv : bv L p ≤ n ∧ bv L q ≤ n := by simpa [hpq] using h.bv_le
    exact ⟨⟨hpq.1, hbv.1⟩, ⟨hpq.2, hbv.2⟩⟩
  · rintro ⟨hp, hq⟩
    exact ⟨by simp [hp.isUFormula, hq.isUFormula], by simp [hp.isUFormula, hq.isUFormula, hp.bv_le,
      hq.bv_le]⟩

@[simp] lemma IsSemiformula.all {n p : V} :
    IsSemiformula L n (^∀ p) ↔ IsSemiformula L (n + 1) p := by
  constructor
  · intro h
    exact ⟨by simpa using h.isUFormula, by
      simpa [show IsUFormula L p by simpa using h.isUFormula] using h.bv_le⟩
  · intro h
    exact ⟨by simp [h.isUFormula], by simp [h.isUFormula, h.bv_le]⟩

@[simp] lemma IsSemiformula.exs {n p : V} :
    IsSemiformula L n (^∃ p) ↔ IsSemiformula L (n + 1) p := by
  constructor
  · intro h
    exact ⟨by simpa using h.isUFormula, by
      simpa [show IsUFormula L p by simpa using h.isUFormula] using h.bv_le⟩
  · intro h
    exact ⟨by simp [h.isUFormula], by simp [h.isUFormula, h.bv_le]⟩

lemma IsSemiformula.case_iff {n p : V} :
    IsSemiformula L n p ↔
    (∃ k R v, L.IsRel k R ∧ IsSemitermVec L k n v ∧ p = ^rel k R v) ∨
    (∃ k R v, L.IsRel k R ∧ IsSemitermVec L k n v ∧ p = ^nrel k R v) ∨
    (p = ^⊤) ∨
    (p = ^⊥) ∨
    (∃ p₁ p₂, IsSemiformula L n p₁ ∧ IsSemiformula L n p₂ ∧ p = p₁ ^⋏ p₂) ∨
    (∃ p₁ p₂, IsSemiformula L n p₁ ∧ IsSemiformula L n p₂ ∧ p = p₁ ^⋎ p₂) ∨
    (∃ p₁, IsSemiformula L (n + 1) p₁ ∧ p = ^∀ p₁) ∨
    (∃ p₁, IsSemiformula L (n + 1) p₁ ∧ p = ^∃ p₁) := by
  constructor
  · intro h
    rcases h.isUFormula.case with
      (⟨k, r, v, _, _, rfl⟩ | ⟨k, r, v, _, _, rfl⟩ | rfl | rfl | ⟨p₁, p₂, _, _, rfl⟩ | ⟨p₁, p₂, _,
        _, rfl⟩ | ⟨p₁, _, rfl⟩ | ⟨p₁, _, rfl⟩)
    · have : L.IsRel k r ∧ IsSemitermVec L k n v := by simpa using h
      left; exact ⟨k, r, v, by simp [this]⟩;
    · have : L.IsRel k r ∧ IsSemitermVec L k n v := by simpa using h
      right; left; exact ⟨k, r, v, by simp [this]⟩;
    · right; right; left; rfl;
    · right; right; right; left; rfl;
    · have : IsSemiformula L n p₁ ∧ IsSemiformula L n p₂ := by simpa using h
      right; right; right; right; (try left); exact ⟨p₁, p₂, by simp [this]⟩;
    · have : IsSemiformula L n p₁ ∧ IsSemiformula L n p₂ := by simpa using h
      right; right; right; right; right; (try left); exact ⟨p₁, p₂, by simp [this]⟩;
    · have : IsSemiformula L (n + 1) p₁ := by simpa using h
      right; right; right; right; right; right; (try left); exact ⟨p₁, by simp [this]⟩;
    · have : IsSemiformula L (n + 1) p₁ := by simpa using h
      right; right; right; right; right; right; right; (try left); exact ⟨p₁, by simp [this]⟩;
  · rintro (⟨k, R, v, hR, hv, rfl⟩ | ⟨k, R, v, hR, hv, rfl⟩ | rfl | rfl | ⟨p₁, p₂, h₁, h₂, rfl⟩ |
    ⟨p₁, p₂, h₁, h₂, rfl⟩ | ⟨p₁, h₁, rfl⟩ | ⟨p₁, h₁, rfl⟩) <;> simp [*]

lemma IsSemiformula.case {P : V → V → Prop} {n p} (hp : IsSemiformula L n p)
    (hrel : ∀ n k r v, L.IsRel k r → IsSemitermVec L k n v → P n (^rel k r v))
    (hnrel : ∀ n k r v, L.IsRel k r → IsSemitermVec L k n v → P n (^nrel k r v))
    (hverum : ∀ n, P n ^⊤)
    (hfalsum : ∀ n, P n ^⊥)
    (hand : ∀ n p q, IsSemiformula L n p → IsSemiformula L n q → P n (p ^⋏ q))
    (hor : ∀ n p q, IsSemiformula L n p → IsSemiformula L n q → P n (p ^⋎ q))
    (hall : ∀ n p, IsSemiformula L (n + 1) p → P n (^∀ p))
    (hexs : ∀ n p, IsSemiformula L (n + 1) p → P n (^∃ p)) : P n p := by
  rcases IsSemiformula.case_iff.mp hp with
    (⟨k, R, v, hR, hv, rfl⟩ | ⟨k, R, v, hR, hv, rfl⟩ | rfl | rfl | ⟨p₁, p₂, h₁, h₂, rfl⟩ | ⟨p₁, p₂,
      h₁, h₂, rfl⟩ | ⟨p₁, h₁, rfl⟩ | ⟨p₁, h₁, rfl⟩)
  · exact hrel _ _ _ _ hR hv
  · exact hnrel _ _ _ _ hR hv
  · exact hverum n
  · exact hfalsum n
  · exact hand _ _ _ h₁ h₂
  · exact hor _ _ _ h₁ h₂
  · exact hall _ _ h₁
  · exact hexs _ _ h₁

lemma IsSemiformula.sigma1_structural_induction {P : V → V → Prop} (hP : 𝚺ᴬ₁-Relation P)
    (hrel : ∀ n k r v, L.IsRel k r → IsSemitermVec L k n v → P n (^rel k r v))
    (hnrel : ∀ n k r v, L.IsRel k r → IsSemitermVec L k n v → P n (^nrel k r v))
    (hverum : ∀ n, P n ^⊤)
    (hfalsum : ∀ n, P n ^⊥)
    (hand : ∀ n p q, IsSemiformula L n p → IsSemiformula L n q → P n p → P n q → P n (p ^⋏ q))
    (hor : ∀ n p q, IsSemiformula L n p → IsSemiformula L n q → P n p → P n q → P n (p ^⋎ q))
    (hall : ∀ n p, IsSemiformula L (n + 1) p → P (n + 1) p → P n (^∀ p))
    (hexs : ∀ n p, IsSemiformula L (n + 1) p → P (n + 1) p → P n (^∃ p)) {n p} :
    IsSemiformula L n p → P n p := by
  have : 𝚺ᴬ₁-Function₂ (fun _ (n : V) ↦ n + 1) := by aesop (config := { terminal := true }) (rule_sets := [Definability])
  apply bounded_all_sigma1_order_induction this ?_ ?_ p n
  · apply Bounding.HierarchySymbol.Definable.imp
    · exact Bounding.HierarchySymbol.Definable.comp₂
        (Bounding.HierarchySymbol.DefinableFunction.var _)
        (Bounding.HierarchySymbol.DefinableFunction.var _)
    · exact Bounding.HierarchySymbol.Definable.comp₂
        (Bounding.HierarchySymbol.DefinableFunction.var _)
        (Bounding.HierarchySymbol.DefinableFunction.var _)
  intro p n ih hp
  rcases IsSemiformula.case_iff.mp hp with
    (⟨k, R, v, hR, hv, rfl⟩ | ⟨k, R, v, hR, hv, rfl⟩ | rfl | rfl | ⟨p₁, p₂, h₁, h₂, rfl⟩ | ⟨p₁, p₂,
      h₁, h₂, rfl⟩ | ⟨p₁, h₁, rfl⟩ | ⟨p₁, h₁, rfl⟩)
  · apply hrel _ _ _ _ hR hv
  · apply hnrel _ _ _ _ hR hv
  · apply hverum
  · apply hfalsum
  · apply hand _ _ _ h₁ h₂ (ih p₁ (by simp) n (by simp) h₁) (ih p₂ (by simp) n (by simp) h₂)
  · apply hor _ _ _ h₁ h₂ (ih p₁ (by simp) n (by simp) h₁) (ih p₂ (by simp) n (by simp) h₂)
  · apply hall _ _ h₁ (ih p₁ (by simp) (n + 1) (by simp) h₁)
  · apply hexs _ _ h₁ (ih p₁ (by simp) (n + 1) (by simp) h₁)

lemma IsSemiformula.pi1_structural_induction {P : V → V → Prop} (hP : 𝚷ᴬ₁-Relation P)
    (hrel : ∀ n k r v, L.IsRel k r → IsSemitermVec L k n v → P n (^rel k r v))
    (hnrel : ∀ n k r v, L.IsRel k r → IsSemitermVec L k n v → P n (^nrel k r v))
    (hverum : ∀ n, P n ^⊤)
    (hfalsum : ∀ n, P n ^⊥)
    (hand : ∀ n p q, IsSemiformula L n p → IsSemiformula L n q → P n p → P n q → P n (p ^⋏ q))
    (hor : ∀ n p q, IsSemiformula L n p → IsSemiformula L n q → P n p → P n q → P n (p ^⋎ q))
    (hall : ∀ n p, IsSemiformula L (n + 1) p → P (n + 1) p → P n (^∀ p))
    (hexs : ∀ n p, IsSemiformula L (n + 1) p → P (n + 1) p → P n (^∃ p)) {n p} :
    IsSemiformula L n p → P n p := by
  suffices IsUFormula L p → ∀ n, IsSemiformula L n p → P n p by intro h; exact this h.isUFormula n h
  apply IsUFormula.ISigma1.pi1_succ_induction (P := fun p ↦ ∀ n, IsSemiformula L n p → P n p)
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  · intro k R v hR _ n h
    have : L.IsRel k R ∧ IsSemitermVec L k n v := by simpa using h
    exact hrel _ _ _ _ hR this.2
  · intro k R v hR _ n h
    have : L.IsRel k R ∧ IsSemitermVec L k n v := by simpa using h
    exact hnrel _ _ _ _ hR this.2
  · intro n _; apply hverum
  · intro n _; apply hfalsum
  · intro p q _ _ ihp ihq n h
    have : IsSemiformula L n p ∧ IsSemiformula L n q := by simpa using h
    apply hand _ _ _ this.1 this.2 (ihp n this.1) (ihq n this.2)
  · intro p q _ _ ihp ihq n h
    have : IsSemiformula L n p ∧ IsSemiformula L n q := by simpa using h
    apply hor _ _ _ this.1 this.2 (ihp n this.1) (ihq n this.2)
  · intro p _ ihp n h
    have : IsSemiformula L (n + 1) p := by simpa using h
    apply hall _ _ this (ihp _ this)
  · intro p _ ihp n h
    have : IsSemiformula L (n + 1) p := by simpa using h
    apply hexs _ _ this (ihp _ this)

lemma IsSemiformula.induction1 (Γ) {P : V → V → Prop} (hP : Γᴬ_[1]-Relation P)
    (hrel : ∀ n k r v, L.IsRel k r → IsSemitermVec L k n v → P n (^rel k r v))
    (hnrel : ∀ n k r v, L.IsRel k r → IsSemitermVec L k n v → P n (^nrel k r v))
    (hverum : ∀ n, P n ^⊤)
    (hfalsum : ∀ n, P n ^⊥)
    (hand : ∀ n p q, IsSemiformula L n p → IsSemiformula L n q → P n p → P n q → P n (p ^⋏ q))
    (hor : ∀ n p q, IsSemiformula L n p → IsSemiformula L n q → P n p → P n q → P n (p ^⋎ q))
    (hall : ∀ n p, IsSemiformula L (n + 1) p → P (n + 1) p → P n (^∀ p))
    (hexs : ∀ n p, IsSemiformula L (n + 1) p → P (n + 1) p → P n (^∃ p)) {n p} :
    IsSemiformula L n p → P n p :=
  match Γ with
  | 𝚺 => IsSemiformula.sigma1_structural_induction hP hrel hnrel hverum hfalsum hand hor hall hexs
  | 𝚷 => IsSemiformula.pi1_structural_induction hP hrel hnrel hverum hfalsum hand hor hall hexs
  | 𝚫 => IsSemiformula.sigma1_structural_induction hP.of_delta hrel hnrel hverum hfalsum hand hor
    hall hexs


lemma IsSemiformula.pos {n p : V} (h : IsSemiformula L n p) : 0 < p := h.isUFormula.pos

@[simp] lemma IsSemiformula.not_zero (m : V) : ¬IsSemiformula L m (0 : V) := by intro h; simpa
  using h.pos

end isSemiformula

namespace UformulaRec1.Construction

variable {β : Blueprint} {c : Construction V β} {param : V}

lemma semiformula_result_induction {P : V → V → V → V → Prop} (hP : 𝚺ᴬ₁-Relation₄ P)
    (hRel : ∀ n param k R v, L.IsRel k R → IsSemitermVec L k n v → P param n (^rel k R v) (c.rel
      param k R v))
    (hNRel : ∀ n param k R v, L.IsRel k R → IsSemitermVec L k n v → P param n (^nrel k R v) (c.nrel
      param k R v))
    (hverum : ∀ n param, P param n ^⊤ (c.verum param))
    (hfalsum : ∀ n param, P param n ^⊥ (c.falsum param))
    (hand : ∀ n param p q, IsSemiformula L n p → IsSemiformula L n q →
      P param n p (c.result L param p) → P param n q (c.result L param q) → P param n (p ^⋏ q)
        (c.and param p q (c.result L param p) (c.result L param q)))
    (hor : ∀ n param p q, IsSemiformula L n p → IsSemiformula L n q →
      P param n p (c.result L param p) → P param n q (c.result L param q) → P param n (p ^⋎ q)
        (c.or param p q (c.result L param p) (c.result L param q)))
    (hall : ∀ n param p, IsSemiformula L (n + 1) p →
      (∀ i < c.allSize param p,
        P (c.allChanges param i) (n + 1) p (c.result L (c.allChanges param i) p)) →
      P param n (^∀ p) (c.result L param (^∀ p)))
    (hexs : ∀ n param p, IsSemiformula L (n + 1) p →
      (∀ i < c.exsSize param p,
        P (c.exsChanges param i) (n + 1) p (c.result L (c.exsChanges param i) p)) →
      P param n (^∃ p) (c.result L param (^∃ p))) :
    ∀ {param n p : V}, IsSemiformula L n p → P param n p (c.result L param p) := by
  have : 𝚺ᴬ₁-Function₂ c.result L := c.result_definable
  have : 𝚺ᴬ₁-Function₂ c.allChanges := c.allChanges_defined.to_definable
  have : 𝚺ᴬ₁-Function₂ c.exsChanges := c.exChanges_defined.to_definable
  have : 𝚺ᴬ₁-Function₂ c.allSize := c.allSize_defined.to_definable
  have : 𝚺ᴬ₁-Function₂ c.exsSize := c.exsSize_defined.to_definable
  let f : V → V → V → V := fun p param _ ↦ Max.max param (Max.max
    (c.allChanges param (c.allSize param (π₂ (p - 1))))
    (c.exsChanges param (c.exsSize param (π₂ (p - 1)))))
  have hf : 𝚺ᴬ₁-Function₃ f := by aesop (config := { terminal := true }) (rule_sets := [Definability])
  let g : V → V → V → V := fun _ _ n ↦ n + 1
  have hg : 𝚺ᴬ₁-Function₃ g := by aesop (config := { terminal := true }) (rule_sets := [Definability])
  intro param n p
  apply bounded_all_sigma1_order_induction₂ hf hg ?_ ?_ p param n
  · apply Bounding.HierarchySymbol.Definable.imp
    · exact Bounding.HierarchySymbol.Definable.comp₂
        (Bounding.HierarchySymbol.DefinableFunction.var _)
        (Bounding.HierarchySymbol.DefinableFunction.var _)
    · apply (Bounding.HierarchySymbol.Definable.comp₄
        (Bounding.HierarchySymbol.DefinableFunction.var _)
        (Bounding.HierarchySymbol.DefinableFunction.var _)
        (Bounding.HierarchySymbol.DefinableFunction.var _))
      apply Bounding.HierarchySymbol.DefinableFunction₂.comp
        (Bounding.HierarchySymbol.DefinableFunction.var _)
          (Bounding.HierarchySymbol.DefinableFunction.var _)
  intro p param n ih hp
  rcases IsSemiformula.case_iff.mp hp with
    (⟨k, R, v, hR, hv, rfl⟩ | ⟨k, R, v, hR, hv, rfl⟩ | rfl | rfl | ⟨p₁, p₂, h₁, h₂, rfl⟩ | ⟨p₁, p₂,
      h₁, h₂, rfl⟩ | ⟨p₁, h₁, rfl⟩ | ⟨p₁, h₁, rfl⟩)
  · simpa [hR, hv.isUTerm] using hRel n param k R v hR hv
  · simpa [hR, hv.isUTerm] using hNRel n param k R v hR hv
  · simpa using hverum n param
  · simpa using hfalsum n param
  · simpa [h₁.isUFormula, h₂.isUFormula] using
      hand n param p₁ p₂ h₁ h₂
        (ih p₁ (by simp) param (by simp [f]) n (by simp [g]) h₁)
        (ih p₂ (by simp) param (by simp [f]) n (by simp [g]) h₂)
  · simpa [h₁.isUFormula, h₂.isUFormula] using
      hor n param p₁ p₂ h₁ h₂
        (ih p₁ (by simp) param (by simp [f]) n (by simp [g]) h₁)
        (ih p₂ (by simp) param (by simp [f]) n (by simp [g]) h₂)
  · simpa [h₁.isUFormula] using
      hall n param p₁ h₁ fun i hi ↦ ih p₁ (by simp) _
        (by simp [f, qqAll, c.allChanges_monotone hi.le]) (n + 1) (by simp [g]) h₁
  · simpa [h₁.isUFormula] using
      hexs n param p₁ h₁ fun i hi ↦ ih p₁ (by simp) _
        (by simp [f, qqExs, c.exsChanges_monotone hi.le]) (n + 1) (by simp [g]) h₁

end UformulaRec1.Construction

end FFL.FirstOrder.Arithmetic.Bootstrapping
end

section
/-! unit: Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Formula.Functions (from Vendor/Foundation/FirstOrder/Arithmetic/Bootstrapping/Syntax/Formula/Functions.lean) -/


section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
set_option autoImplicit true
namespace FFL.FirstOrder.Arithmetic.Bootstrapping

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

variable {L : Language} [L.Encodable] [L.LORDefinable]

/-! ### Negation function -/

section negation

namespace Negation

def blueprint : UformulaRec1.Blueprint where
  rel := .mkSigma (qqNRelDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> (![]))))))
  nrel := .mkSigma (qqRelDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> (![]))))))
  verum := .mkSigma (qqFalsumDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> (![])))
  falsum := .mkSigma (qqVerumDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> (![])))
  and := .mkSigma (qqOrDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 5) :> (![])))))
  or := .mkSigma (qqAndDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 5) :> (![])))))
  all := .mkSigma (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (nthDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.numeral 0) :> (![]))))) (qqExsDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))))))
  exs := .mkSigma (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (nthDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.numeral 0) :> (![]))))) (qqAllDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))))))

noncomputable def construction : UformulaRec1.Construction V blueprint where
  rel {_} := fun k R v ↦ ^nrel k R v
  nrel {_} := fun k R v ↦ ^rel k R v
  verum {_} := ^⊥
  falsum {_} := ^⊤
  and {_} := fun _ _ y₁ y₂ ↦ y₁ ^⋎ y₂
  or {_} := fun _ _ y₁ y₂ ↦ y₁ ^⋏ y₂
  all {_} := fun _ ys ↦ ^∃ ys.[0]
  exs {_} := fun _ ys ↦ ^∀ ys.[0]
  rel_defined := .mk fun v ↦ by simp [blueprint]
  nrel_defined := .mk fun v ↦ by simp [blueprint]
  verum_defined := .mk fun v ↦ by simp [blueprint]
  falsum_defined := .mk fun v ↦ by simp [blueprint]
  and_defined := .mk fun v ↦ by simp [blueprint]
  or_defined := .mk fun v ↦ by simp [blueprint]
  all_defined := .mk fun v ↦ by simp [blueprint]
  exs_defined := .mk fun v ↦ by simp [blueprint]

end Negation

open Negation

variable (L)

noncomputable def neg (p : V) : V := construction.result L 0 p

noncomputable def negGraph : 𝚺ᴬ₁.Semisentence 2 :=
  (blueprint.result L).rew (Rew.subst ![#0, (FFL.FirstOrder.Semiterm.numeral 0), #1])

variable {L}

section

instance neg.defined : 𝚺ᴬ₁-Function₁ neg (V := V) L via negGraph L  := .mk fun v ↦ by
  simpa [negGraph, Matrix.comp_vecCons', Matrix.constant_eq_singleton]
      using! construction.result_defined.defined ![v 0, 0, v 1]

instance neg.definable : 𝚺ᴬ₁-Function₁ neg (V := V) L := neg.defined.to_definable

instance neg.definable' (Γ m) : Γᴬ_[m + 1]-Function₁ neg (V := V) L := .of_sigmaOne neg.definable

end

@[simp] lemma neg_rel {k R v : V} (hR : L.IsRel k R) (hv : IsUTermVec L k v) :
    neg L (^rel k R v) = ^nrel k R v := by simp [neg, hR, hv, construction]

@[simp] lemma neg_nrel {k R v : V} (hR : L.IsRel k R) (hv : IsUTermVec L k v) :
    neg L (^nrel k R v) = ^rel k R v := by simp [neg, hR, hv, construction]

@[simp] lemma neg_verum :
    neg L (^⊤ : V) = ^⊥ := by simp [neg, construction]

@[simp] lemma neg_falsum :
    neg L (^⊥ : V) = ^⊤ := by simp [neg, construction]

@[simp] lemma neg_and {p q : V} (hp : IsUFormula L p) (hq : IsUFormula L q) :
    neg L (p ^⋏ q) = neg L p ^⋎ neg L q := by simp [neg, hp, hq, construction]

@[simp] lemma neg_or {p q : V} (hp : IsUFormula L p) (hq : IsUFormula L q) :
    neg L (p ^⋎ q) = neg L p ^⋏ neg L q := by simp [neg, hp, hq, construction]

@[simp] lemma neg_all {p : V} (hp : IsUFormula L p) :
    neg L (^∀ p) = ^∃ (neg L p) := by simp [neg, hp, construction]

@[simp] lemma neg_ex {p : V} (hp : IsUFormula L p) :
    neg L (^∃ p) = ^∀ (neg L p) := by simp [neg, hp, construction]

lemma neg_not_uformula {x : V} (h : ¬IsUFormula L x) :
    neg L x = 0 := construction.result_prop_not _ h

lemma IsUFormula.neg {p : V} : IsUFormula L p → IsUFormula L (neg L p) := by
  apply IsUFormula.ISigma1.sigma1_succ_induction
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  · intro k r v hr hv; simp [hr, hv]
  · intro k r v hr hv; simp [hr, hv]
  · simp
  · simp
  · intro p q hp hq ihp ihq; simp [hp, hq, ihp, ihq]
  · intro p q hp hq ihp ihq; simp [hp, hq, ihp, ihq]
  · intro p hp ihp; simp [hp, ihp]
  · intro p hp ihp; simp [hp, ihp]

@[simp] lemma IsUFormula.bv_neg {p : V} :
    IsUFormula L p → bv L (Bootstrapping.neg L p) = bv L p := by
  apply IsUFormula.ISigma1.sigma1_succ_induction
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  · intro k R v hR hv; simp [*]
  · intro k R v hR hv; simp [*]
  · simp
  · simp
  · intro p q hp hq ihp ihq; simp [hp, hq, hp.neg, hq.neg, ihp, ihq]
  · intro p q hp hq ihp ihq; simp [hp, hq, hp.neg, hq.neg, ihp, ihq]
  · intro p hp ihp; simp [hp, hp.neg, ihp]
  · intro p hp ihp; simp [hp, hp.neg, ihp]

@[simp] lemma IsUFormula.neg_neg {p : V} :
    IsUFormula L p → Bootstrapping.neg L (Bootstrapping.neg L p) = p := by
  apply IsUFormula.ISigma1.sigma1_succ_induction
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  · intro k r v hr hv; simp [hr, hv]
  · intro k r v hr hv; simp [hr, hv]
  · simp
  · simp
  · intro p q hp hq ihp ihq; simp [hp, hq, hp.neg, hq.neg, ihp, ihq]
  · intro p q hp hq ihp ihq; simp [hp, hq, hp.neg, hq.neg, ihp, ihq]
  · intro p hp ihp; simp [hp, hp.neg, ihp]
  · intro p hp ihp; simp [hp, hp.neg, ihp]

@[simp] lemma IsUFormula.neg_iff {p : V} :
    IsUFormula L (Bootstrapping.neg L p) ↔ IsUFormula L p := by
  constructor
  · intro h; by_contra hp
    have Hp : IsUFormula L p := by by_contra hp; simp [neg_not_uformula hp] at h
    contradiction
  · exact IsUFormula.neg

@[simp] lemma IsSemiformula.neg_iff {n p : V} :
    IsSemiformula L n (neg L p) ↔ IsSemiformula L n p := by
  constructor
  · intro h; by_contra hp
    have Hp : IsUFormula L p := by by_contra hp; simp [neg_not_uformula hp] at h
    have : IsSemiformula L n p := ⟨Hp, by simpa [Hp.bv_neg] using h.bv_le⟩
    contradiction
  · intro h; exact ⟨by simp [h.isUFormula], by simpa [h.isUFormula] using h.bv_le⟩

alias ⟨IsSemiformula.elim_neg, IsSemiformula.neg⟩ := IsSemiformula.neg_iff

@[simp] lemma neg_inj_iff {p q : V} (hp : IsUFormula L p) (hq : IsUFormula L q) :
    neg L p = neg L q ↔ p = q := by
  constructor
  · intro h; simpa [hp.neg_neg, hq.neg_neg] using congrArg (neg L) h
  · rintro rfl; rfl

end negation

variable (L)

noncomputable def imp (p q : V) : V := neg L p ^⋎ q

notation:60 p:61 " ^→[" L "] " q:60 => Language.imp L p q

noncomputable def impGraph : 𝚺ᴬ₁.Semisentence 3 :=
  .mkSigma (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((negGraph L) ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> (![])))) (qqOrDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> (![])))))))

noncomputable def iff (p q : V) : V := (imp L p q) ^⋏ (imp L q p)

noncomputable def iffGraph : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((impGraph L) ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> (![]))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((impGraph L) ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> (![]))))) (qqAndDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![])))))))))

variable {L}

section imp

@[simp] lemma IsUFormula.imp {p q : V} :
    IsUFormula L (imp L p q) ↔ IsUFormula L p ∧ IsUFormula L q := by
  simp [Bootstrapping.imp]

@[simp] lemma IsSemiformula.imp {n p q : V} :
    IsSemiformula L n (imp L p q) ↔ IsSemiformula L n p ∧ IsSemiformula L n q := by
  simp [Bootstrapping.imp]

section

instance imp.defined : 𝚺ᴬ₁-Function₂ imp (V := V) L via impGraph L :=
  .mk fun v ↦ by simp [impGraph]; rfl

instance imp.definable : 𝚺ᴬ₁-Function₂ imp (V := V) L := imp.defined.to_definable

instance imp.definable' (Γ m) : Γᴬ_[m + 1]-Function₂ imp (V := V) L := imp.definable.of_sigmaOne

end

end imp

section iff

@[simp] lemma IsUFormula.iff {p q : V} :
    IsUFormula L (iff L p q) ↔ IsUFormula L p ∧ IsUFormula L q := by
  simp only [Bootstrapping.iff, and, imp, and_iff_left_iff_imp, and_imp]
  intros; simp_all

@[simp] lemma IsSemiformula.iff {n p q : V} :
    IsSemiformula L n (iff L p q) ↔ IsSemiformula L n p ∧ IsSemiformula L n q := by
  simp only [Bootstrapping.iff, and, imp, and_iff_left_iff_imp, and_imp]
  intros; simp_all

@[simp] lemma lt_iff_left (p q : V) : p < iff L p q := lt_trans (lt_or_right _ _) (lt_K!_right _ _)

@[simp] lemma lt_iff_right (p q : V) : q < iff L p q := lt_trans (lt_or_right _ _) (lt_K!_left _ _)

section

instance iff.defined : 𝚺ᴬ₁-Function₂ iff (V := V) L via iffGraph L :=
  .mk fun v ↦ by simp [iffGraph]; rfl

instance iff.definable : 𝚺ᴬ₁-Function₂ iff (V := V) L := iff.defined.to_definable

instance iff_definable' (Γ m) : Γᴬ_[m + 1]-Function₂ iff (V := V) L := iff.definable.of_sigmaOne

end

end iff

/-! ### Shift function -/

section shift

namespace Shift

variable (L)

noncomputable def blueprint : UformulaRec1.Blueprint where
  rel := .mkSigma (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((termShiftVecGraph L) ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 5) :> (![]))))) (qqRelDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))))))))
  nrel := .mkSigma (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((termShiftVecGraph L) ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 5) :> (![]))))) (qqNRelDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))))))))
  verum := .mkSigma (qqVerumDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> (![])))
  falsum := .mkSigma (qqFalsumDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> (![])))
  and := .mkSigma (qqAndDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 5) :> (![])))))
  or := .mkSigma (qqOrDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 5) :> (![])))))
  all := .mkSigma (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (nthDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.numeral 0) :> (![]))))) (qqAllDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))))))
  exs := .mkSigma (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (nthDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.numeral 0) :> (![]))))) (qqExsDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))))))

noncomputable def construction : UformulaRec1.Construction V (blueprint L) where
  rel {_} := fun k R v ↦ ^rel k R (termShiftVec L k v)
  nrel {_} := fun k R v ↦ ^nrel k R (termShiftVec L k v)
  verum {_} := ^⊤
  falsum {_} := ^⊥
  and {_} := fun _ _ y₁ y₂ ↦ y₁ ^⋏ y₂
  or {_} := fun _ _ y₁ y₂ ↦ y₁ ^⋎ y₂
  all {_} := fun _ ys ↦ ^∀ ys.[0]
  exs {_} := fun _ ys ↦ ^∃ ys.[0]
  rel_defined := .mk fun v ↦ by simp [blueprint]
  nrel_defined := .mk fun v ↦ by simp [blueprint]
  verum_defined := .mk fun v ↦ by simp [blueprint]
  falsum_defined := .mk fun v ↦ by simp [blueprint]
  and_defined := .mk fun v ↦ by simp [blueprint]
  or_defined := .mk fun v ↦ by simp [blueprint]
  all_defined := .mk fun v ↦ by simp [blueprint]
  exs_defined := .mk fun v ↦ by simp [blueprint]

end Shift

open Shift

variable (L)

noncomputable def shift (p : V) : V := (construction L).result L 0 p

noncomputable def shiftGraph : 𝚺ᴬ₁.Semisentence 2 :=
  blueprint L |>.result L |>.rew (Rew.subst ![#0, (FFL.FirstOrder.Semiterm.numeral 0), #1])

variable {L}

section

instance shift.defined : 𝚺ᴬ₁-Function₁[V] shift L via shiftGraph L := .mk fun v ↦ by
  simpa [shiftGraph, Matrix.comp_vecCons', Matrix.constant_eq_singleton]
      using! (construction L).result_defined.defined ![v 0, 0, v 1]

instance shift.definable : 𝚺ᴬ₁-Function₁[V] shift L := shift.defined.to_definable

instance shift.definable' (Γ m) : Γᴬ_[m + 1]-Function₁[V] shift L := shift.definable.of_sigmaOne

end

@[simp] lemma shift_rel {k R v : V} (hR : L.IsRel k R) (hv : IsUTermVec L k v) :
    shift L (^relk R v) = ^relk R (termShiftVec L k v) := by simp [shift, hR, hv, construction]

@[simp] lemma shift_nrel {k R v : V} (hR : L.IsRel k R) (hv : IsUTermVec L k v) :
    shift L (^nrelk R v) = ^nrelk R (termShiftVec L k v) := by simp [shift, hR, hv, construction]

@[simp] lemma shift_verum : shift L (^⊤ : V) = ^⊤ := by simp [shift, construction]

@[simp] lemma shift_falsum : shift L (^⊥ : V) = ^⊥ := by simp [shift, construction]

@[simp] lemma shift_and {p q : V} (hp : IsUFormula L p) (hq : IsUFormula L q) :
    shift L (p ^⋏ q) = shift L p ^⋏ shift L q := by simp [shift, hp, hq, construction]

@[simp] lemma shift_or {p q : V} (hp : IsUFormula L p) (hq : IsUFormula L q) :
    shift L (p ^⋎ q) = shift L p ^⋎ shift L q := by simp [shift, hp, hq, construction]

@[simp] lemma shift_all {p : V} (hp : IsUFormula L p) :
    shift L (^∀ p) = ^∀ (shift L p) := by simp [shift, hp, construction]

@[simp] lemma shift_exs {p : V} (hp : IsUFormula L p) :
    shift L (^∃ p) = ^∃ (shift L p) := by simp [shift, hp, construction]

lemma shift_not_uformula {x : V} (h : ¬IsUFormula L x) :
    shift L x = 0 := (construction L).result_prop_not _ h

lemma IsUFormula.shift {p : V} : IsUFormula L p → IsUFormula L (shift L p) := by
  apply IsUFormula.ISigma1.sigma1_succ_induction
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  · intro k r v hr hv; simp [hr, hv]
  · intro k r v hr hv; simp [hr, hv]
  · simp
  · simp
  · intro p q hp hq ihp ihq; simp [hp, hq, ihp, ihq]
  · intro p q hp hq ihp ihq; simp [hp, hq, ihp, ihq]
  · intro p hp ihp; simp [hp, ihp]
  · intro p hp ihp; simp [hp, ihp]

lemma IsUFormula.bv_shift {p : V} : IsUFormula L p → bv L (Bootstrapping.shift L p) = bv L p := by
  apply IsUFormula.ISigma1.sigma1_succ_induction
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  · intro k r v hr hv; simp [hr, hv]
  · intro k r v hr hv; simp [hr, hv]
  · simp
  · simp
  · intro p q hp hq ihp ihq; simp [hp, hq, ihp, ihq, hp.shift, hq.shift]
  · intro p q hp hq ihp ihq; simp [hp, hq, ihp, ihq, hp.shift, hq.shift]
  · intro p hp ihp; simp [hp, ihp, hp.shift]
  · intro p hp ihp; simp [hp, ihp, hp.shift]

lemma IsSemiformula.shift {p : V} : IsSemiformula L n p → IsSemiformula L n (shift L p) := by
  apply IsSemiformula.sigma1_structural_induction
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  · intro n k r v hr hv; simp [hr, hv.isUTerm]
  · intro n k r v hr hv; simp [hr, hv.isUTerm]
  · simp
  · simp
  · intro n p q hp hq ihp ihq; simp [hp.isUFormula, hq.isUFormula, ihp, ihq]
  · intro n p q hp hq ihp ihq; simp [hp.isUFormula, hq.isUFormula, ihp, ihq]
  · intro n p hp ihp; simp [hp.isUFormula, ihp]
  · intro n p hp ihp; simp [hp.isUFormula, ihp]

@[simp] lemma IsUFormula.shift_iff {p : V} :
    IsUFormula L (Bootstrapping.shift L p) ↔ IsUFormula L p := by
  constructor
  · intro h; by_contra hp
    have Hp : IsUFormula L p := by by_contra hp; simp [shift_not_uformula hp] at h
    contradiction
  · exact IsUFormula.shift

@[simp] lemma IsSemiformula.shift_iff {p : V} :
    IsSemiformula L n (Bootstrapping.shift L p) ↔ IsSemiformula L n p :=
  ⟨fun h ↦ by
    have : IsUFormula L p := by by_contra hp; simp [shift_not_uformula hp] at h
    exact ⟨this, by simpa [this.bv_shift] using h.bv_le⟩,
    IsSemiformula.shift⟩

lemma shift_neg {p : V} (hp : IsSemiformula L n p) : shift L (neg L p) = neg L (shift L p) := by
  apply IsSemiformula.sigma1_structural_induction ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hp
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  · intro n k R v hR hv; simp [hR, hv.isUTerm, hv.termShiftVec.isUTerm]
  · intro n k R v hR hv; simp [hR, hv.isUTerm, hv.termShiftVec.isUTerm]
  · simp
  · simp
  · intro n p q hp hq ihp ihq
    simp [hp.isUFormula, hq.isUFormula, hp.shift.isUFormula, hq.shift.isUFormula, ihp, ihq]
  · intro n p q hp hq ihp ihq
    simp [hp.isUFormula, hq.isUFormula, hp.shift.isUFormula, hq.shift.isUFormula, ihp, ihq]
  · intro n p hp ih; simp [hp.isUFormula, hp.shift.isUFormula, ih]
  · intro n p hp ih; simp [hp.isUFormula, hp.shift.isUFormula, ih]

end shift

/-! ### Substitution function -/

section subst

namespace Substs

variable (L)

noncomputable def blueprint : UformulaRec1.Blueprint where
  rel    := .mkSigma (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((termSubstVecGraph L) ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 5) :> (![])))))) (qqRelDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))))))))
  nrel   := .mkSigma (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((termSubstVecGraph L) ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 5) :> (![])))))) (qqNRelDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))))))))
  verum  := .mkSigma (qqVerumDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> (![])))
  falsum := .mkSigma (qqFalsumDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> (![])))
  and    := .mkSigma (qqAndDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 5) :> (![])))))
  or     := .mkSigma (qqOrDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 5) :> (![])))))
  all    := .mkSigma (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (nthDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.numeral 0) :> (![]))))) (qqAllDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))))))
  exs     := .mkSigma (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (nthDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.numeral 0) :> (![]))))) (qqExsDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))))))
  allChanges := .mkSigma ((qVecGraph L) ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![]))))
  exsChanges  := .mkSigma ((qVecGraph L) ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![]))))

noncomputable def construction : UformulaRec1.Construction V (blueprint L) where
  rel (param)  := fun k R v ↦ ^rel k R (termSubstVec L k param v)
  nrel (param) := fun k R v ↦ ^nrel k R (termSubstVec L k param v)
  verum _      := ^⊤
  falsum _     := ^⊥
  and _        := fun _ _ y₁ y₂ ↦ y₁ ^⋏ y₂
  or _         := fun _ _ y₁ y₂ ↦ y₁ ^⋎ y₂
  all _        := fun _ ys ↦ ^∀ ys.[0]
  exs _         := fun _ ys ↦ ^∃ ys.[0]
  allChanges (param) _ := qVec L param
  exsChanges (param) _ := qVec L param
  rel_defined := .mk fun v ↦ by simp [blueprint]
  nrel_defined := .mk fun v ↦ by simp [blueprint]
  verum_defined := .mk fun v ↦ by simp [blueprint]
  falsum_defined := .mk fun v ↦ by simp [blueprint]
  and_defined := .mk fun v ↦ by simp [blueprint]
  or_defined := .mk fun v ↦ by simp [blueprint]
  all_defined := .mk fun v ↦ by simp [blueprint]
  exs_defined := .mk fun v ↦ by simp [blueprint]
  -- Letting `simp` apply `Semiformula.eval_substs` here overflows memory on Lean v4.33.1.
  allChanges_defined := .mk fun v ↦ by
    simp only [blueprint, Bounding.HierarchySymbol.Semiformula.val_mkSigma]
    rw [Semiformula.eval_substs]
    simp [qVec.defined.df]
  exChanges_defined := .mk fun v ↦ by
    simp only [blueprint, Bounding.HierarchySymbol.Semiformula.val_mkSigma]
    rw [Semiformula.eval_substs]
    simp [qVec.defined.df]

end Substs

open Substs

variable (L)

noncomputable def subst (w p : V) : V := (construction L).result L w p

noncomputable def substsGraph : 𝚺ᴬ₁.Semisentence 3 := (blueprint L).result L

variable {L}

section

instance subst.defined : 𝚺ᴬ₁-Function₂[V] subst L via substsGraph L :=
  (construction L).result_defined

instance subst.definable : 𝚺ᴬ₁-Function₂[V] subst L := subst.defined.to_definable

instance subst.definable' (Γ m) : Γᴬ_[m + 1]-Function₂[V] subst L := subst.definable.of_sigmaOne

attribute [irreducible] substsGraph

end

variable {m w : V}

@[simp] lemma substs_rel {k R v : V} (hR : L.IsRel k R) (hv : IsUTermVec L k v) :
    subst L w (^relk R v) = ^rel k R (termSubstVec L k w v) := by simp [subst, hR, hv, construction]

@[simp] lemma substs_nrel {k R v : V} (hR : L.IsRel k R) (hv : IsUTermVec L k v) :
    subst L w (^nrelk R v) = ^nrel k R (termSubstVec L k w v) := by
  simp [subst, hR, hv, construction]

@[simp] lemma substs_verum (w : V) : subst L w ^⊤ = ^⊤ := by simp [subst, construction]

@[simp] lemma substs_falsum (w : V) : subst L w ^⊥ = ^⊥ := by simp [subst, construction]

@[simp] lemma substs_and {p q : V} (hp : IsUFormula L p) (hq : IsUFormula L q) :
    subst L w (p ^⋏ q) = subst L w p ^⋏ subst L w q := by simp [subst, hp, hq, construction]

@[simp] lemma substs_or {p q : V} (hp : IsUFormula L p) (hq : IsUFormula L q) :
    subst L w (p ^⋎ q) = subst L w p ^⋎ subst L w q := by simp [subst, hp, hq, construction]

@[simp] lemma substs_all {p} (hp : IsUFormula L p) :
    subst L w (^∀ p) = ^∀ (subst L (qVec L w) p) := by simp [subst, hp, construction]

@[simp] lemma substs_ex {p} (hp : IsUFormula L p) :
    subst L w (^∃ p) = ^∃ (subst L (qVec L w) p) := by simp [subst, hp, construction]

lemma isUFormula_subst_ISigma1.sigma1_succ_induction {P : V → V → V → Prop} (hP : 𝚺ᴬ₁-Relation₃ P)
    (hRel : ∀ w k R v, L.IsRel k R → IsUTermVec L k v →
        P w (^rel k R v) (^rel k R (termSubstVec L k w v)))
    (hNRel : ∀ w k R v, L.IsRel k R → IsUTermVec L k v →
        P w (^nrel k R v) (^nrel k R (termSubstVec L k w v)))
    (hverum : ∀ w, P w ^⊤ ^⊤)
    (hfalsum : ∀ w, P w ^⊥ ^⊥)
    (hand : ∀ w p q, IsUFormula L p → IsUFormula L q →
      P w p (subst L w p) → P w q (subst L w q) → P w (p ^⋏ q) (subst L w p ^⋏ subst L w q))
    (hor : ∀ w p q, IsUFormula L p → IsUFormula L q →
      P w p (subst L w p) → P w q (subst L w q) → P w (p ^⋎ q) (subst L w p ^⋎ subst L w q))
    (hall : ∀ w p, IsUFormula L p → P (qVec L w) p (subst L (qVec L w) p) →
        P w (^∀ p) (^∀ (subst L (qVec L w) p)))
    (hexs : ∀ w p, IsUFormula L p → P (qVec L w) p (subst L (qVec L w) p) →
        P w (^∃ p) (^∃ (subst L (qVec L w) p))) :
    ∀ {w p}, IsUFormula L p → P w p (subst L w p) := by
  suffices ∀ param p, IsUFormula L p → P param p ((construction L).result L param p) by
    intro w p hp; simpa using! this w p hp
  apply (construction L).uformula_result_induction (P := fun param p y ↦ P param p y)
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  · intro param k R v hkR hv; simpa using! hRel param k R v hkR hv
  · intro param k R v hkR hv; simpa using! hNRel param k R v hkR hv
  · intro param; simpa using! hverum param
  · intro param; simpa using! hfalsum param
  · intro param p q hp hq ihp ihq
    simpa [subst] using!
      hand param p q hp hq (by simpa [subst] using ihp) (by simpa [subst] using ihq)
  · intro param p q hp hq ihp ihq
    simpa [subst] using!
      hor param p q hp hq (by simpa [subst] using ihp) (by simpa [subst] using ihq)
  · intro param p hp ihp
    simpa [hp, construction] using! hall param p hp (by simpa [construction] using! ihp)
  · intro param p hp ihp
    simpa [hp, construction] using! hexs param p hp (by simpa [construction] using! ihp)

lemma semiformula_subst_induction {P : V → V → V → V → Prop} (hP : 𝚺ᴬ₁-Relation₄ P)
    (hRel : ∀ n w k R v, L.IsRel k R → IsSemitermVec L k n v →
        P n w (^rel k R v) (^rel k R (termSubstVec L k w v)))
    (hNRel : ∀ n w k R v, L.IsRel k R → IsSemitermVec L k n v →
        P n w (^nrel k R v) (^nrel k R (termSubstVec L k w v)))
    (hverum : ∀ n w, P n w ^⊤ ^⊤)
    (hfalsum : ∀ n w, P n w ^⊥ ^⊥)
    (hand : ∀ n w p q, IsSemiformula L n p → IsSemiformula L n q →
      P n w p (subst L w p) → P n w q (subst L w q) → P n w (p ^⋏ q) (subst L w p ^⋏ subst L w q))
    (hor : ∀ n w p q, IsSemiformula L n p → IsSemiformula L n q →
      P n w p (subst L w p) → P n w q (subst L w q) → P n w (p ^⋎ q) (subst L w p ^⋎ subst L w q))
    (hall : ∀ n w p, IsSemiformula L (n + 1) p →
      P (n + 1) (qVec L w) p (subst L (qVec L w) p) → P n w (^∀ p) (^∀ (subst L (qVec L w) p)))
    (hexs : ∀ n w p, IsSemiformula L (n + 1) p →
      P (n + 1) (qVec L w) p (subst L (qVec L w) p) → P n w (^∃ p) (^∃ (subst L (qVec L w) p))) :
    ∀ {n p w}, IsSemiformula L n p → P n w p (subst L w p) := by
  suffices ∀ param n p, IsSemiformula L n p → P n param p ((construction L).result L param p) by
    intro n p w hp; simpa using! this w n p hp
  apply (construction L).semiformula_result_induction (P := fun param n p y ↦ P n param p y)
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  · intro n param k R v hkR hv; simpa using! hRel n param k R v hkR hv
  · intro n param k R v hkR hv; simpa using! hNRel n param k R v hkR hv
  · intro n param; simpa using! hverum n param
  · intro n param; simpa using! hfalsum n param
  · intro n param p q hp hq ihp ihq
    simpa [subst] using!
      hand n param p q hp hq (by simpa [subst] using ihp) (by simpa [subst] using ihq)
  · intro n param p q hp hq ihp ihq
    simpa [subst] using!
      hor n param p q hp hq (by simpa [subst] using ihp) (by simpa [subst] using ihq)
  · intro n param p hp ihp
    simpa [hp.isUFormula, construction] using!
      hall n param p hp (by simpa [construction] using! ihp)
  · intro n param p hp ihp
    simpa [hp.isUFormula, construction] using!
      hexs n param p hp (by simpa [construction] using! ihp)

@[simp] lemma IsSemiformula.subst {n p m w : V} :
    IsSemiformula L n p → IsSemitermVec L n m w → IsSemiformula L m (subst L w p) := by
  let fw : V → V → V → V → V := fun _ w _ _ ↦ Max.max w (qVec L w)
  have hfw : 𝚺ᴬ₁-Function₄ fw := by aesop (config := { terminal := true }) (rule_sets := [Definability])
  let fn : V → V → V → V → V := fun _ _ n _ ↦ n + 1
  have hfn : 𝚺ᴬ₁-Function₄ fn := by aesop (config := { terminal := true }) (rule_sets := [Definability])
  let fm : V → V → V → V → V := fun _ _ _ m ↦ m + 1
  have hfm : 𝚺ᴬ₁-Function₄ fm := by aesop (config := { terminal := true }) (rule_sets := [Definability])
  apply bounded_all_sigma1_order_induction₃ hfw hfn hfm ?_ ?_ p w n m
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  intro p w n m ih hp hw
  rcases IsSemiformula.case_iff.mp hp with
    (⟨k, R, v, hR, hv, rfl⟩ | ⟨k, R, v, hR, hv, rfl⟩ | rfl | rfl | ⟨p₁, p₂, h₁, h₂, rfl⟩ |
        ⟨p₁, p₂, h₁, h₂, rfl⟩ | ⟨p₁, h₁, rfl⟩ | ⟨p₁, h₁, rfl⟩)
  · simp [hR, hv.isUTerm, hw.termSubstVec hv]
  · simp [hR, hv.isUTerm, hw.termSubstVec hv]
  · simp
  · simp
  · have ih₁ : IsSemiformula L m (Bootstrapping.subst L w p₁) :=
      ih p₁ (by simp) w (by simp [fw]) n (by simp [fn]) m (by simp [fm]) h₁ hw
    have ih₂ : IsSemiformula L m (Bootstrapping.subst L w p₂) :=
      ih p₂ (by simp) w (by simp [fw]) n (by simp [fn]) m (by simp [fm]) h₂ hw
    simp [h₁.isUFormula, h₂.isUFormula, ih₁, ih₂]
  · have ih₁ : IsSemiformula L m (Bootstrapping.subst L w p₁) :=
      ih p₁ (by simp) w (by simp [fw]) n (by simp [fn]) m (by simp [fm]) h₁ hw
    have ih₂ : IsSemiformula L m (Bootstrapping.subst L w p₂) :=
      ih p₂ (by simp) w (by simp [fw]) n (by simp [fn]) m (by simp [fm]) h₂ hw
    simp [h₁.isUFormula, h₂.isUFormula, ih₁, ih₂]
  · simpa [h₁.isUFormula] using ih p₁ (by simp) (qVec L w) (by simp [fw]) (n + 1) (by simp [fn])
      (m + 1) (by simp [fm]) h₁ hw.qVec
  · simpa [h₁.isUFormula] using ih p₁ (by simp) (qVec L w) (by simp [fw]) (n + 1) (by simp [fn])
      (m + 1) (by simp [fm]) h₁ hw.qVec

lemma substs_not_uformula {w x : V} (h : ¬IsUFormula L x) :
    subst L w x = 0 := (construction L).result_prop_not _ h

lemma substs_neg {p} (hp : IsSemiformula L n p) :
    IsSemitermVec L n m w → subst L w (neg L p) = neg L (subst L w p) := by
  revert m w
  apply IsSemiformula.pi1_structural_induction ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hp
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  · intros n k R v hR hv m w hw
    rw [neg_rel hR hv.isUTerm, substs_nrel hR hv.isUTerm, substs_rel hR hv.isUTerm,
        neg_rel hR (hw.termSubstVec hv).isUTerm]
  · intros n k R v hR hv m w hw
    rw [neg_nrel hR hv.isUTerm, substs_rel hR hv.isUTerm, substs_nrel hR hv.isUTerm,
        neg_nrel hR (hw.termSubstVec hv).isUTerm]
  · intros; simp [*]
  · intros; simp [*]
  · intro n p q hp hq ihp ihq m w hw
    rw [neg_and hp.isUFormula hq.isUFormula,
      substs_or hp.neg.isUFormula hq.neg.isUFormula,
      substs_and hp.isUFormula hq.isUFormula,
      neg_and (hp.subst hw).isUFormula (hq.subst hw).isUFormula,
      ihp hw, ihq hw]
  · intro n p q hp hq ihp ihq m w hw
    rw [neg_or hp.isUFormula hq.isUFormula,
      substs_and hp.neg.isUFormula hq.neg.isUFormula,
      substs_or hp.isUFormula hq.isUFormula,
      neg_or (hp.subst hw).isUFormula (hq.subst hw).isUFormula,
      ihp hw, ihq hw]
  · intro n p hp ih m w hw
    rw [neg_all hp.isUFormula, substs_ex hp.neg.isUFormula,
      substs_all hp.isUFormula, neg_all (hp.subst hw.qVec).isUFormula, ih hw.qVec]
  · intro n p hp ih m w hw
    rw [neg_ex hp.isUFormula, substs_all hp.neg.isUFormula,
      substs_ex hp.isUFormula, neg_ex (hp.subst hw.qVec).isUFormula, ih hw.qVec]

lemma shift_substs {p} (hp : IsSemiformula L n p) :
    IsSemitermVec L n m w → shift L (subst L w p) = subst L (termShiftVec L n w) (shift L p) := by
  revert m w
  apply IsSemiformula.pi1_structural_induction ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hp
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  · intro n k R v hR hv m w hw
    rw [substs_rel hR hv.isUTerm,
      shift_rel hR (hw.termSubstVec hv).isUTerm,
      shift_rel hR hv.isUTerm,
      substs_rel hR hv.termShiftVec.isUTerm]
    simp only [qqRel_inj, true_and]
    apply nth_ext' k
      (by rw [len_termShiftVec (hw.termSubstVec hv).isUTerm])
      (by rw [len_termSubstVec hv.termShiftVec.isUTerm])
    intro i hi
    rw [nth_termShiftVec (hw.termSubstVec hv).isUTerm hi,
      nth_termSubstVec hv.isUTerm hi,
      nth_termSubstVec hv.termShiftVec.isUTerm hi,
      nth_termShiftVec hv.isUTerm hi,
      termShift_termSubsts (hv.nth hi) hw]
  · intro n k R v hR hv m w hw
    rw [substs_nrel hR hv.isUTerm,
      shift_nrel hR (hw.termSubstVec hv).isUTerm,
      shift_nrel hR hv.isUTerm,
      substs_nrel hR hv.termShiftVec.isUTerm]
    simp only [qqNRel_inj, true_and]
    apply nth_ext' k
      (by rw [len_termShiftVec (hw.termSubstVec hv).isUTerm])
      (by rw [len_termSubstVec hv.termShiftVec.isUTerm])
    intro i hi
    rw [nth_termShiftVec (hw.termSubstVec hv).isUTerm hi,
      nth_termSubstVec hv.isUTerm hi,
      nth_termSubstVec hv.termShiftVec.isUTerm hi,
      nth_termShiftVec hv.isUTerm hi,
      termShift_termSubsts (hv.nth hi) hw]
  · intro n w hw; simp
  · intro n w hw; simp
  · intro n p q hp hq ihp ihq m w hw
    rw [substs_and hp.isUFormula hq.isUFormula,
      shift_and (hp.subst hw).isUFormula (hq.subst hw).isUFormula,
      shift_and hp.isUFormula hq.isUFormula,
      substs_and hp.shift.isUFormula hq.shift.isUFormula,
      ihp hw, ihq hw]
  · intro n p q hp hq ihp ihq m w hw
    rw [substs_or hp.isUFormula hq.isUFormula,
      shift_or (hp.subst hw).isUFormula (hq.subst hw).isUFormula,
      shift_or hp.isUFormula hq.isUFormula,
      substs_or hp.shift.isUFormula hq.shift.isUFormula,
      ihp hw, ihq hw]
  · intro n p hp ih m w hw
    rw [substs_all hp.isUFormula,
      shift_all (hp.subst hw.qVec).isUFormula,
      shift_all hp.isUFormula,
      substs_all hp.shift.isUFormula,
      ih hw.qVec,
      termShift_qVec hw]
  · intro n p hp ih m w hw
    rw [substs_ex hp.isUFormula,
      shift_exs (hp.subst hw.qVec).isUFormula,
      shift_exs hp.isUFormula,
      substs_ex hp.shift.isUFormula,
      ih hw.qVec,
      termShift_qVec hw]

lemma substs_substs {p} (hp : IsSemiformula L l p) :
    IsSemitermVec L n m w → IsSemitermVec L l n v → subst L w (subst L v p) =
        subst L (termSubstVec L l w v) p := by
  revert m w n v
  apply IsSemiformula.pi1_structural_induction ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hp
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  · intro l k R ts hR hts m w n v _ hv
    rw [substs_rel hR hts.isUTerm,
      substs_rel hR (hv.termSubstVec hts).isUTerm,
      substs_rel hR hts.isUTerm]
    simp only [qqRel_inj, true_and]
    apply nth_ext' k (by rw [len_termSubstVec (hv.termSubstVec hts).isUTerm])
        (by rw [len_termSubstVec hts.isUTerm])
    intro i hi
    rw [nth_termSubstVec (hv.termSubstVec hts).isUTerm hi,
      nth_termSubstVec hts.isUTerm hi,
      nth_termSubstVec hts.isUTerm hi,
      termSubst_termSubst hv (hts.nth hi)]
  · intro l k R ts hR hts m w n v _ hv
    rw [substs_nrel hR hts.isUTerm,
      substs_nrel hR (hv.termSubstVec hts).isUTerm,
      substs_nrel hR hts.isUTerm]
    simp only [qqNRel_inj, true_and]
    apply nth_ext' k (by rw [len_termSubstVec (hv.termSubstVec hts).isUTerm])
        (by rw [len_termSubstVec hts.isUTerm])
    intro i hi
    rw [nth_termSubstVec (hv.termSubstVec hts).isUTerm hi,
      nth_termSubstVec hts.isUTerm hi,
      nth_termSubstVec hts.isUTerm hi,
      termSubst_termSubst hv (hts.nth hi)]
  · intros; simp
  · intros; simp
  · intro l p q hp hq ihp ihq m w n v hw hv
    rw [substs_and hp.isUFormula hq.isUFormula,
      substs_and (hp.subst hv).isUFormula (hq.subst hv).isUFormula,
      substs_and hp.isUFormula hq.isUFormula,
      ihp hw hv, ihq hw hv]
  · intro l p q hp hq ihp ihq m w n v hw hv
    rw [substs_or hp.isUFormula hq.isUFormula,
      substs_or (hp.subst hv).isUFormula (hq.subst hv).isUFormula,
      substs_or hp.isUFormula hq.isUFormula,
      ihp hw hv, ihq hw hv]
  · intro l p hp ih m w n v hw hv
    rw [substs_all hp.isUFormula,
      substs_all (hp.subst hv.qVec).isUFormula,
      substs_all hp.isUFormula,
      ih hw.qVec hv.qVec,
      termSubstVec_qVec_qVec hv hw]
  · intro l p hp ih m w n v hw hv
    rw [substs_ex hp.isUFormula,
      substs_ex (hp.subst hv.qVec).isUFormula,
      substs_ex hp.isUFormula,
      ih hw.qVec hv.qVec,
      termSubstVec_qVec_qVec hv hw]

lemma subst_eq_self {n w : V} (hp : IsSemiformula L n p) (hw : IsSemitermVec L n n w)
    (H : ∀ i < n, w.[i] = ^#i) :
    subst L w p = p := by
  revert w
  apply IsSemiformula.pi1_structural_induction ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hp
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  · intro n k R v hR hv w _ H
    simp only [substs_rel, qqRel_inj, true_and, hR, hv.isUTerm]
    apply nth_ext' k (by simp [*, hv.isUTerm]) (by simp [hv.lh])
    intro i hi
    rw [nth_termSubstVec hv.isUTerm hi, termSubst_eq_self (hv.nth hi) H]
  · intro n k R v hR hv w _ H
    simp only [substs_nrel, qqNRel_inj, true_and, hR, hv.isUTerm]
    apply nth_ext' k (by simp [*, hv.isUTerm]) (by simp [hv.lh])
    intro i hi
    rw [nth_termSubstVec hv.isUTerm hi, termSubst_eq_self (hv.nth hi) H]
  · intro n w _ _; simp
  · intro n w _ _; simp
  · intro n p q hp hq ihp ihq w hw H
    simp [*, hp.isUFormula, hq.isUFormula, ihp hw H, ihq hw H]
  · intro n p q hp hq ihp ihq w hw H
    simp [*, hp.isUFormula, hq.isUFormula, ihp hw H, ihq hw H]
  · intro n p hp ih w hw H
    have H : ∀ i < n + 1, (qVec L w).[i] = ^#i := by
      intro i hi
      rcases zero_or_succ i with (rfl | ⟨i, rfl⟩)
      · simp [qVec]
      · have hi : i < n := by simpa using hi
        simp only [qVec, nth_adjoin_succ]
        rw [nth_termBShiftVec (by simpa [hw.lh] using hw.isUTerm) (by simp [hw.lh, hi])]
        simp [H i hi]
    simp [*, hp.isUFormula, ih hw.qVec H]
  · intro n p hp ih w hw H
    have H : ∀ i < n + 1, (qVec L w).[i] = ^#i := by
      intro i hi
      rcases zero_or_succ i with (rfl | ⟨i, rfl⟩)
      · simp [qVec]
      · have hi : i < n := by simpa using hi
        simp only [qVec, nth_adjoin_succ]
        rw [nth_termBShiftVec (by simpa [hw.lh] using hw.isUTerm) (by simp [hw.lh, hi])]
        simp [H i hi]
    simp [*, hp.isUFormula, ih hw.qVec H]

lemma subst_eq_self₁ (hp : IsSemiformula L 1 p) :
    subst L (^#0 ∷ 0) p = p := subst_eq_self hp (by simp) (by simp)

end subst

variable (L)

noncomputable def substs1 (t u : V) : V := subst L (adjoin (t) (0)) u

noncomputable def substs1Graph : 𝚺ᴬ₁.Semisentence 3 :=
  .mkSigma (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (adjoinDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.numeral 0) :> (![]))))) ((substsGraph L) ⇜ ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> (![])))))))

variable {L}

section substs1

section

instance substs1.defined : 𝚺ᴬ₁-Function₂[V] substs1 L via substs1Graph L :=
  .mk fun v ↦ by simp [substs1Graph]; rfl

instance substs1.definable : 𝚺ᴬ₁-Function₂[V] substs1 L := substs1.defined.to_definable

instance substs1.definable' (Γ m) : Γᴬ_[m + 1]-Function₂[V] substs1 L :=
  substs1.definable.of_sigmaOne

end

lemma IsSemiformula.substs1 {n t p : V} (ht : IsSemiterm L n t) (hp : IsSemiformula L 1 p) :
    IsSemiformula L n (substs1 L t p) :=
  IsSemiformula.subst hp (by simp [ht])

end substs1

variable (L)

noncomputable def free (p : V) : V := substs1 L ^&0 (shift L p)

noncomputable def freeGraph : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (qqFvarDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.numeral 0) :> (![])))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((shiftGraph L) ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> (![])))) ((substs1Graph L) ⇜ ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![])))))))))

variable {L}

/-! ### free function -/

section free

section

instance free.defined : 𝚺ᴬ₁-Function₁[V] free L via freeGraph L :=
  .mk fun v ↦ by simp [freeGraph, free]

instance free.definable : 𝚺ᴬ₁-Function₁[V] free L := free.defined.to_definable

instance free.definable' (Γ m) : Γᴬ_[m + 1]-Function₁[V] free L := free.definable.of_sigmaOne

end

@[simp] lemma IsSemiformula.free {p : V} (hp : IsSemiformula L 1 p) : IsFormula L (free L p) :=
  IsSemiformula.substs1 (by simp) hp.shift

end free

section free1

variable (L)

noncomputable def free1 (p : V) : V := subst L (adjoin (^&0) ((adjoin (^#0) (0)))) (shift L p)

variable {L}

@[simp] lemma IsSemiformula.free1 {p : V} (hp : IsSemiformula L 2 p) :
    IsSemiformula L 1 (free1 L p) :=
  IsSemiformula.subst (m := 1) hp.shift
      (SemitermVec.adjoin (SemitermVec.adjoin (IsSemitermVec.empty _) (by simp)) (by simp))

end free1

/-! ### Complexity of formula -/

section complexity

namespace FormulaComplexity

def blueprint : UformulaRec1.Blueprint where
  rel := .mkSigma (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 0), (FFL.FirstOrder.Semiterm.numeral 0)])
  nrel := .mkSigma (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 0), (FFL.FirstOrder.Semiterm.numeral 0)])
  verum := .mkSigma (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 0), (FFL.FirstOrder.Semiterm.numeral 0)])
  falsum := .mkSigma (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 0), (FFL.FirstOrder.Semiterm.numeral 0)])
  and := .mkSigma (max.dfn ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((Semiterm.Operator.Add.add.operator ![(FFL.FirstOrder.Semiterm.bvar 4), (FFL.FirstOrder.Semiterm.numeral 1)]) :> ((Semiterm.Operator.Add.add.operator ![(FFL.FirstOrder.Semiterm.bvar 5), (FFL.FirstOrder.Semiterm.numeral 1)]) :> (![])))))
  or := .mkSigma (max.dfn ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((Semiterm.Operator.Add.add.operator ![(FFL.FirstOrder.Semiterm.bvar 4), (FFL.FirstOrder.Semiterm.numeral 1)]) :> ((Semiterm.Operator.Add.add.operator ![(FFL.FirstOrder.Semiterm.bvar 5), (FFL.FirstOrder.Semiterm.numeral 1)]) :> (![])))))
  all := .mkSigma (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (nthDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.numeral 0) :> (![]))))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 1), (Semiterm.Operator.Add.add.operator ![(FFL.FirstOrder.Semiterm.bvar 0), (FFL.FirstOrder.Semiterm.numeral 1)])])))
  exs := .mkSigma (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (nthDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.numeral 0) :> (![]))))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 1), (Semiterm.Operator.Add.add.operator ![(FFL.FirstOrder.Semiterm.bvar 0), (FFL.FirstOrder.Semiterm.numeral 1)])])))

noncomputable def construction : UformulaRec1.Construction V blueprint where
  rel {_} := fun k R v ↦ 0
  nrel {_} := fun k R v ↦ 0
  verum {_} := 0
  falsum {_} := 0
  and {_} := fun _ _ y₁ y₂ ↦ max y₁ y₂ + 1
  or {_} := fun _ _ y₁ y₂ ↦ max y₁ y₂ + 1
  all {_} := fun _ ys ↦ ys.[0] + 1
  exs {_} := fun _ ys ↦ ys.[0] + 1
  rel_defined := .mk fun v ↦ by simp [blueprint]
  nrel_defined := .mk fun v ↦ by simp [blueprint]
  verum_defined := .mk fun v ↦ by simp [blueprint]
  falsum_defined := .mk fun v ↦ by simp [blueprint]
  and_defined := .mk fun v ↦ by simp [blueprint, max_add_add_right]
  or_defined := .mk fun v ↦ by simp [blueprint, max_add_add_right]
  all_defined := .mk fun v ↦ by simp [blueprint]
  exs_defined := .mk fun v ↦ by simp [blueprint]

end FormulaComplexity

open FormulaComplexity

variable (L)

noncomputable def formulaComplexity (p : V) : V := construction.result L 0 p

noncomputable def formulaComplexityGraph : 𝚺ᴬ₁.Semisentence 2 :=
  (blueprint.result L).rew (Rew.subst ![#0, (FFL.FirstOrder.Semiterm.numeral 0), #1])

variable {L}

section

instance formulaComplexity.defined :
    𝚺ᴬ₁-Function₁[V] formulaComplexity L via formulaComplexityGraph L := .mk fun v ↦ by
  simpa [formulaComplexityGraph, Matrix.comp_vecCons', Matrix.constant_eq_singleton]
      using! construction.result_defined.defined ![v 0, 0, v 1]

instance formulaComplexity.definable : 𝚺ᴬ₁-Function₁[V] formulaComplexity L :=
  formulaComplexity.defined.to_definable

instance formulaComplexity.definable' (Γ m) : Γᴬ_[m + 1]-Function₁[V] formulaComplexity L :=
  .of_sigmaOne formulaComplexity.definable

end

@[simp] lemma formulaComplexity_rel {k R v : V} (hR : L.IsRel k R) (hv : IsUTermVec L k v) :
    formulaComplexity L (^rel k R v) = 0 := by simp [formulaComplexity, hR, hv, construction]

@[simp] lemma formulaComplexity_nrel {k R v : V} (hR : L.IsRel k R) (hv : IsUTermVec L k v) :
    formulaComplexity L (^nrel k R v) = 0 := by simp [formulaComplexity, hR, hv, construction]

@[simp] lemma formulaComplexity_verum :
    formulaComplexity L (^⊤ : V) = 0 := by simp [formulaComplexity, construction]

@[simp] lemma formulaComplexity_falsum :
    formulaComplexity L (^⊥ : V) = 0 := by simp [formulaComplexity, construction]

@[simp] lemma formulaComplexity_and {p q : V} (hp : IsUFormula L p) (hq : IsUFormula L q) :
    formulaComplexity L (p ^⋏ q) = max (formulaComplexity L p) (formulaComplexity L q) + 1 := by
  simp [formulaComplexity, hp, hq, construction]

@[simp] lemma formulaComplexity_or {p q : V} (hp : IsUFormula L p) (hq : IsUFormula L q) :
    formulaComplexity L (p ^⋎ q) = max (formulaComplexity L p) (formulaComplexity L q) + 1 := by
  simp [formulaComplexity, hp, hq, construction]

@[simp] lemma formulaComplexity_all {p : V} (hp : IsUFormula L p) :
    formulaComplexity L (^∀ p) = formulaComplexity L p + 1 := by
  simp [formulaComplexity, hp, construction]

@[simp] lemma formulaComplexity_ex {p : V} (hp : IsUFormula L p) :
    formulaComplexity L (^∃ p) = formulaComplexity L p + 1 := by
  simp [formulaComplexity, hp, construction]

lemma formulaComplexity_not_uformula {x : V} (h : ¬IsUFormula L x) :
    formulaComplexity L x = 0 := construction.result_prop_not _ h

@[simp] lemma formulaComplexity_neg {p : V} :
    IsUFormula L p → formulaComplexity L (neg L p) = formulaComplexity L p := by
  apply IsUFormula.ISigma1.sigma1_succ_induction
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  · intro k r v hr hv; simp [hr, hv]
  · intro k r v hr hv; simp [hr, hv]
  · simp
  · simp
  · intro p q hp hq ihp ihq; simp [hp, hq, ihp, ihq]
  · intro p q hp hq ihp ihq; simp [hp, hq, ihp, ihq]
  · intro p hp ihp; simp [hp, ihp]
  · intro p hp ihp; simp [hp, ihp]

@[simp] lemma formulaComplexity_shift {p : V} :
    IsUFormula L p → formulaComplexity L (shift L p) = formulaComplexity L p := by
  apply IsUFormula.ISigma1.sigma1_succ_induction
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  · intro k r v hr hv; simp [hr, hv]
  · intro k r v hr hv; simp [hr, hv]
  · simp
  · simp
  · intro p q hp hq ihp ihq
    simp [hp, hq, ihp, ihq]
  · intro p q hp hq ihp ihq; simp [hp, hq, ihp, ihq]
  · intro p hp ihp; simp [hp, ihp]
  · intro p hp ihp; simp [hp, ihp]

lemma fomulaComplexity_substs {n p : V} (hp : IsSemiformula L n p) {m w : V} :
    IsSemitermVec L n m w → formulaComplexity L (subst L w p) = formulaComplexity L p := by
  revert m w
  apply IsSemiformula.pi1_structural_induction ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hp
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  · intro n k R v hR hv m w hw
    rw [formulaComplexity_rel hR hv.isUTerm, substs_rel hR hv.isUTerm,
        formulaComplexity_rel hR (hw.termSubstVec hv).isUTerm]
  · intro n k R v hR hv m w hw
    rw [formulaComplexity_nrel hR hv.isUTerm, substs_nrel hR hv.isUTerm,
        formulaComplexity_nrel hR (hw.termSubstVec hv).isUTerm]
  · intro n m w hw
    rw [substs_verum]
  · intro n m w hw
    rw [substs_falsum]
  · intro n p q hp hq ihp ihq m w hw
    rw [substs_and hp.isUFormula hq.isUFormula,
      formulaComplexity_and (hp.subst hw).isUFormula (hq.subst hw).isUFormula,
      ihp hw, ihq hw,
      formulaComplexity_and hp.isUFormula hq.isUFormula]
  · intro n p q hp hq ihp ihq m w hw
    rw [substs_or hp.isUFormula hq.isUFormula,
      formulaComplexity_or (hp.subst hw).isUFormula (hq.subst hw).isUFormula,
      ihp hw, ihq hw,
      formulaComplexity_or hp.isUFormula hq.isUFormula]
  · intro n p hp ihp m w hw
    rw [substs_all hp.isUFormula,
     formulaComplexity_all (hp.subst hw.qVec).isUFormula,
     ihp (hw.qVec),
     formulaComplexity_all hp.isUFormula]
  · intro n p hp ihp m w hw
    rw [substs_ex hp.isUFormula,
     formulaComplexity_ex (hp.subst hw.qVec).isUFormula,
     ihp (hw.qVec),
     formulaComplexity_ex hp.isUFormula]

lemma fomulaComplexity_substs1 {p : V} (hp : IsSemiformula L 1 p) {m t : V}
    (ht : IsSemiterm L m t) :
    formulaComplexity L (substs1 L t p) = formulaComplexity L p := by
  unfold substs1
  rw [fomulaComplexity_substs hp (IsSemitermVec.singleton.mpr ht)]


lemma fomulaComplexity_free {p : V} (hp : IsSemiformula L 1 p) :
    formulaComplexity L (free L p) = formulaComplexity L p := by
  unfold free
  have : IsSemiterm (V := V) L 0 ^&0 := by simp
  rw [fomulaComplexity_substs1 hp.shift this,
    formulaComplexity_shift hp.isUFormula]

lemma fomulaComplexity_free1 {p : V} (hp : IsSemiformula L 2 p) :
    formulaComplexity L (free1 L p) = formulaComplexity L p := by
  unfold free1
  have : IsSemiterm (V := V) L 0 ^&0 := by simp
  rw [fomulaComplexity_substs (m := 1) (V := V) hp.shift]
  · rw [formulaComplexity_shift hp.isUFormula]
  · apply IsSemitermVec.adjoin ?_ (by simp)
    apply IsSemitermVec.adjoin ?_ (by simp)
    exact IsSemitermVec.nil _

end complexity

@[simp] lemma lt_max_succ_left (a b : V) : a < max a b + 1 := lt_succ_iff_le.mpr <| by simp

@[simp] lemma lt_max_succ_right (a b : V) : b < max a b + 1 := lt_succ_iff_le.mpr <| by simp

/-! A structural induction correspondence to `FFL.FirstOrder.Semiformula.formulaRec`.  -/
lemma IsFormula.sigma1_structural_induction {P : V → Prop} (hP : 𝚺ᴬ₁-Predicate P)
    (hrel : ∀ k r v, L.IsRel k r → IsTermVec L k v → P (^rel k r v))
    (hnrel : ∀ k r v, L.IsRel k r → IsTermVec L k v → P (^nrel k r v))
    (hverum : P ^⊤)
    (hfalsum : P ^⊥)
    (hand : ∀ p q, IsFormula L p → IsFormula L q → P p → P q → P (p ^⋏ q))
    (hor : ∀ p q, IsFormula L p → IsFormula L q → P p → P q → P (p ^⋎ q))
    (hall : ∀ p, IsSemiformula L 1 p → P (free L p) → P (^∀ p))
    (hexs : ∀ p, IsSemiformula L 1 p → P (free L p) → P (^∃ p)) {p} :
    IsFormula L p → P p := by
  have hm : 𝚺ᴬ₁-Function₁[V] formulaComplexity L := inferInstance
  let f : V → V := fun p ↦ max p (free L (π₂ (p - 1)))
  have hf : 𝚺ᴬ₁-Function₁ f := by unfold f; aesop (config := { terminal := true }) (rule_sets := [Definability])
  apply measured_bounded_sigma1_order_induction hm hf ?_ ?_ p
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  intro p ih hp
  rcases IsSemiformula.case_iff.mp hp with
    (⟨k, R, v, hR, hv, rfl⟩ | ⟨k, R, v, hR, hv, rfl⟩
      | rfl | rfl
      | ⟨p₁, p₂, h₁, h₂, rfl⟩ | ⟨p₁, p₂, h₁, h₂, rfl⟩
      | ⟨p₁, h₁, rfl⟩ | ⟨p₁, h₁, rfl⟩)
  · exact hrel _ _ _ hR hv
  · exact hnrel _ _ _ hR hv
  · exact hverum
  · exact hfalsum
  · have ih₁ : P p₁ :=
      ih p₁ (by simp only [le_sup_iff, f]; left; exact le_of_lt <| by simp)
          (by simp [h₁.isUFormula, h₂.isUFormula]) h₁
    have ih₂ : P p₂ :=
      ih p₂ (by simp only [le_sup_iff, f]; left; exact le_of_lt <| by simp)
          (by simp [h₁.isUFormula, h₂.isUFormula]) h₂
    exact hand _ _ h₁ h₂ ih₁ ih₂
  · have ih₁ : P p₁ :=
      ih p₁ (by simp only [le_sup_iff, f]; left; exact le_of_lt <| by simp)
          (by simp [h₁.isUFormula, h₂.isUFormula]) h₁
    have ih₂ : P p₂ :=
      ih p₂ (by simp only [le_sup_iff, f]; left; exact le_of_lt <| by simp)
          (by simp [h₁.isUFormula, h₂.isUFormula]) h₂
    exact hor _ _ h₁ h₂ ih₁ ih₂
  · have h₁ : IsSemiformula L 1 p₁ := by simpa using h₁
    have : P (free L p₁) := ih (free L p₁) (by simp only [le_sup_iff, f]; right; simp [qqAll])
      (by simp [fomulaComplexity_free h₁, h₁.isUFormula])
      (h₁.free)
    exact hall _ h₁ this
  · have h₁ : IsSemiformula L 1 p₁ := by simpa using h₁
    have : P (free L p₁) := ih (free L p₁) (by simp only [le_sup_iff, f]; right; simp [qqExs])
      (by simp [fomulaComplexity_free h₁, h₁.isUFormula])
      (h₁.free)
    exact hexs _ h₁ this

lemma IsFormula.sigma1_structural_induction₂ {P : V → Prop} (hP : 𝚺ᴬ₁-Predicate P)
    (hrel : ∀ k r v, L.IsRel k r → IsSemitermVec L k 1 v → P (^rel k r v))
    (hnrel : ∀ k r v, L.IsRel k r → IsSemitermVec L k 1 v → P (^nrel k r v))
    (hverum : P ^⊤)
    (hfalsum : P ^⊥)
    (hand : ∀ p q, IsSemiformula L 1 p → IsSemiformula L 1 q → P p → P q → P (p ^⋏ q))
    (hor : ∀ p q, IsSemiformula L 1 p → IsSemiformula L 1 q → P p → P q → P (p ^⋎ q))
    (hall : ∀ p, IsSemiformula L 2 p → P (free1 L p) → P (^∀ p))
    (hexs : ∀ p, IsSemiformula L 2 p → P (free1 L p) → P (^∃ p)) {p} :
    IsSemiformula L 1 p → P p := by
  have hm : 𝚺ᴬ₁-Function₁[V] formulaComplexity L := inferInstance
  let f : V → V := fun p ↦ max p (free1 L (π₂ (p - 1)))
  have hf : 𝚺ᴬ₁-Function₁ f := by unfold f; aesop (config := { terminal := true }) (rule_sets := [Definability])
  apply measured_bounded_sigma1_order_induction hm hf ?_ ?_ p
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  intro p ih hp
  rcases IsSemiformula.case_iff.mp hp with
    (⟨k, R, v, hR, hv, rfl⟩ | ⟨k, R, v, hR, hv, rfl⟩
      | rfl | rfl
      | ⟨p₁, p₂, h₁, h₂, rfl⟩ | ⟨p₁, p₂, h₁, h₂, rfl⟩
      | ⟨p₁, h₁, rfl⟩ | ⟨p₁, h₁, rfl⟩)
  · exact hrel _ _ _ hR hv
  · exact hnrel _ _ _ hR hv
  · exact hverum
  · exact hfalsum
  · have ih₁ : P p₁ :=
      ih p₁ (by simp only [le_sup_iff, f]; left; exact le_of_lt <| by simp)
          (by simp [h₁.isUFormula, h₂.isUFormula]) h₁
    have ih₂ : P p₂ :=
      ih p₂ (by simp only [le_sup_iff, f]; left; exact le_of_lt <| by simp)
          (by simp [h₁.isUFormula, h₂.isUFormula]) h₂
    exact hand _ _ h₁ h₂ ih₁ ih₂
  · have ih₁ : P p₁ :=
      ih p₁ (by simp only [le_sup_iff, f]; left; exact le_of_lt <| by simp)
          (by simp [h₁.isUFormula, h₂.isUFormula]) h₁
    have ih₂ : P p₂ :=
      ih p₂ (by simp only [le_sup_iff, f]; left; exact le_of_lt <| by simp)
          (by simp [h₁.isUFormula, h₂.isUFormula]) h₂
    exact hor _ _ h₁ h₂ ih₁ ih₂
  · have h₁ : IsSemiformula L 2 p₁ := by simpa [one_add_one_eq_two] using h₁
    have : P (free1 L p₁) := ih (free1 L p₁) (by simp only [le_sup_iff, f]; right; simp [qqAll])
      (by simp [fomulaComplexity_free1 h₁, h₁.isUFormula])
      h₁.free1
    exact hall _ h₁ this
  · have h₁ : IsSemiformula L 2 p₁ := by simpa  [one_add_one_eq_two] using h₁
    have : P (free1 L p₁) := ih (free1 L p₁) (by simp only [le_sup_iff, f]; right; simp [qqExs])
      (by simp [fomulaComplexity_free1 h₁, h₁.isUFormula])
      h₁.free1
    exact hexs _ h₁ this

lemma IsFormula.sigma1_structural_induction₂_ss {P : V → Prop} (hP : 𝚺ᴬ₁-Predicate P)
    (hrel : ∀ k r v, L.IsRel k r → IsSemitermVec L k 1 v → P (^rel k r v))
    (hnrel : ∀ k r v, L.IsRel k r → IsSemitermVec L k 1 v → P (^nrel k r v))
    (hverum : P ^⊤)
    (hfalsum : P ^⊥)
    (hand : ∀ p q, IsSemiformula L 1 p → IsSemiformula L 1 q → P p → P q → P (p ^⋏ q))
    (hor : ∀ p q, IsSemiformula L 1 p → IsSemiformula L 1 q → P p → P q → P (p ^⋎ q))
    (hall : ∀ p, IsSemiformula L 2 p → P (free1 L <| shift L <| shift L <| p) → P (^∀ p))
    (hexs : ∀ p, IsSemiformula L 2 p → P (free1 L <| shift L <| shift L <| p) → P (^∃ p)) {p} :
    IsSemiformula L 1 p → P p := by
  have hm : 𝚺ᴬ₁-Function₁[V] formulaComplexity L := inferInstance
  let f : V → V := fun p ↦ max p (free1 L <| shift L <| shift L <| (π₂ (p - 1)))
  have hf : 𝚺ᴬ₁-Function₁ f := by unfold f; aesop (config := { terminal := true }) (rule_sets := [Definability])
  apply measured_bounded_sigma1_order_induction hm hf ?_ ?_ p
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  intro p ih hp
  rcases IsSemiformula.case_iff.mp hp with
    (⟨k, R, v, hR, hv, rfl⟩ | ⟨k, R, v, hR, hv, rfl⟩
      | rfl | rfl
      | ⟨p₁, p₂, h₁, h₂, rfl⟩ | ⟨p₁, p₂, h₁, h₂, rfl⟩
      | ⟨p₁, h₁, rfl⟩ | ⟨p₁, h₁, rfl⟩)
  · exact hrel _ _ _ hR hv
  · exact hnrel _ _ _ hR hv
  · exact hverum
  · exact hfalsum
  · have ih₁ : P p₁ :=
      ih p₁ (by simp only [le_sup_iff, f]; left; exact le_of_lt <| by simp)
          (by simp [h₁.isUFormula, h₂.isUFormula]) h₁
    have ih₂ : P p₂ :=
      ih p₂ (by simp only [le_sup_iff, f]; left; exact le_of_lt <| by simp)
          (by simp [h₁.isUFormula, h₂.isUFormula]) h₂
    exact hand _ _ h₁ h₂ ih₁ ih₂
  · have ih₁ : P p₁ :=
      ih p₁ (by simp only [le_sup_iff, f]; left; exact le_of_lt <| by simp)
          (by simp [h₁.isUFormula, h₂.isUFormula]) h₁
    have ih₂ : P p₂ :=
      ih p₂ (by simp only [le_sup_iff, f]; left; exact le_of_lt <| by simp)
          (by simp [h₁.isUFormula, h₂.isUFormula]) h₂
    exact hor _ _ h₁ h₂ ih₁ ih₂
  · have h₁ : IsSemiformula L 2 p₁ := by simpa [one_add_one_eq_two] using h₁
    have : P (free1 L <| shift L <| shift L <| p₁) :=
      ih (free1 L <| shift L <| shift L <| p₁) (by simp only [le_sup_iff, f]; right; simp [qqAll])
      (by rw [fomulaComplexity_free1 h₁.shift.shift, formulaComplexity_shift h₁.shift.isUFormula,
          formulaComplexity_shift h₁.isUFormula]; simp [h₁.isUFormula])
      h₁.shift.shift.free1
    exact hall _ h₁ this
  · have h₁ : IsSemiformula L 2 p₁ := by simpa [one_add_one_eq_two] using h₁
    have : P (free1 L <| shift L <| shift L <| p₁) :=
      ih (free1 L <| shift L <| shift L <| p₁) (by simp only [le_sup_iff, f]; right; simp [qqExs])
      (by rw [fomulaComplexity_free1 h₁.shift.shift, formulaComplexity_shift h₁.shift.isUFormula,
          formulaComplexity_shift h₁.isUFormula]; simp [h₁.isUFormula])
      h₁.shift.shift.free1
    exact hexs _ h₁ this

/-
section fvfree

variable (L)

def Language.IsFVFree (n p : V) : Prop := IsSemiformula L n p ∧ shift L p = p

section

def _root_.FFL.FirstOrder.Arithmetic.LDef.isFVFreeDef (pL : LDef) : 𝚺ᴬ₁.Semisentence 2 :=
  .mkSigma (@HWedge.hWedge _ _ _ Wedge.instHWedge ((isSemiformula L).sigma ⇜ ((Semiterm.fvar 0) :> ((Semiterm.fvar 1) :> (![])))) (pshift ⇜ ((LDef) :> ((Semiterm.fvar 1) :> ((Semiterm.fvar 1) :> (![]))))))

lemma isFVFree_defined : 𝚺ᴬ₁-Relation L.IsFVFree via pL.isFVFreeDef := by
  intro v; simp [LDef.isFVFreeDef, Bounding.HierarchySymbol.Semiformula.val_sigma,
    (semiformula_defined L).df.iff, (shift_defined L).df.iff]
  simp [Language.IsFVFree, eq_comm]

end

variable {L}

@[simp] lemma Language.IsFVFree.verum (n : V) : L.IsFVFree n ^⊤[n] := by simp [Language.IsFVFree]

@[simp] lemma Language.IsFVFree.falsum (n : V) : L.IsFVFree n ^⊥[n] := by simp [Language.IsFVFree]

lemma Language.IsFVFree.and {n p q : V} (hp : L.IsFVFree n p) (hq : L.IsFVFree n q) :
    L.IsFVFree n (p ^⋏[n] q) := by simp [Language.IsFVFree, hp.1, hq.1, hp.2, hq.2]

lemma Language.IsFVFree.or {n p q : V} (hp : L.IsFVFree n p) (hq : L.IsFVFree n q) :
    L.IsFVFree n (p ^⋎[n] q) := by simp [Language.IsFVFree, hp.1, hq.1, hp.2, hq.2]

lemma Language.IsFVFree.all {n p : V} (hp : L.IsFVFree (n + 1) p) :
    L.IsFVFree n (^∀¹[n] p) := by simp [Language.IsFVFree, hp.1, hp.2]

lemma Language.IsFVFree.exs {n p : V} (hp : L.IsFVFree (n + 1) p) :
    L.IsFVFree n (^∃¹[n] p) := by simp [Language.IsFVFree, hp.1, hp.2]

@[simp] lemma Language.IsFVFree.neg_iff : L.IsFVFree n (neg L p) ↔ L.IsFVFree n p := by
  constructor
  · intro h
    have hp : Semiformula L n p := IsSemiformula.neg_iff.mp h.1
    have : shift L (neg L p) = neg L p := h.2
    simp [shift_neg hp, neg_inj_iff hp.shift hp] at this
    exact ⟨hp, this⟩
  · intro h; exact ⟨by simp [h.1], by rw [shift_neg h.1, h.2]⟩

end fvfree
-/

namespace Arithmetic

-- `Arithmetic` is intentionally re-opened here even though the ambient namespace
-- already contains it; renaming would break the widely-used public API
-- (`Bootstrapping.Arithmetic.*`). Suppress the new dupNamespace linter for the
-- declarations in this namespace (the option is scoped by `namespace`/`end` and
-- reverts automatically at `end Arithmetic`).
set_option linter.dupNamespace false

noncomputable def qqEQ (x y : V) : V := ^rel 2 (eqIndex : V) (adjoin (x) ((adjoin (y) (0))))

noncomputable def qqNEQ (x y : V) : V := ^nrel 2 (eqIndex : V) (adjoin (x) ((adjoin (y) (0))))

noncomputable def qqLT (x y : V) : V := ^rel 2 (ltIndex : V) (adjoin (x) ((adjoin (y) (0))))

noncomputable def qqNLT (x y : V) : V := ^nrel 2 (ltIndex : V) (adjoin (x) ((adjoin (y) (0))))

notation:75 x:75 " ^= " y:76 => qqEQ x y

notation:75 x:75 " ^≠ " y:76 => qqNEQ x y

notation:78 x:78 " ^< " y:79 => qqLT x y

notation:78 x:78 " ^≮ " y:79 => qqNLT x y

@[simp] lemma lt_qqEQ_left (x y : V) : x < x ^= y := by
  simpa using! nth_lt_qqRel_of_lt (i := 0) (k := 2) (r := (eqIndex : V)) (v := (adjoin (x) ((adjoin (y) (0))))) (by simp)

@[simp] lemma lt_qqEQ_right (x y : V) : y < x ^= y := by
  simpa using! nth_lt_qqRel_of_lt (i := 1) (k := 2) (r := (eqIndex : V)) (v := (adjoin (x) ((adjoin (y) (0))))) (by simp)

@[simp] lemma lt_qqLT_left (x y : V) : x < x ^< y := by
  simpa using! nth_lt_qqRel_of_lt (i := 0) (k := 2) (r := (ltIndex : V)) (v := (adjoin (x) ((adjoin (y) (0))))) (by simp)

@[simp] lemma lt_qqLT_right (x y : V) : y < x ^< y := by
  simpa using! nth_lt_qqRel_of_lt (i := 1) (k := 2) (r := (ltIndex : V)) (v := (adjoin (x) ((adjoin (y) (0))))) (by simp)

@[simp] lemma lt_qqNEQ_left (x y : V) : x < x ^≠ y := by
  simpa using! nth_lt_qqNRel_of_lt (i := 0) (k := 2) (r := (eqIndex : V)) (v := (adjoin (x) ((adjoin (y) (0))))) (by simp)

@[simp] lemma lt_qqNEQ_right (x y : V) : y < x ^≠ y := by
  simpa using! nth_lt_qqNRel_of_lt (i := 1) (k := 2) (r := (eqIndex : V)) (v := (adjoin (x) ((adjoin (y) (0))))) (by simp)

@[simp] lemma lt_qqNLT_left (x y : V) : x < x ^≮ y := by
  simpa using! nth_lt_qqNRel_of_lt (i := 0) (k := 2) (r := (ltIndex : V)) (v := (adjoin (x) ((adjoin (y) (0))))) (by simp)

@[simp] lemma lt_qqNLT_right (x y : V) : y < x ^≮ y := by
  simpa using! nth_lt_qqNRel_of_lt (i := 1) (k := 2) (r := (ltIndex : V)) (v := (adjoin (x) ((adjoin (y) (0))))) (by simp)

def _root_.FFL.FirstOrder.Arithmetic.qqEQDef : 𝚺ᴬ₁.Semisentence 3 :=
  .mkSigma (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (mkVec₂Def ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> (![]))))) (qqRelDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.numeral 2) :> ((FFL.FirstOrder.Semiterm.numeral eqIndex) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))))))))

def _root_.FFL.FirstOrder.Arithmetic.qqNEQDef : 𝚺ᴬ₁.Semisentence 3 :=
  .mkSigma (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (mkVec₂Def ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> (![]))))) (qqNRelDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.numeral 2) :> ((FFL.FirstOrder.Semiterm.numeral eqIndex) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))))))))

def _root_.FFL.FirstOrder.Arithmetic.qqLTDef : 𝚺ᴬ₁.Semisentence 3 :=
  .mkSigma (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (mkVec₂Def ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> (![]))))) (qqRelDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.numeral 2) :> ((FFL.FirstOrder.Semiterm.numeral ltIndex) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))))))))

def _root_.FFL.FirstOrder.Arithmetic.qqNLTDef : 𝚺ᴬ₁.Semisentence 3 :=
  .mkSigma (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (mkVec₂Def ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> (![]))))) (qqNRelDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.numeral 2) :> ((FFL.FirstOrder.Semiterm.numeral ltIndex) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))))))))

instance qqEQ_defined : 𝚺ᴬ₁-Function₂ (qqEQ : V → V → V) via qqEQDef :=
  .mk fun v ↦ by simp [qqEQDef, numeral_eq_natCast, qqEQ]

instance qqNEQ_defined : 𝚺ᴬ₁-Function₂ (qqNEQ : V → V → V) via qqNEQDef :=
  .mk fun v ↦ by simp [qqNEQDef, numeral_eq_natCast, qqNEQ]

instance qqLT_defined : 𝚺ᴬ₁-Function₂ (qqLT : V → V → V) via qqLTDef :=
  .mk fun v ↦ by simp [qqLTDef, numeral_eq_natCast, qqLT]

instance qqNLT_defined : 𝚺ᴬ₁-Function₂ (qqNLT : V → V → V) via qqNLTDef :=
  .mk fun v ↦ by simp [qqNLTDef, numeral_eq_natCast, qqNLT]

instance (Γ m) : Γᴬ_[m + 1]-Function₂ (qqEQ : V → V → V) := .of_sigmaOne qqEQ_defined.to_definable

instance (Γ m) : Γᴬ_[m + 1]-Function₂ (qqNEQ : V → V → V) := .of_sigmaOne qqNEQ_defined.to_definable

instance (Γ m) : Γᴬ_[m + 1]-Function₂ (qqLT : V → V → V) := .of_sigmaOne qqLT_defined.to_definable

instance (Γ m) : Γᴬ_[m + 1]-Function₂ (qqNLT : V → V → V) := .of_sigmaOne qqNLT_defined.to_definable

lemma neg_eq {t u : V} (ht : IsUTerm ℒₒᵣ t) (hu : IsUTerm ℒₒᵣ u) : neg ℒₒᵣ (t ^= u) = t ^≠ u := by
  simp only [qqEQ, qqNEQ]
  rw [neg_rel (L := ℒₒᵣ) (by simp) (by simp [ht, hu])]

lemma neg_neq {t u : V} (ht : IsUTerm ℒₒᵣ t) (hu : IsUTerm ℒₒᵣ u) : neg ℒₒᵣ (t ^≠ u) = t ^= u := by
  simp only [qqNEQ, qqEQ]
  rw [neg_nrel (L := ℒₒᵣ) (by simp) (by simp [ht, hu])]

lemma neg_lt {t u : V} (ht : IsUTerm ℒₒᵣ t) (hu : IsUTerm ℒₒᵣ u) : neg ℒₒᵣ (t ^< u) = t ^≮ u := by
  simp only [qqLT, qqNLT]
  rw [neg_rel (L := ℒₒᵣ) (by simp) (by simp [ht, hu])]

lemma neg_nlt {t u : V} (ht : IsUTerm ℒₒᵣ t) (hu : IsUTerm ℒₒᵣ u) : neg ℒₒᵣ (t ^≮ u) = t ^< u := by
  simp only [qqNLT, qqLT]
  rw [neg_nrel (L := ℒₒᵣ) (by simp) (by simp [ht, hu])]

lemma substs_eq {t u : V} (ht : IsUTerm ℒₒᵣ t) (hu : IsUTerm ℒₒᵣ u) :
    subst ℒₒᵣ w (t ^= u) = (termSubst ℒₒᵣ w t) ^= (termSubst ℒₒᵣ w u) := by
  simp only [qqEQ]
  rw [substs_rel (L := ℒₒᵣ) (by simp) (by simp [ht, hu])]
  simp [termSubstVec_cons₂ ht hu]

end Arithmetic

/-! ### Bounded universal quantifier -/

section qqBall

/-- `qqBall u q = ^∀ ((^#0 ^≮ u) ^⋎ q)`, the code of `∀¹[“#0 < u”] q`. -/
noncomputable def qqBall (u q : V) : V := qqAll (qqOr (Arithmetic.qqNLT (qqBvar 0) u) q)

@[simp] lemma lt_q_qqBall (u q : V) : q < qqBall u q :=
  lt_trans (lt_or_right _ _) (lt_forall _)

@[simp] lemma lt_u_qqBall (u q : V) : u < qqBall u q :=
  lt_trans (Arithmetic.lt_qqNLT_right _ _) (lt_trans (lt_or_left _ _) (lt_forall _))

def _root_.FFL.FirstOrder.Arithmetic.qqBallDef : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (qqBvarDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.numeral 0) :> (![])))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (qqNLTDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> (![]))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (qqOrDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 5) :> (![]))))) (qqAllDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))))))))))

instance qqBall_defined :
    𝚺ᴬ₁-Function₂ (qqBall : V → V → V) via Arithmetic.qqBallDef := .mk fun v ↦ by
  simp [Arithmetic.qqBallDef, qqBall, (Arithmetic.qqNLT_defined (V := V)).df]

instance qqBall_definable (Γ m) : Γᴬ_[m + 1]-Function₂ (qqBall : V → V → V) :=
  .of_sigmaOne qqBall_defined.to_definable

end qqBall

end FFL.FirstOrder.Arithmetic.Bootstrapping
end

section
/-! unit: Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Formula.Iteration (from Vendor/Foundation/FirstOrder/Arithmetic/Bootstrapping/Syntax/Formula/Iteration.lean) -/


section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
set_option autoImplicit true
namespace FFL.FirstOrder.Semiformula

variable {L : Language} {ξ : Type*} {n : ℕ}

def replicate (p : Semiformula L ξ n) : ℕ → Semiformula L ξ n
  |     0 => p
  | k + 1 => p ⋏ p.replicate k

lemma replicate_zero (p : Semiformula L ξ n) : p.replicate 0 = p := by simp [replicate]

lemma replicate_succ (p : Semiformula L ξ n) (k : ℕ) :
    p.replicate (k + 1) = p ⋏ p.replicate k := by simp [replicate]

def weight (k : ℕ) : Semiformula L ξ n := (List.replicate k ⊤).conj

end FFL.FirstOrder.Semiformula

namespace FFL.FirstOrder.Arithmetic.Bootstrapping

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

variable {L : Language} [L.Encodable] [L.LORDefinable]

namespace QQConj

def blueprint : VecRec.Blueprint 0 where
  nil := .mkSigma (qqVerumDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> (![])))
  adjoin := .mkSigma (qqAndDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> (![])))))

noncomputable def construction : VecRec.Construction V blueprint where
  nil _ := ^⊤
  adjoin _ p _ ih := p ^⋏ ih
  nil_defined := .mk fun v ↦ by simp [blueprint]
  adjoin_defined := .mk fun v ↦ by simp [blueprint]

end QQConj

section qqConj

open QQConj

noncomputable def qqConj (ps : V) : V := construction.result ![] ps

def qqConjGraph : 𝚺ᴬ₁.Semisentence 2 := blueprint.resultDef

scoped notation:65 "^⋀ " ps:66 => qqConj ps

@[simp] lemma qqConj_nil : ^⋀ (0 : V) = ^⊤ := by simp [qqConj, construction]

@[simp] lemma qqConj_cons (p ps : V) : ^⋀ (p ∷ ps) = p ^⋏ (^⋀ ps) := by simp [qqConj, construction]

section

instance qqConj.defined : 𝚺ᴬ₁-Function₁[V] qqConj via qqConjGraph := construction.result_defined

instance qqConj.definable : 𝚺ᴬ₁-Function₁ (qqConj : V → V) := qqConj.defined.to_definable

instance qqConj.definable' : Γᴬ_[m + 1]-Function₁ (qqConj : V → V) := .of_sigmaOne qqConj.definable

end

@[simp]
lemma qqConj_semiformula {n ps : V} :
    IsSemiformula L n (^⋀ ps) ↔ (∀ i < len ps, IsSemiformula L n ps.[i]) := by
  induction ps using adjoin_ISigma1.sigma1_succ_induction
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  case nil => simp
  case adjoin p ps ih =>
    simp only [qqConj_cons, IsSemiformula.and, ih, len_adjoin]
    constructor
    · rintro ⟨hp, hps⟩ i hi
      rcases zero_or_succ i with (rfl | ⟨i, rfl⟩)
      · simpa using hp
      · simpa using hps i (by simpa using hi)
    · intro h
      exact ⟨
        by simpa using h 0 (by simp),
        fun i hi ↦ by simpa using h (i + 1) (by simpa using hi)⟩

@[simp] lemma len_le_conj (ps : V) : len ps ≤ ^⋀ ps := by
  induction ps using adjoin_ISigma1.sigma1_succ_induction
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  case nil => simp [qqVerum]
  case adjoin p ps ih =>
    simp only [len_adjoin, qqConj_cons, succ_le_iff_lt]
    exact lt_of_le_of_lt ih (by simp)

end qqConj

namespace QQDisj

def blueprint : VecRec.Blueprint 0 where
  nil := .mkSigma (qqFalsumDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> (![])))
  adjoin := .mkSigma (qqOrDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> (![])))))

noncomputable def construction : VecRec.Construction V blueprint where
  nil _ := ^⊥
  adjoin _ p _ ih := p ^⋎ ih
  nil_defined := .mk fun v ↦ by simp [blueprint]
  adjoin_defined := .mk fun v ↦ by simp [blueprint]

end QQDisj

section qqDisj

open QQDisj

noncomputable def qqDisj (ps : V) : V := construction.result ![] ps

def qqDisjGraph : 𝚺ᴬ₁.Semisentence 2 := blueprint.resultDef

scoped notation:65 "^⋁ " ps:66 => qqDisj ps

@[simp] lemma qqDisj_nil : ^⋁ (0 : V) = ^⊥ := by simp [qqDisj, construction]

@[simp] lemma qqDisj_cons (p ps : V) : ^⋁ (p ∷ ps) = p ^⋎ (^⋁ ps) := by simp [qqDisj, construction]

section

instance qqDisj.defined : 𝚺ᴬ₁-Function₁[V] qqDisj via qqDisjGraph := construction.result_defined

instance qqDisj.definable : 𝚺ᴬ₁-Function₁[V] qqDisj := qqDisj.defined.to_definable

instance qqDisj.definable' : Γᴬ_[m + 1]-Function₁[V] qqDisj := .of_sigmaOne qqDisj.definable

end

@[simp]
lemma qqDisj_semiformula {ps : V} :
    IsSemiformula L n (^⋁ ps) ↔ (∀ i < len ps, IsSemiformula L n ps.[i]) := by
  induction ps using adjoin_ISigma1.sigma1_succ_induction
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  case nil => simp
  case adjoin p ps ih =>
    simp only [qqDisj_cons, IsSemiformula.or, ih, len_adjoin]
    constructor
    · rintro ⟨hp, hps⟩ i hi
      rcases zero_or_succ i with (rfl | ⟨i, rfl⟩)
      · simpa using hp
      · simpa using hps i (by simpa using hi)
    · intro h
      exact ⟨
        by simpa using h 0 (by simp),
        fun i hi ↦ by simpa using h (i + 1) (by simpa using hi)⟩

end qqDisj

namespace Arithmetic

-- `Arithmetic` is intentionally re-opened here even though the ambient namespace
-- already contains it; renaming would break the widely-used public API
-- (`Bootstrapping.Arithmetic.*`). Suppress the new dupNamespace linter for the
-- declarations in this namespace (the option is scoped by `namespace`/`end` and
-- reverts automatically at `end Arithmetic`).
set_option linter.dupNamespace false

/-! ### Disjunction of sequential substution

`disjSeqSubst w p k = subst (k ∷ w) p ^⋎ ⋯ ^⋎ subst (0 ∷ w) p ^⋎ ⊥`

 -/

-- TOFO: remove
section disjSeqSubst

namespace DisjSeqSubst

noncomputable def blueprint : PR.Blueprint 2 where
  zero := .mkSigma (qqFalsumDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> (![])))
  succ := .mkSigma (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (numeralGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> (![])))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (adjoinDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 5) :> (![]))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((substsGraph ℒₒᵣ) ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 7) :> (![]))))) (qqOrDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> (![])))))))))))

noncomputable def construction : PR.Construction V blueprint where
  zero _ := ^⊥
  succ param k ih := (subst ℒₒᵣ (numeral k ∷ param 0) (param 1)) ^⋎ ih
  zero_defined := .mk fun v ↦ by simp [blueprint]
  succ_defined := .mk fun v ↦ by simp [blueprint]

end DisjSeqSubst

open DisjSeqSubst

noncomputable def disjSeqSubst (w p k : V) : V := construction.result ![w, p] k

@[simp] lemma disjSeqSubst_zero (w p : V) : disjSeqSubst w p 0 = ^⊥ := by
  simp [disjSeqSubst, construction]

@[simp] lemma disjSeqSubst_succ (w p k : V) :
    disjSeqSubst w p (k + 1) = subst ℒₒᵣ (numeral k ∷ w) p ^⋎ disjSeqSubst w p k := by
  simp [disjSeqSubst, construction]

noncomputable def disjSeqSubstGraph : 𝚺ᴬ₁.Semisentence 4 :=
  blueprint.resultDef |>.rew (Rew.subst ![#0, #3, #1, #2])

section

instance disjSeqSubst.defined : 𝚺ᴬ₁-Function₃[V] disjSeqSubst via disjSeqSubstGraph :=
  .mk fun v ↦ by
  simp [construction.result_defined_iff, disjSeqSubstGraph, disjSeqSubst]

instance disjSeqSubst.definable : 𝚺ᴬ₁-Function₃[V] disjSeqSubst := disjSeqSubst.defined.to_definable

instance disjSeqSubst.definable' : Γᴬ_[m + 1]-Function₃[V] disjSeqSubst :=
  .of_sigmaOne disjSeqSubst.definable

end

lemma _root_.FFL.FirstOrder.Arithmetic.Bootstrapping.IsSemiformula.disjSeqSubst {n m w p : V}
    (hw : IsSemitermVec ℒₒᵣ n m w) (hp : IsSemiformula ℒₒᵣ (n + 1) p) (k : V) :
    IsSemiformula ℒₒᵣ m (disjSeqSubst w p k) := by
  induction k using ISigma1.sigma1_succ_induction
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  case zero => simp
  case succ k ih =>
    simpa [ih] using hp.subst <| hw.adjoin (numeral_semiterm m k)

lemma substs_conj_disjSeqSubst {n m l v w p : V}
    (hp : IsSemiformula ℒₒᵣ (n + 1) p) (hw : IsSemitermVec ℒₒᵣ n m w)
    (hv : IsSemitermVec ℒₒᵣ m l v) (k : V) :
    subst ℒₒᵣ v (disjSeqSubst w p k) = disjSeqSubst (termSubstVec ℒₒᵣ n v w) p k := by
  induction k using ISigma1.sigma1_succ_induction
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  case zero => simp
  case succ k ih =>
    have hkw : IsSemitermVec ℒₒᵣ (n + 1) m (numeral k ∷ w) := hw.adjoin (numeral_semiterm m k)
    have ha : IsSemiformula ℒₒᵣ m (disjSeqSubst w p k) := hp.disjSeqSubst hw k
    rw [disjSeqSubst_succ,
      substs_or (hp.subst hkw).isUFormula ha.isUFormula,
      substs_substs hp hv hkw,
      termSubstVec_cons (by simp) hw.isUTerm,
      numeral_substs hv]
    simp [ih]

end disjSeqSubst

section substItr

namespace SubstItr

noncomputable def blueprint : PR.Blueprint 2 where
  zero := .mkSigma (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 0), (FFL.FirstOrder.Semiterm.numeral 0)])
  succ := .mkSigma (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (numeralGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> (![])))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (adjoinDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 5) :> (![]))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((substsGraph ℒₒᵣ) ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 7) :> (![]))))) (adjoinDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> (![])))))))))))

noncomputable def construction : PR.Construction V blueprint where
  zero _ := 0
  succ param k ih := (subst ℒₒᵣ (numeral k ∷ param 0) (param 1)) ∷ ih
  zero_defined := .mk fun v ↦ by simp [blueprint]
  succ_defined := .mk fun v ↦ by simp [blueprint]

end SubstItr

open SubstItr

noncomputable def substItr (w p k : V) : V := construction.result ![w, p] k

@[simp] lemma substItr_zero (w p : V) : substItr w p 0 = 0 := by simp [substItr, construction]

@[simp] lemma substItr_succ (w p k : V) :
    substItr w p (k + 1) = subst ℒₒᵣ (numeral k ∷ w) p ∷ substItr w p k := by
  simp [substItr, construction]

section

noncomputable def substItrGraph : 𝚺ᴬ₁.Semisentence 4 :=
  blueprint.resultDef |>.rew (Rew.subst ![#0, #3, #1, #2])

instance substItr.defined : 𝚺ᴬ₁-Function₃[V] substItr via substItrGraph := .mk fun v ↦ by
  simp [construction.result_defined_iff, substItrGraph, substItr]

instance substItr.definable : 𝚺ᴬ₁-Function₃ (substItr : V → V → V → V) :=
  substItr.defined.to_definable

instance substItr.definable' : Γᴬ_[m + 1]-Function₃ (substItr : V → V → V → V) :=
  .of_sigmaOne substItr.definable

end

@[simp] lemma len_substItr (w p k : V) : len (substItr w p k) = k := by
  induction k using ISigma1.sigma1_succ_induction
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  case zero => simp
  case succ k ih => simp [ih]

@[simp] lemma substItr_nth (w p k : V) {i} (hi : i < k) :
    (substItr w p k).[i] = subst ℒₒᵣ (numeral (k - (i + 1)) ∷ w) p := by
  induction k using ISigma1.sigma1_succ_induction generalizing i
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  case zero => simp at hi
  case succ k ih =>
    simp only [substItr_succ]
    rcases zero_or_succ i with (rfl | ⟨i, rfl⟩)
    · simp
    · simp [ih (by simpa using hi)]

lemma _root_.FFL.FirstOrder.Arithmetic.Bootstrapping.IsSemiformula.substItrConj
    {m n w p : V} (hp : IsSemiformula ℒₒᵣ (n + 1) p) (hw : IsSemitermVec ℒₒᵣ n m w) (k : V) :
    IsSemiformula ℒₒᵣ m (^⋀ substItr w p k) := by
  simp only [qqConj_semiformula, len_substItr]
  intro i hi
  simp only [hi, substItr_nth]
  apply hp.subst (by simp [hw])

lemma _root_.FFL.FirstOrder.Arithmetic.Bootstrapping.IsSemiformula.substItrDisj
    {m n w p : V} (hp : IsSemiformula ℒₒᵣ (n + 1) p) (hw : IsSemitermVec ℒₒᵣ n m w) (k : V) :
    IsSemiformula ℒₒᵣ m (^⋁ substItr w p k) := by
  simp only [qqDisj_semiformula, len_substItr]
  intro i hi
  simp only [hi, substItr_nth]
  apply hp.subst (by simp [hw])

lemma neg_conj_substItr {n w p k : V} (hp : IsSemiformula ℒₒᵣ (n + 1) p)
    (hw : IsSemitermVec ℒₒᵣ n m w) :
    neg ℒₒᵣ (^⋀ (substItr w p k)) = ^⋁ (substItr w (neg ℒₒᵣ p) k) := by
  induction k using ISigma1.sigma1_succ_induction
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  case zero => simp
  case succ k ih =>
    simp only [substItr_succ, qqConj_cons, qqDisj_cons]
    rw [neg_and (L := ℒₒᵣ), ←substs_neg hp (m := m), ih]
    · simp [hw]
    · exact IsSemiformula.isUFormula <| hp.subst (by simpa [hw])
    · exact IsSemiformula.isUFormula <| hp.substItrConj hw k

lemma neg_disj_substItr {n w p k : V} (hp : IsSemiformula ℒₒᵣ (n + 1) p)
    (hw : IsSemitermVec ℒₒᵣ n m w) :
    neg ℒₒᵣ (^⋁ (substItr w p k)) = ^⋀ (substItr w (neg ℒₒᵣ p) k) := by
  induction k using ISigma1.sigma1_succ_induction
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  case zero => simp
  case succ k ih =>
    simp only [substItr_succ, qqDisj_cons, qqConj_cons]
    rw [neg_or (L := ℒₒᵣ), ←substs_neg hp (m := m), ih]
    · simp [hw]
    · apply IsSemiformula.isUFormula <| hp.subst (by simpa [hw])
    · apply IsSemiformula.isUFormula <| hp.substItrDisj hw k

lemma shift_conj_substItr {n w p k : V} (hp : IsSemiformula ℒₒᵣ (n + 1) p)
    (hw : IsSemitermVec ℒₒᵣ n m w) :
    shift ℒₒᵣ (^⋀ (substItr w p k)) = ^⋀ (substItr (termShiftVec ℒₒᵣ n w) (shift ℒₒᵣ p) k) := by
  induction k using ISigma1.sigma1_succ_induction
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  case zero => simp
  case succ k ih =>
    simp only [substItr_succ, qqConj_cons]
    rw [shift_and (L := ℒₒᵣ), shift_substs hp (m := m), ih, termShiftVec_cons (L := ℒₒᵣ),
      numeral_shift]
    · simp
    · exact hw.isUTerm
    · exact hw.adjoin (numeral_semiterm m k)
    · exact IsSemiformula.isUFormula <| hp.subst (by simpa [hw])
    · exact IsSemiformula.isUFormula <| hp.substItrConj hw k

lemma shift_disj_substItr {n w p k : V} (hp : IsSemiformula ℒₒᵣ (n + 1) p)
    (hw : IsSemitermVec ℒₒᵣ n m w) :
    shift ℒₒᵣ (^⋁ (substItr w p k)) = ^⋁ (substItr (termShiftVec ℒₒᵣ n w) (shift ℒₒᵣ p) k) := by
  induction k using ISigma1.sigma1_succ_induction
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  case zero => simp
  case succ k ih =>
    simp only [substItr_succ, qqDisj_cons]
    rw [shift_or (L := ℒₒᵣ), shift_substs hp (m := m), ih, termShiftVec_cons (L := ℒₒᵣ),
      numeral_shift]
    · simp
    · exact hw.isUTerm
    · exact hw.adjoin (numeral_semiterm m k)
    · exact IsSemiformula.isUFormula <| hp.subst (by simpa [hw])
    · exact IsSemiformula.isUFormula <| hp.substItrDisj hw k

lemma substs_conj_substItr {n m l w p k : V} (hp : IsSemiformula ℒₒᵣ (n + 1) p)
    (hw : IsSemitermVec ℒₒᵣ n m w) (hv : IsSemitermVec ℒₒᵣ m l v) :
    subst ℒₒᵣ v (^⋀ (substItr w p k)) = ^⋀ (substItr (termSubstVec ℒₒᵣ n v w) p k) := by
  induction k using ISigma1.sigma1_succ_induction
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  case zero => simp
  case succ k ih =>
    have hkw : IsSemitermVec ℒₒᵣ (n + 1) m (numeral k ∷ w) := by simp [hw]
    have ha : IsSemiformula ℒₒᵣ m (^⋀ substItr w p k) := by
      simp only [qqConj_semiformula, len_substItr]
      intro i hi; simpa [hi] using hp.subst (hw.adjoin (by simp))
    simp only [substItr_succ, qqConj_cons]
    rw [substs_and (hp.subst hkw).isUFormula ha.isUFormula,
      substs_substs hp hv hkw,
      termSubstVec_cons (by simp) hw.isUTerm,
      numeral_substs hv]
    simp [ih]

lemma substs_disj_substItr {n m l w p k : V} (hp : IsSemiformula ℒₒᵣ (n + 1) p)
    (hw : IsSemitermVec ℒₒᵣ n m w) (hv : IsSemitermVec ℒₒᵣ m l v) :
    subst ℒₒᵣ v (^⋁ (substItr w p k)) = ^⋁ (substItr (termSubstVec ℒₒᵣ n v w) p k) := by
  induction k using ISigma1.sigma1_succ_induction
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  case zero => simp
  case succ k ih =>
    have hkw : IsSemitermVec ℒₒᵣ (n + 1) m (numeral k ∷ w) := by simp [hw]
    have ha : IsSemiformula ℒₒᵣ m (^⋁ substItr w p k) := by
      simp only [qqDisj_semiformula, len_substItr]
      intro i hi; simpa [hi] using hp.subst (hw.adjoin (by simp))
    simp only [substItr_succ, qqDisj_cons]
    rw [substs_or (hp.subst hkw).isUFormula ha.isUFormula,
      substs_substs hp hv hkw,
      termSubstVec_cons (by simp) hw.isUTerm,
      numeral_substs hv]
    simp [ih]

end substItr

end Arithmetic

section verums

noncomputable def qqVerums (k : V) : V := ^⋀ repeatVec ^⊤ k

def qqVerumsGraph : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (qqVerumDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (repeatVecDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> (![]))))) (qqConjGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))))))))

@[simp] lemma le_qqVerums (k : V) : k ≤ qqVerums k := by
  simpa [qqVerums] using len_le_conj (repeatVec ^⊤ k)

section

instance qqVerums.defined : 𝚺ᴬ₁-Function₁[V] qqVerums via qqVerumsGraph :=
  .mk fun v ↦ by simp [qqVerumsGraph]; rfl

instance qqVerums.definable : 𝚺ᴬ₁-Function₁[V] qqVerums := qqVerums.defined.to_definable

instance qqVerums.definable' : Γᴬ_[m + 1]-Function₁[V] qqVerums := .of_sigmaOne qqVerums.definable

end

@[simp] protected lemma IsSemiformula.qqVerums (k : V) : IsSemiformula L n (qqVerums k) := by
  simp only [qqVerums, qqConj_semiformula, len_repeatVec]
  intro i hi; simp [nth_repeatVec _ _ hi]

@[simp] lemma qqVerums_zero : qqVerums (0 : V) = ^⊤ := by simp [qqVerums]

@[simp] lemma qqVerums_succ (k : V) : qqVerums (k + 1) = ^⊤ ^⋏ qqVerums k := by simp [qqVerums]

end verums

/-! ### Iterated universal quantifier -/

section qqAlls

def qqAlls.blueprint : PR.Blueprint 1 where
  zero := .mkSigma (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 0), (FFL.FirstOrder.Semiterm.bvar 1)])
  succ := .mkSigma (qqAllDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![]))))

noncomputable def qqAlls.construction : PR.Construction V qqAlls.blueprint where
  zero := fun x ↦ x 0
  succ := fun _ _ ih ↦ ^∀ ih
  zero_defined := .mk fun v ↦ by simp [blueprint]
  succ_defined := .mk fun v ↦ by simp [blueprint, qqAll]

/-- `qqAlls p k = ^∀ ^∀ ... ^∀ p` (`k` universal quantifiers). -/
noncomputable def qqAlls (p k : V) : V := qqAlls.construction.result ![p] k

@[simp] lemma qqAlls_zero (p : V) : qqAlls p 0 = p := by simp [qqAlls, qqAlls.construction]

@[simp] lemma qqAlls_succ (p k : V) : qqAlls p (k + 1) = ^∀ (qqAlls p k) := by
  simp [qqAlls, qqAlls.construction]

def _root_.FFL.FirstOrder.Arithmetic.qqAllsDef : 𝚺ᴬ₁.Semisentence 3 :=
  qqAlls.blueprint.resultDef |>.rew (Rew.subst ![#0, #2, #1])

instance qqAlls_defined : 𝚺ᴬ₁-Function₂ (qqAlls : V → V → V) via qqAllsDef := .mk
  fun v ↦ by simp [qqAlls.construction.result_defined_iff, qqAllsDef]; rfl

instance qqAlls_definable : 𝚺ᴬ₁-Function₂ (qqAlls : V → V → V) :=
  qqAlls_defined.to_definable

instance qqAlls_definable' {Γ : Polarity} {m : ℕ} :
    Γᴬ_[m + 1]-Function₂ (qqAlls : V → V → V) := qqAlls_definable.of_sigmaOne

lemma le_qqAll (p : V) : p ≤ ^∀ p := by
  simp only [qqAll]; exact le_trans (le_pair_right _ _) le_self_add

lemma qqAlls_all (p k : V) : qqAlls (^∀ p) k = ^∀ (qqAlls p k) := by
  induction k using ISigma1.sigma1_succ_induction
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  case zero => simp
  case succ k ih => rw [qqAlls_succ, ih, qqAlls_succ]

lemma qqAlls_succ' (p k : V) : qqAlls p (k + 1) = qqAlls (^∀ p) k := by
  rw [qqAlls_succ, qqAlls_all]

@[simp]
lemma le_qqAlls (p k : V) : p ≤ qqAlls p k := by
  induction k using ISigma1.sigma1_succ_induction
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  case zero => simp
  case succ k ih =>
    rw [qqAlls_succ]
    exact ih.trans (le_qqAll _)

lemma succ_le_qqAll (p : V) : p + 1 ≤ ^∀ p := by
  simp only [qqAll]; exact add_le_add (le_pair_right _ _) (le_refl 1)

@[simp] lemma index_le_qqAlls (p k : V) : k ≤ qqAlls p k := by
  induction k using ISigma1.sigma1_succ_induction
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  case zero => simp
  case succ k ih =>
    rw [qqAlls_succ]
    exact le_trans (add_le_add ih (le_refl 1)) (succ_le_qqAll _)

@[simp] lemma isUFormula_qqAlls {p k : V} : IsUFormula L (qqAlls p k) ↔ IsUFormula L p := by
  induction k using ISigma1.sigma1_succ_induction
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  case zero => simp
  case succ k ih => rw [qqAlls_succ, IsUFormula.all, ih]

lemma bv_qqAlls {p k : V} (hp : IsUFormula L p) : bv L (qqAlls p k) = bv L p - k := by
  induction k using ISigma1.sigma1_succ_induction
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  case zero => simp
  case succ k ih =>
    rw [qqAlls_succ, bv_all (isUFormula_qqAlls.mpr hp), ih, Arithmetic.sub_sub]

lemma IsSemiformula.qqAlls {n k p : V} (h : IsSemiformula L (n + k) p) :
    IsSemiformula L n (qqAlls p k) := by
  rw [isSemiformula_iff] at h ⊢
  obtain ⟨hu, hbv⟩ := h
  exact ⟨isUFormula_qqAlls.mpr hu, by rwa [bv_qqAlls hu, tsub_le_iff_right]⟩

end qqAlls

end FFL.FirstOrder.Arithmetic.Bootstrapping
end



-- Prove2me | Definitions.hex_75.hex_5f.Def_NCTBatch235
-- name    : NCTBatch235
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:55:31.540372+00:00
-- url     : https://prove2.me/theorems/755f1de8-a987-55d6-8830-ff52f1bd9a6f
-- title:
--   The decision compiler and the binary quotient game
-- statement:
--   The routing program implements the finite decision rule and has the specified time bound. The support and transport equations compare the binary quotient game with the verifier on numbered questions.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Background/Introspection/AmbientVerifierTransport.lean
--   Companion modules in the same revision include MIPRE.Background.Introspection.DecisionCompilerRoute, MIPRE.Background.Introspection.BinaryQuotientComplete, MIPRE.Background.Introspection.DecisionCompiler, MIPRE.Background.Introspection.BinaryQuotientCompleteSupport, MIPRE.Background.Introspection.NumberedComplete.

import Definitions.hex_8c.hex_a1.Def_NCTBatch213
import Definitions.hex_a6.hex_55.Def_NCTBatch229
import Definitions.hex_fc.hex_03.Def_NCTBatch127
import Definitions.hex_c4.hex_d9.Def_NCTBatch179
import Definitions.hex_1c.hex_96.Def_NCTBatch214
import Definitions.hex_ca.hex_8e.Def_NCTBatch204
import Definitions.hex_69.hex_43.Def_NCTBatch096
import Definitions.hex_89.hex_e5.Def_NCTBatch218
import Definitions.hex_49.hex_bf.Def_NCTBatch176
import Definitions.hex_6a.hex_c9.Def_NCTBatch217
import Definitions.hex_d5.hex_0a.Def_NCTBatch205
import Definitions.hex_d5.hex_17.Def_NCTBatch231
import Definitions.hex_ed.hex_86.Def_NCTBatch076
import Definitions.hex_13.hex_79.Def_NCTSof13

/- MIPRE.Background.Introspection.DecisionCompilerRoute -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/




section

/-! # Detyping the prepared decision kernel

The graph router consumes the original untyped input and the already prepared
dimension and answer cutoff. A genuine edge is checked by the typed kernel
using those same resources. No second clock or parameter preparation occurs.
-/

noncomputable section
namespace MIPRE.Introspection.DecisionCompiler
open Cost Cost.PolyTimeFun CL.Detyping.Program DecisionKernel

abbrev graph := TypeGraph.Adj (ℓ := 7) QLD.adj (.pauli .X) (.pauli .Z)

def cutoffField : PolyTimeFun Input ℕ := cutoff.comp (registerWidth.pair originalCutoff)

def routeContext : PolyTimeFun Input Data :=
  ap₂ treePair (ap₂ treePair raw (encoded.comp questionDimension))
    (encoded.comp (cutoffField.pair cutoffField))

theorem routeContext_apply (z : Input) : routeContext z =
    CL.Detyping.DeciderProgram.context (raw z) (questionDimension z)
      (answerBound (registerWidth z) (originalCutoff z))
      (answerBound (registerWidth z) (originalCutoff z)) := by
  simp only [routeContext, ap₂_apply, encoded_apply, comp_apply, pair_apply,
    treePair_apply, cutoffField, cutoff_apply]
  rfl

def router : PolyTimeFun Input (Bool × Data) :=
  (CL.Detyping.DeciderProgram.route graph).comp routeContext

def withRaw (z : Input) (x : Data) : Input := (x,z.2)

def routedInput : PolyTimeFun Input Input :=
  (treeHead.comp (snd.comp router)).pair snd

def untypedKernel (U : ClockedUniversalMachine) : PolyTimeFun Input Bool :=
  ite (fst.comp router) ((DecisionKernel.program U).comp routedInput)
    (ap₂ treeEq (snd.comp router) (const (encode true)))

theorem untypedKernel_apply (U : ClockedUniversalMachine) (z : Input) :
    untypedKernel U z =
      if (router z).1 then
        DecisionKernel.program U (withRaw z (treeHead (router z).2))
      else decide ((router z).2 = encode true) := by
  simp only [untypedKernel, PolyTimeFun.ite_apply, comp_apply, fst_apply,
    routedInput, pair_apply, snd_apply, ap₂_apply, const_apply, treeEq_apply, withRaw]
  rfl

theorem router_context (n : ℕ) (x y a b : BitStr)
    (M : DecisionPreparation.Metadata) (clock : Unary) (N Q R : ℕ)
    (p : PauliSamplerParameters.Parameters) :
    router (encode (n,x,y,a,b),M,clock,N,p,Q,R) =
      if x.length = CL.Detyping.graphDim Label + (3*p.2.2.length+3)*p.1.length ∧
          y.length = CL.Detyping.graphDim Label + (3*p.2.2.length+3)*p.1.length ∧
          a.length ≤ answerBound Q R ∧ b.length ≤ answerBound Q R then
        match CL.Detyping.DeciderProgram.selectedEdge graph
            (CL.Detyping.graphOfBits x) (CL.Detyping.graphOfBits y) with
        | none => (false,encode true)
        | some uv => (true,.cons (encode (n,uv.1,x.drop (CL.Detyping.graphDim Label),
            uv.2,y.drop (CL.Detyping.graphDim Label),a,b)) .nil)
      else (false,encode false) := by
  rw [router, comp_apply, routeContext_apply, questionDimension_apply]
  change CL.Detyping.DeciderProgram.route graph
    (CL.Detyping.DeciderProgram.context (encode (n,x,y,a,b))
      ((3*p.2.2.length+3)*p.1.length) (answerBound Q R) (answerBound Q R)) = _
  rw [CL.Detyping.DeciderProgram.route_context]
  by_cases h : x.length = CL.Detyping.graphDim Label + (3*p.2.2.length+3)*p.1.length ∧
      y.length = CL.Detyping.graphDim Label + (3*p.2.2.length+3)*p.1.length ∧
      a.length ≤ answerBound Q R ∧ b.length ≤ answerBound Q R
  · simp only [if_pos h]
    cases CL.Detyping.DeciderProgram.selectedEdge graph
      (CL.Detyping.graphOfBits x) (CL.Detyping.graphOfBits y) <;>
      simp only [if_pos h.2.2] <;> rfl
  · simp only [if_neg h]

/-- Canonical untyped inputs use exactly the graph router's edge convention,
with the global answer cutoff enforced also on nonedge views. -/
theorem untypedKernel_iff (U : ClockedUniversalMachine) (n : ℕ) (x y a b : BitStr)
    (M : DecisionPreparation.Metadata) (clock : Unary) (N Q R : ℕ)
    (p : PauliSamplerParameters.Parameters) :
    untypedKernel U (encode (n,x,y,a,b),M,clock,N,p,Q,R) = true ↔
      x.length = CL.Detyping.graphDim Label + (3*p.2.2.length+3)*p.1.length ∧
      y.length = CL.Detyping.graphDim Label + (3*p.2.2.length+3)*p.1.length ∧
      a.length ≤ answerBound Q R ∧ b.length ≤ answerBound Q R ∧
      (match CL.Detyping.DeciderProgram.selectedEdge graph
          (CL.Detyping.graphOfBits x) (CL.Detyping.graphOfBits y) with
      | none => True
      | some uv => DecisionKernel.program U
          (encode (n,uv.1,x.drop (CL.Detyping.graphDim Label),uv.2,
            y.drop (CL.Detyping.graphDim Label),a,b),M,clock,N,p,Q,R) = true) := by
  rw [untypedKernel_apply, router_context]
  by_cases h : x.length = CL.Detyping.graphDim Label + (3*p.2.2.length+3)*p.1.length ∧
      y.length = CL.Detyping.graphDim Label + (3*p.2.2.length+3)*p.1.length ∧
      a.length ≤ answerBound Q R ∧ b.length ≤ answerBound Q R
  · rcases h with ⟨hx,hy,ha,hb⟩
    cases hedge : CL.Detyping.DeciderProgram.selectedEdge graph
      (CL.Detyping.graphOfBits x) (CL.Detyping.graphOfBits y) <;>
      simp [hx,hy,ha,hb,withRaw,hedge]
  · simp only [if_neg h, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
    have hf : encode false ≠ encode true := fun he => Bool.noConfusion (encode_injective he)
    simp only [hf, false_iff, not_and]
    intro hx hy ha hb
    exact False.elim (h ⟨hx,hy,ha,hb⟩)

end MIPRE.Introspection.DecisionCompiler

end
end

/- MIPRE.Background.Introspection.BinaryQuotientComplete -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/






section

/-! # Honest binary completeness with the supports required by executable guards -/

noncomputable section
namespace MIPRE.Introspection.BinaryComplete
open Finset Matrix Classical
set_option linter.unusedSectionVars false
variable {F A : Type*} [Field F] [Fintype F] [DecidableEq F]
  [Algebra (ZMod 2) F] [Fintype A] [DecidableEq A] {m t d ℓ : ℕ} [NeZero m]
  (L : Bool → CL.CLFun (ZMod 2) (Coord m t) ℓ)
  (D : Seed m t → Seed m t → A → A → Bool)
  (R : SyncStrategy (Honest.sourceGame L D).doubled)
  (hm : m ∣ Fintype.card F) (b : Module.Basis (Fin t) (ZMod 2) F)
  (hL : ∀ w, (L w).SupportedOn univ)

theorem strategy_nonzero_prefixGuard (q : Bool × Question m t ℓ)
    (a : Answer F A m t d) (ha : (strategy L D R hm b hL).P.M q a ≠ 0) :
    PrefixGuard.holds L q.2.1 a := by
  have hop : op L D R hm b hL q.2 a ≠ 0 := by
    intro hz
    apply ha
    change registerOp _ (op L D R hm b hL q.2 a) = 0
    rw [hz]
    rfl
  rcases q with ⟨side,q,payload⟩
  cases q with
  | inl p => cases a <;> trivial
  | inr p =>
    apply Honest.auxOp_nonzero_prefixGuard L D R hL p a
    intro hz
    apply hop
    change aOp (HB := Fin 2) (Honest.auxOp L D R hL p a) = 0
    rw [hz, aOp_zero]

theorem strategy_nonzero_introspect (side w : Bool)
    (payload : Fin ((3*m+3)*t) → ZMod 2) (y : Seed m t) (a : A)
    (ha : (strategy (F := F) (d := d) L D R hm b hL).P.M
      (side, .inr (.introspect,w), payload) (.pair y a) ≠ 0) :
    ∃ x, (L w).eval x = y := by
  apply Honest.auxOp_introspect_output_attained (PA := QLD.Answer F m d) L D R hL w y a
  intro hz
  apply ha
  change registerOp _ (aOp (HB := Fin 2)
    (Honest.auxOp L D R hL (.introspect,w) (.pair y a : Answer F A m t d))) = 0
  rw [hz, aOp_zero]
  rfl

variable (χ : F → Fin m) (π : F ≃ F)

abbrev explicitHonest : SyncStrategy
    (ExplicitGame.game hm χ π b L (project (d := d) b) D).doubled :=
  ExplicitGame.pccToExplicit hm χ π b L (project b) D (strategy L D R hm b hL)

theorem explicitHonest_prefixGuard (q : Bool × Question m t ℓ)
    (a : Answer F A m t d) (ha : (explicitHonest L D R hm b hL χ π).P.M q a ≠ 0) :
    PrefixGuard.holds L q.2.1 a :=
  strategy_nonzero_prefixGuard L D R hm b hL
    ((Equiv.refl Bool).prodCongr (ExplicitGame.questionEquiv π b) q) a ha

theorem explicitHonest_introspect (side w : Bool)
    (payload : Fin ((3*m+3)*t) → ZMod 2) (y : Seed m t) (a : A)
    (ha : (explicitHonest (d := d) L D R hm b hL χ π).P.M
      (side, .inr (.introspect,w), payload) (.pair y a) ≠ 0) :
    ∃ x, (L w).eval x = y :=
  strategy_nonzero_introspect L D R hm b hL side w payload y a ha

abbrev explicitQuotientGame := AuxiliaryQuotient.game QLD.adj (.pauli .X) (.pauli .Z)
  (QLD.PauliCL.ExplicitSeed.binaryPresentation χ b) L (project (d := d) b) D
  (ExplicitGame.pauliCheck hm π b)

abbrev quotientHonest : SyncStrategy (explicitQuotientGame (d := d) L D hm b χ π).doubled :=
  AuxiliaryQuotient.copiedPCC QLD.adj (.pauli .X) (.pauli .Z)
    (QLD.PauliCL.ExplicitSeed.binaryPresentation χ b) L (project (d := d) b) D
    (ExplicitGame.pauliCheck hm π b) (explicitHonest L D R hm b hL χ π)

theorem quotientHonest_prefixGuard (q : Bool × Question m t ℓ)
    (a : Answer F A m t d) (ha : (quotientHonest L D R hm b hL χ π).P.M q a ≠ 0) :
    PrefixGuard.holds L q.2.1 a := explicitHonest_prefixGuard L D R hm b hL χ π q a ha

theorem quotientHonest_introspect (side w : Bool)
    (payload : Fin ((3*m+3)*t) → ZMod 2) (y : Seed m t) (a : A)
    (ha : (quotientHonest (d := d) L D R hm b hL χ π).P.M
      (side, .inr (.introspect,w), payload) (.pair y a) ≠ 0) :
    ∃ x, (L w).eval x = y := explicitHonest_introspect L D R hm b hL χ π side w payload y a ha

theorem quotientHonest_isPCC (hb : LowDegree.IsSelfDualBasis b)
    (hχ : ∀ s, LIDT.CL.chi hm (π s) = χ s) (hR : R.IsPCC) :
    (quotientHonest (d := d) L D R hm b hL χ π).IsPCC :=
  AuxiliaryQuotient.copiedPCC_isPCC _ _ _ _ _ _ _ _ _
    (ExplicitGame.pccToExplicit_isPCC hm χ π hχ b L (project b) D _
      (strategy_isPCC L D R hm b hb hL hR))

theorem quotientHonest_value (hb : LowDegree.IsSelfDualBasis b)
    (hχ : ∀ s, LIDT.CL.chi hm (π s) = χ s) (hd : 1 ≤ d)
    (hR : R.IsPCC) (hv : R.value = 1) :
    (quotientHonest (d := d) L D R hm b hL χ π).value = 1 := by
  apply AuxiliaryQuotient.copiedPCC_value_eq_one _ _ _ _ _ _ _ _ hL
  exact (ExplicitGame.pccToExplicit_value hm χ π hχ b L (project b) D _).trans
    (strategy_value L D R hm b hb hd hL hR hv)

theorem quotientHonest_dimension :
    (quotientHonest (d := d) L D R hm b hL χ π).d =
      2 * Fintype.card (Seed m t) * R.d := by
  change Fintype.card (Space L D R) = _
  simp only [Space, Fintype.card_prod, Fintype.card_fin]
  ring

end MIPRE.Introspection.BinaryComplete
end

end

/- MIPRE.Background.Introspection.DecisionCompiler -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/





section

/-! # The actual compiled introspection decider

Compilation clamps each source description, specializes the fixed prepared
kernel using binary metadata, and adds zero-parameter and zero-index branches.
The positive branch computes its clock and canonical resources exactly once.
-/

noncomputable section
namespace MIPRE.Introspection.DecisionCompiler
open Cost Cost.Prog Cost.PolyTimeFun CL.Detyping.Program
open DecisionPreparation (Metadata)

set_option maxRecDepth 4096

def positiveCompiler (c : ℕ) (U : ClockedUniversalMachine) : PolyTimeFun Metadata Prog :=
  DecisionPreparation.compiler c (untypedKernel U)

def typedDecider (c : ℕ) (U : ClockedUniversalMachine) (M : Metadata) :
    CL.Detyping.TypedDecider DecisionKernel.Label :=
  ⟨DecisionPreparation.compiler c (DecisionKernel.program U) M,
    DecisionPreparation.compiler_closed c (DecisionKernel.program U) M⟩

theorem typedDecider_total (c : ℕ) (U : ClockedUniversalMachine) (M : Metadata) :
    (typedDecider c U M).Total := by
  intro n d
  obtain ⟨t,hr⟩ := DecisionPreparation.compiler_runs c (DecisionKernel.program U) M
    (.cons (encode n) d)
  exact ⟨_,t,hr⟩

theorem typedDecider_accepts (c : ℕ) (U : ClockedUniversalMachine) (M : Metadata)
    (n : ℕ) (T W : DecisionKernel.Label) (x y a b : BitStr) :
    (typedDecider c U M).Accepts n T x W y a b ↔
      DecisionKernel.program U (DecisionPreparation.kernelInput c M (encode (n,T,x,W,y,a,b))) = true := by
  obtain ⟨t,hr⟩ := DecisionPreparation.compiler_runs c (DecisionKernel.program U) M
    (encode (n,T,x,W,y,a,b))
  change (typedDecider c U M).prog.Runs (encode (n,T,x,W,y,a,b))
    (encode (DecisionKernel.program U
      (DecisionPreparation.kernelInput c M (encode (n,T,x,W,y,a,b))))) t at hr
  constructor
  · rintro ⟨t',hr'⟩
    exact encode_injective (hr.deterministic hr').1
  · intro h
    exact ⟨t,by rw [h] at hr; exact hr⟩

def selectedCompiler (c : ℕ) (U : ClockedUniversalMachine) : PolyTimeFun Metadata Prog :=
  ite (AuxiliaryProgram.equal snd (const 0)) (const zeroProg)
    (zeroWrapCompiler.comp (positiveCompiler c U))

/-- Both the transformation and its source-description clamp are executable
polynomial-time functions on the binary compiler input. -/
def compute (c : ℕ) (U : ClockedUniversalMachine) : PolyTimeFun Metadata Prog :=
  SourceDescriptionCompiler.compiler (selectedCompiler c U)

@[simp] theorem selectedCompiler_apply (c : ℕ) (U : ClockedUniversalMachine) (M : Metadata) :
    selectedCompiler c U M = if M.2 = 0 then zeroProg else zeroWrap (positiveCompiler c U M) := by
  simp [selectedCompiler, PolyTimeFun.ite_apply, AuxiliaryProgram.equal_iff]

theorem compute_apply (c : ℕ) (U : ClockedUniversalMachine) (S D : Prog) (lam : ℕ) :
    compute c U ((S,D),lam) = if lam = 0 then zeroProg else
      zeroWrap (positiveCompiler c U (SourceDescriptionCompiler.clamp ((S,D),lam))) := by
  simp only [compute, SourceDescriptionCompiler.compiler, comp_apply, selectedCompiler_apply]
  rfl

theorem compute_closed (c : ℕ) (U : ClockedUniversalMachine) (S D : Prog) (lam : ℕ) :
    (compute c U ((S,D),lam)).WellScoped 1 := by
  rw [compute_apply]
  split_ifs
  · exact zeroProg_closed
  · exact zeroWrap_closed (DecisionPreparation.compiler_closed c (untypedKernel U) _)

def decider (c : ℕ) (U : ClockedUniversalMachine) (S D : Prog) (lam : ℕ) : MIPRE.Decider :=
  ⟨compute c U ((S,D),lam),compute_closed c U S D lam⟩

theorem positive_runs (c : ℕ) (U : ClockedUniversalMachine) (S D : Prog)
    {lam n : ℕ} (hl : 1 ≤ lam) (hn : 1 ≤ n) (d : Data) :
    ∃ t, (decider c U S D lam).prog.Runs (.cons (encode n) d)
      (encode (untypedKernel U (DecisionPreparation.kernelInput c
        (SourceDescriptionCompiler.clamp ((S,D),lam)) (.cons (encode n) d)))) t := by
  obtain ⟨t,hr⟩ := DecisionPreparation.compiler_runs c (untypedKernel U)
    (SourceDescriptionCompiler.clamp ((S,D),lam)) (.cons (encode n) d)
  change (positiveCompiler c U _).Runs _ _ t at hr
  unfold decider
  simp only [compute_apply, if_neg (by omega : lam ≠ 0)]
  exact ⟨_,zeroWrap_runs_pos (DecisionPreparation.compiler_closed c (untypedKernel U) _) hn d _ t hr⟩

theorem zero_runs (c : ℕ) (U : ClockedUniversalMachine) (S D : Prog)
    (lam n : ℕ) (h : lam = 0 ∨ n = 0) (d : Data) :
    ∃ t, (decider c U S D lam).prog.Runs (.cons (encode n) d) (encode (zeroTest d)) t := by
  change ∃ t, (compute c U ((S,D),lam)).Runs _ _ t
  rw [compute_apply]
  by_cases hl : lam = 0
  · rw [if_pos hl]
    obtain ⟨t,_,hr⟩ := zeroProg_runs (encode n) d
    exact ⟨t,hr⟩
  · rw [if_neg hl]
    have hn : n = 0 := h.resolve_left hl
    subst n
    obtain ⟨t,_,hr⟩ := zeroWrap_runs_zero (positiveCompiler c U _) d
    exact ⟨t,hr⟩

theorem accepts_positive (c : ℕ) (U : ClockedUniversalMachine) (S D : Prog)
    {lam n : ℕ} (hl : 1 ≤ lam) (hn : 1 ≤ n) (x y a b : BitStr) :
    (decider c U S D lam).Accepts n x y a b ↔
      untypedKernel U (DecisionPreparation.kernelInput c
        (SourceDescriptionCompiler.clamp ((S,D),lam)) (encode (n,x,y,a,b))) = true := by
  obtain ⟨t,hr⟩ := positive_runs c U S D hl hn (encode (x,y,a,b))
  have he : Data.cons (encode n) (encode (x,y,a,b)) = encode (n,x,y,a,b) := rfl
  rw [he] at hr
  constructor
  · rintro ⟨t',hr'⟩
    exact encode_injective (hr.deterministic hr').1
  · intro h
    exact ⟨t,by rw [h] at hr; exact hr⟩

theorem accepts_zero (c : ℕ) (U : ClockedUniversalMachine) (S D : Prog)
    (lam n : ℕ) (h : lam = 0 ∨ n = 0) (x y a b : BitStr) :
    (decider c U S D lam).Accepts n x y a b ↔
      x = [] ∧ y = [] ∧ a.length ≤ 2 ∧ b.length ≤ 2 := by
  obtain ⟨t,hr⟩ := zero_runs c U S D lam n h (encode (x,y,a,b))
  change (decider c U S D lam).prog.Runs (encode (n,x,y,a,b))
    (encode (zeroTest (encode (x,y,a,b)))) t at hr
  rw [← zeroTest_encode]
  constructor
  · rintro ⟨t',hr'⟩
    exact encode_injective (hr.deterministic hr').1
  · intro hz
    exact ⟨t,by rw [hz] at hr; exact hr⟩

def cutoffAt (c lam n : ℕ) : ℕ := if lam = 0 ∨ n = 0 then 2 else
  answerBound (SourceCompiler.registerBits c lam n) (SourceCompiler.originalBound lam n)

theorem accepts_positive_bounds (c : ℕ) (U : ClockedUniversalMachine) (S D : Prog)
    {lam n : ℕ} (hl : 1 ≤ lam) (hn : 1 ≤ n) (x y a b : BitStr)
    (h : (decider c U S D lam).Accepts n x y a b) :
    x.length = CL.Detyping.graphDim DecisionKernel.Label +
      (3*SourceCompiler.registerPower c lam n+3)*SourceCompiler.fieldBits c lam n ∧
    y.length = CL.Detyping.graphDim DecisionKernel.Label +
      (3*SourceCompiler.registerPower c lam n+3)*SourceCompiler.fieldBits c lam n ∧
    a.length ≤ answerBound (SourceCompiler.registerBits c lam n) (SourceCompiler.originalBound lam n) ∧
    b.length ≤ answerBound (SourceCompiler.registerBits c lam n) (SourceCompiler.originalBound lam n) := by
  have hh := (accepts_positive c U S D hl hn x y a b).mp h
  have hi : ClockSimulation.indexReader (encode (n,x,y,a,b)) = n := readNat_encode n
  dsimp only [DecisionPreparation.kernelInput] at hh
  have hM : (SourceDescriptionCompiler.clamp ((S,D),lam)).2 = lam := rfl
  rw [hi,hM] at hh
  have he := (untypedKernel_iff U n x y a b _ _ _ _ _ _).mp hh
  simpa only [PauliSamplerParameters.parameters, length_unary] using
    (show _ ∧ _ ∧ _ ∧ _ from ⟨he.1,he.2.1,he.2.2.1,he.2.2.2.1⟩)

theorem accepts_cutoff (c : ℕ) (U : ClockedUniversalMachine) (S D : Prog)
    (lam n : ℕ) (x y a b : BitStr) (h : (decider c U S D lam).Accepts n x y a b) :
    a.length ≤ cutoffAt c lam n ∧ b.length ≤ cutoffAt c lam n := by
  by_cases hz : lam = 0 ∨ n = 0
  · simpa only [cutoffAt, if_pos hz] using ((accepts_zero c U S D lam n hz x y a b).mp h).2.2
  · have hl : 1 ≤ lam := by omega
    have hn : 1 ≤ n := by omega
    simpa only [cutoffAt, if_neg hz] using (accepts_positive_bounds c U S D hl hn x y a b h).2.2

theorem cutoffAt_ansBound {c : ℕ} (hc : 1 ≤ c) :
    ∃ K, ∀ lam n, cutoffAt c lam n ≤ ansBound K lam n := by
  obtain ⟨K,hK⟩ := answerBound_ansBound hc
  refine ⟨K,fun lam n => ?_⟩
  by_cases hz : lam = 0 ∨ n = 0
  · rcases hz with rfl | rfl <;> simp [cutoffAt, ansBound]
  · simpa only [cutoffAt, if_neg hz] using hK lam n (by omega) (by omega)

theorem compute_size (c : ℕ) (U : ClockedUniversalMachine) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ S D lam,
      (decider c U S D lam).size ≤ C*(lam+1)^C :=
  SourceDescriptionCompiler.exists_compiler_size (selectedCompiler c U)

end MIPRE.Introspection.DecisionCompiler

end
end

/- MIPRE.Background.Introspection.BinaryQuotientCompleteSupport -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # Format support of the honest explicit Pauli measurements -/

noncomputable section
namespace MIPRE.Introspection.BinaryComplete
open Matrix Finset Classical
set_option linter.unusedSectionVars false
variable {F A : Type*} [Field F] [Fintype F] [DecidableEq F]
  [Algebra (ZMod 2) F] [Fintype A] [DecidableEq A] {m t d ℓ : ℕ} [NeZero m]
  (L : Bool → CL.CLFun (ZMod 2) (Coord m t) ℓ)
  (D : Seed m t → Seed m t → A → A → Bool)
  (R : SyncStrategy (Honest.sourceGame L D).doubled)
  (hm : m ∣ Fintype.card F) (b : Module.Basis (Fin t) (ZMod 2) F)
  (hL : ∀ w, (L w).SupportedOn univ)

theorem strategy_nonzero_pauli_format (side : Bool) (p : QLD.Ty)
    (payload : Fin ((3*m+3)*t) → ZMod 2) (a : QLD.Answer F m d)
    (ha : (strategy L D R hm b hL).P.M (side,.inl p,payload) (.pauli a) ≠ 0) :
    (QLD.PauliCL.binaryQuestion b p payload).fmtOk a = true := by
  by_contra hn
  have hf : (QLD.PauliCL.binaryQuestion b p payload).fmtOk a = false :=
    Bool.eq_false_iff.mpr hn
  apply ha
  change registerOp _ (pauliLift b L D R
    (QLD.Honest.answerOp hm (QLD.PauliCL.binaryQuestion b p payload) a)) = 0
  rw [QLD.Honest.answerOp_format_zero hm _ _ hf, pauliLift_zero]
  rfl

theorem quotientHonest_pauli_format (χ : F → Fin m) (π : F ≃ F)
    (side : Bool) (p : QLD.Ty) (payload : Fin ((3*m+3)*t) → ZMod 2)
    (a : QLD.Answer F m d)
    (ha : (quotientHonest L D R hm b hL χ π).P.M (side,.inl p,payload) (.pauli a) ≠ 0) :
    (QLD.PauliCL.ExplicitSeed.binaryDecode π b p payload).fmtOk a = true := by
  have h := strategy_nonzero_pauli_format L D R hm b hL side p
    (QLD.PauliCL.ExplicitSeed.binaryOutputPermutation π b p payload) a ha
  rwa [QLD.PauliCL.ExplicitSeed.binaryQuestion_outputPermutation] at h

end MIPRE.Introspection.BinaryComplete
end

end

/- MIPRE.Background.Introspection.NumberedComplete -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/





section

/-! # Honest guarded quotient completeness with the actual register numbering

The source CL family remains on its given coordinate type. Only its honest
construction is expressed temporarily in the binary Weyl coordinates. Quotient
transport then returns the strategy to the original coordinates, with exact
dimension and with support certificates for both kinds of executable guards.
-/

noncomputable section
namespace MIPRE.Introspection.NumberedComplete
open Finset CL Classical BinaryComplete
set_option linter.unusedSectionVars false
variable {F A I : Type*} [Field F] [Fintype F] [DecidableEq F]
  [Algebra (ZMod 2) F] [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]
  {m t d ℓ : ℕ} [NeZero m]
  (e : I ≃ Coord m t) (L : Bool → CLFun (ZMod 2) I ℓ)
  (D : (I → ZMod 2) → (I → ZMod 2) → A → A → Bool)
  (hm : m ∣ Fintype.card F) (b : Module.Basis (Fin t) (ZMod 2) F)
  (χ : F → Fin m) (π : F ≃ F)

def project (a : QLD.Answer F m d) : I → ZMod 2 :=
  (reindexEquiv e).symm (BinaryComplete.project b a)

abbrev game := AuxiliaryQuotient.game QLD.adj (.pauli .X) (.pauli .Z)
  (QLD.PauliCL.ExplicitSeed.binaryPresentation χ b) L (project (d := d) e b) D
  (ExplicitGame.pauliCheck hm π b)

abbrev guardedGame := PrefixGuard.game L Prod.fst (game (d := d) e L D hm b χ π)

/-- The temporary coordinate game has a perfect honest PCC strategy, including
the exact support facts needed after transporting back to the finite register. -/
theorem coordinate_exists_perfectPCC_with_format
    (R : SyncStrategy (Honest.sourceGame L D).doubled)
    (hb : LowDegree.IsSelfDualBasis b) (hχ : ∀ s, LIDT.CL.chi hm (π s) = χ s)
    (hd : 1 ≤ d) (hL : ∀ w, (L w).SupportedOn univ) (hR : R.IsPCC) (hv : R.value = 1) :
    ∃ Q : SyncStrategy (AuxiliaryQuotient.reindexedGame e QLD.adj (.pauli .X) (.pauli .Z)
        (QLD.PauliCL.ExplicitSeed.binaryPresentation χ b) L (project (d := d) e b) D
        (ExplicitGame.pauliCheck hm π b)).doubled,
      Q.IsPCC ∧ Q.value = 1 ∧ Q.d = 2 * Fintype.card (Seed m t) * R.d ∧
      (∀ q a, Q.P.M q a ≠ 0 →
        PrefixGuard.holds (SourceReindex.family e L) q.2.1 a) ∧
      (∀ side w payload y a,
        Q.P.M (side, .inr (.introspect,w), payload) (.pair y a) ≠ 0 →
        ∃ x, (SourceReindex.family e L w).eval x = y) ∧
      (∀ side p payload a, Q.P.M (side,.inl p,payload) (.pauli a) ≠ 0 →
        (QLD.PauliCL.ExplicitSeed.binaryDecode π b p payload).fmtOk a = true) := by
  let Lc := SourceReindex.family e L
  let Dc := SourceReindex.decider e D
  let Rc := SourceReindex.strategy e L D R
  have hLc : ∀ w, (Lc w).SupportedOn univ := fun w => by
    simpa only [Lc, SourceReindex.family, map_univ_equiv] using (hL w).reindex e
  have hRc : Rc.IsPCC := SourceReindex.strategy_isPCC e L D R hR
  have hvRc : Rc.value = 1 := (SourceReindex.strategy_value e L D R).trans hv
  have hproj : (fun a : QLD.Answer F m d => reindexEquiv e (project e b a)) =
      BinaryComplete.project b := by
    funext a
    exact (reindexEquiv e).apply_symm_apply _
  let Gc := AuxiliaryQuotient.reindexedGame e QLD.adj (.pauli .X) (.pauli .Z)
    (QLD.PauliCL.ExplicitSeed.binaryPresentation χ b) L (project (d := d) e b) D
    (ExplicitGame.pauliCheck hm π b)
  have hgame : Gc = BinaryComplete.explicitQuotientGame Lc Dc hm b χ π := by
    change AuxiliaryQuotient.game _ _ _ _ _ _ _ _ = _
    rw [hproj]
    rfl
  let Q := BinaryComplete.quotientHonest (d := d) Lc Dc Rc hm b hLc χ π
  have hμ : ∀ x y, Gc.doubled.μ x y =
      (BinaryComplete.explicitQuotientGame Lc Dc hm b χ π).doubled.μ x y :=
    fun _ _ => by rw [hgame]
  refine ⟨Q.copy Gc.doubled,
    SyncStrategy.isPCC_copy
      (BinaryComplete.quotientHonest_isPCC Lc Dc Rc hm b hLc χ π hb hχ hRc) _ hμ,
    (Q.value_copy _ hμ (fun _ _ _ _ => by rw [hgame])).trans
      (BinaryComplete.quotientHonest_value Lc Dc Rc hm b hLc χ π hb hχ hd hRc hvRc),
    ?_, BinaryComplete.quotientHonest_prefixGuard Lc Dc Rc hm b hLc χ π,
    BinaryComplete.quotientHonest_introspect Lc Dc Rc hm b hLc χ π,
    BinaryComplete.quotientHonest_pauli_format Lc Dc Rc hm b hLc χ π⟩
  exact BinaryComplete.quotientHonest_dimension (d := d) Lc Dc Rc hm b hLc χ π

/-- Perfect PCC completeness after coordinate transport and executable prefix
guards. Introspect labels still lie in the actual original source-output range. -/
theorem exists_perfectPCC_with_format
    (R : SyncStrategy (Honest.sourceGame L D).doubled)
    (hb : LowDegree.IsSelfDualBasis b) (hχ : ∀ s, LIDT.CL.chi hm (π s) = χ s)
    (hd : 1 ≤ d) (hL : ∀ w, (L w).SupportedOn univ) (hR : R.IsPCC) (hv : R.value = 1) :
    ∃ Q : SyncStrategy (guardedGame (d := d) e L D hm b χ π).doubled,
      Q.IsPCC ∧ Q.value = 1 ∧ Q.d = 2 * Fintype.card (Seed m t) * R.d ∧
      (∀ q a, Q.P.M q a ≠ 0 → PrefixGuard.holds L q.2.1 a) ∧
      (∀ side w payload y a,
        Q.P.M (side, .inr (.introspect,w), payload) (.pair y a) ≠ 0 →
        ∃ x, (L w).eval x = y) ∧
      (∀ side p payload a, Q.P.M (side,.inl p,payload) (.pauli a) ≠ 0 →
        (QLD.PauliCL.ExplicitSeed.binaryDecode π b p payload).fmtOk a = true) := by
  obtain ⟨Q,hQ,hvQ,hdQ,hguard,hintro,hformat⟩ :=
    coordinate_exists_perfectPCC_with_format e L D hm b χ π R hb hχ hd hL hR hv
  let S := AuxiliaryQuotient.originalPCC e QLD.adj (.pauli .X) (.pauli .Z)
    (QLD.PauliCL.ExplicitSeed.binaryPresentation χ b) L (project (d := d) e b) D
    (ExplicitGame.pauliCheck hm π b) Q
  have hS : S.IsPCC := AuxiliaryQuotient.originalPCC_isPCC _ _ _ _ _ _ _ _ _ Q hQ
  have hvS : S.value = 1 := (AuxiliaryQuotient.originalPCC_value _ _ _ _ _ _ _ _ _ Q).trans hvQ
  have hdS : S.d = 2 * Fintype.card (Seed m t) * R.d :=
    (AuxiliaryQuotient.originalPCC_dimension _ _ _ _ _ _ _ _ _ Q).trans hdQ
  have hguardS : ∀ q a, S.P.M q a ≠ 0 → PrefixGuard.holds L q.2.1 a :=
    AuxiliaryQuotient.originalPCC_prefixGuard _ _ _ _ _ _ _ _ _ Q hguard
  refine ⟨S.copy (guardedGame e L D hm b χ π).doubled,
    PrefixGuard.copied_isPCC L Prod.fst _ S hS,
    PrefixGuard.copied_value_eq_one L Prod.fst _ S hguardS hvS,
    hdS, hguardS, ?_, hformat⟩
  intro side w payload y a ha
  obtain ⟨x,hx⟩ := hintro side w payload (reindexEquiv e y) a ha
  refine ⟨(reindexEquiv e).symm x, ?_⟩
  change ((L w).reindex e).eval x = reindexEquiv e y at hx
  rw [CLFun.eval_reindex'] at hx
  exact (reindexEquiv e).injective hx

end MIPRE.Introspection.NumberedComplete
end

end

/- MIPRE.Background.Introspection.DecisionCompilerTime -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # All-index ambient time bounds for the actual decision compiler -/

noncomputable section
namespace MIPRE.Introspection.DecisionCompiler
open Cost Polynomial

theorem positive_time_bound {c : ℕ} (hc : 1 ≤ c) (U : ClockedUniversalMachine) :
    ∃ C, ∀ S D lam n, 1 ≤ lam → 1 ≤ n →
      (decider c U S D lam).TimeBoundAt n (ansBound C lam n) C := by
  obtain ⟨d,hd⟩ := (PolyBounded.eval
    (DecisionPreparation.compiledPoly c (untypedKernel U)) PolyBounded.id).exists_le_pow
  obtain ⟨C,hC⟩ := polynomial_ansBound (6*(32*X)^(d+1)) 5
  refine ⟨max C (d+1),fun S D lam n hl hn payload => ?_⟩
  let M := SourceDescriptionCompiler.clamp ((S,D),lam)
  let B := ansBound 5 lam n
  let v := (32*B)*(payload.size+1)
  have hi : ClockSimulation.indexReader (.cons (encode n) payload) = n :=
    CL.Detyping.Program.readNat_encode n
  have hB : 2 ≤ B := by
    change 2^1 ≤ 2^((lam*n+1)^5)
    exact Nat.pow_le_pow_right (by decide) (Nat.one_le_pow _ _ (by omega))
  have hlB : lam ≤ B := (ClockArithmetic.clock_arguments_le (by decide : 1 ≤ 5) hl hn).1
  have hnB : n ≤ B := (ClockArithmetic.clock_arguments_le (by decide : 1 ≤ 5) hl hn).2.1
  have hM := SourceDescriptionCompiler.clamp_size S D lam
  have hmB : esize M ≤ 26*B := by dsimp only [M]; omega
  have hnSize := ClockArithmetic.esize_le_value hnB
  have hv : 2 ≤ v := by dsimp [v]; nlinarith
  have hz : esize M + (Data.cons (encode n) payload).size + 1 ≤ v := by
    change esize M + (esize n + payload.size + 1) + 1 ≤ v
    dsimp [v]
    nlinarith
  have hb : ansBound 5 M.2 (ClockSimulation.indexReader (.cons (encode n) payload)) ≤ v := by
    rw [hi]
    change B ≤ v
    dsimp [v]
    nlinarith
  obtain ⟨t,ht,hr⟩ := DecisionPreparation.compiler_runs_poly hc (untypedKernel U) M
    (.cons (encode n) payload) hl (by simpa only [hi] using hn) hz hb
  have hrun := zeroWrap_runs_pos
    (DecisionPreparation.compiler_closed c (untypedKernel U) M) hn payload _ t hr
  have hs : (Data.cons (encode n) payload).size + 4 ≤ 5*v := by omega
  have htd : t ≤ v^d := ht.trans (hd v hv)
  have hd1 : v^d ≤ v^(d+1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hv1 : v ≤ v^(d+1) := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 1 ≤ v) (by omega : 1 ≤ d+1)
  have htime : t + (Data.cons (encode n) payload).size + 4 ≤
      6*(32*B)^(d+1)*(payload.size+1)^(d+1) := by
    have ht' : t + (Data.cons (encode n) payload).size + 4 ≤ 6*v^(d+1) := by omega
    simpa only [v,mul_pow,mul_assoc] using ht'
  have hcoef : 6*(32*B)^(d+1) ≤ ansBound C lam n := by
    simpa only [eval_mul, eval_ofNat, eval_pow, eval_X] using hC lam n hl hn
  have hmono : ansBound C lam n ≤ ansBound (max C (d+1)) lam n := by
    unfold ansBound
    exact Nat.pow_le_pow_right (by decide)
      (Nat.pow_le_pow_right (by omega) (le_max_left C (d+1)))
  have hbnd := htime.trans (Nat.mul_le_mul (hcoef.trans hmono)
    (Nat.pow_le_pow_right (by omega) (le_max_right C (d+1))))
  refine ⟨encode (untypedKernel U (DecisionPreparation.kernelInput c M
    (.cons (encode n) payload))),t + (Data.cons (encode n) payload).size + 4,hbnd,?_⟩
  change (compute c U ((S,D),lam)).Runs _ _ _
  rw [compute_apply, if_neg (by omega : lam ≠ 0)]
  exact hrun

/-- The zero cases and positive branch share one fixed degree and the exact
all-index exponential coefficient required by the pipeline. -/
theorem time_bound {c : ℕ} (hc : 1 ≤ c) (U : ClockedUniversalMachine) :
    ∃ C, ∀ S D lam n,
      (decider c U S D lam).TimeBoundAt n (ansBound C lam n) C := by
  obtain ⟨Cp,hp⟩ := positive_time_bound hc U
  obtain ⟨Cz,hz⟩ := zero_time_bound
  obtain ⟨Cn,hn⟩ := zeroWrap_zero_time_bound
  let C := max Cp (max Cz Cn)
  have hpC : Cp ≤ C := le_max_left _ _
  have hzC : Cz ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hnC : Cn ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C,fun S D lam n => ?_⟩
  by_cases hl : lam = 0
  · subst lam
    intro payload
    obtain ⟨t,ht,hr⟩ := hz (encode n) payload
    refine ⟨encode (zeroTest payload),t,ht.trans ?_,?_⟩
    · simpa only [ansBound, Nat.zero_mul, Nat.zero_add, one_pow, pow_one] using
        Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by omega) hzC :
          (payload.size+1)^Cz ≤ (payload.size+1)^C)
    · change (compute c U ((S,D),0)).Runs _ _ _
      simpa only [compute_apply, ↓reduceIte] using hr
  · by_cases hzero : n = 0
    · subst n
      intro payload
      obtain ⟨t,ht,hr⟩ := hn (positiveCompiler c U (SourceDescriptionCompiler.clamp ((S,D),lam))) payload
      refine ⟨encode (zeroTest payload),t,ht.trans ?_,?_⟩
      · simpa only [ansBound, Nat.mul_zero, Nat.zero_add, one_pow, pow_one] using
          Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by omega) hnC :
            (payload.size+1)^Cn ≤ (payload.size+1)^C)
      · change (compute c U ((S,D),lam)).Runs _ _ _
        simpa only [compute_apply, if_neg hl] using hr
    · apply (hp S D lam n (by omega) (by omega)).mono _ hpC
      unfold ansBound
      exact Nat.pow_le_pow_right (by decide)
        (Nat.pow_le_pow_right (by omega) hpC)

end MIPRE.Introspection.DecisionCompiler

end
end

/- MIPRE.Background.Introspection.DecisionKernelAuxiliary -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # Raw auxiliary soundness of the complete decision kernel -/

noncomputable section
namespace MIPRE.Introspection.DecisionKernel
open Cost Cost.PolyTimeFun SAT AuxiliaryAnswer
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

theorem format_iff_valid (z : AuxiliaryDecision.Input QLD.Ty 7) :
    AuxiliaryDecision.format z = true ↔
      Valid (AuxiliaryDecision.width z) (AuxiliaryDecision.originalBound z)
        (AuxiliaryDecision.leftType z) (AuxiliaryDecision.leftBits z) := by
  rw [AuxiliaryDecision.format_apply]
  rcases AuxiliaryDecision.leftType z with p | ⟨t,w⟩
  · simp only [AuxiliaryAnswer.Valid]
  · cases t <;> simp only [AuxiliaryAnswer.Valid, decide_eq_true_eq]

theorem program_auxiliary_facts (W : ClockedUniversalMachine) (V : Verifier 7)
    (lam n Q R : ℕ) (p : PauliSamplerParameters.Parameters) (T U : Label) (x y a b : BitStr)
    (h : program W (canonicalInput V lam n Q R p T U x y a b) = true) :
    Valid Q R T a ∧ Valid Q R U b ∧ (T = U → a = b) := by
  let z := canonicalInput V lam n Q R p T U x y a b
  have hh := ((program_iff W z).mp h).2.2.2.2.2
  simp only [auxiliary, comp_apply] at hh
  have hs := (AuxiliaryDecision.check_iff (P := QLD.Ty) W (.pauli .X) (.pauli .Z) project
    (auxiliaryInput W z)).mp
    (AuxiliaryDecision.check_of_guarded (P := QLD.Ty) W (.pauli .X) (.pauli .Z) project
      (auxiliaryInput W z) hh)
  have hl := (format_iff_valid (auxiliaryInput W z)).mp hs.1
  have hr := (format_iff_valid (AuxiliaryDecision.swap (auxiliaryInput W z))).mp hs.2.1
  have he := hs.2.2.1
  change Valid (registerWidth z) (originalCutoff z) (leftType z) (leftBits z) at hl
  change Valid (registerWidth z) (originalCutoff z) (rightType z) (rightBits z) at hr
  change leftType z = rightType z → leftBits z = rightBits z at he
  have hQ : registerWidth z = Q := rfl
  have hR : originalCutoff z = R := rfl
  rw [hQ,hR] at hl hr
  obtain ⟨hT,hU,ha,hb⟩ := canonicalInput_fields V lam n Q R p T U x y a b
  exact ⟨by simpa only [z,hT,ha] using hl, by simpa only [z,hU,hb] using hr,
    by simpa only [z,hT,hU,ha,hb] using he⟩

theorem program_auxiliary_check (W : ClockedUniversalMachine) {lam n : ℕ}
    (V : Verifier 7) (hV : V.IsBounded lam) (hn : 1 ≤ n) (Q R : ℕ)
    (p : PauliSamplerParameters.Parameters) (T U : Label) (x y a b : BitStr)
    (hab : Q ≤ a.length + b.length)
    (h : program W (canonicalInput V lam n Q R p T U x y a b) = true) :
    AuxiliaryDecision.check W (.pauli .X) (.pauli .Z) project
      (AuxiliaryDecision.canonical V lam n Q R p T U a b) = true := by
  have hh := ((program_iff W (canonicalInput V lam n Q R p T U x y a b)).mp h).2.2.2.2.2
  simp only [auxiliary, comp_apply] at hh
  rw [auxiliaryInput_canonical W V hV hn Q R p T U x y a b hab] at hh
  exact ((AuxiliaryDecision.guarded_iff (P := QLD.Ty) W (.pauli .X) (.pauli .Z) project
    (AuxiliaryDecision.canonical V lam n Q R p T U a b)).mp hh).2.2

theorem project_rawProject_canonical (V : Verifier 7) (lam n R : ℕ)
    (k : ℕ) (hk : 1 ≤ k) [NeZero k] (hodd : Odd k) (j m : ℕ)
    (W : QLD.Bas) (U : Label) (a b : BitStr)
    (ha : (QLD.PauliAnswerProgram.parser (.pauli W,unary m,unary k,unary 1,a)).1 = true) :
    project (AuxiliaryDecision.canonical V lam n (2 ^ m * k) R
      (unary k,unary j,unary m) (.inl (.pauli W)) U a b) =
      CL.toBits (Answer.rawProject (unary k,unary j,unary m) (2 ^ m * k) a) := by
  rw [project_canonicalInput V lam n (2 ^ m * k) R a b k hk hodd j m W U ha,
    Answer.rawProject_pauliDecode k hk hodd j m W a ha]
  rfl

/-- The Pauli decision relation after the actual raw question and answer decoders. -/
def rawPauliCheck (k : ℕ) (hk : 1 ≤ k) [NeZero k] (hodd : Odd k) (j : ℕ)
    (hm : 2 ^ j ∣ Fintype.card (shoupBinField k hk).carrier) (x y : BitStr)
    (T U : QLD.Ty) (a b : BitStr) : Bool :=
  QLD.accepts hm (QLD.PauliBinaryProgram.questionOfBits k hk hodd j T x)
    (QLD.PauliBinaryProgram.questionOfBits k hk hodd j U y)
    (QLD.PauliAnswerProgram.decodeBits (shoupBinField k hk) (2 ^ j) 1 T a)
    (QLD.PauliAnswerProgram.decodeBits (shoupBinField k hk) (2 ^ j) 1 U b)

/-- All auxiliary checks are sound on every accepted raw tuple. The short
Pauli/Pauli case is handled without allocating an artificial full prefix. -/
theorem program_raw_quotient_sound (W : ClockedUniversalMachine) {lam n : ℕ}
    (V : Verifier 7) (hV : V.IsBounded lam) (hn : 1 ≤ n)
    (k : ℕ) (hk : 1 ≤ k) [NeZero k] (hodd : Odd k) (j : ℕ) (hj : j ≤ k)
    (hm : 2 ^ j ∣ Fintype.card (shoupBinField k hk).carrier)
    (hs : V.sampler.dim (2 ^ n) ≤ 2 ^ (2 ^ j) * k)
    (hQ : 4 ≤ 2 ^ (2 ^ j) * k) (hR : 3 * ((2 ^ n)^lam) ≤ 2 ^ (2 ^ j) * k)
    (T U : Label) (x y a b : BitStr)
    (h : program W (canonicalInput V lam n (2 ^ (2 ^ j) * k) ((2 ^ n)^lam)
      (unary k,unary j,unary (2 ^ j)) T U x y a b) = true) :
    AuxiliaryQuotient.check (AuxiliaryDecision.padded V hs) (.pauli .X) (.pauli .Z)
      (Answer.rawProject (unary k,unary j,unary (2 ^ j)) (2 ^ (2 ^ j) * k))
      (AuxiliaryDecision.sourcePredicate V hs) (rawPauliCheck k hk hodd j hm x y) T U
      (decode (2 ^ (2 ^ j) * k) T a) (decode (2 ^ (2 ^ j) * k) U b) = true := by
  let p : PauliSamplerParameters.Parameters := (unary k,unary j,unary (2 ^ j))
  let Q := 2 ^ (2 ^ j) * k
  let R := (2 ^ n)^lam
  change program W (canonicalInput V lam n Q R p T U x y a b) = true at h
  have hf := program_auxiliary_facts W V lam n Q R p T U x y a b h
  have hlen := ((program_iff W _).mp h).2.1
  rw [questionLengths_canonicalInput] at hlen
  simp only [p,length_unary] at hlen
  have hDP : ∀ t u, T = .inl t → U = .inl u →
      rawPauliCheck k hk hodd j hm x y t u a b = true := by
    intro t u ht hu
    subst T U
    exact ((program_pauli_iff V lam n Q R x y a b W k hk hodd j hj hm t u
      hlen.1 hlen.2).mp h).2.2.1
  have hpa : ∀ t, (t = QLD.Ty.pauli .X ∨ t = .pauli .Z) → T = .inl t →
      project (AuxiliaryDecision.canonical V lam n Q R p T U a b) =
        CL.toBits (Answer.rawProject p Q a) := by
    intro t ht hT
    subst T
    have hv := program_leftPauli_valid W V lam n Q R p t U x y a b h
    rcases ht with rfl | rfl
    all_goals exact project_rawProject_canonical V lam n R k hk hodd j (2 ^ j) _ U a b hv
  have hpb : ∀ u, (u = QLD.Ty.pauli .X ∨ u = .pauli .Z) → U = .inl u →
      project (AuxiliaryDecision.canonical V lam n Q R p U T b a) =
        CL.toBits (Answer.rawProject p Q b) := by
    intro u hu hU
    subst U
    have hv := program_rightPauli_valid W V lam n Q R p T u x y a b h
    rcases hu with rfl | rfl
    all_goals exact project_rawProject_canonical V lam n R k hk hodd j (2 ^ j) _ T b a hv
  have hcap (hab : Q ≤ a.length + b.length) :
      AuxiliaryQuotient.check (AuxiliaryDecision.padded V hs) (.pauli .X) (.pauli .Z)
        (Answer.rawProject p Q) (AuxiliaryDecision.sourcePredicate V hs)
        (rawPauliCheck k hk hodd j hm x y) T U (decode Q T a) (decode Q U b) = true :=
    AuxiliaryDecision.check_raw_sound (P := QLD.Ty) W (.pauli .X) (.pauli .Z) project V hV hn hs hQ hR
      (Answer.rawProject p Q) (rawPauliCheck k hk hodd j hm x y) T U a b hpa hpb hDP
      (program_auxiliary_check W V hV hn Q R p T U x y a b hab h)
  rcases T with t | ⟨t,w⟩
  · rcases U with u | ⟨u,v⟩
    · have hd := hDP t u rfl rfl
      simp only [AuxiliaryAnswer.decode, AuxiliaryQuotient.check, TypedPredicate.fits,
        AuxiliaryQuotient.directed, Bool.and_true, Bool.true_and]
      by_cases htu : t = u
      · subst u
        have hab := hf.2.2 rfl
        subst b
        simpa using hd
      · simp [htu, hd]
    · exact hcap (by have := valid_aux_length R u v b hf.2.1; omega)
  · exact hcap (by have := valid_aux_length R t w a hf.1; omega)

end MIPRE.Introspection.DecisionKernel
end

end

/- MIPRE.Background.Introspection.DecisionKernelSoundness -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # Kernel soundness in the finite semantic answer alphabet -/

noncomputable section
namespace MIPRE.Introspection.DecisionKernel
open Cost SAT AuxiliaryAnswer
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

def finiteSourcePredicate {n Q R : ℕ} (V : Verifier 7) (hs : V.sampler.dim (2 ^ n) ≤ Q)
    (x y : Fin Q → CL.𝔽₂) (a b : Verifier.Answers R) : Bool :=
  AuxiliaryDecision.sourcePredicate V hs x y a.val b.val

def finitePauliCheck (k : ℕ) (hk : 1 ≤ k) [NeZero k] (hodd : Odd k) (j : ℕ)
    (hm : 2 ^ j ∣ Fintype.card (shoupBinField k hk).carrier) (x y : BitStr)
    (T U : QLD.Ty) : QLD.Answer (shoupBinField k hk).carrier (2 ^ j) 1 →
      QLD.Answer (shoupBinField k hk).carrier (2 ^ j) 1 → Bool :=
  QLD.accepts hm (QLD.PauliBinaryProgram.questionOfBits k hk hodd j T x)
    (QLD.PauliBinaryProgram.questionOfBits k hk hodd j U y)

/-- Accepted raw tuples decode into the actual finite quotient game. Neither
the Pauli field answers nor the original source answers retain an infinite byte alphabet. -/
theorem program_sound (W : ClockedUniversalMachine) {lam n : ℕ}
    (V : Verifier 7) (hV : V.IsBounded lam) (hn : 1 ≤ n)
    (k : ℕ) (hk : 1 ≤ k) [NeZero k] (hodd : Odd k) (j : ℕ) (hj : j ≤ k)
    (hm : 2 ^ j ∣ Fintype.card (shoupBinField k hk).carrier)
    (hs : V.sampler.dim (2 ^ n) ≤ 2 ^ (2 ^ j) * k)
    (hQ : 4 ≤ 2 ^ (2 ^ j) * k) (hR : 3 * ((2 ^ n)^lam) ≤ 2 ^ (2 ^ j) * k)
    (T U : Label) (x y a b : BitStr)
    (h : program W (canonicalInput V lam n (2 ^ (2 ^ j) * k) ((2 ^ n)^lam)
      (unary k,unary j,unary (2 ^ j)) T U x y a b) = true) :
    AuxiliaryQuotient.check (AuxiliaryDecision.padded V hs) (.pauli .X) (.pauli .Z)
      (Answer.pauliProject (shoupSelfDualNormalBasis k hk hodd))
      (finiteSourcePredicate (R := (2 ^ n)^lam) V hs) (finitePauliCheck k hk hodd j hm x y) T U
      (Answer.decode (shoupBinField k hk) (2 ^ j) (2 ^ (2 ^ j) * k) ((2 ^ n)^lam) T a)
      (Answer.decode (shoupBinField k hk) (2 ^ j) (2 ^ (2 ^ j) * k) ((2 ^ n)^lam) U b) = true := by
  let p : PauliSamplerParameters.Parameters := (unary k,unary j,unary (2 ^ j))
  let Q := 2 ^ (2 ^ j) * k
  let R := (2 ^ n)^lam
  change program W (canonicalInput V lam n Q R p T U x y a b) = true at h
  let a₀ := decode Q T a
  let b₀ := decode Q U b
  let a₁ := ParsedAnswer.mapAnswer (bounded R) a₀
  let b₁ := ParsedAnswer.mapAnswer (bounded R) b₀
  have hf := program_auxiliary_facts W V lam n Q R p T U x y a b h
  have ha : payloadBound R a₀ := payloadBound_decode R T a hf.1
  have hb : payloadBound R b₀ := payloadBound_decode R U b hf.2.1
  have hraw := program_raw_quotient_sound W V hV hn k hk hodd j hj hm hs hQ hR T U x y a b h
  have hfinite : AuxiliaryQuotient.check (AuxiliaryDecision.padded V hs) (.pauli .X) (.pauli .Z)
      (Answer.rawProject p Q) (finiteSourcePredicate (R := R) V hs)
      (rawPauliCheck k hk hodd j hm x y) T U a₁ b₁ = true := by
    apply AuxiliaryQuotient.check_mapAnswer (AuxiliaryDecision.padded V hs) (.pauli .X)
      (.pauli .Z) (Answer.rawProject p Q) (AuxiliaryDecision.sourcePredicate V hs)
      (finiteSourcePredicate (R := R) V hs) (bounded R)
      (rawPauliCheck k hk hodd j hm x y) T U a₀ b₀ _ _ hraw
    · intro z w c d hc hd hD
      have hc' : c.length ≤ R := by simpa only [hc, payloadBound] using ha
      have hd' : d.length ≤ R := by simpa only [hd, payloadBound] using hb
      simpa only [finiteSourcePredicate, bounded_val _ hc', bounded_val _ hd'] using hD
    · intro z w c d hc hd hD
      have hc' : c.length ≤ R := by simpa only [hc, payloadBound] using hb
      have hd' : d.length ≤ R := by simpa only [hd, payloadBound] using ha
      simpa only [finiteSourcePredicate, bounded_val _ hc', bounded_val _ hd'] using hD
  apply AuxiliaryQuotient.check_mapPauli (AuxiliaryDecision.padded V hs) (.pauli .X)
    (.pauli .Z) (Answer.rawProject p Q) (Answer.pauliProject (shoupSelfDualNormalBasis k hk hodd))
    (finiteSourcePredicate (R := R) V hs) (Answer.pauliDecode (shoupBinField k hk) (2 ^ j))
    (rawPauliCheck k hk hodd j hm x y) (finitePauliCheck k hk hodd j hm x y)
    T U a₁ b₁ _ _ _ hfinite
  · intro t c ht hT hc
    subst T
    have hac : a = c := ParsedAnswer.pauli.inj hc
    subst c
    have hv := program_leftPauli_valid W V lam n Q R p t U x y a b h
    rcases ht with rfl | rfl
    all_goals exact (Answer.rawProject_pauliDecode k hk hodd j (2 ^ j) _ a hv).symm
  · intro u c hu hU hc
    subst U
    have hbc : b = c := ParsedAnswer.pauli.inj hc
    subst c
    have hv := program_rightPauli_valid W V lam n Q R p T u x y a b h
    rcases hu with rfl | rfl
    all_goals exact (Answer.rawProject_pauliDecode k hk hodd j (2 ^ j) _ b hv).symm
  · intro t u c d _ _ _ _ hD
    exact hD

end MIPRE.Introspection.DecisionKernel
end

end

/- MIPRE.Background.Introspection.DecisionCompilerVerifier -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # The compiled five-level verifier and its complete resource contract -/

noncomputable section
namespace MIPRE.Introspection.DecisionCompiler
open Cost

theorem graphDim_label : CL.Detyping.graphDim DecisionKernel.Label =
    4*(Fintype.card QLD.Ty+2*7+6) := by
  simp only [CL.Detyping.graphDim, CL.Graph.Coord, DecisionKernel.Label,
    Fintype.card_prod, Fintype.card_bool, QuestionType.card]
  omega

def output (c : ℕ) (hc : 1 ≤ c) (he : Even c) (U : ClockedUniversalMachine)
    (source : Prog × Prog) (lam : ℕ) : Verifier 5 where
  sampler := PauliSampler.finalSampler c hc he 7 lam
  decider := decider c U source.1 source.2 lam
  accepts_length n x y a b h := by
    by_cases hz : lam = 0 ∨ n = 0
    · have hh := (accepts_zero c U source.1 source.2 lam n hz x y a b).mp h
      have hzero : lam*n = 0 := by rcases hz with hz | hz <;> simp [hz]
      rw [PauliSampler.finalSampler_dim_zero c hc he 7 lam n hzero, hh.1, hh.2.1]
      exact ⟨rfl,rfl⟩
    · have hh := accepts_positive_bounds c U source.1 source.2
        (by omega : 1 ≤ lam) (by omega : 1 ≤ n) x y a b h
      rw [PauliSampler.finalSampler_dim_pos c hc he 7 lam n (by omega) (by omega),
        PauliSampler.fullSampler_dim]
      simpa only [graphDim_label, PauliSampler.dimension] using
        (show x.length = _ ∧ y.length = _ from ⟨hh.1,hh.2.1⟩)

@[simp] theorem output_sampler (c : ℕ) (hc : 1 ≤ c) (he : Even c)
    (U : ClockedUniversalMachine) (source : Prog × Prog) (lam : ℕ) :
    (output c hc he U source lam).sampler = PauliSampler.finalSampler c hc he 7 lam := rfl

@[simp] theorem output_decider (c : ℕ) (hc : 1 ≤ c) (he : Even c)
    (U : ClockedUniversalMachine) (source : Prog × Prog) (lam : ℕ) :
    (output c hc he U source lam).decider.prog = compute c U (source,lam) := rfl

/-- All compiler inputs and all indices satisfy the pipeline's exact `Within`
contract, with the same fixed exponent also bounding output descriptions. -/
theorem resources_with_cutoff (c : ℕ) (hc : 1 ≤ c) (he : Even c) (U : ClockedUniversalMachine) :
    ∃ C, (∀ source lam n, (output c hc he U source lam).Within n (budget C lam n)) ∧
      (∀ source lam, (output c hc he U source lam).decider.size ≤ C*(lam+1)^C) ∧
      ∀ lam n, cutoffAt c lam n ≤ ansBound C lam n := by
  obtain ⟨Cs,hs⟩ := PauliSampler.finalSampler_uniform_bound c hc he 7
  obtain ⟨Cd,hd⟩ := time_bound hc U
  obtain ⟨Ca,ha⟩ := cutoffAt_ansBound hc
  obtain ⟨Cl,_,hl⟩ := compute_size c U
  let C := Cs+Cd+Ca+Cl
  have hCs : Cs ≤ C := by dsimp [C]; omega
  have hCd : Cd ≤ C := by dsimp [C]; omega
  have hCa : Ca ≤ C := by dsimp [C]; omega
  have hCl : Cl ≤ C := by dsimp [C]; omega
  have hpow (lam n : ℕ) {i : ℕ} (hi : i ≤ C) : (lam*n+1)^i ≤ (lam*n+1)^C :=
    Nat.pow_le_pow_right (by omega) hi
  have hans (lam n : ℕ) {i : ℕ} (hi : i ≤ C) : ansBound i lam n ≤ ansBound C lam n :=
    Nat.pow_le_pow_right (by decide) (hpow lam n hi)
  refine ⟨C,?_,?_,?_⟩
  · rintro ⟨S,D⟩ lam n
    obtain ⟨hst,hsd⟩ := hs lam n
    refine ⟨hst.mono (hpow lam n hCs) hCs,hsd.trans (hpow lam n hCs),
      (hd S D lam n).mono (hans lam n hCd) hCd,?_⟩
    intro x y a b hlong haccept
    change ansBound C lam n < a.length ∨ ansBound C lam n < b.length at hlong
    have hcut := accepts_cutoff c U S D lam n x y a b haccept
    have hbound := (ha lam n).trans (hans lam n hCa)
    rcases hlong with hlong | hlong <;> omega
  · rintro ⟨S,D⟩ lam
    exact (hl S D lam).trans (Nat.mul_le_mul hCl (Nat.pow_le_pow_right (by omega) hCl))
  · intro lam n
    exact (ha lam n).trans (hans lam n hCa)

end MIPRE.Introspection.DecisionCompiler

end
end

/- MIPRE.Background.Introspection.DecisionKernelGameInterface -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # Identification of the kernel's finite semantics with the explicit game -/

noncomputable section
namespace MIPRE.Introspection.DecisionKernel
open Cost SAT
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

theorem finitePauliCheck_toBits (k : ℕ) (hk : 1 ≤ k) [NeZero k] (hodd : Odd k)
    (j : ℕ) (hm : 2 ^ j ∣ Fintype.card (shoupBinField k hk).carrier)
    (x y : Fin ((3 * 2 ^ j + 3) * k) → CL.𝔽₂) (T U : QLD.Ty) :
    finitePauliCheck k hk hodd j hm (CL.toBits x) (CL.toBits y) T U =
      ExplicitGame.pauliCheck (d := 1) hm
        (QLD.PauliCL.ExplicitSeed.seedPermutation (shoupBinField k hk))
        (shoupSelfDualNormalBasis k hk hodd) T U x y := by
  simp only [finitePauliCheck, QLD.PauliBinaryProgram.questionOfBits, CL.ofBits_toBits]
  rfl

theorem pauliProject_eq_numbered {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F] {m k : ℕ} (basis : Module.Basis (Fin k) (ZMod 2) F)
    (a : QLD.Answer F m 1) :
    Answer.pauliProject basis a = fun i => BinaryComplete.project basis a
      ((QLD.PauliFullAnswerProgram.registerNumbering m k).symm i) := by
  cases a <;> rfl

/-- Raw kernel acceptance gives the exact finite game used by the source
soundness theorem, including the executable full-register numbering. -/
theorem program_sound_numbered (W : ClockedUniversalMachine) {lam n : ℕ}
    (V : Verifier 7) (hV : V.IsBounded lam) (hn : 1 ≤ n)
    (k : ℕ) (hk : 1 ≤ k) [NeZero k] (hodd : Odd k) (j : ℕ) (hj : j ≤ k)
    (hm : 2 ^ j ∣ Fintype.card (shoupBinField k hk).carrier)
    (hs : V.sampler.dim (2 ^ n) ≤ 2 ^ (2 ^ j) * k)
    (hQ : 4 ≤ 2 ^ (2 ^ j) * k) (hR : 3 * ((2 ^ n)^lam) ≤ 2 ^ (2 ^ j) * k)
    (χ : (shoupBinField k hk).carrier → Fin (2 ^ j))
    (T U : Label) (x y : Fin ((3 * 2 ^ j + 3) * k) → CL.𝔽₂) (a b : BitStr)
    (h : program W (canonicalInput V lam n (2 ^ (2 ^ j) * k) ((2 ^ n)^lam)
      (unary k,unary j,unary (2 ^ j)) T U (CL.toBits x) (CL.toBits y) a b) = true) :
    (NumberedComplete.game (d := 1)
      (QLD.PauliFullAnswerProgram.registerNumbering (2 ^ j) k).symm
      (AuxiliaryDecision.padded V hs) (finiteSourcePredicate (R := (2 ^ n)^lam) V hs)
      hm (shoupSelfDualNormalBasis k hk hodd) χ
      (QLD.PauliCL.ExplicitSeed.seedPermutation (shoupBinField k hk))).D (T,x) (U,y)
      (Answer.decode (shoupBinField k hk) (2 ^ j) (2 ^ (2 ^ j) * k) ((2 ^ n)^lam) T a)
      (Answer.decode (shoupBinField k hk) (2 ^ j) (2 ^ (2 ^ j) * k) ((2 ^ n)^lam) U b) = true := by
  have hh := program_sound W V hV hn k hk hodd j hj hm hs hQ hR T U
    (CL.toBits x) (CL.toBits y) a b h
  have hp : Answer.pauliProject (shoupSelfDualNormalBasis k hk hodd) =
      NumberedComplete.project (d := 1)
        (QLD.PauliFullAnswerProgram.registerNumbering (2 ^ j) k).symm
        (shoupSelfDualNormalBasis k hk hodd) := by
    funext a
    exact pauliProject_eq_numbered _ a
  have hDP : finitePauliCheck k hk hodd j hm (CL.toBits x) (CL.toBits y) =
      fun T U => ExplicitGame.pauliCheck (d := 1) hm
        (QLD.PauliCL.ExplicitSeed.seedPermutation (shoupBinField k hk))
        (shoupSelfDualNormalBasis k hk hodd) T U x y := by
    funext T U
    exact finitePauliCheck_toBits k hk hodd j hm x y T U
  rw [hp,hDP] at hh
  exact hh

end MIPRE.Introspection.DecisionKernel
end

end

/- MIPRE.Background.Introspection.AmbientVerifierTransport -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/





section

/-! # The compiled verifier and its finite detyping game

The compiler shares its resource preparation between the graph router and the
typed decision kernel. Its acceptance agrees with the generic detyping compiler
at each positive index. The sampler wrapper preserves the CL presentations there.
-/

noncomputable section
namespace MIPRE.Introspection.DecisionCompiler
open Cost CL CL.Detyping CL.Detyping.Program
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

/-- A reference cutoff can be constant because comparison is at one index. -/
def constantCutoff (B : ℕ) : CutoffProgram where
  inner _ := B
  outer _ := B
  prog := Prog.const (encode (B,B))
  closed := trivial
  runs _ := ⟨_,Cost.Eval.const _ _⟩

def extendedSampler (c : ℕ) (hc : 1 ≤ c) (he : Even c) (lam : ℕ) :=
  Introspection.typedSampler 7 (PauliSampler.sampler c hc he lam)

/-- The generic detyping verifier with the same positive-index predicate. -/
def reference (c : ℕ) (hc : 1 ≤ c) (he : Even c) (U : ClockedUniversalMachine)
    (source : Prog × Prog) (lam n : ℕ) : Verifier 5 :=
  DeciderProgram.verifier graph (extendedSampler c hc he lam)
    (typedDecider c U (SourceDescriptionCompiler.clamp (source,lam)))
    (constantCutoff (answerBound (SourceCompiler.registerBits c lam n)
      (SourceCompiler.originalBound lam n))) (by decide) (typedDecider_total c U _)

set_option maxHeartbeats 600000 in
/-- Sharing preparation changes no positive-index acceptance decision. -/
theorem accepts_reference (c : ℕ) (hc : 1 ≤ c) (he : Even c) (U : ClockedUniversalMachine)
    (source : Prog × Prog) {lam n : ℕ} (hl : 1 ≤ lam) (hn : 1 ≤ n)
    (x y a b : BitStr) :
    (output c hc he U source lam).decider.Accepts n x y a b ↔
      (reference c hc he U source lam n).decider.Accepts n x y a b := by
  change (decider c U source.1 source.2 lam).Accepts n x y a b ↔ _
  rw [accepts_positive c U source.1 source.2 hl hn]
  have hi : ClockSimulation.indexReader (encode (n,x,y,a,b)) = n := readNat_encode n
  dsimp only [DecisionPreparation.kernelInput]
  have hM : (SourceDescriptionCompiler.clamp (source,lam)).2 = lam := rfl
  rw [hi,hM,untypedKernel_iff]
  change _ ↔ (DeciderProgram.decider graph (extendedSampler c hc he lam)
    (typedDecider c U (SourceDescriptionCompiler.clamp (source,lam)))
    (constantCutoff (answerBound (SourceCompiler.registerBits c lam n)
      (SourceCompiler.originalBound lam n)))).Accepts n x y a b
  rw [DeciderProgram.accepts_iff _ _ _ _ (typedDecider_total c U _)]
  simp only [PauliSamplerParameters.parameters, length_unary]
  change (_ ∧ _ ∧ _ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _ ∧ _ ∧ _)
  constructor
  · rintro ⟨hx,hy,ha,hb,h⟩
    refine ⟨hx,hy,ha,hb,?_⟩
    cases hedge : DeciderProgram.selectedEdge graph (graphOfBits x) (graphOfBits y) with
    | none => trivial
    | some uv =>
      simp only [hedge] at h ⊢
      refine ⟨ha,hb,?_⟩
      rw [typedDecider_accepts]
      dsimp only [DecisionPreparation.kernelInput]
      rw [show ClockSimulation.indexReader (encode (n,uv.1,x.drop (graphDim DecisionKernel.Label),
        uv.2,y.drop (graphDim DecisionKernel.Label),a,b)) = n from readNat_encode n,hM]
      exact h
  · rintro ⟨hx,hy,ha,hb,h⟩
    refine ⟨hx,hy,ha,hb,?_⟩
    cases hedge : DeciderProgram.selectedEdge graph (graphOfBits x) (graphOfBits y) with
    | none => trivial
    | some uv =>
      simp only [hedge] at h ⊢
      rcases h with ⟨_,_,hh⟩
      rw [typedDecider_accepts] at hh
      dsimp only [DecisionPreparation.kernelInput] at hh
      rw [show ClockSimulation.indexReader (encode (n,uv.1,x.drop (graphDim DecisionKernel.Label),
        uv.2,y.drop (graphDim DecisionKernel.Label),a,b)) = n from readNat_encode n,hM] at hh
      exact hh

theorem samplerAgreement_reference (c : ℕ) (hc : 1 ≤ c) (he : Even c)
    (U : ClockedUniversalMachine) (source : Prog × Prog) {lam n : ℕ}
    (hl : 1 ≤ lam) (hn : 1 ≤ n) :
    Verifier.SamplerAgreement (output c hc he U source lam) (reference c hc he U source lam n) n := by
  refine ⟨?_,fun w => ?_⟩
  · exact PauliSampler.finalSampler_dim_pos c hc he 7 lam n (by omega) (by omega)
  · exact PauliSampler.finalSampler_cl_pos c hc he 7 lam n (by omega) (by omega) w

/-- The output verifier and the reference verifier have the same value at a positive index, in
every value model. -/
theorem val_reference (ω : ValueModel) (c : ℕ) (hc : 1 ≤ c) (he : Even c)
    (U : ClockedUniversalMachine) (source : Prog × Prog) {lam n : ℕ}
    (hl : 1 ≤ lam) (hn : 1 ≤ n) (B : ℕ) :
    (output c hc he U source lam).val ω n B = (reference c hc he U source lam n).val ω n B :=
  Verifier.val_congr_at ω (samplerAgreement_reference c hc he U source hl hn)
    (accepts_reference c hc he U source hl hn)

theorem hasPerfectPCC_reference (c : ℕ) (hc : 1 ≤ c) (he : Even c)
    (U : ClockedUniversalMachine) (source : Prog × Prog) {lam n : ℕ}
    (hl : 1 ≤ lam) (hn : 1 ≤ n) (B : ℕ) :
    (output c hc he U source lam).HasPerfectPCC n B ↔
      (reference c hc he U source lam n).HasPerfectPCC n B :=
  Verifier.hasPerfectPCC_congr_at (samplerAgreement_reference c hc he U source hl hn)
    (accepts_reference c hc he U source hl hn)

/-- Empty questions allow the constant empty-answer PCC strategy. -/
theorem hasPerfectPCC_zero (c : ℕ) (hc : 1 ≤ c) (he : Even c)
    (U : ClockedUniversalMachine) (source : Prog × Prog) (lam n B : ℕ)
    (hz : lam = 0 ∨ n = 0) : (output c hc he U source lam).HasPerfectPCC n B := by
  apply Verifier.hasPerfectPCC_of_accepts_diagonal _ ⟨[],Nat.zero_le B⟩
  intro x y
  apply (accepts_zero c U source.1 source.2 lam n hz _ _ [] []).mpr
  have hd : (output c hc he U source lam).sampler.dim n = 0 :=
    PauliSampler.finalSampler_dim_zero c hc he 7 lam n (by rcases hz with h | h <;> simp [h])
  have hx : (toBits x).length = 0 := (length_toBits x).trans hd
  have hy : (toBits y).length = 0 := (length_toBits y).trans hd
  exact ⟨List.length_eq_zero_iff.mp hx,List.length_eq_zero_iff.mp hy,by simp,by simp⟩

end MIPRE.Introspection.DecisionCompiler

end
end



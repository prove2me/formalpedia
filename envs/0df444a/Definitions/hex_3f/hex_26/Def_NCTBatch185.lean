-- Prove2me | Definitions.hex_3f.hex_26.Def_NCTBatch185
-- name    : NCTBatch185
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:42:47.731555+00:00
-- url     : https://prove2.me/theorems/3f26e8ab-c651-56b7-8ecd-3b23ef7227d1
-- title:
--   The honest Pauli registers and their sampler
-- statement:
--   A register layout and a bounded sampler specify the Pauli questions. The honest parsed strategy supplies their answers, and error bounds compare the strategy before and after extending the registers.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Foundations/Introspection/SamplerCost.lean
--   Companion modules in the same revision include MIPRE.Foundations.Introspection.HonestPauliRegister, MIPRE.Foundations.Introspection.AdaptiveXSplit, MIPRE.Foundations.Introspection.Sampler, MIPRE.Foundations.Introspection.RegisteredExtensionErrors, MIPRE.Foundations.Introspection.HonestParsed.

import Definitions.hex_ea.hex_fd.Def_NCTBatch168
import Definitions.hex_c0.hex_92.Def_NCTBatch174

/- MIPRE.Foundations.Introspection.HonestPauliRegister -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # The first honest Hide measurement in the full Pauli register

The recursive construction uses the subtype of the active register as its
basis. At the full register this is precisely the ordinary Pauli-X coarse
measurement, after the explicit computational-basis relabelling.
-/

noncomputable section

namespace MIPRE.Introspection.Honest

open Finset Matrix Classical Weyl
set_option linter.unusedSectionVars false

variable {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  [Fintype ι] [DecidableEq ι] {ℓ : ℕ}

def univIndex : ↥(Finset.univ : Finset ι) ≃ ι where
  toFun := Subtype.val
  invFun i := ⟨i, Finset.mem_univ i⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem trDot_univRestriction (x y : ι → F) :
    trDot (univRestriction x) (univRestriction y) = trDot x y := by
  unfold trDot
  congr 1
  exact Equiv.sum_comp univIndex (fun i => x i * y i)

theorem pauliX_univRestriction (z : ι → F) :
    registerOp univRestriction (proj wX (univRestriction z)) = proj wX z := by
  have hc := Fintype.card_congr (univRestriction (F := F) (ι := ι))
  ext x y
  simp only [registerOp_apply, pauliX_entry, ← hc]
  change _ * sgn (trDot (univRestriction (x + y)) (univRestriction z)) = _
  rw [trDot_univRestriction]

/-- The zero-stage recursive Hide PVM is exactly the ordinary full-register X coarsening. -/
theorem hideOp_zero_eq_firstHideOp (P : CL.CLFun F ι ℓ)
    (h : P.SupportedOn Finset.univ) (a : HideLabel F ι) :
    hideOp P 0 h a = firstHideOp P a := by
  simp only [hideOp, hideRegister_zero, stopHide, firstHideOp, synOf]
  ext x y
  simp only [registerOp_apply, Matrix.sum_apply, Finset.sum_filter]
  symm
  apply Fintype.sum_equiv (univRestriction (F := F) (ι := ι))
  intro z
  simp only [stopHideAnswer, insertRegister_univ]
  by_cases hz : firstHideAnswer P z = a
  · simp only [hz, if_true]
    exact (congrArg (fun M => M x y) (pauliX_univRestriction z)).symm
  · simp [hz]

theorem pauliX_hideOp_zero_commute (P : CL.CLFun F ι ℓ)
    (h : P.SupportedOn Finset.univ) (x : ι → F) (a : HideLabel F ι) :
    Commute (proj wX x) (hideOp P 0 h a) := by
  rw [hideOp_zero_eq_firstHideOp]
  exact pauli_firstHide_commute P x a

theorem pauliX_hideOp_zero_reject (P : CL.CLFun F ι ℓ)
    (h : P.SupportedOn Finset.univ) (x : ι → F) (a : HideLabel F ι)
    (hr : ¬ CLChecks.hidingPauli P x a) : proj wX x * hideOp P 0 h a = 0 := by
  rw [hideOp_zero_eq_firstHideOp]
  exact firstHide_reject_zero P x a hr

end MIPRE.Introspection.Honest

end
end

/- MIPRE.Foundations.Introspection.AdaptiveXSplit -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # Exact Pauli-X readouts under adaptive coordinate splits -/

noncomputable section
namespace MIPRE.Introspection.Honest
open Finset Matrix Classical Weyl
open scoped Kronecker
set_option linter.unusedSectionVars false

variable {F I J K Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
  [Fintype Y] [DecidableEq Y]

theorem matrix_ite_entry_xsplit {I J : Type*} (p : Prop) [Decidable p]
    (M N : Matrix I J ℂ) (i : I) (j : J) :
    (if p then M else N) i j = if p then M i j else N i j := by
  by_cases h : p <;> simp [h]

/-- A spectral readout depending only on the second coordinate factor acts
as identity on the first one. The split of each X projector is explicit. -/
theorem synX_split_second
    (e : (I → F) ≃ (J → F) × (K → F))
    (he : ∀ z, proj wX z = registerOp e (proj wX (e z).1 ⊗ₖ proj wX (e z).2))
    (f : (K → F) → Y) (y : Y) :
    synOf wX (fun z => f (e z).2) y = registerOp e
      ((1 : Matrix (J → F) (J → F) ℂ) ⊗ₖ synOf wX f y) := by
  ext x x'
  simp only [synOf, Matrix.sum_apply, Finset.sum_filter, registerOp_apply,
    Matrix.kroneckerMap_apply, matrix_ite_entry_xsplit, Matrix.zero_apply]
  calc
    _ = ∑ p : (J → F) × (K → F),
        if f p.2 = y then proj wX p.1 (e x).1 (e x').1 * proj wX p.2 (e x).2 (e x').2 else 0 := by
      apply Fintype.sum_equiv e
      intro z
      rw [he z]
      rfl
    _ = _ := by
      rw [Fintype.sum_prod_type]
      have ht (a : J → F) (b : K → F) :
          (if f b = y then proj wX a (e x).1 (e x').1 * proj wX b (e x).2 (e x').2 else 0) =
          proj wX a (e x).1 (e x').1 * (if f b = y then proj wX b (e x).2 (e x').2 else 0) := by
        by_cases h : f b = y <;> simp [h]
      simp_rw [ht, ← Finset.mul_sum, ← Finset.sum_mul]
      have hs := congrArg (fun M : Matrix (J → F) (J → F) ℂ => M (e x).1 (e x').1)
        (sum_proj (w := wX) isWeylFamily_wX)
      simp only [Matrix.sum_apply] at hs
      rw [hs]

theorem synX_split_first
    (e : (I → F) ≃ (J → F) × (K → F))
    (he : ∀ z, proj wX z = registerOp e (proj wX (e z).1 ⊗ₖ proj wX (e z).2))
    (f : (J → F) → Y) (y : Y) :
    synOf wX (fun z => f (e z).1) y = registerOp e
      (synOf wX f y ⊗ₖ (1 : Matrix (K → F) (K → F) ℂ)) := by
  let e' := e.trans (Equiv.prodComm (J → F) (K → F))
  have he' (z : I → F) : proj wX z =
      registerOp e' (proj wX (e' z).1 ⊗ₖ proj wX (e' z).2) := by
    rw [he z]
    ext x x'
    simp only [registerOp_apply, Matrix.kroneckerMap_apply, e', Equiv.trans_apply,
      Equiv.prodComm_apply]
    exact mul_comm _ _
  have hh : synOf wX (fun z => f (e z).1) y = registerOp e'
      ((1 : Matrix (K → F) (K → F) ℂ) ⊗ₖ synOf wX f y) :=
    synX_split_second e' he' f y
  rw [hh]
  ext x x'
  simp only [registerOp_apply, Matrix.kroneckerMap_apply, e', Equiv.trans_apply,
    Equiv.prodComm_apply]
  exact mul_comm _ _

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def ambientIndexSplit (V : Finset ι) : ι ≃ V ⊕ ↥(Vᶜ) where
  toFun i := if hi : i ∈ V then .inl ⟨i,hi⟩ else .inr ⟨i,mem_compl.mpr hi⟩
  invFun z := match z with | .inl i => i | .inr i => i
  left_inv i := by by_cases hi : i ∈ V <;> simp [hi]
  right_inv z := by
    cases z with
    | inl i => simp only [dif_pos i.property]
    | inr i => simp only [dif_neg (mem_compl.mp i.property)]

theorem trDot_ambientSplit (V : Finset ι) (x y : ι → F) :
    trDot x y = trDot (ambientSplit V x).1 (ambientSplit V y).1 +
      trDot (ambientSplit V x).2 (ambientSplit V y).2 := by
  unfold trDot
  rw [← map_add]
  congr 1
  have he := Equiv.sum_comp (ambientIndexSplit V).symm (fun i : ι => x i * y i)
  rw [Fintype.sum_sum_type] at he
  exact he.symm

theorem pauliX_ambientSplit (V : Finset ι) (x : ι → F) :
    proj wX x = registerOp (ambientSplit V)
      (proj wX (ambientSplit V x).1 ⊗ₖ proj wX (ambientSplit V x).2) :=
  pauliX_split (ambientSplit V) (fun _ _ => rfl) (trDot_ambientSplit V) x

theorem insertRegister_ambientSplit_snd (V : Finset ι) (x : ι → F) :
    insertRegister Vᶜ (ambientSplit V x).2 = CL.proj Vᶜ x := by
  ext i
  simp [insertRegister, ambientSplit, CL.proj_apply]

/-- The selected dual readout has no action on preceding prefix registers. -/
theorem dualReadout_prefix_split {ℓ : ℕ} (P : CL.CLFun F ι ℓ)
    (h : P.SupportedOn univ) (k : ℕ) (y yp : ι → F) :
    synOf wX (CLChecks.dualReadout P k y) yp =
      registerOp (ambientSplit (CLChecks.prefixRegister P k y))
        ((1 : Matrix (CLChecks.prefixRegister P k y → F) _ ℂ) ⊗ₖ
          synOf wX (fun x : ↥((CLChecks.prefixRegister P k y)ᶜ) → F =>
            CLChecks.dualReadout P k y (insertRegister (CLChecks.prefixRegister P k y)ᶜ x)) yp) := by
  have hf (x : ι → F) : CLChecks.dualReadout P k y x =
      CLChecks.dualReadout P k y (insertRegister (CLChecks.prefixRegister P k y)ᶜ
        (ambientSplit (CLChecks.prefixRegister P k y) x).2) := by
    rw [insertRegister_ambientSplit_snd, CLChecks.dualReadout_proj_compl_prefix h]
  conv_lhs => arg 2; ext x; rw [hf x]
  exact synX_split_second (ambientSplit (CLChecks.prefixRegister P k y))
    (pauliX_ambientSplit (F := F) (CLChecks.prefixRegister P k y))
    (fun x => CLChecks.dualReadout P k y (insertRegister (CLChecks.prefixRegister P k y)ᶜ x)) yp

/-- The dual readout at any later stage ignores the first register. -/
theorem dualReadout_tail_split {ℓ : ℕ} {S V : Finset ι} (L : CL.RegLinear F S)
    (next : (ι → F) → CL.CLFun F ι ℓ)
    (h : (CL.CLFun.cons S L next).SupportedOn V) (k : ℕ) (y yp : ι → F) :
    synOf wX (fun x : V → F => CLChecks.dualReadout (.cons S L next) (k+1) y
      (insertRegister V x)) yp =
      registerOp (coordinateSplit S V h.1)
        ((1 : Matrix (Fin (Fintype.card S) → F) _ ℂ) ⊗ₖ
          synOf wX (fun x : ↥(V \ S) → F =>
            CLChecks.dualReadout (next (CL.proj S y)) k (CL.proj Sᶜ y)
              (insertRegister (V \ S) x)) yp) := by
  have hf (x : V → F) : CLChecks.dualReadout (.cons S L next) (k+1) y
      (insertRegister V x) =
      CLChecks.dualReadout (next (CL.proj S y)) k (CL.proj Sᶜ y)
        (insertRegister (V \ S) (coordinateSplit S V h.1 x).2) := by
    simp only [CLChecks.dualReadout, ← tail_insertRegister S V h.1]
    apply CLChecks.dualReadout_congr (h.2 _)
    intro i hi
    have hiS := (mem_sdiff.mp hi).2
    simp [CL.proj_apply, hiS]
  simp_rw [hf]
  exact synX_split_second (coordinateSplit S V h.1) (pauliX_coordinateSplit (F := F) S V h.1)
    (fun x => CLChecks.dualReadout (next (CL.proj S y)) k (CL.proj Sᶜ y)
      (insertRegister (V \ S) x)) yp

end MIPRE.Introspection.Honest

end
end

/- MIPRE.Foundations.Introspection.Sampler -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # The actual typed introspection sampler

An executable three-level Pauli sampler extends to the complete introspection
type set. Pauli presentations are retained, and every auxiliary type uses the
zero presentation with a full first factor. The program satisfies every query
clause and halts on arbitrary encoded inputs.
-/

noncomputable section

namespace MIPRE.Introspection

open Cost CL CL.Detyping CL.Detyping.Program SamplerProgram

theorem pad_length (b : Bool) {l : BitStr} {s : ℕ} (h : l.length = s) :
    pad b l = List.replicate s b := by simp [pad, List.map_const', h]

theorem indicatorBits_univ (s : ℕ) :
    indicatorBits (Finset.univ : Finset (Fin s)) = List.replicate s true := by
  simp [indicatorBits]

theorem indicatorBits_empty (s : ℕ) :
    indicatorBits (∅ : Finset (Fin s)) = List.replicate s false := by
  simp [indicatorBits]

variable {P : Type*} [SizedEncoding P]

/-- The typed introspection sampler, constructed from the executable Pauli sampler. -/
def typedSampler (ℓ : ℕ) (S : TypedSampler 3 P) : TypedSampler 3 (QuestionType P ℓ) where
  prog := SamplerProgram.prog S
  closed := prog_closed S
  dim := S.dim
  cl n w := TypedPresentation.family (S.cl n w)
  cl_exactlyOn n w := TypedPresentation.family_exactlyOn _ (S.cl_exactlyOn n w)
  runs_dimension n := by
    obtain ⟨time, hr⟩ := S.runs_dimension n
    exact prog_run_call S _ _ _ time (route_dimension (P := QuestionType P ℓ) n) hr
  runs_marginal n w t j z hj hj' hz := by
    cases t with
    | inl p =>
      obtain ⟨time, hr⟩ := S.runs_marginal n w p j z hj hj' hz
      exact prog_run_call S _ _ _ time (route_pauli ℓ n p (.marginal w j z)) hr
    | inr t =>
      rcases t with ⟨t, role⟩
      rw [TypedPresentation.marginal_aux, toBits_zero]
      apply prog_run_direct S
      rw [route_aux]
      simp only [auxResult, Sampler.Query.toTuple, show ¬(1 : ℕ) = 2 by omega,
        show ¬(1 : ℕ) = 3 by omega, ↓reduceIte, pad_length false hz]
  runs_linear n w t j u y hj hj' hu hy := by
    cases t with
    | inl p =>
      obtain ⟨time, hr⟩ := S.runs_linear n w p j u y hj hj' hu hy
      exact prog_run_call S _ _ _ time (route_pauli ℓ n p (.linear w j u y)) hr
    | inr t =>
      rcases t with ⟨t, role⟩
      rw [TypedPresentation.linear_aux]
      simp only [LinearMap.zero_apply, toBits_zero]
      apply prog_run_direct S
      rw [route_aux]
      simp only [auxResult, Sampler.Query.toTuple, ↓reduceIte, pad_length false hy]
  runs_factor n w t j u hj hj' hu := by
    have huLen : u.length = S.dim n := by
      obtain ⟨x, rfl⟩ := hu
      exact length_toBits _
    cases t with
    | inl p =>
      obtain ⟨time, hr⟩ := S.runs_factor n w p j u hj hj' hu
      exact prog_run_call S _ _ _ time (route_pauli ℓ n p (.factor w j u)) hr
    | inr t =>
      rcases t with ⟨t, role⟩
      rw [TypedPresentation.factor_aux]
      by_cases hj1 : j = 1
      · have hz : j - 1 = 0 := by omega
        simp only [hz, ↓reduceIte, indicatorBits_univ]
        apply prog_run_direct S
        rw [route_aux]
        simp only [auxResult, Sampler.Query.toTuple, show ¬(3 : ℕ) = 2 by omega,
          ↓reduceIte, hj1, decide_true, pad_length true huLen]
      · have hz : j - 1 ≠ 0 := by omega
        simp only [hz, ↓reduceIte, indicatorBits_empty]
        apply prog_run_direct S
        rw [route_aux]
        simp only [auxResult, Sampler.Query.toTuple, show ¬(3 : ℕ) = 2 by omega,
          ↓reduceIte, hj1, decide_false, pad_length false huLen]
  halts := prog_halts S

theorem typedSampler_dim (ℓ : ℕ) (S : TypedSampler 3 P) (n : ℕ) :
    (typedSampler ℓ S).dim n = S.dim n := rfl

theorem typedSampler_cl (ℓ : ℕ) (S : TypedSampler 3 P) (n : ℕ) (w : Player) :
    (typedSampler ℓ S).cl n w = TypedPresentation.family (S.cl n w) := rfl

/-- The executable extension does not depend on the number of hiding types. -/
theorem typedSampler_prog_independent (ℓ ℓ' : ℕ) (S : TypedSampler 3 P) :
    (typedSampler ℓ S).prog = (typedSampler ℓ' S).prog := rfl

section Detyped

variable [Fintype P] [DecidableEq P]

/-- The executable five-level introspection sampler after graph detyping. -/
def detypedSampler (E : P → P → Bool) (X Z : P) (ℓ : ℕ) (S : TypedSampler 3 P) : CL.Sampler 5 :=
  Detyping.sampler (TypeGraph.Adj E X Z) (typedSampler ℓ S) (by decide)

theorem detypedSampler_dim (E : P → P → Bool) (X Z : P) (ℓ : ℕ) (S : TypedSampler 3 P) (n : ℕ) :
    (detypedSampler E X Z ℓ S).dim n = 4 * (Fintype.card P + 2 * ℓ + 6) + S.dim n := by
  rw [detypedSampler, Detyping.sampler_dim, QuestionType.card, typedSampler_dim]

/-- The final sampler's presentations are exactly the detyped typed family. -/
theorem detypedSampler_cl (E : P → P → Bool) (X Z : P) (ℓ : ℕ) (S : TypedSampler 3 P)
    (n : ℕ) (w : Player) :
    (detypedSampler E X Z ℓ S).cl n w =
      Detyping.numbered (TypeGraph.Adj E X Z) w
        (TypedPresentation.family (ℓ := ℓ) (S.cl n w)) := rfl

end Detyped

end MIPRE.Introspection

end
end

/- MIPRE.Foundations.Introspection.RegisteredExtensionErrors -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # Exact error transport through a registered auxiliary extension

Only an auxiliary register in a fixed pure state is added. The EPR register
and Bob's operators remain unchanged. All identities hold for arbitrary
operators and auxiliary states, without normalization or projectivity.

Stated in a bipartite model (Phase 4 of `planning/mipco-track.md`): the auxiliary register in its
fixed state is the first player's one-sided ancilla `Ξ.expandA t₀`, and the registered extension
is the local isometry `registeredExtend Ξ t₀` from the register model `Ξ.reg I` into
`(Ξ.expandA t₀).reg I`: the inert embedding `BipartiteModel.inertA`, an old operator `M` becoming
`M ⊗ 1`, followed by the reassociation `regExchange`. It carries the state to the state, so every
error is transported exactly (`LocalIsometry.stateSqNorm_of_W_ψ`, `xSqNorm_of_W_ψ`,
`bornProb_of_W_ψ`). The extended operator `registeredExtendOp M` is its `ΦA`, the extended
measurement `registeredExtendPOVM M` the old one pushed forward along it, and Bob's operators are
unchanged. A relabelling of the local coordinates is `BipartiteModel.relabel`.
-/

noncomputable section
namespace MIPRE.Introspection

open Finset Matrix Classical
set_option linter.unusedSectionVars false

section Raw

variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] (Ψ : BipartiteModel 𝒞 𝒜 ℬ)
variable {T α β α' β' : Type*} [Fintype T] [DecidableEq T]
  [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Fintype α'] [DecidableEq α'] [Fintype β'] [DecidableEq β']

end Raw

variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] (Ξ : BipartiteModel 𝒞 𝒜 ℬ)
variable {I T A B : Type*} [Fintype I] [DecidableEq I] [Fintype T] [DecidableEq T]
  [Fintype A] [Fintype B] [DecidableEq B]

/-- Extend an old operator by identity, then absorb the new register into
Alice's auxiliary factor. -/
def registeredExtendOp (M : Matrix I I 𝒜) : Matrix I I (Matrix T T 𝒜) :=
  BipartiteModel.layerSwap (diagonal fun _ : T => M)

/-- The extension is the `⋆`-homomorphism `M ↦ M ⊗ 1` followed by the exchange of the layers. -/
theorem registeredExtendOp_eq (M : Matrix I I 𝒜) :
    registeredExtendOp (T := T) M = (BipartiteModel.layerSwap.comp diagHom) M := rfl

theorem registeredExtendOp_apply (M : Matrix I I 𝒜) (i j : I) :
    registeredExtendOp (T := T) M i j = diagonal fun _ => M i j := by
  ext t t'
  by_cases h : t = t'
  · subst h
    simp only [registeredExtendOp, BipartiteModel.layerSwap_apply, diagonal_apply_eq]
  · simp only [registeredExtendOp, BipartiteModel.layerSwap_apply, diagonal_apply_ne _ h,
      Matrix.zero_apply]

@[simp] theorem registeredExtendOp_zero :
    registeredExtendOp (I := I) (T := T) (0 : Matrix I I 𝒜) = 0 := by
  rw [registeredExtendOp_eq, map_zero]

theorem registeredExtendOp_sub (M N : Matrix I I 𝒜) :
    registeredExtendOp (T := T) (M - N) = registeredExtendOp M - registeredExtendOp N := by
  simp only [registeredExtendOp_eq, map_sub]

/-- Every ideal acting on the original register is literally the same
ideal tensored with the enlarged auxiliary identity. -/
theorem registeredExtendOp_aOp (P : Matrix I I ℂ) :
    registeredExtendOp (T := T) (smulKron (1 : 𝒜) P) = smulKron 1 P := by
  ext i j t t'
  rw [registeredExtendOp_apply, smulKron_apply, smulKron_apply, Matrix.smul_apply]
  by_cases h : t = t'
  · subst h
    rw [diagonal_apply_eq, one_apply_eq]
  · rw [diagonal_apply_ne _ h, one_apply_ne h, smul_zero]

/-! ## The registered extension as a local isometry -/

/-- **The registered extension**: the register model into the register model of the one-sided
extension, the inert embedding of the fresh ancilla followed by its exchange with the register.
The first player's operator `M` becomes `registeredExtendOp M`, the second player's are
unchanged. -/
def registeredExtend (t₀ : T) : BipartiteModel.LocalIsometry (Ξ.reg I) ((Ξ.expandA t₀).reg I) :=
  (regExchange Ξ t₀).comp ((Ξ.reg I).inertA t₀)

@[simp]
theorem registeredExtend_ΦA (t₀ : T) (M : Matrix I I 𝒜) :
    (registeredExtend Ξ t₀).ΦA M = registeredExtendOp M := rfl

@[simp]
theorem registeredExtend_ΦB (t₀ : T) (N : Matrix I I ℬ) : (registeredExtend Ξ t₀).ΦB N = N :=
  rfl

/-- The registered extension carries the state to the state. -/
theorem registeredExtend_W_ψ (t₀ : T) :
    (registeredExtend (I := I) Ξ t₀).W (Ξ.reg I).ψ = ((Ξ.expandA t₀).reg I).ψ :=
  BipartiteModel.LocalIsometry.comp_W_ψ ((Ξ.reg I).inertA_W_ψ t₀)
    (Ξ.exchange_W_ψ t₀ (registerEPR I))

theorem stateSqNorm_registeredExtendOp (t₀ : T) (M : Matrix I I 𝒜) :
    ((Ξ.expandA t₀).reg I).stateSqNorm (registeredExtendOp M) = (Ξ.reg I).stateSqNorm M :=
  (registeredExtend Ξ t₀).stateSqNorm_of_W_ψ (registeredExtend_W_ψ Ξ t₀) M

theorem xSqNorm_registeredExtendOp (t₀ : T) (M : Matrix I I 𝒜) (N : Matrix I I ℬ) :
    ((Ξ.expandA t₀).reg I).xSqNorm (registeredExtendOp M) N = (Ξ.reg I).xSqNorm M N :=
  (registeredExtend Ξ t₀).xSqNorm_of_W_ψ (registeredExtend_W_ψ Ξ t₀) M N

/-- Bob's same-party error is unaffected by adding an auxiliary register
on Alice's side, including the exact registered state reassociation. -/
theorem snorm_bOp_registered_extVecA (t₀ : T) (N : Matrix I I ℬ) :
    ((Ξ.expandA t₀).reg I).snorm (((Ξ.expandA t₀).reg I).πB N) ^ 2 =
      (Ξ.reg I).snorm ((Ξ.reg I).πB N) ^ 2 :=
  (registeredExtend Ξ t₀).swap_stateSqNorm_of_W_ψ (registeredExtend_W_ψ Ξ t₀) N

theorem bornProb_registeredExtendOp (t₀ : T) (M : Matrix I I 𝒜) (N : Matrix I I ℬ) :
    ((Ξ.expandA t₀).reg I).bornProb (registeredExtendOp M) N = (Ξ.reg I).bornProb M N :=
  (registeredExtend Ξ t₀).bornProb_of_W_ψ (registeredExtend_W_ψ Ξ t₀) M N

/-! ## Measurements -/

section POVM

variable [PartialOrder 𝒜] [StarOrderedRing 𝒜] [StarProper 𝒜]

/-- An old measurement on the register model, tensored with the identity of the fresh ancilla and
carried to the register model of the one-sided extension. -/
def registeredExtendPOVM (M : POVMIn A (Matrix I I 𝒜)) : POVMIn A (Matrix I I (Matrix T T 𝒜)) :=
  (POVMIn.ampA M).pushforward BipartiteModel.layerSwap BipartiteModel.layerSwap_one

@[simp] theorem registeredExtendPOVM_mats (M : POVMIn A (Matrix I I 𝒜)) (a : A) :
    (registeredExtendPOVM (T := T) M).op a = registeredExtendOp (M.op a) := rfl

theorem registeredExtendPOVM_map (M : POVMIn A (Matrix I I 𝒜)) (f : A → B) :
    registeredExtendPOVM (T := T) (M.map f) = (registeredExtendPOVM M).map f := by
  refine POVMIn.ext' fun b => ?_
  rw [registeredExtendPOVM_mats, POVMIn.map_op, POVMIn.map_op]
  simp only [registeredExtendPOVM_mats, registeredExtendOp_eq, map_sum]

end POVM

end MIPRE.Introspection
end

end

/- MIPRE.Foundations.Introspection.HonestParsed -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # Honest measurements on the complete parsed-answer alphabet

The actual core, Read and Hide operators act on one common register/source
space. Wrong constructors have zero effect. This retains every answer label,
gives genuine PVMs, and makes the Introspect/Read operator tests apply without
a promise that the reported constructors are well formed.
-/

noncomputable section

namespace MIPRE.Introspection.Honest

open Finset Matrix Classical
open scoped Kronecker

set_option linter.unusedSectionVars false

variable {F ι A PA : Type*} [Field F] [Fintype F] [DecidableEq F]
  [Algebra (ZMod 2) F] [Fintype ι] [DecidableEq ι]
  [Fintype A] [DecidableEq A] [Fintype PA] {ℓ : ℕ}
  (L : Bool → CL.CLFun F ι ℓ) (D : (ι → F) → (ι → F) → A → A → Bool)
  (R : SyncStrategy (sourceGame L D).doubled)

theorem sum_supported {B C M : Type*} [Fintype B] [Fintype C] [AddCommMonoid M]
    (f : B → C) (hf : Function.Injective f) (g : C → M)
    (hz : ∀ c, c ∉ Set.range f → g c = 0) : (∑ c, g c) = ∑ b, g (f b) := by
  symm
  exact Fintype.sum_of_injective f hf _ g hz (fun _ => rfl)

/-- Introspect and Sample use their actual core operators on pair answers. -/
def parsedCoreOp (t : CoreType) : ParsedAnswer (ι → F) A PA →
    Matrix ((ι → F) × Fin R.d) ((ι → F) × Fin R.d) ℂ
  | .pair y a => coreOp L D R t (y, a)
  | _ => 0

/-- Read uses the full adaptive register and source-answer measurement. -/
def parsedReadOp (w : Bool) (h : (L w).SupportedOn Finset.univ) :
    ParsedAnswer (ι → F) A PA → Matrix ((ι → F) × Fin R.d) ((ι → F) × Fin R.d) ℂ
  | .read y yp a => fullReadOp L D R w h ((y, yp), a)
  | _ => 0

/-- Hide acts on the genuine adaptive hiding register, leaving the source register alone. -/
def parsedHideOp (w : Bool) (k : ℕ) (h : (L w).SupportedOn Finset.univ) :
    ParsedAnswer (ι → F) A PA → Matrix ((ι → F) × Fin R.d) ((ι → F) × Fin R.d) ℂ
  | .hide y yp x => hideOp (L w) k h (y, yp, x) ⊗ₖ (1 : Matrix (Fin R.d) (Fin R.d) ℂ)
  | _ => 0

@[simp] theorem parsedCoreOp_pair (t : CoreType) (y : ι → F) (a : A) :
    parsedCoreOp (PA := PA) L D R t (.pair y a) = coreOp L D R t (y, a) := rfl

@[simp] theorem parsedReadOp_read (w : Bool) (h : (L w).SupportedOn Finset.univ)
    (y yp : ι → F) (a : A) : parsedReadOp (PA := PA) L D R w h (.read y yp a) =
      fullReadOp L D R w h ((y, yp), a) := rfl

@[simp] theorem parsedHideOp_hide (w : Bool) (k : ℕ) (h : (L w).SupportedOn Finset.univ)
    (y yp x : ι → F) : parsedHideOp (PA := PA) L D R w k h (.hide y yp x) =
      hideOp (L w) k h (y, yp, x) ⊗ₖ (1 : Matrix (Fin R.d) (Fin R.d) ℂ) := rfl

theorem parsedCoreOp_isPVM (t : CoreType) : IsPVM (parsedCoreOp (PA := PA) L D R t) where
  isSelfAdjoint a := by
    cases a <;> simp only [parsedCoreOp, conjTranspose_zero]
    exact (coreOp_isPVM L D R t).isSelfAdjoint _
  idem a := by
    cases a <;> simp only [parsedCoreOp, zero_mul]
    exact (coreOp_isPVM L D R t).idem _
  sum_eq_one := by
    rw [sum_supported (fun ya : (ι → F) × A =>
      (ParsedAnswer.pair ya.1 ya.2 : ParsedAnswer (ι → F) A PA))
      (by intro a b h; cases a; cases b; simpa using h)]
    · exact (coreOp_isPVM L D R t).sum_eq_one
    · intro a ha
      cases a with
      | pair y a => exact (ha ⟨(y, a), rfl⟩).elim
      | pauli p => rfl
      | read y yp a => rfl
      | hide y yp x => rfl

theorem parsedReadOp_isPVM (w : Bool) (h : (L w).SupportedOn Finset.univ) :
    IsPVM (parsedReadOp (PA := PA) L D R w h) where
  isSelfAdjoint a := by
    cases a <;> simp only [parsedReadOp, conjTranspose_zero]
    exact (fullReadOp_isPVM L D R w h).isSelfAdjoint _
  idem a := by
    cases a <;> simp only [parsedReadOp, zero_mul]
    exact (fullReadOp_isPVM L D R w h).idem _
  sum_eq_one := by
    rw [sum_supported (fun ya : ReadLabel F ι × A =>
      (ParsedAnswer.read ya.1.1 ya.1.2 ya.2 : ParsedAnswer (ι → F) A PA))
      (by intro a b hab; rcases a with ⟨⟨y, yp⟩, a⟩; rcases b with ⟨⟨z, zp⟩, b⟩
          simpa only [ParsedAnswer.read.injEq, Prod.mk.injEq, and_assoc] using hab)]
    · exact (fullReadOp_isPVM L D R w h).sum_eq_one
    · intro a ha
      cases a with
      | read y yp a => exact (ha ⟨((y, yp), a), rfl⟩).elim
      | pauli p => rfl
      | pair y a => rfl
      | hide y yp x => rfl

theorem parsedHideOp_isPVM (w : Bool) (k : ℕ) (h : (L w).SupportedOn Finset.univ) :
    IsPVM (parsedHideOp (PA := PA) L D R w k h) where
  isSelfAdjoint a := by
    cases a <;> simp only [parsedHideOp, conjTranspose_zero]
    rw [conjTranspose_kronecker, (hideOp_isPVM (L w) k h).isSelfAdjoint, conjTranspose_one]
  idem a := by
    cases a <;> simp only [parsedHideOp, zero_mul]
    rw [← mul_kronecker_mul, (hideOp_isPVM (L w) k h).idem, one_mul]
  sum_eq_one := by
    rw [sum_supported (fun y : HideLabel F ι =>
      (ParsedAnswer.hide y.1 y.2.1 y.2.2 : ParsedAnswer (ι → F) A PA))
      (by intro a b hab; rcases a with ⟨y, yp, x⟩; rcases b with ⟨z, zp, t⟩
          simpa only [ParsedAnswer.hide.injEq, Prod.mk.injEq] using hab)]
    · change (∑ a : HideLabel F ι, hideOp (L w) k h a ⊗ₖ
        (1 : Matrix (Fin R.d) (Fin R.d) ℂ)) = 1
      rw [← sum_kronecker_left, (hideOp_isPVM (L w) k h).sum_eq_one, one_kronecker_one]
    · intro a ha
      cases a with
      | hide y yp x => exact (ha ⟨(y, yp, x), rfl⟩).elim
      | pauli p => rfl
      | pair y a => rfl
      | read y yp a => rfl

/-- Wrong constructor labels commute trivially; proper labels use the actual Read refinement. -/
theorem parsedCore_read_commute (w : Bool) (h : (L w).SupportedOn Finset.univ)
    (a b : ParsedAnswer (ι → F) A PA) :
    Commute (parsedCoreOp L D R (false, w) a) (parsedReadOp L D R w h b) := by
  cases a <;> cases b <;> simp only [parsedCoreOp, parsedReadOp, Commute.zero_left,
    Commute.zero_right]
  exact introspect_read_commute L D R w h _ _

theorem parsedRead_core_commute (w : Bool) (h : (L w).SupportedOn Finset.univ)
    (a b : ParsedAnswer (ι → F) A PA) :
    Commute (parsedReadOp L D R w h a) (parsedCoreOp L D R (false, w) b) :=
  (parsedCore_read_commute L D R w h b a).symm

/-- Every rejected pair of parsed labels on the reading edge has zero operator product. -/
theorem parsedCore_read_reject_zero {P : Type*} (X Z : P) (projectPauli : PA → ι → F)
    (DP : P → P → PA → PA → Bool) (w : Bool) (h : (L w).SupportedOn Finset.univ)
    (a b : ParsedAnswer (ι → F) A PA)
    (hr : TypedPredicate.check L X Z projectPauli D DP
      (.inr (.introspect, w)) (.inr (.read, w)) a b = false) :
    parsedCoreOp L D R (false, w) a * parsedReadOp L D R w h b = 0 := by
  cases a <;> cases b <;> simp only [parsedCoreOp, parsedReadOp, zero_mul, mul_zero]
  exact read_typed_reject_zero L D R X Z projectPauli DP w h _ _ hr

/-- The reversed ordered reading edge has the same all-label rejection guarantee. -/
theorem parsedRead_core_reject_zero {P : Type*} (X Z : P) (projectPauli : PA → ι → F)
    (DP : P → P → PA → PA → Bool) (w : Bool) (h : (L w).SupportedOn Finset.univ)
    (a b : ParsedAnswer (ι → F) A PA)
    (hr : TypedPredicate.check L X Z projectPauli D DP
      (.inr (.read, w)) (.inr (.introspect, w)) a b = false) :
    parsedReadOp L D R w h a * parsedCoreOp L D R (false, w) b = 0 := by
  rw [(parsedRead_core_commute L D R w h a b).eq]
  apply parsedCore_read_reject_zero L D R X Z projectPauli DP w h b a
  cases a <;> cases b <;>
    simp [TypedPredicate.check, TypedPredicate.fits, TypedPredicate.directed,
      Bool.and_comm] at hr ⊢
  exact hr

end MIPRE.Introspection.Honest

end

end

/- MIPRE.Foundations.Introspection.SourcePaddingValue -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # Removing padding from arbitrary source-game strategies

Canonical zero-extension of questions pulls every padded strategy back, in its
own model, with exactly its value. The unused seed coordinates average out
uniformly; this is not restricted to perfect strategies or PCC strategies.

Stated in a bipartite model (Phase 4 of `planning/mipco-track.md`): a projective strategy
(`BipartiteModel.ProjStrat`) of the padded source game in a model, asked the zero-extension of
each original question (`ProjStrat.restrict`), is a projective strategy of the original source
game in the same model, of the same value (`restrictStrategy`, `restrictStrategy_value`,
`exists_projStrat_value_ge`); the state and the dimensions of the matrix statement are the model
itself. The value comparisons `quantumValue_le` and `quantumValue_depthFamily_le` hold in every
value model approached by the projective strategies of the models it dominates
(`ValueModel.ProjApprox`), which `val*` and `ω_co` are (`ValueModel.tensor_projApprox`,
`ValueModel.commuting_projApprox`); the matrix statements are their instances at
`ValueModel.tensor`.
-/

noncomputable section

namespace MIPRE.ValueModel

/-- **The value model is approached by the projective strategies of the models it dominates**:
below the value of a game, and above `0`, lies the value of a projective strategy for it in a
bipartite model, on a Hilbert space of `Type`, that `ω` dominates. With `ValueModel.Dominates`,
`ω.val G` is then the supremum of the values of these strategies, so two games whose projective
strategies compare model by model have comparable values (`SourcePadding.quantumValue_le`).
`val*` has it through the tensor-product models of tensor-product strategies
(`tensor_projApprox`), `ω_co` through the models of commuting-operator strategies
(`commuting_projApprox`). -/
def ProjApprox (ω : ValueModel) : Prop :=
  ∀ {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B] (G : Game X Y A B) {t : ℝ},
    0 ≤ t → t < ω.val G →
      ∃ (𝒞 𝒜 ℬ : Type) (_ : Ring 𝒞) (_ : StarRing 𝒞) (_ : Algebra ℂ 𝒞) (_ : Ring 𝒜)
        (_ : StarRing 𝒜) (_ : Algebra ℂ 𝒜) (_ : Ring ℬ) (_ : StarRing ℬ) (_ : Algebra ℂ ℬ)
        (_ : PartialOrder 𝒜) (_ : StarOrderedRing 𝒜) (_ : PartialOrder ℬ)
        (_ : StarOrderedRing ℬ) (M : BipartiteModel.{0} 𝒞 𝒜 ℬ),
        ω.Dominates M ∧ ∃ S : M.ProjStrat G, t < S.value

/-- **`val*` is approached by the projective strategies of the models it dominates**: a
tensor-product strategy near the supremum is a projective strategy of its tensor-product model,
of the same value (`TensorProductStrategy.toModel`), and `val*` dominates that model
(`tensor_dominates`). -/
theorem tensor_projApprox : tensor.ProjApprox := fun G t ht h => by
  rw [tensor_val, quantumValue] at h
  rcases isEmpty_or_nonempty (TensorProductStrategy G) with hG | hG
  · rw [Real.iSup_of_isEmpty] at h
    exact absurd ht (not_le.mpr h)
  obtain ⟨T, hT⟩ := exists_lt_of_lt_ciSup h
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, BipartiteModel.tensor T.ψ,
    @tensor_dominates _ _ T.ψ, T.toModel, by rwa [T.value_toModel]⟩

/-- **`ω_co` is approached by the projective strategies of the models it dominates**: those of
the models of commuting-operator strategies (`exists_projStrat_lt_commutingOperatorValue`), which
`ω_co` dominates (`commuting_dominates`). -/
theorem commuting_projApprox : commuting.ProjApprox := fun G t ht h => by
  obtain ⟨S, R, hR⟩ := exists_projStrat_lt_commutingOperatorValue ht h
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, S.toModel,
    @commuting_dominates _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S.toModel, R, hR⟩

end MIPRE.ValueModel

namespace MIPRE.Introspection.SourcePadding
open Matrix Finset Classical
set_option linter.unusedSectionVars false

section Restrict

variable {F I J A : Type*} [Field F] [Fintype F] [DecidableEq F]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype A] [DecidableEq A]
  {ℓ : ℕ} (e : I ↪ J)

def seedSplit : (J → F) ≃ ((I → F) × ({j : J // j ∉ Set.range e} → F)) where
  toFun x := (CL.pull e x, fun j => x j.val)
  invFun p j := if h : j ∈ Set.range e then p.1 h.choose else p.2 ⟨j,h⟩
  left_inv x := by
    funext j
    dsimp only
    split_ifs with h
    · exact congrArg x h.choose_spec
    · rfl
  right_inv p := by
    apply Prod.ext
    · funext i
      have h : e i ∈ Set.range e := ⟨i,rfl⟩
      simp only [CL.pull, dif_pos h]
      exact congrArg p.1 (e.injective h.choose_spec)
    · funext j
      simp only [dif_neg j.property]

/-- Restricting a uniform seed to an injected set of coordinates is uniform. -/
theorem average_pull (f : (I → F) → ℝ) :
    (∑ x : J → F, f (CL.pull e x)) / Fintype.card (J → F) =
      (∑ y : I → F, f y) / Fintype.card (I → F) := by
  have hs := Equiv.sum_comp (seedSplit (F := F) e) (fun p => f p.1)
  change (∑ x : J → F, f (CL.pull e x)) =
    ∑ p : (I → F) × ({j : J // j ∉ Set.range e} → F), f p.1 at hs
  rw [hs, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  rw [Fintype.card_congr (seedSplit (F := F) e), Fintype.card_prod, Nat.cast_mul]
  have hc : (Fintype.card ({j : J // j ∉ Set.range e} → F) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  field_simp

variable (L : Bool → CL.CLFun F I ℓ) (D : (I → F) → (I → F) → A → A → Bool)
variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
  [PartialOrder ℬ] [StarOrderedRing ℬ] {Ψ : BipartiteModel 𝒞 𝒜 ℬ}

/-- Ask the padded strategy the canonical extension of the original question, in the same
model. -/
def restrictStrategy (S : Ψ.ProjStrat (Honest.sourceGame (family e L) (decider e D))) :
    Ψ.ProjStrat (Honest.sourceGame L D) :=
  S.restrict _ (CL.push e) (CL.push e)

/-- At an original question pair, the restricted strategy wins exactly as the padded strategy
does at the extended pair: the padded decider reads the original questions back. -/
theorem restrictStrategy_succAt
    (S : Ψ.ProjStrat (Honest.sourceGame (family e L) (decider e D))) (x y : I → F) :
    Ψ.condWin (Honest.sourceGame L D) (restrictStrategy e L D S).PA
        (restrictStrategy e L D S).PB x y =
      Ψ.condWin (Honest.sourceGame (family e L) (decider e D)) S.PA S.PB (CL.push e x)
        (CL.push e y) := by
  show ∑ a, ∑ b, (if D x y a b then 1 else 0) *
      Ψ.bornProb ((S.PA (CL.push e x)).op a) ((S.PB (CL.push e y)).op b) =
    ∑ a, ∑ b, (if D (CL.pull e (CL.push e x)) (CL.pull e (CL.push e y)) a b then 1 else 0) *
      Ψ.bornProb ((S.PA (CL.push e x)).op a) ((S.PB (CL.push e y)).op b)
  rw [CL.pull_push, CL.pull_push]

/-- **Restriction keeps the value**: the padded seed's unused coordinates average out
(`average_pull`). -/
theorem restrictStrategy_value
    (S : Ψ.ProjStrat (Honest.sourceGame (family e L) (decider e D))) :
    (restrictStrategy e L D S).value = S.value := by
  change (∑ x, ∑ y, SampledGame.dist (L false).eval (L true).eval x y *
      Ψ.condWin (Honest.sourceGame L D) (restrictStrategy e L D S).PA
        (restrictStrategy e L D S).PB x y) =
    ∑ x, ∑ y, SampledGame.dist (family e L false).eval (family e L true).eval x y *
      Ψ.condWin (Honest.sourceGame (family e L) (decider e D)) S.PA S.PB x y
  rw [SampledGame.sum_dist_mul, SampledGame.sum_dist_mul]
  have hf : ∀ w (x : J → F), (family e L w).eval x = CL.push e ((L w).eval (CL.pull e x)) :=
    fun w x => CL.CLFun.eval_embed e (L w) x
  simp_rw [restrictStrategy_succAt, hf]
  exact (average_pull e (fun y => Ψ.condWin (Honest.sourceGame (family e L) (decider e D)) S.PA
    S.PB (CL.push e ((L false).eval y)) (CL.push e ((L true).eval y)))).symm

/-- **Every padded strategy restricts without loss, in its own model**: the model form of
`quantumValue_le`. -/
theorem exists_projStrat_value_ge
    (S : Ψ.ProjStrat (Honest.sourceGame (family e L) (decider e D))) :
    ∃ R : Ψ.ProjStrat (Honest.sourceGame L D), S.value ≤ R.value :=
  ⟨restrictStrategy e L D S, (restrictStrategy_value e L D S).ge⟩

end Restrict

section Value

variable {F I J A : Type} [Field F] [Fintype F] [DecidableEq F]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype A] [DecidableEq A]
  {ℓ : ℕ} (e : I ↪ J) (L : Bool → CL.CLFun F I ℓ) (D : (I → F) → (I → F) → A → A → Bool)

/-- Soundness can return from the padded source game to the original game
without losing any value, in every value model approached by the projective strategies of the
models it dominates: each of those strategies restricts, in its model, to one of the original
game of the same value (`restrictStrategy_value`). -/
theorem quantumValue_le {ω : ValueModel} (hω : ω.ProjApprox) :
    ω.val (Honest.sourceGame (family e L) (decider e D)) ≤ ω.val (Honest.sourceGame L D) := by
  refine le_of_forall_lt fun t ht => ?_
  rcases lt_or_ge t 0 with h0 | h0
  · exact h0.trans_le (ω.nonneg _)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, M, hM, S, hS⟩ := hω _ h0 ht
  exact hS.trans_le ((restrictStrategy_value e L D S).symm.le.trans (hM _ _))

/-- Filling the spectator coordinates inside the existing first factor also
has no soundness cost, since its entire source game is identical. -/
theorem quantumValue_depthFamily_le {ω : ValueModel} (hω : ω.ProjApprox) (hℓ : 0 < ℓ)
    (hL : ∀ w, (L w).SupportedOn univ) :
    ω.val (Honest.sourceGame (depthFamily e L) (decider e D)) ≤
      ω.val (Honest.sourceGame L D) := by
  rw [sourceGame_depthFamily e L D hℓ hL]
  exact quantumValue_le e L D hω

end Value

end MIPRE.Introspection.SourcePadding
end

end

/- MIPRE.Foundations.Introspection.SamplerCost -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # Runtime transfer for the actual introspection sampler

The auxiliary extension makes at most one Pauli-sampler call. Its explicit
polynomial majorant has a degree independent of the input index and the number
of hiding types. Composing this bound with the actual detyping compiler gives
a polynomial query bound for the final five-level sampler.
-/

noncomputable section

namespace MIPRE.Introspection

open Cost CL Polynomial

def typedSamplerCost (n B k : ℕ) : Polynomial ℕ :=
  (Prog.routeCost SamplerProgram.route SamplerProgram.post B k).comp
    (X + Polynomial.C (esize n + 1))

def typedSamplerDegree (k : ℕ) : ℕ :=
  Prog.routeDegree SamplerProgram.route SamplerProgram.post k

theorem typedSamplerCost_natDegree_le (n B k : ℕ) :
    (typedSamplerCost n B k).natDegree ≤ typedSamplerDegree k := by
  have hi : (X + Polynomial.C (esize n + 1) : Polynomial ℕ).natDegree ≤ 1 :=
    natDegree_add_le_of_degree_le (by simp only [natDegree_X]; omega)
      (by simp only [natDegree_C]; omega)
  exact natDegree_comp_le.trans ((Nat.mul_le_mul
    (Prog.routeCost_natDegree_le _ _ B k) hi).trans (by simp [typedSamplerDegree]))

def typedSamplerCoefficient (n B k : ℕ) : ℕ :=
  let Q := typedSamplerCost n B k
  ∑ i ∈ Finset.range (Q.natDegree + 1), Q.coeff i

variable {P : Type*} [SizedEncoding P]

theorem typedSampler_haltsWithin (ℓ : ℕ) (S : TypedSampler 3 P) (n B k : ℕ)
    (h : S.TimeBoundAt n B k) (q : Data) :
    HaltsWithin (typedSampler ℓ S).prog (.cons (encode n) q)
      ((typedSamplerCost n B k).eval q.size) := by
  have hr := Prog.routeOneCall_haltsWithin SamplerProgram.route S.closed
    SamplerProgram.post n B k q h (SamplerProgram.route_preserves n q)
  simpa only [typedSampler, SamplerProgram.prog, typedSamplerCost,
    Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
    Data.size_cons, esize, encode_data, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hr

/-- Typed introspection preserves polynomial query time with a common exponent. -/
theorem typedSampler_timeBoundAt (ℓ : ℕ) (S : TypedSampler 3 P) (n B k : ℕ)
    (h : S.TimeBoundAt n B k) :
    (typedSampler ℓ S).TimeBoundAt n (typedSamplerCoefficient n B k) (typedSamplerDegree k) := by
  let Q := typedSamplerCost n B k
  have hQ : (typedSampler ℓ S).TimeBoundAt n (typedSamplerCoefficient n B k) Q.natDegree := by
    intro q
    obtain ⟨r, time, ht, hr⟩ := typedSampler_haltsWithin ℓ S n B k h q
    exact ⟨r, time, ht.trans ((polynomial_eval_mono Q (Nat.le_succ q.size)).trans
      (polynomial_eval_le_sum_coeff_mul_pow Q (by omega))), hr⟩
  exact hQ.mono le_rfl (typedSamplerCost_natDegree_le n B k)

theorem typedSampler_timeBound (ℓ : ℕ) (S : TypedSampler 3 P) (B : ℕ → ℕ) (k : ℕ)
    (h : ∀ n, S.TimeBoundAt n (B n) k) :
    ∀ n, (typedSampler ℓ S).TimeBoundAt n (typedSamplerCoefficient n (B n) k)
      (typedSamplerDegree k) := fun n => typedSampler_timeBoundAt ℓ S n (B n) k (h n)

section Detyped

variable [Fintype P] [DecidableEq P]

/-- The executable five-level sampler inherits a global polynomial query bound. -/
theorem detypedSampler_timeBound (E : P → P → Bool) (X Z : P) (ℓ : ℕ)
    (S : TypedSampler 3 P) (B : ℕ → ℕ) (k : ℕ)
    (h : ∀ n, S.TimeBoundAt n (B n) k) :
    ∃ B' k', (detypedSampler E X Z ℓ S).TimeBound B' k' := by
  let G := TypeGraph.Adj (ℓ := ℓ) E X Z
  refine ⟨fun n => Detyping.samplerCoefficient G n (typedSamplerCoefficient n (B n) k)
      (typedSamplerDegree k), Detyping.samplerDegree G (typedSamplerDegree k), ?_⟩
  exact Detyping.sampler_timeBound G (typedSampler ℓ S) (by decide)
    (fun n => typedSamplerCoefficient n (B n) k) (typedSamplerDegree k)
    (typedSampler_timeBound ℓ S B k h)

end Detyped
end MIPRE.Introspection

end
end



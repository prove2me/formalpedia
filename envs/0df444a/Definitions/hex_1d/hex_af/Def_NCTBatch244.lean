-- Prove2me | Definitions.hex_1d.hex_af.Def_NCTBatch244
-- name    : NCTBatch244
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T08:00:11.486891+00:00
-- url     : https://prove2.me/theorems/1daf39d1-9f53-50fe-9a84-8be26a2509eb
-- title:
--   Soundness of the compiled question reduction
-- statement:
--   The restricted and binary games are compared through the quantum low-degree extraction. Transferring the resulting strategy to the numbered game bounds the value of the verifier produced by the compiler.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Background/Introspection/Compiler.lean
--   Companion modules in the same revision include MIPRE.Background.Introspection.RestrictedSoundness, MIPRE.Background.Introspection.RestrictedProfileSoundness, MIPRE.Background.Introspection.BinaryExtraction, MIPRE.Background.Introspection.QLDExtractionAdapter, MIPRE.Background.Introspection.NumberedSoundness.

import Definitions.hex_c4.hex_d9.Def_NCTBatch179
import Definitions.hex_8c.hex_a1.Def_NCTBatch213
import Definitions.hex_0f.hex_b0.Def_NCTBatch241
import Definitions.hex_7b.hex_9b.Def_NCTBatch238
import Definitions.hex_17.hex_60.Def_NCTBatch032
import Definitions.hex_3f.hex_26.Def_NCTBatch185
import Definitions.hex_58.hex_85.Def_NCTBatch202
import Definitions.hex_75.hex_5f.Def_NCTBatch235
import Definitions.hex_be.hex_9f.Def_NCTBatch240

/- MIPRE.Background.Introspection.RestrictedSoundness -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/





section

/-! # Source-game soundness from the restricted QLD strategy

The extraction inputs refer to the actual restricted QLD strategy, with scalar
completion of malformed answers. The full-register answers retain their original
operators, so the checked finite-game soundness theorem applies without a
malformed-mass hypothesis.

The isometry codomains and ideal projectors here use binary coordinates under
`Weyl.binEquiv b`. Thus the witness interface explicitly records the coordinate
convention expected after the field-to-binary Pauli equivalence.

Stated in a bipartite model (Phase 4 of `planning/mipco-track.md`): the strategy is a projective
strategy of any model `M`, and the extraction is the conclusion of the Pauli basis test in a model
(`QLD.Extraction`) read at the genuine full-register answers in binary coordinates: an ancilla
model `N` and a local isometry of `M` into `N` with the binary register adjoined. The value is that
of any value model dominating the POVM strategies of `N`.
-/

noncomputable section
namespace MIPRE.Introspection.RestrictedSoundness
open Matrix Finset Classical BinaryComplete
set_option linter.unusedSectionVars false

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
  [Algebra (ZMod 2) F] {m t d ℓ : ℕ} [NeZero m]
  {A : Type} [Fintype A] [Nonempty A]

/-- Interpret a full binary register answer as the genuine QLD Pauli answer. -/
def validAnswer (b : Module.Basis (Fin t) (ZMod 2) F) (x : Seed m t) : QLD.Answer F m d :=
  .pauliAns ((Weyl.binEquiv b).symm x)

theorem project_validAnswer (b : Module.Basis (Fin t) (ZMod 2) F) (x : Seed m t) :
    BinaryComplete.project b (validAnswer (d := d) b x) = x :=
  (Weyl.binEquiv b).apply_symm_apply x

variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
  [PartialOrder ℬ] [StarOrderedRing ℬ]

/-- **The conclusion of the Pauli basis test for an actual QLD strategy, in binary
coordinates**: an ancilla model and a local isometry into it with the binary register adjoined,
the state within `δ` of the register state, and the valid-answer X and Z effects within `δ` of the
honest readouts in summed squared state norm. -/
structure Extraction (M : BipartiteModel 𝒞 𝒜 ℬ) (hm : m ∣ Fintype.card F)
    (b : Module.Basis (Fin t) (ZMod 2) F) (R : M.ProjStrat (QLD.qldGame (d := d) hm))
    (δ : ℝ) where
  /-- The ancilla model. -/
  N : QLD.AncillaModel
  /-- The local isometry into the ancilla model with the binary register adjoined. -/
  Φ : BipartiteModel.LocalIsometry M (N.N.reg (Seed m t))
  state_error : ‖Φ.W M.ψ - (N.N.reg (Seed m t)).ψ‖ ≤ δ
  X_error : ∑ x : Seed m t, (N.N.reg (Seed m t)).stateSqNorm
    (Φ.ΦA ((R.PA (.pauli .X)).op (validAnswer b x)) -
      smulKron 1 (Honest.pauliXReadout (some x))) ≤ δ
  Z_error : ∑ z : Seed m t, (N.N.reg (Seed m t)).swap.stateSqNorm
    (Φ.ΦB ((R.PB (.pauli .Z)).op (validAnswer b z)) -
      smulKron 1 (readout (some : Seed m t → Option (Seed m t)) (some z))) ≤ δ

variable (hm : m ∣ Fintype.card F) (b : Module.Basis (Fin t) (ZMod 2) F)
  (L : Bool → CL.CLFun (ZMod 2) (Coord m t) ℓ)
  (D : Seed m t → Seed m t → A → A → Bool) {M : BipartiteModel 𝒞 𝒜 ℬ}
  (S : M.ProjStrat
    (PauliRestriction.fullGame hm b L (BinaryComplete.project (d := d) b) D))

/-- The extraction theorem is applied to this precise QLD strategy. -/
abbrev restriction := PauliRestriction.strategy hm b L (BinaryComplete.project b) D S
  (.val 0) (.val 0)

/-- Concrete valid-answer extraction estimates imply source-game soundness, in every value model
dominating the ancilla model. The common error is the maximum of full-game failure and extraction
error. -/
theorem quantumValue_ge_of_extraction (hL : ∀ w, (L w).ExactlyOn univ) (ω : ValueModel)
    {ε δ : ℝ} (hδ : 0 ≤ δ) (hfail : 1 - S.value ≤ ε)
    (E : Extraction M hm b (restriction hm b L D S) δ) (hω : ω.DominatesPOVM E.N.N) :
    1 - validSoundnessCoefficient ℓ
      (TypeGraph.edges QLD.adj (.pauli .X) (.pauli .Z) ℓ).card *
      iteratedRoot (6 * ℓ + 2) (max ε δ) ≤ ω.val (Honest.sourceGame L D) := by
  apply TypedEstimates.quantumValue_ge_of_valid_isometric_images
    QLD.adj (.pauli .X) (.pauli .Z) (QLD.PauliCL.binaryPresentation hm b) L hL
    (BinaryComplete.project b) (validAnswer b) (project_validAnswer b)
    D (PauliRestriction.pauliCheck hm b) ω (Honest.sourceGame L D)
    (by
      intro x y
      change SampledGame.dist _ _ x y = _
      rw [SampledGame.dist_eq_card]
      unfold CL.clDist
      congr 2
      apply congrArg Finset.card
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]) rfl E.N.N E.N.unit hω
    M S.ψ_unit E.Φ S.PA S.PB S.projA S.projB 0 0
    (QLD.PauliCL.binaryPresentation_pauli_eval hm b .X)
    (QLD.PauliCL.binaryPresentation_pauli_eval hm b .Z)
    (hδ.trans (le_max_right ε δ)) (E.state_error.trans (le_max_right ε δ))
  · exact hfail.trans (le_max_left ε δ)
  · have hh := E.X_error.trans (le_max_right ε δ)
    simpa only [restriction, validAnswer, PauliRestriction.strategy_pauliAns_A] using hh
  · have hh := E.Z_error.trans (le_max_right ε δ)
    simpa only [restriction, validAnswer, PauliRestriction.strategy_pauliAns_B] using hh

end MIPRE.Introspection.RestrictedSoundness
end

end

/- MIPRE.Background.Introspection.RestrictedProfileSoundness -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/





section

/-! # The uniform profile constants of conditional soundness

The ordered-edge loss of the complete introspection type graph and the uniform coefficient after
restriction and the finite soundness argument. The numbered source theorem
(`NumberedSoundness.quantumValue_ge_of_errorProfile`) absorbs a two-term QLD error profile with
them.

Phase 4 of `planning/mipco-track.md` removed the callback forms of conditional soundness that
followed here, which had no consumer; the numbered theorem takes an extraction for its specific
restricted strategy instead.
-/

noncomputable section
namespace MIPRE.Introspection.RestrictedSoundness
open Matrix Finset Classical BinaryComplete
set_option linter.unusedSectionVars false

/-- Ordered-edge loss in the complete introspection type graph. -/
def edgeCount (ℓ : ℕ) : ℝ :=
  (TypeGraph.edges QLD.adj (.pauli .X) (.pauli .Z) ℓ).card

theorem edgeCount_one_le (ℓ : ℕ) : 1 ≤ edgeCount ℓ := by
  have h : 1 ≤ (TypeGraph.edges QLD.adj (.pauli .X) (.pauli .Z) ℓ).card :=
    (TypeGraph.edges_nonempty QLD.adj (.pauli .X) (.pauli .Z) ℓ).card_pos
  unfold edgeCount
  exact_mod_cast h

/-- Uniform coefficient after restriction and the finite soundness argument. -/
def profileCoefficient (ℓ : ℕ) (a b : ℝ) : ℝ :=
  powerCoefficient (validSoundnessCoefficient ℓ (edgeCount ℓ) *
    (max 1 ((edgeCount ℓ) ^ b)) ^ rootExponent (6 * ℓ + 2)) a
      (rootExponent (6 * ℓ + 2))

theorem profileCoefficient_one_le (ℓ : ℕ) (a b : ℝ) :
    1 ≤ profileCoefficient ℓ a b := one_le_powerCoefficient _ _ _

end MIPRE.Introspection.RestrictedSoundness
end

end

/- MIPRE.Background.Introspection.BinaryExtraction -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # Transporting field-register extraction into binary coordinates

This is an exact change of computational basis, using a self-dual field basis.
It neither assumes nor proves the existence of QLD extraction witnesses.

Stated in a bipartite model (Phase 4 of `planning/mipco-track.md`): the change of basis is the
relabelling of the register of the ancilla model's register model along the binary basis
(`BipartiteModel.regRelabel`), composed after the extraction's local isometry.
-/

noncomputable section
namespace MIPRE.Introspection.RestrictedSoundness
open Matrix Finset Classical BinaryComplete BipartiteModel
set_option linter.unusedSectionVars false

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
  [Algebra (ZMod 2) F] {m t d : ℕ} [NeZero m]

theorem binaryX (b : Module.Basis (Fin t) (ZMod 2) F)
    (hb : LowDegree.IsSelfDualBasis b) (x : Seed m t) :
    registerOp (Weyl.binEquiv b).symm
      (Weyl.proj Weyl.wX ((Weyl.binEquiv b).symm x)) = Honest.pauliXReadout (some x) := by
  have h := Weyl.proj_wX_binEquiv hb ((Weyl.binEquiv (n := Fin m → Bool) b).symm x)
  simp only [Equiv.apply_symm_apply] at h
  rw [← h, Honest.pauliXReadout_some]
  exact registerOp_inv (Weyl.binEquiv b) _

theorem binaryZ (b : Module.Basis (Fin t) (ZMod 2) F)
    (hb : LowDegree.IsSelfDualBasis b) (x : Seed m t) :
    registerOp (Weyl.binEquiv b).symm
      (Weyl.proj Weyl.wZ ((Weyl.binEquiv b).symm x)) =
      readout (some : Seed m t → Option (Seed m t)) (some x) := by
  have h := Weyl.proj_wZ_binEquiv hb ((Weyl.binEquiv (n := Fin m → Bool) b).symm x)
  simp only [Equiv.apply_symm_apply] at h
  rw [← h]
  change registerOp (Weyl.binEquiv b).symm (registerOp (Weyl.binEquiv b) _) = _
  rw [registerOp_inv]
  ext i j
  by_cases hij : i = j <;> simp [hij, Weyl.proj_wZ, Weyl.zProj_apply, readout]

variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
  [PartialOrder ℬ] [StarOrderedRing ℬ]

/-- **The conclusion of the Pauli basis test at the genuine full-register answers, in field
coordinates**: an ancilla model and a local isometry into it with the field register adjoined, the
state within `δ` of the register state, and the X and Z effects of the genuine answers within `δ`
of the honest generalized Pauli projectors in summed squared state norm. -/
structure FieldExtraction (M : BipartiteModel 𝒞 𝒜 ℬ) (hm : m ∣ Fintype.card F)
    (R : M.ProjStrat (QLD.qldGame (d := d) hm)) (δ : ℝ) where
  /-- The ancilla model. -/
  N : QLD.AncillaModel
  /-- The local isometry into the ancilla model with the field register adjoined. -/
  Φ : BipartiteModel.LocalIsometry M (N.N.reg (QLD.Honest.Register F m))
  state_error : ‖Φ.W M.ψ - (N.N.reg (QLD.Honest.Register F m)).ψ‖ ≤ δ
  X_error : ∑ x : QLD.Honest.Register F m, (N.N.reg (QLD.Honest.Register F m)).stateSqNorm
    (Φ.ΦA ((R.PA (.pauli .X)).op (.pauliAns x)) - smulKron 1 (Weyl.proj Weyl.wX x)) ≤ δ
  Z_error : ∑ z : QLD.Honest.Register F m, (N.N.reg (QLD.Honest.Register F m)).swap.stateSqNorm
    (Φ.ΦB ((R.PB (.pauli .Z)).op (.pauliAns z)) - smulKron 1 (Weyl.proj Weyl.wZ z)) ≤ δ

/-- Increasing the common error bound leaves the actual extraction data unchanged. -/
def FieldExtraction.mono {M : BipartiteModel 𝒞 𝒜 ℬ} {hm : m ∣ Fintype.card F}
    {R : M.ProjStrat (QLD.qldGame (d := d) hm)} {δ δ' : ℝ}
    (w : FieldExtraction M hm R δ) (h : δ ≤ δ') : FieldExtraction M hm R δ' where
  N := w.N
  Φ := w.Φ
  state_error := w.state_error.trans h
  X_error := w.X_error.trans h
  Z_error := w.Z_error.trans h

/-- Exact field-to-binary conversion of the full extraction witness: the register is relabelled
along the binary basis (`BipartiteModel.regRelabel`). State distance and both valid-answer error
sums keep precisely the same bound. -/
def FieldExtraction.toBinary {M : BipartiteModel 𝒞 𝒜 ℬ} {hm : m ∣ Fintype.card F}
    {R : M.ProjStrat (QLD.qldGame (d := d) hm)} {δ : ℝ}
    (w : FieldExtraction M hm R δ) (b : Module.Basis (Fin t) (ZMod 2) F)
    (hb : LowDegree.IsSelfDualBasis b) : Extraction M hm b R δ where
  N := w.N
  Φ := (w.N.N.regRelabel (Weyl.binEquiv b).symm).comp w.Φ
  state_error := by
    rw [← w.N.N.regRelabel_W_ψ (Weyl.binEquiv b).symm]
    change ‖(w.N.N.regRelabel _).W (w.Φ.W M.ψ) - (w.N.N.regRelabel _).W _‖ ≤ δ
    rw [← map_sub, LinearIsometry.norm_map]
    exact w.state_error
  X_error := by
    have hx : ∀ x : Seed m t, (w.N.N.reg (Seed m t)).stateSqNorm
        (((w.N.N.regRelabel (Weyl.binEquiv (n := Fin m → Bool) b).symm).comp w.Φ).ΦA
            ((R.PA (.pauli .X)).op (validAnswer b x)) -
          smulKron 1 (Honest.pauliXReadout (some x))) =
        (w.N.N.reg (QLD.Honest.Register F m)).stateSqNorm
          (w.Φ.ΦA ((R.PA (.pauli .X)).op (.pauliAns ((Weyl.binEquiv b).symm x))) -
            smulKron 1 (Weyl.proj Weyl.wX ((Weyl.binEquiv b).symm x))) := by
      intro x
      have e1 : smulKron (1 : w.N.𝒜) (Honest.pauliXReadout (some x)) =
          (w.N.N.regRelabel (Weyl.binEquiv (n := Fin m → Bool) b).symm).ΦA
            (smulKron 1 (Weyl.proj Weyl.wX ((Weyl.binEquiv b).symm x))) := by
        rw [regRelabel_ΦA, ← binaryX b hb x]
        rfl
      rw [LocalIsometry.comp_ΦA, e1, ← map_sub,
        LocalIsometry.stateSqNorm_of_W_ψ (w.N.N.regRelabel_W_ψ _)]
      rfl
    rw [Finset.sum_congr rfl (fun x _ => hx x)]
    exact ((Equiv.sum_comp (Weyl.binEquiv (n := Fin m → Bool) b).symm (fun x =>
      (w.N.N.reg (QLD.Honest.Register F m)).stateSqNorm
        (w.Φ.ΦA ((R.PA (.pauli .X)).op (.pauliAns x)) -
          smulKron 1 (Weyl.proj Weyl.wX x))))).le.trans w.X_error
  Z_error := by
    have hz : ∀ z : Seed m t, (w.N.N.reg (Seed m t)).swap.stateSqNorm
        (((w.N.N.regRelabel (Weyl.binEquiv (n := Fin m → Bool) b).symm).comp w.Φ).ΦB
            ((R.PB (.pauli .Z)).op (validAnswer b z)) -
          smulKron 1 (readout (some : Seed m t → Option (Seed m t)) (some z))) =
        (w.N.N.reg (QLD.Honest.Register F m)).swap.stateSqNorm
          (w.Φ.ΦB ((R.PB (.pauli .Z)).op (.pauliAns ((Weyl.binEquiv b).symm z))) -
            smulKron 1 (Weyl.proj Weyl.wZ ((Weyl.binEquiv b).symm z))) := by
      intro z
      have e1 : smulKron (1 : w.N.ℬ) (readout (some : Seed m t → Option (Seed m t)) (some z)) =
          (w.N.N.regRelabel (Weyl.binEquiv (n := Fin m → Bool) b).symm).ΦB
            (smulKron 1 (Weyl.proj Weyl.wZ ((Weyl.binEquiv b).symm z))) := by
        rw [regRelabel_ΦB, ← binaryZ b hb z]
        rfl
      rw [LocalIsometry.comp_ΦB, e1, ← map_sub,
        LocalIsometry.swap_stateSqNorm_of_W_ψ (w.N.N.regRelabel_W_ψ _)]
      rfl
    rw [Finset.sum_congr rfl (fun z _ => hz z)]
    exact ((Equiv.sum_comp (Weyl.binEquiv (n := Fin m → Bool) b).symm (fun z =>
      (w.N.N.reg (QLD.Honest.Register F m)).swap.stateSqNorm
        (w.Φ.ΦB ((R.PB (.pauli .Z)).op (.pauliAns z)) -
          smulKron 1 (Weyl.proj Weyl.wZ z))))).le.trans w.Z_error

end MIPRE.Introspection.RestrictedSoundness
end

end

/- MIPRE.Background.Introspection.QLDExtractionAdapter -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/




section

/-! # Actual QLD soundness witnesses in the introspection interface

QLD reads all wrongly formatted Pauli answers as zero. The interface used by
introspection instead records the genuine full-register answer effects. Legal
Pauli support identifies those effects exactly, including at the zero register.

Stated in a bipartite model (Phase 4 of `planning/mipco-track.md`): the Pauli basis test enters as
the hypothesis that it is sound in the model of the strategy (`QLD.SoundIn ω M`), in the shape and
at the error `qldErr` of `thm:qld`. Its universal constants are those of `qldErr` in closed form
(`QLD.exists_qldErr_le`), a fact about that function alone, so they are fixed once for every model.
The ancilla of the conclusion is an abstract ancilla model, which needs no numbering.
-/

noncomputable section
namespace MIPRE.Introspection.RestrictedSoundness
open Matrix Finset Classical
set_option linter.unusedSectionVars false

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
  [Algebra (ZMod 2) F] {m d : ℕ} [NeZero m]

/-- Only the two full-register measurements require legal support. -/
def PauliSupported {R : Type*} [Ring R] [StarRing R] [PartialOrder R] [StarOrderedRing R]
    (P : QLD.Question F m → POVMIn (QLD.Answer F m d) R) : Prop :=
  ∀ W a, (QLD.Question.pauli W).fmtOk a = false → (P (.pauli W)).op a = 0

theorem rdPauliVec_op_of_supported {R : Type*} [Ring R] [StarRing R] [PartialOrder R]
    [StarOrderedRing R] (P : QLD.Question F m → POVMIn (QLD.Answer F m d) R)
    (hP : PauliSupported P) (W : QLD.Bas) (x : QLD.Honest.Register F m) :
    ((P (.pauli W)).map QLD.rdPauliVec).op x = (P (.pauli W)).op (.pauliAns x) := by
  rw [POVMIn.map_op]
  refine Finset.sum_eq_single (s := univ.filter (fun a : QLD.Answer F m d => QLD.rdPauliVec a = x))
    (f := fun a => (P (.pauli W)).op a) (.pauliAns x) ?_ ?_
  · intro a ha hne
    have hx := (Finset.mem_filter.mp ha).2
    cases a <;> try exact hP W _ rfl
    simp only [QLD.rdPauliVec] at hx
    exact (hne (congrArg QLD.Answer.pauliAns hx)).elim
  · intro hn
    exact (hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)).elim

/-- The stronger parsed support property furnished by the executable decoder. -/
def ParsedPauliSupported {V A J R : Type*} [Fintype V] [Fintype A] [Fintype J] [Ring R]
    [StarRing R] [PartialOrder R] [StarOrderedRing R] {ℓ : ℕ}
    (M : (QuestionType QLD.Ty ℓ × (J → ZMod 2)) →
      POVMIn (ParsedAnswer V A (QLD.Answer F m d)) R) : Prop :=
  ∀ W a, (M (.inl (.pauli W),0)).op a ≠ 0 → ∃ x, a = .pauli (.pauliAns x)

/-- Scalar completion has no malformed mass when the parsed measurement only
has genuine full-register outcomes. -/
theorem completePauliPOVM_invalid_of_supported {V A R : Type*} [Fintype V] [Fintype A] [Ring R]
    [StarRing R] [PartialOrder R] [StarOrderedRing R]
    (M : POVMIn (ParsedAnswer V A (QLD.Answer F m d)) R)
    (hM : ∀ a, M.op a ≠ 0 → ∃ x, a = .pauli (.pauliAns x))
    (W : QLD.Bas) (a : QLD.Answer F m d)
    (ha : (QLD.Question.pauli W).fmtOk a = false) :
    (completePauliPOVM (.val 0) M).op a = 0 := by
  rw [completePauliPOVM_mats]
  apply Finset.sum_eq_zero
  intro c hc
  by_contra hn
  obtain ⟨x,rfl⟩ := hM c hn
  have he : QLD.Answer.pauliAns x = a := (Finset.mem_filter.mp hc).2
  rw [← he] at ha
  cases ha

/-- Fix the universal QLD constants once, before any verifier parameters: those of the closed
form of `qldErr` (`QLD.exists_qldErr_le`). -/
def qldCoefficient : ℝ := QLD.exists_qldErr_le.choose
def qldExponent : ℝ := QLD.exists_qldErr_le.choose_spec.choose

theorem qldCoefficient_one_le : 1 ≤ qldCoefficient :=
  QLD.exists_qldErr_le.choose_spec.choose_spec.1

theorem qldExponent_pos : 0 < qldExponent :=
  QLD.exists_qldErr_le.choose_spec.choose_spec.2.1

theorem qldExponent_lt_one : qldExponent < 1 :=
  QLD.exists_qldErr_le.choose_spec.choose_spec.2.2.1

theorem qldErr_le_errShape (ε : ℝ) (m d q : ℕ) (hε : 0 ≤ ε) (hm : 1 ≤ m) (hd : 1 ≤ d)
    (hq : 2 ≤ q) :
    QLD.qldErr (min ε 1) m d q ≤ QLD.errShape qldCoefficient qldExponent ε m d q :=
  QLD.exists_qldErr_le.choose_spec.choose_spec.2.2.2 ε m d q hε hm hd hq

variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
  [PartialOrder ℬ] [StarOrderedRing ℬ]

/-- The Pauli basis test's conclusion, read at the genuine full-register answers. -/
def FieldExtraction.ofQLD {M : BipartiteModel 𝒞 𝒜 ℬ} {hm : m ∣ Fintype.card F}
    {R : M.ProjStrat (QLD.qldGame (d := d) hm)} {δ : ℝ} (E : QLD.Extraction M hm R δ)
    (hA : PauliSupported R.PA) (hB : PauliSupported R.PB) : FieldExtraction M hm R δ where
  N := E.N
  Φ := E.Φ
  state_error := E.state_error
  X_error := by
    simpa only [rdPauliVec_op_of_supported R.PA hA, QLD.weylOf] using E.alice_error .X
  Z_error := by
    simpa only [rdPauliVec_op_of_supported R.PB hB, QLD.weylOf] using E.bob_error .Z

/-- **The Pauli basis test in the model of the strategy yields the genuine-answer extraction**,
at the universal constants, for every strategy supported on correctly formatted Pauli answers;
its ancilla model is dominated by the value model. -/
theorem fieldExtraction_exists {ω : ValueModel} {M : BipartiteModel 𝒞 𝒜 ℬ}
    (hQ : QLD.SoundIn ω M) (hm : m ∣ Fintype.card F) (hd : 1 ≤ d)
    (R : M.ProjStrat (QLD.qldGame (d := d) hm))
    (hA : PauliSupported R.PA) (hB : PauliSupported R.PB)
    {ε : ℝ} (hε : 0 ≤ ε) (hfail : 1 - R.value ≤ ε) :
    ∃ w : FieldExtraction M hm R
      (QLD.errShape qldCoefficient qldExponent ε m d (Fintype.card F)),
      ω.DominatesPOVM w.N.N := by
  have hv : 0 ≤ R.value := R.value_nonneg
  obtain ⟨E, hE⟩ := hQ hm hd R (le_min hε zero_le_one) (le_min hfail (by linarith))
  have hq : 2 ≤ Fintype.card F := by
    have := Fintype.one_lt_card (α := F)
    omega
  exact ⟨(FieldExtraction.ofQLD E hA hB).mono
    (qldErr_le_errShape ε m d (Fintype.card F) hε
      (Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)) hd hq), hE⟩

/-- The degree-one specialization has exactly the error used by the canonical
parameter estimates, with no change to the QLD exponent or tail. -/
theorem degreeOne_fieldExtraction_exists {ω : ValueModel} {M : BipartiteModel 𝒞 𝒜 ℬ}
    (hQ : QLD.SoundIn ω M) (hm : m ∣ Fintype.card F)
    (R : M.ProjStrat (QLD.qldGame (d := 1) hm))
    (hA : PauliSupported R.PA) (hB : PauliSupported R.PB)
    {ε : ℝ} (hε : 0 ≤ ε) (hfail : 1 - R.value ≤ ε) :
    ∃ w : FieldExtraction M hm R
      (PauliErrorParameters.qldError qldCoefficient qldExponent m (Fintype.card F) ε),
      ω.DominatesPOVM w.N.N := by
  obtain ⟨w, hw⟩ := fieldExtraction_exists hQ hm le_rfl R hA hB hε hfail
  exact ⟨w.mono (le_of_eq (by
    simp only [QLD.errShape, PauliErrorParameters.qldError, Nat.cast_one, mul_one, neg_mul])), hw⟩

variable {t ℓ : ℕ} {A : Type} [Fintype A] [Nonempty A]

/-- **The extraction for the restricted strategy** (`lem:intro-pauli-extraction`). In a model where
the Pauli basis test is sound with `ω`, let a projective strategy of the binary parsed introspection
game fail with probability at most `ε`, and let its two full-register Pauli measurements have
outcomes only at full-register answers. Then its restriction to the Pauli basis game has an
extraction in binary coordinates at the error `δ_qld(Nε, m, d, q)` of the universal constants, with
`N` the number of ordered edges of the typed graph, and its ancilla model is dominated by `ω`: the
restriction fails with probability at most `Nε` (`PauliRestriction.strategy_failure_le`), keeps the
support (`completePauliPOVM_invalid_of_supported`), so the test applies at the genuine answers
(`fieldExtraction_exists`), and the register is relabelled as qubits along a self-dual basis
(`FieldExtraction.toBinary`). -/
theorem exists_extraction {ω : ValueModel} {M : BipartiteModel 𝒞 𝒜 ℬ} (hQ : QLD.SoundIn ω M)
    (hm : m ∣ Fintype.card F) (hd : 1 ≤ d) (b : Module.Basis (Fin t) (ZMod 2) F)
    (hb : LowDegree.IsSelfDualBasis b) (L : Bool → CL.CLFun (ZMod 2) (BinaryComplete.Coord m t) ℓ)
    (D : BinaryComplete.Seed m t → BinaryComplete.Seed m t → A → A → Bool)
    (S : M.ProjStrat (PauliRestriction.fullGame hm b L (BinaryComplete.project (d := d) b) D))
    (hA : ParsedPauliSupported S.PA) (hB : ParsedPauliSupported S.PB) {ε : ℝ} (hε : 0 ≤ ε)
    (hfail : 1 - S.value ≤ ε) :
    ∃ E : Extraction M hm b (restriction hm b L D S)
        (QLD.errShape qldCoefficient qldExponent (edgeCount ℓ * ε) m d (Fintype.card F)),
      ω.DominatesPOVM E.N.N := by
  have hA' : PauliSupported (restriction hm b L D S).PA := fun W a ha => by
    rw [PauliRestriction.strategy_pauli_A]
    exact completePauliPOVM_invalid_of_supported _ (hA W) W a ha
  have hB' : PauliSupported (restriction hm b L D S).PB := fun W a ha => by
    rw [PauliRestriction.strategy_pauli_B]
    exact completePauliPOVM_invalid_of_supported _ (hB W) W a ha
  have he : 0 ≤ edgeCount ℓ * ε := mul_nonneg (zero_le_one.trans (edgeCount_one_le ℓ)) hε
  obtain ⟨w, hw⟩ := fieldExtraction_exists hQ hm hd (restriction hm b L D S) hA' hB' he
    (PauliRestriction.strategy_failure_le hm b L (BinaryComplete.project b) D S _ _ hfail)
  exact ⟨w.toBinary b hb, hw⟩

end MIPRE.Introspection.RestrictedSoundness
end

end

/- MIPRE.Background.Introspection.NumberedSoundness -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # Source soundness with the actual finite register numbering

Coordinate relabeling is performed on the intrinsic quotient predicate. Dual
answers are only canonicalized afterwards in binary coordinates. Thus no
equivariance of the chosen canonical complement is used.

Stated in a bipartite model (Phase 4 of `planning/mipco-track.md`): the strategy is a projective
strategy of any model `M`, every transport keeps it in `M`, and the Pauli basis test enters as its
soundness in `M` (`QLD.SoundIn ω M`); the value is that of the value model `ω`.
-/

noncomputable section
namespace MIPRE.Introspection.NumberedSoundness
open Matrix Finset CL Classical BinaryComplete RestrictedSoundness
set_option linter.unusedSectionVars false

variable {F A I : Type} [Field F] [Fintype F] [DecidableEq F]
  [Algebra (ZMod 2) F] [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype I] [DecidableEq I] {m t d ℓ : ℕ} [NeZero m]
  (e : I ≃ Coord m t) (L : Bool → CLFun (ZMod 2) I ℓ)
  (D : (I → ZMod 2) → (I → ZMod 2) → A → A → Bool)
  (hm : m ∣ Fintype.card F) (b : Module.Basis (Fin t) (ZMod 2) F)
  (χ : F → Fin m) (π : F ≃ F)

theorem reindexedGame_eq :
    AuxiliaryQuotient.reindexedGame e QLD.adj (.pauli .X) (.pauli .Z)
      (QLD.PauliCL.ExplicitSeed.binaryPresentation χ b) L
      (NumberedComplete.project (d := d) e b) D (ExplicitGame.pauliCheck hm π b) =
      BinaryComplete.explicitQuotientGame (d := d)
        (SourceReindex.family e L) (SourceReindex.decider e D) hm b χ π := by
  have hproj : (fun a : QLD.Answer F m d =>
      reindexEquiv e (NumberedComplete.project e b a)) = BinaryComplete.project b := by
    funext a
    exact (reindexEquiv e).apply_symm_apply _
  change AuxiliaryQuotient.game _ _ _ _ _ _ _ _ = _
  rw [hproj]
  rfl

variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
  [PartialOrder ℬ] [StarOrderedRing ℬ] {M : BipartiteModel 𝒞 𝒜 ℬ}

/-- Relabel all answer coordinates, in the same model. -/
abbrev coordinateStrategy (S : M.ProjStrat (NumberedComplete.game (d := d) e L D hm b χ π)) :=
  (AuxiliaryQuotient.reindexedStrategy e QLD.adj (.pauli .X) (.pauli .Z)
    (QLD.PauliCL.ExplicitSeed.binaryPresentation χ b) L
    (NumberedComplete.project e b) D (ExplicitGame.pauliCheck hm π b) S).restrict
      (BinaryComplete.explicitQuotientGame (SourceReindex.family e L)
        (SourceReindex.decider e D) hm b χ π) id id

theorem coordinateStrategy_failure_le
    (S : M.ProjStrat (NumberedComplete.game (d := d) e L D hm b χ π))
    {ε : ℝ} (hS : 1 - S.value ≤ ε) :
    1 - (coordinateStrategy e L D hm b χ π S).value ≤ ε := by
  have hv : (coordinateStrategy e L D hm b χ π S).value =
      (AuxiliaryQuotient.reindexedStrategy e QLD.adj (.pauli .X) (.pauli .Z)
        (QLD.PauliCL.ExplicitSeed.binaryPresentation χ b) L
        (NumberedComplete.project e b) D (ExplicitGame.pauliCheck hm π b) S).value :=
    (M.povmValue_congr_game (fun _ _ => by rw [reindexedGame_eq e L D hm b χ π])
      (fun _ _ _ _ => by rw [reindexedGame_eq e L D hm b χ π]) _ _).symm
  rw [hv, AuxiliaryQuotient.reindexedStrategy_value]
  exact hS

/-- Decode quotient duals in binary coordinates. -/
abbrev explicitStrategy (S : M.ProjStrat (NumberedComplete.game (d := d) e L D hm b χ π)) :
    M.ProjStrat (ExplicitGame.game hm χ π b (SourceReindex.family e L)
      (BinaryComplete.project (d := d) b) (SourceReindex.decider e D)) :=
  AuxiliaryQuotient.decodedStrategy QLD.adj (.pauli .X) (.pauli .Z)
      (QLD.PauliCL.ExplicitSeed.binaryPresentation χ b) (SourceReindex.family e L)
      (BinaryComplete.project b) (SourceReindex.decider e D) (ExplicitGame.pauliCheck hm π b)
      (coordinateStrategy e L D hm b χ π S)

/-- Undo the explicit seed selector after decoding the quotient duals. -/
abbrev legacyStrategy (S : M.ProjStrat (NumberedComplete.game (d := d) e L D hm b χ π)) :=
  ExplicitGame.toLegacy hm χ π b (SourceReindex.family e L) (BinaryComplete.project b)
    (SourceReindex.decider e D) (explicitStrategy e L D hm b χ π S)

theorem legacyStrategy_failure_le
    (S : M.ProjStrat (NumberedComplete.game (d := d) e L D hm b χ π))
    (hL : ∀ w, (L w).SupportedOn univ) (hχ : ∀ s, LIDT.CL.chi hm (π s) = χ s)
    {ε : ℝ} (hS : 1 - S.value ≤ ε) :
    1 - (legacyStrategy e L D hm b χ π S).value ≤ ε := by
  have hv := ExplicitGame.toLegacy_value hm χ π hχ b (SourceReindex.family e L)
    (BinaryComplete.project b) (SourceReindex.decider e D) (explicitStrategy e L D hm b χ π S)
  apply (congrArg (fun x : ℝ => 1 - x) hv).le.trans
  apply AuxiliaryQuotient.decodedStrategy_failure_le
  · intro w
    simpa only [SourceReindex.family, map_univ_equiv] using (hL w).reindex e
  · exact coordinateStrategy_failure_le e L D hm b χ π S hS

theorem legacyStrategy_supported_A
    (S : M.ProjStrat (NumberedComplete.game (d := d) e L D hm b χ π))
    (hS : ParsedPauliSupported S.PA) :
    ParsedPauliSupported (legacyStrategy e L D hm b χ π S).PA := by
  intro W a ha
  have he := ExplicitGame.toLegacy_pauli_A hm χ π b (SourceReindex.family e L)
    (BinaryComplete.project b) (SourceReindex.decider e D)
    (explicitStrategy e L D hm b χ π S) W
  have hd := AuxiliaryQuotient.decodedStrategy_pauli_A QLD.adj (.pauli .X) (.pauli .Z)
    (QLD.PauliCL.ExplicitSeed.binaryPresentation χ b) (SourceReindex.family e L)
    (BinaryComplete.project b) (SourceReindex.decider e D) (ExplicitGame.pauliCheck hm π b)
    (coordinateStrategy e L D hm b χ π S) (.pauli W) 0 a
  have hc : (S.PA (.inl (.pauli W),0)).op ((AuxiliaryQuotient.answerEquiv e).symm a) ≠ 0 := by
    intro hz
    apply ha
    rw [he, hd]
    exact (AuxiliaryQuotient.reindexedStrategy_PA_op e QLD.adj (.pauli .X) (.pauli .Z)
      (QLD.PauliCL.ExplicitSeed.binaryPresentation χ b) L
      (NumberedComplete.project e b) D (ExplicitGame.pauliCheck hm π b) S _ a).trans hz
  obtain ⟨x,hx⟩ := hS W _ hc
  exact ⟨x, (Equiv.symm_apply_eq (e := AuxiliaryQuotient.answerEquiv e)).mp hx⟩

theorem legacyStrategy_supported_B
    (S : M.ProjStrat (NumberedComplete.game (d := d) e L D hm b χ π))
    (hS : ParsedPauliSupported S.PB) :
    ParsedPauliSupported (legacyStrategy e L D hm b χ π S).PB := by
  intro W a ha
  have he := ExplicitGame.toLegacy_pauli_B hm χ π b (SourceReindex.family e L)
    (BinaryComplete.project b) (SourceReindex.decider e D)
    (explicitStrategy e L D hm b χ π S) W
  have hd := AuxiliaryQuotient.decodedStrategy_pauli_B QLD.adj (.pauli .X) (.pauli .Z)
    (QLD.PauliCL.ExplicitSeed.binaryPresentation χ b) (SourceReindex.family e L)
    (BinaryComplete.project b) (SourceReindex.decider e D) (ExplicitGame.pauliCheck hm π b)
    (coordinateStrategy e L D hm b χ π S) (.pauli W) 0 a
  have hc : (S.PB (.inl (.pauli W),0)).op ((AuxiliaryQuotient.answerEquiv e).symm a) ≠ 0 := by
    intro hz
    apply ha
    rw [he, hd]
    exact (AuxiliaryQuotient.reindexedStrategy_PB_op e QLD.adj (.pauli .X) (.pauli .Z)
      (QLD.PauliCL.ExplicitSeed.binaryPresentation χ b) L
      (NumberedComplete.project e b) D (ExplicitGame.pauliCheck hm π b) S _ a).trans hz
  obtain ⟨x,hx⟩ := hS W _ hc
  exact ⟨x, (Equiv.symm_apply_eq (e := AuxiliaryQuotient.answerEquiv e)).mp hx⟩

/-- The precise actual QLD strategy used by the numbered source-game theorem. -/
abbrev qldStrategy (S : M.ProjStrat (NumberedComplete.game (d := d) e L D hm b χ π)) :=
  restriction hm b (SourceReindex.family e L) (SourceReindex.decider e D)
    (legacyStrategy e L D hm b χ π S)

theorem qldStrategy_supported_A
    (S : M.ProjStrat (NumberedComplete.game (d := d) e L D hm b χ π))
    (hS : ParsedPauliSupported S.PA) :
    PauliSupported (qldStrategy e L D hm b χ π S).PA := by
  intro W a ha
  rw [PauliRestriction.strategy_pauli_A]
  exact completePauliPOVM_invalid_of_supported _
    (legacyStrategy_supported_A e L D hm b χ π S hS W) W a ha

theorem qldStrategy_supported_B
    (S : M.ProjStrat (NumberedComplete.game (d := d) e L D hm b χ π))
    (hS : ParsedPauliSupported S.PB) :
    PauliSupported (qldStrategy e L D hm b χ π S).PB := by
  intro W a ha
  rw [PauliRestriction.strategy_pauli_B]
  exact completePauliPOVM_invalid_of_supported _
    (legacyStrategy_supported_B e L D hm b χ π S hS W) W a ha

/-- A witness about the actual restricted strategy gives the source bound in
the original finite coordinates, with no coordinate or quotient penalty, in every value model
dominating the witness's ancilla model. -/
theorem quantumValue_ge_of_extraction (ω : ValueModel)
    (S : M.ProjStrat (NumberedComplete.game (d := d) e L D hm b χ π))
    (hb : LowDegree.IsSelfDualBasis b) (hL : ∀ w, (L w).ExactlyOn univ)
    (hχ : ∀ s, LIDT.CL.chi hm (π s) = χ s) {ε δ : ℝ}
    (hδ : 0 ≤ δ) (hS : 1 - S.value ≤ ε)
    (w : FieldExtraction M hm (qldStrategy e L D hm b χ π S) δ)
    (hω : ω.DominatesPOVM w.N.N) :
    1 - validSoundnessCoefficient ℓ (edgeCount ℓ) *
      iteratedRoot (6 * ℓ + 2) (max ε δ) ≤ ω.val (Honest.sourceGame L D) := by
  have hv := RestrictedSoundness.quantumValue_ge_of_extraction hm b
    (SourceReindex.family e L) (SourceReindex.decider e D)
    (legacyStrategy e L D hm b χ π S) (SourceReindex.exactlyOn e L hL) ω hδ
    (legacyStrategy_failure_le e L D hm b χ π S (fun w => (hL w).supportedOn) hχ hS)
    (w.toBinary b hb) hω
  exact hv.trans_eq (SourceReindex.quantumValue_eq ω e L D)

/-- Uniform profile absorption only needs a witness for this restriction,
rather than an extraction hypothesis quantified over arbitrary strategies. -/
theorem quantumValue_ge_of_errorProfile (ω : ValueModel)
    (S : M.ProjStrat (NumberedComplete.game (d := d) e L D hm b χ π))
    (hb : LowDegree.IsSelfDualBasis b) (hL : ∀ w, (L w).ExactlyOn univ)
    (hχ : ∀ s, LIDT.CL.chi hm (π s) = χ s)
    {a β x ε : ℝ} (ha : 1 ≤ a) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hx : 1 ≤ x) (hε : 0 ≤ ε) (hS : 1 - S.value ≤ ε)
    (w : FieldExtraction M hm (qldStrategy e L D hm b χ π S)
      (errorProfile a β x (edgeCount ℓ * ε)))
    (hω : ω.DominatesPOVM w.N.N) :
    1 - errorProfile (profileCoefficient ℓ a β) (β * rootExponent (6 * ℓ + 2)) x ε ≤
      ω.val (Honest.sourceGame L D) := by
  have he0 : 0 ≤ edgeCount ℓ := (by norm_num : (0 : ℝ) ≤ 1).trans (edgeCount_one_le ℓ)
  have hδ := errorProfile_nonneg (a := a) (b := β) (x := x)
    (by linarith) (by linarith) (mul_nonneg he0 hε)
  have hv := quantumValue_ge_of_extraction e L D hm b χ π ω S hb hL hχ hδ hS w hω
  exact errorProfile_of_restricted_bound (6 * ℓ + 2)
    (by linarith [validSoundnessCoefficient_one_le ℓ he0]) ha hβ0 hβ1
    (edgeCount_one_le ℓ) hx hε le_rfl (ω.nonneg _) hv

theorem qldStrategy_failure_le
    (S : M.ProjStrat (NumberedComplete.game (d := d) e L D hm b χ π))
    (hL : ∀ w, (L w).SupportedOn univ) (hχ : ∀ s, LIDT.CL.chi hm (π s) = χ s)
    {ε : ℝ} (hS : 1 - S.value ≤ ε) :
    1 - (qldStrategy e L D hm b χ π S).value ≤ edgeCount ℓ * ε :=
  PauliRestriction.strategy_failure_le hm b (SourceReindex.family e L)
    (BinaryComplete.project b) (SourceReindex.decider e D)
    (legacyStrategy e L D hm b χ π S) (.val 0) (.val 0)
    (legacyStrategy_failure_le e L D hm b χ π S hL hχ hS)

/-- The Pauli basis test, sound in the model of the strategy, supplies the extraction witness; no
external extraction hypothesis remains. Only decoder-enforced Pauli support is used. -/
theorem quantumValue_ge_of_qld {ω : ValueModel} (hQ : QLD.SoundIn ω M)
    (S : M.ProjStrat (NumberedComplete.game (d := d) e L D hm b χ π))
    (hd : 1 ≤ d) (hb : LowDegree.IsSelfDualBasis b)
    (hL : ∀ w, (L w).ExactlyOn univ) (hχ : ∀ s, LIDT.CL.chi hm (π s) = χ s)
    (hA : ParsedPauliSupported S.PA) (hB : ParsedPauliSupported S.PB)
    {ε : ℝ} (hε : 0 ≤ ε) (hS : 1 - S.value ≤ ε) :
    1 - validSoundnessCoefficient ℓ (edgeCount ℓ) * iteratedRoot (6 * ℓ + 2)
      (max ε (QLD.errShape qldCoefficient qldExponent (edgeCount ℓ * ε)
        m d (Fintype.card F))) ≤ ω.val (Honest.sourceGame L D) := by
  have hη : 0 ≤ edgeCount ℓ * ε := mul_nonneg
    ((by norm_num : (0 : ℝ) ≤ 1).trans (edgeCount_one_le ℓ)) hε
  obtain ⟨w, hw⟩ := fieldExtraction_exists hQ hm hd (qldStrategy e L D hm b χ π S)
    (qldStrategy_supported_A e L D hm b χ π S hA)
    (qldStrategy_supported_B e L D hm b χ π S hB) hη
    (qldStrategy_failure_le e L D hm b χ π S (fun w => (hL w).supportedOn) hχ hS)
  exact quantumValue_ge_of_extraction e L D hm b χ π ω S hb hL hχ
    (QLD.errShape_nonneg (by linarith [qldCoefficient_one_le]) hη) hS w hw

section Canonical
open SourceCompiler PauliSamplerParameters

local instance canonical_neZero (c lam n : ℕ) : NeZero (registerPower c lam n) :=
  ⟨Nat.ne_of_gt (registerPower_pos c lam n)⟩

/-- Uniform soundness for the actual canonical field and register parameters,
on the source's original coordinate type. All QLD tails are absorbed. -/
theorem canonical_quantumValue_ge
    (c lam n : ℕ) (hc : 2 ≤ c)
    (hcb : 2 * qldCoefficient + 2 ≤ (c : ℝ) * qldExponent)
    (hx : 2 ≤ lam * n) (hq : Fintype.card F = 2 ^ fieldBits c lam n)
    (hm : registerPower c lam n ∣ Fintype.card F)
    (b : Module.Basis (Fin (fieldBits c lam n)) (ZMod 2) F)
    (hb : LowDegree.IsSelfDualBasis b)
    (e : I ≃ Coord (registerPower c lam n) (fieldBits c lam n))
    (L : Bool → CLFun (ZMod 2) I ℓ)
    (D : (I → ZMod 2) → (I → ZMod 2) → A → A → Bool)
    (hL : ∀ w, (L w).ExactlyOn univ)
    (χ : F → Fin (registerPower c lam n)) (π : F ≃ F)
    (hχ : ∀ s, LIDT.CL.chi hm (π s) = χ s)
    {ω : ValueModel} (hQ : QLD.SoundIn ω M)
    (S : M.ProjStrat (NumberedComplete.game (d := 1) e L D hm b χ π))
    (hA : ParsedPauliSupported S.PA) (hB : ParsedPauliSupported S.PB)
    {ε : ℝ} (hε : 0 ≤ ε) (hS : 1 - S.value ≤ ε) :
    1 - errorProfile
      (profileCoefficient ℓ (PauliErrorParameters.profileCoefficient qldCoefficient c) qldExponent)
      (qldExponent * rootExponent (6 * ℓ + 2)) (lam * n) ε ≤
      ω.val (Honest.sourceGame L D) := by
  have hη : 0 ≤ edgeCount ℓ * ε := mul_nonneg
    ((by norm_num : (0 : ℝ) ≤ 1).trans (edgeCount_one_le ℓ)) hε
  obtain ⟨w, hw⟩ := degreeOne_fieldExtraction_exists hQ hm (qldStrategy e L D hm b χ π S)
    (qldStrategy_supported_A e L D hm b χ π S hA)
    (qldStrategy_supported_B e L D hm b χ π S hB) hη
    (qldStrategy_failure_le e L D hm b χ π S (fun w => (hL w).supportedOn) hχ hS)
  refine quantumValue_ge_of_errorProfile e L D hm b χ π ω S hb hL hχ
    (PauliErrorParameters.profileCoefficient_one_le qldCoefficient c)
    qldExponent_pos qldExponent_lt_one.le
    (by exact_mod_cast (show 1 ≤ lam * n by omega)) hε hS (w.mono ?_) hw
  rw [hq]
  exact PauliErrorParameters.canonical_qldError_le_profile qldCoefficient_one_le
    qldExponent_pos qldExponent_lt_one.le c hc hcb lam n hx (edgeCount ℓ * ε) hη

end Canonical

end MIPRE.Introspection.NumberedSoundness
end

end

/- MIPRE.Background.Introspection.CompiledSoundness -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # Soundness of the actual compiled introspection verifier

The compiled strategy is restricted through finite detyping, decoded to the
canonical quotient game, and passed to the proved QLD theorem. Coordinate
padding is removed and the fixed detyping factor is absorbed into the uniform
error profile. The answer budget may be any budget above the enforced cutoff.

Stated in a value model (Phase 4 of `planning/mipco-track.md`): a raw strategy is a projective
strategy of a model in which the Pauli basis test is sound (`QLD.SoundIn ω M`), and the output's
value is that of any value model approached by such strategies (`QLD.ApproxSoundIn ω`) and by the
projective strategies of the models it dominates (`ValueModel.ProjApprox`, for the padding). Both
hold for `val*` (`QLD.approxSoundIn_tensor`, `ValueModel.tensor_projApprox`) and, when the test
is sound in every commuting-operator model, for `ω_co`.
-/

noncomputable section
namespace MIPRE.Introspection.CompiledSoundness
open CL Cost SourceCompiler PauliSamplerParameters RestrictedSoundness DecisionCompiler
set_option linter.unusedSectionVars false

def sourceCoefficient (c : ℕ) : ℝ :=
  profileCoefficient 7 (PauliErrorParameters.profileCoefficient qldCoefficient c) qldExponent

def exponent : ℝ := qldExponent * rootExponent (6 * 7 + 2)

def coefficient (c : ℕ) : ℝ :=
  powerCoefficient (max 1 (detypingLoss ^ exponent)) (sourceCoefficient c) 1

theorem sourceCoefficient_one_le (c : ℕ) : 1 ≤ sourceCoefficient c :=
  profileCoefficient_one_le _ _ _

theorem coefficient_one_le (c : ℕ) : 1 ≤ coefficient c := one_le_powerCoefficient _ _ _

theorem exponent_pos : 0 < exponent := mul_pos qldExponent_pos (rootExponent_pos _)

theorem exponent_le_one : exponent ≤ 1 :=
  (power_exponent_bounds qldExponent_pos qldExponent_lt_one.le
    (rootExponent_pos _) (rootExponent_le_one _)).2

theorem scale_error {x ε : ℝ} (c : ℕ) (hx : 1 ≤ x) (hε : 0 ≤ ε) :
    errorProfile (sourceCoefficient c) exponent x (detypingLoss * ε) ≤
      errorProfile (coefficient c) exponent x ε := by
  have h := errorProfile_scaled_power (C := 1) (a := sourceCoefficient c)
    (b := exponent) (c := detypingLoss) (r := 1) (x := x) (ε := ε)
    (by norm_num) (by linarith [sourceCoefficient_one_le c]) detypingLoss_nonneg
    (by norm_num) le_rfl hx hε
  simpa only [coefficient, Real.rpow_one, one_mul, mul_one] using h

local instance power_neZero (c lam n : ℕ) : NeZero (registerPower c lam n) :=
  ⟨Nat.ne_of_gt (registerPower_pos c lam n)⟩

variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
  [PartialOrder ℬ] [StarOrderedRing ℬ]

/-- A raw typed strategy, in a model where the Pauli basis test is sound, already gives the
original verifier's source value, in every value model approached by projective strategies. -/
theorem source_value_ge_of_raw (ω : ValueModel) (hω : ω.ProjApprox) (c : ℕ) (hc : 2 ≤ c)
    (he : Even c) (hcb : 2 * qldCoefficient + 2 ≤ (c : ℝ) * qldExponent)
    (U : ClockedUniversalMachine) {lam n : ℕ}
    (V : Verifier 7) (hV : V.IsBounded lam) (hn : 1 ≤ n) {M : BipartiteModel 𝒞 𝒜 ℬ}
    (hQ : QLD.SoundIn ω M)
    (S : M.ProjStrat (rawGame c (by omega) he U (V.sampler.prog,V.decider.prog) lam n))
    {ε : ℝ} (hε : 0 ≤ ε) (hS : 1 - S.value ≤ ε) :
    1 - errorProfile (sourceCoefficient c) exponent (lam * n) ε ≤
      V.val ω (2^n) ((2^n)^lam) := by
  have hc1 : 1 ≤ c := by omega
  have hx : 2 ≤ lam * n := calc
    2 ≤ lam := hV.two_le
    _ ≤ lam * n := by simpa using Nat.mul_le_mul_left lam hn
  let hs := VerifierSource.dimension_le_registerBits hc V hV hn
  let R := CanonicalDecoded.strategy c hc1 he U lam n V hs S
  have hL : ∀ w, (AuxiliaryDecision.padded V hs w).ExactlyOn Finset.univ :=
    SourcePadding.depthFamily_exactlyOn (AuxiliaryProgram.firstEmbedding hs)
      (SourcePadding.Program.sourceFamily V n) (by decide) (fun _ => V.sampler.cl_exactlyOn _ _)
  have hv := NumberedSoundness.canonical_quantumValue_ge c lam n hc hcb hx
    (CanonicalGame.field c lam n).card_carrier (CanonicalGame.divides c hc1 lam n)
    (CanonicalGame.basis c he lam n) (SAT.shoupSelfDualNormalBasis_selfDual _ _ _)
    (CanonicalGame.numbering c lam n) (AuxiliaryDecision.padded V hs)
    (VerifierSource.paddedPredicate V hs ((2^n)^lam)) hL
    (CanonicalGame.selector c hc1 lam n) (CanonicalGame.permutation c lam n)
    (CanonicalGame.selector_eq c hc1 lam n) hQ R
    (CanonicalDecoded.supported_A c hc1 he U lam n V hs S)
    (CanonicalDecoded.supported_B c hc1 he U lam n V hs S) hε
    (CanonicalDecoded.failure_le c hc1 he U V hV hn hc hs S hS)
  exact hv.trans (VerifierSource.padded_quantumValue_le V hs hω)

/-- Soundness in exactly the ambient verifier-value form used by the pipeline, in every value
model approached by projective strategies of models where the Pauli basis test is sound. -/
theorem output_soundness (ω : ValueModel) (hω : ω.ProjApprox) (hA : QLD.ApproxSoundIn ω)
    (c : ℕ) (hc : 2 ≤ c) (he : Even c)
    (hcb : 2 * qldCoefficient + 2 ≤ (c : ℝ) * qldExponent)
    (U : ClockedUniversalMachine) (V : Verifier 7) (lam n B : ℕ) (ε : ℝ)
    (hV : V.IsBounded lam) (hn : 1 ≤ n) (hε : 0 < ε)
    (hB : outerBound c lam n ≤ B)
    (hv : 1 - ε < (DecisionCompiler.output c (by omega) he U
      (V.sampler.prog,V.decider.prog) lam).val ω n B) :
    1 - delta (coefficient c) exponent lam n ε ≤ V.val ω (2^n) ((2^n)^lam) := by
  have hc1 : 1 ≤ c := by omega
  have hl : 1 ≤ lam := by have := hV.two_le; omega
  have hx : (1 : ℝ) ≤ (lam : ℝ) * n := by
    exact_mod_cast (show 1 ≤ lam * n from Nat.mul_pos hl hn)
  rcases le_or_gt 1 ε with hε1 | hε1
  · have hd : 1 ≤ errorProfile (coefficient c) exponent ((lam : ℝ) * n) ε :=
      one_le_errorProfile (coefficient_one_le c) exponent_pos.le hx hε1
    exact (by linarith : 1 - errorProfile (coefficient c) exponent ((lam : ℝ) * n) ε ≤ 0).trans
      (ω.nonneg _)
  rw [output_val_eq_reference ω c hc1 he U (V.sampler.prog,V.decider.prog) hl hn hB] at hv
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, M, hQ, S, hS⟩ :=
    hA _ (by linarith) hv
  obtain ⟨R, hR⟩ := exists_raw_failure_le c hc1 he U (V.sampler.prog,V.decider.prog) S
    (ε := ε) (by linarith)
  have hraw := source_value_ge_of_raw ω hω c hc he hcb U V hV hn hQ R
    (mul_nonneg detypingLoss_nonneg hε.le) hR
  have hscale := scale_error c hx hε.le
  exact (sub_le_sub_left hscale 1).trans hraw

end MIPRE.Introspection.CompiledSoundness
end

end

/- MIPRE.Background.Introspection.Compiler -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/




section

/-! # Supplying the ambient introspection contract

The sampler, executable decision kernel, universal clock, all-index budgets,
honest PCC encoding, and actual QLD soundness theorem supply `Introspection 7`.
This is the ambient contract of blueprint `lem:introspection-supply`, with its
polynomial-exponent runtime convention and positive-index soundness domain.
The source-model statement for arbitrary levels remains a separate statement.

Phase 4 of `planning/mipco-track.md`: the compiler `seven` is defined with its constants chosen
explicitly, so that its soundness clause can be read in every value model
(`Introspection.seven_soundIn`): in every value model approached by projective strategies of
models where the Pauli basis test is sound, and by the projective strategies of the models it
dominates. Its `soundness` field is the instance at `val*`, where both hold
(`QLD.approxSoundIn_tensor`, `ValueModel.tensor_projApprox`); at `ω_co`, both hold as soon as the
test is sound in every commuting-operator model (`seven_soundIn_commuting`).
-/

noncomputable section
namespace MIPRE.Introspection
open Cost

/-- The compiler's parameter constant: an even constant large against the QLD constants. -/
def sevenConstant : ℕ :=
  (PauliErrorParameters.exists_even_constant RestrictedSoundness.qldCoefficient
    RestrictedSoundness.qldExponent_pos).choose

theorem sevenConstant_spec : 2 ≤ sevenConstant ∧ Even sevenConstant ∧
    2 * RestrictedSoundness.qldCoefficient + 2 ≤
      (sevenConstant : ℝ) * RestrictedSoundness.qldExponent :=
  (PauliErrorParameters.exists_even_constant RestrictedSoundness.qldCoefficient
    RestrictedSoundness.qldExponent_pos).choose_spec

theorem one_le_sevenConstant : 1 ≤ sevenConstant := by
  have := sevenConstant_spec.1
  omega

/-- The compiler's complexity constant. -/
def sevenC : ℕ :=
  (DecisionCompiler.resources_with_cutoff sevenConstant one_le_sevenConstant
    sevenConstant_spec.2.1 selfClockedUniversal).choose

theorem sevenC_spec :
    (∀ source lam n, (DecisionCompiler.output sevenConstant one_le_sevenConstant
      sevenConstant_spec.2.1 selfClockedUniversal source lam).Within n (budget sevenC lam n)) ∧
    (∀ source lam, (DecisionCompiler.output sevenConstant one_le_sevenConstant
      sevenConstant_spec.2.1 selfClockedUniversal source lam).decider.size ≤
        sevenC * (lam + 1) ^ sevenC) ∧
    ∀ lam n, DecisionCompiler.cutoffAt sevenConstant lam n ≤ ansBound sevenC lam n :=
  (DecisionCompiler.resources_with_cutoff sevenConstant one_le_sevenConstant
    sevenConstant_spec.2.1 selfClockedUniversal).choose_spec

/-- **The soundness clause of the compiler's output in a value model**: in every value model
approached by projective strategies of models where the Pauli basis test is sound, and by the
projective strategies of the models it dominates. -/
theorem sevenOutput_soundness (ω : ValueModel) (hω : ω.ProjApprox) (hA : QLD.ApproxSoundIn ω)
    (V : Verifier 7) (lam n : ℕ) (ε : ℝ) (hV : V.IsBounded lam) (hn : 1 ≤ n) (hε : 0 < ε)
    (hv : 1 - ε < (DecisionCompiler.output sevenConstant one_le_sevenConstant
      sevenConstant_spec.2.1 selfClockedUniversal (V.sampler.prog, V.decider.prog) lam).val ω n
        (ansBound sevenC lam n)) :
    1 - delta (CompiledSoundness.coefficient sevenConstant) CompiledSoundness.exponent lam n ε ≤
      V.val ω (2 ^ n) ((2 ^ n) ^ lam) := by
  apply CompiledSoundness.output_soundness ω hω hA sevenConstant sevenConstant_spec.1
    sevenConstant_spec.2.1 sevenConstant_spec.2.2 selfClockedUniversal V lam n
    (ansBound sevenC lam n) ε hV hn hε _ hv
  have hl := hV.two_le
  simpa only [DecisionCompiler.cutoffAt, show ¬(lam = 0 ∨ n = 0) by omega,
    ↓reduceIte] using sevenC_spec.2.2 lam n

/-- **The complete ambient introspection compiler for seven-level source verifiers.** Its only
rigidity input is the Pauli basis test; its soundness field is the tensor-product instance of
`sevenOutput_soundness`, where the test is the proved `thm:qld`. -/
def seven : MIPRE.Introspection 7 where
  a := CompiledSoundness.coefficient sevenConstant
  b := CompiledSoundness.exponent
  one_le_a := CompiledSoundness.coefficient_one_le sevenConstant
  b_pos := CompiledSoundness.exponent_pos
  b_le_one := CompiledSoundness.exponent_le_one
  C := sevenC
  sampler := PauliSampler.finalSampler sevenConstant one_le_sevenConstant sevenConstant_spec.2.1 7
  samplerProg := PauliSampler.finalCompiler sevenConstant 7
  samplerProg_eq := PauliSampler.finalCompiler_apply sevenConstant one_le_sevenConstant
    sevenConstant_spec.2.1 7
  compute := DecisionCompiler.compute sevenConstant selfClockedUniversal
  output := DecisionCompiler.output sevenConstant one_le_sevenConstant sevenConstant_spec.2.1
    selfClockedUniversal
  output_sampler := DecisionCompiler.output_sampler sevenConstant one_le_sevenConstant
    sevenConstant_spec.2.1 selfClockedUniversal
  output_decider := DecisionCompiler.output_decider sevenConstant one_le_sevenConstant
    sevenConstant_spec.2.1 selfClockedUniversal
  within := sevenC_spec.1
  decider_size := sevenC_spec.2.1
  completeness := CanonicalComplete.output_hasPerfectPCC sevenConstant sevenConstant_spec.1
    sevenConstant_spec.2.1 selfClockedUniversal sevenC sevenC_spec.2.2
  soundness V lam n ε hV hn hε hv :=
    sevenOutput_soundness .tensor ValueModel.tensor_projApprox QLD.approxSoundIn_tensor
      V lam n ε hV hn hε hv

/-- The ambient introspection compiler exists. -/
theorem exists_seven : Nonempty (MIPRE.Introspection 7) := ⟨seven⟩

/-- **Introspection is sound in every value model** approached by projective strategies of models
where the Pauli basis test is sound, and by the projective strategies of the models it
dominates. -/
theorem seven_soundIn (ω : ValueModel) (hω : ω.ProjApprox) (hA : QLD.ApproxSoundIn ω) :
    seven.SoundIn ω :=
  fun V lam n ε hV hn hε hv => sevenOutput_soundness ω hω hA V lam n ε hV hn hε hv

/-- **Introspection is sound in the commuting-operator model**, as soon as the Pauli basis test is
sound in the model of every commuting-operator strategy (`QLD.SoundCo`, Phase 5 of
`planning/mipco-track.md`). -/
theorem seven_soundIn_commuting (h : QLD.SoundCo) : seven.SoundIn .commuting :=
  seven_soundIn .commuting ValueModel.commuting_projApprox (QLD.approxSoundIn_commuting h)

end MIPRE.Introspection

end
end



-- Prove2me | solution 1 for GlobalTheory.Mem.ChiIdeal.ordSub_conj
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T07:56:06.444817+00:00
-- url     : https://prove2.me/submissions/9eee5aa0-fd3e-4c25-9d54-d06affa2f522

import Mathlib
import Definitions.hex_bf.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TrueColumnChoicesHeckeCharReferenceEqOne
import Definitions.hex_c1.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnderEqIffConjPl
import Definitions.hex_0b.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalIdeleSndSelf
import Definitions.hex_cd.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostCmEmbeddingProperties
import Definitions.hex_15.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OrdFNonnegOfIsInteger
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_73.hex_80.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OrdSubConjEqNeg
import Theorems.hex_0f.hex_00.Thm_GlobalTheory_Mem_ChiIdeal_ordF_conj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.ChiIdeal
open GlobalTheory.Mem.Chr.DetOrd
variable {L : Type} [Field L] [NumberField L]
theorem solution {c : L ≃+* L} {w w' : HeightOneSpectrum (𝓞 L)} (h : ConjPl c w w') {A B : Submodule (𝓞 L) L}
    (hB : ∀ x, x ∈ B ↔ c x ∈ A) : ordSub w' A = ordSub w B := by
  unfold ordSub
  congr 1
  ext n
  constructor
  · rintro ⟨k, hk, rfl⟩
    have h0 : c.symm k ≠ 0 := by simp
    refine ⟨Units.mk0 _ h0, (hB _).2 (by simpa using hk), (ordF_conj h _ _ (by simp)).symm⟩
  · rintro ⟨k, hk, rfl⟩
    have h0 : c k ≠ 0 := by simp
    exact ⟨Units.mk0 _ h0, (hB _).1 hk, ordF_conj h _ _ rfl⟩

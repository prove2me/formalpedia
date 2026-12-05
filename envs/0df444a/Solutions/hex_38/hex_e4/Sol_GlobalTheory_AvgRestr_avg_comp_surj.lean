-- Prove2me | solution 1 for GlobalTheory.AvgRestr.avg_comp_surj
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-05T09:08:57.44378+00:00
-- url     : https://prove2.me/submissions/1c2b94f9-b038-4ebe-9fa4-ffa89fd6f188

import Mathlib
import Definitions.hex_f9.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SimpleTwistedTraceFormulaStable
import Definitions.hex_5c.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AvgEqOfLeRightStabiliser
import Definitions.hex_6a.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubgroupAverageLinearTranslateConst
import Definitions.hex_61.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GroupAverageComponentwiseSubgroupEqProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter GlobalTheory.BCT
open scoped Classical
open GlobalTheory GlobalTheory.AvgRestr
theorem solution {A B : Type} [Group A] [Group B] (π : A →* B) (hπ : Function.Surjective π) (v : B → ℂ) :
    avg (v ∘ π) = avg v := by
  have hst : rStab (v ∘ π) = (rStab v).comap π := by
    ext a
    show (∀ x, v (π (x * a)) = v (π x)) ↔ ∀ y, v (y * π a) = v y
    constructor
    · intro h y
      obtain ⟨x, rfl⟩ := hπ y
      rw [← map_mul]; exact h x
    · intro h x
      rw [map_mul]; exact h (π x)
  have hmem : ∀ a, a ∈ rStab (v ∘ π) ↔ π a ∈ rStab v := fun a => by rw [hst, Subgroup.mem_comap]
  have hout : ∀ (b : B), v ((b : B ⧸ rStab v).out) = v b := by
    intro b
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (rStab v) b
    rw [hk]; exact k.2 b
  have hidx : (rStab (v ∘ π)).index = (rStab v).index := by
    rw [hst]; exact Subgroup.index_comap_of_surjective _ hπ
  let f : A ⧸ rStab (v ∘ π) → B ⧸ rStab v := fun q => (π q.out : B ⧸ rStab v)
  have hf : Function.Bijective f := by
    constructor
    · intro q1 q2 h
      have h' := QuotientGroup.eq.1 h
      rw [← map_inv, ← map_mul, ← hmem] at h'
      rw [← QuotientGroup.out_eq' q1, ← QuotientGroup.out_eq' q2]
      exact QuotientGroup.eq.2 h'
    · intro y
      obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
      obtain ⟨a, rfl⟩ := hπ b
      refine ⟨(a : A ⧸ rStab (v ∘ π)), ?_⟩
      show ((π (a : A ⧸ rStab (v ∘ π)).out : B) : B ⧸ rStab v) = (π a : B ⧸ rStab v)
      apply QuotientGroup.eq.2
      rw [← map_inv, ← map_mul, ← hmem]
      exact QuotientGroup.eq.1 (QuotientGroup.out_eq' (a : A ⧸ rStab (v ∘ π)))
  let e := Equiv.ofBijective f hf
  unfold avg
  rw [hidx]
  congr 1
  rw [← finsum_comp_equiv e]
  apply finsum_congr
  intro q
  show v (π q.out) = v ((π q.out : B ⧸ rStab v).out)
  rw [hout]

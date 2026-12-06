-- Prove2me | solution 1 for GlobalTheory.CongOpenSmall.isCompact_cong
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:34:51.104199+00:00
-- url     : https://prove2.me/submissions/34aa7ff8-5d3d-4d31-b150-4638b17ed302

import Mathlib
import Definitions.hex_3a.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PolyApproxZeroPadic
import Definitions.hex_d9.hex_47.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousMapPFin
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_29.hex_29.Def_ReciprocityTheory_GeneralLinearIntegers_AlgebraMapIntMemOint
import Definitions.hex_45.hex_54.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdicCompletionCongruenceSubgroupsOpenCompactSmal
import Theorems.hex_38.hex_3f.Thm_GlobalTheory_CongOpenSmall_bounds_of_mem
import Theorems.hex_c7.hex_d9.Thm_GlobalTheory_CongOpenSmall_isCompact_integers
import Theorems.hex_5f.hex_86.Thm_GlobalTheory_CongOpenSmall_isOpen_cong
import Theorems.hex_b3.hex_b1.Thm_GlobalTheory_CongOpenSmall_le_one_of_sub_le
import Theorems.hex_50.hex_af.Thm_GlobalTheory_CongOpenSmall_v_one_apply_le
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.CongOpenSmall
variable {E : Type} [Field E] [NumberField E] {w : HeightOneSpectrum (𝓞 E)} {a : ℕ}
theorem solution (t : w.adicCompletionIntegers E) (ht : (t : w.adicCompletion E) ≠ 0) :
    IsCompact (cong w a t : Set (GL (Fin a) (w.adicCompletion E))) := by
  have hB : IsCompact (Set.univ.pi fun _ : Fin a => Set.univ.pi fun _ : Fin a =>
      (w.adicCompletionIntegers E : Set (w.adicCompletion E)) : Set (Matrix (Fin a) (Fin a) (w.adicCompletion E))) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_integers w
  have hS : IsCompact (Units.embedProduct (Matrix (Fin a) (Fin a) (w.adicCompletion E)) ⁻¹'
      ((Set.univ.pi fun _ : Fin a => Set.univ.pi fun _ : Fin a =>
        (w.adicCompletionIntegers E : Set (w.adicCompletion E)) : Set (Matrix (Fin a) (Fin a) (w.adicCompletion E))) ×ˢ
        (MulOpposite.op '' (Set.univ.pi fun _ : Fin a => Set.univ.pi fun _ : Fin a =>
        (w.adicCompletionIntegers E : Set (w.adicCompletion E)) : Set (Matrix (Fin a) (Fin a) (w.adicCompletion E)))))
        : Set (GL (Fin a) (w.adicCompletion E))) :=
    Units.isClosedEmbedding_embedProduct.isCompact_preimage (hB.prod (hB.image MulOpposite.continuous_op))
  refine hS.of_isClosed_subset (Subgroup.isClosed_of_isOpen (cong w a t) (isOpen_cong t ht)) ?_
  intro g hg
  have ht1 : Valued.v (t : w.adicCompletion E) ≤ 1 := t.2
  refine ⟨Set.mem_univ_pi.2 fun i => Set.mem_univ_pi.2 fun j => ?_,
    ⟨_, Set.mem_univ_pi.2 fun i => Set.mem_univ_pi.2 fun j => ?_, rfl⟩⟩
  · exact (HeightOneSpectrum.mem_adicCompletionIntegers (R := 𝓞 E) E w).2
      (le_one_of_sub_le ht1 (v_one_apply_le i j) (bounds_of_mem t g hg i j).1)
  · exact (HeightOneSpectrum.mem_adicCompletionIntegers (R := 𝓞 E) E w).2
      (le_one_of_sub_le ht1 (v_one_apply_le i j) (bounds_of_mem t g hg i j).2)

-- Prove2me | solution 1 for GlobalTheory.ArchFinSplit.split_arch_fin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:13:59.714492+00:00
-- url     : https://prove2.me/submissions/1a2bc60c-a474-4855-a43f-6afc5b0d8f6d

import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_dd.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicUnitaryFiniteInfiniteSplit
import Theorems.hex_f3.hex_f1.Thm_GlobalTheory_ArchFinSplit_pr_sub_one
import Theorems.hex_a2.hex_88.Thm_GlobalTheory_ArchFinSplit_pr_mul_pr_compl
import Theorems.hex_7b.hex_4e.Thm_GlobalTheory_ArchFinSplit_prU_mem
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory.ArchFinSplit
namespace GlobalTheory.ArchFinSplit
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) {n : ℕ}
    (W : Spc F E n) (g : UA σ W.J), ∃ gi ∈ UAt σ W (evI F), ∃ gf ∈ UAt σ W (fun u : AF F => u.2), g = gi * gf := by
  intro F E _ _ _ _ _ σ n W g
  let a : AF F := ((1 : Ainf F), (0 : Af F))
  have ha : IsIdempotentElem a := by
    refine Prod.ext ?_ ?_
    · change (1 : Ainf F) * 1 = 1; rw [mul_one]
    · change (0 : Af F) * 0 = 0; rw [mul_zero]
  let gi : UA σ W.J := ⟨prU ha g.1, prU_mem ha _ _ g.1 g.2⟩
  let gf : UA σ W.J := ⟨prU ha.one_sub g.1, prU_mem ha.one_sub _ _ g.1 g.2⟩
  refine ⟨gi, ?_, gf, ?_, ?_⟩
  · intro u hu
    have hu1 : u.1 = 0 := (InfiniteAdeleRing.ringEquiv_mixedSpace F).map_eq_zero_iff.1 hu
    show u • (pr a (g.1 : Matrix (Fin n) (Fin n) (AE F E)) - 1) = 0
    rw [pr_sub_one, smul_smul]
    have : u * a = 0 := by
      refine Prod.ext ?_ ?_
      · change u.1 * 1 = 0; rw [hu1, zero_mul]
      · change u.2 * 0 = 0; rw [mul_zero]
    rw [this, zero_smul]
  · intro u hu
    show u • (pr (1 - a) (g.1 : Matrix (Fin n) (Fin n) (AE F E)) - 1) = 0
    rw [pr_sub_one, smul_smul]
    have : u * (1 - a) = 0 := by
      refine Prod.ext ?_ ?_
      · change u.1 * (1 - 1) = 0; rw [sub_self, mul_zero]
      · have hu2 : u.2 = 0 := hu
        change u.2 * (1 - 0) = 0; rw [hu2, zero_mul]
    rw [this, zero_smul]
  · apply Subtype.ext; apply Units.ext
    show (g.1 : Matrix (Fin n) (Fin n) (AE F E)) = pr a (g.1 : Matrix _ _ _) * pr (1 - a) (g.1 : Matrix _ _ _)
    rw [pr_mul_pr_compl ha]
end GlobalTheory.ArchFinSplit

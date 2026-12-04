-- Prove2me | solution 1 for GlobalTheory.LoopC.RowGlue.mem_span_sumS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:21:58.619098+00:00
-- url     : https://prove2.me/submissions/c8d67a3c-577f-4cee-a14b-216101358b8a

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_8e.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIsometryOfUnimodularLatticesAtPlace
import Definitions.hex_43.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemOfPerpPerp
import Definitions.hex_ef.hex_cf.Def_Formalism_HermitianLattices_FinalNeighbourConstruct
import Definitions.hex_87.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SplitRowLatticeMiddleIffGluedLattice
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module Formalism.HermitianLatticesTheory Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped Classical nonZeroDivisors
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.RowGlue
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] {r : ℕ}
omit [StarRing K]
namespace GlobalTheory.LoopC.RowGlue
theorem _root_.solution {A : Fin r → FractionalIdeal (𝓞 K)⁰ K} (hA : ∀ a, A a ≠ 0) (e : Fin r → V) (a : Fin r) :
    e a ∈ Submodule.span K (sumS A e : Set V) := by
  obtain ⟨x, hx, h0⟩ := FractionalIdeal.exists_ne_zero_mem_isInteger (hA a)
  have h1 : algebraMap (𝓞 K) K x ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).2 hx
  have := Submodule.smul_mem (Submodule.span K (sumS A e : Set V)) (algebraMap (𝓞 K) K x)⁻¹
    (Submodule.subset_span (Submodule.subset_span ⟨a, _, h0, rfl⟩))
  rwa [inv_smul_smul₀ h1] at this
end GlobalTheory.LoopC.RowGlue

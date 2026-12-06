-- Prove2me | solution 1 for GlobalTheory.FinTransl.commute_inf_fin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:21:35.071699+00:00
-- url     : https://prove2.me/submissions/edbc02aa-877d-44c7-aa33-2608b2d1514c

import Mathlib
import Definitions.hex_2f.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Gl2LocalToAdelicEmbedding
import Definitions.hex_c0.hex_2a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MemSpanCentreTranslates_a7dade5361c99a1c
import Definitions.hex_37.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicFiniteTranslate
import Theorems.hex_41.hex_6c.Thm_GlobalTheory_AdelicU_commute_ofInf_ofFin
import Theorems.hex_02.hex_78.Thm_GlobalTheory_AdelicU_range_ofFin
import Theorems.hex_b2.hex_ba.Thm_GlobalTheory_AdelicU_range_ofInf
import Theorems.hex_cd.hex_3a.Thm_GlobalTheory_AutFunCompare_range_ofFin
import Theorems.hex_58.hex_67.Thm_GlobalTheory_AutFunCompare_range_ofInf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ComplexConjugate
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.IdTorus GlobalTheory.GLTwoHecke
open GlobalTheory.Doubling (absE)
open GlobalTheory.UAut (IsMaxCpt)
open GlobalTheory.StdPar
noncomputable section
open GlobalTheory GlobalTheory.FinTransl
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
namespace GlobalTheory.FinTransl
theorem _root_.solution {k y : GAd σ J} (hk : k ∈ infPts σ J) (hy : y ∈ finPts σ J) : Commute k y := by
  obtain ⟨a, rfl⟩ := (range_ofInf σ J).ge hk
  obtain ⟨b, rfl⟩ := (range_ofFin σ J).ge hy
  exact commute_ofInf_ofFin σ J a b
end GlobalTheory.FinTransl

-- Prove2me | solution 1 for P2M_GlobalTheory_FlagZ_permute_plEmb___6631c6a9eec1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-09T18:41:18.043119+00:00
-- url     : https://prove2.me/submissions/f1704aa1-a01d-4914-80ff-872b97449764

import Mathlib
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSqColGrLineOfOrthogonal
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Definitions.hex_1d.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ResidueDegreeOfIsClosedImmersion_506cfde0f956a738
import Definitions.hex_03.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsArithVarHasHhUnique
import Definitions.hex_0f.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfInterGrLinePermuteIndex
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry GlobalTheory.CovTop GlobalTheory.FlagZ GlobalTheory.ArInt Formalism.DegreeFormula GlobalTheory.HermLB
open GlobalTheory GlobalTheory.FlagZ
variable {ι : Type} [Fintype ι] {N : ℕ}
namespace GlobalTheory.FlagZ
theorem _root_.solution (s : ι → ι) (x : ι × Fin (N + 1)) :
    permute (N := N) s ≫ plEmb Prod.fst Prod.snd ≫ Limits.Pi.π _ x =
      plEmb Prod.fst Prod.snd ≫ Limits.Pi.π _ (s x.1, x.2) :=
  comap_plEmb_π _ _ _ _ _ _ x
end GlobalTheory.FlagZ

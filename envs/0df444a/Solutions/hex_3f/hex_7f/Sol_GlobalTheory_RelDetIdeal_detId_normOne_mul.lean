-- Prove2me | solution 1 for GlobalTheory.RelDetIdeal.detId_normOne_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:11:08.526875+00:00
-- url     : https://prove2.me/submissions/b6d93902-8190-4331-9401-1e9a61398109

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_07.hex_c5.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_IndexExponentDegree
import Definitions.hex_f3.hex_09.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EmbHInjective
import Definitions.hex_4b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StandardRankOneLatticeOfLocal
import Definitions.hex_d4.hex_03.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DetIdNormOneMul
import Theorems.hex_a3.hex_ec.Thm_GlobalTheory_RelDetIdeal_relDet_mul
import Theorems.hex_0f.hex_fa.Thm_GlobalTheory_RelDetIdeal_normOne_relDet
import Theorems.hex_78.hex_51.Thm_GlobalTheory_RelDetIdeal_isSdLat_of
import Theorems.hex_54.hex_88.Thm_Formalism_BasicNotions_bridge_star_holds
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions
noncomputable section
open GlobalTheory GlobalTheory.RelDetIdeal
open GlobalTheory.CharValCompare GlobalTheory.Survey.StandardDeterminantUnits
namespace GlobalTheory.RelDetIdeal
theorem _root_.solution (D : D7) (n : ℕ) (L L' L'' : Submodule (𝓞 D.host.E) (Fin n → D.host.E))
    (hL : StandardLatticesGL3.SD D L) (hL' : StandardLatticesGL3.SD D L') (hL'' : StandardLatticesGL3.SD D L'') :
    TaylorLogMetric.N1 D (TaylorLogMetric.detId D L L') ∧ TaylorLogMetric.detId D L L'' = TaylorLogMetric.detId D L L' * TaylorLogMetric.detId D L' L'' := by
  letI := D.host.cmStar
  have hs : ∀ x : D.host.E, star x = D.host.conj x := bridge_star_holds D.R D.host
  have h1 := isSdLat_of hL
  have h2 := isSdLat_of hL'
  have h3 := isSdLat_of hL''
  refine ⟨?_, relDet_mul h1.1 h2.1 h3.1⟩
  obtain ⟨J, hJ, e⟩ := normOne_relDet h1 h2
  exact ⟨J, fun x => by rw [hJ, hs]; rfl, e⟩
end GlobalTheory.RelDetIdeal

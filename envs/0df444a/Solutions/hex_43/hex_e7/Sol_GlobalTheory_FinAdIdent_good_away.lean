-- Prove2me | solution 1 for GlobalTheory.FinAdIdent.good_away
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T10:16:54.264627+00:00
-- url     : https://prove2.me/submissions/f5153a5a-7e29-4de4-aaa0-667998b7bed4

import Mathlib
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_ff.hex_51.Def_Formalism_LocalToGlobal_Divisibility_DefGroupLemmas
import Definitions.hex_e3.hex_f1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_AfsplitB
import Definitions.hex_a4.hex_79.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_IsometryCarriesCharacter
import Definitions.hex_d7.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralChangeBaseFrameOrthonormal
import Definitions.hex_6c.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteAdelicUnitaryGroupIso
import Definitions.hex_7d.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCompatFiniteIsometry
import Definitions.hex_cf.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParahoricLevelLiftsExist
import Definitions.hex_dc.hex_12.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SquarePairGluing_ExistsDenLe
import Definitions.hex_d1.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsUnitaryPart
import Definitions.hex_de.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIdempotentMulNatPowOfMul
import Theorems.hex_f9.hex_47.Thm_GlobalTheory_FinAdIdent_exists_away
import Theorems.hex_a6.hex_48.Thm_GlobalTheory_LevSplit_one_tmul_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.IndefR.Lev Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV GlobalTheory.IndefiniteRowSideFullHecke.IsometryCarriesCharacter
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FinAdIdent
variable {D : D7}
namespace GlobalTheory.FinAdIdent
theorem _root_.solution (S : Finset (HeightOneSpectrum (𝓞 D.host.F))) (N : ℕ)
    (hS : ∀ v : HeightOneSpectrum (𝓞 D.host.F), (N : 𝓞 D.host.F) ∈ v.asIdeal → v ∈ S) :
    ∃ f : Af D.host.F, Good N (f ⊗ₜ[D.host.F] (1 : D.host.E)) ∧ ∀ v ∉ S, evalV D.host.F v f = 1 := by
  obtain ⟨f, u, hu, h1, h2, h3⟩ := exists_away S N hS
  refine ⟨f, ⟨by rw [Algebra.TensorProduct.tmul_mul_tmul, h2, one_mul], ⟨_, GlobalTheory.LevSplit.one_tmul_mem hu⟩, ?_⟩, h3⟩
  show swapAE D (u ⊗ₜ[D.host.F] (1 : D.host.E)) * _ = _
  rw [← map_natCast (swapAE D), ← RingHom.map_mul, ← h1]
  congr 1
  rw [← map_natCast (Algebra.TensorProduct.includeLeftRingHom :
    Af D.host.F →+* Af D.host.F ⊗[D.host.F] D.host.E)]
  exact (RingHom.map_mul (Algebra.TensorProduct.includeLeftRingHom :
    Af D.host.F →+* Af D.host.F ⊗[D.host.F] D.host.E) u N).symm
end GlobalTheory.FinAdIdent

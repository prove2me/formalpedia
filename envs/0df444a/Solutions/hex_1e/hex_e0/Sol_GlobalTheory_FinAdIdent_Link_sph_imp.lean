-- Prove2me | solution 1 for GlobalTheory.FinAdIdent.Link.sph_imp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T18:04:43.18894+00:00
-- url     : https://prove2.me/submissions/3f845e4f-617c-426b-8678-a2e1c9b30365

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
import Definitions.hex_11.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OpFullImp
import Theorems.hex_68.hex_b8.Thm_GlobalTheory_FinAdIdent_Link_stab
import Theorems.hex_43.hex_e7.Thm_GlobalTheory_FinAdIdent_good_away
import Theorems.hex_a4.hex_b3.Thm_GlobalTheory_FinAdIdent_supp_away
import Theorems.hex_e1.hex_9e.Thm_GlobalTheory_HeckeTrans_map_conj
import Theorems.hex_e4.hex_9e.Thm_GlobalTheory_HeckeTrans_map_mul_one
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm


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
open GlobalTheory.FinAdIdent.Link
variable {V V' : HSp D} {M : ℕ} {φ : GfC V ≃* GfC V'}
  {J : Matrix (Fin V'.rank) (Fin V.rank) (Af D.host.F ⊗[D.host.F] D.host.E)}
  {J' : Matrix (Fin V.rank) (Fin V'.rank) (Af D.host.F ⊗[D.host.F] D.host.E)} (h : Link V V' M φ J J')
include h
namespace GlobalTheory.FinAdIdent.Link
theorem _root_.solution (S : Finset (HeightOneSpectrum (𝓞 D.host.F)))
    (hS : ∀ v : HeightOneSpectrum (𝓞 D.host.F), (M : 𝓞 D.host.F) ∈ v.asIdeal → v ∈ S) (g : GfC V)
    (hg : (g : GA D V) ∈ KsphC V S) : (φ g : GA D V') ∈ KsphC V' S := by
  obtain ⟨f₀, hf₀, hev⟩ := good_away S M hS
  have hs := supp_away S hev (finMat D.sp.cm.sig V.gram (g : GA D V)) hg.2.2
  refine ⟨(φ g).2, (h.stab hf₀ g hs).mp hg.2.1, fun v hv => ?_⟩
  let ψ := (Algebra.TensorProduct.map (evalV D.host.F v) (AlgHom.id D.host.F D.host.E)).toRingHom
  have e1 := GlobalTheory.HeckeTrans.map_conj ψ (h.hc g)
  have e2 : J.map ψ * J'.map ψ = 1 := GlobalTheory.HeckeTrans.map_mul_one ψ h.h1
  have e3 : (finMat D.sp.cm.sig V.gram (g : GA D V)).map ψ = 1 := hg.2.2 v hv
  rw [e3, Matrix.mul_one] at e1
  show (finMat D.sp.cm.sig V'.gram (φ g : GA D V')).map ψ = 1
  calc (finMat D.sp.cm.sig V'.gram (φ g : GA D V')).map ψ
      = (finMat D.sp.cm.sig V'.gram (φ g : GA D V')).map ψ * (J.map ψ * J'.map ψ) := by rw [e2, Matrix.mul_one]
    _ = J.map ψ * J'.map ψ := by rw [← Matrix.mul_assoc, e1]
    _ = 1 := e2
end GlobalTheory.FinAdIdent.Link

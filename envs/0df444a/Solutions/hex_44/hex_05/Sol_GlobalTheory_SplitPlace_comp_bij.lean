-- Prove2me | solution 1 for GlobalTheory.SplitPlace.comp_bij
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T08:21:03.820671+00:00
-- url     : https://prove2.me/submissions/55c7ce09-c49e-409f-ad4f-cc1ee40fdde8

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_fd.hex_98.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemRangeOfOneTmulMem
import Definitions.hex_87.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsGaloisConjugatesHeckeCharTrivialOnRealIdel
import Definitions.hex_30.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralTensorAdelesEqAdelicCompletionOne
import Definitions.hex_ef.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsCoordField
import Definitions.hex_ba.hex_87.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ValEqExpNegOne
import Definitions.hex_c3.hex_87.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsMatrixOfIsLattice
import Definitions.hex_cf.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnitarySupportedEquiv
import Definitions.hex_46.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AntitoneZeroOneEqOfSumEq
import Definitions.hex_14.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsFinsetReps
import Definitions.hex_a5.hex_09.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InvolutionSphericalHeckeAnti
import Theorems.hex_d4.hex_8d.Thm_GlobalTheory_SplitPlace_cA_incA
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_09.hex_b1.Thm_Formalism_L2_Theta_cA_cA
import Theorems.hex_c8.hex_44.Thm_Formalism_L2_Theta_gram_det_ne
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_a2.hex_9c.Thm_GlobalTheory_DualPairCheck_cA_cA
import Theorems.hex_d1.hex_4f.Thm_GlobalTheory_DualPairCheck_cA_incA
import Theorems.hex_6a.hex_0a.Thm_GlobalTheory_UnitarySplit_unitary_supported_equiv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Formalism.L2.Theta Formalism.L2.NTheta Formalism.IndefR.Mult
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.SplitPlace
variable {D : D7}
variable {V : HSp D} {e : Formalism.L2.Theta.AE D} {v : HeightOneSpectrum (𝓞 D.host.F)}
  {π : RF D →+* Fv D.host.F v} {s : Fv D.host.F v → Formalism.L2.Theta.AE D} {B : GL (Fin V.rank) (Fv D.host.F v)}
namespace GlobalTheory.SplitPlace
theorem _root_.solution (he : IsSplitIdem D e) (h1 : ∀ x, s (π (finPart D x)) = e * x)
    (h2 : ∀ a, π (finPart D (s a)) = a) :
    (∀ a : GL (Fin V.rank) (Fv D.host.F v), ∃ g : GA D V, SuppAt e V g ∧ comp V π B g = a) ∧
      ∀ g g' : GA D V, SuppAt e V g → SuppAt e V g' → comp V π B g = comp V π B g' → g = g' := by
  have hJ : IsUnit (V.gram.map (incA D)).det := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact (isUnit_iff_ne_zero.2 (gram_det_ne V)).map _
  have hJ' : Formalism.UG.cT (cA D) (V.gram.map (incA D)) = V.gram.map (incA D) := by
    ext i j
    exact (cA_incA _).trans (congrArg (incA D) (V.herm.eq _ _))
  obtain ⟨hex, hun⟩ := GlobalTheory.UnitarySplit.unitary_supported_equiv _ _ V.rank (cA D) e (V.gram.map (incA D)) (π.comp (finPart D)) s cA_cA
    he.1 he.2.1 hJ hJ' h1 h2
  constructor
  · intro a
    obtain ⟨G, hG, hs, hc⟩ := hex (B * a * B⁻¹)
    refine ⟨(⟨G, hG⟩ : HR (AF D.host.F) D.sp.cm.sig V.gram), hs, ?_⟩
    change B⁻¹ * Formalism.UG.bc (π.comp (finPart D)) G * B⁻¹⁻¹ = a
    rw [hc]; group
  · intro g g' hg hg' h
    exact Subtype.ext (hun _ (Subtype.property g) _ (Subtype.property g') hg hg' ((MulAut.conj B⁻¹).injective h))
end GlobalTheory.SplitPlace

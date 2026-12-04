-- Prove2me | solution 1 for GlobalTheory.GeoLevel.exists_det_of_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T04:40:22.91499+00:00
-- url     : https://prove2.me/submissions/ae668d47-af48-481b-9492-5c37258dea34

import Mathlib
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_ae.hex_ef.Def_Formalism_LocalToGlobal_ProjectiveLattices_FamilyUniformisationBasePointOrthogonalBis
import Definitions.hex_c5.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIdeleExistsLocalApprox
import Definitions.hex_b8.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFinitePlaceIdempotentBaseChangeAdeles
import Definitions.hex_d4.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsBaseChangeFiniteAdeleRingEquiv
import Definitions.hex_89.hex_56.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeCharEqProdLocalComponentsApproximating
import Definitions.hex_8b.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsNormOneRootCongruentOddHostField
import Definitions.hex_cb.hex_04.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CharacterAtDetRootCongOneOddEqOne
import Definitions.hex_d7.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdempotentMulEqZeroOfOrthogonal
import Definitions.hex_ce.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetReducedBlockEqResidueDet
import Theorems.hex_ed.hex_ad.Thm_GlobalTheory_GeoLevel_unswap_swap
import Theorems.hex_52.hex_4f.Thm_GlobalTheory_GeoLevel_det_frGL
import Theorems.hex_53.hex_53.Thm_GlobalTheory_GeoLevel_det_reduced_block_eq_residue_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj Formalism.IndefR.Links
  Formalism.L2.JoinChr Formalism.L2.Host Formalism.L2.DIV Formalism.IndefR.Lev
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.GeoLevel
variable {D : D7}
namespace GlobalTheory.GeoLevel
theorem _root_.solution {V : HSp D} {β : GL (Fin V.rank) (EAf D)} {L : LevDat D.host.E ℂ V.rank} (hr : L.r = V.rank)
    {g₀ : G0 L.Pg L.r} {k : GA D V} (hk : IsLevelLift V β L g₀ k) :
    ∃ U : Formalism.L2.Herm.intAf D.host.F D.host.E, unswap D U = (finHom V k).1.det ∧
      ∀ P : L.Pg, ((Matrix.GeneralLinearGroup.det (g₀ P) : (kP P.1)ˣ) : kP P.1) = resS D.host.F P.1 U := by
  obtain ⟨y, hy⟩ := parLev_St hk.2.1
  refine ⟨y.1.det, ?_, fun P => ?_⟩
  · have h2 : swapAE D (finHom V k).1.det = (finE V k).1.det := (swapAE D).map_det _
    rw [← det_frGL β y, hy, ← h2, unswap_swap]
  · have h1 := blockTri_blkOf_le _ _ (parLev_g hk.2.1 P.2)
    have h2 : g₀ P = upperLeftBlock L.hr (redFn β P.1 (finE V k)) := (congrFun hk.2.2 P).symm
    rw [← hy] at h1 h2
    rw [h2]
    exact det_reduced_block_eq_residue_det L.hr hr β y P.1 h1
end GlobalTheory.GeoLevel

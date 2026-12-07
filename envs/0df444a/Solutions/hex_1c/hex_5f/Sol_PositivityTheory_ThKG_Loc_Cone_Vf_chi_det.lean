-- Prove2me | solution 1 for PositivityTheory.ThKG.Loc.Cone.Vf.chi_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:01:28.288742+00:00
-- url     : https://prove2.me/submissions/ded963fd-75c1-4704-b13b-616f5ccd157f

import Definitions.hex_a7.hex_13.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_ExistsPowIdem
import Definitions.hex_7a.hex_2c.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_Vaceigen
import Definitions.hex_bc.hex_7f.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_Inertof
import Definitions.hex_cd.hex_fb.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_IwasAd
import Definitions.hex_44.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IdeleCharacterEqOneIntegralUnitsUnramifiedAdelic
import Definitions.hex_50.hex_3b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Tjcosets
import Definitions.hex_23.hex_5f.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_MemIntLocOfIdem
import Theorems.hex_9e.hex_d1.Thm_PositivityTheory_ThKG_Loc_Cone_Vf_fr_det
import Theorems.hex_d4.hex_02.Thm_PositivityTheory_ThKG_Loc_Cone_Vf_exists_fr
import Theorems.hex_b6.hex_2e.Thm_PositivityTheory_ThKG_Loc_Cone_Vf_at_det
import Theorems.hex_b8.hex_29.Thm_PositivityTheory_ThKG_Loc_Cone_Vf_eq_ext
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_1a.hex_91.Thm_GlobalTheory_LFun_charAt_eq_one_of_unrAt
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc PositivityTheory.ThKG.Loc.Cone PositivityTheory.ThKG.Loc.Cone.Vf
open scoped Matrix TensorProduct
open NumberField IsDedekindDomain GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.LFun.InertChart GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
open PositivityTheory.ThK PositivityTheory.ThK.Vac PositivityTheory.ThKH.Iwas GlobalTheory.Doubling
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ} {v : Pl F}
namespace PositivityTheory.ThKG.Loc.Cone.Vf
theorem _root_.solution {X : Spc F E n} (hL : X.L.IsLattice E) (χ : Chr F E)
    (hχ : ∀ w : HeightOneSpectrum (𝓞 E), w.under (𝓞 F) = v → UnrAt χ w) (t : GL (Fin n) (AE F E))
    (h1 : t.1 ∈ Pres v X) (h2 : (t⁻¹).1 ∈ Pres v X) (h3 : At (evFin F v) (t.1 - 1)) :
    χ (Matrix.GeneralLinearGroup.det t) = 1 := by
  obtain ⟨a, ha⟩ := exists_fr (v := v) X hL
  have hd : ∀ M ∈ Pres v X, compFin F E v M.det ∈ intLoc F E v := fun M hM => by
    obtain ⟨N, hN⟩ := (ha M).1 hM
    rw [← fr_det a, ← hN, ← RingHom.map_det]; exact N.det.2
  have e : Matrix.GeneralLinearGroup.det t = ideleAt F E v (unitFin F E v (Matrix.GeneralLinearGroup.det t)) :=
    Units.ext (eq_ext (at_det h3))
  rw [e]
  refine charAt_eq_one_of_unrAt χ v _ (hd _ h1) ?_ hχ
  rw [← map_inv, ← map_inv]
  exact hd _ h2
end PositivityTheory.ThKG.Loc.Cone.Vf

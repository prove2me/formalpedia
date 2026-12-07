-- Prove2me | solution 1 for GlobalTheory.T.vacuum_eigen_at_all_places
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:50:28.208135+00:00
-- url     : https://prove2.me/submissions/0bb8cc82-1103-4eff-b153-04c1ef8777af

import Mathlib
import Definitions.hex_03.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VacuumEigenAtAllPlaces
import Mathlib
import Definitions.hex_4e.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvFinMkPt
import Definitions.hex_a2.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VacuumEigenAtAllPlacesStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_e2.hex_f1.Thm_GlobalTheory_OddRank_vac
import Theorems.hex_ed.hex_45.Thm_GlobalTheory_VacEig_vac_eig
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.FinComm GlobalTheory.VacLine
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n d : ℕ}
    {X : Spc F E n} {W : Spc F E d} (M : Model σ X W) (ψ : AddChar (AF F) ℂ), M.IsGood ψ →
    ∀ c : Pl F → Matrix (Fin n) (Fin d) (AE F E) → ℂ,
    (∀ v, ∀ γ ∈ latAtV X W v, ∀ f : SInf F (Fin n × Fin d),
      M.co.rho ψ γ (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.pure f M.vac) = c v γ • GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.pure f M.vac) →
    ∀ v, ∀ γ ∈ latAtV X W v, locOp ψ v (locPt v (M.co.e γ)) (M.vac v) = c v γ • M.vac v := by
  first | exact @GlobalTheory.VacEig.vac_eig | exact GlobalTheory.VacEig.vac_eig | (intros; apply GlobalTheory.VacEig.vac_eig <;> assumption)
end _root_.GlobalTheory.T

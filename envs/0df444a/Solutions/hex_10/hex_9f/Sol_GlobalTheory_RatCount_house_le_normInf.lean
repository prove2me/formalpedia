-- Prove2me | solution 1 for GlobalTheory.RatCount.house_le_normInf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:29:59.157322+00:00
-- url     : https://prove2.me/submissions/2386e02b-10fa-4e24-b0ba-2db80f7b9d24

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_31.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCompactAdele
import Definitions.hex_f7.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NormInfSubmultiplicativeLeAdelicHeight
import Definitions.hex_57.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_UnitaryAdelicHeightCosetLeNormInfPow
import Definitions.hex_7d.hex_76.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CmTypeRestrictRealSubfieldInfinitePlaceBijective
import Definitions.hex_bf.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NcardRationalPointsTranslatedCompactLePow
import Theorems.hex_14.hex_72.Thm_GlobalTheory_RatCount_normInf_nonneg
import Theorems.hex_2c.hex_5e.Thm_GlobalTheory_CMTypePlaces_mk_tauE_bijective
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.RatCount
variable {D : D7}
namespace GlobalTheory.RatCount
theorem _root_.solution {θ : InfFam D} (hθ : IsInfFam θ) (V : HSp D) (g : GA D V)
    (A : Matrix (Fin V.rank) (Fin V.rank) D.host.E) (hA : (matHom V g).1 = A.map (incA D)) (i j : Fin V.rank) :
    house (A i j) ≤ normInf θ V g := by
  refine (pi_norm_le_iff_of_nonneg (normInf_nonneg θ V g)).2 fun φ => ?_
  change ‖φ (A i j)‖ ≤ _
  obtain ⟨τ, hτ⟩ := (GlobalTheory.CMTypePlaces.mk_tauE_bijective D).2 (InfinitePlace.mk φ)
  have e1 : ‖φ (A i j)‖ = ‖tauE D τ (A i j)‖ := by
    rw [← InfinitePlace.apply, ← InfinitePlace.apply, ← hτ]
  have e2 : infMat D.sp.cm.sig V.gram (θ τ) g i j = tauE D τ (A i j) := by
    rw [← (hθ τ).1]
    show θ τ (Algebra.TensorProduct.map (fstA D.host.F) (AlgHom.id D.host.F D.host.E) ((matHom V g).1 i j)) = _
    rw [hA]
    rfl
  rw [e1, ← e2]
  unfold normInf
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => by positivity) (Finset.mem_univ τ))
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => by positivity) (Finset.mem_univ i))
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => by positivity) (Finset.mem_univ j))
  exact le_add_of_nonneg_right (norm_nonneg _)
end GlobalTheory.RatCount

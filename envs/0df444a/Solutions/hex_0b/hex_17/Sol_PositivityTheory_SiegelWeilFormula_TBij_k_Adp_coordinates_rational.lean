-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.TBij_k.Adp.coordinates_rational
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-09T17:38:14.858669+00:00
-- url     : https://prove2.me/submissions/da821110-f58d-46f3-8a83-79dd772e54eb

import Definitions.hex_91.hex_c4.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ThetaBijections_SymplecticFormCoordinates
import Definitions.hex_98.hex_4e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_HalfIndexLattices_SplitStab
import Definitions.hex_28.hex_ef.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_HalfIndexLattices_IsLatRepL
import Definitions.hex_d2.hex_79.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_SiegelWeilDatumProperties
import Definitions.hex_7a.hex_42.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_SiegelWeilTbijFrame
import Definitions.hex_16.hex_cd.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_SiegelWeilTbijChart
import Theorems.hex_ba.hex_96.Thm_PositivityTheory_SiegelWeilFormula_TBij_k_Adp_ek_rat
import Theorems.hex_2a.hex_48.Thm_PositivityTheory_SiegelWeilFormula_TBij_k_Adp_crd_incM
import Theorems.hex_4b.hex_4b.Thm_PositivityTheory_SiegelWeilFormula_TBij_k_Adp_xs_incM
import Theorems.hex_8b.hex_70.Thm_PositivityTheory_SiegelWeilFormula_TBij_k_Adp_coordinates_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_2a.hex_66.Thm_GlobalTheory_Doubling_IsMaj_dbl
import Theorems.hex_52.hex_11.Thm_GlobalTheory_InertSelfDual_incM_mul
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_3e.hex_fb.Thm_PositivityTheory_SiegelWeilFormula_TBij_Adp_coordinates_apply
import Theorems.hex_27.hex_de.Thm_PositivityTheory_SiegelWeilFormula_TBij_Adp_crd_incM
import Theorems.hex_4e.hex_4e.Thm_PositivityTheory_SiegelWeilFormula_TBij_Adp_ek_rat
import Theorems.hex_fa.hex_45.Thm_PositivityTheory_SiegelWeilFormula_TBij_Adp_om_ratV
import Theorems.hex_47.hex_f2.Thm_PositivityTheory_SiegelWeilFormula_TBij_Adp_sy_eq
import Theorems.hex_e3.hex_39.Thm_PositivityTheory_SiegelWeilFormula_TBij_Adp_xs_incM
import Theorems.hex_1b.hex_19.Thm_PositivityTheory_SiegelWeilFormula_TBij_incM_mul
import Theorems.hex_b2.hex_17.Thm_PositivityTheory_SiegelWeilFormula_TBij_incM_transpose
import Theorems.hex_c8.hex_1c.Thm_PositivityTheory_SiegelWeilFormula_TBij_k_Adp_sy_eq
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.TBij
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open PositivityTheory.SiegelWeilFormula.TBij.Adp
variable (d : _root_.PositivityTheory.SiegelWeilFormula.SD_k σ)
namespace PositivityTheory.SiegelWeilFormula.TBij.Adp
namespace _root_.PositivityTheory.SiegelWeilFormula.TBij_k.Adp
theorem _root_.solution {κ : Type} [Fintype κ] (τ : κ ≃ _root_.PositivityTheory.SiegelWeilFormula.TBij_k.Adp.Ix d) (x : Matrix (Fin d.m) (Fin d.n ⊕ Fin d.n) E) :
    ∃ y z : κ → F, _root_.PositivityTheory.SiegelWeilFormula.TBij_k.Adp.c0 d τ (incM F x) = ratV y z := by
  have hs : ∀ k, ∃ r : F, _root_.PositivityTheory.SiegelWeilFormula.TBij_k.Adp.sy d (_root_.PositivityTheory.SiegelWeilFormula.TBij_k.Adp.ek d (τ k) * (_root_.PositivityTheory.SiegelWeilFormula.TBij_k.Adp.yy d)ᵀ) (incM F x) = algebraMap F (AF F) r := by
    intro k
    obtain ⟨M, hM⟩ := _root_.PositivityTheory.SiegelWeilFormula.TBij_k.Adp.ek_rat d (τ k)
    rw [hM, _root_.PositivityTheory.SiegelWeilFormula.TBij_k.Adp.yy, ← incM_transpose, ← incM_mul, _root_.PositivityTheory.SiegelWeilFormula.TBij_k.Adp.sy_eq]
    obtain ⟨y, z, h⟩ := d.ok.dbl.rat (M * (d.b.1.toCols₂)ᵀ)
    obtain ⟨y', z', h'⟩ := d.ok.dbl.rat x
    exact ⟨om (y, z) (y', z'), by rw [h, h']; exact om_ratV y z y' z'⟩
  choose r hr using hs
  refine ⟨fun k => d.bs.repr (((x * ((d.b⁻¹ : GL (Fin d.n ⊕ Fin d.n) E).1)ᵀ).toCols₂) (τ k).1 (τ k).2.1) (τ k).2.2, r, ?_⟩
  rw [_root_.PositivityTheory.SiegelWeilFormula.TBij_k.Adp.coordinates_apply, _root_.PositivityTheory.SiegelWeilFormula.TBij_k.Adp.xs_incM]
  refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
  · exact _root_.PositivityTheory.SiegelWeilFormula.TBij_k.Adp.crd_incM d _ (τ k)
  · exact hr k
end _root_.PositivityTheory.SiegelWeilFormula.TBij_k.Adp
end PositivityTheory.SiegelWeilFormula.TBij.Adp

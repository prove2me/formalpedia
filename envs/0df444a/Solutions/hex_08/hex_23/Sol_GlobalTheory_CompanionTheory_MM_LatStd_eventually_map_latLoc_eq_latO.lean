-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.MM.LatStd.eventually_map_latLoc_eq_latO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-09T17:38:01.822139+00:00
-- url     : https://prove2.me/submissions/38f6642f-3b99-47a8-ba22-e7e7e98afdca

import Mathlib
import Definitions.hex_54.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdjOne
import Definitions.hex_80.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EventuallyLocalLatticeCompletionEqCoordinateLatt
import Definitions.hex_f9.hex_db.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EventuallyMapLatLocEqLatO
import Theorems.hex_21.hex_99.Thm_GlobalTheory_CompanionTheory_MM_LatStd_eventually_matV_mem_intLoc
import Theorems.hex_a6.hex_8e.Thm_GlobalTheory_CompanionTheory_MM_LatStd_matV_mul_eq_one
import Theorems.hex_6b.hex_6d.Thm_GlobalTheory_CompanionTheory_MM_LatStd_mulVec_mem_intLoc
import Theorems.hex_8b.hex_c2.Thm_GlobalTheory_AdelicU_Cofinite_eventually_mem_intLoc_iff_repr
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC GlobalTheory.CompanionTheory.IwaAd PositivityTheory.PfSWUS GlobalTheory.CompanionTheory.SiegelND GlobalTheory.CompanionTheory.MM
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MM GlobalTheory.CompanionTheory.MM.LatStd
open NumberField IsDedekindDomain Filter
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.CompanionTheory.MM.LatStd
theorem _root_.solution {n d : ℕ} {h h' : Matrix (Fin n) (Fin n) (AF F ⊗[F] E)} (hh : h * h' = 1)
    (bs : Module.Basis (Fin d) F E) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 F) in cofinite,
      (((latLoc F (stdLattice E n) v).toAddSubgroup.map
        (Matrix.mulVecLin (PositivityTheory.SiegelWeilFormula.Gen.matV v h)).toAddMonoidHom : AddSubgroup _) :
          Set (Fin n → HeckeCharacterZeroLocus.SiegelWeilU.Fv F v ⊗[F] E)) = PositivityTheory.PfSWUS.Loc.latO bs v := by
  filter_upwards [GlobalTheory.AdelicU.Cofinite.eventually_mem_intLoc_iff_repr bs, eventually_matV_mem_intLoc h,
    eventually_matV_mem_intLoc h'] with v hb h1 h2
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx' := mem_latLoc_stdLattice.1 hx
    intro a k
    refine (hb _).1 ?_ k
    exact mulVec_mem_intLoc h1 hx' a
  · intro hy
    have hy' : ∀ a, y a ∈ intLoc F E v := fun a => (hb _).2 (hy a)
    refine ⟨(PositivityTheory.SiegelWeilFormula.Gen.matV v h').mulVec y,
      mem_latLoc_stdLattice.2 (mulVec_mem_intLoc h2 hy'), ?_⟩
    change (PositivityTheory.SiegelWeilFormula.Gen.matV v h).mulVec ((PositivityTheory.SiegelWeilFormula.Gen.matV v h').mulVec y) = y
    rw [Matrix.mulVec_mulVec, matV_mul_eq_one v hh, Matrix.one_mulVec]
end GlobalTheory.CompanionTheory.MM.LatStd

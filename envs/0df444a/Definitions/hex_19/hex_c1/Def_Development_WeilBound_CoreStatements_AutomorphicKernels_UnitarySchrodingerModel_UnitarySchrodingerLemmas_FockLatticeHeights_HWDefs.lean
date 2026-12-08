-- Prove2me | Definitions.hex_19.hex_c1.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_UnitarySchrodingerLemmas_FockLatticeHeights_HWDefs
-- name    : Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_UnitarySchrodingerLemmas_FockLatticeHeights_HWDefs
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-08T05:57:55.662881+00:00
-- url     : https://prove2.me/theorems/19c149ca-1503-50ad-ae26-25206c53cb33
-- title:
--   HWDefs
-- statement:
--   Definitions and structural lemmas for HWDefs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/UnitarySchrodingerModel/UnitarySchrodingerLemmas/FockLatticeHeights/HWDefs.lean

import Definitions.hex_04.hex_cd.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_UnitarySchrodingerLemmas_SchrodingerMatching_PsiPlaces
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_1b.hex_8f.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantOperators_add_mem
import Theorems.hex_68.hex_eb.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantOperators_zero_mem
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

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
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace PositivityTheory.PfSWUS.SwFockk
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC NumberField IsDedekindDomain
def lstd (F E : Type) [Field F] [NumberField F] [Field E] [Algebra F E] (n : ℕ) (v : HeightOneSpectrum (𝓞 F)) :
    AddSubgroup (Fin n → HeckeCharacterZeroLocus.SiegelWeilU.Fv F v ⊗[F] E) where
  carrier := {y | ∀ i, y i ∈ intLoc F E v}
  add_mem' hx hy i := add_mem (hx i) (hy i)
  zero_mem' _ := zero_mem _
  neg_mem' hx i := neg_mem (hx i)
def HWFin : Prop :=
  ∀ (D : D7) (n : ℕ) (w : G D n), mat w = blk4 0 1 (-1) 0 → ∀ nb : hermA D n → G D n, PositivityTheory.PfSWUS.IsNMap nb →
  ∀ (b : hermA D n) (p k : G D n), p ∈ P D n → k ∈ K D n → w * nb b = p * k →
  ∀ a : GL (Fin n) (AE D), blkA (mat p) = a.1 →
  ∀ (v : HeightOneSpectrum (𝓞 D.host.F)) (lam : Measure (Fin n → HeckeCharacterZeroLocus.SiegelWeilU.Fv D.host.F v ⊗[D.host.F] D.host.E)),
    lam.IsAddHaarMeasure →
    PositivityTheory.SiegelWeilFormula.Gen.nu2 lam (lstd D.host.F D.host.E n v) (lstd D.host.F D.host.E n v) (PositivityTheory.SiegelWeilFormula.Gen.matV v b.1) =
      ((GlobalTheory.Doubling.absEv D.host.F D.host.E v (GlobalTheory.Doubling.unitFin D.host.F D.host.E v
        (Matrix.GeneralLinearGroup.det a)) : ℝ≥0) : ℝ)⁻¹
def HWInf : Prop :=
  ∀ (D : D7) (n : ℕ) (θ : InfFam D), IsInfFam θ → ∀ (w : G D n), mat w = blk4 0 1 (-1) 0 →
  ∀ nb : hermA D n → G D n, PositivityTheory.PfSWUS.IsNMap nb →
  ∀ (b : hermA D n) (p k : G D n), p ∈ P D n → k ∈ K D n → w * nb b = p * k →
  ∀ a : GL (Fin n) (AE D), blkA (mat p) = a.1 →
    (((∏ w' : NumberField.InfinitePlace D.host.F, GlobalTheory.Doubling.absEw D.host.F D.host.E w'
        (GlobalTheory.Doubling.unitInf D.host.F D.host.E w' (Matrix.GeneralLinearGroup.det a)) : ℝ≥0) : ℝ)) *
      PositivityTheory.SiegelWeilFormula.Gen.nuInf θ (fun _ => 1) (PositivityTheory.SiegelWeilFormula.Gen.matInf b.1) = 1
def LstdStd : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (n : ℕ),
    (∀ v, PositivityTheory.SiegelWeilFormula.Gen.IsCO (lstd F E n v)) ∧
    ∀ (d : ℕ) (bs : Module.Basis (Fin d) F E), ∀ᶠ v in Filter.cofinite,
      (lstd F E n v : Set (Fin n → HeckeCharacterZeroLocus.SiegelWeilU.Fv F v ⊗[F] E)) = PositivityTheory.PfSWUS.Loc.latO bs v
end PositivityTheory.PfSWUS.SwFockk
end



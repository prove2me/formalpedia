-- Prove2me | Definitions.hex_d8.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDetSmulSubOne
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDetSmulSubOne
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T09:55:27.90624+00:00
-- url     : https://prove2.me/theorems/d8e45bd1-b00c-592f-a21f-6439cef86e33
-- title:
--   Finite Det Smul Sub One
-- statement:
--   Definitions and structural lemmas for Finite Det Smul Sub One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteDetSmulSubOne.lean

import Mathlib
import Definitions.hex_39.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsHalfIdem
import Definitions.hex_e8.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussSumNondegenerateFiniteHermitianModuleStatement
import Definitions.hex_fc.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexMapNsmulComapEqAbsNormDetStatement
import Definitions.hex_e1.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalLatticeSelfDualFgFullIndexStatement
import Definitions.hex_41.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralGaussianRealIsometryNoFixedStatement
import Definitions.hex_30.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaTildeHeckeCharSplitMulSignOfNormFormulaStatement
import Definitions.hex_aa.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCartanInvolutionCommQuasiReflectionStatement
import Definitions.hex_c5.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalIsometryVacuumScalarGaussSumIntegralStatement
import Definitions.hex_b6.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteWeilRepEqLatticeIntertwinerMulCharacterStatement
import Definitions.hex_4a.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalSubstitutionThetaHeisenbergUnitaryStatement
import Definitions.hex_3b.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchurLemmaThetaFunctionsOrientedPairStatement
import Definitions.hex_4e.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSplitCharacter
import Definitions.hex_b2.hex_40.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_UnitaryMatrixEqProdQuasiReflections
import Definitions.hex_a4.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_UnitaryQuasiReflectionLaws
import Definitions.hex_6c.hex_34.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MapFinNeg
import Definitions.hex_02.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryEqRealMulFiniteSplit
import Definitions.hex_8c.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsThetaFunNeZero
import Definitions.hex_a7.hex_29.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CmHostImaginaryGeneratorNeZero
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_56.hex_c6.Thm_GlobalTheory_FockCompare_comp_incA
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_6a.hex_f2.Thm_GlobalTheory_VacUnique_finRat_inf
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct Kronecker ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.RatAut
open GlobalTheory.WeilParts GlobalTheory.FinWeil GlobalTheory.FinWeilO GlobalTheory.FockCompare GlobalTheory.VacUnique GlobalTheory.SplitScalar
section Abstract
end Abstract
variable {D : D7}
def IsRat (V : HSp D) (g : GA D V) (a : Matrix (Fin V.rank) (Fin V.rank) D.host.E) : Prop :=
  Formalism.L2.Theta.mt V g = a.map (incA D)
theorem IsRat.ext {V : HSp D} {g g' : GA D V} {a} (h : IsRat V g a) (h' : IsRat V g' a) : g = g' :=
  Subtype.ext (Units.ext (h.trans h'.symm))
theorem IsRat.compAt {V : HSp D} {g : GA D V} {a} (h : IsRat V g a) {θ : InfFam D} (hθ : IsInfFam θ) (τ : D.what₂.Tau) :
    compAt θ τ (Formalism.L2.Theta.mt V g) = a.map (tauE D τ) := by
  rw [show Formalism.L2.Theta.mt V g = _ from h]
  funext i j
  exact comp_incA hθ τ _
section Operators
variable {S T : HSp D} {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D}
  {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)} {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)}
  {χS χT : (AE D)ˣ →* Circle} {of oi : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)}
def subst (p : GA D S × GA D T) : Module.End ℂ (WO S T → ℂ) := LinearMap.funLeft ℂ ℂ (actO S T p.1⁻¹ p.2⁻¹)
def IsScalar (ψ : AddChar (AF D.host.F) ℂ) (of oi : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)) (p : GA D S × GA D T)
    (c : ℂ) : Prop :=
  ∀ f, IsThetaFunO ψ S T f → of p (oi p f) = c • subst p f
end Operators
section Finite
variable {S T : HSp D} {ψ : AddChar (AF D.host.F) ℂ}
  {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)} {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)}
def finL (S T : HSp D) : Matrix (Fin T.rank) (Fin S.rank) D.host.E →ₗ[𝓞 D.host.E] XF S T where
  toFun x := XF.mk (finRat S T x) (finRat_inf S T x)
  map_add' x y := XF.ext (map_add (finRat S T) x y)
  map_smul' r x := XF.ext (finRat_smul S T (r : D.host.E) x)
end Finite
end GlobalTheory.RatAut
end


